//! Exact integral-chart state columns for the continuing contact variation.
//!
//! A column's numerical coordinates are held as integer numerators over one positive common
//! denominator. The zeroed `EndChange` is only its declared shape and pump-frame metadata; it is
//! not a second numerical column. Decoding happens at an existing exact consumer boundary.

use super::*;
use crate::ratio::linear::vector::{IntegralMatrix, IntegralVector};
use std::cell::{Cell, RefCell};

/// The shape and discrete frame of one state column, with its rational coordinates carried once
/// as `N/D`. This remains the column type owned and advanced by `TickColumns`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct IntegralEndChange {
    pub(super) shape: EndChange,
    coordinates: IntegralVector,
}

impl IntegralEndChange {
    pub(super) fn encode(change: &EndChange) -> Self {
        let mut shape = change.clone();
        for value in rebase::values_mut(&mut shape) {
            *value = Rat::zero();
        }
        Self {
            shape,
            coordinates: IntegralVector::from_exact(&values(change).cloned().collect::<Vec<_>>()),
        }
    }

    pub(super) fn decode(&self) -> EndChange {
        let decoded = self.coordinates.decode();
        debug_assert_eq!(decoded.len(), values(&self.shape).count());
        let mut change = self.shape.clone();
        for (slot, value) in rebase::values_mut(&mut change).zip(decoded) {
            *slot = value;
        }
        change
    }

    fn from_result(shape: &EndChange, coordinates: IntegralVector) -> Result<Self, HnnError> {
        if coordinates.dimension() != values(shape).count() {
            return refuse("an integral contact image preserves its exact declared state shape");
        }
        let mut skeleton = shape.clone();
        for value in rebase::values_mut(&mut skeleton) {
            *value = Rat::zero();
        }
        Ok(Self {
            shape: skeleton,
            coordinates,
        })
    }

    pub(super) fn stored_bits(&self) -> Result<u64, HnnError> {
        self.coordinates
            .stored_bits()
            .ok_or(HnnError::CountOverflow)?
            .checked_add(shape_bits(&self.shape)?)
            .ok_or(HnnError::CountOverflow)
    }
}

/// The exact homogeneous image compiled from the actual native basis at one executed tick. Its
/// stamp contains the exact immutable actual operands, native pump phases, input/output shape,
/// and immutable recording termination. Only one point is held by `ContactColumns`.
struct CompiledTick {
    recorded: Option<usize>,
    phases: Vec<Option<usize>>,
    operands: Operands,
    input_shape: EndChange,
    shape: EndChange,
    map: IntegralMatrix,
}

impl CompiledTick {
    fn matches(&self, ops: &Operands, tick: &ExecutedTick<'_>, shape: &EndChange) -> bool {
        self.recorded == tick.recorded
            && self.phases == executed_phases(tick)
            && self.phases == pump_phases(ops, tick.clock)
            && self.operands == *ops
            && same_shape(&self.input_shape, shape)
    }

    fn compile(
        ops: &Operands,
        tick: &ExecutedTick<'_>,
        template: &EndChange,
    ) -> Result<Self, HnnError> {
        let dimension = values(template).count();
        let mut rows = vec![vec![Rat::zero(); dimension]; dimension];
        let mut image_shape = None;
        let mut expected_output = template.clone();
        let phases = executed_phases(tick);
        if phases != pump_phases(ops, tick.clock) {
            return refuse(
                "the actual executed resonator phase agrees with its native conditional clock",
            );
        }
        expected_output.resonator_phases = phases.clone();
        for column in 0..dimension {
            let mut basis = template.clone();
            for value in rebase::values_mut(&mut basis) {
                *value = Rat::zero();
            }
            *rebase::values_mut(&mut basis)
                .nth(column)
                .ok_or(HnnError::CountOverflow)? = integer(1);
            let image = crate::hnn::prediction::physical_signed_tick_driven(
                ops,
                &basis,
                tick.clock,
                None,
                tick.recorded,
            )?;
            if !same_shape(&expected_output, &image) {
                return refuse(
                    "the native conditional tick preserves its actual output partition and pump phase",
                );
            }
            if let Some(shape) = &image_shape {
                if !same_shape(shape, &image) {
                    return refuse("the native conditional tick keeps one exact state shape");
                }
            } else {
                image_shape = Some(image.clone());
            }
            for (row, value) in rows.iter_mut().zip(values(&image)) {
                row[column] = value.clone();
            }
        }
        let mut input_shape = template.clone();
        for value in rebase::values_mut(&mut input_shape) {
            *value = Rat::zero();
        }
        let mut shape = image_shape.unwrap_or(expected_output);
        for value in rebase::values_mut(&mut shape) {
            *value = Rat::zero();
        }
        let map = IntegralMatrix::from_exact_rows(&rows, dimension)
            .map_err(|_| HnnError::CountOverflow)?;
        Ok(Self {
            recorded: tick.recorded,
            phases,
            operands: ops.clone(),
            input_shape,
            shape,
            map,
        })
    }

    fn apply(
        &self,
        input: &IntegralEndChange,
        forcing: &IntegralVector,
    ) -> Result<IntegralEndChange, HnnError> {
        let result = self
            .map
            .apply_affine(&input.coordinates, forcing)
            .map_err(|_| HnnError::CountOverflow)?;
        IntegralEndChange::from_result(&self.shape, result)
    }
}

pub(super) fn same_shape(a: &EndChange, b: &EndChange) -> bool {
    let lengths = |a: &[Vec<Rat>], b: &[Vec<Rat>]| {
        a.len() == b.len() && a.iter().zip(b).all(|(a, b)| a.len() == b.len())
    };
    let pairs = |a: &[[Vec<Rat>; 2]], b: &[[Vec<Rat>; 2]]| {
        a.len() == b.len() && a.iter().zip(b).all(|(a, b)| lengths(a, b))
    };
    lengths(&a.storage, &b.storage)
        && pairs(&a.arrivals, &b.arrivals)
        && pairs(&a.states, &b.states)
        && a.resonator_phases == b.resonator_phases
        && a.resonators.len() == b.resonators.len()
        && a.resonators
            .iter()
            .zip(&b.resonators)
            .all(|(a, b)| match (a, b) {
                (Some(a), Some(b)) => lengths(a, b),
                (None, None) => true,
                _ => false,
            })
}

/// Shared per-run exact operator point. Mutation only replaces the one prior tick image.
pub(super) struct TickOperatorCache {
    point: RefCell<Option<CompiledTick>>,
    basis_evaluations: Cell<usize>,
    transient_bits_peak: Cell<u64>,
}

impl TickOperatorCache {
    pub(super) fn new() -> Self {
        Self {
            point: RefCell::new(None),
            basis_evaluations: Cell::new(0),
            transient_bits_peak: Cell::new(0),
        }
    }

    pub(super) fn apply(
        &self,
        ops: &Operands,
        tick: &ExecutedTick<'_>,
        template: &EndChange,
        input: &IntegralEndChange,
        forcing: &[Rat],
    ) -> Result<IntegralEndChange, HnnError> {
        if !same_shape(&input.shape, template)
            || input.coordinates.dimension() != values(template).count()
        {
            return refuse(
                "the compiled contact map consumes its actual shaped and phased input column",
            );
        }
        let forcing = IntegralVector::from_exact(forcing);
        let mut held = self.point.borrow_mut();
        if !held
            .as_ref()
            .is_some_and(|point| point.matches(ops, tick, template))
        {
            let point = CompiledTick::compile(ops, tick, template)?;
            self.basis_evaluations.set(
                self.basis_evaluations
                    .get()
                    .checked_add(values(template).count())
                    .ok_or(HnnError::CountOverflow)?,
            );
            *held = Some(point);
            self.transient_bits_peak.set(0);
        }
        let point = held.as_ref().expect("compiled immediately above");
        let transient_bits = input
            .coordinates
            .stored_bits()
            .ok_or(HnnError::CountOverflow)?
            .checked_add(forcing.stored_bits().ok_or(HnnError::CountOverflow)?)
            .ok_or(HnnError::CountOverflow)?
            .checked_add(shape_bits(&input.shape)?)
            .ok_or(HnnError::CountOverflow)?;
        self.transient_bits_peak
            .set(self.transient_bits_peak.get().max(transient_bits));
        let image = point.apply(input, &forcing)?;
        Ok(image)
    }

    pub(super) fn stored_bits(&self) -> Result<u64, HnnError> {
        let held = self.point.borrow();
        let Some(point) = held.as_ref() else {
            return Ok(0);
        };
        let mut bits = point.map.stored_bits().ok_or(HnnError::CountOverflow)?;
        for amount in [
            shape_bits(&point.input_shape)?,
            shape_bits(&point.shape)?,
            point
                .recorded
                .map_or(0, |i| u64::from(usize::BITS - i.leading_zeros())),
            point
                .phases
                .iter()
                .flatten()
                .map(|p| u64::from(usize::BITS - p.leading_zeros()))
                .sum::<u64>(),
            operand_bits(&point.operands)?,
            u64::from(usize::BITS - values(&point.input_shape).count().leading_zeros()) * 2,
            self.transient_bits_peak.get(),
        ] {
            bits = bits.checked_add(amount).ok_or(HnnError::CountOverflow)?;
        }
        Ok(bits)
    }

    pub(super) fn basis_evaluations(&self) -> usize {
        self.basis_evaluations.get()
    }
}

#[cfg(test)]
#[path = "integral/tests.rs"]
mod tests;

fn pump_phases(ops: &Operands, clock: usize) -> Vec<Option<usize>> {
    ops.resonators()
        .iter()
        .map(|resonator| resonator.as_ref().map(|r| r.phase_at(clock)))
        .collect()
}

fn executed_phases(tick: &ExecutedTick<'_>) -> Vec<Option<usize>> {
    tick.resonators
        .iter()
        .map(|resonator| resonator.as_ref().map(|point| point.phase))
        .collect()
}

fn shape_bits(shape: &EndChange) -> Result<u64, HnnError> {
    let mut bits = u64::try_from(values(shape).count()).map_err(|_| HnnError::CountOverflow)?;
    for n in shape
        .storage
        .iter()
        .map(Vec::len)
        .chain(
            shape
                .arrivals
                .iter()
                .flat_map(|pair| pair.iter().map(Vec::len)),
        )
        .chain(
            shape
                .states
                .iter()
                .flat_map(|pair| pair.iter().map(Vec::len)),
        )
        .chain(
            shape
                .resonators
                .iter()
                .flatten()
                .flat_map(|pair| pair.iter().map(Vec::len)),
        )
    {
        bits = bits
            .checked_add(u64::from(usize::BITS - n.leading_zeros()))
            .ok_or(HnnError::CountOverflow)?;
    }
    for phase in shape.resonator_phases.iter().flatten() {
        bits = bits
            .checked_add(u64::from(usize::BITS - phase.leading_zeros()))
            .ok_or(HnnError::CountOverflow)?;
    }
    Ok(bits)
}

fn rat_bits(value: &Rat) -> Result<u64, HnnError> {
    value
        .numer()
        .bits()
        .checked_add(value.denom().bits())
        .ok_or(HnnError::CountOverflow)
}

fn matrix_bits(matrix: &ExactRatMatrix) -> Result<u64, HnnError> {
    let mut bits = u64::try_from(matrix.rows())
        .map_err(|_| HnnError::CountOverflow)?
        .checked_add(u64::try_from(matrix.columns()).map_err(|_| HnnError::CountOverflow)?)
        .ok_or(HnnError::CountOverflow)?;
    for row in 0..matrix.rows() {
        for column in 0..matrix.columns() {
            bits = bits
                .checked_add(rat_bits(matrix.get(row, column)?)?)
                .ok_or(HnnError::CountOverflow)?;
        }
    }
    Ok(bits)
}

fn add_bits(total: &mut u64, amount: u64) -> Result<(), HnnError> {
    *total = total.checked_add(amount).ok_or(HnnError::CountOverflow)?;
    Ok(())
}

/// Exact numeric payload of the one resident operand clone. Equality uses the complete native
/// `Operands`; this charge covers its visible rational material, executed solves, and weights.
fn operand_bits(ops: &Operands) -> Result<u64, HnnError> {
    let mut bits = rat_bits(ops.step())?;
    for ring in ops.rings() {
        add_bits(&mut bits, rat_bits(ring.admittance())?)?;
        add_bits(&mut bits, matrix_bits(ring.element())?)?;
        add_bits(&mut bits, matrix_bits(ring.passive())?)?;
        add_bits(&mut bits, matrix_bits(ring.contrast())?)?;
        add_bits(&mut bits, matrix_bits(&ring.solve()?)?)?;
        add_bits(
            &mut bits,
            u64::try_from(ring.sheets().len()).map_err(|_| HnnError::CountOverflow)?,
        )?;
    }
    for contact in ops.contacts() {
        let (from, to) = contact.ends();
        add_bits(
            &mut bits,
            u64::try_from(from).map_err(|_| HnnError::CountOverflow)?,
        )?;
        add_bits(
            &mut bits,
            u64::try_from(to).map_err(|_| HnnError::CountOverflow)?,
        )?;
        add_bits(&mut bits, rat_bits(contact.conductance())?)?;
        for form in [contact.forms().0, contact.forms().1, contact.forms().2] {
            add_bits(&mut bits, matrix_bits(form)?)?;
        }
        add_bits(&mut bits, matrix_bits(contact.operator())?)?;
        add_bits(&mut bits, matrix_bits(&contact.solve()?)?)?;
        add_bits(&mut bits, rat_bits(&contact.exponent().quadrance)?)?;
        add_bits(&mut bits, rat_bits(&contact.exponent().exponent)?)?;
        add_bits(&mut bits, contact.exponent().carry.bits())?;
        add_bits(&mut bits, contact.exponent().phase)?;
    }
    for (ring, resonator) in ops.resonators().iter().enumerate() {
        let Some(resonator) = resonator else { continue };
        add_bits(&mut bits, rat_bits(resonator.admittance())?)?;
        add_bits(&mut bits, rat_bits(resonator.hop())?)?;
        let (capacity, stiffness, dissipation) = resonator.material().forms();
        add_bits(&mut bits, matrix_bits(capacity)?)?;
        add_bits(&mut bits, matrix_bits(stiffness)?)?;
        add_bits(&mut bits, matrix_bits(dissipation)?)?;
        for phase in 0..resonator.phases() {
            add_bits(&mut bits, matrix_bits(resonator.operator(phase))?)?;
            add_bits(&mut bits, matrix_bits(resonator.stiffness(phase))?)?;
            add_bits(&mut bits, rat_bits(resonator.operator_norm(phase))?)?;
            add_bits(&mut bits, rat_bits(&resonator.certificate(phase))?)?;
            let solve = resonator
                .operator(phase)
                .inverse()
                .map_err(|_| HnnError::CountOverflow)?;
            add_bits(&mut bits, matrix_bits(&solve)?)?;
        }
        add_bits(
            &mut bits,
            u64::try_from(ring).map_err(|_| HnnError::CountOverflow)?,
        )?;
    }
    for surface in ops.surfaces().iter().flatten() {
        add_bits(&mut bits, rat_bits(surface)?)?;
    }
    for ring in 0..ops.rings().len() {
        for value in ops.weights(ring).iter().chain(ops.exact_weights(ring)) {
            add_bits(&mut bits, rat_bits(value)?)?;
        }
        add_bits(&mut bits, rat_bits(ops.junction_certificate(ring))?)?;
        for &contact in ops.incident(ring) {
            add_bits(
                &mut bits,
                u64::try_from(contact).map_err(|_| HnnError::CountOverflow)?,
            )?;
        }
    }
    for chart in ops.charts() {
        add_bits(&mut bits, rat_bits(&chart.certificate)?)?;
        add_bits(&mut bits, rat_bits(&chart.target)?)?;
        add_bits(
            &mut bits,
            u64::try_from(chart.width).map_err(|_| HnnError::CountOverflow)?,
        )?;
        add_bits(&mut bits, u64::from(chart.steps))?;
        match chart.key {
            crate::hnn::chart::ChartKey::Ring(ring) => {
                add_bits(
                    &mut bits,
                    u64::try_from(ring).map_err(|_| HnnError::CountOverflow)?,
                )?;
            }
            crate::hnn::chart::ChartKey::Contact { contact, carry } => {
                add_bits(
                    &mut bits,
                    u64::try_from(contact).map_err(|_| HnnError::CountOverflow)?,
                )?;
                add_bits(&mut bits, carry.bits())?;
            }
        }
    }
    Ok(bits)
}
