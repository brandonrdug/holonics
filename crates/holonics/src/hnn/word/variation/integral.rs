//! Exact integral-chart state columns for the continuing contact variation.
//!
//! A column's numerical coordinates are held as integer numerators over one positive common
//! denominator. The zeroed `EndChange` is only its declared shape and pump-frame metadata; it is
//! not a second numerical column. Decoding happens at an existing exact consumer boundary.

use super::*;
use crate::ratio::linear::vector::{IntegralMatrix, IntegralVector};
use num_bigint::BigInt;
use num_traits::{Signed, Zero};
use std::cell::{Cell, RefCell};

/// The shape and discrete frame of one state column, with its rational coordinates carried once
/// as `N/D`. This remains the column type owned and advanced by `TickColumns`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct IntegralEndChange {
    pub(super) shape: EndChange,
    coordinates: IntegralVector,
    /// Componentwise outward error radii. Empty in the exact specialization.
    radius: Option<IntegralVector>,
    /// Finite differential policy data travels with the same contemporary owner.
    center_mesh: Option<IntegralVector>,
    radius_mesh: Option<IntegralVector>,
    envelope: Option<IntegralVector>,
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
            radius: None,
            center_mesh: None,
            radius_mesh: None,
            envelope: None,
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
            radius: None,
            center_mesh: None,
            radius_mesh: None,
            envelope: None,
        })
    }

    pub(super) fn with_finite_policy(
        mut self,
        center_mesh: &[Rat],
        radius_mesh: &[Rat],
        envelope: &[Rat],
    ) -> Result<Self, HnnError> {
        let dimension = values(&self.shape).count();
        if center_mesh.len() != dimension
            || radius_mesh.len() != dimension
            || envelope.len() != dimension
            || center_mesh.iter().any(|mesh| !mesh.is_positive())
            || radius_mesh.iter().any(|mesh| !mesh.is_positive())
            || envelope.iter().any(|bound| bound.is_negative())
        {
            return refuse(
                "a finite contact differential binds positive shaped meshes and a nonnegative full-state envelope",
            );
        }
        let exact = self.coordinates.decode();
        let center = exact
            .iter()
            .zip(center_mesh)
            .map(|(x, q)| nearest_to_mesh(x, q))
            .collect::<Vec<_>>();
        let radius = exact
            .iter()
            .zip(&center)
            .zip(radius_mesh)
            .zip(envelope)
            .map(|(((x, y), q), bound)| {
                let outward = ceil_to_mesh(&(x - y).abs(), q);
                if outward > *bound {
                    return Err(HnnError::Unadmitted {
                        reason: "the declared finite differential envelope contains the canonical point's opening quantization residual",
                    });
                }
                Ok(outward)
            })
            .collect::<Result<Vec<_>, _>>()?;
        self.coordinates = IntegralVector::from_exact(&center);
        self.radius = Some(IntegralVector::from_exact(&radius));
        self.center_mesh = Some(IntegralVector::from_exact(center_mesh));
        self.radius_mesh = Some(IntegralVector::from_exact(radius_mesh));
        self.envelope = Some(IntegralVector::from_exact(envelope));
        Ok(self)
    }

    pub(super) fn decoded_radius(&self) -> Vec<Rat> {
        self.radius.as_ref().map_or_else(
            || vec![Rat::zero(); values(&self.shape).count()],
            IntegralVector::decode,
        )
    }
    pub(super) fn has_radius(&self) -> bool {
        self.radius.is_some()
    }

    pub(super) fn projected(&self, center: &EndChange, mask: &EndChange) -> Result<Self, HnnError> {
        if !same_shape(&self.shape, center) || !same_shape(&self.shape, mask) {
            return refuse("a source projection preserves the packed column's actual state shape");
        }
        let radius = self
            .decoded_radius()
            .into_iter()
            .zip(values(mask))
            .map(|(radius, selector)| {
                if selector.is_zero() {
                    Rat::zero()
                } else {
                    radius
                }
            })
            .collect::<Vec<_>>();
        if let Some(envelope) = &self.envelope {
            if radius
                .iter()
                .zip(envelope.decode())
                .any(|(radius, bound)| radius > &bound)
            {
                return refuse(
                    "the declared finite differential envelope contains the actual source-projected opening radius",
                );
            }
        }
        let mut projected = Self::encode(center);
        if self.radius.is_some() {
            projected.radius = Some(IntegralVector::from_exact(&radius));
        }
        projected.center_mesh = self.center_mesh.clone();
        projected.radius_mesh = self.radius_mesh.clone();
        projected.envelope = self.envelope.clone();
        Ok(projected)
    }

    pub(super) fn reencoded_finite(
        &self,
        center: &EndChange,
        radius: &[Rat],
    ) -> Result<Self, HnnError> {
        if !same_shape(&self.shape, center) || radius.len() != values(center).count() {
            return refuse("a canonical rebase preserves the finite column's full shaped radius");
        }
        let Some(center_mesh) = &self.center_mesh else {
            if radius.iter().any(|e| !e.is_zero()) {
                return refuse("an exact native column cannot silently discard a returned nonzero enclosure");
            }
            return Ok(Self::encode(center));
        };
        let radius_mesh = self
            .radius_mesh
            .as_ref()
            .ok_or(HnnError::Unadmitted {
                reason: "a finite center mesh carries its radius mesh",
            })?
            .decode();
        let envelope = self
            .envelope
            .as_ref()
            .ok_or(HnnError::Unadmitted {
                reason: "a finite center mesh carries its full-state envelope",
            })?
            .decode();
        let center_mesh = center_mesh.decode();
        let exact = values(center).cloned().collect::<Vec<_>>();
        let quantized = exact
            .iter()
            .zip(&center_mesh)
            .map(|(x, q)| nearest_to_mesh(x, q))
            .collect::<Vec<_>>();
        let bounded = radius.iter().zip(&exact).zip(&quantized).zip(&radius_mesh).zip(&envelope)
            .map(|((((e,x),q),mesh),limit)| {
                if e.is_negative() { return Err(HnnError::Unadmitted { reason: "a canonical rebase transports nonnegative componentwise error radii" }); }
                let outward = ceil_to_mesh(&(e + (x-q).abs()), mesh);
                if outward > *limit { return Err(HnnError::Unadmitted { reason: "the canonical rebase remains inside the declared finite error future" }); }
                Ok(outward)
            }).collect::<Result<Vec<_>,_>>()?;
        let mut output = Self::encode(&rebase_center_from_values(center, &quantized)?);
        output.radius = Some(IntegralVector::from_exact(&bounded));
        output.center_mesh = self.center_mesh.clone();
        output.radius_mesh = self.radius_mesh.clone();
        output.envelope = self.envelope.clone();
        Ok(output)
    }

    pub(super) fn stored_bits(&self) -> Result<u64, HnnError> {
        let mut bits = self
            .coordinates
            .stored_bits()
            .ok_or(HnnError::CountOverflow)?
            .checked_add(shape_bits(&self.shape)?)
            .ok_or(HnnError::CountOverflow)?;
        if let Some(radius) = &self.radius {
            bits = bits
                .checked_add(radius.stored_bits().ok_or(HnnError::CountOverflow)?)
                .ok_or(HnnError::CountOverflow)?;
        }
        for optional in [&self.center_mesh, &self.radius_mesh, &self.envelope] {
            if let Some(vector) = optional {
                bits = bits
                    .checked_add(vector.stored_bits().ok_or(HnnError::CountOverflow)?)
                    .ok_or(HnnError::CountOverflow)?;
            }
        }
        Ok(bits)
    }
}

fn ceil_to_mesh(value: &Rat, mesh: &Rat) -> Rat {
    debug_assert!(!value.is_negative() && mesh.is_positive());
    let quotient = value / mesh;
    let n = quotient.numer();
    let d = quotient.denom();
    let whole = (n + d - 1) / d;
    Rat::from_integer(whole) * mesh
}

fn nearest_to_mesh(value: &Rat, mesh: &Rat) -> Rat {
    let scaled = value / mesh;
    let n = scaled.numer();
    let d = scaled.denom();
    // Exact floor(x + 1/2), including negative values and the declared upward tie rule.
    let two = BigInt::from(2u8);
    let numerator: BigInt = n * &two + d;
    let denominator: BigInt = d * two;
    let quotient = &numerator / &denominator;
    let remainder = &numerator % &denominator;
    let whole = if numerator.is_negative() && !remainder.is_zero() {
        quotient - BigInt::from(1u8)
    } else {
        quotient
    };
    Rat::from_integer(whole) * mesh
}

fn rebase_center_from_values(
    template: &EndChange,
    coordinates: &[Rat],
) -> Result<EndChange, HnnError> {
    if values(template).count() != coordinates.len() {
        return refuse("a finite center rebase preserves its complete EndChange shape");
    }
    let mut output = template.clone();
    for (slot, value) in rebase::values_mut(&mut output).zip(coordinates) {
        *slot = value.clone();
    }
    Ok(output)
}

/// Numerical coefficients exported by the actual admitted conditional tick owner.
/// This is a realization operand, not a comparison Issuance or a source handle.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConditionalColumnOperator {
    recorded: Option<usize>,
    phases: Vec<Option<usize>>,
    operands: Operands,
    input_shape: EndChange,
    output_shape: EndChange,
    signed: ExactRatMatrix,
    absolute: ExactRatMatrix,
}

impl ConditionalColumnOperator {
    pub fn signed(&self) -> &ExactRatMatrix { &self.signed }
    pub fn absolute(&self) -> &ExactRatMatrix { &self.absolute }
    pub fn recorded_ring(&self) -> Option<usize> { self.recorded }
    pub fn input_shape(&self) -> &EndChange { &self.input_shape }
    pub fn output_shape(&self) -> &EndChange { &self.output_shape }
    pub fn same_point(&self, other: &Self) -> bool { self == other }

    pub fn stored_bits(&self) -> Result<u64, HnnError> {
        let mut bits = [matrix_bits(&self.signed)?, matrix_bits(&self.absolute)?,
            operand_bits(&self.operands)?, shape_bits(&self.input_shape)?,
            shape_bits(&self.output_shape)?].into_iter().try_fold(0u64, |n, x|
                n.checked_add(x).ok_or(HnnError::CountOverflow))?;
        add_bits(&mut bits, u64::try_from(self.phases.len()).map_err(|_| HnnError::CountOverflow)?)?;
        for phase in self.phases.iter().flatten().chain(self.recorded.iter()) {
            add_bits(&mut bits, u64::from(usize::BITS-phase.leading_zeros()))?;
        }
        Ok(bits)
    }
}

/// The full native panel at ONE executed tick, minted after coefficient/phase/shape
/// admission. Each parameter retains its own positive center/radius meshes and envelope.
/// Forcing is freshly read from that tick's actual material coordinate and primal transit.
pub struct ConditionalColumnTick<'a> {
    operator: ConditionalColumnOperator,
    clock: usize,
    directions: &'a [ContactCoordinate],
    columns: &'a [IntegralEndChange],
    compiled: &'a CompiledTick,
    centers: Vec<Vec<Rat>>,
    radii: Vec<Vec<Rat>>,
    center_meshes: Vec<Vec<Rat>>,
    radius_meshes: Vec<Vec<Rat>>,
    envelopes: Vec<Vec<Rat>>,
    forcing: &'a [Vec<Rat>],
    raw_basis_units: &'a [Rat],
}

impl ConditionalColumnTick<'_> {
    pub fn operator(&self) -> &ConditionalColumnOperator { &self.operator }
    pub fn clock(&self) -> usize { self.clock }
    pub fn directions(&self) -> &[ContactCoordinate] { self.directions }
    pub fn centers(&self) -> &[Vec<Rat>] { &self.centers }
    pub fn radii(&self) -> &[Vec<Rat>] { &self.radii }
    pub fn center_meshes(&self) -> &[Vec<Rat>] { &self.center_meshes }
    pub fn radius_meshes(&self) -> &[Vec<Rat>] { &self.radius_meshes }
    pub fn envelopes(&self) -> &[Vec<Rat>] { &self.envelopes }
    pub fn forcing(&self) -> &[Vec<Rat>] { self.forcing }
    pub fn raw_basis_units(&self) -> &[Rat] { self.raw_basis_units }

    /// The existing host law on these SAME actual operands, for explicit matched
    /// reference/control execution. Device refusal never invokes this implicitly.
    pub fn reference_image(&self) -> Result<ConditionalColumnImage, HnnError> {
        let images = self.columns.iter().zip(self.forcing).map(|(column, forcing)| {
            self.compiled.apply(column, &IntegralVector::from_exact(forcing)).map(|x| x.0)
        }).collect::<Result<Vec<_>, _>>()?;
        Ok(ConditionalColumnImage {
            centers: images.iter().map(|x| x.coordinates.decode()).collect(),
            radii: images.iter().map(IntegralEndChange::decoded_radius).collect(),
        })
    }
}

/// Numerical successor of a complete panel. Native shape, mesh, immutable recording
/// directions, envelope and publication remain checked by the native importing owner.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConditionalColumnImage {
    pub centers: Vec<Vec<Rat>>,
    pub radii: Vec<Vec<Rat>>,
}

/// A realization of the SAME admitted finite conditional law, not a policy selector.
/// Implementations must return `Q(T center+b)` and `ceil(|T| radius+defect)` using
/// each supplied column's own meshes, or refuse. No backend fallback is performed.
pub trait ConditionalColumnRealization {
    fn advance(&mut self, tick: &ConditionalColumnTick<'_>) -> Result<ConditionalColumnImage, HnnError>;
    /// Additional present backend/stamp/carrier buffers and staging, charged beside
    /// the native exported packet and decoded panel. No workspace is zero-cost.
    fn additional_bits(&self) -> Result<u64, HnnError>;
    /// An unacknowledged device/native boundary must never be reused as a valid future.
    fn invalidate(&mut self);
    /// Explicit whole-physical-section capability. A failed attempted section never
    /// falls back to the per-tick realization. The default retains the explicit tick adapter.
    fn realizes_physical_sections(&self) -> bool { false }
    /// Prepare this actual immutable section WITHOUT executing native/device motion. Any
    /// compiled program, descriptor, buffers and setup peak must be reflected in
    /// `additional_bits` on return, before the native workspace admission. A prepared
    /// owner must match this packet's `preparation_key` before later execution. The
    /// default has no additional preparation; it retains existing explicit implementations.
    fn prepare_physical_section(&mut self, _section: &crate::hnn::word::realization::PhysicalSectionPacket<'_>)
        -> Result<(), HnnError> {
        Ok(())
    }
    fn execute_physical_section(&mut self, _section: &crate::hnn::word::realization::PhysicalSectionPacket<'_>)
        -> Result<crate::hnn::word::realization::PhysicalSectionImage,HnnError> {
        refuse("this declared realization does not execute native physical sections")
    }
    /// Explicit disjoint native cohort capability. The native owner supplies distinct
    /// source-bound packets and admits the combined prepared workspace before execution.
    /// The default refuses; it never loops through single-section execution as fallback.
    fn realizes_physical_cohorts(&self) -> bool { false }
    fn prepare_physical_cohort(&mut self,
        _sections: &[&crate::hnn::word::realization::PhysicalSectionPacket<'_>])
        -> Result<(),HnnError> {
        refuse("this declared realization does not prepare native physical cohorts")
    }
    fn execute_physical_cohort(&mut self,
        _sections: &[&crate::hnn::word::realization::PhysicalSectionPacket<'_>])
        -> Result<Vec<crate::hnn::word::realization::PhysicalSectionImage>,HnnError> {
        refuse("this declared realization does not execute native physical cohorts")
    }
    /// Called only after every member's infallible Resident publication. Any escaped
    /// earlier error invalidates the complete backend. Acknowledgement cannot refuse
    /// after some Resident writes; implementations must make this operation infallible.
    fn acknowledge_physical_cohort(&mut self) {}
    /// Every member supplies its own pre-motion station plan and private issuance.
    /// Preparation and acknowledgement use the same all-member cohort boundary.
    fn realizes_station_cohorts(&self) -> bool { false }
    fn execute_physical_station_cohort(&mut self,
        _sections: &[&crate::hnn::word::realization::PhysicalSectionPacket<'_>])
        -> Result<Vec<crate::hnn::word::realization::PhysicalStationSectionImage>,HnnError> {
        refuse("this declared realization does not execute native station cohorts")
    }
    /// Selected PRE-advance station carriers of the SAME issued physical section.
    /// The capability is explicit: numerical final columns cannot stand in for a station.
    fn realizes_station_sections(&self) -> bool { false }
    fn execute_physical_station_section(&mut self,
        _section: &crate::hnn::word::realization::PhysicalSectionPacket<'_>)
        -> Result<crate::hnn::word::realization::PhysicalStationSectionImage,HnnError> {
        refuse("this declared realization does not return native station sections")
    }
}

/// The one immutable numerical conditional phase family owned by the native future.
/// It holds coefficients and zeroed shapes, never a Word, opening, pressure or J/E history.
/// Full numerical equality is distinct from each new packet's common execution issuance.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SectionOperatorFamily {
    operators: Vec<ConditionalColumnOperator>,
}
impl SectionOperatorFamily {
    pub fn operators(&self) -> &[ConditionalColumnOperator] { &self.operators }
    pub fn same_family(&self, other: &Self) -> bool { self == other }
    pub fn stored_bits(&self) -> Result<u64, HnnError> {
        let mut bits=u64::from(usize::BITS-self.operators.len().leading_zeros())+1;
        for operator in &self.operators { add_bits(&mut bits,operator.stored_bits()?)?; }
        Ok(bits)
    }
    fn covers(&self, ops:&Operands, recorded:usize, shape:&EndChange,
        clock:usize, ticks:usize) -> Result<bool,HnnError> {
        let mut input=shape.clone();
        for t in 0..ticks {
            let at=clock.checked_add(t).ok_or(HnnError::CountOverflow)?;
            input.resonator_phases=pump_phases(ops,at.saturating_sub(1));
            let output_phase=pump_phases(ops,at);
            let mut output=input.clone();output.resonator_phases=output_phase.clone();
            if !self.operators.iter().any(|op|op.recorded==Some(recorded)
                && op.operands==*ops && same_shape(&op.input_shape,&input)
                && same_shape(&op.output_shape,&output)
                && op.phases==output_phase) { return Ok(false); }
        }
        Ok(true)
    }
}

/// Finite J/E at the actual opening, with its immutable numerical phase family and raw
/// Gram-factor directions. A backend forms fresh forcing from resident pre-transit states
/// and executed midpoints using these forms; no host future tick or b_t is exported.
pub struct SectionColumnPanel {
    directions: Vec<ContactCoordinate>,
    forms: Vec<[ExactRatMatrix;3]>,
    opening: Vec<IntegralEndChange>,
    centers: Vec<Vec<Rat>>,
    radii: Vec<Vec<Rat>>,
    center_meshes: Vec<Vec<Rat>>,
    radius_meshes: Vec<Vec<Rat>>,
    envelopes: Vec<Vec<Rat>>,
    raw_units: Vec<Rat>,
    family: Arc<SectionOperatorFamily>,
    basis_evaluations: usize,
    final_shape: EndChange,
    recorded: usize,
    action: ContactVariationAction,
    linearization: ContactLinearization,
    setup_peak_bits: u64,
}
impl SectionColumnPanel {
    pub fn directions(&self)->&[ContactCoordinate] { &self.directions }
    pub fn forms(&self)->&[[ExactRatMatrix;3]] { &self.forms }
    pub fn centers(&self)->&[Vec<Rat>] { &self.centers }
    pub fn radii(&self)->&[Vec<Rat>] { &self.radii }
    pub fn center_meshes(&self)->&[Vec<Rat>] { &self.center_meshes }
    pub fn radius_meshes(&self)->&[Vec<Rat>] { &self.radius_meshes }
    pub fn envelopes(&self)->&[Vec<Rat>] { &self.envelopes }
    pub fn raw_basis_units(&self)->&[Rat] { &self.raw_units }
    pub fn operators(&self)->&[ConditionalColumnOperator] { self.family.operators() }
    /// Shared immutable numerical coefficients. A device may intern constants after full
    /// descriptor agreement; mutable point/policy and fresh packet issuance remain separate.
    pub fn operator_family(&self)->&Arc<SectionOperatorFamily> { &self.family }
    pub fn action(&self)->ContactVariationAction { self.action }
    pub fn linearization(&self)->ContactLinearization { self.linearization }
    pub fn operator_at(&self,clock:usize)->Result<&ConditionalColumnOperator,HnnError> {
        self.family.operators.iter().find(|op|op.phases==pump_phases(&op.operands,clock)
            && op.input_shape.resonator_phases==pump_phases(&op.operands,clock.saturating_sub(1)))
            .ok_or(HnnError::Unadmitted { reason:"the resident tick uses its admitted numerical conditional phase family" })
    }
    pub fn basis_evaluations(&self)->usize { self.basis_evaluations }
    /// Explicit native reference realization on the same actual current. It is never
    /// invoked by device refusal or by native import.
    pub(crate) fn reference_run(&self,word:&mut Word<'_>,ticks:usize,
        input:Option<&crate::hnn::wave::MatchedWave>)
        ->Result<(ConditionalColumnImage,Vec<Option<[Vec<Rat>;2]>>),HnnError> {
        self.reference_run_observed(word,ticks,input,None,None)
    }
    pub(crate) fn reference_run_observed(&self,word:&mut Word<'_>,ticks:usize,
        input:Option<&crate::hnn::wave::MatchedWave>,
        plan:Option<&super::gain::StationSectionPlan>,
        mut samples:Option<&mut super::gain::StationSectionSamples>)
        ->Result<(ConditionalColumnImage,Vec<Option<[Vec<Rat>;2]>>),HnnError> {
        let mut columns=self.opening.clone();
        let ops=word.operands.clone().unsplit()?;
        let mut count=0usize;
        let mut last_loaded=Vec::new();
        let mut hook=|tick:&ExecutedTick<'_>| {
            if tick.index!=count || tick.recorded!=Some(self.recorded) {
                return refuse("the declared section reference follows the same complete native recorded ticks");
            }
            // The actual anchor is produced from these INCOMING columns. Observe before
            // the one native conditional transport, exactly as the ordinary station owner.
            if let (Some(plan),Some(samples))=(plan,samples.as_deref_mut()) {
                plan.sample_reference_tick(samples,tick,&columns)?;
            }
            let template=columns[0].shape.clone();
            let compiled=CompiledTick::compile(&ops,tick,&template,true)?;
            columns=columns.iter().zip(&self.directions).zip(&self.forms).map(|((c,d),forms)| {
                let b=tick.contact_forcing_on(&ops,&template,d.contact,forms)?;
                let forcing=IntegralVector::from_exact(&values(&b).cloned().collect::<Vec<_>>());
                compiled.apply(c,&forcing).map(|x|x.0)
            }).collect::<Result<Vec<_>,_>>()?;
            last_loaded=tick.resonators.iter().map(|r|r.as_ref().map(|r|[r.displacement.clone(),r.velocity.clone()])).collect();
            count+=1;Ok(())
        };
        for t in 0..ticks { match input {
            Some(wave)=>{word.receive_recorded_with(wave,t,Some(&mut hook))?;},
            None=>{word.receive_recorded_free_with(Some(&mut hook))?;},
        } }
        if count!=ticks { return refuse("the explicit section reference completed all admitted native hops"); }
        Ok((ConditionalColumnImage { centers:columns.iter().map(|c|c.coordinates.decode()).collect(),
            radii:columns.iter().map(IntegralEndChange::decoded_radius).collect() },last_loaded))
    }
    pub fn stored_bits(&self)->Result<u64,HnnError> {
        let mut bits=self.setup_peak_bits;
        add_bits(&mut bits,self.family.stored_bits()?)?;
        for c in &self.opening { add_bits(&mut bits,c.stored_bits()?)?; }
        for rows in [&self.centers,&self.radii,&self.center_meshes,&self.radius_meshes,&self.envelopes] {
            for row in rows { add_bits(&mut bits,rat_slice_bits(row)?)?; }
        }
        for forms in &self.forms { for form in forms { add_bits(&mut bits,matrix_bits(form)?)?; } }
        add_bits(&mut bits,rat_slice_bits(&self.raw_units)?)?;
        add_bits(&mut bits,shape_bits(&self.final_shape)?)?;
        for c in &self.directions { for n in [c.contact,c.family,c.row,c.column] {
            add_bits(&mut bits,u64::from(usize::BITS-n.leading_zeros())+1)?; } }
        Ok(bits)
    }
    pub(super) fn mint(field:&Field,theta:&Constitution,ops:&Operands,recorded:usize,
        clock:usize,ticks:usize,directions:&[ContactCoordinate],opening:Vec<IntegralEndChange>,
        raw_units:&[Rat],action:ContactVariationAction,linearization:ContactLinearization,
        cached:Option<&Arc<SectionOperatorFamily>>)->Result<Self,HnnError> {
        if ticks==0 || opening.is_empty() || opening.len()!=directions.len()
            || raw_units.len()!=directions.len() || raw_units.iter().any(|x|!x.is_positive())
            || opening.iter().any(|c|c.center_mesh.is_none()||c.radius_mesh.is_none()
                || c.envelope.is_none()||!c.has_radius()) {
            return refuse("a resident finite section retains its complete admitted J/E population and policy");
        }
        let ops=ops.clone().unsplit()?;
        let mut template=EndChange::rest(field,&ops);
        let dimension=values(&template).count();
        let reused=match cached {
            Some(family) if family.covers(&ops,recorded,&template,clock,ticks)?=>Some(family.clone()),
            _=>None,
        };
        let mut operators=Vec::new();
        let mut setup_peak_bits=0u64;
        let mut final_shape=template.clone();
        for t in 0..ticks {
            let at=clock.checked_add(t).ok_or(HnnError::CountOverflow)?;
            template.resonator_phases=pump_phases(&ops,at.saturating_sub(1));
            let phase=pump_phases(&ops,at);
            if reused.is_none() && !operators.iter().any(|op:&ConditionalColumnOperator|op.phases==phase
                && op.input_shape.resonator_phases==template.resonator_phases) {
                let compiled=CompiledTick::compile_at(&ops,Some(recorded),at,&template,true)?;
                let exported=compiled.export_operator()?;
                // Setup temporarily owns integral maps, rational rows, basis/image vectors,
                // both coefficient stamps and the exported map. Admit their complete bound;
                // do not charge only the final packet. RSS/allocation is a separate read.
                let mut setup=compiled.map.stored_bits().ok_or(HnnError::CountOverflow)?;
                add_bits(&mut setup,compiled.absolute_map.as_ref().expect("finite map")
                    .stored_bits().ok_or(HnnError::CountOverflow)?)?;
                add_bits(&mut setup,exported.stored_bits()?.checked_mul(3).ok_or(HnnError::CountOverflow)?)?;
                add_bits(&mut setup,u64::try_from(dimension).map_err(|_|HnnError::CountOverflow)?
                    .checked_mul(3).ok_or(HnnError::CountOverflow)?)?;
                setup_peak_bits=setup_peak_bits.max(setup);
                operators.push(exported);
            }
            final_shape=template.clone();final_shape.resonator_phases=phase;
        }
        let basis_evaluations=operators.len().checked_mul(dimension).ok_or(HnnError::CountOverflow)?;
        let family=reused.unwrap_or_else(||Arc::new(SectionOperatorFamily {operators}));
        let forms=directions.iter().map(|c|coordinate_forms(field,theta,c)).collect::<Result<Vec<_>,_>>()?;
        let centers=opening.iter().map(|c|c.coordinates.decode()).collect();
        let radii=opening.iter().map(IntegralEndChange::decoded_radius).collect();
        let center_meshes=opening.iter().map(|c|c.center_mesh.as_ref().expect("admitted").decode()).collect();
        let radius_meshes=opening.iter().map(|c|c.radius_mesh.as_ref().expect("admitted").decode()).collect();
        let envelopes=opening.iter().map(|c|c.envelope.as_ref().expect("admitted").decode()).collect();
        Ok(Self { directions:directions.to_vec(),forms,opening,centers,radii,center_meshes,
            radius_meshes,envelopes,raw_units:raw_units.to_vec(),family,basis_evaluations,final_shape,recorded,
            action,linearization,setup_peak_bits })
    }
    pub(super) fn import(&self,image:&ConditionalColumnImage)->Result<Vec<IntegralEndChange>,HnnError> {
        let dimension=values(&self.final_shape).count();
        if image.centers.len()!=self.opening.len()||image.radii.len()!=self.opening.len() {
            return refuse("a resident panel imports every admitted parameter exactly once");
        }
        image.centers.iter().zip(&image.radii).enumerate().map(|(j,(center,radius))| {
            if center.len()!=dimension||radius.len()!=dimension
                || center.iter().zip(&self.center_meshes[j]).any(|(x,q)|!(x/q).is_integer())
                || radius.iter().zip(&self.radius_meshes[j]).zip(&self.envelopes[j])
                    .any(|((e,q),b)|e.is_negative()||!(e/q).is_integer()||e>b) {
                return refuse("a resident J/E image preserves exact meshes, nonnegative radii and the admitted envelope");
            }
            let mut c=IntegralEndChange::from_result(&self.final_shape,IntegralVector::from_exact(center))?;
            c.radius=Some(IntegralVector::from_exact(radius));
            c.center_mesh=self.opening[j].center_mesh.clone();
            c.radius_mesh=self.opening[j].radius_mesh.clone();c.envelope=self.opening[j].envelope.clone();
            let e=rebase_center_from_values(&self.final_shape,radius)?;
            if c.decode().resonators[self.recorded].iter().flatten().flatten().any(|x|!x.is_zero())
                || e.resonators[self.recorded].iter().flatten().flatten().any(|x|!x.is_zero()) {
                return refuse("resident recording material directions and radii remain exactly zero");
            }
            Ok(c)
        }).collect()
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
    absolute_map: Option<IntegralMatrix>,
}

impl CompiledTick {
    fn export_operator(&self) -> Result<ConditionalColumnOperator, HnnError> {
        let absolute = self.absolute_map.as_ref().ok_or(HnnError::Unadmitted {
            reason: "a conditional realization consumes an already declared finite error future",
        })?;
        Ok(ConditionalColumnOperator {
            recorded: self.recorded, phases: self.phases.clone(),
            operands: self.operands.clone(), input_shape: self.input_shape.clone(),
            output_shape: self.shape.clone(), signed: ExactRatMatrix::new(self.map.to_rows())?,
            absolute: ExactRatMatrix::new(absolute.to_rows())?,
        })
    }
    fn matches(
        &self,
        ops: &Operands,
        tick: &ExecutedTick<'_>,
        shape: &EndChange,
        finite: bool,
    ) -> bool {
        self.recorded == tick.recorded
            && self.phases == executed_phases(tick)
            && self.phases == pump_phases(ops, tick.clock)
            && self.operands == *ops
            && same_shape(&self.input_shape, shape)
            && self.absolute_map.is_some() == finite
    }

    fn compile(
        ops: &Operands,
        tick: &ExecutedTick<'_>,
        template: &EndChange,
        finite: bool,
    ) -> Result<Self, HnnError> {
        if executed_phases(tick) != pump_phases(ops, tick.clock) {
            return refuse("the actual executed resonator phase agrees with its native conditional clock");
        }
        Self::compile_at(ops, tick.recorded, tick.clock, template, finite)
    }

    fn compile_at(ops: &Operands, recorded: Option<usize>, clock: usize,
        template: &EndChange, finite: bool) -> Result<Self,HnnError> {
        let dimension = values(template).count();
        let mut rows = vec![vec![Rat::zero(); dimension]; dimension];
        let mut image_shape = None;
        let mut expected_output = template.clone();
        let phases = pump_phases(ops, clock);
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
                clock,
                None,
                recorded,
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
        let absolute_map = if finite {
            let absolute_rows = rows
                .iter()
                .map(|row| row.iter().map(|value| value.abs()).collect())
                .collect::<Vec<Vec<_>>>();
            Some(
                IntegralMatrix::from_exact_rows(&absolute_rows, dimension)
                    .map_err(|_| HnnError::CountOverflow)?,
            )
        } else {
            None
        };
        Ok(Self {
            recorded: recorded,
            phases,
            operands: ops.clone(),
            input_shape,
            shape,
            map,
            absolute_map,
        })
    }

    fn apply(
        &self,
        input: &IntegralEndChange,
        forcing: &IntegralVector,
    ) -> Result<(IntegralEndChange, u64), HnnError> {
        let exact = self
            .map
            .apply_affine(&input.coordinates, forcing)
            .map_err(|_| HnnError::CountOverflow)?;
        if input.center_mesh.is_none() {
            return Ok((IntegralEndChange::from_result(&self.shape, exact)?, 0));
        }
        let center_mesh = input.center_mesh.as_ref().expect("checked").decode();
        let radius_mesh = input
            .radius_mesh
            .as_ref()
            .expect("paired finite mesh")
            .decode();
        let envelope = input
            .envelope
            .as_ref()
            .expect("paired finite envelope")
            .decode();
        let exact_center = exact.decode();
        let quantized_center = exact_center
            .iter()
            .zip(&center_mesh)
            .map(|(value, mesh)| nearest_to_mesh(value, mesh))
            .collect::<Vec<_>>();
        let input_radius = input.radius.as_ref().ok_or(HnnError::Unadmitted {
            reason: "a finite mesh carries its componentwise radius column",
        })?;
        let absolute_map = self.absolute_map.as_ref().ok_or(HnnError::Unadmitted {
            reason: "a finite radius transport compiles the absolute actual conditional map",
        })?;
        let mapped_radius = absolute_map
            .apply_vector(input_radius)
            .map_err(|_| HnnError::CountOverflow)?
            .decode();
        let radius = mapped_radius.iter().zip(&exact_center).zip(&quantized_center)
            .zip(&radius_mesh).zip(&envelope)
            .map(|((((mapped, exact), center), mesh), bound)| {
                let outward = ceil_to_mesh(&(mapped + (exact - center).abs()), mesh);
                if outward > *bound { return Err(HnnError::Unadmitted { reason: "the finite contact differential remains inside its declared full-state envelope" }); }
                Ok(outward)
            }).collect::<Result<Vec<_>, _>>()?;
        let mut temporary_bits = 0u64;
        for values in [
            &center_mesh,
            &radius_mesh,
            &envelope,
            &exact_center,
            &quantized_center,
            &mapped_radius,
            &radius,
        ] {
            temporary_bits = temporary_bits
                .checked_add(rat_slice_bits(values)?)
                .ok_or(HnnError::CountOverflow)?;
        }
        let center = IntegralVector::from_exact(&quantized_center);
        let mut result = IntegralEndChange::from_result(&self.shape, center)?;
        result.radius = Some(IntegralVector::from_exact(&radius));
        result.center_mesh = input.center_mesh.clone();
        result.radius_mesh = input.radius_mesh.clone();
        result.envelope = input.envelope.clone();
        Ok((result, temporary_bits))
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
            .is_some_and(|point| point.matches(ops, tick, template, input.has_radius()))
        {
            let point = CompiledTick::compile(ops, tick, template, input.center_mesh.is_some())?;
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
        let (image, temporary_payload_bits) = point.apply(input, &forcing)?;
        let mut transient_bits = input
            .coordinates
            .stored_bits()
            .ok_or(HnnError::CountOverflow)?
            .checked_add(input.radius.as_ref().map_or(Ok(0), |radius| {
                radius.stored_bits().ok_or(HnnError::CountOverflow)
            })?)
            .and_then(|n| n.checked_add(forcing.stored_bits()?))
            .and_then(|n| n.checked_add(shape_bits(&input.shape).ok()?))
            .ok_or(HnnError::CountOverflow)?;
        transient_bits = transient_bits
            .checked_add(temporary_payload_bits)
            .ok_or(HnnError::CountOverflow)?;
        self.transient_bits_peak
            .set(self.transient_bits_peak.get().max(transient_bits));
        Ok(image)
    }

    pub(super) fn apply_realized_panel(
        &self,
        ops: &Operands,
        tick: &ExecutedTick<'_>,
        template: &EndChange,
        directions: &[ContactCoordinate],
        columns: &[IntegralEndChange],
        forcing: &[Vec<Rat>],
        raw_basis_units: &[Rat],
        realization: &mut dyn ConditionalColumnRealization,
    ) -> Result<Vec<IntegralEndChange>, HnnError> {
        let dimension = values(template).count();
        if columns.is_empty() || columns.len() != directions.len() || forcing.len() != columns.len()
            || raw_basis_units.len() != columns.len() || raw_basis_units.iter().any(|x| !x.is_positive())
            || forcing.iter().any(|b| b.len() != dimension)
            || columns.iter().any(|c| !same_shape(&c.shape, template)
                || c.coordinates.dimension() != dimension || !c.has_radius()
                || c.radius.as_ref().is_none_or(|r| r.dimension() != dimension)
                || c.center_mesh.as_ref().is_none_or(|q| q.dimension() != dimension)
                || c.radius_mesh.as_ref().is_none_or(|q| q.dimension() != dimension)
                || c.envelope.as_ref().is_none_or(|q| q.dimension() != dimension))
        {
            return refuse("a realized conditional panel keeps every native parameter, finite policy and full input frame");
        }
        let mut held = self.point.borrow_mut();
        if !held.as_ref().is_some_and(|point| point.matches(ops, tick, template, true)) {
            let point = CompiledTick::compile(ops, tick, template, true)?;
            self.basis_evaluations.set(self.basis_evaluations.get().checked_add(dimension)
                .ok_or(HnnError::CountOverflow)?);
            *held = Some(point);
            self.transient_bits_peak.set(0);
        }
        let point = held.as_ref().expect("compiled above");
        // Export is consumed here only after the SAME existing native matches admission.
        let request = ConditionalColumnTick {
            operator: point.export_operator()?, clock: tick.clock, directions, columns,
            compiled: point,
            centers: columns.iter().map(|x| x.coordinates.decode()).collect(),
            radii: columns.iter().map(IntegralEndChange::decoded_radius).collect(),
            center_meshes: columns.iter().map(|x| x.center_mesh.as_ref().expect("checked").decode()).collect(),
            radius_meshes: columns.iter().map(|x| x.radius_mesh.as_ref().expect("checked").decode()).collect(),
            envelopes: columns.iter().map(|x| x.envelope.as_ref().expect("checked").decode()).collect(),
            forcing,
            raw_basis_units,
        };
        let mut temporary_bits = request.operator.stored_bits()?;
        for rows in [&request.centers, &request.radii, &request.center_meshes,
            &request.radius_meshes, &request.envelopes] {
            for row in rows {
                add_bits(&mut temporary_bits, rat_slice_bits(row)?)?;
            }
        }
        for row in forcing { add_bits(&mut temporary_bits, rat_slice_bits(row)?)?; }
        add_bits(&mut temporary_bits, rat_slice_bits(raw_basis_units)?)?;
        for column in columns { add_bits(&mut temporary_bits, column.stored_bits()?)?; }
        let image = realization.advance(&request)?;
        add_bits(&mut temporary_bits, realization.additional_bits()?)?;
        if image.centers.len() != columns.len() || image.radii.len() != columns.len() {
            return refuse("a realized conditional successor contains the complete native parameter population");
        }
        let mut output = Vec::with_capacity(columns.len());
        for (j, (center, radius)) in image.centers.iter().zip(&image.radii).enumerate() {
            if center.len() != dimension || radius.len() != dimension
                || center.iter().zip(&request.center_meshes[j]).any(|(x,q)| !(x/q).is_integer())
                || radius.iter().zip(&request.radius_meshes[j]).zip(&request.envelopes[j])
                    .any(|((e,q),bound)| e.is_negative() || !(e/q).is_integer() || e > bound)
            {
                return refuse("a realized finite successor preserves its exact meshes, nonnegative radius and declared envelope");
            }
            add_bits(&mut temporary_bits, rat_slice_bits(center)?)?;
            add_bits(&mut temporary_bits, rat_slice_bits(radius)?)?;
            let mut next = IntegralEndChange::from_result(&point.shape, IntegralVector::from_exact(center))?;
            next.radius = Some(IntegralVector::from_exact(radius));
            next.center_mesh = columns[j].center_mesh.clone();
            next.radius_mesh = columns[j].radius_mesh.clone();
            next.envelope = columns[j].envelope.clone();
            if let Some(ring) = tick.recorded {
                let center = next.decode();
                let error = rebase_center_from_values(&point.shape, radius)?;
                if center.resonators.get(ring).is_none_or(|r| r.iter().flatten().flatten().any(|x| !x.is_zero()))
                    || error.resonators.get(ring).is_none_or(|r| r.iter().flatten().flatten().any(|x| !x.is_zero()))
                {
                    return refuse("a realized conditional panel keeps the immutable recording material direction and radius exactly zero");
                }
            }
            add_bits(&mut temporary_bits, next.stored_bits()?)?;
            output.push(next);
        }
        self.transient_bits_peak.set(self.transient_bits_peak.get().max(temporary_bits));
        Ok(output)
    }

    pub(super) fn stored_bits(&self) -> Result<u64, HnnError> {
        let held = self.point.borrow();
        let Some(point) = held.as_ref() else {
            return Ok(0);
        };
        let mut bits = point.map.stored_bits().ok_or(HnnError::CountOverflow)?;
        if let Some(absolute_map) = &point.absolute_map {
            bits = bits
                .checked_add(absolute_map.stored_bits().ok_or(HnnError::CountOverflow)?)
                .ok_or(HnnError::CountOverflow)?;
        }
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

pub(super) fn shape_bits(shape: &EndChange) -> Result<u64, HnnError> {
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

fn rat_slice_bits(values: &[Rat]) -> Result<u64, HnnError> {
    values.iter().try_fold(0u64, |bits, value| {
        bits.checked_add(rat_bits(value)?)
            .ok_or(HnnError::CountOverflow)
    })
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
pub(super) fn operand_bits(ops: &Operands) -> Result<u64, HnnError> {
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
