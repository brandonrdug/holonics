//! The contact material's first variation through a bounded continuing current (Refs #73 #62).
//!
//! [agent-inferred] Recover the local tangent equations in `hnn/tests/port`, using the existing
//! junction, element, loaded solve and contact variation owners. The retained columns are
//! `EndChange`, not Words or source occurrences. For a later observed ratio the ordinary native
//! contact consumer reads `g = g_this_word + J_open^* mu_open`. This is a differential at one
//! material point. The continuing consumer binds the reached sum to the source-owned ContactCut
//! and rebases under its explicitly declared realized-factor-translation action. It claims no
//! learner-policy derivative or finite decrease of the historical comparison.
//!
//! The contact forcing freezes its implicit constitutive defect at the actually
//! rounded midpoint. With `e = rho_before - rho_after` and `zeta = Xhat*r + e`,
//! this is `Xhat*(dr - dM*zeta)`. Freezing OUTPUT error instead would require
//! `Xhat*(dr - dM*(zeta-e))`; the difference `Xhat*dM*e` is not suppressed or
//! claimed zero. Continuing primal solve feedback therefore grants no derivative
//! of the quantized/error-feedback recurrence. Returned conditional scope names
//! this existing point law, including on zero-radius representations.

use super::continuation::ContactCut;
use super::*;
use crate::hnn::constitution::{
    Constitution, FactorGradient, FactorStep, Family, JointDeltaUncertainty, LinearLocus,
    LinearStep, Locus, Reach,
};
use crate::hnn::field::ConstitutionRead;
use crate::hnn::port::Deposit;
use crate::hnn::propagation::transit_variation;
use crate::hnn::ratio::{HolonRatio, target_phases};
use crate::hnn::retention::Diamond;
use crate::holon::deposition::root_ceiling;
use crate::holon::variation::{ColumnError, ColumnLaw, TickColumns};
use integral::{IntegralEndChange, TickOperatorCache};

pub mod gain;
mod integral;
pub use integral::{ConditionalColumnImage, ConditionalColumnOperator, ConditionalColumnRealization,
    ConditionalColumnTick, SectionColumnPanel, SectionOperatorFamily};
mod rebase;
mod coupled;
pub use coupled::CoupledWorldVariationReading;
pub mod region;
pub mod ring;

/// The parameter family whose first variation the current carries. A realized translation
/// holds the actually applied factor increments as exterior controls: P = I. It differentiates
/// neither observation selection nor the learner's dyadic/quotient/rounding decisions. The
/// contemporary normalization and unresolved factor material stay in Constitution as values;
/// no derivative of that policy or of a never-rounded learner is asserted.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ContactVariationAction {
    FixedMaterial,
    RealizedFactorTranslation,
}

/// The differential read by the continuing contact columns. On a lattice Word it is the
/// executed solved coefficients and junction weights, with each transient split read as the
/// identity. It differentiates neither a quantizer nor the algorithm selecting/refining a solve.
/// The primal Word still executes and accounts for every chart and split residual.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ContactLinearization {
    Exact,
    ExecutedStraightThrough(crate::hnn::chart::WordLattice),
}

/// What the comparison's stream gain bounds. Neither variant gives a historical finite-decrease
/// verdict; the executed variant also confers no native material-ray witness.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ContactStreamScope {
    ExactUnrecorded,
    ExecutedLinear {
        word_lattice: Option<crate::hnn::chart::WordLattice>,
        recorded: Option<usize>,
        recording_lattice: Option<Lattice>,
    },
}

/// The exact metric operands of one reached family. The opening columns use the native wave
/// coordinates (s,a,u/(hG),w/G,u_R/(hY),w_R/Y); their dual uses the reciprocal units. These are
/// current first-variation readings, not reconstructed energies of a previous passage or a
/// Gauss--Newton Hessian of the historical score. The native factor statistic adds the current
/// feature energy and this declared opening-column squared norm. Its covector ceiling covers
/// the current solved transit RHS and the opening dual's l1 norm in that same chart.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReachedContactMetric {
    pub contact: usize,
    pub family: Family,
    pub within_word_energy: Rat,
    pub within_word_covector: Rat,
    pub opening_column_power: Rat,
    pub opening_dual_bound: Rat,
    /// The loaded finite gain `κ²_a` of this contact's solved right-hand-side stream to the compared
    /// stations (`LoadedSpanReading::gain`), whose transpose bounds the covector ceiling.
    pub stream_gain: Rat,
    pub stream_scope: ContactStreamScope,
    /// `‖g‖²`: the comparison covector's exact squared length.
    pub covector_squared: Rat,
}

/// Exact resource admission, supplied before the first passage. Counts concern ratios and
/// column-ticks; the external admission queue also measures CPU, wall and resident memory.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VariationBudget {
    pub ratios: usize,
    pub bits: u64,
    pub column_ticks: usize,
}

/// A raw producing Gram-factor coordinate. Families 0/1/2 are C/K/D, respectively.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ContactCoordinate {
    pub contact: usize,
    pub family: usize,
    pub row: usize,
    pub column: usize,
}

/// The actual work/storage read, separate from the unchanged physical energy receipts.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VariationReading {
    pub parameters: usize,
    pub state_coordinates: usize,
    pub retained_ratios: usize,
    pub retained_bits: u64,
    pub column_ticks: usize,
    /// Exact native-basis images used to build the one-point homogeneous integer operator cache.
    /// This is setup/coefficient work, separate from physical contact-column ticks.
    pub operator_basis_evaluations: usize,
    /// Peak exact bits held by the one-point compiled operator and its complete stamp.
    pub operator_cache_bits_peak: u64,
    pub words: usize,
    pub next_tick: usize,
}

/// A declared finite differential future for one native Word domain. The state quanta are in
/// the chart's ordered EndChange coordinates; raw units are in ContactCoordinate order, and the
/// positive dimensionless grain multiplies their quotient to form each actual state mesh. Each
/// column has its own complete shaped radius envelope. This bounds only the differential error;
/// it is not an amplitude or numerator-width bound. The policy is opt-in; absence means exact N/D.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FiniteContactErrorFuture {
    /// Dimensionless differential grain multiplying the unchanged state/raw reference mesh.
    pub differential_grain: Rat,
    pub state_quantum: Vec<Rat>,
    pub raw_basis_units: Vec<Rat>,
    pub envelopes: Vec<EndChange>,
    pub recording_ring: Option<usize>,
}

/// The native state quantum and raw-factor reference units for one actual Word domain. The
/// finite differential grain multiplies their quotient but never changes either reference unit.
pub(crate) fn native_finite_error_reference_units(
    word: &Word<'_>,
    producing: &Constitution,
    coordinates: &[ContactCoordinate],
    opening: &EndChange,
) -> Result<(Vec<Rat>, Vec<Rat>), HnnError> {
    let native_lattice = word
        .operands()
        .lattice()
        .copied()
        .ok_or(HnnError::Unadmitted {
            reason: "a finite error future binds the actual native Word state lattice",
        })?;
    let state_quantum = dual_scales(word.operands(), opening)
        .into_iter()
        .map(|scale| native_lattice.transient().unit() * scale)
        .collect();
    let raw_basis_units = coordinates
        .iter()
        .map(|coordinate| {
            producing
                .lattice(Locus::Channel(coordinate.contact))
                .map(|lattice| lattice.unit())
        })
        .collect::<Result<Vec<_>, _>>()?;
    Ok((state_quantum, raw_basis_units))
}

/// One contemporary material identity and its forward differential, with no past Word.
/// The equality operand is solely an identity check, never used to replay a prior trajectory.
/// Its duplicate exact bits are counted. Zero initial columns mean a fixed prospective initial
/// configuration even when the actual current is nonzero; no earlier derivative is asserted.
#[derive(Clone, Debug)]
pub struct HeldContactVariation {
    producing: Constitution,
    references: Vec<Rat>,
    /// The live columns, one owner ([`TickColumns`]): the coordinates are its directions.
    columns: TickColumns<ContactCoordinate, IntegralEndChange>,
    budget: VariationBudget,
    reading: VariationReading,
    action: ContactVariationAction,
    linearization: ContactLinearization,
    finite_error_future: Option<FiniteContactErrorFuture>,
    /// One immutable same-law numerical family, admitted with the contemporary future.
    /// Every use checks actual coefficients/recording/full shape and both pump phases.
    section_operator_family: Option<Arc<SectionOperatorFamily>>,
    /// The actual World state sensitivity at the same prospective origin and raw
    /// parameter order. Ordinary native-only consumers cannot discard this owner.
    world_future: Option<crate::hnn::physical::action::ProspectiveWorldFuture>,
    /// Fresh current World chart recoveries required by the outer ACK metadata transition.
    world_chart_recoveries: usize,
}

/// The transient comparison through the held material and actual carried current. Both terms
/// have the ratio-gradient sign; the negative is the descent direction. Only its producing
/// Word can bind the combined covector to a ContactCut. The native proposal/storage gates do
/// not certify finite decrease of the historical comparison that reached this differential.
#[derive(Debug)]
pub struct HeldContactComparison {
    pub producing_commit: u64,
    pub coordinates: Vec<ContactCoordinate>,
    pub ratio: HolonRatio,
    pub within_word: Vec<Rat>,
    pub carried: Vec<Rat>,
    pub total: Vec<Rat>,
    pub within_word_radius: Vec<Rat>,
    pub carried_radius: Vec<Rat>,
    pub total_radius: Vec<Rat>,
    pub reading: VariationReading,
    pub metric: Vec<ReachedContactMetric>,
    pub action: ContactVariationAction,
    /// Indices in this same ratio's station partition, in receiving-normal sample order.
    /// A zero feature/covector is not silently assigned another arrival's clock.
    pub receiving_stations: Vec<usize>,
    pub(crate) reaction: Option<(ContactCut, Deposit)>,
}

fn refuse<T>(reason: &'static str) -> Result<T, HnnError> {
    Err(HnnError::Unadmitted { reason })
}

impl From<ColumnError> for HnnError {
    fn from(error: ColumnError) -> Self {
        match error {
            ColumnError::Population {
                directions,
                columns,
            } => HnnError::Shape {
                what: "one tangent column per contact coordinate",
                expected: directions,
                found: columns,
            },
            ColumnError::TickCount => HnnError::CountOverflow,
        }
    }
}

fn values(change: &EndChange) -> impl Iterator<Item = &Rat> {
    change
        .storage
        .iter()
        .chain(change.arrivals.iter().flatten())
        .chain(change.states.iter().flatten())
        .chain(change.resonators.iter().flatten().flatten())
        .flatten()
}

/// The column of the same shape and pump frame with every value zero: the opening-state population's
/// template (the held comparison's live-columns record §3).
fn zeroed(column: &EndChange) -> EndChange {
    let zero = |v: &Vec<Rat>| vec![Rat::zero(); v.len()];
    let pair = |[a, b]: &[Vec<Rat>; 2]| [zero(a), zero(b)];
    EndChange {
        storage: column.storage.iter().map(zero).collect(),
        arrivals: column.arrivals.iter().map(pair).collect(),
        states: column.states.iter().map(pair).collect(),
        resonators: column
            .resonators
            .iter()
            .map(|r| r.as_ref().map(pair))
            .collect(),
        resonator_phases: column.resonator_phases.clone(),
    }
}

/// The wave chart's dual scale of each coordinate of `shape`, in [`values`] order: 1 on storage and
/// arrivals, `hG` and `G` on a contact's displacement and rate, `hY` and `Y` on a loaded ring's.
fn dual_scales(ops: &Operands, shape: &EndChange) -> Vec<Rat> {
    let mut scales = Vec::new();
    for wave in &shape.storage {
        scales.extend(vec![integer(1); wave.len()]);
    }
    for [from, to] in &shape.arrivals {
        scales.extend(vec![integer(1); from.len() + to.len()]);
    }
    for ([u, w], contact) in shape.states.iter().zip(ops.contacts()) {
        let [_, u_scale, w_scale] = contact.wave_scales(ops.step());
        scales.extend(vec![u_scale; u.len()]);
        scales.extend(vec![w_scale; w.len()]);
    }
    // Every declared loaded state keeps its place in the order; one with no loaded law reads zero.
    for (g, state) in shape.resonators.iter().enumerate() {
        if let Some([u, w]) = state {
            let (hy, y) = match ops.resonators().get(g).and_then(Option::as_ref) {
                Some(law) => (ops.step() * law.admittance(), law.admittance().clone()),
                None => (Rat::zero(), Rat::zero()),
            };
            scales.extend(vec![hy; u.len()]);
            scales.extend(vec![y; w.len()]);
        }
    }
    scales
}

fn factors(theta: &Constitution, a: usize) -> [&ExactRatMatrix; 3] {
    [
        theta.contact_storage(a),
        theta.contact_stiffness(a),
        theta.contact_dissipation(a),
    ]
}

pub(super) fn admit(ops: &Operands) -> Result<(), HnnError> {
    if ops
        .resonators()
        .iter()
        .flatten()
        .any(|r| r.material().saturation().is_some())
    {
        return refuse(
            "the held contact variation requires a linear tick: a saturating resonator supplies its own tangent",
        );
    }
    Ok(())
}

/// Common first-scope source-ingress admission, required even with no differential future.
/// Optional J transport cannot widen the physical frame/operator law of this boundary.
pub(crate) fn admit_recorded_source_coefficients(before: &Operands, after: &Operands)
    -> Result<(), HnnError>
{
    if !rebase::same_executed_coefficients(before, after)?
        || after.resonators().iter().flatten().any(|r|
            r.material().pump().is_some() || r.schedule().is_some())
    {
        return refuse("native source ingress preserves its actual unpumped executed coefficients and frame with or without a response scope");
    }
    admit(before)?;
    Ok(())
}

/// Positive coordinate norm in the same wave chart used by the native loaded certificate (its dual
/// chart is where the opening dual's ceiling is read). The discrete pump tags carry the frame; they
/// are not squared state entries.
fn opening_power(ops: &Operands, column: &EndChange) -> Result<Rat, HnnError> {
    let mut power: Rat = column
        .storage
        .iter()
        .flatten()
        .chain(column.arrivals.iter().flatten().flatten())
        .map(|x| x * x)
        .sum();
    for (state, contact) in column.states.iter().zip(ops.contacts()) {
        let scales = [
            ops.step() * contact.conductance(),
            contact.conductance().clone(),
        ];
        for (xs, scale) in state.iter().zip(scales) {
            power += xs.iter().map(|x| (x / &scale) * (x / &scale)).sum::<Rat>();
        }
    }
    for (state, law) in column.resonators.iter().zip(ops.resonators()) {
        if let (Some(state), Some(law)) = (state, law) {
            let scales = [ops.step() * law.admittance(), law.admittance().clone()];
            for (xs, scale) in state.iter().zip(scales) {
                power += xs.iter().map(|x| (x / &scale) * (x / &scale)).sum::<Rat>();
            }
        }
    }
    Ok(power)
}

impl HeldContactVariation {
    pub(crate) fn begin(
        field: &Field,
        theta: &Constitution,
        current: &Current,
        carry: Option<&ReceptionCarry>,
        budget: VariationBudget,
    ) -> Result<Self, HnnError> {
        let ops = Operands::exact_at_cut(field, theta, current)?;
        Self::begin_on_operands(field, theta, carry, budget, &ops)
    }

    /// Open zero contact columns at the actual unrun producing Word. This binds the declared
    /// differential to its executed coefficients and lattice; the exact constructor is an oracle
    /// specialization and does not substitute exact inverses for a charted producer.
    pub(crate) fn begin_on_word(
        word: &Word<'_>,
        budget: VariationBudget,
        action: ContactVariationAction,
    ) -> Result<Self, HnnError> {
        if word.ticks() != 0 || word.is_ended() {
            return refuse("contact columns begin at their actual unrun producing Word");
        }
        let (theta, _, _, _) = word.native_source.as_ref().ok_or(HnnError::Unadmitted {
            reason: "contact columns bind the native Word's actual source and material producer",
        })?;
        let carry = word.reception_end()?;
        let mut held =
            Self::begin_on_operands(word.field, theta, Some(&carry), budget, word.operands())?;
        held.action = action;
        held.read_bits()?;
        Ok(held)
    }

    /// A new prospective domain at the retained canonical configuration, using the actual
    /// zero-tick recorded opener only as its coefficient/phase authority. The opening's rounded
    /// representative is not the initial point. This asserts no derivative of an earlier passage
    /// and no fixed-momentum derivative: initial configuration columns are exactly zero.
    pub(crate) fn begin_on_canonical_word(
        word: &Word<'_>,
        canonical: &ReceptionCarry,
        budget: VariationBudget,
        action: ContactVariationAction,
    ) -> Result<Self, HnnError> {
        if word.ticks() != 0 || word.is_ended() || word.opened_at() != canonical.ticks
            || word.recording.is_none() || word.opened_on.is_some()
        {
            return refuse("a prospective recorded response starts at its actual zero-tick canonical crossing");
        }
        let (theta, current, _, _) = word.native_source.as_ref().ok_or(HnnError::Unadmitted {
            reason: "a prospective recorded response uses its actual source/material producer",
        })?;
        word.recorded_source_operand()?.admit(word.field, theta, current,
            &word.recording_carry()?, canonical)?;
        let mut held = Self::begin_on_operands(word.field, theta, Some(canonical), budget, word.operands())?;
        held.action = action;
        held.read_bits()?;
        Ok(held)
    }

    fn begin_on_operands(
        field: &Field,
        theta: &Constitution,
        carry: Option<&ReceptionCarry>,
        budget: VariationBudget,
        ops: &Operands,
    ) -> Result<Self, HnnError> {
        admit(ops)?;
        if (0..field.contacts().len()).any(|a| {
            theta.contact_stiffness_signature(a).is_some()
                || theta.contact_surface_storage(a).is_some()
        }) {
            return refuse("the first held contact variation admits unsigned Gram contacts only");
        }
        let mut coordinates = Vec::new();
        for a in 0..field.contacts().len() {
            if theta.released().contains(&Locus::Channel(a)) {
                continue;
            }
            for (family, factor) in factors(theta, a).into_iter().enumerate() {
                for row in 0..factor.rows() {
                    for column in 0..factor.columns() {
                        coordinates.push(ContactCoordinate {
                            contact: a,
                            family,
                            row,
                            column,
                        });
                    }
                }
            }
        }
        if coordinates.is_empty() {
            return refuse("a held variation has an unreleased contact coordinate");
        }
        let mut zero = EndChange::rest(field, &ops);
        let next_tick = carry.map_or(0, |c| c.ticks);
        if let Some(carry) = carry {
            if !carry.fits(field) {
                return refuse("the held variation begins at the actual full carried shape");
            }
            for (a, contact) in ops.contacts().iter().enumerate() {
                if contact.forms().0.apply(&carry.change.states[a][1])? != carry.momenta[a] {
                    return refuse(
                        "the held variation begins with Cw equal to its actual canonical momentum",
                    );
                }
            }
            for (g, resonator) in ops.resonators().iter().enumerate() {
                match (
                    resonator,
                    &carry.change.resonators[g],
                    &carry.resonator_momenta[g],
                ) {
                    (Some(r), Some([_, w]), Some(pi))
                        if r.material().forms().0.apply(w)? == *pi
                            && carry.change.resonator_phases[g]
                                == Some(r.phase_at(next_tick.saturating_sub(1))) => {}
                    (None, None, None) => {}
                    _ => {
                        return refuse(
                            "the held variation begins with the full matched loaded momentum",
                        );
                    }
                }
            }
            zero.resonator_phases = carry.change.resonator_phases.clone();
        }
        let state_coordinates = values(&zero).count();
        let retained_ratios = state_coordinates
            .checked_mul(coordinates.len())
            .ok_or(HnnError::CountOverflow)?;
        if retained_ratios > budget.ratios {
            return refuse("the held contact variation exceeds its predeclared ratio allocation");
        }
        let references: Vec<_> = ops
            .contacts()
            .iter()
            .map(|a| a.conductance().clone())
            .collect();
        if carry.is_some_and(|c| c.conductances != references) {
            return refuse("the held variation begins in the actual unchanged contact reference");
        }
        let parameters = coordinates.len();
        let mut retained = Self {
            producing: theta.clone(),
            references,
            columns: TickColumns::new(
                coordinates,
                vec![IntegralEndChange::encode(&zero); parameters],
            )?,
            budget,
            reading: VariationReading {
                parameters,
                state_coordinates,
                retained_ratios,
                retained_bits: 0,
                column_ticks: 0,
                operator_basis_evaluations: 0,
                operator_cache_bits_peak: 0,
                words: 0,
                next_tick,
            },
            action: ContactVariationAction::FixedMaterial,
            linearization: ops.lattice().copied().map_or(
                ContactLinearization::Exact,
                ContactLinearization::ExecutedStraightThrough,
            ),
            finite_error_future: None,
            section_operator_family: None,
            world_future: None,
            world_chart_recoveries: 0,
        };
        retained.read_bits()?;
        Ok(retained)
    }

    pub fn reading(&self) -> &VariationReading {
        &self.reading
    }
    pub fn coordinates(&self) -> &[ContactCoordinate] {
        self.columns.directions()
    }
    pub fn action(&self) -> ContactVariationAction {
        self.action
    }
    pub fn linearization(&self) -> ContactLinearization {
        self.linearization
    }

    /// The actual retained opt-in error domain; absence is exact representation.
    pub fn finite_error_future(&self) -> Option<&FiniteContactErrorFuture> {
        self.finite_error_future.as_ref()
    }

    pub(crate) fn finite_error_reference_units(
        &self,
        word: &Word<'_>,
    ) -> Result<(Vec<Rat>, Vec<Rat>), HnnError> {
        let opening = self.opened(word)?;
        let opening = opening.first().ok_or(HnnError::Unadmitted {
            reason: "a finite error future has its actual opening shape",
        })?;
        native_finite_error_reference_units(word, &self.producing, self.coordinates(), opening)
    }

    /// Admit one explicitly finite, full-shaped differential future. The exact policy remains
    /// the default. State and raw-coordinate units are separate typed inputs; the resulting
    /// per-column mesh is `differential_grain * state_quantum_i / |raw_basis_unit_j|`.
    pub(crate) fn with_finite_error_future(
        mut self,
        word: &Word<'_>,
        state_quantum: Vec<Rat>,
        raw_basis_units: Vec<Rat>,
        differential_grain: Rat,
        envelopes: Vec<EndChange>,
        recording_ring: Option<usize>,
    ) -> Result<Self, HnnError> {
        if self.finite_error_future.is_some() {
            return refuse(
                "a finite differential future is issued once at its actual source opening",
            );
        }
        // Validate this actual opening through its owner, but keep the canonical point columns
        // below. `opened_packed` is the sole owner that applies source Pi to center and radius.
        let opened = self.opened(word)?;
        let point_columns = self
            .columns
            .columns()
            .iter()
            .map(IntegralEndChange::decode)
            .collect::<Vec<_>>();
        if opened.len() != point_columns.len()
            || opened
                .iter()
                .zip(&point_columns)
                .any(|(opening, point)| !integral::same_shape(opening, point))
        {
            return refuse(
                "finite policy installation preserves its actual canonical point and opened shape",
            );
        }
        let opening = point_columns.first().ok_or(HnnError::Unadmitted {
            reason: "a finite differential future has its existing canonical point columns",
        })?;
        let state_len = values(opening).count();
        let (expected_state_quantum, expected_raw_units) = native_finite_error_reference_units(
            word,
            &self.producing,
            self.coordinates(),
            opening,
        )?;
        if state_quantum.len() != state_len
            || raw_basis_units.len() != self.columns.directions().len()
            || envelopes.len() != self.columns.directions().len()
            || !differential_grain.is_positive()
            || state_quantum.iter().any(|x| !x.is_positive())
            || raw_basis_units.iter().any(|x| !x.is_positive())
            || state_quantum != expected_state_quantum
            || envelopes.iter().any(|e| !integral::same_shape(e, opening))
            || envelopes.iter().any(|e| values(e).any(Rat::is_negative))
        {
            return refuse(
                "a finite differential future binds positive typed state/raw units and one complete nonnegative envelope per raw coordinate",
            );
        }
        if recording_ring.is_some_and(|ring| {
            word.recording.as_ref().map(|recording| recording.ring) != Some(ring)
                || envelopes.iter().any(|e| {
                    e.resonators
                        .get(ring)
                        .and_then(Option::as_ref)
                        .is_some_and(|state| state.iter().flatten().any(|x| !x.is_zero()))
                })
        }) {
            return refuse(
                "the finite differential future has zero radius on the immutable recording fibre",
            );
        }
        if recording_ring.is_none() && word.recording.is_some() {
            return refuse("a recorded source opening binds its actual immutable recording ring");
        }
        let mut next = self.clone();
        let mut packed = Vec::with_capacity(opened.len());
        for (index, center) in point_columns.iter().enumerate() {
            let mesh = state_quantum
                .iter()
                .map(|q| &differential_grain * q / &raw_basis_units[index])
                .collect::<Vec<_>>();
            let envelope = values(&envelopes[index]).cloned().collect::<Vec<_>>();
            packed.push(
                IntegralEndChange::encode(center).with_finite_policy(&mesh, &mesh, &envelope)?,
            );
        }
        next.columns.set(packed)?;
        // Admission is tested after the actual source opening has applied its projection to
        // both quantized center and radius. Erased point coordinates remain owned unchanged.
        let _ = next.opened_packed(word)?;
        let finite_ratios = next.retained_ratio_extent(true)?;
        if finite_ratios > next.budget.ratios {
            return refuse(
                "the finite center, radius, meshes, envelope and typed units fit the predeclared ratio allocation",
            );
        }
        next.reading.retained_ratios = finite_ratios;
        next.finite_error_future = Some(FiniteContactErrorFuture {
            differential_grain,
            state_quantum,
            raw_basis_units,
            envelopes,
            recording_ring,
        });
        next.read_bits()?;
        Ok(next)
    }
    pub(crate) fn with_realized_translations(mut self) -> Result<Self, HnnError> {
        self.action = ContactVariationAction::RealizedFactorTranslation;
        self.read_bits()?;
        Ok(self)
    }
    /// Current full-state columns, not a history. Discrete phase tags are the primal tags.
    pub fn columns(&self) -> Vec<EndChange> {
        self.columns
            .columns()
            .iter()
            .map(IntegralEndChange::decode)
            .collect()
    }

    /// Outward radius coordinates paired with [`Self::columns`]. Empty/zero for the exact mode.
    pub fn column_radii(&self) -> Vec<Vec<Rat>> {
        self.columns
            .columns()
            .iter()
            .map(IntegralEndChange::decoded_radius)
            .collect()
    }

    pub(crate) fn matches(&self, theta: &Constitution, carry: &ReceptionCarry) -> bool {
        theta == &self.producing
            && carry.ticks == self.reading.next_tick
            && carry.conductances == self.references
            && self
                .columns
                .columns()
                .iter()
                .all(|chi| chi.shape.resonator_phases == carry.change.resonator_phases)
    }

    pub(crate) fn admit_ticks(&self, ticks: usize) -> Result<(), HnnError> {
        let count = ticks
            .checked_mul(self.columns.directions().len())
            .and_then(|n| n.checked_add(self.reading.column_ticks))
            .ok_or(HnnError::CountOverflow)?;
        if count > self.budget.column_ticks {
            return refuse("the held variation exceeds its predeclared column-tick domain");
        }
        Ok(())
    }

    fn read_bits(&mut self) -> Result<(), HnnError> {
        self.read_bits_with_extra(0)
    }

    /// The native finite codec and the exact World carrier have different resident
    /// representations. Only native columns gain mesh/envelope/typed-unit storage.
    /// The World owner already counts both complete frames, maps and Xi/E exactly.
    fn retained_ratio_extent(&self, finite: bool) -> Result<usize, HnnError> {
        let native = self.reading.parameters
            .checked_mul(self.reading.state_coordinates)
            .ok_or(HnnError::CountOverflow)?;
        let native = if finite {
            native.checked_mul(6)
                .and_then(|n| n.checked_add(self.reading.state_coordinates))
                .and_then(|n| n.checked_add(self.reading.parameters))
                .and_then(|n| n.checked_add(1))
                .ok_or(HnnError::CountOverflow)?
        } else { native };
        let world = self.world_future.as_ref()
            .map(|world| world.reading().map(|r| r.retained_ratios))
            .transpose()?.unwrap_or(0);
        native.checked_add(world).ok_or(HnnError::CountOverflow)
    }

    fn read_bits_with_extra(&mut self, extra: u64) -> Result<(), HnnError> {
        self.reading.operator_cache_bits_peak = self.reading.operator_cache_bits_peak.max(extra);
        self.reading.retained_ratios = self.retained_ratio_extent(self.finite_error_future.is_some())?;
        if self.reading.retained_ratios > self.budget.ratios {
            return refuse("the native representation and complete World carrier fit their declared ratio domain");
        }
        let mut bits = self.producing.exact_bits();
        let cache_metadata = cache_peak_metadata_bits(self.reading.operator_cache_bits_peak)?;
        for value in &self.references {
            bits = bits
                .checked_add(value.numer().bits())
                .and_then(|n| n.checked_add(value.denom().bits()))
                .ok_or(HnnError::CountOverflow)?;
        }
        for column in self.columns.columns() {
            bits = bits
                .checked_add(column.stored_bits()?)
                .ok_or(HnnError::CountOverflow)?;
        }
        if let Some(world)=&self.world_future {
            bits=bits.checked_add(world.stored_bits()?).ok_or(HnnError::CountOverflow)?;
        }
        if let Some(family)=&self.section_operator_family {
            bits=bits.checked_add(family.stored_bits()?).ok_or(HnnError::CountOverflow)?;
        }
        if let Some(policy) = &self.finite_error_future {
            for envelope in &policy.envelopes {
                bits = bits
                    .checked_add(integral::shape_bits(&envelope)?)
                    .ok_or(HnnError::CountOverflow)?;
            }
            for value in std::iter::once(&policy.differential_grain)
                .chain(&policy.state_quantum)
                .chain(&policy.raw_basis_units)
                .chain(policy.envelopes.iter().flat_map(values))
            {
                bits = bits
                    .checked_add(value.numer().bits())
                    .and_then(|n| n.checked_add(value.denom().bits()))
                    .ok_or(HnnError::CountOverflow)?;
            }
            if let Some(ring) = policy.recording_ring {
                bits = bits
                    .checked_add(u64::from(usize::BITS - ring.leading_zeros()))
                    .ok_or(HnnError::CountOverflow)?;
            }
        }
        // Numerical metadata as exact integer readings; heap capacity/allocations remain
        // a separate measured peak resident set, not inferred from this bit count.
        for value in self
            .columns
            .columns()
            .iter()
            .flat_map(|chi| chi.shape.resonator_phases.iter().flatten())
            .copied()
            .chain(
                self.columns
                    .directions()
                    .iter()
                    .flat_map(|c| [c.contact, c.family, c.row, c.column]),
            )
            .chain([
                self.reading.parameters,
                self.reading.state_coordinates,
                self.reading.retained_ratios,
                self.reading.column_ticks,
                self.reading.operator_basis_evaluations,
                self.reading.words,
                self.reading.next_tick,
                self.world_chart_recoveries,
                match self.action {
                    ContactVariationAction::FixedMaterial => 0,
                    ContactVariationAction::RealizedFactorTranslation => 1,
                },
                match self.linearization {
                    ContactLinearization::Exact => 0,
                    ContactLinearization::ExecutedStraightThrough(_) => 1,
                },
            ])
            .chain(match self.linearization {
                ContactLinearization::Exact => Vec::new(),
                ContactLinearization::ExecutedStraightThrough(lattice) => vec![
                    lattice.chart_exponent() as usize,
                    lattice.target_exponent() as usize,
                    lattice.transient_exponent() as usize,
                ],
            })
        {
            bits = bits
                .checked_add(u64::from(usize::BITS - value.leading_zeros()))
                .ok_or(HnnError::CountOverflow)?;
        }
        bits = bits
            .checked_add(cache_metadata)
            .ok_or(HnnError::CountOverflow)?;
        let admitted_bits = admitted_bit_total(bits, extra)?;
        self.reading.retained_bits = bits;
        if !exact_budget_fits(bits, extra, self.budget.bits)? {
            return refuse("the held contact variation exceeded its fixed exact-bit budget");
        }
        debug_assert!(admitted_bits <= self.budget.bits);
        Ok(())
    }

    /// At the same material/reference the momentum identity dπ=dC w+C dw makes crossing
    /// identity on dw, including a compatible singular C. A source-received opening replaces
    /// source storage: Pi_int chi, with dI_source=0 for these contact-only coordinates. A native
    /// contact continuation has no new source imposition and preserves those carried columns.
    pub(crate) fn opened(&self, word: &Word<'_>) -> Result<Vec<EndChange>, HnnError> {
        let (theta, _, _, _) = word.native_source.as_ref().ok_or(HnnError::Unadmitted {
            reason: "a held material differential consumes the actual native source producer",
        })?;
        admit(word.operands())?;
        let linearization = word.operands().lattice().copied().map_or(
            ContactLinearization::Exact,
            ContactLinearization::ExecutedStraightThrough,
        );
        if theta != &self.producing
            || linearization != self.linearization
            || word.opened_at() != self.reading.next_tick
            || word
                .operands()
                .contacts()
                .iter()
                .map(|a| a.conductance())
                .ne(self.references.iter())
            || word.is_ended()
            || word.fields.len() != word.ticks()
        {
            return refuse(
                "the continuing variation keeps its exact material, reference, clock and complete-tick domain",
            );
        }
        let mut columns: Vec<_> = self
            .columns
            .columns()
            .iter()
            .map(IntegralEndChange::decode)
            .map(|chi| match word.opened_on.as_ref() {
                Some(WordOpening::Received {
                    absorption: Absorption::Complete,
                    ..
                }) => zeroed(&chi),
                Some(WordOpening::Received {
                    absorption: Absorption::Nothing,
                    ..
                }) if word.recording.is_some() => {
                    let ring = word.recording.as_ref().expect("matched above").ring;
                    let recorded_storage = chi.storage[ring].clone();
                    let mut interior = interior_of(word.field, chi);
                    interior.storage[ring] = recorded_storage;
                    interior
                }
                Some(_) => interior_of(word.field, chi),
                None => chi,
            })
            .collect();
        for chi in &mut columns {
            if let Some(recording) = &word.recording
                && chi.resonators[recording.ring]
                    .iter()
                    .flatten()
                    .flatten()
                    .any(|value| !value.is_zero())
            {
                return refuse(
                    "the immutable recording trajectory has zero contact-material direction",
                );
            }
            for (g, resonator) in word.operands.resonators().iter().enumerate() {
                if let Some(resonator) = resonator {
                    let phase = resonator.phase_at(word.opened_at.saturating_sub(1));
                    if chi.resonator_phases[g] != Some(phase) {
                        return refuse(
                            "the carried first variation keeps the actual previous pump phase",
                        );
                    }
                }
            }
        }
        Ok(columns)
    }

    fn opened_packed(&self, word: &Word<'_>) -> Result<Vec<IntegralEndChange>, HnnError> {
        // Run the complete existing opening admission before transporting the radius. This keeps
        // its source, material, phase and immutable-recording guards as the authority.
        let centers = self.opened(word)?;
        let mut packed = Vec::with_capacity(centers.len());
        for (source, center) in self.columns.columns().iter().zip(&centers) {
            let mut ones = source.shape.clone();
            for value in rebase::values_mut(&mut ones) {
                *value = integer(1);
            }
            let mask = match word.opened_on.as_ref() {
                Some(WordOpening::Received {
                    absorption: Absorption::Complete,
                    ..
                }) => zeroed(&ones),
                Some(WordOpening::Received {
                    absorption: Absorption::Nothing,
                    ..
                }) if word.recording.is_some() => {
                    let ring = word.recording.as_ref().expect("guarded above").ring;
                    let mut interior = interior_of(word.field, ones);
                    interior.storage[ring].fill(integer(1));
                    interior
                }
                Some(_) => interior_of(word.field, ones),
                None => ones,
            };
            let current = source.projected(center, &mask)?;
            if let Some(recording) = &word.recording
                && current.decode().resonators[recording.ring]
                    .iter()
                    .flatten()
                    .flatten()
                    .any(|v| !v.is_zero())
            {
                return refuse(
                    "the immutable recording trajectory has zero contact-material direction",
                );
            }
            packed.push(current);
        }
        Ok(packed)
    }

    /// [definition; agent-inferred, October 11] **Run the Word with these columns advancing in its
    /// live tick.** The Word executes `ticks` full ticks from its unrun opening, and the columns
    /// follow each tick as it finishes ([`Word::run_live`], [`TickColumns::advance`]): the column at
    /// tick `t+1` is `J_(t+1) = T_t J_t + b_t` from that tick's own executed state and midpoint
    /// ([`ExecutedTick`]), overwritten in place, with the tick's primal states and midpoints never
    /// read back from the Word's record. `observe(tick, columns)` sees the columns entering each
    /// tick, before they advance through it; it writes only its own transient reading and changes
    /// no column. This is the one column transport of the held variation: the Word and the columns
    /// run together, so there is no second simulation of the physical passage and no per-occurrence
    /// replay of it.
    pub(crate) fn run_live(
        &self,
        word: &mut Word<'_>,
        ticks: usize,
        opened: &[EndChange],
        mut observe: impl FnMut(&ExecutedTick<'_>, &[EndChange]) -> Result<(), HnnError>,
    ) -> Result<Self, HnnError> {
        self.run_live_with(word, ticks, opened, &mut observe, |word, hook| {
            word.run_live(ticks, hook)
        })
    }

    /// Advance beside the same admitted pressure samples, through the recording's own staged
    /// tick hook. The recording lattice is independent of the Word's transient lattice; neither
    /// is removed from the primal passage. Only the material differential reads splits as identity.
    pub(crate) fn run_recorded_live(
        &self,
        word: &mut Word<'_>,
        wave: &crate::hnn::wave::MatchedWave,
        from: usize,
        ticks: usize,
        opened: &[EndChange],
        observe: impl FnMut(&ExecutedTick<'_>, &[EndChange]) -> Result<(), HnnError>,
    ) -> Result<Self, HnnError> {
        let end = from.checked_add(ticks).ok_or(HnnError::CountOverflow)?;
        if end > wave.samples().len() || word.recording.is_none() {
            return refuse(
                "recorded contact columns consume a bound recording's declared pressure extent",
            );
        }
        self.run_live_with(word, ticks, opened, observe, |word, hook| {
            for sample in from..end {
                word.receive_recorded_with(wave, sample, Some(&mut *hook))?;
            }
            Ok(())
        })
    }

    /// Continue the recording under its explicitly declared free termination. No supplied
    /// pressure waveform is synthesized; the Word owns that boundary kind before movement.
    pub(crate) fn run_recorded_free_live(
        &self,
        word: &mut Word<'_>,
        ticks: usize,
        opened: &[EndChange],
        observe: impl FnMut(&ExecutedTick<'_>, &[EndChange]) -> Result<(), HnnError>,
    ) -> Result<Self, HnnError> {
        word.declare_recorded_free_termination()?;
        self.run_live_with(word, ticks, opened, observe, |word, hook| {
            for _ in 0..ticks {
                word.receive_recorded_free_with(Some(&mut *hook))?;
            }
            Ok(())
        })
    }

    /// Advance the same recorded tick law while exposing only the producing tick. The retained
    /// packed columns still advance and publish normally, but this callback's type cannot read a
    /// materialized state-column population.
    pub(crate) fn run_recorded_tick_only(
        &self,
        word: &mut Word<'_>,
        wave: &crate::hnn::wave::MatchedWave,
        from: usize,
        ticks: usize,
        opened: &[EndChange],
        observe: impl FnMut(&ExecutedTick<'_>) -> Result<(), HnnError>,
    ) -> Result<Self, HnnError> {
        let end = from.checked_add(ticks).ok_or(HnnError::CountOverflow)?;
        if end > wave.samples().len() || word.recording.is_none() {
            return refuse(
                "recorded tick-only contact transport consumes its bound pressure extent",
            );
        }
        self.run_live_tick_only(word, ticks, opened, observe, |word, hook| {
            for sample in from..end {
                word.receive_recorded_with(wave, sample, Some(&mut *hook))?;
            }
            Ok(())
        })
    }

    /// The tick-only consumer under the Word's declared free recording termination.
    pub(crate) fn run_recorded_free_tick_only(
        &self,
        word: &mut Word<'_>,
        ticks: usize,
        opened: &[EndChange],
        observe: impl FnMut(&ExecutedTick<'_>) -> Result<(), HnnError>,
    ) -> Result<Self, HnnError> {
        word.declare_recorded_free_termination()?;
        self.run_live_tick_only(word, ticks, opened, observe, |word, hook| {
            for _ in 0..ticks {
                word.receive_recorded_free_with(Some(&mut *hook))?;
            }
            Ok(())
        })
    }

    pub(crate) fn run_recorded_tick_only_realized(
        &self, word: &mut Word<'_>, ticks: usize, phases: &ReceivingPhases, opened: &[EndChange],
        input: Option<(&crate::hnn::wave::MatchedWave, usize)>,
        realization: &mut dyn ConditionalColumnRealization,
    ) -> Result<Self, HnnError> {
        if realization.realizes_physical_sections() {
            return self.run_recorded_physical_section(word,ticks,phases,opened,input,realization);
        }
        let end = input.map(|(wave, from)| {
            let end = from.checked_add(ticks).ok_or(HnnError::CountOverflow)?;
            if end > wave.samples().len() || word.recording.is_none() {
                return refuse("a realized blind passage consumes its actual bound pressure extent");
            }
            Ok(end)
        }).transpose()?;
        if input.is_none() { word.declare_recorded_free_termination()?; }
        self.run_live_with_column_realization_work(word, ticks, opened, |_| false,
            |_, _| Ok(0), |word, hook| {
                if let Some((wave, from)) = input {
                    for sample in from..end.expect("checked supplied span") {
                        word.receive_recorded_with(wave, sample, Some(&mut *hook))?;
                    }
                } else {
                    for _ in 0..ticks { word.receive_recorded_free_with(Some(&mut *hook))?; }
                }
                Ok(())
            }, Some(realization))
    }

    fn run_recorded_physical_section(&self,word:&mut Word<'_>,ticks:usize,phases:&ReceivingPhases,
        opened:&[EndChange],input:Option<(&crate::hnn::wave::MatchedWave,usize)>,
        realization:&mut dyn ConditionalColumnRealization)->Result<Self,HnnError> {
        let packet=self.recorded_physical_packet(word,ticks,phases,opened,input)?;
        self.execute_recorded_physical_packet(word,ticks,&packet,realization).map(|(next,_)|next)
    }

    fn recorded_physical_packet<'a>(&self,word:&mut Word<'a>,ticks:usize,phases:&ReceivingPhases,
        opened:&[EndChange],input:Option<(&crate::hnn::wave::MatchedWave,usize)>)
        ->Result<super::realization::PhysicalSectionPacket<'a>,HnnError> {
        if self.finite_error_future.is_none() || word.ticks()!=0 || opened!=self.opened(word)?.as_slice() {
            return refuse("a resident section starts at its own admitted finite native opening");
        }
        self.admit_ticks(ticks)?;
        let packed=self.opened_packed(word)?;
        if packed.iter().map(IntegralEndChange::decode).collect::<Vec<_>>()!=opened {
            return refuse("a resident section's packed and native opening centers agree");
        }
        let recorded=word.recording_carry()?.ring();
        let panel=SectionColumnPanel::mint(word.field,&self.producing,&word.operands,recorded,
            word.opened_at,ticks,self.columns.directions(),packed,
            &self.finite_error_future.as_ref().expect("checked policy").raw_basis_units,self.action,self.linearization,
            self.section_operator_family.as_ref())?;
        super::realization::PhysicalSectionPacket::mint(word,ticks,phases,input,panel)
    }

    fn execute_recorded_physical_packet(&self,word:&mut Word<'_>,ticks:usize,
        packet:&super::realization::PhysicalSectionPacket<'_>,realization:&mut dyn ConditionalColumnRealization)
        ->Result<(Self,Option<gain::StationSectionSamples>),HnnError> {
        let completed=(|| {
            // Compile/declare the actual backend workspace before admitting it. Preparation
            // performs no motion; its error is guarded by the same invalidation as execution.
            realization.prepare_physical_section(packet)?;
            // Admit the real packet and prepared backend before attempting device motion.
            let observer_work=packet.station_plan().map_or(0,|p|p.opening_work());
            let mut preflight=self.clone();
            preflight.reading.column_ticks=preflight.reading.column_ticks.checked_add(observer_work)
                .ok_or(HnnError::CountOverflow)?;
            let before_backend_bits=realization.additional_bits()?;
            preflight.read_bits_with_extra(packet.stored_bits()?.checked_add(self.reading.retained_bits)
                .and_then(|b|b.checked_add(before_backend_bits))
                .ok_or(HnnError::CountOverflow)?)?;
            let (image,samples)=if let Some(plan)=packet.station_plan() {
                let (image,samples)=realization.execute_physical_station_section(packet)?.into_parts();
                plan.validate_output(packet,&samples,&image.output)?;
                (image,Some(samples))
            } else { (realization.execute_physical_section(packet)?,None) };
            let samples_bits=samples.as_ref().map(gain::StationSectionSamples::stored_bits).transpose()?.unwrap_or(0);
            let columns=packet.panel().import(&image.output.columns)?;
            let mut next=self.clone();next.columns.set(columns)?;
            next.section_operator_family=Some(packet.panel().operator_family().clone());
            next.reading.column_ticks=next.reading.column_ticks.checked_add(
                ticks.checked_mul(self.columns.directions().len()).and_then(|n|n.checked_add(observer_work))
                    .ok_or(HnnError::CountOverflow)?)
                .ok_or(HnnError::CountOverflow)?;
            next.reading.words=next.reading.words.checked_add(1).ok_or(HnnError::CountOverflow)?;
            next.reading.next_tick=word.opened_at.checked_add(ticks).ok_or(HnnError::CountOverflow)?;
            next.reading.operator_basis_evaluations=next.reading.operator_basis_evaluations
                .checked_add(packet.panel().basis_evaluations()).ok_or(HnnError::CountOverflow)?;
            let backend_bits=realization.additional_bits()?;
            next.read_bits_with_extra(packet.stored_bits()?.checked_add(image.output.stored_bits()?)
                .and_then(|b|b.checked_add(samples_bits))
                .and_then(|b|b.checked_add(backend_bits))
                .and_then(|b|b.checked_add(self.reading.retained_bits))
                .ok_or(HnnError::CountOverflow)?)?;
            packet.import(word,image)?;
            Ok((next,samples))
        })();
        if completed.is_err() { realization.invalidate(); }
        completed
    }

    /// The same column law with the producing Word's own executor. A recorded consumer stages
    /// each actual pressure and calls its pressure-aware tick hook here; no pressure is synthesized
    /// by this owner. The executor must finish exactly the predeclared full ticks.
    pub(crate) fn run_live_with(
        &self,
        word: &mut Word<'_>,
        ticks: usize,
        opened: &[EndChange],
        mut observe: impl FnMut(&ExecutedTick<'_>, &[EndChange]) -> Result<(), HnnError>,
        execute: impl FnOnce(&mut Word<'_>, &mut TickHook<'_>) -> Result<(), HnnError>,
    ) -> Result<Self, HnnError> {
        self.run_live_with_observer_work(
            word,
            ticks,
            opened,
            |tick, columns| {
                observe(tick, columns)?;
                Ok(0)
            },
            execute,
        )
    }

    /// The same native/J executor, charging the transient observer's actual direction attempts
    /// at each executed tick. Observer refusals are handled by their owner; a failure of this
    /// executor (including the retained J's exact-bit/work admission) never becomes a completed
    /// passage. No transient observer count is added after the final retained-bit admission.
    pub(crate) fn run_live_with_observer_work(
        &self,
        word: &mut Word<'_>,
        ticks: usize,
        opened: &[EndChange],
        mut observe: impl FnMut(&ExecutedTick<'_>, &[EndChange]) -> Result<usize, HnnError>,
        execute: impl FnOnce(&mut Word<'_>, &mut TickHook<'_>) -> Result<(), HnnError>,
    ) -> Result<Self, HnnError> {
        self.run_live_with_column_demand_work(
            word,
            ticks,
            opened,
            |_| true,
            |tick, columns| {
                let packed = columns.ok_or(HnnError::Unadmitted {
                    reason: "the all-column observer receives its demanded full column population",
                })?;
                let decoded = packed
                    .iter()
                    .map(IntegralEndChange::decode)
                    .collect::<Vec<_>>();
                observe(tick, &decoded)
            },
            execute,
        )
    }

    /// A callback that consumes the actual tick only. Packed columns advance under the common
    /// law, while the callback has no route to decode or inspect them.
    pub(crate) fn run_live_tick_only(
        &self,
        word: &mut Word<'_>,
        ticks: usize,
        opened: &[EndChange],
        mut observe: impl FnMut(&ExecutedTick<'_>) -> Result<(), HnnError>,
        execute: impl FnOnce(&mut Word<'_>, &mut TickHook<'_>) -> Result<(), HnnError>,
    ) -> Result<Self, HnnError> {
        self.run_live_with_column_demand_work(
            word,
            ticks,
            opened,
            |_| false,
            |tick, _| {
                observe(tick)?;
                Ok(0)
            },
            execute,
        )
    }

    /// The same staged executor with a per-tick materialization demand. Packed columns always
    /// advance; decoding occurs only at a tick whose consumer explicitly demands a column read.
    fn run_live_with_column_demand_work(
        &self,
        word: &mut Word<'_>,
        ticks: usize,
        opened: &[EndChange],
        needs_columns: impl FnMut(&ExecutedTick<'_>) -> bool,
        observe: impl FnMut(
            &ExecutedTick<'_>,
            Option<&[IntegralEndChange]>,
        ) -> Result<usize, HnnError>,
        execute: impl FnOnce(&mut Word<'_>, &mut TickHook<'_>) -> Result<(), HnnError>,
    ) -> Result<Self, HnnError> {
        self.run_live_with_column_realization_work(word, ticks, opened, needs_columns, observe,
            execute, None)
    }

    fn run_live_with_column_realization_work(
        &self,
        word: &mut Word<'_>,
        ticks: usize,
        opened: &[EndChange],
        mut needs_columns: impl FnMut(&ExecutedTick<'_>) -> bool,
        mut observe: impl FnMut(&ExecutedTick<'_>, Option<&[IntegralEndChange]>) -> Result<usize, HnnError>,
        execute: impl FnOnce(&mut Word<'_>, &mut TickHook<'_>) -> Result<(), HnnError>,
        mut realization: Option<&mut dyn ConditionalColumnRealization>,
    ) -> Result<Self, HnnError> {
        if self.world_future.is_some() {
            return refuse("a coupled World future requires its actual post-Robin column executor");
        }
        if realization.is_some() && self.finite_error_future.is_none() {
            return refuse("a realized finite panel requires the already admitted native finite error future");
        }
        if opened.len() != self.columns.directions().len() {
            return refuse(
                "the contact column transport preserves its complete parameter population",
            );
        }
        if word.ticks() != 0 || opened != self.opened(word)?.as_slice() {
            return refuse(
                "the live columns follow the Word from its unrun opening, the held opening differential",
            );
        }
        let count = ticks
            .checked_mul(self.columns.directions().len())
            .ok_or(HnnError::CountOverflow)?;
        let column_ticks = self
            .reading
            .column_ticks
            .checked_add(count)
            .ok_or(HnnError::CountOverflow)?;
        if column_ticks > self.budget.column_ticks {
            return refuse("the held contact variation exceeds its fixed column-tick budget");
        }
        let mut next = self.clone();
        let packed_opening = self.opened_packed(word)?;
        if packed_opening
            .iter()
            .map(IntegralEndChange::decode)
            .collect::<Vec<_>>()
            != opened
        {
            return refuse(
                "the finite and exact opening centers agree with the actual source projection",
            );
        }
        next.columns.set(packed_opening)?;
        next.reading.column_ticks = column_ticks;
        next.reading.words = next
            .reading
            .words
            .checked_add(1)
            .ok_or(HnnError::CountOverflow)?;
        next.reading.next_tick = word
            .opened_at()
            .checked_add(ticks)
            .ok_or(HnnError::CountOverflow)?;
        let law = ContactColumns {
            field: word.field,
            theta: &self.producing,
            operands: word.operands.clone().unsplit()?,
            operator: TickOperatorCache::new(),
        };
        let mut executed = 0usize;
        let mut basis_count = 0usize;
        let completed = (|| {
        execute(word, &mut |tick| {
            if tick.index != executed
                || tick.clock != self.reading.next_tick + executed
                || executed >= ticks
            {
                return refuse(
                    "the live contact columns follow each declared full tick exactly once",
                );
            }
            let observer_columns = needs_columns(tick).then(|| next.columns.columns());
            let observer_work = observe(tick, observer_columns)?;
            next.reading.column_ticks = next
                .reading
                .column_ticks
                .checked_add(observer_work)
                .ok_or(HnnError::CountOverflow)?;
            if next.reading.column_ticks > next.budget.column_ticks {
                return refuse(
                    "the admitted observer and contact column work exceeds its fixed column-tick budget",
                );
            }
            match realization.as_deref_mut() {
                Some(realization) => next.columns.advance_panel(|directions, columns|
                    law.transport_realized_panel(tick, directions, columns,
                        &self.finite_error_future.as_ref().expect("realization preflight").raw_basis_units,
                        realization))?,
                None => next.columns.advance(&law, tick)?,
            }
            executed += 1;
            let current_basis_count = law.operator.basis_evaluations();
            let basis_delta = current_basis_count
                .checked_sub(basis_count)
                .ok_or(HnnError::CountOverflow)?;
            next.reading.operator_basis_evaluations = next
                .reading
                .operator_basis_evaluations
                .checked_add(basis_delta)
                .ok_or(HnnError::CountOverflow)?;
            basis_count = current_basis_count;
            next.read_bits_with_extra(law.operator.stored_bits()?)
        })?;
        if executed != ticks || word.ticks() != ticks || word.is_ended() {
            return refuse(
                "the contact column executor completed exactly its declared full-tick passage",
            );
        }
        if ticks == 0 {
            next.read_bits()?;
        }
        Ok(next)
        })();
        if completed.is_err() {
            if let Some(realization) = realization { realization.invalidate(); }
        }
        completed
    }
}

fn cache_peak_metadata_bits(peak: u64) -> Result<u64, HnnError> {
    let peak = usize::try_from(peak).map_err(|_| HnnError::CountOverflow)?;
    Ok(u64::from(usize::BITS - peak.leading_zeros()))
}

pub(crate) fn section_operand_bits(ops:&Operands)->Result<u64,HnnError> {
    integral::operand_bits(ops)
}

fn admitted_bit_total(retained: u64, transient: u64) -> Result<u64, HnnError> {
    retained
        .checked_add(transient)
        .ok_or(HnnError::CountOverflow)
}

fn exact_budget_fits(retained: u64, transient: u64, budget: u64) -> Result<bool, HnnError> {
    Ok(admitted_bit_total(retained, transient)? <= budget)
}

#[cfg(test)]
mod integral_budget_tests {
    use super::*;

    #[test]
    fn cache_peak_metadata_width_is_charged_at_its_exact_budget_boundary() {
        let cache_peak = 1u64.checked_shl(usize::BITS - 1).unwrap_or(u64::MAX);
        let metadata_bits = cache_peak_metadata_bits(cache_peak).unwrap();
        assert_eq!(metadata_bits, u64::from(usize::BITS));
        assert_eq!(
            cache_peak_metadata_bits(cache_peak - 1).unwrap(),
            u64::from(usize::BITS - 1)
        );

        let persistent = 37u64;
        let retained = persistent.checked_add(metadata_bits).unwrap();
        let budget = admitted_bit_total(retained, cache_peak).unwrap();
        assert_eq!(
            budget,
            persistent
                .checked_add(metadata_bits)
                .unwrap()
                .checked_add(cache_peak)
                .unwrap(),
            "the budget is derived from the exact persistent, cache, and metadata readings"
        );
        assert!(exact_budget_fits(retained, cache_peak, budget).unwrap());
        assert!(
            !exact_budget_fits(retained, cache_peak, budget - 1).unwrap(),
            "one bit less than the derived budget cannot admit the recorded cache metadata"
        );
    }
}

/// [definition; agent-inferred, October 11] **The HNN's adapter of the column law**: the executed
/// contact tick as the map on one coordinate's column. It is the existing full signed tick (no second
/// homogeneous state engine; [`crate::hnn::prediction::physical_signed_tick_driven`], which carries every
/// ring and contact by the tick's linear operator at the pump's phase), then the contact's transit
/// variation at the tick's own primal state and midpoint with zero state variation
/// ([`crate::hnn::propagation::transit_variation`]), its forcing added at that contact's `u`/`w` and
/// arrival slots; later signed ticks carry it to every ring. This is `J_(t+1) = T_t J_t + b_t(d)`
/// for the coordinate `d`, with `T_t` the conditional signed tick at the executed solved coefficients
/// and `b_t` the transit's forcing. A recording terminates its element output and has zero material
/// pressure direction. On lattices this is the declared split-identity differential; the primal
/// remainders stay separate. The one law
/// of the held contact variation's columns and of [`MaterialTangent`](super::continuation::MaterialTangent).
struct ContactColumns<'a> {
    field: &'a Field,
    theta: &'a Constitution,
    /// The same executed solves and junction weights, with transient splits read as identity.
    operands: Operands,
    operator: TickOperatorCache,
}

impl ContactColumns<'_> {
    fn transport_realized_panel(
        &self, tick: &ExecutedTick<'_>, directions: &[ContactCoordinate],
        columns: &[IntegralEndChange], raw_basis_units: &[Rat],
        realization: &mut dyn ConditionalColumnRealization,
    ) -> Result<Vec<IntegralEndChange>, HnnError> {
        let mut actual_input = EndChange::rest(self.field, &self.operands);
        actual_input.resonator_phases = self.operands.resonators().iter().map(|r|
            r.as_ref().map(|r| r.phase_at(tick.clock.saturating_sub(1)))).collect();
        let forcing = directions.iter().map(|coordinate| {
            let forms = coordinate_forms(self.field, self.theta, coordinate)?;
            let b = tick.contact_forcing_on(&self.operands, &actual_input, coordinate.contact, &forms)?;
            Ok(values(&b).cloned().collect::<Vec<_>>())
        }).collect::<Result<Vec<_>, HnnError>>()?;
        self.operator.apply_realized_panel(&self.operands, tick, &actual_input, directions,
            columns, &forcing, raw_basis_units, realization)
    }
}

impl ColumnLaw<ExecutedTick<'_>> for ContactColumns<'_> {
    type Direction = ContactCoordinate;
    type Column = IntegralEndChange;
    type Error = HnnError;

    fn transport(
        &self,
        tick: &ExecutedTick<'_>,
        coordinate: &ContactCoordinate,
        chi: &IntegralEndChange,
    ) -> Result<IntegralEndChange, HnnError> {
        let mut actual_input = EndChange::rest(self.field, &self.operands);
        actual_input.resonator_phases = self
            .operands
            .resonators()
            .iter()
            .map(|resonator| {
                resonator
                    .as_ref()
                    .map(|r| r.phase_at(tick.clock.saturating_sub(1)))
            })
            .collect();
        if !integral::same_shape(&chi.shape, &actual_input) {
            return refuse(
                "the packed contact column matches the actual tick's complete shape and incoming pump phase",
            );
        }
        let forms = coordinate_forms(self.field, self.theta, coordinate)?;
        let forcing =
            tick.contact_forcing_on(&self.operands, &chi.shape, coordinate.contact, &forms)?;
        let forcing = values(&forcing).cloned().collect::<Vec<_>>();
        let image = self
            .operator
            .apply(&self.operands, tick, &actual_input, chi, &forcing)?;
        Ok(image)
    }
}

/// [definition; agent-inferred, October 9; the held-carry record §4] **A raw Gram-factor
/// coordinate's form derivative**, in its family and zero in the others: `E fᵀ + f Eᵀ` for the
/// storage and dissipation factors, and `E Σ bᵀ + b Σ Eᵀ` for the stiffness factor with the
/// contact's declared signature `Σ = diag(σ)` (`K = b Σ bᵀ`; `Σ = 1` without a boost). `E` is the
/// coordinate's unit matrix.
pub(crate) fn coordinate_forms(
    field: &Field,
    theta: &Constitution,
    coordinate: &ContactCoordinate,
) -> Result<[ExactRatMatrix; 3], HnnError> {
    if coordinate.contact >= field.contacts().len() || coordinate.family > 2 {
        return refuse(
            "a contact coordinate names a contact of the field and one of its three factor families",
        );
    }
    let a = coordinate.contact;
    let factor = factors(theta, a)[coordinate.family];
    let width = factor.rows();
    if coordinate.row >= width || coordinate.column >= factor.columns() {
        return refuse("a contact coordinate names an entry of its factor");
    }
    let mut direction = vec![vec![Rat::zero(); factor.columns()]; width];
    direction[coordinate.row][coordinate.column] = integer(1);
    let direction = ExactRatMatrix::shaped(width, factor.columns(), direction)?;
    let signature = match coordinate.family {
        1 => theta.contact_stiffness_signature(a),
        _ => None,
    };
    // `M Σ`: each column of `M` signed by its factor column's sign.
    let signed = |m: &ExactRatMatrix| -> Result<ExactRatMatrix, HnnError> {
        let Some(signature) = signature else {
            return Ok(m.clone());
        };
        let rows = (0..m.rows())
            .map(|i| {
                (0..m.columns())
                    .map(|j| {
                        let entry = m.get(i, j)?.clone();
                        Ok(if signature[j] { entry } else { -entry })
                    })
                    .collect::<Result<Vec<_>, HnnError>>()
            })
            .collect::<Result<Vec<_>, HnnError>>()?;
        Ok(ExactRatMatrix::shaped(m.rows(), m.columns(), rows)?)
    };
    let mut forms = [
        ExactRatMatrix::zero(width, width)?,
        ExactRatMatrix::zero(width, width)?,
        ExactRatMatrix::zero(width, width)?,
    ];
    forms[coordinate.family] = direction
        .multiply(&signed(factor)?.transpose()?)?
        .add(&factor.multiply(&signed(&direction)?.transpose()?)?)?;
    Ok(forms)
}

impl ExecutedTick<'_> {
    /// [definition] **One tick of a contact material's first variation** at the form derivatives
    /// `forms = [δC, δK, δD]` of contact `a`, for the tick just executed: the existing full signed
    /// tick used by physical completion (no second homogeneous state engine), then the contact's
    /// transit variation at the tick's own primal state and midpoint with zero state variation, its
    /// forcing added at this contact's u/w and arrival slots; later signed ticks carry it to every
    /// ring. `chi ↦ T_t chi + b_t`: the one law of the held contact variation's columns
    /// ([`ContactColumns`]) and of `MaterialTangent`.
    pub(crate) fn contact_variation(
        &self,
        chi: &EndChange,
        a: usize,
        forms: &[ExactRatMatrix; 3],
    ) -> Result<EndChange, HnnError> {
        let ops = self.operands.clone().unsplit()?;
        self.contact_variation_on(&ops, chi, a, forms)
    }

    /// The conditional material tangent on the producing tick's executed coefficients. Exterior
    /// recording pressure is held fixed; its injection derivative is a different direction.
    pub(crate) fn contact_variation_on(
        &self,
        ops: &Operands,
        chi: &EndChange,
        a: usize,
        forms: &[ExactRatMatrix; 3],
    ) -> Result<EndChange, HnnError> {
        let mut next = crate::hnn::prediction::physical_signed_tick_driven(
            ops,
            chi,
            self.clock,
            None,
            self.recorded,
        )?;
        let forcing = self.contact_forcing_on(ops, chi, a, forms)?;
        next.arrivals[a] = [
            add(&next.arrivals[a][0], &forcing.arrivals[a][0]),
            add(&next.arrivals[a][1], &forcing.arrivals[a][1]),
        ];
        next.states[a] = [
            add(&next.states[a][0], &forcing.states[a][0]),
            add(&next.states[a][1], &forcing.states[a][1]),
        ];
        Ok(next)
    }

    /// The actual transit forcing `b_t(d)` from this executed tick's primal state and midpoint.
    /// Its returned EndChange carries the exact input shape for layout; only its numerical slots
    /// are used with the compiled conditional homogeneous map.
    pub(crate) fn contact_forcing_on(
        &self,
        ops: &Operands,
        template: &EndChange,
        a: usize,
        forms: &[ExactRatMatrix; 3],
    ) -> Result<EndChange, HnnError> {
        let contact = &ops.contacts()[a];
        let (from, to) = contact.ends();
        let width = contact.width();
        let zero_from = vec![Rat::zero(); ops.rings()[from].width()];
        let zero_to = vec![Rat::zero(); ops.rings()[to].width()];
        let zero_state = vec![Rat::zero(); width];
        let forced = transit_variation(
            contact,
            ops.step(),
            &zero_from,
            &zero_to,
            &zero_state,
            &zero_state,
            &self.contact_states[a][0],
            &self.contact_states[a][1],
            &self.contact_midpoints[a],
            forms,
        )?;
        let mut forcing = template.clone();
        for value in rebase::values_mut(&mut forcing) {
            *value = Rat::zero();
        }
        forcing.arrivals[a] = [forced.arrive_from, forced.arrive_to];
        forcing.states[a] = [forced.displacement, forced.rate];
        Ok(forcing)
    }
}

/// Test-only reverse reading of a held comparison (the held comparison's live-columns record §3): what
/// the reverse sweep the production comparison no longer reads gives, for the live reading's controls.
#[cfg(test)]
pub(crate) struct ReverseReading {
    /// The opening covector `μ_open`.
    pub(crate) opening: crate::hnn::port::ChangeCovector,
    /// Per contact, its factor families' within-window energies and `max |r̄|_∞`, where it carries steps.
    pub(crate) contacts: Vec<Option<([Rat; 3], Rat)>>,
    /// The opening dual's scaled `ℓ1` norm, in the wave chart's dual.
    pub(crate) dual_bound: Rat,
}

#[cfg(test)]
impl Word<'_> {
    /// Test-only reverse oracle: the held comparison read through the reverse sweep the production
    /// comparison no longer reads. It checks `carried = ⟨μ_open, J_open⟩`, the two-Word chain, the live
    /// energies (equal) and the live ceilings (at least these) independently of the live columns.
    pub(crate) fn held_reverse_reading(
        self,
        receiver: usize,
        targets: &crate::hnn::encoding::Encoded,
        compared: &[bool],
    ) -> Result<ReverseReading, HnnError> {
        let (theta, current, _, support) = self
            .native_source
            .as_ref()
            .ok_or(HnnError::Unadmitted {
                reason: "the oracle reads a source-bound Word",
            })?
            .clone();
        let field = self.field;
        let ops = self.operands.clone();
        let (phases, faces) = self.contact_receiving(receiver)?;
        let ratio = HolonRatio::compare_partition(
            faces,
            &targets.classes_read().collect::<Vec<_>>(),
            &target_phases(field, current.lift(), phases.ring(), targets)?,
            compared,
        )?;
        let map = theta
            .receiving_map(phases.ring())
            .ok_or(HnnError::MissingReceivingMap {
                ring: phases.ring(),
            })?;
        let (back, opening) = self.pull_back_full(
            &ratio.covector()?,
            map,
            &current.lift()[phases.ring()],
            &phases,
        )?;
        let diamond = Diamond::opened(field, &phases, &support);
        let contacts = (0..field.contacts().len())
            .map(|a| {
                let (steps, _) = crate::hnn::reference::compose_contact(
                    field,
                    &theta,
                    &back,
                    &diamond,
                    &|locus| diamond.retains(field, locus),
                    current.lift(),
                    field.step(),
                    a,
                )?;
                Ok((steps.len() == 3).then(|| {
                    (
                        [
                            steps[0].energy.clone(),
                            steps[1].energy.clone(),
                            steps[2].energy.clone(),
                        ],
                        steps[0].covector.clone(),
                    )
                }))
            })
            .collect::<Result<Vec<_>, HnnError>>()?;
        // The scaled ℓ1 norm the reverse metric read: contact and loaded rates by hG, G and hY, Y.
        let mut dual_bound: Rat = opening
            .storage
            .iter()
            .flatten()
            .chain(opening.arrivals.iter().flatten().flatten())
            .map(Signed::abs)
            .sum();
        for (state, contact) in opening.states.iter().zip(ops.contacts()) {
            let scales = [
                ops.step() * contact.conductance(),
                contact.conductance().clone(),
            ];
            for (xs, scale) in state.iter().zip(scales) {
                dual_bound += xs.iter().map(|x| (x * &scale).abs()).sum::<Rat>();
            }
        }
        for (state, law) in opening.resonators.iter().zip(ops.resonators()) {
            if let (Some(state), Some(law)) = (state, law) {
                let scales = [ops.step() * law.admittance(), law.admittance().clone()];
                for (xs, scale) in state.iter().zip(scales) {
                    dual_bound += xs.iter().map(|x| (x * &scale).abs()).sum::<Rat>();
                }
            }
        }
        Ok(ReverseReading {
            opening,
            contacts,
            dual_bound,
        })
    }
}

#[cfg(test)]
pub(super) mod recorded_lattice_tests {
    use super::*;
    use crate::hnn::constitution::CAMPAIGN_ONE_BUDGET;
    use crate::hnn::ring::ResonatorMaterial;
    use crate::hnn::wave::MatchedWave;
    use crate::ratio::rat;
    use std::sync::Arc;

    pub(in crate::hnn::word) fn fixture() -> (Field, Constitution, Current) {
        let (field, theta, current) = gain::tests::fixture();
        let width = field.ring(0).width();
        let identity = ExactRatMatrix::identity(width).unwrap();
        let theta = theta
            .with_ring_resonator(
                &field,
                0,
                ResonatorMaterial::new(
                    identity.clone(),
                    identity.scaled(&rat(1, 8)),
                    identity.scaled(&rat(1, 16)),
                    None,
                )
                .unwrap(),
            )
            .unwrap();
        (field, theta, current)
    }

    pub(in crate::hnn::word) fn word<'a>(field: &'a Field, theta: &Constitution, current: &Current) -> Word<'a> {
        let ops = Operands::at_cut(field, theta, current).unwrap();
        let storage = EndChange::rest(field, &ops).storage;
        let mut word = Word::on_operands(field, ops, storage).unwrap();
        // Test-only native fixture binding; the production entry point supplies these operands.
        word.admit_recording(0, 0, Some(Lattice::new(12))).unwrap();
        let support = word.change().unwrap().support(field);
        word.native_source = Some((
            theta.clone(),
            current.clone(),
            Arc::new(SourceMoment::open(field, current)),
            support,
        ));
        word
    }

    fn pair(a: &EndChange, b: &EndChange) -> Rat {
        values(a).zip(values(b)).map(|(a, b)| a * b).sum()
    }

    #[test]
    fn recorded_lattice_contact_columns_pair_with_the_conditional_executed_transpose() {
        let (field, theta, current) = fixture();
        let mut word = word(&field, &theta, &current);
        assert!(word.operands.lattice().is_some());
        let port = word.operands.resonators()[0].as_ref().unwrap();
        let wave = MatchedWave::new(
            port.admittance().clone(),
            port.hop().clone(),
            vec![rat(3, 8)],
        )
        .unwrap();
        word.receive_recorded(&wave, 0).unwrap();
        let tick = word.last_executed().unwrap();
        let ops = tick.operands.clone().unsplit().unwrap();
        let mut chi = EndChange::rest(&field, &ops);
        let mut mu = chi.clone();
        for (i, value) in rebase::values_mut(&mut chi).enumerate() {
            *value = rat(i as i64 + 1, 7);
        }
        for (i, value) in rebase::values_mut(&mut mu).enumerate() {
            *value = rat(2 * i as i64 - 3, 11);
        }
        chi.storage[0].fill(Rat::zero());
        chi.resonators[0] = chi.resonators[0]
            .as_ref()
            .map(|[u, w]| [zeros(u.len()), zeros(w.len())]);
        let (dual, stages) = crate::hnn::prediction::physical_signed_tick_transpose(
            &ops,
            &mu,
            tick.clock,
            tick.recorded,
            None,
        )
        .unwrap();
        let ordinary =
            crate::hnn::prediction::physical_signed_tick(&ops, &chi, tick.clock).unwrap();
        let conditional = crate::hnn::prediction::physical_signed_tick_driven(
            &ops,
            &chi,
            tick.clock,
            None,
            tick.recorded,
        )
        .unwrap();
        assert_ne!(
            ordinary.storage[0], conditional.storage[0],
            "the terminated recording edge changes the material tangent"
        );
        for family in 0..3 {
            let coordinate = ContactCoordinate {
                contact: 0,
                family,
                row: 0,
                column: 0,
            };
            let forms = coordinate_forms(&field, &theta, &coordinate).unwrap();
            let next = tick.contact_variation(&chi, 0, &forms).unwrap();
            let [dc, dk, dd] = &forms;
            let [u, w] = &tick.contact_states[0];
            let omega = &tick.contact_midpoints[0];
            let h = ops.step();
            let forcing = sub(
                &sub(
                    &dc.apply(&sub(w, omega))
                        .unwrap()
                        .iter()
                        .map(|x| x * integer(2))
                        .collect::<Vec<_>>(),
                    &dd.apply(omega)
                        .unwrap()
                        .iter()
                        .map(|x| h * x)
                        .collect::<Vec<_>>(),
                ),
                &dk.apply(&add(
                    u,
                    &omega.iter().map(|x| h * x / integer(2)).collect::<Vec<_>>(),
                ))
                .unwrap()
                .iter()
                .map(|x| h * x)
                .collect::<Vec<_>>(),
            );
            assert_eq!(
                pair(&mu, &next),
                pair(&dual, &chi) + dot(&stages.transits[0], &forcing)
            );
            assert!(next.storage[0].iter().all(Zero::is_zero));
            assert!(
                next.resonators[0]
                    .as_ref()
                    .unwrap()
                    .iter()
                    .flatten()
                    .all(Zero::is_zero)
            );
        }
    }

    #[test]
    fn recorded_lattice_columns_follow_actual_pressure_ticks_and_keep_the_recording_fixed() {
        let (field, theta, current) = fixture();
        let mut word = word(&field, &theta, &current);
        let shape = word.change().unwrap();
        let parameters: usize = (0..field.contacts().len())
            .map(|a| {
                factors(&theta, a)
                    .iter()
                    .map(|factor| factor.rows() * factor.columns())
                    .sum::<usize>()
            })
            .sum();
        let budget = VariationBudget {
            ratios: parameters * values(&shape).count(),
            bits: CAMPAIGN_ONE_BUDGET,
            column_ticks: parameters * 4,
        };
        let held = HeldContactVariation::begin_on_word(
            &word,
            budget,
            ContactVariationAction::RealizedFactorTranslation,
        )
        .unwrap();
        assert!(matches!(
            held.linearization(),
            ContactLinearization::ExecutedStraightThrough(_)
        ));
        let opened = held.opened(&word).unwrap();
        let port = word.operands.resonators()[0].as_ref().unwrap();
        let wave = MatchedWave::new(
            port.admittance().clone(),
            port.hop().clone(),
            vec![rat(3, 8), rat(-1, 4), rat(1, 2), Rat::zero()],
        )
        .unwrap();
        let next = held
            .run_recorded_live(&mut word, &wave, 0, 4, &opened, |_, _| Ok(()))
            .unwrap();
        assert_eq!(next.reading.next_tick, 4);
        assert_eq!(next.reading.column_ticks, parameters * 4);
        assert!(
            next.columns()
                .iter()
                .flat_map(values)
                .any(|value| !value.is_zero())
        );
        assert!(next.columns().iter().all(|column| {
            column.resonators[0]
                .as_ref()
                .unwrap()
                .iter()
                .flatten()
                .all(Zero::is_zero)
        }));
        assert!(
            word.field_balances()
                .unwrap()
                .iter()
                .all(|balance| balance.closes())
        );
        let recording = word.recording_carry().unwrap();
        assert_eq!(recording.ticks(), 4);
        assert_eq!(recording.lattice(), Some(Lattice::new(12)));
        assert_eq!(word.recording.as_ref().unwrap().ticks.len(), 4);
    }

    #[test]
    fn executed_contact_stream_bound_keeps_actual_chart_solves_out_of_native_ray_authority() {
        let (field, theta, current) = fixture();
        let word = word(&field, &theta, &current);
        let ops = word.operands();
        let reach = Reach {
            receiver: 1,
            stations: vec![1, 2],
            entries: vec![0],
            phases: 1,
            loci: BTreeSet::from([Locus::Channel(0)]),
        };
        assert!(super::super::finite_gain::FiniteContactSpans::of(ops, 0, &reach).is_err());
        let reading = super::super::finite_gain::ExecutedContactSpans::of(ops, 0, &reach, Some(0))
            .unwrap()
            .read()
            .unwrap();
        assert_eq!(reading.recorded, Some(0));
        let actual = ops.clone().unsplit().unwrap();
        let shape = EndChange::rest(&field, &actual);
        for coordinate in 0..values(&shape).count() {
            let mut direction = zeroed(&shape);
            *rebase::values_mut(&mut direction).nth(coordinate).unwrap() = integer(1);
            let image = crate::hnn::prediction::physical_signed_tick_driven(
                &actual,
                &direction,
                0,
                None,
                Some(0),
            )
            .unwrap();
            assert!(
                opening_power(&actual, &image).unwrap()
                    <= &reading.reading.gamma[0] * opening_power(&actual, &direction).unwrap()
            );
        }
        let inverse = actual.contacts()[0].solve().unwrap();
        for coordinate in 0..inverse.columns() {
            let mut right = zeros(inverse.columns());
            right[coordinate] = integer(1);
            let solved = inverse.apply(&right).unwrap();
            let output_squared =
                rat(13, 4) / (actual.step() * actual.step()) * dot(&solved, &solved);
            assert!(output_squared <= reading.reading.contact_injection[0]);
        }
    }

    #[test]
    fn two_recorded_lattice_words_pair_total_and_carried_columns_with_independent_transposes() {
        use crate::hnn::tests::support::encoded;
        let (field, theta, current) = fixture();
        let phases =
            ReceivingPhases::declare(&field, &theta, &current, &field.receivers()[0]).unwrap();
        let ticks = phases.junction_steps();
        let mut first = word(&field, &theta, &current);
        let coordinates = 12;
        let state_coordinates = values(&first.change().unwrap()).count();
        let held = HeldContactVariation::begin_on_word(
            &first,
            VariationBudget {
                ratios: (coordinates * state_coordinates)
                    .max((coordinates + state_coordinates) * phases.aperture() * 4),
                // This fixture admits the finite two-Word column domain before movement; each
                // declared tick receives the existing one-unit exact-bit allowance.
                bits: CAMPAIGN_ONE_BUDGET * (2 * ticks) as u64,
                column_ticks: (coordinates + state_coordinates) * 2 * ticks,
            },
            ContactVariationAction::RealizedFactorTranslation,
        )
        .unwrap();
        let port = first.operands.resonators()[0].as_ref().unwrap();
        let wave = MatchedWave::new(
            port.admittance().clone(),
            port.hop().clone(),
            (0..2 * ticks)
                .map(|n| rat((3 * n as i64) % 7 - 3, 8))
                .collect(),
        )
        .unwrap();
        let opened_first = held.opened(&first).unwrap();
        let held = held
            .run_recorded_live(&mut first, &wave, 0, ticks, &opened_first, |_, _| Ok(()))
            .unwrap();
        let carry = first.reception_end().unwrap();
        let recording = first.recording_carry().unwrap();
        let nothing = carry
            .change
            .storage
            .iter()
            .map(|wave| zeros(wave.len()))
            .collect::<Vec<_>>();
        let mut second = Word::continuing_recorded(
            &field,
            first.operands.clone(),
            &carry.change,
            &nothing,
            &recording,
        )
        .unwrap();
        second.native_source = first.native_source.clone();
        let opened_second = held.opened(&second).unwrap();
        let (_, run) = held
            .run_recorded_with_station_response(
                &mut second,
                &opened_second,
                &phases,
                held.station_response_budget(),
                &wave,
                ticks,
            )
            .unwrap();
        let (_, faces) = second.contact_receiving(0).unwrap();
        let targets = encoded(&field, &[1, 0]);
        let ratio = HolonRatio::compare_partition(
            faces,
            &targets.classes_read().collect::<Vec<_>>(),
            &target_phases(&field, current.lift(), phases.ring(), &targets).unwrap(),
            &[true, true],
        )
        .unwrap();
        let covector = ratio.covector().unwrap();
        let total = run.response().pullback(&covector).unwrap();
        let opening_costate = run.response().opening_costate(&covector).unwrap();
        let carried: Vec<Rat> = opened_second
            .iter()
            .map(|column| {
                values(column)
                    .zip(&opening_costate)
                    .map(|(x, mu)| x * mu)
                    .sum()
            })
            .collect();
        let within: Vec<_> = total
            .iter()
            .zip(&carried)
            .map(|(total, carried)| total - carried)
            .collect();
        let map_t = theta
            .receiving_map(phases.ring())
            .unwrap()
            .transpose()
            .unwrap();
        let station = |t: usize| {
            let row = &covector.logits()[t - phases.first_epoch()];
            field.ring(phases.ring()).rotate(
                &map_t.apply(row).unwrap(),
                &-current.lift()[phases.ring()].clone(),
            )
        };
        // A test-only oracle: the actual points are read from the Words' bounded test records,
        // but homogeneous transposes use only producing coefficients and absolute clocks.
        // Production columns retain none of these points or Words.
        let reverse = |word: &Word<'_>, mut dual: EndChange, observed: bool, ideal: bool| {
            let ops = if ideal {
                Operands::exact_at_cut(&field, &theta, &current).unwrap()
            } else {
                word.operands.clone().unsplit().unwrap()
            };
            let mut gradient = vec![Rat::zero(); coordinates];
            for t in (0..word.ticks()).rev() {
                let tick = word.executed_at(t);
                let injection = (observed && t >= phases.first_epoch() && t <= phases.last_epoch())
                    .then(|| station(t));
                let (before, stages) = crate::hnn::prediction::physical_signed_tick_transpose(
                    &ops,
                    &dual,
                    tick.clock,
                    Some(0),
                    injection
                        .as_deref()
                        .map(|injection| (phases.ring(), injection)),
                )
                .unwrap();
                for (i, coordinate) in held.coordinates().iter().enumerate() {
                    let [dc, dk, dd] = coordinate_forms(&field, &theta, coordinate).unwrap();
                    let [u, w] = &tick.contact_states[coordinate.contact];
                    let omega = &tick.contact_midpoints[coordinate.contact];
                    let h = ops.step();
                    let forcing = sub(
                        &sub(
                            &dc.apply(&sub(w, omega))
                                .unwrap()
                                .iter()
                                .map(|x| x * integer(2))
                                .collect::<Vec<_>>(),
                            &dd.apply(omega)
                                .unwrap()
                                .iter()
                                .map(|x| h * x)
                                .collect::<Vec<_>>(),
                        ),
                        &dk.apply(&add(
                            u,
                            &omega.iter().map(|x| h * x / integer(2)).collect::<Vec<_>>(),
                        ))
                        .unwrap()
                        .iter()
                        .map(|x| h * x)
                        .collect::<Vec<_>>(),
                    );
                    gradient[i] += dot(&stages.transits[coordinate.contact], &forcing);
                }
                dual = before;
            }
            (dual, gradient)
        };
        let zero = zeroed(&second.change().unwrap());
        let (second_opening, second_gradient) = reverse(&second, zero.clone(), true, false);
        assert_eq!(
            values(&second_opening).cloned().collect::<Vec<_>>(),
            opening_costate
        );
        assert_eq!(second_gradient, within);
        let (_, first_gradient) = reverse(&first, second_opening, false, false);
        assert_eq!(first_gradient, carried);
        assert_eq!(add(&first_gradient, &second_gradient), total);
        assert!(
            first_gradient.iter().any(|value| !value.is_zero()),
            "the delayed return is reached"
        );
        assert!(
            second_gradient.iter().any(|value| !value.is_zero()),
            "the current return is reached"
        );
        let (ideal_opening, ideal_second) = reverse(&second, zero, true, true);
        let (_, ideal_first) = reverse(&first, ideal_opening, false, true);
        assert_ne!(
            add(&ideal_first, &ideal_second),
            total,
            "an ideal inverse must not replace the executed solved coefficients"
        );
    }

    #[test]
    fn the_same_recorded_comparison_returns_receiving_samples_from_zero_map() {
        use crate::hnn::tests::support::encoded;
        let (field, theta, current) = fixture();
        let receiving = field.receivers()[0].ring;
        let theta = theta
            .with_ports(
                receiving,
                None,
                None,
                Some(
                    ExactRatMatrix::zero(2 * field.alphabet(), field.ring(receiving).width())
                        .unwrap(),
                ),
            )
            .unwrap();
        let mut word = word(&field, &theta, &current);
        let phases =
            ReceivingPhases::declare(&field, &theta, &current, &field.receivers()[0]).unwrap();
        let shape = word.change().unwrap();
        let coordinates = 12;
        let states = values(&shape).count();
        let held = HeldContactVariation::begin_on_word(
            &word,
            VariationBudget {
                ratios: (coordinates * states).max((coordinates + states) * phases.aperture() * 4),
                bits: CAMPAIGN_ONE_BUDGET * phases.junction_steps() as u64,
                column_ticks: (coordinates + states) * phases.junction_steps(),
            },
            ContactVariationAction::RealizedFactorTranslation,
        )
        .unwrap();
        let opened = held.opened(&word).unwrap();
        let port = word.operands.resonators()[0].as_ref().unwrap();
        let wave = MatchedWave::new(
            port.admittance().clone(),
            port.hop().clone(),
            vec![rat(3, 8); phases.junction_steps()],
        )
        .unwrap();
        let (next, run) = held
            .run_recorded_with_station_response(
                &mut word,
                &opened,
                &phases,
                held.station_response_budget(),
                &wave,
                0,
            )
            .unwrap();
        let anchors = run.station_anchors().to_vec();
        let compared = word
            .compare_contacts_held(
                0,
                &encoded(&field, &[1, 0]),
                &[true, true],
                &held,
                &opened,
                run,
                next.reading().clone(),
            )
            .unwrap();
        assert!(
            compared.total.iter().all(Zero::is_zero),
            "R=0 gives no contact return yet"
        );
        let (_, deposit) = compared
            .reaction
            .as_ref()
            .expect("the actual observer return can found R");
        assert!(deposit.factors().is_empty());
        assert_eq!(deposit.linear().len(), 1);
        assert_eq!(deposit.linear()[0].locus, LinearLocus::Receiving(receiving));
        assert!(!compared.receiving_stations.is_empty());
        for (&j, sample) in compared
            .receiving_stations
            .iter()
            .zip(&deposit.linear()[0].samples)
        {
            assert_eq!(
                sample.feature,
                field
                    .ring(receiving)
                    .rotate(&anchors[j], &current.lift()[receiving])
            );
            assert_eq!(
                sample.covector,
                compared.ratio.covector().unwrap().logits()[j]
                    .iter()
                    .map(|value| -value)
                    .collect::<Vec<_>>()
            );
            assert!(sample.feature.iter().any(|value| !value.is_zero()));
            assert!(sample.covector.iter().any(|value| !value.is_zero()));
        }
    }
}

impl Word<'_> {
    /// [definition; agent-inferred, October 12; the held comparison's live-columns record] **The held
    /// comparison, read through the live columns.** The Word ran once with the held population `J` and
    /// the opening state's unit columns `O` advancing in its live tick
    /// ([`HeldContactVariation::run_with_station_response`]), and `run` is that run, consumed here. The
    /// ratio is compared at the Word's receiving faces, and its covector `g` returns through the
    /// columns: `total = A(J)ᵀg`, the opening costate `μ_open = A(O)ᵀg`, `carried_i = ⟨μ_open, J_open,i⟩`
    /// and `within_word = total − carried`. No reverse sweep is read. The metric's energies are the
    /// run's window sums and its opening dual is `μ_open`'s scaled `ℓ1` norm, both exactly the reverse
    /// law's. Only each contact's solved right-hand side's covector scale is a ceiling, the loaded finite
    /// gain this consumer's certified step reads, transposed (Lean `Holon/Deposition.adjoint_stream_gain`):
    /// `c′_a = ⌈√(κ²_a ‖g‖²)⌉ ≥ max_τ |r̄_τ|_∞`. The Word's receiving faces are still read from its recorded
    /// passage: the producer's primal record remains this consumer's tape (record §5).
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn compare_contacts_held(
        self,
        receiver: usize,
        targets: &crate::hnn::encoding::Encoded,
        compared: &[bool],
        held: &HeldContactVariation,
        opened: &[EndChange],
        run: gain::HeldRun,
        reading: VariationReading,
    ) -> Result<HeldContactComparison, HnnError> {
        self.compare_contacts_held_with(
            receiver,
            held,
            opened,
            &run,
            reading,
            |field, current, phases, faces| {
                HolonRatio::compare_partition(
                    faces,
                    &targets.classes_read().collect::<Vec<_>>(),
                    &target_phases(field, current.lift(), phases.ring(), targets)?,
                    compared,
                )
            },
        )
    }

    /// Common numerical owner for the ordinary full target and an issued sparse target region.
    /// The caller consumes its run/issuance authority; this body borrows the actual run once and
    /// sends the same ratio covector through every response, metric and receiving normal sample.
    #[allow(clippy::too_many_arguments)]
    fn compare_contacts_held_with(
        self,
        receiver: usize,
        held: &HeldContactVariation,
        opened: &[EndChange],
        run: &gain::HeldRun,
        reading: VariationReading,
        compare: impl FnOnce(
            &Field,
            &Current,
            &ReceivingPhases,
            crate::hnn::ratio::Faces,
        ) -> Result<HolonRatio, HnnError>,
    ) -> Result<HeldContactComparison, HnnError> {
        let (theta, current, source, support) = self
            .native_source
            .as_ref()
            .ok_or(HnnError::Unadmitted {
                reason: "a held comparison consumes its actual source-bound Word",
            })?
            .clone();
        if theta != held.producing || opened.len() != held.coordinates().len() || opened.is_empty()
        {
            return refuse(
                "the held comparison and every column keep their producing material identity",
            );
        }
        if !run.binds(&self, opened) {
            return refuse(
                "the held comparison consumes the live run of its own Word and held opening",
            );
        }
        let response = run.response();
        let field = self.field;
        let cut = self.contact_cut()?;
        let ops = self.operands.clone();
        let opened_at = self.opened_at();
        let (phases, faces) = self.contact_receiving_on(receiver, Some(run.station_anchors()))?;
        let station_ticks = phases
            .epochs()
            .map(|t| opened_at.checked_add(t).ok_or(HnnError::CountOverflow))
            .collect::<Result<Vec<_>, _>>()?;
        if response.producing_commit != theta.commit()
            || response.opened_at != opened_at
            || response.current != current
            || response.receiver != phases.ring()
            || response.station_ticks != station_ticks
            || response.coordinates != held.coordinates()
            || response.window_energies.len() != field.contacts().len()
        {
            return refuse(
                "the held comparison reads the station response of its own Word's live run",
            );
        }
        let ratio = compare(field, &current, &phases, faces)?;
        let covector = ratio.covector()?;
        let total = response.pullback(&covector)?;
        let total_radius = response.pullback_radius(&covector)?;
        // The opening costate read forward; its pairing with each held opening column is the delayed
        // return, and the total less it the within-Word return.
        let costate = response.opening_costate(&covector)?;
        let carried: Vec<Rat> = opened
            .iter()
            .map(|chi| values(chi).zip(&costate).map(|(x, mu)| x * mu).sum())
            .collect();
        let carried_radius: Vec<Rat> = run
            .opening_radius()
            .iter()
            .map(|column| {
                column
                    .iter()
                    .zip(&costate)
                    .map(|(epsilon, mu)| epsilon * mu.abs())
                    .sum()
            })
            .collect();
        let within_word: Vec<Rat> = total.iter().zip(&carried).map(|(t, c)| t - c).collect();
        let within_word_radius: Vec<Rat> = total_radius
            .iter()
            .zip(&carried_radius)
            .map(|(t, c)| t + c)
            .collect();
        let covector_squared: Rat = covector.logits().iter().flatten().map(|x| x * x).sum();
        let occupied = field
            .sources()
            .iter()
            .map(|&g| {
                let mut n = 0u64;
                for class in 0..field.ring(g).placements().len() {
                    if source.phase_counts(g, class)?.iter().any(|x| *x != 0) {
                        n = n.checked_add(1).ok_or(HnnError::CountOverflow)?;
                    }
                }
                Ok(n)
            })
            .collect::<Result<Vec<_>, HnnError>>()?
            .into_iter()
            .max()
            .unwrap_or(0);
        let diamond = Diamond::opened(field, &phases, &support);
        let stations: Vec<u64> = ratio
            .stations()
            .iter()
            .map(|&j| (phases.first_epoch() + j) as u64)
            .collect();
        let mut loci = diamond.retained(field);
        let reach = |loci: BTreeSet<Locus>| Reach {
            receiver: phases.ring(),
            stations: stations.clone(),
            entries: vec![0],
            phases: occupied,
            loci,
        };
        // The exact unrecorded ray bound retains its existing admission. A lattice or conditional
        // recorded differential instead reads a separately typed point-operator ceiling, with the
        // actual solved coefficients. It gives no native material-ray/finite-decrease authority.
        let forms: Vec<(Rat, Rat)> = theta
            .channel_bases()
            .iter()
            .map(|(c, k)| (&c.0 * &c.1, &k.0 * &k.1))
            .collect();
        let recorded = self.recording.as_ref().map(|recording| recording.ring);
        let exact = if ops.lattice().is_none() && recorded.is_none() {
            Some(
                super::finite_gain::FiniteContactSpans::of(&ops, opened_at, &reach(loci.clone()))?
                    .read(&forms)?,
            )
        } else {
            None
        };
        let executed = if exact.is_none() {
            Some(
                super::finite_gain::ExecutedContactSpans::of(
                    &ops,
                    opened_at,
                    &reach(loci.clone()),
                    recorded,
                )?
                .read()?,
            )
        } else {
            None
        };
        let stream_scope = match &executed {
            Some(reading) => ContactStreamScope::ExecutedLinear {
                word_lattice: ops.lattice().copied(),
                recorded: reading.recorded,
                recording_lattice: self
                    .recording
                    .as_ref()
                    .and_then(|recording| recording.lattice),
            },
            None => ContactStreamScope::ExactUnrecorded,
        };
        let readout = {
            let norm = theta.readout_base(phases.ring())?;
            &norm * &norm
        };
        // The opening dual, read: the costate's scaled ℓ1 norm in the wave chart's dual (contact rates
        // by hG and G, loaded rates by hY and Y).
        let dual_bound: Rat = dual_scales(&ops, &opened[0])
            .iter()
            .zip(&costate)
            .map(|(scale, mu)| (scale * mu).abs())
            .sum();
        let mut metric = Vec::new();
        let mut steps = Vec::new();
        // R is a participating linear locus, not a supplied prior. The SAME ratio's receiving
        // covector can found its normal relation from actual station features even when R=0
        // makes every contact return zero. These are the ordinary recorded return's reads,
        // consumed through its common normal-sample owner, at the exact compared partition.
        let receiving_locus = Locus::ReceivingMap(phases.ring());
        let mut linear = Vec::new();
        let mut receiving_stations = Vec::new();
        // This is the named recorded joint publication extension. The ordinary contact-only
        // action keeps its existing native certificate/admission and emits no observer step.
        if recorded.is_some()
            && loci.contains(&receiving_locus)
            && !theta.released().contains(&receiving_locus)
        {
            let mut reads = Vec::new();
            for &j in ratio.stations() {
                let anchor = run.station_anchors().get(j).ok_or(HnnError::Unadmitted {
                    reason: "the held receiving return keeps its actual compared station anchor",
                })?;
                let feature = field
                    .ring(phases.ring())
                    .rotate(anchor, &current.lift()[phases.ring()]);
                let gradient = covector.logits().get(j).ok_or(HnnError::Unadmitted {
                    reason: "the held receiving return keeps the same comparison covector partition",
                })?;
                if feature.iter().any(|value| !value.is_zero())
                    && gradient.iter().any(|value| !value.is_zero())
                {
                    reads.push((feature, gradient.clone()));
                    receiving_stations.push(j);
                }
            }
            if !reads.is_empty() {
                linear.push(LinearStep {
                    locus: LinearLocus::Receiving(phases.ring()),
                    samples: crate::hnn::port::receiving_normal_samples(&reads),
                });
            }
        }
        for a in 0..field.contacts().len() {
            if theta.released().contains(&Locus::Channel(a)) {
                continue;
            }
            let stream_gain = match (&exact, &executed) {
                (Some(reading), None) => reading.gain(a, &readout),
                (None, Some(reading)) => reading.gain(a, &readout),
                _ => unreachable!("one admitted comparison stream scope"),
            };
            let ceiling = root_ceiling(&(&stream_gain * &covector_squared));
            for (family, factor) in factors(&theta, a).into_iter().enumerate() {
                let family_tag = crate::hnn::constitution::Family::Factor(family);
                // Within the channel's window (and retained), its energies and ceiling; zero where the
                // reverse reading carried no factor step either.
                let (energy, covector) = match &response.window_energies[a] {
                    Some(energies) => (energies[family].clone(), ceiling.clone()),
                    None => (Rat::zero(), Rat::zero()),
                };
                let mut descent = vec![vec![Rat::zero(); factor.columns()]; factor.rows()];
                let mut column_power = Rat::zero();
                let mut gradient_radius = Rat::zero();
                for (i, coordinate) in held.coordinates().iter().enumerate() {
                    if coordinate.contact == a && coordinate.family == family {
                        descent[coordinate.row][coordinate.column] = -total[i].clone();
                        let mut upper_column = opened[i].clone();
                        for (value, epsilon) in rebase::values_mut(&mut upper_column)
                            .zip(run.opening_radius()[i].iter())
                        {
                            *value = value.abs() + epsilon;
                        }
                        column_power += opening_power(&ops, &upper_column)?;
                        gradient_radius += &total_radius[i];
                    }
                }
                let reading = ReachedContactMetric {
                    contact: a,
                    family: family_tag,
                    within_word_energy: energy.clone(),
                    within_word_covector: covector.clone(),
                    opening_column_power: column_power.clone(),
                    opening_dual_bound: dual_bound.clone(),
                    stream_gain: stream_gain.clone(),
                    stream_scope,
                    covector_squared: covector_squared.clone(),
                };
                // This declared positive material metric normalizes the reached combined
                // covector. It is not an estimate of missing historical feature energies.
                if descent.iter().flatten().any(|x| !x.is_zero()) && !ratio.stations().is_empty() {
                    let gradient =
                        ExactRatMatrix::shaped(factor.rows(), factor.columns(), descent)?;
                    let gradient = match family {
                        0 => FactorGradient::Storage {
                            contact: a,
                            gradient,
                        },
                        1 => FactorGradient::Stiffness {
                            contact: a,
                            gradient,
                        },
                        _ => FactorGradient::Dissipation {
                            contact: a,
                            gradient,
                        },
                    };
                    steps.push(FactorStep {
                        gradient,
                        energy: energy + column_power,
                        covector: covector + &dual_bound + &gradient_radius,
                    });
                    loci.insert(Locus::Channel(a));
                }
                metric.push(reading);
            }
        }
        let reaction = if held.action == ContactVariationAction::RealizedFactorTranslation
            && (!steps.is_empty() || !linear.is_empty())
        {
            let reached = steps
                .iter()
                .map(|step| step.gradient.locus())
                .chain(linear.iter().map(|step| step.locus.locus()))
                .collect();
            let uncertainties = if held.finite_error_future.is_some() {
                let mut uncertainties = Vec::new();
                for a in 0..field.contacts().len() {
                    for family in 0..3 {
                        let factor = factors(&theta, a)[family];
                        let mut epsilon = vec![Rat::zero(); factor.rows() * factor.columns()];
                        let mut present = false;
                        for (i, coordinate) in held.coordinates().iter().enumerate() {
                            if coordinate.contact == a && coordinate.family == family {
                                epsilon[coordinate.row * factor.columns() + coordinate.column] =
                                    total_radius[i].clone();
                                present |= steps.iter().any(|step| {
                                    step.gradient.locus() == Locus::Channel(a)
                                        && step.gradient.family() == Family::Factor(family)
                                });
                            }
                        }
                        if present {
                            uncertainties.push(JointDeltaUncertainty::new(
                                Locus::Channel(a),
                                Family::Factor(family),
                                [factor.rows(), factor.columns()],
                                epsilon,
                            )?);
                        }
                    }
                }
                uncertainties
            } else {
                Vec::new()
            };
            let deposit = Deposit::new(&theta, linear, steps, reached).with_reach(reach(loci));
            let deposit = if held.finite_error_future.is_some() {
                deposit.with_joint_uncertainties(uncertainties)?
            } else {
                deposit
            };
            Some((cut.bind_comparison(deposit.clone()), deposit))
        } else {
            None
        };
        Ok(HeldContactComparison {
            producing_commit: theta.commit(),
            coordinates: held.coordinates().to_vec(),
            ratio,
            within_word,
            carried,
            total,
            within_word_radius,
            carried_radius,
            total_radius,
            reading,
            metric,
            action: held.action,
            receiving_stations,
            reaction,
        })
    }
}
