//! **The continuing cross-medium passage: a fluid torus driving a globe of rings, one Holarchy that
//! perceives, deposits and releases** (the
//! [cross-medium record](../../../../../../research/records/2026-10-11_THE_CROSS_MEDIUM_PASSAGE_A_FLUID_TORUS_DRIVES_A_GLOBE_THAT_LEARNS_THROUGH_THEIR_JOINT_RETURN.md);
//! the library endgame §3b–§3i, C1, C5, C6, C8, C9; #73, #63).
//!
//! [definition; agent-inferred, October 11] **The Holarchy.** The medium under its acoustic law
//! ([`FluidMedium::acoustic`]) and a bank of rings behind its boundary
//! ([`Parametron::holon_behind`]) are joined at boundary vertices by [`PressurePort`], whose
//! Holarchy `(⊔_j N_(v_j)) ⋈ bank` is formed by [`crate::holon::Holon::interconnect`]. Every tick is
//! the medium's shears with the boundary's divergence shear solved by the Holarchy and checked
//! against its parts (C1); the bank's continuation is bound to its producer
//! ([`JointProducer::interact`], whose solve is the checked advance), and its material changes only
//! through the producer's storage return ([`JointProducer::return_storage`], G14). Nothing here
//! steps a medium by a second rule.
//!
//! [definition; agent-inferred] **Perception is the news on the globe's modes.** An arrival is node
//! sources at a vertex over a declared span of ticks ([`Arrival`]). Its counterfactual is the
//! Holarchy's own free continuation: the same ticks from the same state and clock with nothing
//! arriving. The news is the executed reading less the free one; the motion is linear in the state
//! and the arrival, so the news is the forced passage from rest whatever the Holarchy carried
//! (checked, state by state). The globe ([`crate::receiver::globe`]) reads it on its modes in each
//! mode's own complex chart ([`GaussianChart`]): per tick, the point, its quadrance and the whole
//! turns of its logarithm's lift ([`PhaseSeries`]). The declared receiving family is the founding
//! bank's chord, kept fixed through every deposit ([`ReceivingFamily`]): a later reading is read
//! through the same receiver, charts and transport.
//!
//! [definition; agent-inferred] **The comparison and its return, streamed forward.** The declared
//! comparison is the news at the globe's face, the rate it returns at its boundary: `φ = ½ Σ_t |n_t|²`,
//! `n_t = Pᵀ(v_t + v_(t+1))/2` on the forced passage from rest (the surprise in a Gaussian chart: what
//! the participant's free continuation did not carry). Its covector is the forward-mode sensitivity of
//! the executed tick ([`Stream`]): beside the primal, one tangent column per stiffness weight advances
//! by the same executed midpoint map with the material sensitivity as its source, and `φ` and `g` are
//! accumulated tick by tick:
//!
//! ```text
//! S W⁺ = R W + h F (inflow_B + a_B),   S = I − (h/2)G, R = I + (h/2)G,   W = (p_B/K, x, v)
//! S J_k⁺ = R J_k + (h/2) G′_k (W + W⁺)  (+ the same medium, shear and source terms),   G′_k = −C⁻¹ b_kᵀ b_k on (v, x)
//! φ = ½ Σ_t |n_t|²,   g_k = Σ_t ⟨n_t, ∂n_t/∂w_k⟩,   ∂n_t/∂w_k = Pᵀ(J_k,t + J_k,t+1)_v / 2
//! ```
//!
//! and the finite identity a deposit is read against, exact for any move `Δθ = θ′ − θ` with the
//! two passages run forward in lockstep from rest, `e_t = n′_t − n_t` and `J_tΔθ` the column along `Δθ`:
//!
//! ```text
//! φ(θ′) − φ(θ) = ⟨g, Δθ⟩ + Σ_t ⟨n_t, e_t − J_tΔθ⟩ + ½ Σ_t |e_t|²,   ⟨g, Δθ⟩ = Σ_t ⟨n_t, J_tΔθ⟩
//! ```
//!
//! (the middle term is the second-order remainder along the trajectory, the finite cross term a
//! frozen-operand transpose would omit; it equalled the reverse sweep's `Σ_t (h/2)⟨μ_t, ΔG (e_t + e_(t+1))⟩`
//! exactly, checked on one 16-tick fixture before that sweep was deleted: receipt `join3_equality.log`;
//! that is the evidence of the equality, one fixture, not a theorem). The columns are held by the one
//! owner of live columns, [`TickColumns`] (`holon::variation`), which also advances the HNN's contact
//! columns in the Word's live tick (`hnn::word::variation::HeldContactVariation`); each medium supplies
//! its own executed tick as the adapter law, here [`PassageColumns`] over the stiffness-weight
//! coordinates with the acoustic chart's sensitivity rows ([`ReturnChart::directed`]), there the contact
//! tick's forms. With
//! `z = (n, J_1, …, J_p)`, `φ` and `g_k` are selected contractions of the second moment `Σ_t z_t z_tᵀ`
//! (Lean `Holon/QuadraticMoment.contract_quadraticMoment_eq_enumerateQuadraticReceiver`); that is the
//! reading of them, not a certificate for variable-stiffness probes, a nonlinear `B(u, s)`, a moving
//! chart or delayed material credit. The medium is linear under its acoustic law; the full medium's
//! transport `B(u, s)` and its finite cross term are outside this law, open and named (Codex's
//! condition 1, its second branch).
//!
//! [definition; agent-inferred] **What is retained, and the source is an identity, not a copy.** The
//! bounded immediate evaluation is the streaming forward passage during `receive` and a probe: the
//! primal and its columns are replaced at each tick, so no state array, no multiplier and no inverse of
//! `R` is kept or taken. `receive` is one pass: the executed ticks, the free continuation, the forced
//! passage from rest, the return chart's stream with its columns and the modes' readings advance
//! together, the news is checked to be the forced passage tick by tick (`executed − free = forced`), and
//! only the current states are held; the executed passage is staged and adopted when every check of the
//! pass has held. (The executed midpoint map `S⁻¹R` can be singular: for `h = 1`, bulk `1`, one boundary
//! node and one bank node, `C = K = 1`, `D = 3`, `P = 1`, the block `R` has the kernel vector
//! `(1, −1, 2)` while `S` is invertible, with positive-definite storage and positive weights, so
//! reversing the map is refused as a design; the test `the_executed_midpoint_map_can_be_singular` is a
//! matrix-only test of that block, not an execution of the passage with `D = 3`.) The
//! continuation carries the point, material and declaration (the Markov carrier); a comparison
//! carries `φ`, `g` and its declaration, which are fixed-law statistics, not sufficient retention for
//! every future probe: a comparison after a material update is read afresh at the contemporary
//! material with its residual, never by reusing an old `g`. The arrival is an explicitly declared,
//! immutable external terrain object, shared as `Arc<Arrival>`, and **the comparison holds only its
//! identity**: a `Weak<Arrival>`, a non-owning pointer that keeps neither the waveform nor the object
//! alive. The bounded operations that read the comparison again (`deposit`, `recompared`,
//! `finite_return`) take `&Arc<Arrival>` and, before any probe or mutation, refuse unless the source lies
//! on the torus and is the very object the comparison was issued for ([`CrossMediumPassage::admit_source`]:
//! pointer identity; a source reconstructed with equal values is another declared object and is refused,
//! an `Arc` clone shares the object and passes, and a dropped source is named unavailable). Equal first
//! jet is not identity: two arrivals can reproduce the same `φ` and `g` at one stiffness and differ at
//! another (the test `a_source_with_equal_first_jet_is_refused_by_identity`). The operation then
//! streams the source under the producing law and also requires it to reproduce the issued `φ` and
//! `g` (`deposit`, `recompared`) or both perceptions' `φ` and full `g` (`finite_return`), a numerical
//! guard beside the identity. The identity binds the provenance of an exterior terrain object; it is
//! not a decoder or a retention theorem. Delayed source re-reading is not admitted in this passage.
//! The receiver's receipt (the executed ticks, each mode's points, quadrances and turns per tick) scales
//! with the span and is valid receiver output, kept beside the comparison and excluded from the
//! learning operands; it is not a claim of what is retained.
//!
//! [definition; agent-inferred] **The deposit.** The direction is the descent covector in the
//! weights' own coordinates, `Δ = −g` (agent-inferred: the identity metric; the weights carry no
//! Gram), `a = |g|²`, the covector scale `c = max_k |Δ_k|/w_k` (so no weight moves past its own
//! value), and a curvature `C₀ = Σ_t |δn_t|²` read on the tangent column along `Δ` streamed with the
//! primal (the Gauss–Newton term). [`CertifiedStep::certify`] gives the largest dyadic `η` with `ηC₀ ≤ a`,
//! `ηc ≤ 1`. Each weight's move `ηΔ_k` lands on its grain ([`land_on_grain`]; the grain follows a
//! move that vanished below it), and the curvature is then read **at the material the step would
//! publish**, exactly: `C_η = 2(φ(θ′) − φ(θ) + ηa)/η²` of a probe passage at the landed weights `θ′`.
//! The step is halved until [`CertifiedStep::admits`] it, which is `φ(θ′) ≤ φ(θ) − ½ηa` exactly: the
//! certified decrease holds at what is published, not only on the ray (the ray's point carries the
//! covector's own digits, the landed one the grain's). The storage form is
//! certified `Q′ ⪯ (1 + ε)Q` by the producer's storage return. The founding element relations are
//! declared full rank and checked by exact inertia ([`Bank::found`], F9's first branch), and every
//! successor stays so.
//!
//! [definition] **Never the same occurrence.** A later identical arrival meets a Holarchy that still
//! carries the earlier one; its news is the forced passage under the deposited law (checked), an
//! equivalent effect read through the same receiver, never the same occurrence.
//!
//! [definition; agent-inferred, October 11] **A perception is an issued comparison**
//! ([`IssuedComparison`], the one binding the reception owner states). The passage issues it at the
//! end of a reception through [`JointProducer::compare`], with the baseline `φ`, the covector `g` and
//! the weak identity of the arrival as its differential payload, and the **declaration** of the law it was produced
//! under ([`Declaration`]: the medium, the placement, the incidence coordinates, the receiving family
//! and the producing stiffness weights, by value). Every field of a [`Perception`] and of a
//! [`Covector`] is private, so neither is caller-authored. The return and the deposit are read only
//! for a comparison this producer issued on its present law; the deposit publishes its successor
//! under the return the producer issued for it ([`JointProducer::return_storage_under`]), and a
//! finite return reads only the return issued for the comparison it compares.
//! - Equal primal trajectories do not identify a coordinate return. A bank whose incidence rows
//!   `[1; 2]` are swapped to `[2; 1]` has the same `C = K = 5` and the same trajectories, and the
//!   returns `[a, 4a]` and `[4a, a]`: a perception of the one is refused by the other.
//! - A perception produced elsewhere under an equal declaration is consumed only through
//!   [`CrossMediumPassage::recompared`], the **current-producer comparison**: this passage runs its
//!   own forced response from rest under its present law and issues a fresh comparison for it
//!   ([`JointProducer::recompare`]). Under the linear acoustic law the news is independent of the
//!   carried opening, checked at every reception, so the two openings are equivalent through the
//!   equal declaration and the equal baseline; no endpoint of the foreign passage is reversed or
//!   carried.
//!
//! The computational object is the helical pair interaction: the rings are parametrons, and a ring
//! joined to two boundary vertices with opposite orientation is a pair contact between them. Of the
//! winding guide's objects this owner touches the **helix** (each mode's phase and its whole
//! turns), the **pair** (the contact rings), **faces and placement** (the mode charts, C8) and the
//! **tube** (the torus span the arrival crosses); cell holonomy and the tower thread stay attached
//! and unclaimed.

use std::sync::{Arc, Weak};

use num_bigint::BigUint;
use num_traits::{One, Signed, Zero};

use crate::hnn::constitution::Lattice;
use crate::holon::conformance::check_declared_advance;
use crate::holon::deposition::{CertifiedStep, GrainLanding, land_on_grain};
use crate::holon::law::{EnergyBalance, HolonLaw, ReferenceHolon, Scheme};
use crate::holon::variation::{ColumnError, ColumnLaw, TickColumns};
use crate::holon::parametron::{Parametron, ParametronError};
use crate::holon::{Holon, HolonError, HolonState};
use crate::navigator::Clock;
use crate::physics::information::{BathEntropy, ClosedEntropy};
use crate::physics::thermal::{Reservoir, SecondLaw};
use crate::ratio::Rat;
use crate::ratio::linear::ExactRatMatrix;
use crate::ratio::linear::inertia::{SymmetricForm, inertia};
use crate::ratio::linear::vector::{add, dot, scale, sub};
use crate::ratio::polynomial::RationalPolynomial;
use crate::ratio::surprisal::SymbolicSurprisal;
use crate::receiver::globe::{CausalChord, GaussianChart, PhaseReader, PhaseSeries};
use crate::receiver::receipt::{ReceiptLaw, RegionChart};
use crate::receiver::reception::continuation::{
    BoundJointState, BoundJointStep, ComparisonReturn, IssuedComparison, JointProducer,
    StorageReturn,
};
use crate::receiver::reception::{JointLaw, ReceiverFace};

use super::super::FluidError;
use super::{Couplings, FluidMedium, FluidState, PressurePort};

fn refused(what: &'static str) -> FluidError {
    FluidError::Holon(HolonError::ConformanceFailed { what })
}

fn parametron(error: ParametronError) -> FluidError {
    match error {
        ParametronError::Linear(error) => FluidError::Linear(error),
        _ => refused("a bank's element relations are a parametron's (nonnegative weights of its branches)"),
    }
}

impl From<ColumnError> for FluidError {
    fn from(error: ColumnError) -> Self {
        match error {
            ColumnError::Population {
                directions,
                columns,
            } => FluidError::Shape {
                what: "one tangent column per weight direction",
                expected: directions,
                found: columns,
            },
            ColumnError::TickCount => {
                refused("the ticks a stream's columns have followed fit their count")
            }
        }
    }
}

fn zeros(extent: usize) -> Vec<Rat> {
    vec![Rat::zero(); extent]
}

fn half() -> Rat {
    Rat::new(1.into(), 2.into())
}

// -------------------------------------------------------------------------------------------
// the bank: a parametron behind its boundary, its stiffness weights on their grains

/// [definition; agent-inferred, October 11] **The bank's element relations**: a parametron
/// (incidence, capacity and inverse-inductance weights), its node dissipation and its boundary
/// incidence (nodes × boundary vertices), with each stiffness weight on its own dyadic grain and the
/// remainder it carries below it. Deposition moves the stiffness weights only (a storage-only
/// successor); the capacity, dissipation and boundary are the Holon's coupling and stay.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Bank {
    ring: Parametron,
    dissipation: ExactRatMatrix,
    boundary: ExactRatMatrix,
    grains: Vec<Lattice>,
    carried: Vec<Rat>,
}

/// The coarsest dyadic grain holding a weight: `2^(−L)` with `2^L` its denominator.
fn grain_of(weight: &Rat) -> Result<Lattice, FluidError> {
    let denominator = weight.denom().magnitude().clone();
    let exponent = denominator.bits().saturating_sub(1);
    if denominator != BigUint::one() << exponent {
        return Err(refused("a stiffness weight lies on a dyadic grain (its denominator a power of two)"));
    }
    u32::try_from(exponent)
        .map(Lattice::new)
        .map_err(|_| refused("a stiffness weight's grain within u32 levels"))
}

impl Bank {
    /// [definition; agent-inferred, October 11] **Found a bank** (F9, its first branch): refused
    /// unless the capacity is invertible and the founding storage form `blockdiag(K, C)` is full rank
    /// by exact inertia (positive definite), so no deposit has a silent storage or stiffness
    /// direction to reopen. Each stiffness weight's grain is the coarsest dyadic lattice holding it
    /// (agent-inferred: the declaration's own grain, not a tuned one), carrying nothing.
    pub fn found(
        ring: Parametron,
        dissipation: ExactRatMatrix,
        boundary: ExactRatMatrix,
    ) -> Result<Self, FluidError> {
        let grains = ring
            .inverse_inductance()
            .iter()
            .map(grain_of)
            .collect::<Result<Vec<_>, _>>()?;
        let carried = zeros(grains.len());
        let bank = Self {
            ring,
            dissipation,
            boundary,
            grains,
            carried,
        };
        bank.certify()?;
        Ok(bank)
    }

    /// The full-rank check and the grains' hold on the weights and their carries.
    fn certify(&self) -> Result<(), FluidError> {
        self.ring.capacitance().map_err(parametron)?.inverse()?;
        let storage = self.storage()?;
        let signs = inertia(&storage);
        if signs.negative != 0 || signs.zero != 0 {
            return Err(refused(
                "the bank's storage and stiffness forms are full rank by exact inertia (F9: no silent direction for a deposit to reopen)",
            ));
        }
        let weights = self.ring.inverse_inductance();
        if self.grains.len() != weights.len() || self.carried.len() != weights.len() {
            return Err(refused(
                "each stiffness weight has exactly one grain and one carried remainder",
            ));
        }
        // [definition; agent-inferred, October 11] This consumer's hypothesis, beyond F9's full rank:
        // the deposit's trust scale reads `|d_k| / w_k` on every branch, so every stiffness weight is
        // strictly positive. A full-rank storage does not imply it (one node with incidence `[1; 1]`,
        // capacities and stiffnesses `[1, 0]`: `diag(K, C) = I` with a zero branch).
        if weights.iter().any(|weight| !weight.is_positive()) {
            return Err(refused(
                "each stiffness weight of a learning bank is strictly positive (the deposit's trust scale divides by it)",
            ));
        }
        for ((weight, grain), carried) in weights.iter().zip(&self.grains).zip(&self.carried) {
            let bound = grain.unit() * half();
            if !grain.contains(weight) || carried.abs() > bound || carried == &bound {
                return Err(refused(
                    "each stiffness weight lies on its grain and carries less than half its unit",
                ));
            }
        }
        Ok(())
    }

    /// The bank as a Holon behind its boundary ([`Parametron::holon_behind`]).
    pub fn holon(&self) -> Result<Holon, FluidError> {
        Ok(self.ring.holon_behind(&self.dissipation, &self.boundary)?)
    }

    /// Its storage form `blockdiag(K, C)` on `(x, ẋ)`.
    pub fn storage(&self) -> Result<SymmetricForm, FluidError> {
        Ok(self.holon()?.port_holon().storage().clone())
    }

    /// [definition] **The bank's globe**: the chord of `C ẍ + D ẋ + K x = P u` read at its
    /// boundary ([`CausalChord::second_order`]).
    pub fn globe(&self) -> Result<CausalChord, FluidError> {
        Ok(CausalChord::second_order(
            &self.ring.capacitance().map_err(parametron)?,
            &self.ring.stiffness().map_err(parametron)?,
            &self.dissipation,
            &self.boundary,
        )?)
    }

    /// The stiffness branch weights.
    pub fn weights(&self) -> &[Rat] {
        self.ring.inverse_inductance()
    }

    pub fn grains(&self) -> &[Lattice] {
        &self.grains
    }

    /// The remainders each weight carries below its grain (the material's unresolved fibre).
    pub fn carried(&self) -> &[Rat] {
        &self.carried
    }

    pub fn ring(&self) -> &Parametron {
        &self.ring
    }

    pub fn boundary(&self) -> &ExactRatMatrix {
        &self.boundary
    }

    pub fn dissipation(&self) -> &ExactRatMatrix {
        &self.dissipation
    }

    fn nodes(&self) -> usize {
        self.ring.nodes()
    }

    /// The same bank with its stiffness weights, grains and carries replaced, certified again.
    fn succeeded(
        &self,
        weights: Vec<Rat>,
        grains: Vec<Lattice>,
        carried: Vec<Rat>,
    ) -> Result<Self, FluidError> {
        let bank = Self {
            ring: self.ring.with_stiffness(weights).map_err(parametron)?,
            dissipation: self.dissipation.clone(),
            boundary: self.boundary.clone(),
            grains,
            carried,
        };
        bank.certify()?;
        Ok(bank)
    }
}

// -------------------------------------------------------------------------------------------
// the declaration: the identity of the law a comparison is produced under

/// [definition; agent-inferred, October 11] **A passage's founding declaration, by value**: the
/// medium it runs (the torus's extents, the material's bulk modulus, density and viscosity, the
/// fibre's width and the tick), the placement (the boundary vertices in port order), and the founding
/// bank's incidence coordinates, capacities, stiffness weights, dissipation and boundary. The
/// declared receiving family is a function of it ([`ReceivingFamily::of`]: the founding bank's chord
/// and charts at the tick), so equal declarations have the same receiver. Equal primal trajectories
/// do not identify it: the incidence `[1; 2]` and `[2; 1]` give the same `C`, `K` and trajectories
/// and swapped stiffness-coordinate returns.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Founding {
    extents: Vec<usize>,
    bulk: Rat,
    density: Rat,
    viscosity: Rat,
    fibre: usize,
    step: Rat,
    vertices: Vec<usize>,
    incidence: ExactRatMatrix,
    capacity: Vec<Rat>,
    weights: Vec<Rat>,
    dissipation: ExactRatMatrix,
    boundary: ExactRatMatrix,
}

impl Founding {
    fn declared(medium: &FluidMedium, vertices: &[usize], bank: &Bank) -> Self {
        Self {
            extents: medium.torus().extents().to_vec(),
            bulk: medium.material().bulk().clone(),
            density: medium.material().density().clone(),
            viscosity: medium.material().viscosity().clone(),
            fibre: medium.fibre().width(),
            step: medium.tick_length().clone(),
            vertices: vertices.to_vec(),
            incidence: bank.ring.incidence().clone(),
            capacity: bank.ring.capacity().to_vec(),
            weights: bank.ring.inverse_inductance().to_vec(),
            dissipation: bank.dissipation.clone(),
            boundary: bank.boundary.clone(),
        }
    }
}

/// The words of a matrix: its rows, its columns and its entries row by row.
fn matrix_words(matrix: &ExactRatMatrix) -> String {
    std::iter::once(matrix.rows().to_string())
        .chain(std::iter::once(matrix.columns().to_string()))
        .chain(matrix.entries().iter().map(ToString::to_string))
        .collect::<Vec<_>>()
        .join(" ")
}

impl Founding {
    /// The exact text: one keyed line per part (a continuation's declaration of the passage it
    /// continues).
    fn text(&self) -> String {
        let ratios = |values: &[Rat]| values.iter().map(ToString::to_string).collect::<Vec<_>>().join(" ");
        let counts = |values: &[usize]| values.iter().map(ToString::to_string).collect::<Vec<_>>().join(" ");
        format!(
            "founding-extents {}\nfounding-material {} {} {} {} {}\nfounding-vertices {}\nfounding-incidence {}\nfounding-capacity {}\nfounding-weights {}\nfounding-dissipation {}\nfounding-boundary {}\n",
            counts(&self.extents),
            self.bulk,
            self.density,
            self.viscosity,
            self.step,
            self.fibre,
            counts(&self.vertices),
            matrix_words(&self.incidence),
            ratios(&self.capacity),
            ratios(&self.weights),
            matrix_words(&self.dissipation),
            matrix_words(&self.boundary),
        )
    }
}

/// [definition; agent-inferred, October 11] **The declaration of the law a comparison was produced
/// under**: the founding declaration and the stiffness weights the law carried. A comparison of
/// another declaration is not this passage's, whatever its primal readings.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Declaration {
    founding: Founding,
    producing: Vec<Rat>,
}

// -------------------------------------------------------------------------------------------
// the declared receiving family

/// [definition; agent-inferred, October 11] **One mode's reading of a passage**: the line's
/// factor, whether every state's part on the mode is zero, and, where the line has a Gaussian chart,
/// its magnitude and phase series with their carry.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModeReading {
    pub mode: usize,
    pub factor: RationalPolynomial,
    pub silent: bool,
    pub series: Option<PhaseSeries>,
}

/// [definition; agent-inferred, October 11] **The declared receiving family**: the founding bank's
/// chord with its modes' Gaussian charts, and the founding bank's own law for an independent
/// occurrence that reads a release. It is fixed at the founding, so every later reading goes
/// through the same receiver, charts and transport, whatever the deposits moved.
#[derive(Clone, Debug)]
pub struct ReceivingFamily {
    chord: CausalChord,
    charts: Vec<Option<GaussianChart>>,
    reader: ReferenceHolon,
}

/// [definition; agent-inferred, October 11] **The family's modes being read one bank state at a time**:
/// whether every state so far has had no part on each mode, and each Gaussian-chart mode's
/// magnitude and phase series with its carry ([`PhaseReader`]). The series are the receipt's output;
/// no state is kept.
pub struct ModeReader<'a> {
    family: &'a ReceivingFamily,
    silent: Vec<bool>,
    series: Vec<Option<PhaseReader>>,
}

impl ModeReader<'_> {
    /// **Read the next bank state** on every mode.
    pub fn push(&mut self, state: &[Rat]) -> Result<(), FluidError> {
        for (mode, line) in self.family.chord.modes().iter().enumerate() {
            if self.silent[mode] && line.projector().apply(state)?.iter().any(|x| !x.is_zero()) {
                self.silent[mode] = false;
            }
            if let (Some(reader), Some(chart)) = (&mut self.series[mode], &self.family.charts[mode]) {
                reader.push(chart, state)?;
            }
        }
        Ok(())
    }

    /// The modes' readings of the states pushed.
    pub fn finish(self) -> Vec<ModeReading> {
        self.family
            .chord
            .modes()
            .iter()
            .zip(self.silent)
            .zip(self.series)
            .enumerate()
            .map(|(mode, ((line, silent), series))| ModeReading {
                mode,
                factor: line.factor().clone(),
                silent,
                series: series.map(PhaseReader::finish),
            })
            .collect()
    }
}

impl ReceivingFamily {
    fn of(bank: &Bank, step: &Rat) -> Result<Self, FluidError> {
        let chord = bank.globe()?;
        let charts = (0..chord.modes().len())
            .map(|mode| chord.gaussian_chart(mode))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(Self {
            chord,
            charts,
            reader: ReferenceHolon::new(bank.holon()?, step.clone(), Scheme::Midpoint)?,
        })
    }

    pub fn chord(&self) -> &CausalChord {
        &self.chord
    }

    pub fn charts(&self) -> &[Option<GaussianChart>] {
        &self.charts
    }

    /// **Read a series of bank states on the family's modes** ([`ModeReading`]): the states pushed
    /// one at a time through [`ModeReader`].
    pub fn read(&self, states: &[Vec<Rat>]) -> Result<Vec<ModeReading>, FluidError> {
        let mut reader = self.reader();
        for state in states {
            reader.push(state)?;
        }
        Ok(reader.finish())
    }

    /// **A reader of the family's modes, state by state** ([`ModeReader`]): what a passage streams as
    /// it executes. It holds the receipt's output series only, never the states.
    pub fn reader(&self) -> ModeReader<'_> {
        ModeReader {
            family: self,
            silent: vec![true; self.chord.modes().len()],
            series: self
                .charts
                .iter()
                .map(|chart| chart.as_ref().map(GaussianChart::reader))
                .collect(),
        }
    }

    /// [definition; agent-inferred, October 11] **An independent globe reads a release**: a separate
    /// occurrence of the founding bank, at rest, receives the released boundary pressures as its
    /// port efforts (their midpoint over each tick, through its own checked advance), with no
    /// back-action on the medium; its states are read on the family's modes.
    pub fn read_release(&self, release: &Release) -> Result<Vec<ModeReading>, FluidError> {
        let sigma = self.reader.holon().counts().storage;
        let mut state = HolonState::new(zeros(sigma));
        let mut states = Vec::with_capacity(release.pressures.len().saturating_sub(1));
        for pair in release.pressures.windows(2) {
            let midpoint: Vec<Rat> = pair[0]
                .iter()
                .zip(&pair[1])
                .map(|(a, b)| (a + b) * half())
                .collect();
            let checked = check_declared_advance(&self.reader, &state, &midpoint)?;
            state = checked.into_state();
            states.push(state.configuration.clone());
        }
        self.read(&states)
    }
}

// -------------------------------------------------------------------------------------------
// readings

/// [definition] **An arrival**: node sources injected at one vertex, one value per tick, over the
/// span the passage listens (trailing zeros listen without injecting).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Arrival {
    vertex: usize,
    waveform: Vec<Rat>,
}

impl Arrival {
    pub fn new(vertex: usize, waveform: Vec<Rat>) -> Self {
        Self { vertex, waveform }
    }

    pub fn vertex(&self) -> usize {
        self.vertex
    }

    pub fn waveform(&self) -> &[Rat] {
        &self.waveform
    }

    /// The node sources at tick `t`.
    fn at(&self, tick: usize, vertices: usize) -> Vec<Rat> {
        let mut sources = zeros(vertices);
        sources[self.vertex] = self.waveform[tick].clone();
        sources
    }
}

/// [definition; agent-inferred, October 11] **One tick's balances, joint and thermodynamic** (C1,
/// C6, C9): the medium's receipt and the bank's, the power the arrival delivered, the interface
/// power (the medium's bank-port power plus the bank's own, exactly zero at a power-neutral join),
/// the heat to the reservoir (the bank's dissipation and the medium's viscous heat), the joint
/// stored change `ΔE_s + ΔE_bank` and its residual against the declared terms, and the closed
/// entropy account against the ideal reservoir (G13's scope): the passage's mechanical state is one
/// point, so its ensemble entropy does not change, and the reservoir gains `Q/T`, booked in bits by
/// the declared unit `k_B ln 2` (agent-inferred).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TickReading {
    pub medium: EnergyBalance,
    pub bank: EnergyBalance,
    pub arrival: Rat,
    pub interface: Rat,
    pub heat: Rat,
    pub joint: Rat,
    pub residual: Rat,
    pub entropy: ClosedEntropy,
    pub second_law: SecondLaw,
}

/// The comparison's differential payload: the covector `g_k = ∂φ/∂w_k` of the declared comparison at
/// the producing law, streamed forward while the arrival was received, and the identity of the
/// source it was streamed from: a non-owning pointer, so the comparison keeps neither the waveform
/// nor the source alive (module header, "The source is an identity, not a copy").
#[derive(Clone, Debug)]
struct Differential {
    gradient: Vec<Rat>,
    source: Weak<Arrival>,
}

/// The return's payload: the loci the covector touched (`g_k ≠ 0`).
#[derive(Clone, Debug, PartialEq, Eq)]
struct Gradient {
    reached: Vec<usize>,
}

type Comparison = IssuedComparison<FluidMedium, Declaration, Differential>;
type Answer = ComparisonReturn<FluidMedium, Declaration, Differential, Gradient>;

/// [definition; agent-inferred, October 11] **What the globe perceived of an arrival**: an issued
/// comparison ([`IssuedComparison`], module header) whose baseline is the declared comparison
/// `φ = ½ Σ |n_t|²` of the face's news (the executed face less the free continuation's, equal to the
/// forced passage's), its covector `g` (the differential payload) and the declaration of its
/// producing law; and, beside them, the receiver's receipt: the medium clock at its opening, the
/// executed ticks' balances, each mode's reading of the news states (points, quadrances and whole
/// turns per tick), the excited and silent modes, the first tick count after which the arrival had
/// reached the bank and the arrival's graph distance to the boundary. The receipt scales with the
/// span and is valid receiver output, accounted apart from the learning operands: the comparison
/// keeps `φ`, `g`, the declaration and the weak identity of its source, and **no state of the passage,
/// no per-tick news, no multiplier and no waveform**. Every field is private: a perception is issued by [`CrossMediumPassage::receive`]
/// or re-issued by [`CrossMediumPassage::recompared`], and read through its getters.
#[derive(Debug)]
pub struct Perception {
    comparison: Comparison,
    opened: u64,
    ticks: Vec<TickReading>,
    modes: Vec<ModeReading>,
    excited: Vec<usize>,
    silent: Vec<usize>,
    reached: Option<usize>,
    distance: usize,
}

impl Perception {
    /// The medium clock when the arrival opened.
    pub fn opened(&self) -> u64 {
        self.opened
    }

    /// The executed ticks' balances.
    pub fn ticks(&self) -> &[TickReading] {
        &self.ticks
    }

    /// The comparison's covector `g_k = ∂φ/∂w_k` at the producing law, as issued.
    pub fn gradient(&self) -> &[Rat] {
        &self.comparison.payload().gradient
    }

    /// The declared comparison `φ = ½ Σ |n_t|²`, as issued.
    pub fn score(&self) -> &Rat {
        self.comparison.baseline()
    }

    /// Each mode's reading of the news states.
    pub fn modes(&self) -> &[ModeReading] {
        &self.modes
    }

    pub fn excited(&self) -> &[usize] {
        &self.excited
    }

    pub fn silent(&self) -> &[usize] {
        &self.silent
    }

    /// The first tick count after which the arrival had reached the bank.
    pub fn reached(&self) -> Option<usize> {
        self.reached
    }

    /// The arrival's graph distance to the boundary.
    pub fn distance(&self) -> usize {
        self.distance
    }

    /// The stiffness weights the perception was produced under.
    pub fn weights(&self) -> &[Rat] {
        &self.comparison.declaration().producing
    }
}

/// [definition; agent-inferred, October 11] **The comparison's return to the bank's weights**: the
/// covector `g_k = ∂φ/∂w_k` the comparison carries (streamed forward at the reception), the loci it
/// touched (`g_k ≠ 0`), and the check `⟨g, Δ⟩ = Σ_t ⟨n_t, δn_t⟩` on the tangent column along the descent
/// direction (read in [`DepositReading::tangent_pairing`]). It is issued by
/// [`CrossMediumPassage::returned`] for one comparison ([`ComparisonReturn`]) and read through its
/// getters.
#[derive(Debug)]
pub struct Covector {
    answer: Answer,
}

impl Covector {
    /// `g_k = ∂φ/∂w_k` on the stiffness weights.
    pub fn covector(&self) -> &[Rat] {
        &self.answer.comparison_payload().gradient
    }

    /// The loci it touched (`g_k ≠ 0`).
    pub fn reached(&self) -> &[usize] {
        &self.answer.payload().reached
    }
}

/// [definition; agent-inferred, October 11] **One probe of the step**: the step's exponent, the score
/// at the material the step would publish (`θ` with `ηΔ` landed on the weights' grains, a
/// counterfactual passage), the curvature that score reads on the step's quadratic model,
/// `C = 2(φ(θ′) − φ(θ) + ηa)/η²`, and whether the step admits it (`ηC ≤ a`, which is
/// `φ(θ′) ≤ φ(θ) − ½ηa`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Probe {
    pub exponent: i64,
    pub score: Rat,
    pub secant: Rat,
    pub admitted: bool,
}

/// The finite return's terms read forward: see [`CrossMediumPassage::finite_streamed`].
struct FiniteStream {
    first: Rat,
    cross: Rat,
    quadratic: Rat,
    score_before: Rat,
    score_after: Rat,
    gradient_before: Vec<Rat>,
    gradient_after: Vec<Rat>,
}

/// [definition; agent-inferred, October 11] **The finite return identity on a deposit** (module
/// header): `φ(θ′) − φ(θ) = first + cross + quadratic`, `first = ⟨g, Δθ⟩` on the landed move,
/// `cross` the finite cross term, `quadratic = ½ Σ |n′_t − n_t|²`, each exact, and whether the sum
/// closes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FiniteReturn {
    pub change: Rat,
    pub first: Rat,
    pub cross: Rat,
    pub quadratic: Rat,
    pub closes: bool,
}

/// [definition; agent-inferred, October 11] **A deposit's reading**: the return, the certified step
/// with its probes, each weight's landing on its grain, the weights before and after, the certified
/// growth `ε` (`Q′ ⪯ (1 + ε)Q`), the producer's storage return (the work at the held state), the
/// scores it was certified against (`φ(θ)`, the certified bound `φ(θ) − ½ηa`, and `φ(θ′)` at the
/// published material) and the pairing check of the covector with the tangent column. `step` is `None` when the covector is zero (nothing descends,
/// nothing moves).
#[derive(Debug)]
pub struct DepositReading {
    pub returned: Covector,
    pub step: Option<CertifiedStep>,
    pub curvature: Rat,
    pub probes: Vec<Probe>,
    pub landings: Vec<GrainLanding>,
    pub before: Vec<Rat>,
    pub after: Vec<Rat>,
    pub epsilon: Rat,
    pub storage: Option<StorageReturn>,
    pub score: Rat,
    pub bound: Rat,
    pub published: Rat,
    pub tangent_pairing: (Rat, Rat),
    pub commit: ClosedEntropy,
}

/// [definition; agent-inferred, October 11] **A release**: the boundary pressures at each section
/// of a passage run from a declared prelude with nothing arriving, and its ticks' balances.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Release {
    pub pressures: Vec<Vec<Rat>>,
    pub ticks: Vec<TickReading>,
}

// -------------------------------------------------------------------------------------------
// the return's chart of the executed tick

/// A point of the Holarchy: the medium's pressure and velocity and the bank's state.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Point {
    p: Vec<Rat>,
    u: Vec<Rat>,
    y: Vec<Rat>,
}

/// [definition; agent-inferred, October 11] **The executed tick as a linear map, with its material sensitivity**
/// (module header). Built from the declared material and checked against every executed tick it is
/// used on: a forward through it reproduces the forced passage exactly, or the return is refused.
struct ReturnChart {
    medium: Arc<FluidMedium>,
    vertices: Vec<usize>,
    on_boundary: Vec<bool>,
    m: usize,
    n: usize,
    s_inverse: ExactRatMatrix,
    r: ExactRatMatrix,
    c_inverse: ExactRatMatrix,
    rows: Vec<Vec<Rat>>,
    boundary: ExactRatMatrix,
}

impl ReturnChart {
    fn new(medium: &Arc<FluidMedium>, vertices: &[usize], bank: &Bank) -> Result<Self, FluidError> {
        let (m, n) = (vertices.len(), bank.nodes());
        let h = medium.tick_length();
        let k = medium.material().bulk();
        let c_inverse = bank.ring.capacitance().map_err(parametron)?.inverse()?;
        let stiff = c_inverse.multiply(&bank.ring.stiffness().map_err(parametron)?)?;
        let damp = c_inverse.multiply(&bank.dissipation)?;
        let drive = c_inverse.multiply(&bank.boundary)?;
        let dim = m + 2 * n;
        // W = (q, x, v): q̇ = inflow − Pᵀv, ẋ = v, v̇ = C⁻¹(−Kx − Dv + K P q).
        let generator = ExactRatMatrix::shaped(
            dim,
            dim,
            (0..dim)
                .map(|row| {
                    (0..dim)
                        .map(|column| -> Result<Rat, FluidError> {
                            Ok(match (row, column) {
                                (j, c) if j < m && c >= m + n => -bank.boundary.get(c - m - n, j)?.clone(),
                                (r, c) if (m..m + n).contains(&r) && c == r + n => Rat::one(),
                                (r, c) if r >= m + n && c < m => k * drive.get(r - m - n, c)?,
                                (r, c) if r >= m + n && (m..m + n).contains(&c) => -stiff.get(r - m - n, c - m)?.clone(),
                                (r, c) if r >= m + n && c >= m + n => -damp.get(r - m - n, c - m - n)?.clone(),
                                _ => Rat::zero(),
                            })
                        })
                        .collect::<Result<Vec<_>, _>>()
                })
                .collect::<Result<Vec<_>, _>>()?,
        )?;
        let identity = ExactRatMatrix::identity(dim)?;
        let halfstep = h * half();
        let s = identity.subtract(&generator.scaled(&halfstep))?;
        let r = identity.add(&generator.scaled(&halfstep))?;
        let s_inverse = s.inverse()?;
        let mut on_boundary = vec![false; medium.torus().vertices()];
        for vertex in vertices {
            on_boundary[*vertex] = true;
        }
        Ok(Self {
            medium: Arc::clone(medium),
            vertices: vertices.to_vec(),
            on_boundary,
            m,
            n,
            s_inverse,
            r,
            c_inverse,
            rows: bank.ring.incidence().to_rows(),
            boundary: bank.boundary.clone(),
        })
    }

    /// The forward map, with an optional term added to the boundary block's right side.
    fn forward(&self, point: &Point, arrival: &[Rat], extra: Option<&[Rat]>) -> Result<Point, FluidError> {
        let incidence = self.medium.chain().incidence();
        let (h, k, rho) = (
            self.medium.tick_length(),
            self.medium.material().bulk(),
            self.medium.material().density(),
        );
        let u = sub(&point.u, &scale(&(h / rho), &incidence.grad(&point.p)?));
        let inflow = incidence.div(&u)?;
        let mut p = point.p.clone();
        for (vertex, value) in p.iter_mut().enumerate() {
            if !self.on_boundary[vertex] {
                *value += h * k * (&inflow[vertex] + &arrival[vertex]);
            }
        }
        let mut w: Vec<Rat> = self.vertices.iter().map(|v| &point.p[*v] / k).collect();
        w.extend(point.y.iter().cloned());
        let mut rhs = self.r.apply(&w)?;
        for (j, vertex) in self.vertices.iter().enumerate() {
            rhs[j] += h * (&inflow[*vertex] + &arrival[*vertex]);
        }
        if let Some(extra) = extra {
            rhs = add(&rhs, extra);
        }
        let next = self.s_inverse.apply(&rhs)?;
        for (j, vertex) in self.vertices.iter().enumerate() {
            p[*vertex] = k * &next[j];
        }
        Ok(Point {
            p,
            u,
            y: next[self.m..].to_vec(),
        })
    }

    /// `(h/2) G_Δ z` on the boundary block: the executed map's material sensitivity along `Δ`, the
    /// source of a tangent column ([`Stream`]).
    fn directed(&self, direction: &[Rat], before: &[Rat], after: &[Rat]) -> Result<Vec<Rat>, FluidError> {
        let n = self.n;
        let h = self.medium.tick_length();
        let z = add(&before[..n], &after[..n]);
        let mut force = zeros(n);
        for (row, delta) in self.rows.iter().zip(direction) {
            let reach = delta * dot(row, &z);
            for (f, b) in force.iter_mut().zip(row) {
                *f += &reach * b;
            }
        }
        let pushed = self.c_inverse.apply(&force)?;
        let mut extra = zeros(self.m + 2 * n);
        for (i, value) in pushed.iter().enumerate() {
            extra[self.m + n + i] = -(h * half()) * value;
        }
        Ok(extra)
    }

    /// The face `Pᵀ(v_t + v_(t+1))/2`.
    fn face(&self, before: &[Rat], after: &[Rat]) -> Result<Vec<Rat>, FluidError> {
        let n = self.n;
        let rate: Vec<Rat> = before[n..]
            .iter()
            .zip(&after[n..])
            .map(|(a, b)| (a + b) * half())
            .collect();
        Ok(self.boundary.transpose()?.apply(&rate)?)
    }
}

// -------------------------------------------------------------------------------------------
// the forward-mode stream

/// [definition; agent-inferred, October 11] **The forced passage from rest, streamed forward with a
/// tangent column per direction** (the cross-medium record, "The forward-mode stream"). The primal is
/// `W_(t+1) = T W_t + B a_t`, the executed midpoint map [`ReturnChart::forward`]. For a direction `d`
/// in the stiffness weights the column `J_t = ∂W_t/∂d` obeys the same map with the material
/// sensitivity as its source:
///
/// ```text
/// S J_(t+1) = R J_t + (h/2) G′_d (W_t + W_(t+1)),   J_0 = 0,   G′_d = −C⁻¹ Σ_k d_k b_kᵀ b_k on (v, x)
/// ```
///
/// (the medium, shear and source terms are the primal's own; [`ReturnChart::directed`] is the
/// sensitivity row). It holds the primal point and the columns, one point per direction, in the one
/// owner of live columns ([`TickColumns`], `holon::variation`), which each tick replaces by its
/// successor: no state array, no multiplier, and no inverse of `R` (the midpoint map `S⁻¹R` can be
/// singular). That owner also advances the HNN's contact columns
/// (`hnn::word::variation::HeldContactVariation`, in the Word's live tick) and carries the same
/// `J_next = T J + b` law; only the adapter is the medium's own: the sensitivity rows here are the
/// acoustic chart's ([`PassageColumns`]), the Word's are its contact tick's.
struct Stream<'a> {
    chart: &'a ReturnChart,
    arrival: &'a Arrival,
    vertices: usize,
    silent: Vec<Rat>,
    tick: usize,
    point: Point,
    columns: TickColumns<Vec<Rat>, Point>,
}

/// One tick of a stream: the face `n_t` and each column's `∂n_t/∂d = Pᵀ(J_t + J_(t+1))_v/2`.
struct StreamTick {
    face: Vec<Rat>,
    tangents: Vec<Vec<Rat>>,
}

/// The executed tick a stream's columns follow: the bank's state at its start and end, whose sum the
/// stiffness sensitivity reads ([`ReturnChart::directed`]).
struct PrimalTick<'a> {
    before: &'a [Rat],
    after: &'a [Rat],
}

/// [definition; agent-inferred, October 11] **The acoustic passage's adapter of the column law**
/// ([`ColumnLaw`], `holon::variation`): the executed midpoint map with the material sensitivity as its
/// source, `S J⁺ = R J + (h/2) G′_d (W + W⁺)` — [`ReturnChart::forward`] on the column with no arrival
/// and the sensitivity row [`ReturnChart::directed`] as the extra right side. `S`, never `R⁻¹`.
struct PassageColumns<'a> {
    chart: &'a ReturnChart,
    silent: &'a [Rat],
}

impl ColumnLaw<PrimalTick<'_>> for PassageColumns<'_> {
    type Direction = Vec<Rat>;
    type Column = Point;
    type Error = FluidError;

    fn transport(
        &self,
        tick: &PrimalTick<'_>,
        direction: &Vec<Rat>,
        column: &Point,
    ) -> Result<Point, FluidError> {
        let extra = self.chart.directed(direction, tick.before, tick.after)?;
        self.chart.forward(column, self.silent, Some(&extra))
    }
}

impl<'a> Stream<'a> {
    fn new(
        chart: &'a ReturnChart,
        arrival: &'a Arrival,
        nodes: usize,
        directions: Vec<Vec<Rat>>,
    ) -> Result<Self, FluidError> {
        let vertices = chart.medium.torus().vertices();
        let rest = Point {
            p: zeros(vertices),
            u: zeros(chart.medium.torus().edges()),
            y: zeros(2 * nodes),
        };
        let columns = vec![rest.clone(); directions.len()];
        Ok(Self {
            chart,
            arrival,
            vertices,
            silent: zeros(vertices),
            tick: 0,
            point: rest,
            columns: TickColumns::new(directions, columns)?,
        })
    }

    /// One tick: the primal, then each column by the map and its sensitivity source (the shared
    /// column owner advances them all or none); `None` once the arrival's span is spent.
    fn advance(&mut self) -> Result<Option<StreamTick>, FluidError> {
        if self.tick >= self.arrival.waveform.len() {
            return Ok(None);
        }
        let sources = self.arrival.at(self.tick, self.vertices);
        let next = self.chart.forward(&self.point, &sources, None)?;
        let face = self.chart.face(&self.point.y, &next.y)?;
        let law = PassageColumns {
            chart: self.chart,
            silent: &self.silent,
        };
        let chart = self.chart;
        let tangents = self.columns.advance_read(
            &law,
            &PrimalTick {
                before: &self.point.y,
                after: &next.y,
            },
            |before, after| chart.face(&before.y, &after.y),
        )?;
        self.point = next;
        self.tick += 1;
        Ok(Some(StreamTick { face, tangents }))
    }
}

/// What a stream accumulates, with no history: `φ = ½ Σ |n_t|²`, `g_k = Σ_t ⟨n_t, ∂n_t/∂w_k⟩`, and
/// along a direction `Δ` the Gauss–Newton curvature `Σ |δn_t|²` and the pairing `Σ ⟨n_t, δn_t⟩`,
/// `δn_t = Σ_k Δ_k ∂n_t/∂w_k`. With `z = (n, J_1, …, J_p)` these are selected contractions of the
/// second moment `Σ_t z_t z_tᵀ` (Lean `Holon/QuadraticMoment.contract_quadraticMoment_eq_enumerateQuadraticReceiver`).
struct Sensitivity {
    score: Rat,
    gradient: Vec<Rat>,
    along: Option<(Rat, Rat)>,
}

/// The unit directions of `weights` stiffness weights: one tangent column per weight.
fn unit_directions(weights: usize) -> Vec<Vec<Rat>> {
    (0..weights)
        .map(|k| {
            (0..weights)
                .map(|j| if j == k { Rat::one() } else { Rat::zero() })
                .collect()
        })
        .collect()
}

/// What one forced passage from rest reads, streamed ([`CrossMediumPassage::read_forced`]): the
/// comparison's baseline `φ` and covector `g`, and the receipt's outputs, the modes' series, the
/// first tick count after which the bank was nonzero and the ticks' balances.
struct Forced {
    score: Rat,
    gradient: Vec<Rat>,
    modes: Vec<ModeReading>,
    reached: Option<usize>,
    ticks: Vec<TickReading>,
}

// -------------------------------------------------------------------------------------------
// the continuation

/// [definition; agent-inferred, October 11] **The passage's continuing state, exactly**: the
/// medium's clock and point, the bank's commit and state, its stiffness weights on their grains with
/// their carried remainders, and its deposit count. A remount opens the bank's state through a
/// producer declared at that clock reading (G14: the opening commit is the bound clock's reading),
/// re-founds the Holarchy from the founding declaration with the carried material, and continues:
/// no passage is replayed. It carries the **identity of the founding declaration** it continues
/// (the medium, the placement, the founding bank's incidence coordinates, capacities, stiffness
/// weights, dissipation and boundary, and the reservoir's temperature; [`Founding`]), by value, as
/// `Constitution::continued` carries the constitution's: the restored running dynamics depend on
/// the carried material alone, but the declared receiving family is a function of the founding
/// stiffness, so a remount on a founding that differs only there would restore the same dynamics
/// under another receiver. It is issued by [`CrossMediumPassage::continuation`], written by
/// [`Continuation::text`] and read back by [`Continuation::read`]; a remount refuses another
/// founding declaration and checks every other part against it before any tick.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Continuation {
    founding: Founding,
    temperature: Rat,
    clock: u64,
    pressure: Vec<Rat>,
    velocity: Vec<Rat>,
    commit: u64,
    bank: Vec<Rat>,
    weights: Vec<Rat>,
    grains: Vec<u32>,
    carried: Vec<Rat>,
    deposits: u64,
}

impl Continuation {
    /// The exact text: one keyed line per part, every value an exact ratio.
    pub fn text(&self) -> String {
        let row = |values: &[Rat]| values.iter().map(ToString::to_string).collect::<Vec<_>>().join(" ");
        format!(
            "cross-medium continuation v2\n{}temperature {}\nclock {}\npressure {}\nvelocity {}\ncommit {}\nbank {}\nweights {}\ngrains {}\ncarried {}\ndeposits {}\n",
            self.founding.text(),
            self.temperature,
            self.clock,
            row(&self.pressure),
            row(&self.velocity),
            self.commit,
            row(&self.bank),
            row(&self.weights),
            self.grains.iter().map(ToString::to_string).collect::<Vec<_>>().join(" "),
            row(&self.carried),
            self.deposits,
        )
    }

    /// Read the exact text back, refused at the first malformed line.
    pub fn read(text: &str) -> Result<Self, FluidError> {
        let malformed = || refused("a continuation's text reads line by line, every value an exact ratio");
        let mut lines = text.lines();
        if lines.next() != Some("cross-medium continuation v2") {
            return Err(malformed());
        }
        let mut field = |key: &str| -> Result<Vec<String>, FluidError> {
            let line = lines.next().ok_or_else(malformed)?;
            let mut words = line.split(' ');
            if words.next() != Some(key) {
                return Err(malformed());
            }
            Ok(words.filter(|word| !word.is_empty()).map(str::to_string).collect())
        };
        let ratios = |words: Vec<String>| -> Result<Vec<Rat>, FluidError> {
            words.iter().map(|word| word.parse::<Rat>().map_err(|_| malformed())).collect()
        };
        let counts = |words: Vec<String>| -> Result<Vec<usize>, FluidError> {
            words.iter().map(|word| word.parse::<usize>().map_err(|_| malformed())).collect()
        };
        let count = |words: Vec<String>| -> Result<u64, FluidError> {
            words.first().ok_or_else(malformed)?.parse::<u64>().map_err(|_| malformed())
        };
        let matrix = |words: Vec<String>| -> Result<ExactRatMatrix, FluidError> {
            let (rows, columns) = match (words.first(), words.get(1)) {
                (Some(rows), Some(columns)) => (
                    rows.parse::<usize>().map_err(|_| malformed())?,
                    columns.parse::<usize>().map_err(|_| malformed())?,
                ),
                _ => return Err(malformed()),
            };
            let entries = ratios(words[2..].to_vec())?;
            if rows.checked_mul(columns) != Some(entries.len()) {
                return Err(malformed());
            }
            let dense = (0..rows)
                .map(|row| entries[row * columns..(row + 1) * columns].to_vec())
                .collect();
            Ok(ExactRatMatrix::shaped(rows, columns, dense)?)
        };
        let extents = counts(field("founding-extents")?)?;
        let material = field("founding-material")?;
        if material.len() != 5 {
            return Err(malformed());
        }
        let [bulk, density, viscosity, step] = <[Rat; 4]>::try_from(ratios(material[..4].to_vec())?)
            .map_err(|_| malformed())?;
        let fibre = material[4].parse::<usize>().map_err(|_| malformed())?;
        let vertices = counts(field("founding-vertices")?)?;
        let incidence = matrix(field("founding-incidence")?)?;
        let capacity = ratios(field("founding-capacity")?)?;
        let founding_weights = ratios(field("founding-weights")?)?;
        let dissipation = matrix(field("founding-dissipation")?)?;
        let boundary = matrix(field("founding-boundary")?)?;
        let founding = Founding {
            extents,
            bulk,
            density,
            viscosity,
            fibre,
            step,
            vertices,
            incidence,
            capacity,
            weights: founding_weights,
            dissipation,
            boundary,
        };
        let temperature = ratios(field("temperature")?)?
            .into_iter()
            .next()
            .ok_or_else(malformed)?;
        let clock = count(field("clock")?)?;
        let pressure = ratios(field("pressure")?)?;
        let velocity = ratios(field("velocity")?)?;
        let commit = count(field("commit")?)?;
        let bank = ratios(field("bank")?)?;
        let weights = ratios(field("weights")?)?;
        let grains = field("grains")?
            .iter()
            .map(|word| word.parse::<u32>().map_err(|_| malformed()))
            .collect::<Result<Vec<_>, _>>()?;
        let carried = ratios(field("carried")?)?;
        let deposits = count(field("deposits")?)?;
        Ok(Self {
            founding,
            temperature,
            clock,
            pressure,
            velocity,
            commit,
            bank,
            weights,
            grains,
            carried,
            deposits,
        })
    }
}

// -------------------------------------------------------------------------------------------
// the passage

/// The bank's bound continuation: as opened, or as the last bound step reached.
#[derive(Debug)]
enum Held {
    Opened(BoundJointState<FluidMedium>),
    Stepped(Box<BoundJointStep<FluidMedium>>),
}

impl Held {
    fn reached(&self) -> &BoundJointState<FluidMedium> {
        match self {
            Self::Opened(state) => state,
            Self::Stepped(step) => step.reached(),
        }
    }
}

/// [definition; agent-inferred, October 11] **The continuing cross-medium passage** (module
/// header): the medium (the bank's bound source), the bank's producer and its bound clock, the
/// port's Holarchy, the bank's element relations, the medium's point, the bank's bound continuation,
/// the face and receipt the bank's steps are read through, the declared receiving family, the
/// reservoir and the deposit count. Only the current point is retained: no passage is kept.
#[derive(Debug)]
pub struct CrossMediumPassage {
    medium: Arc<FluidMedium>,
    clock: Arc<Clock>,
    producer: JointProducer<FluidMedium>,
    held: Held,
    port: PressurePort,
    bank: Bank,
    founding: Bank,
    declared: Founding,
    fluid: FluidState,
    face: ReceiverFace,
    receipt: ReceiptLaw,
    family: ReceivingFamily,
    reservoir: Reservoir,
    deposits: u64,
}

impl CrossMediumPassage {
    /// [definition; agent-inferred, October 11] **Found the passage at rest**: the medium under its
    /// acoustic law, the bank joined at `vertices`, both at clock zero.
    pub fn found(
        medium: FluidMedium,
        vertices: Vec<usize>,
        bank: Bank,
        reservoir: Reservoir,
    ) -> Result<Self, FluidError> {
        let rest = Continuation {
            founding: Founding::declared(&medium, &vertices, &bank),
            temperature: reservoir.temperature().clone(),
            clock: 0,
            pressure: zeros(medium.torus().vertices()),
            velocity: zeros(medium.torus().edges()),
            commit: 0,
            bank: zeros(2 * bank.nodes()),
            weights: bank.weights().to_vec(),
            grains: bank.grains().iter().map(Lattice::exponent).collect(),
            carried: bank.carried().to_vec(),
            deposits: 0,
        };
        Self::remount(medium, vertices, bank, reservoir, &rest)
    }

    /// [definition; agent-inferred, October 11] **Remount a continuation** (C5) on the founding
    /// declaration: the medium must run its acoustic law (the passage's return is that law's; the
    /// full medium's return owes `B(δu, ·)` and its finite cross term, open), the carried material
    /// must lie on its grains and keep the founding bank's capacity, dissipation and boundary, and
    /// the bank's state is opened through a producer declared at the continuation's clock reading.
    pub fn remount(
        medium: FluidMedium,
        vertices: Vec<usize>,
        founding: Bank,
        reservoir: Reservoir,
        continuation: &Continuation,
    ) -> Result<Self, FluidError> {
        if medium.couplings() != Couplings::Acoustic {
            return Err(FluidError::Holon(HolonError::Unsupported {
                what: "a cross-medium passage over the full medium",
                reason: "its return owes the transport's variation B(δu, ·) and its finite cross term; the passage runs the acoustic law",
            }));
        }
        // [definition; agent-inferred, October 11] The continuation continues the passage it was
        // issued by: the founding declaration it carries, by value, is the one supplied (the
        // pattern of `Constitution::continued`), whatever the carried material would restore.
        if continuation.founding != Founding::declared(&medium, &vertices, &founding)
            || continuation.temperature != *reservoir.temperature()
        {
            return Err(refused(
                "a remount continues the founding declaration its continuation carries: the medium, placement, founding bank and reservoir",
            ));
        }
        let torus = medium.torus();
        if continuation.pressure.len() != torus.vertices()
            || continuation.velocity.len() != torus.edges()
        {
            return Err(refused(
                "a continuation's medium point lies on the torus's vertices and edges",
            ));
        }
        // [definition; agent-inferred, October 11] Under the acoustic law every tick is a shear tick,
        // and each advances the bank once through the port: the bank's commit is the medium's clock.
        if continuation.commit != continuation.clock {
            return Err(refused(
                "a continuation's bank commit is its medium clock (one bank advance per acoustic tick)",
            ));
        }
        let grains = continuation.grains.iter().map(|l| Lattice::new(*l)).collect();
        let bank = founding.succeeded(continuation.weights.clone(), grains, continuation.carried.clone())?;
        if continuation.bank.len() != 2 * bank.nodes() {
            return Err(refused("a continuation's bank state has two coordinates per node"));
        }
        let declared = Founding::declared(&medium, &vertices, &founding);
        let medium = Arc::new(medium);
        let step = medium.tick_length().clone();
        let family = ReceivingFamily::of(&founding, &step)?;
        let port = PressurePort::attach(&medium, vertices, bank.holon()?)?;
        let n = bank.nodes();
        let m = port.vertices().len();
        let mut clock = Clock::unwound(step)?;
        clock.advance(&BigUint::from(continuation.commit));
        let clock = Arc::new(clock);
        let producer = JointProducer::declared(
            JointLaw::new(port.bank_law().clone(), 2 * n)?,
            Arc::clone(&medium),
            Arc::clone(&clock),
        )?;
        let held = Held::Opened(producer.open(
            HolonState::at(continuation.bank.clone(), continuation.commit),
            &medium,
            &clock,
        )?);
        let read = ExactRatMatrix::shaped(
            m,
            2 * n,
            (0..m)
                .map(|j| {
                    (0..2 * n)
                        .map(|i| {
                            if i < n {
                                Rat::zero()
                            } else {
                                bank.boundary.get(i - n, j).cloned().unwrap_or_else(|_| Rat::zero())
                            }
                        })
                        .collect()
                })
                .collect(),
        )?;
        let face = ReceiverFace::new(read.clone(), ExactRatMatrix::zero(m, 0)?, zeros(m), zeros(m))?;
        let receipt = ReceiptLaw::new(2 * n, read.to_rows(), vec![RegionChart::rate(); m])?;
        let fluid = FluidState::at(
            continuation.pressure.clone(),
            continuation.velocity.clone(),
            continuation.clock,
        );
        Ok(Self {
            medium,
            clock,
            producer,
            held,
            port,
            bank,
            founding,
            declared,
            fluid,
            face,
            receipt,
            family,
            reservoir,
            deposits: continuation.deposits,
        })
    }

    /// [definition] **The continuing state** ([`Continuation`]).
    pub fn continuation(&self) -> Continuation {
        let reached = self.held.reached().state();
        Continuation {
            founding: self.declared.clone(),
            temperature: self.reservoir.temperature().clone(),
            clock: self.fluid.clock(),
            pressure: self.fluid.pressure().to_vec(),
            velocity: self.fluid.velocity().to_vec(),
            commit: reached.commit,
            bank: reached.configuration.clone(),
            weights: self.bank.weights().to_vec(),
            grains: self.bank.grains().iter().map(Lattice::exponent).collect(),
            carried: self.bank.carried().to_vec(),
            deposits: self.deposits,
        }
    }

    /// The declaration of the law the passage presently runs: its founding declaration and the
    /// stiffness weights it carries.
    fn declaration(&self) -> Declaration {
        Declaration {
            founding: self.declared.clone(),
            producing: self.bank.weights().to_vec(),
        }
    }

    pub fn medium(&self) -> &FluidMedium {
        &self.medium
    }

    pub fn bank(&self) -> &Bank {
        &self.bank
    }

    pub fn founding(&self) -> &Bank {
        &self.founding
    }

    pub fn family(&self) -> &ReceivingFamily {
        &self.family
    }

    pub fn fluid(&self) -> &FluidState {
        &self.fluid
    }

    pub fn port(&self) -> &PressurePort {
        &self.port
    }

    /// The bank's bound state.
    pub fn held(&self) -> &HolonState {
        self.held.reached().state()
    }

    /// One port tick of `port`'s law from `(fluid, bank)`, with its readings: the medium's port
    /// receipt, the bank's checked advance, the globe's face and the tick's balances.
    fn port_tick(
        &self,
        port: &PressurePort,
        fluid: &FluidState,
        bank: &HolonState,
        arrival: &[Rat],
    ) -> Result<(FluidState, crate::holon::conformance::CheckedAdvance, Vec<Rat>, TickReading), FluidError> {
        let ported = self.medium.tick_with_port(fluid, port, bank, arrival)?;
        let checked = ported
            .bank
            .ok_or_else(|| refused("every tick of the acoustic law is a shear tick with its port"))?;
        let face = port
            .bank_law()
            .kinds(&checked.declared().advance)?
            .external
            .flow()
            .to_vec();
        let medium = ported.tick.balance.clone();
        let own = checked.balance().clone();
        if !medium.is_exact() || !own.is_exact() {
            return Err(refused("the medium's and the bank's balances close exactly"));
        }
        let interface = &medium.port - &ported.arrival + &own.port;
        let heat = &medium.dissipated + &own.dissipated;
        let joint = &medium.stored_change + &own.stored_change;
        let declared = &ported.arrival - &heat
            + &medium.active
            + &medium.discretization_defect
            + &own.active
            + &own.discretization_defect
            + &own.deposition_work;
        let residual = &joint - &declared;
        let received = self.reservoir.receive(&heat);
        let entropy = ClosedEntropy {
            ensemble: SymbolicSurprisal::zero(),
            bath: BathEntropy::Exact(
                SymbolicSurprisal::term(2, received.entropy)
                    .map_err(|_| refused("a rational entropy is a form over the prime two"))?,
            ),
        };
        let second_law = entropy.second_law()?;
        let reading = TickReading {
            medium,
            bank: own,
            arrival: ported.arrival,
            interface,
            heat,
            joint,
            residual,
            entropy,
            second_law,
        };
        Ok((ported.tick.next, checked, face, reading))
    }

    /// The vertex an arrival is injected at lies on the torus. The one placement check of every
    /// operation that reaches [`Arrival::at`], made before any indexing, probe or mutation.
    fn admit_placement(&self, arrival: &Arrival) -> Result<(), FluidError> {
        let vertices = self.medium.torus().vertices();
        if arrival.vertex >= vertices {
            return Err(FluidError::Shape {
                what: "an arrival's vertex",
                expected: vertices,
                found: arrival.vertex,
            });
        }
        Ok(())
    }

    /// [definition; agent-inferred, October 11] **The borrowed source's admission**, the one seam of
    /// `deposit`, `recompared` and `finite_return`, made before any probe or mutation: the source
    /// lies on the torus ([`Self::admit_placement`]) and is **the very object the comparison was issued
    /// for**, by pointer identity of the weak reference the comparison holds (a source reconstructed
    /// with equal values is a new declared object and is refused; an `Arc` clone shares the object and
    /// passes). A source dropped since the issue is named as unavailable. This is provenance of an
    /// exterior terrain object, not a decoder or retention theorem; the numerical reproduction of `φ`
    /// and `g` stays a second guard where each operation reads the source again.
    fn admit_source(&self, perception: &Perception, source: &Arc<Arrival>) -> Result<(), FluidError> {
        self.admit_placement(source)?;
        let issued = &perception.comparison.payload().source;
        if issued.ptr_eq(&Arc::downgrade(source)) {
            return Ok(());
        }
        if issued.strong_count() == 0 {
            return Err(refused("the comparison's source is no longer available"));
        }
        Err(refused(
            "the borrowed source is the object the comparison was issued for: a source with equal values is another declared object",
        ))
    }

    /// [definition; agent-inferred, October 11] **A forced passage from rest, read in one pass**: the
    /// checked port ticks (the primal's own law), the return chart's stream with its unit columns
    /// beside them, and the receiving family's modes, all advanced in lockstep with only the current
    /// states held. At each tick the chart must reproduce the checked passage exactly (the
    /// sensitivities are of the executed motion), `companion(tick, fluid, bank, face)` sees the
    /// forced state (a reception advances its executed and free passages beside it), and the
    /// receipt's outputs grow: the tick readings and the modes' series. The score `φ = ½ Σ |n_t|²`
    /// and the covector `g_k = Σ_t ⟨n_t, ∂n_t/∂w_k⟩` are accumulated, never a state array.
    fn read_forced(
        &self,
        arrival: &Arrival,
        mut companion: impl FnMut(usize, &FluidState, &HolonState, &[Rat]) -> Result<(), FluidError>,
    ) -> Result<Forced, FluidError> {
        let vertices = self.medium.torus().vertices();
        let chart = ReturnChart::new(&self.medium, self.port.vertices(), &self.bank)?;
        let mut fluid = FluidState::at(
            zeros(vertices),
            zeros(self.medium.torus().edges()),
            self.fluid.clock(),
        );
        let mut bank = HolonState::at(zeros(2 * self.bank.nodes()), self.held().commit);
        let mut modes = self.family.reader();
        let mut ticks = Vec::with_capacity(arrival.waveform.len());
        let mut reached = None;
        let read = self.sensitivity(&chart, arrival, None, &mut |tick, point, face| {
            let (next, checked, forced_face, reading) =
                self.port_tick(&self.port, &fluid, &bank, &arrival.at(tick, vertices))?;
            fluid = next;
            bank = checked.into_state();
            if point.p.as_slice() != fluid.pressure()
                || point.u.as_slice() != fluid.velocity()
                || point.y != bank.configuration
                || face != forced_face.as_slice()
            {
                return Err(refused(
                    "the return's chart reproduces the executed tick exactly (the sensitivities are of the executed motion)",
                ));
            }
            companion(tick, &fluid, &bank, &forced_face)?;
            modes.push(&bank.configuration)?;
            if reached.is_none() && bank.configuration.iter().any(|x| !x.is_zero()) {
                reached = Some(tick + 1);
            }
            ticks.push(reading);
            Ok(())
        })?;
        Ok(Forced {
            score: read.score,
            gradient: read.gradient,
            modes: modes.finish(),
            reached,
            ticks,
        })
    }

    /// [definition; agent-inferred, October 11] **Receive an arrival** (module header, "Perception
    /// is the news on the globe's modes"), in one streaming pass: the executed ticks (the bank's bound
    /// continuation carried by its producer and checked against the port's checked advance), the free
    /// continuation (a counterfactual of the same law, state and clock) and the forced passage from
    /// rest advance together, tick by tick, with the return chart's stream and its columns
    /// ([`Self::read_forced`]). At each tick the news is checked to be the forced passage whatever
    /// the Holarchy carried: `executed − free = forced` for the medium's pressure and velocity, the
    /// bank's state and the face. No trajectory is stored; the receipt's outputs (the executed ticks'
    /// balances and the modes' series) grow with the span and are kept apart from the learning
    /// operands. The executed passage is staged and adopted only when every check of the pass has
    /// held, so a refused reception changes nothing.
    pub fn receive(&mut self, arrival: &Arc<Arrival>) -> Result<Perception, FluidError> {
        self.admit_placement(arrival)?;
        let vertices = self.medium.torus().vertices();
        let opened = self.fluid.clock();
        let mut executed = self.fluid.clone();
        let mut staged: Option<Held> = None;
        let mut free = (self.fluid.clone(), self.held().clone());
        let mut executed_ticks = Vec::with_capacity(arrival.waveform.len());
        let mut forced = self.read_forced(arrival, |tick, forced_fluid, forced_bank, forced_face| {
            let reached = staged.as_ref().map_or_else(|| self.held.reached(), Held::reached);
            let (next, checked, face, reading) = self.port_tick(
                &self.port,
                &executed,
                reached.state(),
                &arrival.at(tick, vertices),
            )?;
            let bound = self.producer.interact(
                reached,
                &self.medium,
                &self.clock,
                checked.input(),
                &self.face,
                &self.receipt,
            )?;
            let step = bound
                .forward
                .into_present()
                .ok_or_else(|| refused("the bank's bound step returns its forward"))?;
            if step.step().next_state() != *checked.reached() {
                return Err(refused(
                    "the bank's bound continuation reaches the port's checked bank state",
                ));
            }
            executed = next;
            staged = Some(Held::Stepped(Box::new(step)));
            let (free_next, free_checked, free_face, _) =
                self.port_tick(&self.port, &free.0, &free.1, &zeros(vertices))?;
            free = (free_next, free_checked.into_state());
            let executed_bank = &staged
                .as_ref()
                .map_or_else(|| self.held.reached(), Held::reached)
                .state()
                .configuration;
            for (a, b, c) in [
                (executed.pressure(), free.0.pressure(), forced_fluid.pressure()),
                (executed.velocity(), free.0.velocity(), forced_fluid.velocity()),
                (executed_bank.as_slice(), free.1.configuration.as_slice(), forced_bank.configuration.as_slice()),
                (face.as_slice(), free_face.as_slice(), forced_face),
            ] {
                if sub(a, b) != c {
                    return Err(refused(
                        "the news is the forced passage from rest whatever the Holarchy carried",
                    ));
                }
            }
            executed_ticks.push(reading);
            Ok(())
        })?;
        forced.ticks = executed_ticks;
        self.fluid = executed;
        if let Some(held) = staged {
            self.held = held;
        }
        self.issue(arrival, opened, forced, None)
    }

    /// The perception of a forced passage under the present law: its readings on the receiving
    /// family, and the comparison this producer issues for it, with the baseline `φ = ½ Σ |n_t|²` of
    /// its faces and the covector `g` with the weak identity of the source it was streamed from.
    /// `receive` issues it for the executed arrival; `recompared` re-issues a `foreign` comparison
    /// for the response from rest it runs itself.
    fn issue(
        &self,
        arrival: &Arc<Arrival>,
        opened: u64,
        forced: Forced,
        foreign: Option<&Comparison>,
    ) -> Result<Perception, FluidError> {
        let Forced {
            score,
            gradient,
            modes,
            reached,
            ticks,
        } = forced;
        let differential = Differential {
            gradient,
            source: Arc::downgrade(arrival),
        };
        if let Some(foreign) = foreign {
            if foreign.payload().gradient != differential.gradient {
                return Err(refused(
                    "a current-producer comparison has the covector the original comparison issued",
                ));
            }
        }
        let excited = modes.iter().filter(|m| !m.silent).map(|m| m.mode).collect();
        let silent = modes.iter().filter(|m| m.silent).map(|m| m.mode).collect();
        let torus = self.medium.torus();
        let distance = self
            .port
            .vertices()
            .iter()
            .map(|vertex| torus.distance(arrival.vertex, *vertex))
            .min()
            .unwrap_or(0);
        let (reached_state, source, clock, receipt) =
            (self.held.reached(), &self.medium, &self.clock, &self.receipt);
        let comparison = match foreign {
            None => self.producer.compare(
                reached_state,
                source,
                clock,
                receipt,
                self.declaration(),
                score,
                differential,
            )?,
            Some(foreign) => self.producer.recompare(
                foreign,
                reached_state,
                source,
                clock,
                receipt,
                self.declaration(),
                score,
                differential,
            )?,
        };
        Ok(Perception {
            comparison,
            opened,
            ticks,
            modes,
            excited,
            silent,
            reached,
            distance,
        })
    }

    /// [definition; agent-inferred, October 11] **The current-producer comparison**: a perception
    /// produced elsewhere under an equal declaration (the same medium, placement, incidence
    /// coordinates, receiving family and producing weights, by value) is consumed here by issuing
    /// this producer's own comparison for it. The borrowed source must be the very object the foreign
    /// comparison was issued for ([`Self::admit_source`]); the passage runs its forced response from
    /// rest under its present law in one streaming pass ([`Self::read_forced`]), checks it against the
    /// return's chart, and issues a fresh perception ([`JointProducer::recompare`]), whose baseline and
    /// covector must be the ones the foreign comparison issued (the equivalence of the two openings
    /// under the linear acoustic law, and under unchanged material: equal producing weights in the
    /// declaration). Nothing of the foreign passage's states is carried, and no endpoint is reversed.
    /// A perception of another declaration is refused whatever its primal readings (the incidence
    /// `[1; 2]` and `[2; 1]` banks).
    pub fn recompared(&self, foreign: &Perception, source: &Arc<Arrival>) -> Result<Perception, FluidError> {
        let declaration = self.declaration();
        if *foreign.comparison.declaration() != declaration {
            return Err(refused(
                "a perception is re-issued only under an equal declaration: medium, placement, incidence coordinates, receiving family and producing weights",
            ));
        }
        self.admit_source(foreign, source)?;
        let forced = self.read_forced(source, |_, _, _, _| Ok(()))?;
        self.issue(source, self.fluid.clock(), forced, Some(&foreign.comparison))
    }

    /// [definition; agent-inferred, October 11] **The comparison's sensitivities, streamed forward**
    /// ([`Stream`], [`Sensitivity`]) under the law `chart` was built from. `each(tick, point, face)`
    /// sees the chart's primal point and face after each tick, so a caller can require the chart to
    /// reproduce a checked passage run beside it, tick by tick.
    fn sensitivity(
        &self,
        chart: &ReturnChart,
        arrival: &Arrival,
        along: Option<&[Rat]>,
        each: &mut dyn FnMut(usize, &Point, &[Rat]) -> Result<(), FluidError>,
    ) -> Result<Sensitivity, FluidError> {
        let weights = chart.rows.len();
        let mut stream = Stream::new(chart, arrival, self.bank.nodes(), unit_directions(weights))?;
        let (mut score, mut gradient) = (Rat::zero(), zeros(weights));
        let (mut curvature, mut pairing) = (Rat::zero(), Rat::zero());
        let mut tick = 0;
        while let Some(step) = stream.advance()? {
            each(tick, &stream.point, &step.face)?;
            score += dot(&step.face, &step.face);
            for (g, tangent) in gradient.iter_mut().zip(&step.tangents) {
                *g += dot(&step.face, tangent);
            }
            if let Some(direction) = along {
                let mut moved = zeros(step.face.len());
                for (c, tangent) in direction.iter().zip(&step.tangents) {
                    moved = add(&moved, &scale(c, tangent));
                }
                curvature += dot(&moved, &moved);
                pairing += dot(&step.face, &moved);
            }
            tick += 1;
        }
        Ok(Sensitivity {
            score: score * half(),
            gradient,
            along: along.map(|_| (curvature, pairing)),
        })
    }

    /// The finite return's terms, streamed forward in lockstep from rest: the passage under the
    /// `before` weights with its tangent column along `Δθ = after − before` (and, beside it, the unit
    /// columns that give the before-covector), and the passage under the `after` weights (with its
    /// unit columns). With `e_t = n′_t − n_t` and `J_t Δθ` the column's face:
    /// `Δφ = Σ⟨n_t, e_t⟩ + ½Σ|e_t|²`, `⟨g, Δθ⟩ = Σ⟨n_t, J_tΔθ⟩`, and the cross term
    /// `Σ⟨n_t, e_t − J_tΔθ⟩` (the second-order trajectory remainder), exact algebra; the two full
    /// covectors are read so each perception's issued `g` is checked, not only its pairing with `Δθ`.
    fn finite_streamed(
        &self,
        before: &[Rat],
        after: &[Rat],
        arrival: &Arrival,
    ) -> Result<FiniteStream, FluidError> {
        let under = |weights: &[Rat]| -> Result<ReturnChart, FluidError> {
            let producing = Bank {
                ring: self.bank.ring.with_stiffness(weights.to_vec()).map_err(parametron)?,
                ..self.bank.clone()
            };
            ReturnChart::new(&self.medium, self.port.vertices(), &producing)
        };
        let (chart_before, chart_after) = (under(before)?, under(after)?);
        let delta = sub(after, before);
        let nodes = self.bank.nodes();
        let weights = before.len();
        let mut directions = vec![delta];
        directions.extend(unit_directions(weights));
        let mut one = Stream::new(&chart_before, arrival, nodes, directions)?;
        let mut two = Stream::new(&chart_after, arrival, nodes, unit_directions(weights))?;
        let mut read = FiniteStream {
            first: Rat::zero(),
            cross: Rat::zero(),
            quadratic: Rat::zero(),
            score_before: Rat::zero(),
            score_after: Rat::zero(),
            gradient_before: zeros(weights),
            gradient_after: zeros(weights),
        };
        while let Some(step) = one.advance()? {
            let other = two
                .advance()?
                .ok_or_else(|| refused("a finite return compares two passages of one span"))?;
            let e = sub(&other.face, &step.face);
            let along = &step.tangents[0];
            read.first += dot(&step.face, along);
            read.cross += dot(&step.face, &sub(&e, along));
            read.quadratic += dot(&e, &e) * half();
            read.score_before += dot(&step.face, &step.face) * half();
            read.score_after += dot(&other.face, &other.face) * half();
            for (g, tangent) in read.gradient_before.iter_mut().zip(&step.tangents[1..]) {
                *g += dot(&step.face, tangent);
            }
            for (g, tangent) in read.gradient_after.iter_mut().zip(&other.tangents) {
                *g += dot(&other.face, tangent);
            }
        }
        Ok(read)
    }

    /// A perception is consumed only by the producer that issued it, on its present law.
    fn issued(&self, perception: &Perception) -> Result<(), FluidError> {
        if self.producer.issued(&perception.comparison) {
            Ok(())
        } else {
            Err(refused(
                "a return uses the operands that produced the perception: a comparison is consumed by the producer that issued it, on its present law (a perception produced elsewhere under an equal declaration is first re-issued by `recompared`)",
            ))
        }
    }

    /// [definition; agent-inferred, October 11] **The comparison's return** ([`Covector`]): issued
    /// by the producer for the comparison it issued, on its present law. The covector is the one the
    /// comparison carries (streamed forward at the reception), the loci are its nonzero entries, and
    /// the return the producer issues reads the baseline its comparison issued. Refused for a
    /// perception another producer issued, or one produced under another law than the present one:
    /// a comparison after a material update is read afresh at the contemporary material, never by
    /// reusing an old `g`.
    pub fn returned(&self, perception: &Perception) -> Result<Covector, FluidError> {
        self.issued(perception)?;
        let reached = perception
            .gradient()
            .iter()
            .enumerate()
            .filter(|(_, g)| !g.is_zero())
            .map(|(k, _)| k)
            .collect();
        let answer = self.producer.answer(
            &perception.comparison,
            self.held.reached(),
            &self.medium,
            &self.clock,
            &self.receipt,
            perception.score(),
            Gradient { reached },
        )?;
        Ok(Covector { answer })
    }

    /// The score of the forced passage of `port`'s law from rest, streamed through the checked
    /// ticks, keeping only the current state: `½ Σ |n_t|²`.
    fn forced_score(&self, port: &PressurePort, arrival: &Arrival) -> Result<Rat, FluidError> {
        let vertices = self.medium.torus().vertices();
        let mut fluid = FluidState::at(
            zeros(vertices),
            zeros(self.medium.torus().edges()),
            self.fluid.clock(),
        );
        let mut bank = HolonState::at(zeros(2 * self.bank.nodes()), self.held().commit);
        let mut sum = Rat::zero();
        for tick in 0..arrival.waveform.len() {
            let (next, checked, face, _) =
                self.port_tick(port, &fluid, &bank, &arrival.at(tick, vertices))?;
            fluid = next;
            bank = checked.into_state();
            sum += dot(&face, &face);
        }
        Ok(sum * half())
    }

    /// The score of the forced passage under candidate weights (a probe: never adopted), a fresh
    /// response from rest under the candidate law.
    fn probe(&self, arrival: &Arrival, weights: &[Rat]) -> Result<Rat, FluidError> {
        let candidate = Bank {
            ring: self.bank.ring.with_stiffness(weights.to_vec()).map_err(parametron)?,
            ..self.bank.clone()
        };
        let port = self.port.with_bank(&self.medium, candidate.holon()?)?;
        self.forced_score(&port, arrival)
    }

    /// [definition; agent-inferred, October 11] **Deposit from a perception** (module header, "The
    /// deposit"): the return, the certified step read at the material it publishes, each weight's landing on its
    /// grain, the producer's storage return (`Q′ ⪯ (1 + ε)Q` and the work at the held state), and the
    /// port joined to the successor. The commit's closed entropy account books no heat: every move
    /// below a grain is carried, nothing is erased.
    pub fn deposit(&mut self, perception: &Perception, source: &Arc<Arrival>) -> Result<DepositReading, FluidError> {
        // The source is the object the comparison was issued for, before any probe or mutation.
        self.admit_source(perception, source)?;
        // The reading's return, and the one the publication consumes (a return is consumed once
        // per issued value).
        let returned = self.returned(perception)?;
        let Covector { answer: published_return } = self.returned(perception)?;
        let weights = self.bank.weights().to_vec();
        let direction: Vec<Rat> = returned.covector().iter().map(|g| -g.clone()).collect();
        let alignment = dot(&direction, &direction);
        // [definition; agent-inferred, October 11] The borrowed source (the very object the comparison
        // was issued for, admitted above) is read again under the producing law, streamed forward
        // with its tangent along the descent direction, and must reproduce the comparison's φ and g
        // exactly, a numerical guard beside its identity. Its curvature `C₀ = Σ|δn_t|²` and pairing `Σ⟨n_t, δn_t⟩` are the Gauss–Newton term
        // and the check of the step.
        let chart = ReturnChart::new(&self.medium, self.port.vertices(), &self.bank)?;
        let read = self.sensitivity(&chart, source, Some(&direction), &mut |_, _, _| Ok(()))?;
        if read.score != *perception.score() || read.gradient != returned.covector() {
            return Err(refused(
                "the borrowed source reproduces, under the producing law, the comparison's φ and g (the numerical guard beside its identity)",
            ));
        }
        let (curvature, pairing) = read
            .along
            .ok_or_else(|| refused("a deposit's tangent runs along its direction"))?;
        let tangent_pairing = (-dot(returned.covector(), &direction), -pairing);
        if tangent_pairing.0 != tangent_pairing.1 {
            return Err(refused(
                "the return's pairing with a direction equals the tangent passage's (⟨g, Δ⟩ = Σ⟨n, δn⟩)",
            ));
        }
        let scale = weights
            .iter()
            .zip(&direction)
            .map(|(w, d)| d.abs() / w)
            .fold(Rat::zero(), |best, v| if v > best { v } else { best });
        let score = perception.comparison.baseline().clone();
        let zero_commit = ClosedEntropy {
            ensemble: SymbolicSurprisal::zero(),
            bath: BathEntropy::Exact(SymbolicSurprisal::zero()),
        };
        let Some(mut step) = CertifiedStep::certify(&alignment, &curvature, &scale)? else {
            return Ok(DepositReading {
                returned,
                step: None,
                curvature,
                probes: Vec::new(),
                landings: Vec::new(),
                before: weights.clone(),
                after: weights,
                epsilon: Rat::zero(),
                storage: None,
                bound: score.clone(),
                published: score.clone(),
                score,
                tangent_pairing,
                commit: zero_commit,
            });
        };
        // [definition; agent-inferred, October 11] The halving law (`holon::deposition::
        // halved_while_landing`, the HNN's lobe law): the step is halved while its widest move, in the
        // units of the grains the weights land on, still reaches half a unit. Past that the halved
        // step lands nothing at the bank's grains and is dropped: the deposit is refused, with no
        // literal bound on the halvings (they end within `⌊log₂(2ηw)⌋ + 1`, `w` the widest entry of
        // `Δ` in grain units).
        let half_unit = half();
        let widest = direction
            .iter()
            .zip(&self.bank.grains)
            .map(|(d, grain)| d.abs() / grain.unit())
            .fold(Rat::zero(), |best, v| if v > best { v } else { best });
        let mut probes = Vec::new();
        let (published, landings, after) = loop {
            let landings = (0..weights.len())
                .map(|k| {
                    land_on_grain(
                        self.bank.grains[k],
                        &self.bank.carried[k],
                        &(&step.step * &direction[k]),
                    )
                })
                .collect::<Result<Vec<_>, _>>()?;
            let candidate: Vec<Rat> = weights
                .iter()
                .zip(&landings)
                .map(|(w, landing)| w + &landing.landed)
                .collect();
            if candidate.iter().all(Signed::is_positive) {
                let probed = self.probe(source, &candidate)?;
                let secant = (&probed - &score + &step.step * &alignment) * Rat::from_integer(2.into())
                    / (&step.step * &step.step);
                let admitted = step.admits(&secant);
                probes.push(Probe {
                    exponent: step.exponent,
                    score: probed.clone(),
                    secant,
                    admitted,
                });
                if admitted {
                    break (probed, landings, candidate);
                }
            }
            step = step
                .halved_while_landing(&widest, &half_unit)
                .ok_or_else(|| {
                    refused(
                        "a step admitted at the material it publishes before its halved step lands nothing at the bank's grains (the lobe law drops it)",
                    )
                })?;
        };
        let epsilon = weights
            .iter()
            .zip(&after)
            .map(|(w, v)| (v - w) / w)
            .fold(Rat::zero(), |best, v| if v > best { v } else { best });
        let successor = self.bank.succeeded(
            after.clone(),
            landings.iter().map(|l| l.lattice).collect(),
            landings.iter().map(|l| l.carried.clone()).collect(),
        )?;
        let port = self.port.with_bank(&self.medium, successor.holon()?)?;
        let law = JointLaw::new(port.bank_law().clone(), 2 * successor.nodes())?;
        let (producer, storage) = self.producer.return_storage_under(
            published_return,
            self.held.reached(),
            &self.medium,
            &self.clock,
            law,
            epsilon.clone(),
            &self.receipt,
        )?;
        let storage_return = storage
            .deposit
            .present()
            .cloned()
            .ok_or_else(|| refused("a storage return owes its deposit"))?;
        let reached = storage
            .forward
            .into_present()
            .ok_or_else(|| refused("a storage return owes its forward"))?;
        self.producer = producer;
        self.held = Held::Opened(reached);
        self.port = port;
        self.bank = successor;
        self.deposits += 1;
        let bound = &score - &step.decrease();
        Ok(DepositReading {
            returned,
            step: Some(step),
            curvature,
            probes,
            landings,
            before: weights,
            after,
            epsilon,
            storage: Some(storage_return),
            score,
            bound,
            published,
            tangent_pairing,
            commit: zero_commit,
        })
    }

    /// [definition; agent-inferred, October 11] **The finite return identity** (module header) of a
    /// deposit, read forward on the perception before it and a perception of the same arrival after
    /// it: the two passages run from rest in lockstep over the borrowed source, the before-passage
    /// with its tangent column along `Δθ` ([`Self::finite_streamed`]), and each term is accumulated
    /// on its own, `⟨g, Δθ⟩ = Σ⟨n_t, J_tΔθ⟩`, the cross term `Σ⟨n_t, e_t − J_tΔθ⟩` and the quadratic
    /// term `½Σ|e_t|²`; `closes` reads their sum against the exact change of the issued baselines. It
    /// is a diagnostic: the deposit recomputes its own return and publishes under it, so no
    /// caller-supplied covector reaches a publication. Even so the return it reads is bound to the
    /// comparison it compares ([`ComparisonReturn::answers`]), both perceptions are of this
    /// passage's founding declaration, and the borrowed source must reproduce both issued
    /// baselines. The cross term equalled the reverse sweep's `Σ(h/2)⟨μ_t, ΔG(e_t + e_(t+1))⟩`
    /// exactly (checked on the fixture before that sweep was deleted).
    pub fn finite_return(
        &self,
        before: &Perception,
        returned: &Covector,
        after: &Perception,
        source: &Arc<Arrival>,
    ) -> Result<FiniteReturn, FluidError> {
        // Both perceptions were issued for this very source object, before any stream is run.
        self.admit_source(before, source)?;
        self.admit_source(after, source)?;
        if !returned.answer.answers(&before.comparison) {
            return Err(refused(
                "a finite return reads the return issued for the comparison it compares",
            ));
        }
        for perception in [before, after] {
            if perception.comparison.declaration().founding != self.declared {
                return Err(refused(
                    "a finite return compares passages of this passage's founding declaration",
                ));
            }
        }
        let read = self.finite_streamed(before.weights(), after.weights(), source)?;
        if read.score_before != *before.score()
            || read.score_after != *after.score()
            || read.gradient_before != before.gradient()
            || read.gradient_after != after.gradient()
        {
            return Err(refused(
                "a finite return compares two passages of one borrowed source: it reproduces both comparisons' φ and full g",
            ));
        }
        let delta = sub(after.weights(), before.weights());
        let first = dot(returned.covector(), &delta);
        if first != read.first {
            return Err(refused(
                "the return's pairing with Δθ equals the tangent column's (⟨g, Δθ⟩ = Σ⟨n, J Δθ⟩)",
            ));
        }
        let change = after.score() - before.score();
        let closes = change == &first + &read.cross + &read.quadratic;
        Ok(FiniteReturn {
            change,
            first,
            cross: read.cross,
            quadratic: read.quadratic,
            closes,
        })
    }

    /// [definition; agent-inferred, October 11] **Release from a declared prelude**: the passage's
    /// current law run with nothing arriving from the medium at rest and the bank at `prelude`, for
    /// `ticks` ticks (a counterfactual of the continuing law, never adopted); the boundary pressures
    /// at every section and the ticks' balances.
    pub fn release(&self, prelude: &[Rat], ticks: usize) -> Result<Release, FluidError> {
        let vertices = self.medium.torus().vertices();
        let mut fluid = FluidState::at(
            zeros(vertices),
            zeros(self.medium.torus().edges()),
            self.fluid.clock(),
        );
        let mut bank = HolonState::at(prelude.to_vec(), self.held().commit);
        let section = |fluid: &FluidState| -> Vec<Rat> {
            self.port
                .vertices()
                .iter()
                .map(|v| fluid.pressure()[*v].clone())
                .collect()
        };
        let mut pressures = vec![section(&fluid)];
        let mut readings = Vec::with_capacity(ticks);
        for _ in 0..ticks {
            let (next, checked, _, reading) =
                self.port_tick(&self.port, &fluid, &bank, &zeros(vertices))?;
            fluid = next;
            bank = checked.into_state();
            pressures.push(section(&fluid));
            readings.push(reading);
        }
        Ok(Release {
            pressures,
            ticks: readings,
        })
    }
}

#[cfg(test)]
mod tests;
