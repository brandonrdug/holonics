//! **The Holon law: advance, receive, interconnect, restrict, pull back — with its energy balance.**
//!
//! [definition] The five statements (`Holon/Law`): **advance** — one implicit-midpoint step
//! has zero balance residual (`Holon/Law.advance_law`, from
//! `Holon/Element.midpoint_balance`), and backward Euler carries the defect
//! `−½⟨Δq, QΔq⟩` (`Holon/Element.backwardEuler_balance`); **receive** — the zero-storage
//! specialization of joint reception ([`crate::receiver::reception`],
//! `Holarchy/Reception.zero_storage_receiver_is_passive_reading`): the receiver reads the
//! source's effort at zero power (`Holon/Law.passive_reading`) while the source advances by its
//! own law, and an active receiver through an interface conductance `G` satisfies
//! `P_H + P_R = −D_Σ`, `D_Σ = ⟨Δ, GΔ⟩ ≥ 0` for passive `G` (`Holon/Law.active_receiver_law`);
//! **interconnect** — a Holon of Holons is a Holon: the law on the whole of the Holarchy
//! [`Holon::interconnect`] returns (`Holon/Law.PortHolon.interconnect`,
//! `Holarchy/Join.joinHolon`); **restrict** — the
//! pushforward (`Holon/Restriction.pushforwardD_isDirac`), scale square and Kron reduction;
//! **pullback** — efforts move by the transpose and power is preserved
//! (`Holon/Law.pullback_law`). The continuous balance is
//! `Holon/Element.PortHolon.energy_balance`; with learning and deposition it is
//! `Holon/Deposition.learned_energy_balance` and, per commit,
//! `Holon/Deposition.commit_balance`.
//!
//! [definition; agent-inferred] **The reference motion is the Dirac form itself.** One step solves,
//! exactly over ℚ, for `(x⁺, f_R, f_P, f_A)` such that the step bond
//! `(−Δx/h, ē; f_R, −R f_R; f_P, u; f_A, L f_A)` lies in `D`, with `ē = Q(x + x⁺)/2` (implicit
//! midpoint) or `Q x⁺` (backward Euler) and the external efforts `u` the declared input. For the
//! medium this is `q⁺ − q = h((J − R + L) Q q̄ + B u)`, the Lean step; for an interconnected Holon it
//! is the same law on the joined structure, so interaction needs no second stepping rule. Power
//! neutrality of `D` gives `⟨ē, Δx⟩ = h(−⟨f_R,Rf_R⟩ + ⟨u,f_P⟩ + ⟨f_A,Lf_A⟩)` exactly, and the
//! balance's residual is computed, not assumed.
//!
//! [definition; agent-inferred, October 11] **What an executed medium needs the law to state** (L5,
//! the first part; the [record](../../../../research/records/2026-10-11_EVERY_EXECUTING_MEDIUM_IMPLEMENTS_THE_ONE_HOLON_LAW_WITH_A_DESCRIPTOR_MASS_A_CHARTED_SOLVE_AND_ITS_DECLARED_SCHEME.md)):
//! - **a descriptor mass** ([`Holon::with_mass`]): the storage flow is `−M ẋ`, so the step is
//!   `M Δx = h((J − R + L)ē + B u)`, the energy `½⟨x, QᵀM x⟩` with `QᵀM` symmetric, and the
//!   midpoint balance `⟨ē, M Δx⟩ = E(x⁺) − E(x) = h(−⟨f_R,Rf_R⟩ + ⟨u,f_P⟩ + ⟨f_A,Lf_A⟩)` holds
//!   for a singular `M` (the contact's `C_a`), which [`ReferenceHolon`] solves exactly;
//! - **a declared scheme and solve** ([`HolonLaw::declaration`], [`HolonLaw::declared_advance`]):
//!   with `ē` the step's effort, the bond is admitted up to the scheme's own storage-equation
//!   residual `r_s` and the executed chart's `r_c`, and the balance reads
//!   `discretization_defect = ⟨ē, r_s⟩ + ⟨Q x̄ − ē, M Δx⟩`, `residual = ⟨ē, r_c⟩` within the
//!   chart's certified bound. Midpoint and backward Euler have `r_s = 0`; the staggered tick has
//!   `r_s = (h/2)ΣΔē`; an exact solve has `r_c = 0`. Each implementer is checked against its own
//!   declaration (`holon::conformance::check_declared_advance`), and only a declared midpoint or
//!   backward Euler law with an exact solve is claimed to be the reference law's advance.
//!
//! [definition; agent-inferred, October 11; G14] **What an application may continue from.** The
//! methods of [`HolonLaw`] are the raw one-step algebra: [`HolonLaw::advance`] and
//! [`HolonLaw::declared_advance`] return values ([`Advance`], [`DeclaredAdvance`]) whose fields any
//! implementer, in or out of this crate, can write. They are **candidates**, valid as a law's own
//! statement of its word and checked by nothing until the scheme-specific checker reads them. A
//! word an application continues from is the checker's issue, the
//! [`CheckedAdvance`](crate::holon::conformance::CheckedAdvance) of
//! [`HolonLaw::checked_advance`]: it has private fields and no public constructor, it is issued
//! only by `holon::conformance::check_declared_advance` (the word read against its declared scheme,
//! step, solve and input), and a composition the checker does not state (no declaration, a scheme
//! the Holon's constitution does not carry, a charted loaded solve) is refused with a typed
//! [`HolonError`] before any continuation exists. The trait stays implementable outside the crate;
//! no scheme is forced on a medium, and no universal midpoint stands in for a scheme the checker
//! does not state.
//!
//! | Lean | Rust |
//! |---|---|
//! | `advance_law`, `midpoint_balance` | [`ReferenceHolon`] with [`Scheme::Midpoint`] |
//! | owed in #62: the descriptor midpoint balance beside `advance_law` | [`crate::holon::Holon::with_mass`], [`ReferenceHolon::prepare_commit`] |
//! | owed in #62: the declared-residual balance (scheme and chart terms) | [`DeclaredAdvance`], [`HolonLaw::declared_advance`], read by [`HolonLaw::checked_advance`] |
//! | `Physics/Wave/Energy.energy_balance` (the staggered energy) | [`Scheme::Staggered`] (`physics::wave::WaveChain`) |
//! | `backwardEuler_balance`, `backwardEuler_defect_witness` | [`Scheme::BackwardEuler`] |
//! | `commit_balance`, `deposition_work` | [`ReferenceHolon::commit_balance`] (the balance at explicit material; adoption is [`crate::receiver::reception::continuation::JointProducer::return_storage`]'s) |
//! | `passive_reading`, `Holarchy/Reception.zero_storage_receiver_is_passive_reading` | [`HolonLaw::receive`] |
//! | `PortHolon.interconnect`, `Holarchy/Join.joinHolon` | [`HolonLaw::interconnect`] |
//! | `active_receiver_law` | [`active_receiver`] |
//! | `pullback_law` | [`HolonLaw::pullback`] |
//!
//! [definition] **Receivers** are Holons at ports: the passive coholon, the active receiver with its
//! declared power, and the faces they are charted by, in [`crate::receiver::face`].

use crate::ratio::Rat;
use num_traits::{One, Zero};

use crate::holarchy::Gluing;
use crate::holon::conformance::CheckedAdvance;
use crate::holon::dirac::DiracStructure;
use crate::holon::element::ResistiveRelation;
use crate::holon::port::Bond;
use crate::holon::restriction::PortMap;
use crate::holon::{Holon, HolonError, HolonState, KindBonds};
use crate::ratio::linear::ExactRatMatrix;
use crate::ratio::linear::inertia::SymmetricForm;
use crate::ratio::linear::vector::{at, dot, form_matrix, matrix, neg, quad, sub};
use crate::ratio::rat;
use crate::receiver::receipt::ReceiptLaw;
use crate::receiver::reception::{InteractionReturn, JointLaw, JointStep, ReceiverFace};

/// [definition] **One energy balance**, every term exact:
/// `stored_change = −dissipated + port + active + deposition_work + discretization_defect + residual`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EnergyBalance {
    /// `E(x⁺; Q⁺) − E(x; Q)`.
    pub stored_change: Rat,
    /// `h⟨f_R, R f_R⟩ ≥ 0` for a certified resistance.
    pub dissipated: Rat,
    /// `h⟨e_P, f_P⟩`: power supplied through the external ports.
    pub port: Rat,
    /// `h⟨f_A, L f_A⟩`: the declared active power.
    pub active: Rat,
    /// `½⟨x⁺, (Q⁺ − Q) x⁺⟩`: work done by changing the constitution.
    pub deposition_work: Rat,
    /// The scheme's own term: `0` for midpoint, `−½⟨Δq,QΔq⟩` for backward Euler,
    /// or the signed constitutive drift defect for quartic kick/drift. Closure is not stability.
    pub discretization_defect: Rat,
    /// What the other terms do not account for. Zero for a conforming law.
    pub residual: Rat,
}

impl EnergyBalance {
    /// The balance of the declared terms, with the residual computed rather than supplied:
    /// `residual = stored_change − (−dissipated + port + active + deposition_work +
    /// discretization_defect)`. Engine readings that already carry these terms convert through it.
    pub fn closed(
        stored_change: Rat,
        dissipated: Rat,
        port: Rat,
        active: Rat,
        deposition_work: Rat,
        discretization_defect: Rat,
    ) -> Self {
        let residual = &stored_change
            - (-&dissipated + &port + &active + &deposition_work + &discretization_defect);
        Self {
            stored_change,
            dissipated,
            port,
            active,
            deposition_work,
            discretization_defect,
            residual,
        }
    }

    pub fn is_exact(&self) -> bool {
        self.residual.is_zero()
    }

    /// The word part: the balance before any deposit, `−dissipated + port + active + defect`.
    pub fn word_change(&self) -> Rat {
        -&self.dissipated + &self.port + &self.active + &self.discretization_defect
    }

    /// **Join an active receiver's delivered power** ([`crate::receiver::face::ReceiverExchange::delivered`]):
    /// the power becomes part of the active term and the residual is recomputed, so a balance that
    /// did not yet count a joined receiver closes exactly when it does.
    pub fn joined_active(&self, delivered: &Rat) -> Self {
        Self::closed(
            self.stored_change.clone(),
            self.dissipated.clone(),
            self.port.clone(),
            &self.active + delivered,
            self.deposition_work.clone(),
            self.discretization_defect.clone(),
        )
    }
}

/// [definition] The discrete stepping scheme.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Scheme {
    /// `ē = Q(x + x⁺)/2`: exact discrete balance.
    Midpoint,
    /// `ē = Q x⁺`: carries `−½⟨Δq, QΔq⟩`.
    BackwardEuler,
    /// `Nω=Cw+he−h(Ku+∇Q(u))`, `(u⁺,w⁺)=(u+hω,ω)`.
    /// This requires the explicit loaded nonlinear element relation, not a quadratic surrogate.
    QuarticKickDrift,
    /// [definition; agent-inferred, October 11] **The staggered (leapfrog) tick** of a medium whose
    /// storage is two families exchanging through one incidence `D` (`Ω = [[0, Dᵀ], [−D, 0]]`),
    /// each family advanced at the other's time midpoint. Its bond, at the midpoint effort `ē`, is
    /// admitted up to the scheme's own residual `r = (h/2) Σ Δē`, `Σ = [[0, Dᵀ], [D, 0]]`, so its
    /// defect is `⟨ē, r⟩ = (h/4) Δ⟨e, Σ e⟩`, which telescopes: the conserved form is the staggered
    /// energy `E − (h/4)⟨e, Σ e⟩`, not `E`. The reference law refuses it; its medium executes it
    /// (`physics::wave::WaveChain`), and its one-neighbour cone is what the midpoint's global solve
    /// would lose.
    Staggered,
}

/// [definition; agent-inferred, October 11] **How a law executes its step's linear solve**: the
/// exact inverse, or a certified chart `X̂` whose equation residual the balance reports (the HNN's
/// lattice word, `hnn::chart`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StepSolve {
    Exact,
    Charted,
}

/// [definition; agent-inferred, October 11] **What a law declares about its word of motion**: the
/// scheme its advance realizes (whose own defect and conserved form the balance is read against),
/// its step `h`, and its solve.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Declaration {
    pub scheme: Scheme,
    pub step: Rat,
    pub solve: StepSolve,
}

/// [definition; agent-inferred, October 11] **A declared word of motion**: the advance, with the
/// two storage-equation residuals its bond is admitted up to. With `ē` the bond's storage effort,
/// the storage flow is `−M Δx/h`, and the bond with that flow raised by `(r_s + r_c)/h` lies in `D`:
/// - `scheme`, `r_s`: the scheme's own (zero for midpoint and backward Euler, `(h/2)ΣΔē` for the
///   staggered tick), whose pairing `⟨ē, r_s⟩` with the effort's offset from the midpoint
///   `⟨Q x̄ − ē, M Δx⟩` is the balance's `discretization_defect`;
/// - `chart`, `r_c = M Δx − h((J − R + L)ē + B u) − r_s`: the executed solve's (zero for an exact
///   solve), whose pairing `⟨ē, r_c⟩` is the balance's `residual`, within `bound`.
///
/// [definition; agent-inferred, October 11; G14] **A candidate, not a continuation.** The fields are
/// public so that any implementer, in or out of the crate, states its word; the statement is a claim
/// until [`HolonLaw::checked_advance`] reads it against the law's declaration. Nothing that continues
/// a word consumes a bare [`DeclaredAdvance`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeclaredAdvance {
    pub advance: Advance,
    pub scheme: Vec<Rat>,
    pub chart: Vec<Rat>,
    pub bound: Rat,
}

impl DeclaredAdvance {
    /// An advance whose bond is **claimed** admitted as it stands: both residuals zero, bound zero.
    /// The claim is the caller's; the checker refuses a bond that `D` does not contain, an exact
    /// solve that left a chart term, and a scheme that owes a residual of its own
    /// ([`HolonLaw::checked_advance`]).
    pub fn admitted(advance: Advance, storage: usize) -> Self {
        Self {
            advance,
            scheme: crate::ratio::linear::vector::zeros(storage),
            chart: crate::ratio::linear::vector::zeros(storage),
            bound: Rat::zero(),
        }
    }
}

/// One word of motion: the reached state, the step bond it was admitted with, and its balance.
///
/// [definition; agent-inferred, October 11; G14] **The raw word.** Every field is public: a value of
/// this type is what a law *states*, not what any reader has verified. A balance that closes
/// ([`EnergyBalance::is_exact`]) says the stated terms sum, not that they are the law's: the reached
/// state, the commit, the bond and every term are the producer's own. The word an application
/// continues from is [`CheckedAdvance`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Advance {
    pub state: HolonState,
    /// The step bond `(−Δx/h, ē; f_R, −R f_R; f_P, u; f_A, L f_A)`, admitted by `D`.
    pub bond: Bond,
    pub balance: EnergyBalance,
}

/// [definition] **A passive coholon's reading** (`Holon/Law.passive_reading`): the linear
/// reading of the storage effort, and the power drawn, which is zero.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PassiveReading {
    pub value: Vec<Rat>,
    pub power: Rat,
}

/// [definition] **The Holon law.**
pub trait HolonLaw {
    /// The law this motion realizes.
    fn holon(&self) -> &Holon;

    /// One word of motion from `state` under the declared external input chart, with its balance.
    /// The loaded quartic scheme reads an incoming wave; its bond carries `input−ω/Y`.
    ///
    /// [definition; agent-inferred, October 11; G14] **Scope: the raw one-step algebra.** The
    /// returned [`Advance`] is a candidate: the law's own statement of its word, valid as that and
    /// checked by nothing here. A caller that continues the word (adopts the reached state, hands it
    /// to another owner, books its balance) takes it from [`HolonLaw::checked_advance`], which reads
    /// it against [`HolonLaw::declaration`] and issues a
    /// [`CheckedAdvance`](crate::holon::conformance::CheckedAdvance), or refuses with a typed
    /// [`HolonError`].
    fn advance(&self, state: &HolonState, input: &[Rat]) -> Result<Advance, HolonError>;

    /// **interconnect**: the law on the whole of the Holarchy that [`Holon::interconnect`] returns
    /// for this law's Holon and another's under a declared gluing; a gluing defect is returned
    /// inside [`HolonError::Gluing`]. Reception between two participants is
    /// [`JointLaw::interact`], which solves a step of such a whole.
    fn interconnect(&self, other: &Self, gluing: &Gluing) -> Result<Self, HolonError>
    where
        Self: Sized;

    /// **receive**: the zero-storage specialization of joint reception
    /// (`Holarchy/Reception.zero_storage_receiver_is_passive_reading`). A receiver at rest that
    /// stores nothing, coupled at the storage efforts by `reader = C`, is joined to this law
    /// ([`JointLaw::reading`]) and one joint step is solved: the source advances by its own law,
    /// the receiver reaches `h C ē_S` at zero power, and the joint balance is the source's own.
    fn receive(
        &self,
        state: &HolonState,
        input: &[Rat],
        reader: &ExactRatMatrix,
        receipt: &ReceiptLaw,
    ) -> Result<InteractionReturn<JointStep>, HolonError>;

    /// **restrict**: the pushforward of the interconnection along a port map
    /// (`Holon/Restriction.pushforwardD_isDirac`).
    ///
    /// [definition; agent-inferred, October 11; G14] **Scope: a static Dirac pushforward.** It maps
    /// the interconnection's structure at the ports and nothing else: no state, no storage, no clock
    /// and no residual is carried across, so it is not a coarse-grained continuation. A moving or
    /// recharted continuation is a restriction square (`holon::restriction::{square_descent,
    /// tower_square_descent}`, `tube`), whose future and residual obligations are consumed before a
    /// fibre is discarded: a failed square is a [`Descent::Defect`](crate::holon::restriction::Descent)
    /// with its fibre, or a typed [`HolonError::Unsupported`].
    fn restrict(&self, map: &PortMap) -> Result<DiracStructure, HolonError> {
        map.pushforward(self.holon().port_holon().dirac())
    }

    /// [definition; agent-inferred, October 11] **The declaration**: the scheme, step and solve this
    /// law's advance realizes. A law that declares none is refused by the declared conformance.
    fn declaration(&self) -> Result<Declaration, HolonError> {
        Err(HolonError::Unsupported {
            what: "a declared scheme",
            reason: "this law does not declare its scheme, step and solve",
        })
    }

    /// [definition; agent-inferred, October 11] **The declared word**: [`HolonLaw::advance`] with
    /// the scheme's and the solve's storage-equation residuals and the solve's certified bound
    /// ([`DeclaredAdvance`]), so the balance's defect and residual are read against what produced
    /// them (`holon::conformance::check_declared_advance`). Like [`HolonLaw::advance`] it is a
    /// candidate; [`HolonLaw::checked_advance`] is the reading that issues a continuation.
    fn declared_advance(
        &self,
        state: &HolonState,
        input: &[Rat],
    ) -> Result<DeclaredAdvance, HolonError> {
        let _ = (state, input);
        Err(HolonError::Unsupported {
            what: "a declared advance",
            reason: "this law does not state its step's residuals",
        })
    }

    /// [definition; agent-inferred, October 11; G14] **The checked continuation**: this law's
    /// declared word read against its declaration, its input and its Holon's constitution by the
    /// scheme-specific checker (`holon::conformance::check_declared_advance`), issued as a
    /// [`CheckedAdvance`] that only that checker can construct. A law that declares nothing, a
    /// scheme its constitution does not carry, a nonpositive step, an input or state of the wrong
    /// extent, an external effort that is not the requested input (the loaded quartic's is
    /// `input − ω/Y`), or a word that does not satisfy its scheme's equations is refused with a typed
    /// [`HolonError`] before any continuation exists. An implementer cannot forge the result by
    /// overriding this method: [`CheckedAdvance`] has no public constructor.
    fn checked_advance(
        &self,
        state: &HolonState,
        input: &[Rat],
    ) -> Result<CheckedAdvance, HolonError>
    where
        Self: Sized,
    {
        crate::holon::conformance::check_declared_advance(self, state, input)
    }

    /// **pullback**: a coarse effort (covector) returns to the fine ports by `Pᵀ`
    /// (`Holon/Law.pullback_law`).
    fn pullback(&self, map: &PortMap, effort: &[Rat]) -> Result<Vec<Rat>, HolonError> {
        if map.source_ports() != self.holon().counts().total() {
            return Err(HolonError::Shape {
                what: "pullback map source ports",
                expected: self.holon().counts().total(),
                found: map.source_ports(),
            });
        }
        map.pull_effort(effort)
    }
}

/// Raw rational coefficients of one word at explicit material, before solving.
/// `f = A_f z + c_f`, `e = A_e z + c_e`, `system z = target`.
/// These coefficients are not an admitted bond or a unique-solve certificate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CommitCoefficients {
    pub counts: crate::holon::PortCounts,
    pub storage: ExactRatMatrix,
    pub flow_coefficient: ExactRatMatrix,
    pub effort_coefficient: ExactRatMatrix,
    pub flow_constant: Vec<Rat>,
    pub effort_constant: Vec<Rat>,
    pub dirac_flow: ExactRatMatrix,
    pub dirac_effort: ExactRatMatrix,
    pub system: ExactRatMatrix,
    pub target: Vec<Rat>,
    /// The external effort injection `I_P`, with arbitrary external extent.
    pub external_effort_coefficient: ExactRatMatrix,
    /// `-E I_P`: the change of target per external effort coordinate.
    pub external_target: ExactRatMatrix,
}

/// [definition] **The exact reference law** over ℚ: the Dirac-form step of [`Holon`] at step `h`
/// under a declared scheme.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReferenceHolon {
    holon: Holon,
    step: Rat,
    scheme: Scheme,
    loaded_solve: Option<ExactRatMatrix>,
}

impl ReferenceHolon {
    pub fn new(holon: Holon, step: Rat, scheme: Scheme) -> Result<Self, HolonError> {
        if step <= Rat::zero() {
            return Err(HolonError::NonpositiveStep);
        }
        let loaded_solve = match (holon.loaded_parametron(), scheme) {
            (Some(element), Scheme::QuarticKickDrift) => Some(element.operator(&step)?.inverse()?),
            (None, Scheme::Midpoint | Scheme::BackwardEuler) => None,
            (_, Scheme::Staggered) => {
                return Err(HolonError::Unsupported {
                    what: "the staggered scheme in the reference law",
                    reason: "the reference law solves the whole Dirac step; a staggered tick is its medium's own law",
                });
            }
            _ => {
                return Err(HolonError::Unsupported {
                    what: "the constitutive relation and stepping scheme",
                    reason: "quartic storage needs its declared mixed kick/drift; quadratic schemes do not consume it",
                });
            }
        };
        Ok(Self {
            holon,
            step,
            scheme,
            loaded_solve,
        })
    }

    pub fn step(&self) -> &Rat {
        &self.step
    }

    pub fn scheme(&self) -> Scheme {
        self.scheme
    }

    /// Assemble one word's rational coefficients at explicit `(Q, L, Q')`.
    /// The same shape checks precede assembly as in [`Self::commit_balance`].
    /// No inverse or representative of a plural preimage fibre is chosen here.
    pub fn prepare_commit(
        &self,
        state: &HolonState,
        input: &[Rat],
        storage: &SymmetricForm,
        active: &ExactRatMatrix,
        deposit: &SymmetricForm,
    ) -> Result<CommitCoefficients, HolonError> {
        if self.scheme == Scheme::QuarticKickDrift {
            return Err(HolonError::Unsupported {
                what: "quadratic commit coefficients for a quartic law",
                reason: "advance consumes the explicit loaded constitutive relation",
            });
        }
        let port_holon = self.holon.port_holon();
        let c = port_holon.counts();
        if storage.extent() != c.storage || deposit.extent() != c.storage {
            return Err(HolonError::Shape {
                what: "committed storage extent",
                expected: c.storage,
                found: storage.extent().max(deposit.extent()),
            });
        }
        if active.rows() != c.active || active.columns() != c.active {
            return Err(HolonError::Shape {
                what: "committed active extent",
                expected: c.active,
                found: active.rows(),
            });
        }
        let x = &state.configuration;
        if x.len() != c.storage {
            return Err(HolonError::Shape {
                what: "state configuration",
                expected: c.storage,
                found: x.len(),
            });
        }
        if input.len() != c.external {
            return Err(HolonError::Shape {
                what: "external input efforts",
                expected: c.external,
                found: input.len(),
            });
        }
        let (sigma, rho, pi, alpha) = (c.storage, c.resistive, c.external, c.active);
        let n = c.total();
        let q = form_matrix(storage);
        let r = port_holon.resistance().resistance();
        let h = &self.step;
        let inverse_step = Rat::one() / h;
        let weight = match self.scheme {
            Scheme::Midpoint => rat(1, 2),
            Scheme::BackwardEuler => Rat::one(),
            Scheme::QuarticKickDrift | Scheme::Staggered => {
                unreachable!("refused before quadratic assembly")
            }
        };
        // A descriptor mass is checked against both forms: its energy form must be symmetric.
        if let Some(mass) = self.holon.mass() {
            crate::holon::energy_form(storage, mass)?;
            crate::holon::energy_form(deposit, mass)?;
        }
        // Unknowns z = (x⁺, f_R, f_P, f_A). Step bond: f = A_f z + c_f, e = A_e z + c_e; the
        // storage flow is `−M(x⁺ − x)/h` (`M = 1` at unit mass).
        let (xo, ro, po, ao) = (0, sigma, sigma + rho, sigma + rho + pi);
        let mass = self.holon.mass();
        let flow_coefficient = matrix(n, n, |row, column| {
            if row < sigma {
                match mass {
                    Some(mass) if column < xo + sigma => -(at(mass, row, column) * &inverse_step),
                    None if column == xo + row => -inverse_step.clone(),
                    _ => Rat::zero(),
                }
            } else if row == column {
                Rat::one()
            } else {
                Rat::zero()
            }
        })?;
        let effort_coefficient = matrix(n, n, |row, column| {
            if row < sigma && column < sigma {
                &weight * at(&q, row, column)
            } else if (ro..ro + rho).contains(&row) && (ro..ro + rho).contains(&column) {
                -at(r, row - ro, column - ro)
            } else if (ao..ao + alpha).contains(&row) && (ao..ao + alpha).contains(&column) {
                at(active, row - ao, column - ao)
            } else {
                Rat::zero()
            }
        })?;
        let mut flow_constant = crate::ratio::linear::vector::zeros(n);
        let mut effort_constant = crate::ratio::linear::vector::zeros(n);
        let qx = q.apply(x)?;
        let momentum = self.holon.momentum(x)?;
        for i in 0..sigma {
            flow_constant[i] = &inverse_step * &momentum[i];
            if self.scheme == Scheme::Midpoint {
                effort_constant[i] = rat(1, 2) * &qx[i];
            }
        }
        effort_constant[po..po + pi].clone_from_slice(input);
        let form = port_holon.dirac().form();
        let f = form.flow_matrix()?;
        let e = form.effort_matrix()?;
        let system = f
            .multiply(&flow_coefficient)?
            .add(&e.multiply(&effort_coefficient)?)?;
        let target = neg(&crate::ratio::linear::vector::add(
            &f.apply(&flow_constant)?,
            &e.apply(&effort_constant)?,
        ));
        let external_effort_coefficient = matrix(n, pi, |row, column| {
            if row == po + column {
                Rat::one()
            } else {
                Rat::zero()
            }
        })?;
        let external_target = matrix(e.rows(), pi, |row, column| -at(&e, row, po + column))?;
        Ok(CommitCoefficients {
            counts: c,
            storage: q,
            flow_coefficient,
            effort_coefficient,
            flow_constant,
            effort_constant,
            dirac_flow: f,
            dirac_effort: e,
            system,
            target,
            external_effort_coefficient,
            external_target,
        })
    }

    /// **The balance of one word at explicit material** `(Q, L)` followed by a deposit `Q → Q'`
    /// (`Holon/Deposition.commit_balance`): the returned balance is the word's plus the
    /// deposition work `½⟨x⁺, (Q' − Q) x⁺⟩`, and `stored_change = E(x⁺; Q') − E(x; Q)`.
    ///
    /// [definition; agent-inferred, October 11; G14] **Scope: a one-step balance diagnostic, not an
    /// adoption.** `(Q, L, Q')` are the caller's supplied material, and `self` is read and left
    /// unchanged: nothing here installs `Q'` as the material the next word reads. The returned
    /// [`Advance`]'s state carries `commit + 1`, but a following [`HolonLaw::advance`] reads *this
    /// Holon's* [`Holon::storage_at`] (its declared form or pump schedule), not the `Q'` supplied
    /// here, so the state is not evidence that any continuation adopted `Q'`. The word the law
    /// itself continues is [`HolonLaw::advance`] (its own scheduled next storage, read by
    /// [`HolonLaw::checked_advance`]); a deposit that is adopted and bound to its producer, source
    /// and clock is [`crate::receiver::reception::continuation::JointProducer::return_storage`], and
    /// a solved joint step is [`crate::receiver::reception::JointStep`] (with
    /// [`crate::receiver::reception::continuation::JointProducer::interact`]). The Lean statement is
    /// the balance identity `commit_balance`, which likewise says nothing of which material the
    /// next word reads.
    pub fn commit_balance(
        &self,
        state: &HolonState,
        input: &[Rat],
        storage: &SymmetricForm,
        active: &ExactRatMatrix,
        deposit: &SymmetricForm,
    ) -> Result<Advance, HolonError> {
        let CommitCoefficients {
            counts: c,
            flow_coefficient,
            effort_coefficient,
            flow_constant,
            effort_constant,
            system,
            target,
            ..
        } = self.prepare_commit(state, input, storage, active, deposit)?;
        let port_holon = self.holon.port_holon();
        let (sigma, rho, pi, alpha) = (c.storage, c.resistive, c.external, c.active);
        let (xo, ro, po, ao) = (0, sigma, sigma + rho, sigma + rho + pi);
        let r = port_holon.resistance().resistance();
        let h = &self.step;
        let x = &state.configuration;
        let z = match system.preimage_fibre(&target)? {
            None => return Err(HolonError::Inconsistent),
            Some((z, kernel)) if kernel.is_empty() => z,
            Some((_, kernel)) => {
                return Err(HolonError::NotUniquelySolvable {
                    nullity: kernel.len(),
                });
            }
        };
        let flow = crate::ratio::linear::vector::add(&flow_coefficient.apply(&z)?, &flow_constant);
        let effort =
            crate::ratio::linear::vector::add(&effort_coefficient.apply(&z)?, &effort_constant);
        let bond = Bond::new(flow, effort)?;
        if !port_holon.dirac().contains(&bond)? {
            return Err(HolonError::NotAdmitted);
        }
        let x_next: Vec<Rat> = z[xo..xo + sigma].to_vec();
        let resistive_flow = &z[ro..ro + rho];
        let external_flow = &z[po..po + pi];
        let active_flow = &z[ao..ao + alpha];
        let delta = sub(&x_next, x);
        // The energies read the descriptor mass, `½⟨x, QᵀM x⟩` (`½⟨x, Q x⟩` at unit mass).
        let energy = |form: &SymmetricForm, x: &[Rat]| self.holon.energy_in(form, x);
        let discretization_defect = match self.scheme {
            Scheme::Midpoint => Rat::zero(),
            Scheme::BackwardEuler => -energy(storage, &delta)?,
            Scheme::QuarticKickDrift | Scheme::Staggered => {
                unreachable!("refused before quadratic assembly")
            }
        };
        let deposition_work = energy(deposit, &x_next)? - energy(storage, &x_next)?;
        let balance = EnergyBalance::closed(
            energy(deposit, &x_next)? - energy(storage, x)?,
            h * quad(r, resistive_flow)?,
            h * dot(input, external_flow),
            h * quad(active, active_flow)?,
            deposition_work,
            discretization_defect,
        );
        Ok(Advance {
            state: HolonState {
                configuration: x_next,
                commit: state.commit + 1,
            },
            bond,
            balance,
        })
    }

    /// The step bond split by kind.
    pub fn kinds(&self, advance: &Advance) -> Result<KindBonds, HolonError> {
        self.holon.port_holon().split(&advance.bond)
    }
}

impl HolonLaw for ReferenceHolon {
    fn holon(&self) -> &Holon {
        &self.holon
    }

    /// The word at the material in force; a pumped Holon deposits its next scheduled storage.
    fn advance(&self, state: &HolonState, input: &[Rat]) -> Result<Advance, HolonError> {
        if let (Some(element), Some(solve)) = (self.holon.loaded_parametron(), &self.loaded_solve) {
            let rate = solve.apply(&element.right(&self.step, &state.configuration, input)?)?;
            let advanced = element.executed(&self.step, state, input, &rate)?;
            if !self.holon.port_holon().dirac().contains(&advanced.bond)?
                || !advanced.balance.is_exact()
            {
                return Err(HolonError::NotAdmitted);
            }
            return Ok(advanced);
        }
        let storage = self.holon.storage_at(state.commit);
        let deposit = self.holon.storage_at(state.commit + 1);
        self.commit_balance(
            state,
            input,
            storage,
            self.holon.active().relation(),
            deposit,
        )
    }

    fn declaration(&self) -> Result<Declaration, HolonError> {
        Ok(Declaration {
            scheme: self.scheme,
            step: self.step.clone(),
            solve: StepSolve::Exact,
        })
    }

    /// The reference law's bond is admitted as it stands: it solves the whole Dirac step exactly.
    fn declared_advance(
        &self,
        state: &HolonState,
        input: &[Rat],
    ) -> Result<DeclaredAdvance, HolonError> {
        Ok(DeclaredAdvance::admitted(
            self.advance(state, input)?,
            self.holon.counts().storage,
        ))
    }

    fn interconnect(&self, other: &Self, gluing: &Gluing) -> Result<Self, HolonError> {
        if self.step != other.step || self.scheme != other.scheme {
            return Err(HolonError::Unsupported {
                what: "joining reference laws",
                reason: "the two laws step at different steps or schemes",
            });
        }
        Self::new(
            self.holon
                .interconnect(&other.holon, gluing)?
                .whole()
                .clone(),
            self.step.clone(),
            self.scheme,
        )
    }

    fn receive(
        &self,
        state: &HolonState,
        input: &[Rat],
        reader: &ExactRatMatrix,
        receipt: &ReceiptLaw,
    ) -> Result<InteractionReturn<JointStep>, HolonError> {
        let sigma = self.holon.counts().storage;
        if state.configuration.len() != sigma {
            return Err(HolonError::Shape {
                what: "source configuration",
                expected: sigma,
                found: state.configuration.len(),
            });
        }
        let joint = JointLaw::reading(self, reader)?;
        let mut configuration = state.configuration.clone();
        configuration.extend(crate::ratio::linear::vector::zeros(reader.rows()));
        joint.interact(
            &HolonState::at(configuration, state.commit),
            input,
            &ReceiverFace::receiver_state(sigma, reader.rows())?,
            receipt,
        )
    }
}

/// [definition] **The active receiver interface** (`Holon/Law.active_receiver_law`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ActiveReceiverReading {
    /// Power delivered into the Holon side, `⟨e_H, −G Δ⟩`.
    pub holon_power: Rat,
    /// Power delivered into the receiver side, `⟨e_R, G Δ⟩`.
    pub receiver_power: Rat,
    /// `D_Σ = ⟨Δ, G Δ⟩`, `Δ = e_H − e_R`.
    pub dissipation: Rat,
}

/// Join a Holon effort `e_H` and a receiver effort `e_R` through a certified passive interface
/// conductance `G`: `P_H + P_R = −D_Σ` and `D_Σ ≥ 0` (checked, and refused if violated).
pub fn active_receiver(
    conductance: &ResistiveRelation,
    holon_effort: &[Rat],
    receiver_effort: &[Rat],
) -> Result<ActiveReceiverReading, HolonError> {
    let g = conductance.resistance();
    let delta = sub(holon_effort, receiver_effort);
    let current = g.apply(&delta)?;
    let holon_power = dot(&neg(&current), holon_effort);
    let receiver_power = dot(&current, receiver_effort);
    let dissipation = quad(g, &delta)?;
    if &holon_power + &receiver_power != -dissipation.clone() || dissipation < Rat::zero() {
        return Err(HolonError::NotAdmitted);
    }
    Ok(ActiveReceiverReading {
        holon_power,
        receiver_power,
        dissipation,
    })
}
