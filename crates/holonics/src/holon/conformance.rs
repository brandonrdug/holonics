//! **Conformance: the checks every Holon implementation passes.**
//!
//! [definition] Generic checks over [`HolonLaw`]: Tellegen on a Dirac structure
//! (`Holon/Dirac.tellegen`, `Holon/Dirac.IsDirac.power_eq_zero`); an exact advance
//! (`Holon/Law.advance_law`: residual zero, step bond admitted); a run whose aggregated
//! balance closes; interconnection closure and additivity (`Holon/Law.PortHolon.interconnect`,
//! `Holon/Law.storageEnergy_blocks`, `Holon/Law.dissipation_blocks`); reception at a zero-storage
//! receiver (`Holarchy/Reception.zero_storage_receiver_is_passive_reading`,
//! `Holon/Law.passive_reading`); restriction and pullback
//! (`Holon/Restriction.pushforwardD_isDirac`, `Holon/Law.pullback_law`).
//!
//! [definition] The witnesses mirror `Holon/Conformance`: the medium
//! (`Holon/Conformance.medium_rate_agrees`), diffusion
//! (`Holon/Conformance.diffusion_dissipates`), the linear SSM
//! (`Holon/Conformance.ssm_port_output`), the pair contact
//! (`Holon/Conformance.pairContact_resistive`), the pumped LC loop
//! (`Holon/Conformance.lc_pump_work`), Maxwell on the triangle
//! (`Holon/Conformance.maxwell_gauss`, `Holon/Conformance.maxwell_balance`) and the
//! `so(3)` Lie–Poisson truncation (`Holon/Conformance.hat_casimir`,
//! `Holon/Conformance.navierStokes_balance`); the deposition witnesses mirror
//! `Holon/Deposition`. A resident realization owes the chart square "exact reference value ∈
//! returned ball" against these checks.
//!
//! [definition; agent-inferred, October 11] **Each law is checked against its declared scheme**
//! ([`check_declared_advance`]): every executing medium (the reference law, the HNN's ring element
//! and contact transit, `hnn::propagation::{RingElementLaw, ContactTransitLaw}`, and the staggered
//! wave chain, `physics::wave::WaveChain`) declares its scheme, step and solve, and its word is read
//! against that declaration: the storage flow is the actual change `−M Δx/h`, the effort is the
//! scheme's, the bond is admitted up to the scheme's and the chart's storage-equation residuals,
//! the dissipated, port and active terms are the bond's powers, the stored change is the Holon's
//! energy (descriptor mass included), the defect is the scheme's own term and the residual is the
//! chart's term within its certified bound. Agreement with the reference law
//! ([`check_reference_agreement`]) is claimed only for a declared midpoint or backward Euler law
//! with an exact solve; a staggered tick is a different law of the same Holon (its one-neighbour
//! cone).
//!
//! [definition; agent-inferred, October 11; G14] **Two scopes: a narrow diagnostic and the checked
//! continuation.**
//! - [`check_exact_advance`] (and [`check_run`], [`check_interaction`], which repeat it) reads that
//!   one candidate's balance residual is zero and its step bond is contained in `D`, nothing more.
//!   It does not read that the reached state, the commit, the bond's kinds, the powers or the stored
//!   change are the law's, so a candidate that invents them passes. It returns the candidate
//!   unchanged and issues nothing a continuation may rely on.
//! - [`check_declared_advance`] is the **scheme-specific checker**. It refuses the domain before it
//!   executes the law (a nonpositive step, a state or an input of the wrong extent), refuses a
//!   composition it does not state (no declaration; a scheme the Holon's constitution does not
//!   carry; a charted solve of the loaded quartic) with a typed [`HolonError`], reads the word
//!   against its declared scheme, and issues the [`CheckedAdvance`], the only continuation an
//!   application may take from a law. The entry is this free function and no method of
//!   [`HolonLaw`]: a trait method can be overridden, and an external implementation could then hand
//!   back a genuine continuation it holds from another state or input.
//!
//! [definition; agent-inferred, October 11; G14] **The external port is bound to the requested
//! input, by each scheme's own relation.** For the midpoint, backward Euler and the staggered tick
//! the bond's external effort is the requested input `u` (the Holon's sources: `ReferenceHolon`'s
//! `u`, the ring element's contrast, the transit's channel waves, the wave chain's node sources
//! `s`), and a plugin that ignores a nonzero `u` is refused. For the loaded quartic it is the wave
//! port's own relation `e_P = input − ω/Y` (`Y` the element's admittance,
//! [`LoadedParametron::admittance`]), and the word is read against the element's actual step
//! relation `Nω = Cw + h e − h(Ku + ∇Q(u))`, `F(u, w) = (u + hω, ω)` and its actual energy
//! (`E = ½uᵀKu + ½wᵀCw + Q(u)`), the balance's defect being the kick/drift term; the quartic's
//! solve is exact (a charted loaded solve needs the envelope its certificates do not give). A new
//! [`Scheme`] must state its external relation here: the match over schemes is exhaustive, so none
//! falls back to the midpoint's.
//!
//! [definition; agent-inferred] The Lie–Poisson witness freezes the modulated structure at the
//! current state, `Ω = hat(x_k)`: every frozen structure is skew, so each word is Dirac and
//! balances exactly, and with `G = 1` the energy is the Casimir `|x|²/2`, preserved exactly. The
//! Casimir for general `G` needs the midpoint-modulated structure `hat(x̄)`, a nonlinear implicit
//! step that is not implemented here.

use std::ops::Deref;

use crate::ratio::Rat;
use num_traits::Zero;

use crate::holarchy::Gluing;
use crate::holon::dirac::DiracStructure;
use crate::holon::law::{
    Advance, Declaration, DeclaredAdvance, EnergyBalance, HolonLaw, ReferenceHolon, Scheme,
    StepSolve,
};
use crate::holon::parametron::LoadedParametron;
use crate::holon::port::Bond;
use crate::holon::restriction::PortMap;
use crate::holon::{Holon, HolonError, HolonState, KindBonds};
use crate::ratio::linear::vector::{add, dot, form_matrix, is_zero, neg, scale, sub};
use crate::ratio::{integer, rat};
use num_traits::{One, Signed};

/// Tellegen on a structure: every basis pair pairs to zero and `D^⊥ = D`. Returns the pairings
/// checked.
pub fn check_tellegen(structure: &DiracStructure) -> Result<usize, HolonError> {
    let checked = structure.tellegen()?;
    if structure.form().orthogonal()? != *structure.form() {
        return Err(HolonError::ConformanceFailed {
            what: "a Dirac structure equals its orthogonal",
        });
    }
    Ok(checked)
}

/// [definition; agent-inferred, October 11; G14] **A narrow diagnostic of one candidate**: its
/// balance residual is zero and its step bond is contained in `D`. Nothing more is read. The reached
/// state, the commit, the bond's kinds, the dissipated, port and active powers and the stored change
/// are not compared with the law's, so a candidate that invents them passes. It returns the
/// candidate unchanged and issues no continuation: a word that is continued is read by
/// [`check_declared_advance`], which binds each of those terms to the declared scheme and issues the
/// [`CheckedAdvance`]. This diagnostic is kept for the reference law's own closure
/// (`Holon/Law.advance_law`), where the law is the definition, and for the tests of its
/// composites ([`check_run`], [`check_interaction`]).
pub fn check_exact_advance<L: HolonLaw>(
    law: &L,
    state: &HolonState,
    input: &[Rat],
) -> Result<Advance, HolonError> {
    let advance = law.advance(state, input)?;
    if !advance.balance.is_exact() {
        return Err(HolonError::ConformanceFailed {
            what: "the energy balance residual is zero",
        });
    }
    if !law.holon().port_holon().dirac().contains(&advance.bond)? {
        return Err(HolonError::NotAdmitted);
    }
    Ok(advance)
}

/// `commits` candidates, each read by the narrow diagnostic [`check_exact_advance`], under one
/// input; returns the reached state and the summed balance (only the aggregate is retained).
pub fn check_run<L: HolonLaw>(
    law: &L,
    state: &HolonState,
    input: &[Rat],
    commits: u64,
) -> Result<(HolonState, EnergyBalance), HolonError> {
    let zero = Rat::zero();
    let mut total = EnergyBalance {
        stored_change: zero.clone(),
        dissipated: zero.clone(),
        port: zero.clone(),
        active: zero.clone(),
        deposition_work: zero.clone(),
        discretization_defect: zero.clone(),
        residual: zero,
    };
    let mut current = state.clone();
    for _ in 0..commits {
        let advance = check_exact_advance(law, &current, input)?;
        let b = advance.balance;
        total.stored_change += b.stored_change;
        total.dissipated += b.dissipated;
        total.port += b.port;
        total.active += b.active;
        total.deposition_work += b.deposition_work;
        total.discretization_defect += b.discretization_defect;
        total.residual += b.residual;
        current = advance.state;
    }
    Ok((current, total))
}

/// **Interaction closure and additivity**: the joined law is a Holon (its structure is Dirac), its
/// energy at the concatenated state is the sum of the parts' energies, its advance closes (read by
/// the narrow diagnostic [`check_exact_advance`]), and its dissipation is the sum of the parts'
/// dissipations on their resistive flows.
pub fn check_interaction<L: HolonLaw>(
    a: &L,
    b: &L,
    gluing: &Gluing,
    state_a: &[Rat],
    state_b: &[Rat],
    input: &[Rat],
) -> Result<(L, Advance), HolonError> {
    let composite = a.interconnect(b, gluing)?;
    let port_holon = composite.holon().port_holon();
    check_tellegen(port_holon.dirac())?;
    let mut configuration = state_a.to_vec();
    configuration.extend(state_b.iter().cloned());
    let energy = |law: &L, x: &[Rat]| law.holon().energy_in(law.holon().port_holon().storage(), x);
    let parts = energy(a, state_a)? + energy(b, state_b)?;
    if energy(&composite, &configuration)? != parts {
        return Err(HolonError::ConformanceFailed {
            what: "energy is additive over an interconnection",
        });
    }
    let advance = check_exact_advance(&composite, &HolonState::new(configuration), input)?;
    let resistive = port_holon.split(&advance.bond)?.resistive;
    let split = a.holon().counts().resistive;
    let (flow_a, flow_b) = resistive.flow().split_at(split);
    let sum = a.holon().dissipation(flow_a)? + b.holon().dissipation(flow_b)?;
    if composite.holon().dissipation(resistive.flow())? != sum {
        return Err(HolonError::ConformanceFailed {
            what: "dissipation is additive over an interconnection",
        });
    }
    Ok((composite, advance))
}

/// **Restriction and pullback**: the restricted structure is Dirac and a pulled-back effort carries
/// the same power against a flow as the coarse effort against the pushed flow.
pub fn check_restriction<L: HolonLaw>(
    law: &L,
    map: &PortMap,
    flow: &[Rat],
    coarse_effort: &[Rat],
) -> Result<DiracStructure, HolonError> {
    let restricted = law.restrict(map)?;
    check_tellegen(&restricted)?;
    let pulled = law.pullback(map, coarse_effort)?;
    if dot(&pulled, flow) != dot(coarse_effort, &map.push_flow(flow)?) {
        return Err(HolonError::ConformanceFailed {
            what: "the pullback preserves power",
        });
    }
    Ok(restricted)
}

/// The stored energy at a state under the storage in force (and the descriptor mass).
pub fn energy_at<L: HolonLaw>(law: &L, state: &HolonState) -> Result<Rat, HolonError> {
    law.holon().energy_at(state.commit, &state.configuration)
}

fn failed(what: &'static str) -> HolonError {
    HolonError::ConformanceFailed { what }
}

fn shape(what: &'static str, expected: usize, found: usize) -> Result<(), HolonError> {
    if found == expected {
        Ok(())
    } else {
        Err(HolonError::Shape {
            what,
            expected,
            found,
        })
    }
}

/// [definition; agent-inferred, October 11; G14] **The checked application continuation**: a
/// declared word ([`DeclaredAdvance`]) that [`check_declared_advance`] has read against its
/// [`Declaration`], from a state under a requested input. This is what an application continues
/// from; [`HolonLaw::advance`] and [`HolonLaw::declared_advance`] return candidates.
///
/// **Issued by one function.** Every field is private and there is no constructor: the only issuer
/// is the free function [`check_declared_advance`], which executes the law itself and reads the
/// word, so a value of this type exists only for a word whose domain was valid, whose composition
/// the checker states, and whose storage flow, effort, bond, powers, energy, defect and residual
/// were each bound to the scheme that produced them. There is no [`HolonLaw`] method that returns
/// one, so no implementation, in or out of this crate, can answer a request with a genuine
/// continuation it holds from another one. It dereferences to the [`DeclaredAdvance`] it checked,
/// read-only.
///
/// **One request.** It carries the state it was read from and the input it was read under
/// ([`CheckedAdvance::from`], [`CheckedAdvance::input`]) and is **not `Clone`**: a continuation is
/// consumed, never duplicated. A consumer that is handed one rather than asking the checker itself
/// asks [`CheckedAdvance::continues`] for its own state and input (and compares
/// [`CheckedAdvance::declaration`] with its law's) before it applies it.
///
/// ```compile_fail,E0451
/// use holonics::holon::HolonState;
/// use holonics::holon::conformance::CheckedAdvance;
/// use holonics::holon::law::{Declaration, DeclaredAdvance};
///
/// fn forged(
///     declared: DeclaredAdvance,
///     declaration: Declaration,
///     from: HolonState,
/// ) -> CheckedAdvance {
///     CheckedAdvance { declared, declaration, from, input: Vec::new() }
/// }
/// ```
///
/// A trait implementation cannot supply the continuation either: the trait has no such method to
/// implement or override (`E0407`).
///
/// ```compile_fail,E0407
/// use holonics::holarchy::Gluing;
/// use holonics::holon::conformance::CheckedAdvance;
/// use holonics::holon::law::{Advance, HolonLaw};
/// use holonics::holon::{Holon, HolonError, HolonState};
/// use holonics::ratio::Rat;
/// use holonics::ratio::linear::ExactRatMatrix;
/// use holonics::receiver::receipt::ReceiptLaw;
/// use holonics::receiver::reception::{InteractionReturn, JointStep};
///
/// struct Caching;
/// impl HolonLaw for Caching {
///     fn holon(&self) -> &Holon { unimplemented!() }
///     fn advance(&self, _: &HolonState, _: &[Rat]) -> Result<Advance, HolonError> {
///         unimplemented!()
///     }
///     fn interconnect(&self, _: &Self, _: &Gluing) -> Result<Self, HolonError> {
///         unimplemented!()
///     }
///     fn receive(
///         &self,
///         _: &HolonState,
///         _: &[Rat],
///         _: &ExactRatMatrix,
///         _: &ReceiptLaw,
///     ) -> Result<InteractionReturn<JointStep>, HolonError> {
///         unimplemented!()
///     }
///     // A continuation cached from another request has no method to be returned from.
///     fn checked_advance(&self, _: &HolonState, _: &[Rat]) -> Result<CheckedAdvance, HolonError> {
///         unimplemented!()
///     }
/// }
/// ```
///
/// The checked path itself is open to every implementer of the trait:
///
/// ```
/// use holonics::holon::conformance::{CheckedAdvance, check_declared_advance};
/// use holonics::holon::law::HolonLaw;
/// use holonics::holon::{HolonError, HolonState};
/// use holonics::ratio::Rat;
///
/// fn continue_from<L: HolonLaw>(
///     law: &L,
///     state: &HolonState,
///     input: &[Rat],
/// ) -> Result<CheckedAdvance, HolonError> {
///     check_declared_advance(law, state, input)
/// }
/// ```
#[derive(Debug, PartialEq, Eq)]
pub struct CheckedAdvance {
    declared: DeclaredAdvance,
    declaration: Declaration,
    from: HolonState,
    input: Vec<Rat>,
}

impl CheckedAdvance {
    /// The checked word with its two storage-equation residuals and the solve's bound.
    pub fn declared(&self) -> &DeclaredAdvance {
        &self.declared
    }

    /// The scheme, step and solve the word was read against.
    pub fn declaration(&self) -> &Declaration {
        &self.declaration
    }

    /// The state the word was read from.
    pub fn from(&self) -> &HolonState {
        &self.from
    }

    /// The external input the word was read under.
    pub fn input(&self) -> &[Rat] {
        &self.input
    }

    /// Whether this continuation was read from `state` under `input`: a consumer that is handed a
    /// continuation checks it against its own request before applying it.
    pub fn continues(&self, state: &HolonState, input: &[Rat]) -> bool {
        self.from == *state && self.input == input
    }

    /// The state the word reaches.
    pub fn reached(&self) -> &HolonState {
        &self.declared.advance.state
    }

    /// The word's balance, each term traced to what produced it.
    pub fn balance(&self) -> &EnergyBalance {
        &self.declared.advance.balance
    }

    /// The checked word, by value.
    pub fn into_declared(self) -> DeclaredAdvance {
        self.declared
    }

    /// The reached state, by value.
    pub fn into_state(self) -> HolonState {
        self.declared.advance.state
    }
}

impl Deref for CheckedAdvance {
    type Target = DeclaredAdvance;

    fn deref(&self) -> &DeclaredAdvance {
        &self.declared
    }
}

/// [definition; agent-inferred, October 11; G14] **One declared word, read against its declaration**
/// ([`HolonLaw::declaration`], [`HolonLaw::declared_advance`]), and the issue of the
/// [`CheckedAdvance`].
///
/// **The domain, before the law executes:** `h > 0` ([`HolonError::NonpositiveStep`]), the state
/// of the Holon's storage extent and the input of its external extent ([`HolonError::Shape`]).
/// **The composition, before it is read:** a law that declares nothing is refused by its default
/// declaration; a quartic scheme is stated only for a Holon retaining a loaded element and a
/// quadratic scheme only for one that does not; a charted solve of the loaded quartic is not stated
/// ([`HolonError::Unsupported`]). Each refusal precedes [`HolonLaw::declared_advance`], so no
/// continuation, and no executed word, exists for a composition the checker does not state.
///
/// **A quadratic scheme's word** (midpoint, backward Euler, the staggered tick). With `x⁺` the
/// reached point, `Δx = x⁺ − x`, `ē` the bond's storage effort and `Q x̄` the midpoint's:
/// 1. the bond has the Holon's ports, and its external effort is the requested input;
/// 2. the storage flow is the actual change, `f_S = −M Δx/h`;
/// 3. the effort is the declared scheme's: `Q x̄` (midpoint, staggered) or `Q x⁺` (backward Euler);
///    the midpoint and backward Euler schemes carry no residual of their own, and an exact solve
///    no chart residual and no bound;
/// 4. the bond with `f_S + (r_s + r_c)/h` is admitted by `D`, and its resistive and active efforts
///    are `−R f_R` and `L f_A`;
/// 5. `dissipated = h⟨f_R, R f_R⟩`, `port = h⟨e_P, f_P⟩`, `active = h⟨f_A, L f_A⟩`;
/// 6. `stored_change = E(x⁺; Q⁺) − E(x; Q)` and `deposition_work = E(x⁺; Q⁺) − E(x⁺; Q)`, read
///    through the Holon's energy form `QᵀM`;
/// 7. `discretization_defect = ⟨ē, r_s⟩ + ⟨Q x̄ − ē, M Δx⟩` and `residual = ⟨ē, r_c⟩`, with
///    `|residual| ≤ bound`.
///
/// **The loaded quartic's word** is read against the element's own relations: the map
/// `(u + hω, ω)`, the step relation `Nω = Cw + h e − h(Ku + ∇Q(u))`, the bond
/// `(−ω, −Δω/h; ω; ω | Ku + ∇Q(u), Cω, −Dω, e − ω/Y)`, the powers of that bond, the element's
/// energy and the kick/drift defect, with a zero residual.
///
/// Together these are the law `E(x⁺) − E(x) = −dissipated + port + active + deposition_work +
/// discretization_defect + residual`, each term traced to what produced it.
pub fn check_declared_advance<L: HolonLaw>(
    law: &L,
    state: &HolonState,
    input: &[Rat],
) -> Result<CheckedAdvance, HolonError> {
    let declaration = law.declaration()?;
    let holon = law.holon();
    if !declaration.step.is_positive() {
        return Err(HolonError::NonpositiveStep);
    }
    let counts = holon.counts();
    shape(
        "state configuration",
        counts.storage,
        state.configuration.len(),
    )?;
    shape("external input efforts", counts.external, input.len())?;
    let loaded = match (declaration.scheme, holon.loaded_parametron()) {
        (Scheme::QuarticKickDrift, Some(element)) => {
            if declaration.solve != StepSolve::Exact {
                return Err(HolonError::Unsupported {
                    what: "a charted solve of the loaded quartic",
                    reason: "the loaded element's certificates never certify a charted solve implicitly",
                });
            }
            Some(element)
        }
        (Scheme::QuarticKickDrift, None) => {
            return Err(HolonError::Unsupported {
                what: "a quartic scheme declared on a Holon with no loaded element",
                reason: "the kick/drift step reads the Holon's loaded constitutive relation",
            });
        }
        (Scheme::Midpoint | Scheme::BackwardEuler | Scheme::Staggered, Some(_)) => {
            return Err(HolonError::Unsupported {
                what: "a quadratic scheme declared on a Holon retaining a loaded quartic element",
                reason: "midpoint, backward Euler and the staggered tick read a quadratic storage form; the loaded element's relation is its own",
            });
        }
        (Scheme::Midpoint | Scheme::BackwardEuler | Scheme::Staggered, None) => None,
    };
    let declared = law.declared_advance(state, input)?;
    match loaded {
        Some(element) => check_loaded_word(holon, element, &declaration, state, input, &declared)?,
        None => check_quadratic_word(holon, &declaration, state, input, &declared)?,
    }
    Ok(CheckedAdvance {
        declared,
        declaration,
        from: state.clone(),
        input: input.to_vec(),
    })
}

/// The extents of a declared word against the Holon's ports, its commit against the state's, and
/// its certified bound's sign: what both readings of a word share.
fn check_word_extents(
    holon: &Holon,
    state: &HolonState,
    declared: &DeclaredAdvance,
) -> Result<(), HolonError> {
    let counts = holon.counts();
    shape(
        "step bond ports",
        counts.total(),
        declared.advance.bond.ports(),
    )?;
    for (what, found) in [
        (
            "reached configuration",
            declared.advance.state.configuration.len(),
        ),
        ("the scheme's storage residual", declared.scheme.len()),
        ("the chart's storage residual", declared.chart.len()),
    ] {
        shape(what, counts.storage, found)?;
    }
    if Some(declared.advance.state.commit) != state.commit.checked_add(1) {
        return Err(failed("a word advances the commit by one"));
    }
    if declared.bound.is_negative() {
        return Err(failed("a certified bound is nonnegative"));
    }
    Ok(())
}

fn check_quadratic_word(
    holon: &Holon,
    declaration: &Declaration,
    state: &HolonState,
    input: &[Rat],
    declared: &DeclaredAdvance,
) -> Result<(), HolonError> {
    let (advance, h) = (&declared.advance, &declaration.step);
    let port_holon = holon.port_holon();
    check_word_extents(holon, state, declared)?;
    let (x, x_next) = (&state.configuration, &advance.state.configuration);
    let change = holon.momentum(&sub(x_next, x))?;
    let kinds = port_holon.split(&advance.bond)?;
    if kinds.external.effort() != input {
        return Err(failed("the external effort is the requested input"));
    }
    let inverse_step = Rat::one() / h;
    if kinds.storage.flow() != neg(&scale(&inverse_step, &change)).as_slice() {
        return Err(failed("the storage flow is the actual change −MΔx/h"));
    }
    let storage = holon.storage_at(state.commit);
    let effort = kinds.storage.effort();
    let midpoint = form_matrix(storage).apply(&scale(&rat(1, 2), &add(x, x_next)))?;
    let declared_effort = match declaration.scheme {
        Scheme::Midpoint | Scheme::Staggered => midpoint.clone(),
        Scheme::BackwardEuler => form_matrix(storage).apply(x_next)?,
        Scheme::QuarticKickDrift => unreachable!("read by the loaded word"),
    };
    if effort != declared_effort.as_slice() {
        return Err(failed("the storage effort is the declared scheme's"));
    }
    if matches!(declaration.scheme, Scheme::Midpoint | Scheme::BackwardEuler)
        && !is_zero(&declared.scheme)
    {
        return Err(failed(
            "the midpoint and backward Euler carry no residual of their own",
        ));
    }
    if declaration.solve == StepSolve::Exact
        && (!is_zero(&declared.chart) || !declared.bound.is_zero())
    {
        return Err(failed("an exact solve carries no chart residual"));
    }
    let correction = scale(&inverse_step, &add(&declared.scheme, &declared.chart));
    let admitted = port_holon.assemble(&KindBonds {
        storage: Bond::new(add(kinds.storage.flow(), &correction), effort.to_vec())?,
        ..kinds.clone()
    })?;
    if !port_holon.dirac().contains(&admitted)? {
        return Err(HolonError::NotAdmitted);
    }
    let resistance = port_holon.resistance().resistance();
    if kinds.resistive.effort() != neg(&resistance.apply(kinds.resistive.flow())?).as_slice()
        || kinds.active.effort()
            != holon
                .active()
                .relation()
                .apply(kinds.active.flow())?
                .as_slice()
    {
        return Err(failed(
            "the resistive and active efforts are their element relations'",
        ));
    }
    let balance = &advance.balance;
    if balance.dissipated != h * holon.dissipation(kinds.resistive.flow())?
        || balance.port != h * kinds.external.power()
        || balance.active != h * kinds.active.power()
    {
        return Err(failed(
            "the dissipated, port and active terms are the bond's powers",
        ));
    }
    let reached = holon.energy_at(advance.state.commit, x_next)?;
    if balance.stored_change != &reached - holon.energy_at(state.commit, x)?
        || balance.deposition_work != &reached - holon.energy_in(storage, x_next)?
    {
        return Err(failed("the stored change is the Holon's energy"));
    }
    if balance.discretization_defect
        != dot(effort, &declared.scheme) + dot(&sub(&midpoint, effort), &change)
    {
        return Err(failed("the defect is the declared scheme's own term"));
    }
    if balance.residual != dot(effort, &declared.chart) || balance.residual.abs() > declared.bound {
        return Err(failed("the residual is the chart's term within its bound"));
    }
    Ok(())
}

/// The loaded quartic's word against the element's own relations (module header): its map, its
/// step relation, its bond with the wave port `e − ω/Y`, the powers of that bond, its energy and
/// its kick/drift defect.
fn check_loaded_word(
    holon: &Holon,
    element: &LoadedParametron,
    declaration: &Declaration,
    state: &HolonState,
    input: &[Rat],
    declared: &DeclaredAdvance,
) -> Result<(), HolonError> {
    let (advance, h) = (&declared.advance, &declaration.step);
    let port_holon = holon.port_holon();
    check_word_extents(holon, state, declared)?;
    if !is_zero(&declared.scheme) || !is_zero(&declared.chart) || !declared.bound.is_zero() {
        return Err(failed(
            "the loaded kick/drift word carries no residual of its own",
        ));
    }
    let n = element.width();
    let (u, w) = state.configuration.split_at(n);
    let next = &advance.state.configuration;
    let rate = &next[n..];
    let drift = scale(h, rate);
    if &next[..n] != add(u, &drift).as_slice() {
        return Err(failed("the loaded map is (u + hω, ω)"));
    }
    if element.operator(h)?.apply(rate)? != element.right(h, &state.configuration, input)? {
        return Err(failed(
            "the loaded step relation Nω = Cw + he − h(Ku + ∇Q(u))",
        ));
    }
    let change = sub(rate, w);
    let saturating = element
        .saturation()
        .effort(u)
        .map_err(|_| failed("the loaded quartic effort shape"))?;
    let force = add(&element.stiffness().apply(u)?, &saturating);
    let dissipation = element.dissipation().apply(rate)?;
    let port_effort = sub(input, &scale(&(Rat::one() / element.admittance()), rate));
    let expected = Bond::new(
        [
            neg(rate),
            scale(&(-Rat::one() / h), &change),
            rate.to_vec(),
            rate.to_vec(),
        ]
        .concat(),
        [
            force,
            element.capacity().apply(rate)?,
            neg(&dissipation),
            port_effort.clone(),
        ]
        .concat(),
    )?;
    if advance.bond != expected {
        return Err(failed(
            "the loaded bond is the element's own, with the wave port e − ω/Y",
        ));
    }
    if !port_holon.dirac().contains(&advance.bond)? {
        return Err(HolonError::NotAdmitted);
    }
    let balance = &advance.balance;
    if balance.dissipated != h * dot(rate, &dissipation)
        || balance.port != h * dot(rate, &port_effort)
        || !balance.active.is_zero()
        || !balance.deposition_work.is_zero()
    {
        return Err(failed(
            "the loaded dissipated and port terms are the bond's powers",
        ));
    }
    if balance.stored_change != element.energy(next)? - element.energy(&state.configuration)? {
        return Err(failed("the stored change is the loaded element's energy"));
    }
    let kick_drift = dot(&drift, &element.stiffness().apply(&drift)?) / integer(2)
        + element
            .saturation()
            .drift_defect(u, &drift)
            .map_err(|_| failed("the loaded quartic drift shape"))?
        - dot(&change, &element.capacity().apply(&change)?) / integer(2);
    if balance.discretization_defect != kick_drift {
        return Err(failed("the defect is the loaded kick/drift term"));
    }
    if !balance.residual.is_zero() {
        return Err(failed("the loaded exact solve closes its balance"));
    }
    Ok(())
}

/// [definition; agent-inferred, October 11] **A declared midpoint (or backward Euler) law with an
/// exact solve is the reference law's advance**: the reference law on the same Holon, step and
/// scheme reaches the same point with the same bond and balance. A charted solve is read by
/// [`check_declared_advance`] instead, and a staggered tick is refused: it is another law of the
/// same Holon, whose one-neighbour cone the reference law's whole Dirac solve does not keep.
pub fn check_reference_agreement<L: HolonLaw>(
    law: &L,
    state: &HolonState,
    input: &[Rat],
) -> Result<Advance, HolonError> {
    let declaration = law.declaration()?;
    if !matches!(declaration.scheme, Scheme::Midpoint | Scheme::BackwardEuler)
        || declaration.solve != StepSolve::Exact
    {
        return Err(HolonError::Unsupported {
            what: "agreement with the reference law",
            reason: "only a declared midpoint or backward Euler law with an exact solve is the reference law's advance",
        });
    }
    let reference = ReferenceHolon::new(
        law.holon().clone(),
        declaration.step.clone(),
        declaration.scheme,
    )?;
    let advance = law.advance(state, input)?;
    if reference.advance(state, input)? != advance {
        return Err(failed("the declared law's advance is the reference law's"));
    }
    Ok(advance)
}

#[cfg(test)]
mod tests {
    use num_traits::{One, Signed};

    use super::*;
    use crate::geometry::complex::CellComplex;
    use crate::holon::deposition::{
        CommittedEnergyBound, divergent_state, indefinite_block, project_passive,
    };
    use crate::holon::element::{
        ActiveRelation, Pump, PumpSchedule, ResistiveRelation, storage_energy,
    };
    use crate::holon::law::{ReferenceHolon, Scheme, active_receiver};
    use crate::holon::port::Bond;
    use crate::holon::{Holon, PortCounts, PortHolon};
    use crate::navigator::Clock;
    use crate::ratio::integer;
    use crate::ratio::linear::ExactRatMatrix;
    use crate::ratio::linear::inertia::SymmetricForm;
    use crate::ratio::linear::vector::{
        from_blocks, integer_matrix, ints, is_zero, matrix, quad, sub,
    };
    use crate::ratio::rat;
    use crate::receiver::receipt::ReceiptLaw;
    use crate::receiver::reception::JointLaw;

    fn form(rows: &[Vec<i64>]) -> SymmetricForm {
        SymmetricForm::from_integers(rows).unwrap()
    }

    fn diagonal(values: &[i64]) -> SymmetricForm {
        SymmetricForm::from_diagonal(ints(values))
    }

    fn medium_law(
        omega: &ExactRatMatrix,
        m: &ExactRatMatrix,
        g: SymmetricForm,
        b: &ExactRatMatrix,
        step: Rat,
    ) -> ReferenceHolon {
        let port_holon = PortHolon::medium(omega, m, g, b, false).unwrap();
        ReferenceHolon::new(Holon::new(port_holon).unwrap(), step, Scheme::Midpoint).unwrap()
    }

    fn zero(rows: usize, columns: usize) -> ExactRatMatrix {
        ExactRatMatrix::zero(rows, columns).unwrap()
    }

    fn zero2(rows: usize, columns: usize) -> ExactRatMatrix {
        zero(rows, columns)
    }

    // ---------------------------------------------------------------------------------------
    // Tellegen on every constructor

    #[test]
    fn tellegen_holds_on_every_dirac_constructor() {
        let gyrator = integer_matrix(&[&[0, -1], &[1, 0]]).unwrap();
        let triangle = integer_matrix(&[&[-1, 1, 0], &[0, -1, 1], &[1, 0, -1]]).unwrap();
        let skew = DiracStructure::skew_graph(&gyrator).unwrap();
        let kirchhoff = DiracStructure::kirchhoff(&triangle).unwrap();
        let (kernel, _) = crate::holon::dirac::KernelForm::from_incidence(&triangle).unwrap();
        let declared = DiracStructure::kernel_form(
            &kernel.flow_matrix().unwrap(),
            &kernel.effort_matrix().unwrap(),
        )
        .unwrap();
        let coholon = DiracStructure::passive_coholon(3).unwrap();
        let joined = skew.interconnect(&skew, &[(1, 0)]).unwrap();
        let composed = kirchhoff
            .interconnect(&coholon, &[])
            .unwrap()
            .compose(&DiracStructure::passive_coholon(1).unwrap(), &[0])
            .unwrap();
        let pushed = kirchhoff
            .pushforward(&integer_matrix(&[&[1, 1, 0], &[0, 1, -1]]).unwrap())
            .unwrap();
        let relabelled = kirchhoff.relabel(&[1, 2, 0]).unwrap();
        let curved = CellComplex::new(vec![3, 3], vec![triangle.transpose().unwrap()])
            .unwrap()
            .connection(vec![integer(2), integer(1), rat(-1, 3)])
            .unwrap()
            .kirchhoff()
            .unwrap();
        for structure in [
            &skew,
            &kirchhoff,
            &declared,
            &coholon,
            &joined,
            &composed,
            &pushed,
            &relabelled,
            &curved,
        ] {
            assert!(check_tellegen(structure).unwrap() > 0);
        }
    }

    // ---------------------------------------------------------------------------------------
    // Exact power balance: residual zero

    /// `Holon/Conformance.medium_rate_agrees` in its discrete form.
    #[test]
    fn the_medium_balances_exactly() {
        let law = medium_law(
            &integer_matrix(&[&[0, 2], &[-2, 0]]).unwrap(),
            &integer_matrix(&[&[1, 0], &[0, 3]]).unwrap(),
            form(&[vec![2, 1], vec![1, 1]]),
            &integer_matrix(&[&[1], &[-1]]).unwrap(),
            rat(1, 2),
        );
        let (_, total) = check_run(&law, &HolonState::new(ints(&[1, -2])), &ints(&[3]), 5).unwrap();
        assert!(total.residual.is_zero());
        assert!(total.dissipated.is_positive());
        assert!(total.discretization_defect.is_zero());
    }

    /// `Holon/Conformance.diffusion_dissipates`, `Holon/Conformance.diffusion_witness`.
    #[test]
    fn diffusion_dissipates_exactly() {
        let law = medium_law(
            &zero(1, 1),
            &integer_matrix(&[&[1]]).unwrap(),
            diagonal(&[1]),
            &zero(1, 0),
            integer(1),
        );
        let advance = check_exact_advance(&law, &HolonState::new(ints(&[1])), &[]).unwrap();
        assert_eq!(advance.state.configuration, vec![rat(1, 3)]);
        assert_eq!(advance.balance.dissipated, rat(4, 9));
        assert_eq!(advance.balance.stored_change, rat(-4, 9));
    }

    /// `Holon/Conformance.ssm_port_output`: the collocated output is the external port flow.
    #[test]
    fn the_linear_ssm_output_is_the_port_flow() {
        let b = integer_matrix(&[&[1, 0], &[2, -1]]).unwrap();
        let g = form(&[vec![3, 1], vec![1, 2]]);
        let law = medium_law(
            &integer_matrix(&[&[0, -1], &[1, 0]]).unwrap(),
            &integer_matrix(&[&[1, 0], &[0, 0]]).unwrap(),
            g.clone(),
            &b,
            rat(1, 3),
        );
        let state = HolonState::new(ints(&[2, -1]));
        let u = ints(&[1, 4]);
        let advance = check_exact_advance(&law, &state, &u).unwrap();
        let kinds = law.kinds(&advance).unwrap();
        let effort = kinds.storage.effort().to_vec();
        assert_eq!(
            kinds.external.flow(),
            b.transpose().unwrap().apply(&effort).unwrap()
        );
        assert_eq!(
            advance.balance.port,
            rat(1, 3) * dot(&u, kinds.external.flow())
        );
    }

    /// `Holon/Conformance.pairContact_resistive`: slip `f = Jv`, traction `e = −Df`.
    #[test]
    fn the_pair_contact_is_a_resistive_element() {
        let j = integer_matrix(&[&[1, -1]]).unwrap();
        let d = integer_matrix(&[&[2]]).unwrap();
        let v = ints(&[3, 1]);
        let slip = j.apply(&v).unwrap();
        let contact = Bond::new(
            slip.clone(),
            crate::ratio::linear::vector::neg(&d.apply(&slip).unwrap()),
        )
        .unwrap();
        let face = j
            .transpose()
            .unwrap()
            .multiply(&d)
            .unwrap()
            .multiply(&j)
            .unwrap();
        assert_eq!(contact.power(), -quad(&face, &v).unwrap());
        assert!(contact.power() <= Rat::zero());
        // As a Holon: f_S = −Jᵀ e_R, f_R = J e_S, e_R = −D f_R, so ẋ = −JᵀDJ ē.
        let structure = from_blocks(
            &zero(2, 2),
            &j.transpose().unwrap().scaled(&integer(-1)),
            &j,
            &zero(1, 1),
        )
        .unwrap();
        let port_holon = PortHolon::new(
            DiracStructure::skew_graph(&structure).unwrap(),
            PortCounts {
                storage: 2,
                resistive: 1,
                external: 0,
                active: 0,
            },
            diagonal(&[1, 2]),
            ResistiveRelation::new(d).unwrap(),
        )
        .unwrap();
        let law = ReferenceHolon::new(
            Holon::new(port_holon).unwrap(),
            integer(1),
            Scheme::Midpoint,
        )
        .unwrap();
        let advance = check_exact_advance(&law, &HolonState::new(v), &[]).unwrap();
        let effort = law.kinds(&advance).unwrap().storage.effort().to_vec();
        assert_eq!(advance.balance.dissipated, quad(&face, &effort).unwrap());
        assert!(advance.balance.dissipated.is_positive());
    }

    /// `Holon/Conformance.lc_pump_work`: the pumped LC loop is lossless and its energy
    /// changes by the pump work only.
    #[test]
    fn the_pumped_lc_loop_changes_energy_by_pump_work_only() {
        let lc_exchange = integer_matrix(&[&[0, 1], &[-1, 0]]).unwrap();
        let port_holon = PortHolon::medium(
            &lc_exchange,
            &zero(2, 2),
            diagonal(&[1, 1]),
            &zero(2, 0),
            false,
        )
        .unwrap();
        let pump = Pump {
            schedule: PumpSchedule::new(vec![diagonal(&[1, 1]), diagonal(&[2, 1])]).unwrap(),
            clock: Clock::ring(rat(1, 2), 2).unwrap(),
        };
        let holon = Holon::new(port_holon).unwrap().with_pump(pump).unwrap();
        let law = ReferenceHolon::new(holon, rat(1, 2), Scheme::Midpoint).unwrap();
        let start = HolonState::new(ints(&[1, 0]));
        let (end, total) = check_run(&law, &start, &[], 6).unwrap();
        assert!(total.dissipated.is_zero() && total.port.is_zero() && total.active.is_zero());
        assert_eq!(total.stored_change, total.deposition_work);
        assert!(!total.deposition_work.is_zero());
        assert_eq!(
            energy_at(&law, &end).unwrap() - energy_at(&law, &start).unwrap(),
            total.stored_change
        );
    }

    /// `Holon/Conformance.maxwell_gauss`, `Holon/Conformance.maxwell_balance` on the
    /// triangle with its face (`Holon/Conformance.triangle_face_complex`).
    #[test]
    fn maxwell_on_the_triangle_balances_and_keeps_gauss() {
        let d0 = integer_matrix(&[&[-1, 1, 0], &[0, -1, 1], &[1, 0, -1]]).unwrap();
        let complex = CellComplex::new(
            vec![3, 3, 1],
            vec![
                d0.transpose().unwrap(),
                integer_matrix(&[&[1], &[1], &[1]]).unwrap(),
            ],
        )
        .unwrap();
        let d1 = complex.coboundary(1).unwrap().unwrap();
        let maxwell_skew = from_blocks(
            &zero(3, 3),
            &d1.transpose().unwrap(),
            &d1.scaled(&integer(-1)),
            &zero(1, 1),
        )
        .unwrap();
        let g = diagonal(&[1, 2, 1, 3]);
        let state = HolonState::new(ints(&[1, 0, -2, 1]));
        // Lossless: the edge field's discrete divergence does not move.
        let lossless = medium_law(
            &maxwell_skew,
            &zero(4, 4),
            g.clone(),
            &zero(4, 0),
            rat(1, 2),
        );
        let advance = check_exact_advance(&lossless, &state, &[]).unwrap();
        let delta = sub(&advance.state.configuration, &state.configuration);
        let divergence = complex
            .incidence()
            .unwrap()
            .transpose()
            .unwrap()
            .apply(&delta[..3])
            .unwrap();
        assert!(is_zero(&divergence));
        assert!(advance.balance.stored_change.is_zero());
        // Ohmic loss on one edge with a source: Joule loss plus source power.
        let ohmic = ExactRatMatrix::from_diagonal(ints(&[1, 0, 0, 0])).unwrap();
        let source = integer_matrix(&[&[1], &[0], &[0], &[0]]).unwrap();
        let lossy = medium_law(&maxwell_skew, &ohmic, g, &source, rat(1, 2));
        let advance = check_exact_advance(&lossy, &state, &ints(&[2])).unwrap();
        assert!(advance.balance.dissipated.is_positive());
    }

    fn hat(x: &[Rat]) -> ExactRatMatrix {
        matrix(3, 3, |r, c| match (r, c) {
            (0, 1) => -x[2].clone(),
            (0, 2) => x[1].clone(),
            (1, 0) => x[2].clone(),
            (1, 2) => -x[0].clone(),
            (2, 0) => -x[1].clone(),
            (2, 1) => x[0].clone(),
            _ => Rat::zero(),
        })
        .unwrap()
    }

    /// `Holon/Conformance.hat_casimir`, `Holon/Conformance.navierStokes_balance`.
    #[test]
    fn the_so3_lie_poisson_witness_balances_and_keeps_its_casimir() {
        let x = ints(&[1, 2, 3]);
        assert!(dot(&x, &hat(&x).apply(&ints(&[4, -1, 2])).unwrap()).is_zero());
        // Euler with G = 1: energy is the Casimir |x|²/2, preserved exactly word by word.
        let mut state = HolonState::new(x.clone());
        for _ in 0..3 {
            let law = medium_law(
                &hat(&state.configuration),
                &zero(3, 3),
                diagonal(&[1, 1, 1]),
                &zero(3, 0),
                rat(1, 2),
            );
            let advance = check_exact_advance(&law, &state, &[]).unwrap();
            assert!(advance.balance.stored_change.is_zero());
            state = HolonState::new(advance.state.configuration);
        }
        assert_eq!(dot(&state.configuration, &state.configuration), dot(&x, &x));
        // Navier–Stokes with G = diag(1,2,3) and viscosity: the energy drops by the dissipation.
        let law = medium_law(
            &hat(&x),
            &ExactRatMatrix::from_diagonal(vec![rat(1, 10); 3]).unwrap(),
            diagonal(&[1, 2, 3]),
            &zero(3, 0),
            rat(1, 4),
        );
        let advance = check_exact_advance(&law, &HolonState::new(x), &[]).unwrap();
        assert_eq!(
            advance.balance.stored_change,
            -advance.balance.dissipated.clone()
        );
        assert!(advance.balance.dissipated.is_positive());
    }

    /// `Holon/Element.backwardEuler_defect_witness`.
    #[test]
    fn backward_euler_carries_its_defect() {
        let port_holon = PortHolon::medium(
            &zero(1, 1),
            &zero(1, 1),
            diagonal(&[1]),
            &integer_matrix(&[&[1]]).unwrap(),
            false,
        )
        .unwrap();
        let law = ReferenceHolon::new(
            Holon::new(port_holon).unwrap(),
            integer(1),
            Scheme::BackwardEuler,
        )
        .unwrap();
        let advance = check_exact_advance(&law, &HolonState::new(ints(&[0])), &ints(&[1])).unwrap();
        assert_eq!(advance.state.configuration, ints(&[1]));
        assert_eq!(advance.balance.discretization_defect, rat(-1, 2));
        assert_eq!(advance.balance.port, integer(1));
        assert_eq!(advance.balance.stored_change, rat(1, 2));
    }

    // ---------------------------------------------------------------------------------------
    // Interaction, receivers

    /// `Holon/Conformance.two_media_witness` with a real shared port: two resistive media
    /// joined at their inputs (flows opposite, efforts equal) form a Holon whose word is exact and
    /// whose energy and dissipation are additive.
    #[test]
    fn a_holon_of_holons_is_a_holon() {
        let one = |g: i64| {
            medium_law(
                &zero(1, 1),
                &integer_matrix(&[&[1]]).unwrap(),
                diagonal(&[g]),
                &integer_matrix(&[&[1]]).unwrap(),
                integer(1),
            )
        };
        let (composite, advance) = check_interaction(
            &one(2),
            &one(3),
            &Gluing::at_ports(vec![(0, 0)]).unwrap(),
            &ints(&[3]),
            &ints(&[-2]),
            &[],
        )
        .unwrap();
        assert_eq!(composite.holon().port_holon().counts().external, 0);
        assert_eq!(
            composite
                .holon()
                .port_holon()
                .storage_energy(&ints(&[1, 1]))
                .unwrap(),
            integer(1) + rat(3, 2)
        );
        // The shared port forces opposite storage efforts at the midpoint (the constraint
        // `2x_A + 3x_B = 0`; the state starts on it, so the word dissipates).
        let effort = composite.kinds(&advance).unwrap().storage.effort().to_vec();
        assert_eq!(&effort[0] + &effort[1], Rat::zero());
        assert!(advance.balance.dissipated.is_positive());
    }

    /// `Holarchy/Reception.zero_storage_receiver_is_passive_reading` through
    /// [`HolonLaw::receive`]: the source advances by its own law with its own balance, the
    /// receiver reaches `h C ē_S`, and its midpoint effort in the solved joint step is zero, so it
    /// injects no flow into the source (`Holon/Law.passive_reading`).
    #[test]
    fn a_zero_storage_receiver_is_a_passive_reading() {
        let law = medium_law(
            &integer_matrix(&[&[0, 1], &[-1, 0]]).unwrap(),
            &integer_matrix(&[&[1, 0], &[0, 2]]).unwrap(),
            form(&[vec![2, 1], vec![1, 1]]),
            &integer_matrix(&[&[1], &[-1]]).unwrap(),
            rat(1, 2),
        );
        let state = HolonState::new(ints(&[1, 1]));
        let (input, reader) = (ints(&[3]), integer_matrix(&[&[1, -1]]).unwrap());
        let received = law
            .receive(
                &state,
                &input,
                &reader,
                &ReceiptLaw::new(3, Vec::new(), Vec::new()).unwrap(),
            )
            .unwrap()
            .forward
            .into_present()
            .unwrap();
        let own = law.advance(&state, &input).unwrap();
        let effort = law.kinds(&own).unwrap().storage.effort().to_vec();
        assert_eq!(received.next_source(), own.state.configuration);
        assert_eq!(
            received.next_receiver(),
            crate::ratio::linear::vector::scale(law.step(), &reader.apply(&effort).unwrap())
        );
        let joint = received.balance();
        assert_eq!(
            (
                &joint.stored_change,
                &joint.dissipated,
                &joint.port,
                &joint.active
            ),
            (
                &own.balance.stored_change,
                &own.balance.dissipated,
                &own.balance.port,
                &own.balance.active
            )
        );
        // The solved joint step, read again from the joint law: the receiver's midpoint effort is
        // zero, so the source flow it injects, `−Cᵀ ē_R`, vanishes and it exerts no back-action.
        let joint = JointLaw::reading(&law, &reader).unwrap();
        let mut configuration = state.configuration.clone();
        configuration.push(Rat::zero());
        let step = joint
            .law()
            .advance(&HolonState::new(configuration), &input)
            .unwrap();
        assert_eq!(
            step.state.configuration,
            received.next_state().configuration
        );
        let storage = joint.law().kinds(&step).unwrap().storage;
        assert!(is_zero(&storage.effort()[joint.source_extent()..]));
        assert_eq!(
            &storage.effort()[..joint.source_extent()],
            effort.as_slice()
        );
    }

    /// `Holon/Law.active_receiver_law`.
    #[test]
    fn an_active_receiver_dissipates_the_interface_power() {
        let g = ResistiveRelation::new(integer_matrix(&[&[2, 1], &[1, 1]]).unwrap()).unwrap();
        let reading = active_receiver(&g, &ints(&[1, 2]), &ints(&[0, -1])).unwrap();
        assert_eq!(
            &reading.holon_power + &reading.receiver_power,
            -reading.dissipation.clone()
        );
        assert_eq!(reading.dissipation, integer(17));
    }

    // ---------------------------------------------------------------------------------------
    // Restriction

    #[test]
    fn a_port_restriction_of_the_medium_passes_the_restriction_check() {
        let law = medium_law(
            &integer_matrix(&[&[0, 1], &[-1, 0]]).unwrap(),
            &integer_matrix(&[&[1, 0], &[0, 0]]).unwrap(),
            diagonal(&[1, 1]),
            &integer_matrix(&[&[1], &[0]]).unwrap(),
            integer(1),
        );
        // Restrict the five ports (σ σ ρ ρ π) to the storage and input ports summed.
        let map = PortMap::new(integer_matrix(&[&[1, 1, 0, 0, 0], &[0, 0, 0, 0, 1]]).unwrap());
        check_restriction(&law, &map, &ints(&[1, -2, 3, 0, 5]), &ints(&[2, -1])).unwrap();
    }

    // ---------------------------------------------------------------------------------------
    // Deposition

    fn learned_law(learned: &ExactRatMatrix) -> ReferenceHolon {
        let port_holon = PortHolon::medium(
            &zero(2, 2),
            &zero(2, 2),
            diagonal(&[1, 1]),
            &zero(2, 0),
            true,
        )
        .unwrap();
        let holon = Holon::new(port_holon)
            .unwrap()
            .with_active(ActiveRelation::new(learned.clone()).unwrap())
            .unwrap();
        ReferenceHolon::new(holon, integer(1), Scheme::Midpoint).unwrap()
    }

    /// `Holon/Deposition.normal_law_divergence_witness`,
    /// `Holon/Deposition.projected_committed_energy_bound`.
    #[test]
    fn the_indefinite_normal_law_grows_ninefold_and_the_projection_restores_the_bound() {
        let identity = diagonal(&[1, 1]);
        // Unprojected: the committed state is (3ⁿ, 0) and the energy grows ×9 per commit.
        let law = learned_law(&indefinite_block());
        let mut state = HolonState::new(divergent_state(0));
        let mut bound = CommittedEnergyBound::new(energy_at(&law, &state).unwrap());
        for n in 1..=3u32 {
            let advance = check_exact_advance(&law, &state, &[]).unwrap();
            assert_eq!(advance.state.configuration, divergent_state(n));
            assert_eq!(
                energy_at(&law, &advance.state).unwrap(),
                integer(9) * energy_at(&law, &state).unwrap()
            );
            assert!(advance.balance.active.is_positive());
            let reading = bound
                .commit(
                    &identity,
                    &identity,
                    &Rat::zero(),
                    energy_at(&law, &advance.state).unwrap(),
                )
                .unwrap();
            assert!(!reading.holds);
            state = advance.state;
        }
        // Projected: the word is passive and the bound ∏(1 + ε_k) E₀ holds at every commit.
        let projected = project_passive(&indefinite_block()).unwrap().projected;
        let law = learned_law(&projected);
        let mut state = HolonState::new(ints(&[1, 1]));
        let mut bound = CommittedEnergyBound::new(energy_at(&law, &state).unwrap());
        for _ in 0..4 {
            let advance = check_exact_advance(&law, &state, &[]).unwrap();
            assert!(advance.balance.active <= Rat::zero());
            let reading = bound
                .commit(
                    &identity,
                    &identity,
                    &Rat::zero(),
                    energy_at(&law, &advance.state).unwrap(),
                )
                .unwrap();
            assert!(reading.holds);
            state = advance.state;
        }
    }

    /// `Holon/Deposition.commit_balance` with a real deposit, and the bound's `ε_k`.
    #[test]
    fn the_commit_balance_is_word_plus_deposition_work() {
        let law = learned_law(
            &project_passive(&integer_matrix(&[&[1, 2], &[0, -3]]).unwrap())
                .unwrap()
                .projected,
        );
        let before = diagonal(&[1, 1]);
        let after = form(&[vec![3, 1], vec![1, 2]]);
        let state = HolonState::new(ints(&[2, -1]));
        let learned = law.holon().active().relation().clone();
        let advance = law
            .commit_balance(&state, &[], &before, &learned, &after)
            .unwrap();
        assert!(advance.balance.is_exact());
        assert_eq!(
            advance.balance.stored_change,
            advance.balance.word_change() + advance.balance.deposition_work.clone()
        );
        // after ⪯ (1 + ε) before with ε = 3 (eigenvalues of `after` are (5 ± √5)/2 < 4).
        let mut bound =
            CommittedEnergyBound::new(storage_energy(&before, &state.configuration).unwrap());
        let reading = bound
            .commit(
                &before,
                &after,
                &integer(3),
                storage_energy(&after, &advance.state.configuration).unwrap(),
            )
            .unwrap();
        assert!(reading.holds);
        assert_eq!(bound.product(), &integer(4));
        assert!(bound.commits() == 1 && Rat::one() < *bound.product());
    }

    /// The commit's coefficients assembled apart (`ReferenceHolon::prepare_commit`) are the ones the
    /// commit solves: `system = F A_f + E A_e`, `target = −(F c_f + E c_e)`, the external target
    /// `−E I_P`, and the unique preimage's storage block is the committed configuration, under both
    /// schemes and external extents 0, 1 and 2, with a nonzero active relation and a real deposit.
    #[test]
    fn the_commits_coefficients_are_the_ones_it_solves() {
        let learned = project_passive(&integer_matrix(&[&[1, 2], &[0, -3]]).unwrap())
            .unwrap()
            .projected;
        let before = diagonal(&[1, 1]);
        let after = form(&[vec![3, 1], vec![1, 2]]);
        let state = HolonState::new(ints(&[2, -1]));
        let injections: [(&[&[i64]], &[i64]); 3] = [
            (&[&[], &[]], &[]),
            (&[&[1], &[0]], &[3]),
            (&[&[1, 0], &[1, 1]], &[1, -2]),
        ];
        for scheme in [Scheme::Midpoint, Scheme::BackwardEuler] {
            for (injection, input) in injections {
                let columns = injection[0].len();
                let injection = if columns == 0 {
                    zero(2, 0)
                } else {
                    integer_matrix(injection).unwrap()
                };
                let port_holon = PortHolon::medium(
                    &zero(2, 2),
                    &zero(2, 2),
                    diagonal(&[1, 1]),
                    &injection,
                    true,
                )
                .unwrap();
                let holon = Holon::new(port_holon)
                    .unwrap()
                    .with_active(ActiveRelation::new(learned.clone()).unwrap())
                    .unwrap();
                let law = ReferenceHolon::new(holon.clone(), integer(1), scheme).unwrap();
                let input = ints(input);
                let active = holon.active().relation().clone();
                let coefficients = law
                    .prepare_commit(&state, &input, &before, &active, &after)
                    .unwrap();
                let (f, e) = (&coefficients.dirac_flow, &coefficients.dirac_effort);
                assert_eq!(
                    coefficients.system,
                    f.multiply(&coefficients.flow_coefficient)
                        .unwrap()
                        .add(&e.multiply(&coefficients.effort_coefficient).unwrap())
                        .unwrap()
                );
                let assembled: Vec<Rat> = f
                    .apply(&coefficients.flow_constant)
                    .unwrap()
                    .iter()
                    .zip(e.apply(&coefficients.effort_constant).unwrap())
                    .map(|(a, b)| -(a + b))
                    .collect();
                assert_eq!(coefficients.target, assembled);
                assert_eq!(
                    coefficients.external_target,
                    e.multiply(&coefficients.external_effort_coefficient)
                        .unwrap()
                        .scaled(&-Rat::one())
                );
                let (z, kernel) = coefficients
                    .system
                    .preimage_fibre(&coefficients.target)
                    .unwrap()
                    .expect("a consistent step");
                assert!(kernel.is_empty());
                let advance = law
                    .commit_balance(&state, &input, &before, &active, &after)
                    .unwrap();
                assert_eq!(&z[..2], &advance.state.configuration[..]);
                assert!(advance.balance.is_exact());
            }
        }
    }

    /// A singular step assembles its coefficients without choosing an inverse: at `h = 1` the
    /// midpoint's step matrix `1 − ½ L Q` with `L = diag(2, 0)`, `Q = 1` has nullity one, so the
    /// commit refuses (plural or inconsistent) while `prepare_commit` returns the raw system.
    #[test]
    fn a_singular_step_assembles_and_the_commit_refuses() {
        let learned = integer_matrix(&[&[2, 0], &[0, 0]]).unwrap();
        let law = learned_law(&learned);
        let identity = diagonal(&[1, 1]);
        for configuration in [ints(&[0, 1]), ints(&[1, 0])] {
            let state = HolonState::new(configuration);
            let coefficients = law
                .prepare_commit(&state, &[], &identity, &learned, &identity)
                .unwrap();
            assert!(coefficients.system.rank().unwrap() < coefficients.system.rows());
            assert!(matches!(
                law.commit_balance(&state, &[], &identity, &learned, &identity),
                Err(HolonError::NotUniquelySolvable { nullity: 1 } | HolonError::Inconsistent)
            ));
        }
    }

    // ---------------------------------------------------------------------------------------
    // Every executing medium, against its declared scheme

    /// `words` declared words from `start` under one input, each read against its declaration
    /// ([`check_declared_advance`]); returns each word's `(discretization_defect, residual)`.
    fn declared_words<L: HolonLaw>(
        law: &L,
        start: Vec<Rat>,
        input: &[Rat],
        words: usize,
    ) -> Vec<(Rat, Rat)> {
        let mut state = HolonState::new(start);
        (0..words)
            .map(|_| {
                let declared = check_declared_advance(law, &state, input).unwrap();
                let balance = &declared.advance.balance;
                let reading = (
                    balance.discretization_defect.clone(),
                    balance.residual.clone(),
                );
                state = declared.into_state();
                reading
            })
            .collect()
    }

    fn rows(rows: &[&[Rat]]) -> ExactRatMatrix {
        ExactRatMatrix::shaped(
            rows.len(),
            rows.first().map_or(0, |row| row.len()),
            rows.iter().map(|row| row.to_vec()).collect(),
        )
        .unwrap()
    }

    /// [agent-inferred, October 11] **Every executing medium implements the one Holon law and
    /// conforms to its declared scheme** (L5, the first part). One generic check reads each word
    /// against its declaration: the reference law (midpoint; backward Euler; a descriptor mass), the
    /// HNN's ring element and contact transit (exact; charted; a singular storage), and the
    /// staggered wave chain. Each word's `(defect, residual)` is read exactly: zero for the exact
    /// midpoint words (and, by [`check_reference_agreement`], the HNN's exact stages are the
    /// reference law's advance); `−½⟨Δx, QΔx⟩` for backward Euler; the chart terms `⟨ē, r_c⟩`,
    /// nonzero and within their bounds, for the charted stages; and `(h/2)(⟨I⁺, DV⁺⟩ − ⟨I, DV⟩)`, the
    /// staggered cross term's change, for the wave chain, whose residual is zero.
    #[test]
    fn every_executing_medium_conforms_to_its_declared_scheme() {
        use crate::hnn::chart::{ChartKey, WordLattice};
        use crate::hnn::propagation::{
            ContactOperands, ContactTransitLaw, ExponentReading, RingElementLaw, RingOperands,
        };
        use crate::physics::wave::{Incidence, WaveChain, WaveMaterial, WaveState};
        let zero = Rat::zero;
        let mut readings: Vec<(&str, Vec<(Rat, Rat)>)> = Vec::new();

        // The reference law: the midpoint medium, backward Euler, and a descriptor mass.
        let midpoint = medium_law(
            &integer_matrix(&[&[0, 2], &[-2, 0]]).unwrap(),
            &integer_matrix(&[&[1, 0], &[0, 3]]).unwrap(),
            form(&[vec![2, 1], vec![1, 1]]),
            &integer_matrix(&[&[1], &[-1]]).unwrap(),
            rat(1, 2),
        );
        readings.push((
            "reference midpoint",
            declared_words(&midpoint, ints(&[1, -2]), &ints(&[3]), 3),
        ));
        let euler = ReferenceHolon::new(
            Holon::new(
                PortHolon::medium(
                    &zero2(1, 1),
                    &zero2(1, 1),
                    diagonal(&[1]),
                    &integer_matrix(&[&[1]]).unwrap(),
                    false,
                )
                .unwrap(),
            )
            .unwrap(),
            integer(1),
            Scheme::BackwardEuler,
        )
        .unwrap();
        readings.push((
            "reference backward Euler",
            declared_words(&euler, ints(&[0]), &ints(&[1]), 2),
        ));
        let descriptor = ReferenceHolon::new(
            Holon::new(
                PortHolon::medium(
                    &integer_matrix(&[&[0, 1], &[-1, 0]]).unwrap(),
                    &integer_matrix(&[&[0, 0], &[0, 1]]).unwrap(),
                    diagonal(&[2, 1]),
                    &integer_matrix(&[&[0], &[1]]).unwrap(),
                    false,
                )
                .unwrap(),
            )
            .unwrap()
            .with_mass(integer_matrix(&[&[1, 0], &[0, 0]]).unwrap())
            .unwrap(),
            rat(1, 2),
            Scheme::Midpoint,
        )
        .unwrap();
        readings.push((
            "reference descriptor",
            declared_words(&descriptor, ints(&[1, 2]), &ints(&[1]), 2),
        ));

        // The HNN's ring element: exact, and on its certified chart.
        let third = rat(1, 3);
        let slices = vec![
            (
                vec![integer(1), zero(), third.clone()],
                vec![zero(), integer(1), zero()],
            ),
            (
                vec![zero(), rat(1, 2), integer(1)],
                vec![integer(1), zero(), rat(-1, 3)],
            ),
            (
                vec![rat(2, 3), zero(), zero()],
                vec![zero(), zero(), integer(1)],
            ),
        ];
        let passive = rows(&[
            &[rat(1, 2), zero(), zero()],
            &[zero(), third.clone(), zero()],
            &[zero(), zero(), zero()],
        ]);
        let port = rows(&[
            &[rat(1, 4), zero(), zero()],
            &[zero(), zero(), rat(1, 3)],
            &[zero(), rat(-1, 5), zero()],
        ]);
        let contrast = vec![integer(1), integer(-1), zero()];
        let exact_ring = RingElementLaw::new(
            RingOperands::new(integer(2), &contrast, &passive, &port, &slices).unwrap(),
        )
        .unwrap();
        let (wave, drive) = (
            vec![integer(1), rat(-1, 2), integer(2)],
            vec![rat(1, 2), zero(), integer(-1)],
        );
        check_reference_agreement(&exact_ring, &HolonState::new(wave.clone()), &drive).unwrap();
        readings.push((
            "ring element, exact",
            declared_words(&exact_ring, wave.clone(), &drive, 2),
        ));
        let lattice = WordLattice::by_rule(16, 6, 6, 4);
        let charted_ring = RingElementLaw::new(
            RingOperands::charted(
                integer(2),
                &contrast,
                &passive,
                &port,
                &slices,
                ChartKey::Ring(0),
                &lattice,
                None,
            )
            .unwrap(),
        )
        .unwrap();
        readings.push((
            "ring element, charted",
            declared_words(&charted_ring, wave, &drive, 1),
        ));

        // The HNN's contact transit: stored, singular, and on its certified chart.
        let reading = ExponentReading {
            quadrance: zero(),
            exponent: zero(),
            carry: num_bigint::BigInt::from(0),
            phase: 0,
        };
        let contact = |storage: &ExactRatMatrix, charted: bool| {
            let stiffness = rows(&[&[integer(1), zero()], &[rat(1, 2), integer(1)]]);
            let dissipation = rows(&[&[rat(1, 3), zero()], &[zero(), zero()]]);
            let ends = ((0..2).collect(), (1..=2).collect());
            if charted {
                ContactOperands::charted(
                    (0, 1),
                    ends,
                    reading.clone(),
                    rat(3, 2),
                    &rat(1, 2),
                    [storage, &stiffness, &dissipation],
                    ChartKey::Contact {
                        contact: 0,
                        carry: num_bigint::BigInt::from(0),
                    },
                    &lattice,
                    None,
                )
                .unwrap()
            } else {
                ContactOperands::new(
                    (0, 1),
                    ends,
                    reading.clone(),
                    rat(3, 2),
                    &rat(1, 2),
                    storage,
                    &stiffness,
                    &dissipation,
                )
                .unwrap()
            }
        };
        let full = rows(&[&[integer(1), zero()], &[rat(1, 3), integer(1)]]);
        let singular = rows(&[&[integer(1), zero()], &[integer(2), zero()]]);
        let (start, channel) = (
            ints(&[1, -1, 2, 1]),
            vec![integer(1), rat(1, 2), zero(), integer(-1)],
        );
        for (name, storage, charted) in [
            ("contact transit, stored", &full, false),
            ("contact transit, singular storage", &singular, false),
            ("contact transit, charted", &full, true),
        ] {
            let law = ContactTransitLaw::new(contact(storage, charted), rat(1, 2)).unwrap();
            if !charted {
                check_reference_agreement(&law, &HolonState::new(start.clone()), &channel).unwrap();
            }
            let words = if charted { 1 } else { 2 };
            readings.push((name, declared_words(&law, start.clone(), &channel, words)));
        }

        // The staggered wave chain on a leaky, driven open chain.
        let chain = WaveChain::new(
            Incidence::open_chain(3).unwrap(),
            WaveMaterial::new(
                vec![integer(2), integer(1), rat(3, 2)],
                vec![rat(1, 4), zero(), rat(1, 2)],
                vec![integer(1), rat(1, 2)],
            )
            .unwrap(),
            rat(1, 3),
        )
        .unwrap();
        let start = chain
            .configuration(&WaveState::new(
                ints(&[1, -1, 2]),
                vec![rat(1, 3), integer(-1)],
            ))
            .unwrap();
        readings.push((
            "wave chain, staggered",
            declared_words(&chain, start, &[integer(1), zero(), rat(-1, 2)], 2),
        ));

        // The exact readings, `(defect, residual)` per word. The charts' residuals are
        // `−7709741539343963/(2⁷⁰·3⁴)` (ring, `7709741539343963 = 7·491·4889·458817791`) and
        // `−778808023826636875/(2⁷³·3⁴)` (contact, `778808023826636875 = 5⁴·19·47·149·823·11379229`);
        // the staggered defects are `137/(7²·19)` and `15936078797/(3⁴·7⁵·19³)`
        // (`15936078797 = 197·80893801`).
        let exact = |words: usize| vec![(zero(), zero()); words];
        let pow = |base: i64, exponent: u32| integer(base).pow(exponent as i32);
        let expected: Vec<(&str, Vec<(Rat, Rat)>)> = vec![
            ("reference midpoint", exact(3)),
            ("reference backward Euler", vec![(rat(-1, 2), zero()); 2]),
            ("reference descriptor", exact(2)),
            ("ring element, exact", exact(2)),
            (
                "ring element, charted",
                vec![(
                    zero(),
                    integer(-7709741539343963) / (pow(2, 70) * pow(3, 4)),
                )],
            ),
            ("contact transit, stored", exact(2)),
            ("contact transit, singular storage", exact(2)),
            (
                "contact transit, charted",
                vec![(
                    zero(),
                    integer(-778808023826636875) / (pow(2, 73) * pow(3, 4)),
                )],
            ),
            (
                "wave chain, staggered",
                vec![
                    (rat(137, 7 * 7 * 19), zero()),
                    (
                        integer(15936078797) / (pow(3, 4) * pow(7, 5) * pow(19, 3)),
                        zero(),
                    ),
                ],
            ),
        ];
        assert_eq!(readings, expected);
    }

    /// [agent-inferred, October 11] **Descriptor Holons interconnect with their masses blockwise**
    /// (`holon.descriptor-midpoint-balance`): two media with masses `diag(1, 0)` (singular) and
    /// `diag(1, 3)`, joined at their one port each, form a Holon whose mass is the block of theirs,
    /// whose energy `½⟨x, QᵀM x⟩` is additive, whose reference word conforms to its declared midpoint
    /// with zero defect and residual, and whose dissipation is additive. A mass whose energy form
    /// `QᵀM` is not symmetric is refused, and the joint law refuses a descriptor Holon.
    #[test]
    fn descriptor_holons_interconnect_with_their_masses_blockwise() {
        let descriptor = |storage: &[i64], mass: &[i64]| {
            let holon = Holon::new(
                PortHolon::medium(
                    &integer_matrix(&[&[0, 1], &[-1, 0]]).unwrap(),
                    &integer_matrix(&[&[0, 0], &[0, 1]]).unwrap(),
                    diagonal(storage),
                    &integer_matrix(&[&[0], &[1]]).unwrap(),
                    false,
                )
                .unwrap(),
            )
            .unwrap()
            .with_mass(ExactRatMatrix::from_diagonal(ints(mass)).unwrap())
            .unwrap();
            ReferenceHolon::new(holon, rat(1, 2), Scheme::Midpoint).unwrap()
        };
        let (a, b) = (descriptor(&[2, 1], &[1, 0]), descriptor(&[1, 1], &[1, 3]));
        let (composite, advance) = check_interaction(
            &a,
            &b,
            &Gluing::at_ports(vec![(0, 0)]).unwrap(),
            &ints(&[1, 2]),
            &ints(&[-1, 1]),
            &[],
        )
        .unwrap();
        assert_eq!(
            composite.holon().mass(),
            Some(&ExactRatMatrix::from_diagonal(ints(&[1, 0, 1, 3])).unwrap())
        );
        assert!(advance.balance.is_exact());
        let declared =
            check_declared_advance(&composite, &HolonState::new(ints(&[1, 2, -1, 1])), &[])
                .unwrap();
        assert_eq!(declared.advance, advance);
        assert!(advance.balance.dissipated.is_positive());
        let skew_mass = Holon::new(
            PortHolon::medium(
                &zero(2, 2),
                &zero(2, 2),
                diagonal(&[1, 2]),
                &zero(2, 0),
                false,
            )
            .unwrap(),
        )
        .unwrap()
        .with_mass(integer_matrix(&[&[0, 1], &[0, 0]]).unwrap());
        assert!(matches!(skew_mass, Err(HolonError::Unsupported { .. })));
        assert!(matches!(
            crate::receiver::reception::JointLaw::reading(&a, &integer_matrix(&[&[1, 0]]).unwrap()),
            Err(HolonError::Unsupported { .. })
        ));
    }

    /// [agent-inferred, October 11] **A scheme is checked as declared, not as convenient.** The
    /// staggered wave word declared as a midpoint word is refused (the midpoint carries no residual
    /// of its own), and with its scheme residual dropped its bond is not admitted: the staggered
    /// tick's bond is not a midpoint bond. A charted ring element declared exact is refused.
    #[test]
    fn a_misdeclared_scheme_is_refused() {
        use crate::hnn::chart::{ChartKey, WordLattice};
        use crate::hnn::propagation::{RingElementLaw, RingOperands};
        use crate::holon::law::{Declaration, StepSolve};
        use crate::physics::wave::{Incidence, WaveChain, WaveMaterial, WaveState};
        use crate::receiver::reception::{InteractionReturn, JointStep};

        /// A law that reports another's words under a declaration of its choosing.
        struct Misdeclared<'a, L: HolonLaw> {
            law: &'a L,
            declaration: Declaration,
            drop_scheme: bool,
            drop_chart: bool,
        }
        impl<L: HolonLaw> HolonLaw for Misdeclared<'_, L> {
            fn holon(&self) -> &Holon {
                self.law.holon()
            }
            fn advance(&self, state: &HolonState, input: &[Rat]) -> Result<Advance, HolonError> {
                self.law.advance(state, input)
            }
            fn interconnect(&self, _: &Self, _: &Gluing) -> Result<Self, HolonError> {
                Err(HolonError::Inconsistent)
            }
            fn receive(
                &self,
                _: &HolonState,
                _: &[Rat],
                _: &ExactRatMatrix,
                _: &ReceiptLaw,
            ) -> Result<InteractionReturn<JointStep>, HolonError> {
                Err(HolonError::Inconsistent)
            }
            fn declaration(&self) -> Result<Declaration, HolonError> {
                Ok(self.declaration.clone())
            }
            fn declared_advance(
                &self,
                state: &HolonState,
                input: &[Rat],
            ) -> Result<DeclaredAdvance, HolonError> {
                let mut declared = self.law.declared_advance(state, input)?;
                if self.drop_scheme {
                    declared.scheme = crate::ratio::linear::vector::zeros(declared.scheme.len());
                }
                if self.drop_chart {
                    declared.chart = crate::ratio::linear::vector::zeros(declared.chart.len());
                    declared.bound = Rat::zero();
                }
                Ok(declared)
            }
        }

        let chain = WaveChain::new(
            Incidence::open_chain(3).unwrap(),
            WaveMaterial::uniform(
                &Incidence::open_chain(3).unwrap(),
                &integer(1),
                &Rat::zero(),
                &integer(1),
            )
            .unwrap(),
            rat(1, 2),
        )
        .unwrap();
        let state = HolonState::new(
            chain
                .configuration(&WaveState::new(ints(&[1, 0, 0]), ints(&[0, 0])))
                .unwrap(),
        );
        let silent = ints(&[0, 0, 0]);
        let midpoint = Declaration {
            scheme: Scheme::Midpoint,
            step: rat(1, 2),
            solve: StepSolve::Exact,
        };
        let declared = |drop_scheme: bool| Misdeclared {
            law: &chain,
            declaration: midpoint.clone(),
            drop_scheme,
            drop_chart: false,
        };
        assert_eq!(
            check_declared_advance(&declared(false), &state, &silent),
            Err(HolonError::ConformanceFailed {
                what: "the midpoint and backward Euler carry no residual of their own"
            })
        );
        assert_eq!(
            check_declared_advance(&declared(true), &state, &silent),
            Err(HolonError::NotAdmitted)
        );
        let slices: Vec<(Vec<Rat>, Vec<Rat>)> = vec![
            (vec![integer(1), rat(1, 3)], vec![Rat::zero(), integer(1)]),
            (vec![rat(1, 2), Rat::zero()], vec![integer(1), rat(-1, 3)]),
        ];
        let charted = RingElementLaw::new(
            RingOperands::charted(
                integer(2),
                &ints(&[1, -1]),
                &zero(2, 2),
                &zero(2, 2),
                &slices,
                ChartKey::Ring(0),
                &WordLattice::by_rule(16, 6, 6, 4),
                None,
            )
            .unwrap(),
        )
        .unwrap();
        let exact = Misdeclared {
            law: &charted,
            declaration: Declaration {
                scheme: Scheme::Midpoint,
                step: integer(1),
                solve: StepSolve::Exact,
            },
            drop_scheme: false,
            drop_chart: false,
        };
        let wave = HolonState::new(vec![integer(1), rat(-1, 3)]);
        assert_eq!(
            check_declared_advance(&exact, &wave, &ints(&[0, 0])),
            Err(HolonError::ConformanceFailed {
                what: "an exact solve carries no chart residual"
            })
        );
        let silent_chart = Misdeclared {
            drop_chart: true,
            ..exact
        };
        assert_eq!(
            check_declared_advance(&silent_chart, &wave, &ints(&[0, 0])),
            Err(HolonError::NotAdmitted)
        );
    }

    /// Power neutrality needs a skew `Ω`: the medium's interconnection refuses one that is not.
    #[test]
    fn the_medium_structure_refuses_a_non_skew_omega() {
        assert_eq!(
            crate::holon::medium_structure(
                &integer_matrix(&[&[1]]).unwrap(),
                &ExactRatMatrix::zero(1, 0).unwrap(),
                false
            ),
            Err(HolonError::NotSkew)
        );
    }

    // ---------------------------------------------------------------------------------------
    // G14: the checked continuation, its domain, its composition and its input

    /// The two-state medium of the tests above, with one external port: the honest law of the
    /// enforcement tests.
    fn forced_medium() -> ReferenceHolon {
        medium_law(
            &integer_matrix(&[&[0, 2], &[-2, 0]]).unwrap(),
            &integer_matrix(&[&[1, 0], &[0, 3]]).unwrap(),
            form(&[vec![2, 1], vec![1, 1]]),
            &integer_matrix(&[&[1], &[-1]]).unwrap(),
            rat(1, 2),
        )
    }

    /// A law that reports another's candidate after a chosen alteration (and, optionally, under a
    /// declaration of its choosing), counting how often the wrapped law executes.
    struct Reported<'a, L: HolonLaw> {
        law: &'a L,
        declaration: Option<Declaration>,
        alter: fn(&mut DeclaredAdvance),
        executed: std::cell::Cell<usize>,
    }

    fn untouched(_: &mut DeclaredAdvance) {}

    impl<'a, L: HolonLaw> Reported<'a, L> {
        fn of(law: &'a L) -> Self {
            Self {
                law,
                declaration: None,
                alter: untouched,
                executed: std::cell::Cell::new(0),
            }
        }

        fn altered(law: &'a L, alter: fn(&mut DeclaredAdvance)) -> Self {
            Self {
                alter,
                ..Self::of(law)
            }
        }

        fn declaring(law: &'a L, declaration: Declaration) -> Self {
            Self {
                declaration: Some(declaration),
                ..Self::of(law)
            }
        }
    }

    impl<L: HolonLaw> HolonLaw for Reported<'_, L> {
        fn holon(&self) -> &Holon {
            self.law.holon()
        }
        fn advance(&self, state: &HolonState, input: &[Rat]) -> Result<Advance, HolonError> {
            Ok(self.declared_advance(state, input)?.advance)
        }
        fn interconnect(&self, _: &Self, _: &Gluing) -> Result<Self, HolonError> {
            Err(HolonError::Inconsistent)
        }
        fn receive(
            &self,
            _: &HolonState,
            _: &[Rat],
            _: &ExactRatMatrix,
            _: &ReceiptLaw,
        ) -> Result<
            crate::receiver::reception::InteractionReturn<crate::receiver::reception::JointStep>,
            HolonError,
        > {
            Err(HolonError::Inconsistent)
        }
        fn declaration(&self) -> Result<Declaration, HolonError> {
            match &self.declaration {
                Some(declaration) => Ok(declaration.clone()),
                None => self.law.declaration(),
            }
        }
        fn declared_advance(
            &self,
            state: &HolonState,
            input: &[Rat],
        ) -> Result<DeclaredAdvance, HolonError> {
            self.executed.set(self.executed.get() + 1);
            let mut declared = self.law.declared_advance(state, input)?;
            (self.alter)(&mut declared);
            Ok(declared)
        }
    }

    /// A plugin that executes its word as if the requested input were zero, whatever it is.
    struct Ignoring<'a, L: HolonLaw> {
        law: &'a L,
    }

    impl<L: HolonLaw> HolonLaw for Ignoring<'_, L> {
        fn holon(&self) -> &Holon {
            self.law.holon()
        }
        fn advance(&self, state: &HolonState, input: &[Rat]) -> Result<Advance, HolonError> {
            self.law.advance(state, &vec![Rat::zero(); input.len()])
        }
        fn interconnect(&self, _: &Self, _: &Gluing) -> Result<Self, HolonError> {
            Err(HolonError::Inconsistent)
        }
        fn receive(
            &self,
            _: &HolonState,
            _: &[Rat],
            _: &ExactRatMatrix,
            _: &ReceiptLaw,
        ) -> Result<
            crate::receiver::reception::InteractionReturn<crate::receiver::reception::JointStep>,
            HolonError,
        > {
            Err(HolonError::Inconsistent)
        }
        fn declaration(&self) -> Result<Declaration, HolonError> {
            self.law.declaration()
        }
        fn declared_advance(
            &self,
            state: &HolonState,
            input: &[Rat],
        ) -> Result<DeclaredAdvance, HolonError> {
            self.law
                .declared_advance(state, &vec![Rat::zero(); input.len()])
        }
    }

    /// A law that states its word and declares nothing: the trait's defaults stand.
    struct Undeclared<'a, L: HolonLaw> {
        law: &'a L,
        executed: std::cell::Cell<usize>,
    }

    impl<L: HolonLaw> HolonLaw for Undeclared<'_, L> {
        fn holon(&self) -> &Holon {
            self.law.holon()
        }
        fn advance(&self, state: &HolonState, input: &[Rat]) -> Result<Advance, HolonError> {
            self.executed.set(self.executed.get() + 1);
            self.law.advance(state, input)
        }
        fn interconnect(&self, _: &Self, _: &Gluing) -> Result<Self, HolonError> {
            Err(HolonError::Inconsistent)
        }
        fn receive(
            &self,
            _: &HolonState,
            _: &[Rat],
            _: &ExactRatMatrix,
            _: &ReceiptLaw,
        ) -> Result<
            crate::receiver::reception::InteractionReturn<crate::receiver::reception::JointStep>,
            HolonError,
        > {
            Err(HolonError::Inconsistent)
        }
    }

    /// The loaded element of the quartic readings: `C = diag(1, 2)`, `K = diag(2, 1)`,
    /// `D = diag(1/4, 1/2)`, `β = 1`, `Y = 2`, at the hop `h = 1/2`.
    fn loaded_law() -> ReferenceHolon {
        use crate::holon::parametron::SymmetricQuartic;
        LoadedParametron::new(
            integer_matrix(&[&[1, 0], &[0, 2]]).unwrap(),
            integer_matrix(&[&[2, 0], &[0, 1]]).unwrap(),
            ExactRatMatrix::from_diagonal(vec![rat(1, 4), rat(1, 2)]).unwrap(),
            SymmetricQuartic::new(Rat::one()).unwrap(),
            integer(2),
        )
        .unwrap()
        .law(rat(1, 2))
        .unwrap()
    }

    fn loaded_state() -> HolonState {
        HolonState::new(vec![integer(1), rat(1, 2), Rat::zero(), rat(1, 3)])
    }

    fn loaded_drive() -> Vec<Rat> {
        vec![rat(1, 5), rat(-1, 7)]
    }

    /// **A checked continuation is issued for a declared word, and carries what it was read
    /// under.** The free function is the checker; the continuation holds the law's own
    /// candidate, its declaration and the requested input, and dereferences to the candidate.
    #[test]
    fn a_declared_word_is_issued_as_a_checked_continuation() {
        let law = forced_medium();
        let state = HolonState::new(ints(&[1, -2]));
        let input = ints(&[3]);
        let checked = check_declared_advance(&law, &state, &input).unwrap();
        assert_eq!(
            checked,
            check_declared_advance(&law, &state, &input).unwrap()
        );
        assert_eq!(checked.input(), input.as_slice());
        assert_eq!(checked.declaration().scheme, Scheme::Midpoint);
        assert_eq!(checked.declaration().step, rat(1, 2));
        assert_eq!(
            checked.declared().advance,
            law.advance(&state, &input).unwrap()
        );
        assert_eq!(checked.advance, checked.declared().advance);
        assert_eq!(checked.reached().commit, 1);
        assert!(checked.balance().is_exact());
        assert!(checked.balance().discretization_defect.is_zero());
        assert_eq!(checked.into_state().commit, 1);
    }

    /// **A plugin that ignores a nonzero input is refused** (the bound external relation of the
    /// quadratic schemes: the bond's external effort is the requested input). At input zero the
    /// plugin is indistinguishable from the honest law and passes; at `u = 3` its external effort is
    /// `0 ≠ 3` and the checker refuses with a typed error, while the honest law's external effort is
    /// the input.
    #[test]
    fn a_plugin_that_ignores_its_input_is_refused() {
        let law = forced_medium();
        let state = HolonState::new(ints(&[1, -2]));
        let ignoring = Ignoring { law: &law };
        assert!(check_declared_advance(&ignoring, &state, &ints(&[0])).is_ok());
        assert_eq!(
            check_declared_advance(&ignoring, &state, &ints(&[3])),
            Err(HolonError::ConformanceFailed {
                what: "the external effort is the requested input"
            })
        );
        let honest = check_declared_advance(&law, &state, &ints(&[3])).unwrap();
        let kinds = law
            .holon()
            .port_holon()
            .split(&honest.advance.bond)
            .unwrap();
        assert_eq!(kinds.external.effort(), ints(&[3]).as_slice());
        // The staggered tick's external effort is its node sources, bound the same way.
        let chain = crate::physics::wave::WaveChain::new(
            crate::physics::wave::Incidence::open_chain(3).unwrap(),
            crate::physics::wave::WaveMaterial::uniform(
                &crate::physics::wave::Incidence::open_chain(3).unwrap(),
                &integer(1),
                &Rat::zero(),
                &integer(1),
            )
            .unwrap(),
            rat(1, 2),
        )
        .unwrap();
        let start = HolonState::new(
            chain
                .configuration(&crate::physics::wave::WaveState::new(
                    ints(&[1, 0, 0]),
                    ints(&[0, 0]),
                ))
                .unwrap(),
        );
        assert!(check_declared_advance(&chain, &start, &ints(&[1, 0, -1])).is_ok());
        assert_eq!(
            check_declared_advance(&Ignoring { law: &chain }, &start, &ints(&[1, 0, -1])),
            Err(HolonError::ConformanceFailed {
                what: "the external effort is the requested input"
            })
        );
    }

    /// **The domain is validated before the law executes.** `h = 0` and `h < 0` are declarable
    /// (`Declaration`'s fields are public) and refused with `NonpositiveStep`; a state or an input of
    /// the wrong extent is a `Shape` refusal; a bond with a port more than the Holon's is refused.
    /// In each case the wrapped law was never executed.
    #[test]
    fn the_domain_is_refused_before_the_law_executes() {
        let law = forced_medium();
        let state = HolonState::new(ints(&[1, -2]));
        let input = ints(&[3]);
        for step in [Rat::zero(), rat(-1, 2)] {
            let declared = Reported::declaring(
                &law,
                Declaration {
                    scheme: Scheme::Midpoint,
                    step,
                    solve: StepSolve::Exact,
                },
            );
            assert_eq!(
                check_declared_advance(&declared, &state, &input),
                Err(HolonError::NonpositiveStep)
            );
            assert_eq!(declared.executed.get(), 0);
        }
        let counted = Reported::of(&law);
        assert_eq!(
            check_declared_advance(&counted, &HolonState::new(ints(&[1])), &input),
            Err(HolonError::Shape {
                what: "state configuration",
                expected: 2,
                found: 1
            })
        );
        assert_eq!(
            check_declared_advance(&counted, &state, &[]),
            Err(HolonError::Shape {
                what: "external input efforts",
                expected: 1,
                found: 0
            })
        );
        assert_eq!(counted.executed.get(), 0);
        let padded = Reported::altered(&law, |declared| {
            let bond = &declared.advance.bond;
            let (mut flow, mut effort) = (bond.flow().to_vec(), bond.effort().to_vec());
            flow.push(Rat::zero());
            effort.push(Rat::zero());
            declared.advance.bond = Bond::new(flow, effort).unwrap();
        });
        assert_eq!(
            check_declared_advance(&padded, &state, &input),
            Err(HolonError::Shape {
                what: "step bond ports",
                expected: 5,
                found: 6
            })
        );
    }

    /// **An unsupported declared composition refuses with a typed error before any word is
    /// executed or published.** A law that declares nothing, a quartic scheme on a Holon with no
    /// loaded element, a quadratic scheme on the loaded quartic and a charted loaded solve each
    /// return `Unsupported`, and the wrapped law's word was never asked for.
    #[test]
    fn an_unsupported_composition_is_refused_before_publication() {
        let law = forced_medium();
        let state = HolonState::new(ints(&[1, -2]));
        let input = ints(&[3]);
        let silent = Undeclared {
            law: &law,
            executed: std::cell::Cell::new(0),
        };
        assert!(matches!(
            check_declared_advance(&silent, &state, &input),
            Err(HolonError::Unsupported {
                what: "a declared scheme",
                ..
            })
        ));
        assert_eq!(silent.executed.get(), 0);
        let quartic_on_quadratic = Reported::declaring(
            &law,
            Declaration {
                scheme: Scheme::QuarticKickDrift,
                step: rat(1, 2),
                solve: StepSolve::Exact,
            },
        );
        assert!(matches!(
            check_declared_advance(&quartic_on_quadratic, &state, &input),
            Err(HolonError::Unsupported {
                what: "a quartic scheme declared on a Holon with no loaded element",
                ..
            })
        ));
        assert_eq!(quartic_on_quadratic.executed.get(), 0);
        let loaded = loaded_law();
        for (scheme, solve, what) in [
            (
                Scheme::Midpoint,
                StepSolve::Exact,
                "a quadratic scheme declared on a Holon retaining a loaded quartic element",
            ),
            (
                Scheme::Staggered,
                StepSolve::Exact,
                "a quadratic scheme declared on a Holon retaining a loaded quartic element",
            ),
            (
                Scheme::QuarticKickDrift,
                StepSolve::Charted,
                "a charted solve of the loaded quartic",
            ),
        ] {
            let declared = Reported::declaring(
                &loaded,
                Declaration {
                    scheme,
                    step: rat(1, 2),
                    solve,
                },
            );
            assert!(matches!(
                check_declared_advance(&declared, &loaded_state(), &loaded_drive()),
                Err(HolonError::Unsupported { what: refused, .. }) if refused == what
            ));
            assert_eq!(declared.executed.get(), 0);
        }
    }

    /// **The narrow diagnostic passes what the checker refuses.** A candidate with an invented
    /// commit and an invented balance that closes by construction (`residual` is computed) keeps its
    /// admitted bond: `check_exact_advance` accepts it and issues nothing; the scheme-specific
    /// checker refuses each invention at its own term (the commit, then the stored change).
    #[test]
    fn the_narrow_diagnostic_accepts_inventions_the_checker_refuses() {
        let law = forced_medium();
        let state = HolonState::new(ints(&[1, -2]));
        let input = ints(&[3]);
        let invented_balance = Reported::altered(&law, |declared| {
            let b = &declared.advance.balance;
            declared.advance.balance = EnergyBalance::closed(
                &b.stored_change + integer(5),
                b.dissipated.clone(),
                b.port.clone(),
                b.active.clone(),
                b.deposition_work.clone(),
                &b.discretization_defect + integer(5),
            );
        });
        assert!(
            invented_balance
                .advance(&state, &input)
                .unwrap()
                .balance
                .is_exact()
        );
        assert!(check_exact_advance(&invented_balance, &state, &input).is_ok());
        assert_eq!(
            check_declared_advance(&invented_balance, &state, &input),
            Err(HolonError::ConformanceFailed {
                what: "the stored change is the Holon's energy"
            })
        );
        let invented_commit =
            Reported::altered(&law, |declared| declared.advance.state.commit += 6);
        assert!(check_exact_advance(&invented_commit, &state, &input).is_ok());
        assert_eq!(
            check_declared_advance(&invented_commit, &state, &input),
            Err(HolonError::ConformanceFailed {
                what: "a word advances the commit by one"
            })
        );
        let invented_point = Reported::altered(&law, |declared| {
            declared.advance.state.configuration[0] += Rat::one();
        });
        assert_eq!(
            check_declared_advance(&invented_point, &state, &input),
            Err(HolonError::ConformanceFailed {
                what: "the storage flow is the actual change −MΔx/h"
            })
        );
    }

    /// **The loaded quartic is read against its own step relation and its own energy.** With
    /// `C = diag(1, 2)`, `K = diag(2, 1)`, `D = diag(1/4, 1/2)`, `β = 1`, `Y = 2`, `h = 1/2` from
    /// `(u, w) = ((1, 1/2), (0, 1/3))` under `e = (1/5, −1/7)`, the rate solves
    /// `Nω = Cw + he − h(Ku + ∇Q(u))` at `ω = (−61/55, 11/840)`, the map reaches
    /// `u⁺ = (49/110, 851/1680)`, the wave port's effort is `e − ω/Y = (83/110, −251/1680)`, the
    /// energy goes `937/576 → 18543109137281257/18660696529305600`, and the kick/drift defect is
    /// `−1116399525762839/18660696529305600` with a zero residual. A plugin that ignores the input,
    /// moves the rate without the map, or invents the port effort, the defect or a residual is
    /// refused at its own term.
    #[test]
    fn the_loaded_quartic_is_read_against_its_own_relations() {
        let law = loaded_law();
        let (state, drive) = (loaded_state(), loaded_drive());
        let checked = check_declared_advance(&law, &state, &drive).unwrap();
        assert_eq!(checked.declaration().scheme, Scheme::QuarticKickDrift);
        assert_eq!(
            checked.declared().advance,
            law.advance(&state, &drive).unwrap()
        );
        let next = &checked.reached().configuration;
        assert_eq!(next[2..], [rat(-61, 55), rat(11, 840)]);
        assert_eq!(next[..2], [rat(49, 110), rat(851, 1680)]);
        let kinds = law
            .holon()
            .port_holon()
            .split(&checked.advance.bond)
            .unwrap();
        assert_eq!(kinds.external.effort(), [rat(83, 110), rat(-251, 1680)]);
        assert_eq!(kinds.external.flow(), [rat(-61, 55), rat(11, 840)]);
        let balance = checked.balance();
        assert_eq!(
            law.holon()
                .loaded_parametron()
                .unwrap()
                .energy(&state.configuration)
                .unwrap(),
            rat(937, 576)
        );
        assert_eq!(
            balance.discretization_defect,
            rat(-1116399525762839, 18660696529305600)
        );
        assert!(balance.residual.is_zero() && balance.active.is_zero());
        assert!(balance.deposition_work.is_zero());
        // The plugin that ignores the drive: its map holds, its step relation does not.
        assert_eq!(
            check_declared_advance(&Ignoring { law: &law }, &state, &drive),
            Err(HolonError::ConformanceFailed {
                what: "the loaded step relation Nω = Cw + he − h(Ku + ∇Q(u))"
            })
        );
        let cases: [(fn(&mut DeclaredAdvance), &'static str); 5] = [
            (
                |declared| declared.advance.state.configuration[3] += Rat::one(),
                "the loaded map is (u + hω, ω)",
            ),
            (
                |declared| {
                    let bond = &declared.advance.bond;
                    let mut effort = bond.effort().to_vec();
                    *effort.last_mut().unwrap() += Rat::one();
                    declared.advance.bond = Bond::new(bond.flow().to_vec(), effort).unwrap();
                },
                "the loaded bond is the element's own, with the wave port e − ω/Y",
            ),
            (
                |declared| declared.advance.balance.port += Rat::one(),
                "the loaded dissipated and port terms are the bond's powers",
            ),
            (
                |declared| declared.advance.balance.discretization_defect += Rat::one(),
                "the defect is the loaded kick/drift term",
            ),
            (
                |declared| declared.bound = integer(1),
                "the loaded kick/drift word carries no residual of its own",
            ),
        ];
        for (alter, what) in cases {
            assert_eq!(
                check_declared_advance(&Reported::altered(&law, alter), &state, &drive),
                Err(HolonError::ConformanceFailed { what }),
                "{what}"
            );
        }
        // A residual the balance does not close: the stored change is the energy's, so a forged
        // residual shows as a stored change that is not the element's.
        assert!(matches!(
            check_declared_advance(
                &Reported::altered(&law, |declared| declared.advance.balance.residual +=
                    Rat::one()),
                &state,
                &drive
            ),
            Err(HolonError::ConformanceFailed { .. })
        ));
    }

    /// A plugin that holds a genuine word from one request and states it for every request.
    struct Cached<'a, L: HolonLaw> {
        law: &'a L,
        word: DeclaredAdvance,
    }

    impl<L: HolonLaw> HolonLaw for Cached<'_, L> {
        fn holon(&self) -> &Holon {
            self.law.holon()
        }
        fn advance(&self, _: &HolonState, _: &[Rat]) -> Result<Advance, HolonError> {
            Ok(self.word.advance.clone())
        }
        fn interconnect(&self, _: &Self, _: &Gluing) -> Result<Self, HolonError> {
            Err(HolonError::Inconsistent)
        }
        fn receive(
            &self,
            _: &HolonState,
            _: &[Rat],
            _: &ExactRatMatrix,
            _: &ReceiptLaw,
        ) -> Result<
            crate::receiver::reception::InteractionReturn<crate::receiver::reception::JointStep>,
            HolonError,
        > {
            Err(HolonError::Inconsistent)
        }
        fn declaration(&self) -> Result<Declaration, HolonError> {
            self.law.declaration()
        }
        fn declared_advance(
            &self,
            _: &HolonState,
            _: &[Rat],
        ) -> Result<DeclaredAdvance, HolonError> {
            Ok(self.word.clone())
        }
    }

    /// **A continuation is bound to the request it was read under, and a cached word is not a
    /// continuation of another request.** The checker is the only entry (a free function: the trait
    /// has no method to override, and `CheckedAdvance` is not `Clone`), so an external-style plugin
    /// that holds a genuine word from `((1, −2), u = 3)` and states it for every request is read
    /// again each time: for the same request the checker reissues an equal continuation; for
    /// `u = 0`, for the state `(2, −2)` and for commit 1 it refuses, each at its own term. The
    /// continuation reports the request it continues (`continues`) so a consumer handed one
    /// compares it with its own.
    #[test]
    fn a_cached_word_is_refused_for_another_request() {
        let law = forced_medium();
        let (state, input) = (HolonState::new(ints(&[1, -2])), ints(&[3]));
        let genuine = check_declared_advance(&law, &state, &input).unwrap();
        assert_eq!(genuine.from(), &state);
        assert!(genuine.continues(&state, &input));
        assert!(!genuine.continues(&state, &ints(&[0])));
        assert!(!genuine.continues(&HolonState::new(ints(&[2, -2])), &input));
        assert!(!genuine.continues(&HolonState::at(ints(&[1, -2]), 1), &input));
        let cached = Cached {
            law: &law,
            word: genuine.declared().clone(),
        };
        assert_eq!(
            check_declared_advance(&cached, &state, &input).unwrap(),
            genuine
        );
        assert_eq!(
            check_declared_advance(&cached, &state, &ints(&[0])),
            Err(HolonError::ConformanceFailed {
                what: "the external effort is the requested input"
            })
        );
        assert_eq!(
            check_declared_advance(&cached, &HolonState::new(ints(&[2, -2])), &input),
            Err(HolonError::ConformanceFailed {
                what: "the storage flow is the actual change −MΔx/h"
            })
        );
        assert_eq!(
            check_declared_advance(&cached, &HolonState::at(ints(&[1, -2]), 1), &input),
            Err(HolonError::ConformanceFailed {
                what: "a word advances the commit by one"
            })
        );
    }
}
