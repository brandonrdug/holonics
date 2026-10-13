//! The native contact return consumed by the next continuing Word (Refs #73 #62).
//!
//! [agent-inferred] Source admission happens at open through SourceMoment::open_storage on the
//! producing constitution and Current. The full-tick contact return retains the reached change,
//! not the word's recorded passages. Its comparison return uses the producing executed solves.
//! Contact factors change C, K and D at the contact's held canonical state `(u, π = C w)`: the
//! rate after the deposit solves `C′ w′ = C w` (the storage-resolution record §9); the reflected
//! stationary chart is a receiver analysis, not the executed state. Ring/pump/source-map changes
//! need their own transported return and are not silently treated as contact-coordinate changes
//! here.
//!
//! [definition; agent-inferred, October 9; the medium-of-joints record §7, passed by Epime's
//! source review] **The finite-decrease landing.** The certified contact step sits 20 to 22 binary
//! orders below the material lattice's half-unit, so its applied factor change is zero and the move
//! stays in the remainder. The landing is an a posteriori admission of ONE declared candidate per
//! deposit:
//! - the native deposit law declares each reached family's first reach `k_f`, the least
//!   `k ≥ k_cert(f)` at which the owner's own split of `2^k d_{f,i} + r_i` leaves its cell at some
//!   entry (`Constitution::first_reach`), and produces the candidate `θ′` at those exponents with
//!   every other law shared (`Constitution::deposited_with_contact_spans_at`);
//! - a transient Word of the same declared passage re-reads the comparison on `θ′`: the same source,
//!   the Word's own opening (below), the same junction steps, receiver, targets and mask
//!   ([`Word::compare_contacts_landing`]);
//! - [`FiniteDecrease`] is issued only on an exact, strict improvement of that comparison:
//!   `upper(L′) < lower(L)` with `X′ ≤ X`, or the reading-identity witness with `X′ < X`
//!   ([`decide`], [`reading_identity`]; Lean `HNN/FiniteDecrease.admission_sound`).
//!
//! The claim is only this: `θ′`, in force from this Word's opening cut, reads the declared comparison
//! no worse classically and strictly better in one part. It is not a claim that the held
//! continuation, a later perception or any unseen comparison improves; those remain measured
//! outcomes. The scope is a source-opened, contact-only comparison on exact operands, opened at Rest
//! or on a received carry with nothing absorbed: a completely absorbing opening, an opening that is
//! not the Word's own, the held-variation route and charted operands refuse, typed
//! ([`LandingRefusal`]). A contact-factor candidate has the identical source injection
//! (`SourceMoment::open_storage` reads no contact factor).
//!
//! [definition; agent-inferred, October 9; the held law, `PowerForm::held`] **The opening the
//! candidate re-reads.** A constitution that changes at a cut holds momentum, `C′w′ = π`, so the only
//! realizable "`θ′` in force from this opening" re-opens the Word's own opening through `θ′`: Rest
//! stays Rest, and a received carry crosses into `θ′` at held momentum (`ReceptionCarry::crossed`,
//! `w′_a = w_a + δ_a` with `C_a(θ′) δ_a = π_a − C_a(θ′) w_a`; displacements and storage as carried;
//! arriving waves transmitted at conductances no contact factor moves), at the carry's own clock.
//! At the producing `θ` that crossing is the identity, because the resident publishes only
//! `C_θ w = π` and `held_rate` returns `w` itself when its target `π − C w` is zero (a short circuit
//! that holds for a singular `C` too; the Lean `held_crossing_at_producing` assumes `C` injective). A momentum outside `range C_a(θ′)` refuses the candidate (`HnnError::HeldMomentum`).
//! The proposal is the existing deposit, whose pullback keeps no opening dual (no `J_open` term): it
//! holds the opening rate fixed, which is the re-read's own objective at Rest, where every rate is
//! zero. At a received opening it is only a proposal for the held-crossing objective, and the exact
//! admission alone decides. Making it that objective's first variation needs the opening's
//! held-crossing term `−Σ_a ⟨C_a⁻¹ μ_(w,a), dC_a w_a⟩` in the deposit and an initial-state term in the
//! step's certificate (`FiniteContactSpans`); both are owed (#73).

use std::sync::Arc;

use num_bigint::BigInt;

use super::*;
use crate::hnn::constitution::{
    CommittedReach, Constitution, DeclaredExponents, DeclaredStepRefusal, DepositReading,
    FactorGradient, Family, LinearLocus, Locus, Reach,
};
use crate::hnn::port::{ChangeCovector, Deposit, WordReturn};
use crate::hnn::encoding::Encoded;
use crate::hnn::field::ReceiverDeclaration;
use crate::hnn::ratio::{Face, Faces, HolonRatio, RatioCovector, TargetPhases, target_phases};
use crate::hnn::retention::Diamond;
use crate::holon::deposition::strictly_better;
use crate::ratio::algebraic::ExactInterval;
use crate::receiver::reception::{Component, InteractionReturn, Requirement, ReturnPart};

/// [definition; agent-inferred, October 11; the enforcement record §7] A contact comparison owes its
/// cut, its return and its deposit.
const CONTACT_COMPARISON: Requirement = Requirement::forward_only()
    .and(ReturnPart::Pullback)
    .and(ReturnPart::Deposit);

/// The contact return owes its cut, its return and its carried pump phases.
const CONTACT_RETURN: Requirement = Requirement::forward_only()
    .and(ReturnPart::Pullback)
    .and(ReturnPart::Phases);

/// The full-tick source-bound contact cut, promoted from ContactCut's private producer checks.
/// Only a native source-opened word's actual return issues one. No public state constructor.
#[derive(Debug)]
pub struct ContactCut {
    /// The actual station execution issued before this Word's first tick, when observed.
    /// This witness persists only through its one compared cut/publication, never a next Word.
    execution: Option<StationExecutionWitness>,
    field: Field,
    producing: Constitution,
    current: Current,
    source: Arc<SourceMoment>,
    opening_support: Vec<usize>,
    operands: Operands,
    change: EndChange,
    opened_at: usize,
    next_tick: usize,
    released: Remainders,
    /// The exterior recording's own continuing point, captured from the same complete tick as
    /// `change`. Contact publication may change the adaptable contacts, never this port law.
    recording: Option<RecordingCarry>,
    recording_kind: Option<RecordingInputKind>,
    contact_feedback: Option<ContactSolveFeedback>,
    deposit: Option<Deposit>,
    /// The Word's own opening, by value ([`Word::open_exact_received`]); `None` when another opener
    /// entered the Word, whose cut no landing re-reads.
    opening: Option<WordOpening>,
    /// The comparison a landing issued this cut for ([`Word::compare_contacts_landing`]); `None` on
    /// every other route, whose cut no [`FiniteDecrease`] binds.
    landing: Option<LandingBinding>,
    /// Set by the held-variation route's binding, which the landing does not admit.
    held: bool,
}

/// What the landing's comparison bound into its cut: the receiver, the targets and mask, the
/// producing ratio and the opening, by value.
#[derive(Clone, Debug, PartialEq)]
struct LandingBinding {
    receiver: usize,
    declaration: ReceiverDeclaration,
    targets: Encoded,
    compared: Vec<bool>,
    ratio: HolonRatio,
    opening: WordOpening,
}

/// Separate material work from the opening split and from the subsequent executed balance.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ContinuationReceipt {
    pub before: Rat,
    pub committed: Rat,
    pub deposition_work: Rat,
    pub opening: Rat,
    pub opening_difference: Rat,
    /// The held canonical end before the next Word's opening split. Its momentum is `C w`,
    /// not the momentum of the rounded representative in `opened`.
    pub held: ReceptionCarry,
    /// The actual next Word's lattice opening. Its coordinate difference from `held` remains
    /// in that Word's opening remainders; a covector chart cannot replace this primal reading.
    pub opened: ReceptionCarry,
    /// The next Word's actually produced contact opening remainders `[u, w]`, before any tick.
    /// In particular `opened.w + remainder.w = held.w`; these are primal split readings.
    pub opening_contact_remainders: Vec<[Vec<Rat>; 2]>,
    pub released: Remainders,
    /// The actual applied C/K/D-factor movements, including their quadratic terms and the
    /// lattice/carry's effect. The proposal's eta times direction is not substituted here.
    pub material: Vec<ContactMaterialMove>,
    /// C_old <= (1 + epsilon) C_new, read by the existing fixed inertia search. This is the
    /// held-momentum bound, distinct from publication.storage_growth's held-rate bound.
    /// None withholds a uniform bound; actual held-state work remains explicitly charged.
    pub held_momentum_growth: Option<Rat>,
    /// With an admitted landing ([`ContactCut::continue_admitted`]): the exact
    /// `e = candidate_end − held`, both at `θ′` and at the same absolute tick. `None` otherwise.
    pub landing: Option<LandingDifference>,
}

/// [definition; agent-inferred, October 9] **Where the transient candidate ends against where the
/// held continuation starts**: `e = candidate_end.change − held.change`, every coordinate of the
/// complete [`EndChange`] (storage, arriving waves, contact and resonator states), both at the
/// admitted `θ′` and at the same absolute tick; the resonator phases are their common phases. It is
/// a reading of the gap between the re-read passage and the actual continuing motion, not a claim
/// that the continuation improves.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LandingDifference {
    pub tick: usize,
    pub difference: EndChange,
}

/// One reached contact family's actual finite reaction:
/// `dA = dF Sigma F^T + F Sigma dF^T + dF Sigma dF^T`.
/// Sigma is the producing K signature, or identity for C/D. D changes the next tick's
/// `h omega^T D omega`; it contributes no stored energy at the held cut. This identity includes
/// the square term, uses the applied coarse factor, and asserts no finite comparison decrease.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ContactMaterialMove {
    pub contact: usize,
    /// Existing channel families: Factor(0) is C, Factor(1) is K, Factor(2) is D.
    pub family: Family,
    pub factor: ExactRatMatrix,
    pub linear: ExactRatMatrix,
    pub quadratic: ExactRatMatrix,
    pub form: ExactRatMatrix,
}

impl ContactMaterialMove {
    /// Read the full finite movement against the forms actually admitted to each Word.
    pub(crate) fn between(
        producing: &Constitution,
        successor: &Constitution,
        before: &Operands,
        after: &Operands,
        contact: usize,
        family: Family,
    ) -> Result<Self, HnnError> {
        let (old_factor, new_factor, old_form, new_form, signature) = match family {
            Family::Factor(0) => (producing.contact_storage(contact),
                successor.contact_storage(contact), before.contacts()[contact].forms().0,
                after.contacts()[contact].forms().0, None),
            Family::Factor(1) => {
                let signature = producing.contact_stiffness_signature(contact);
                if signature != successor.contact_stiffness_signature(contact) {
                    return Err(HnnError::Realization { what: "the continuing contact keeps its producing stiffness signature" });
                }
                (producing.contact_stiffness(contact), successor.contact_stiffness(contact),
                    before.contacts()[contact].forms().1, after.contacts()[contact].forms().1, signature)
            },
            Family::Factor(2) => (producing.contact_dissipation(contact),
                successor.contact_dissipation(contact), before.contacts()[contact].forms().2,
                after.contacts()[contact].forms().2, None),
            _ => return Err(HnnError::Realization { what: "a finite contact movement is a C/K/D factor family" }),
        };
        let factor = new_factor.subtract(old_factor)?;
        let signed = |factor: &ExactRatMatrix| match signature {
            Some(signs) => crate::hnn::constitution::signed_columns(factor, signs),
            None => Ok(factor.clone()),
        };
        let transpose = factor.transpose()?;
        let linear = signed(&factor)?.multiply(&old_factor.transpose()?)?
            .add(&signed(old_factor)?.multiply(&transpose)?)?;
        let quadratic = signed(&factor)?.multiply(&transpose)?;
        let form = new_form.subtract(old_form)?;
        if linear.add(&quadratic)? != form {
            return Err(HnnError::Realization { what: "the full applied C/K/D contact reaction" });
        }
        Ok(Self { contact, family, factor, linear, quadratic, form })
    }
}

/// C_old <= (1 + epsilon) C_new bounds the energy at held momentum. The storage-growth
/// owner's argument order is deliberately reversed: its usual direction bounds held rate.
fn certify_held_momentum_growth(
    before: &[ExactRatMatrix],
    after: &[ExactRatMatrix],
) -> Result<Option<Rat>, HnnError> {
    crate::hnn::constitution::certify_storage_growth(after, before)
}

/// The zero-tick recorded source opening, with its canonical admitted input kept separately
/// from the actual lattice representative. Publishing `canonical` and reopening on zero
/// injection reproduces `opened` and its new opening remainders; publishing `opened` instead
/// would discard those remainders. No pressure, physical crossing or material update is issued.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecordedSourceOpeningReceipt {
    pub source: ChartedSourceOpeningReceipt,
    /// The full source-projected, fixed-injection input, including the recording exception.
    pub admitted: EndChange,
    pub canonical: ReceptionCarry,
    pub opened: ReceptionCarry,
    pub recording: RecordingCarry,
}

/// The present source operand minted only from an actual native recorded Word. This temporary
/// publication authority retains no earlier motion; after admission the resident keeps only
/// its present moment/frame. Equal Arc values supplied outside this producer confer no authority.
#[derive(Debug)]
pub(crate) struct RecordedSourceOperand {
    field: Field,
    material: Constitution,
    current: Current,
    source: Arc<SourceMoment>,
    recording: RecordingCarry,
    point: ReceptionCarry,
}

impl RecordedSourceOperand {
    pub(crate) fn admit(&self, field: &Field, material: &Constitution, current: &Current,
        recording: &RecordingCarry, point: &ReceptionCarry) -> Result<(), HnnError> {
        if field != &self.field || material != &self.material || current != &self.current
            || recording != &self.recording || point != &self.point {
            return Err(HnnError::Unadmitted {
                reason: "recorded source publication consumes its actual native producer, material, frame and recording clock",
            });
        }
        // This checks the complete source partition, incidence, actual reached lift, transport
        // mode and exact capacity reading before any present operand is published.
        self.source.capacity(field, current)?;
        self.source.open_storage(field, material, current)?;
        Ok(())
    }
    pub(crate) fn source(&self) -> &Arc<SourceMoment> { &self.source }
    pub(crate) fn current(&self) -> &Current { &self.current }
    pub(crate) fn into_present(self) -> (Arc<SourceMoment>, Current) { (self.source, self.current) }
}

impl<'c> Word<'c> {
    pub(crate) fn recorded_source_operand(&self) -> Result<RecordedSourceOperand, HnnError> {
        let (material, current, source, _) = self.native_source.as_ref().ok_or(HnnError::Unadmitted {
            reason: "a present source is minted by its actual native Word producer",
        })?;
        self.change()?;
        let recording = self.recording_carry()?;
        source.capacity(self.field, current)?;
        let point = if self.ticks() == 0 {
            // A just-opened deposited Word exposes its canonical input separately from the
            // lattice representative. Reconstruct only NEW opening splits; the recorded port
            // installs its existing actual state/remainders rather than splitting it anew.
            let mut admitted = self.change()?;
            for (g, storage) in admitted.storage.iter_mut().enumerate() {
                let remainder = if self.operands.resonators()[g].is_some() {
                    &self.carried.element_drive[g]
                } else { &self.carried.storage[g] };
                *storage = add(storage, remainder);
            }
            for (state, remainder) in admitted.states.iter_mut().zip(&self.carried.states) {
                for axis in 0..2 { state[axis] = add(&state[axis], &remainder[axis]); }
            }
            for (arrival, remainder) in admitted.arrivals.iter_mut().zip(&self.carried.arrivals) {
                for axis in 0..2 { arrival[axis] = add(&arrival[axis], &remainder[axis]); }
            }
            for (g, (state, resonance)) in admitted.resonators.iter_mut().zip(&self.resonators).enumerate() {
                if g != recording.ring() {
                    if let (Some(state), Some(resonance)) = (state, resonance) {
                        for axis in 0..2 { state[axis] = add(&state[axis], &resonance.remainders.state[axis]); }
                    }
                }
            }
            self.canonical_reception_input(&admitted)?
        } else { self.reception_end()? };
        Ok(RecordedSourceOperand { field: self.field.clone(), material: material.clone(),
            current: current.clone(), source: source.clone(), recording, point })
    }
    /// Open the existing word on the source's actual encoded moment, recording its native
    /// constitution/current/source binding. Warm charts are the existing certified operands.
    pub fn open_source(
        field: &'c Field,
        producing: &Constitution,
        current: &Current,
        source: Arc<SourceMoment>,
        charts: &mut Charts,
    ) -> Result<Self, HnnError> {
        let mut word = Self::open_charted(field, producing, current, &source, charts)?;
        let support = word.change()?.support(field);
        word.native_source = Some((producing.clone(), current.clone(), source, support));
        Ok(word)
    }

    /// Enter the exact physical field with this native producer binding, on its carried
    /// interior. The target-independent opening uses the same source chart as open_source;
    /// a later comparison uses this producing constitution/current/source identity.
    pub fn open_source_exact_received(
        field: &'c Field,
        producing: &Constitution,
        current: &Current,
        source: Arc<SourceMoment>,
        opening: &WordOpening,
    ) -> Result<(Self, SourceOpeningReceipt), HnnError> {
        let (mut word, receipt) =
            Self::open_exact_received(field, producing, current, &source, opening)?;
        // Include the carried support before an opening split can put a small coordinate wholly
        // into its remainder. Source rings are seeded separately by Diamond::opened.
        let mut support = opening.support(field);
        support.extend(word.change()?.support(field));
        support.sort_unstable();
        support.dedup();
        word.native_source = Some((producing.clone(), current.clone(), source, support));
        Ok((word, receipt))
    }

    /// Open a native contact producer on the existing recorded reception law. Its moment enters
    /// only the unoccupied source ports, as checked by `open_received_recorded`; the recording is
    /// bound before the native producer so that its exact port operands remain the producing ones.
    /// This opening admits charted/lattice Words as well as the exact verification oracle.
    #[allow(clippy::too_many_arguments)]
    pub fn open_source_received_recorded(
        field: &'c Field,
        producing: &Constitution,
        current: &Current,
        source: Arc<SourceMoment>,
        charts: &mut Charts,
        opening: &WordOpening,
        recording: RecordingOpening<'_>,
    ) -> Result<(Self, ChartedSourceOpeningReceipt), HnnError> {
        Self::open_source_received_recorded_on(field, producing, current, source,
            charts, opening, recording, None)
    }

    /// The same native opening using a staged single-cut coefficient representation. Preparing
    /// operands changes no input, source incidence, physical section, clock or carry. A failed
    /// opening publishes neither the cache nor Charts.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn open_source_received_recorded_prepared(
        field: &'c Field,
        producing: &Constitution,
        current: &Current,
        source: Arc<SourceMoment>,
        charts: &mut Charts,
        opening: &WordOpening,
        recording: RecordingOpening<'_>,
        prepared: &mut crate::hnn::propagation::PreparedOperands,
    ) -> Result<(Self, ChartedSourceOpeningReceipt), HnnError> {
        Self::open_source_received_recorded_on(field, producing, current, source,
            charts, opening, recording, Some(prepared))
    }

    #[allow(clippy::too_many_arguments)]
    fn open_source_received_recorded_on(
        field: &'c Field,
        producing: &Constitution,
        current: &Current,
        source: Arc<SourceMoment>,
        charts: &mut Charts,
        opening: &WordOpening,
        recording: RecordingOpening<'_>,
        prepared: Option<&mut crate::hnn::propagation::PreparedOperands>,
    ) -> Result<(Self, ChartedSourceOpeningReceipt), HnnError> {
        let (word, point) = Self::open_source_received_recorded_point_on(field, producing,
            current, source, charts, opening, recording, prepared)?;
        Ok((word, point.source))
    }

    /// The native source opening's canonical input and its actual zero-tick lattice point.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn open_source_received_recorded_point_prepared(
        field: &'c Field,
        producing: &Constitution,
        current: &Current,
        source: Arc<SourceMoment>,
        charts: &mut Charts,
        opening: &WordOpening,
        recording: RecordingOpening<'_>,
        prepared: &mut crate::hnn::propagation::PreparedOperands,
    ) -> Result<(Self, RecordedSourceOpeningReceipt), HnnError> {
        Self::open_source_received_recorded_point_on(field, producing, current, source,
            charts, opening, recording, Some(prepared))
    }

    #[allow(clippy::too_many_arguments)]
    fn open_source_received_recorded_point_on(
        field: &'c Field,
        producing: &Constitution,
        current: &Current,
        source: Arc<SourceMoment>,
        charts: &mut Charts,
        opening: &WordOpening,
        recording: RecordingOpening<'_>,
        prepared: Option<&mut crate::hnn::propagation::PreparedOperands>,
    ) -> Result<(Self, RecordedSourceOpeningReceipt), HnnError> {
        let mut next_charts = charts.clone();
        let mut next_prepared = prepared.as_ref().map(|prepared| (**prepared).clone());
        let mut word = Self::open_received_recorded_prepared(
            field, producing, current, &source, &mut next_charts, opening, recording,
            next_prepared.as_mut(),
        )?;
        let ring = match recording {
            RecordingOpening::Bind { ring, .. } => ring,
            RecordingOpening::Continue(carry) => carry.ring(),
        };
        let operands = &word.operands;
        let mut entered = match opening {
            WordOpening::Rest => EndChange::rest(field, operands),
            WordOpening::Received { absorption: Absorption::Complete, .. } => EndChange::rest(field, operands),
            WordOpening::Received { carry, absorption: Absorption::Nothing } => {
                let conductances: Vec<_> = operands.contacts().iter()
                    .map(|c| c.conductance().clone()).collect();
                let capacities: Vec<_> = operands.contacts().iter().map(|c| c.forms().0).collect();
                let resonators: Vec<_> = operands.resonators().iter()
                    .map(|r| r.as_ref().map(|r| r.material().forms().0)).collect();
                carry.crossed(&conductances, &capacities, &resonators)?
            }
        };
        for (g, resonator) in operands.resonators().iter().enumerate() {
            if let Some(resonator) = resonator {
                entered.resonator_phases[g] = Some(resonator.phase_at(word.opened_at.saturating_sub(1)));
            }
        }
        let form = PowerForm::read(field, producing, current)?;
        let before = form.power(&entered)? + form.resonator_power(&entered)?;
        let continuing_recording = matches!(recording, RecordingOpening::Continue(_));
        let absorbed = field.sources().iter().copied()
            .filter(|&g| !continuing_recording || g != ring)
            .map(|g| form.ring_power(g, &entered.storage[g])).sum();
        let recorded_storage = entered.storage[ring].clone();
        let mut raw = interior_of(field, entered);
        if continuing_recording {
            raw.storage[ring] = recorded_storage;
        }
        let injection = source.open_storage(field, producing, current)?;
        for (storage, injection) in raw.storage.iter_mut().zip(&injection) {
            *storage = add(storage, injection);
        }
        let imposed = field.sources().iter()
            .map(|&g| form.ring_power(g, &injection[g])).sum();
        let actual = word.change()?;
        let after = form.power(&actual)? + form.resonator_power(&actual)?;
        let raw_power = form.power(&raw)? + form.resonator_power(&raw)?;
        let mut error = end_difference(&actual, &raw)?;
        for x in error.storage.iter_mut().flatten()
            .chain(error.arrivals.iter_mut().flatten().flatten())
            .chain(error.states.iter_mut().flatten().flatten())
            .chain(error.resonators.iter_mut().flatten().flatten().flatten()) {
            *x = x.abs();
        }
        let receipt = ChartedSourceOpeningReceipt {
            source: SourceOpeningReceipt { before, after: after.clone(), absorbed, imposed },
            split: raw_power - after,
            error,
        };
        if !receipt.closes() {
            return Err(HnnError::ContinuingState {
                what: "the recorded native source imposition closes with its actual opening split",
            });
        }
        word.opened_on = Some(opening.clone());
        let mut support = opening.support(field);
        support.extend(word.change()?.support(field));
        support.sort_unstable();
        support.dedup();
        word.native_source = Some((producing.clone(), current.clone(), source, support));
        let canonical = word.canonical_reception_input(&raw)?;
        let opened = word.reception_end()?;
        let recording = word.recording_carry()?;
        *charts = next_charts;
        if let (Some(prepared), Some(next)) = (prepared, next_prepared) {
            *prepared = next;
        }
        Ok((word, RecordedSourceOpeningReceipt { source: receipt, admitted: raw,
            canonical, opened, recording }))
    }

    /// Read the canonical full input in these executed contact/resonator capacities. Its
    /// clock and conductances are this unrun Word's; the recording state is checked by its owner.
    pub(crate) fn canonical_reception_input(&self, input: &EndChange) -> Result<ReceptionCarry, HnnError> {
        if self.ticks() != 0 || self.ended {
            return Err(HnnError::Unadmitted {
                reason: "a canonical source opening belongs to its unrun full-tick Word",
            });
        }
        Ok(ReceptionCarry {
            ticks: self.opened_at,
            conductances: self.operands.contacts().iter().map(|c| c.conductance().clone()).collect(),
            momenta: self.operands.contacts().iter().zip(&input.states)
                .map(|(c, state)| c.forms().0.apply(&state[1])).collect::<Result<_, _>>()?,
            resonator_momenta: self.operands.resonators().iter().zip(&input.resonators)
                .map(|(r, state)| match (r, state) {
                    (Some(r), Some(state)) => r.material().forms().0.apply(&state[1]).map(Some),
                    _ => Ok(None),
                }).collect::<Result<_, _>>()?,
            change: input.clone(),
            contact_feedback: self.contact_solve_feedback(),
        })
    }

    /// Continue the present bound native source/current on its full admitted recorded point.
    /// The moment identifies the producer and later return; its storage is not imposed again.
    /// No station schedule, source projection, pressure or comparison is added by this opener.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn continue_source_received_recorded_prepared(
        field: &'c Field,
        producing: &Constitution,
        current: &Current,
        source: Arc<SourceMoment>,
        charts: &mut Charts,
        carry: &ReceptionCarry,
        recording: &RecordingCarry,
        prepared: &mut crate::hnn::propagation::PreparedOperands,
    ) -> Result<(Self, RecordedSourceOpeningReceipt), HnnError> {
        source.capacity(field, current)?;
        let mut next_charts = charts.clone();
        let mut next_prepared = prepared.clone();
        let (mut word, admitted) = Self::continue_recorded_reception_prepared(field, producing,
            current, &mut next_charts, carry, recording, &mut next_prepared)?;
        let form = PowerForm::read(field, producing, current)?;
        let before = form.power(&admitted)? + form.resonator_power(&admitted)?;
        let actual = word.change()?;
        let after = form.power(&actual)? + form.resonator_power(&actual)?;
        let mut error = end_difference(&actual, &admitted)?;
        for x in error.storage.iter_mut().flatten()
            .chain(error.arrivals.iter_mut().flatten().flatten())
            .chain(error.states.iter_mut().flatten().flatten())
            .chain(error.resonators.iter_mut().flatten().flatten().flatten()) {
            *x = x.abs();
        }
        let receipt = ChartedSourceOpeningReceipt {
            source: SourceOpeningReceipt { before: before.clone(), after: after.clone(),
                absorbed: Rat::zero(), imposed: Rat::zero() },
            split: before - after, error,
        };
        if !receipt.closes() {
            return Err(HnnError::ContinuingState {
                what: "the recorded pressure continuation closes only its actual opening split",
            });
        }
        let canonical = word.canonical_reception_input(&admitted)?;
        let opened = word.reception_end()?;
        let recording = word.recording_carry()?;
        let mut support = admitted.support(field);
        support.extend(actual.support(field));
        support.sort_unstable();
        support.dedup();
        // No source imposition occurred. `opened_on=None` makes the existing live column
        // opener carry the full source-storage direction rather than apply Π_int again.
        word.opened_on = None;
        word.native_source = Some((producing.clone(), current.clone(), source, support));
        *charts = next_charts;
        *prepared = next_prepared;
        Ok((word, RecordedSourceOpeningReceipt { source: receipt, admitted, canonical, opened, recording }))
    }

    pub(super) fn contact_receiving(&self, receiver: usize) -> Result<(ReceivingPhases, Faces), HnnError> {
        self.contact_receiving_on(receiver, None)
    }

    /// [`Word::contact_receiving`] on station anchors read in the live tick (`stations`, one per
    /// receiving epoch, in order; [`super::variation::gain::HeldRun::station_anchors`]), or, with none,
    /// on the Word's record. The same participation, rotation, receiving map and grain read both.
    pub(super) fn contact_receiving_on(
        &self,
        receiver: usize,
        stations: Option<&[Vec<Rat>]>,
    ) -> Result<(ReceivingPhases, Faces), HnnError> {
        let (theta, current, _, _) = self.native_source.as_ref().ok_or(HnnError::Shape {
            what: "a native reading requires its source producer", expected: 1, found: 0,
        })?;
        let declaration = self.field.receivers().get(receiver).ok_or(HnnError::Shape {
            what: "the native admitted receiver", expected: self.field.receivers().len(), found: receiver,
        })?;
        let phases = ReceivingPhases::declare(self.field, theta, current, declaration)?;
        if stations.is_some_and(|stations| stations.len() != phases.epochs().count()) {
            return Err(HnnError::Unadmitted {
                reason: "the live station anchors are one per receiving epoch",
            });
        }
        let reads: Vec<_> = phases.epochs().enumerate().map(|(station, epoch)| {
            let anchor = match stations {
                Some(stations) => stations[station].as_slice(),
                None => self.anchor(epoch, phases.ring()).ok_or(HnnError::WordEnded {
                    ticks: self.ticks(),
                })?,
            };
            phases.read(self.field, theta, current, anchor)
        }).collect::<Result<_, _>>()?;
        let faces = Faces::of_reads(&reads, phases.grain())?;
        Ok((phases, faces))
    }

    /// Read every complex receiving face, with its grain fibre, before any target/comparison.
    /// This observes the actual Word; it neither deposits nor authorizes boundary release.
    pub fn contact_faces(&self, receiver: usize) -> Result<Faces, HnnError> {
        Ok(self.contact_receiving(receiver)?.1)
    }

    /// Compare a declared observed consequence and react at every reached contact's C/K/D factors.
    /// The full Encoded consequence declares the selective target clock;
    /// `compared` projects its receiving stations, not unknown target cells/advances. No caller
    /// selects a contact, map, gradient or step. Uncompared faces remain in the returned ratio.
    /// The existing Gauss--Newton proposal selector and all native physical gates are retained;
    /// their certificate does not prove full finite comparison decrease (constitution scope).
    pub fn compare_contacts(
        self,
        receiver: usize,
        targets: &Encoded,
        compared: &[bool],
    ) -> Result<
        (HolonRatio, InteractionReturn<ContactCut, WordReturn, Deposit, Vec<Option<usize>>, Remainders>),
        HnnError,
    > {
        self.compare_contacts_read(receiver, targets, compared)
            .map(|(ratio, returned, _)| (ratio, returned))
    }

    /// [`Word::compare_contacts`], with what it read beside its return: the producer binding, the
    /// receiving phases, the target classes and phases, and the junction steps it ran. The landing
    /// re-reads the same declared comparison from these ([`Word::compare_contacts_landing`]).
    fn compare_contacts_read(
        self,
        receiver: usize,
        targets: &Encoded,
        compared: &[bool],
    ) -> Result<
        (
            HolonRatio,
            InteractionReturn<ContactCut, WordReturn, Deposit, Vec<Option<usize>>, Remainders>,
            ComparedRead,
        ),
        HnnError,
    > {
        let (theta, current, source, support) = self.native_source.as_ref().ok_or(HnnError::Shape {
            what: "a native comparison requires its source producer", expected: 1, found: 0,
        })?.clone();
        let field = self.field;
        let ticks = self.ticks();
        let (phases, faces) = self.contact_receiving(receiver)?;
        let classes: Vec<usize> = targets.classes_read().collect();
        let target_reading = target_phases(field, current.lift(), phases.ring(), targets)?;
        let ratio = HolonRatio::compare_partition(
            faces, &classes,
            &target_reading,
            compared,
        )?;
        let returned = self.return_contact(
            &ratio.covector()?, theta.receiving_map(phases.ring()).ok_or(HnnError::Shape {
                what: "the native producing receiving map", expected: 1, found: 0,
            })?,
            &current.lift()[phases.ring()], &phases,
        )?;
        let mut cut = returned.forward.into_present().ok_or(HnnError::Realization {
            what: "the actual compared contact cut",
        })?;
        let back = returned.pullback.into_present().ok_or(HnnError::Realization {
            what: "the actual compared contact adjoint",
        })?;
        let diamond = Diamond::opened(field, &phases, &support);
        let retained = |locus| matches!(locus, Locus::Channel(_)) && diamond.retains(field, locus);
        let mut steps = Vec::new();
        for contact in 0..field.contacts().len() {
            let (contact_steps, _) = crate::hnn::reference::compose_contact(
                field, &theta, &back, &diamond, &retained, current.lift(), field.step(), contact,
            )?;
            steps.extend(contact_steps);
        }
        // A completely unconstrained reading causes no material statistic or deposit clock.
        if ratio.stations().is_empty() {
            steps.clear();
        }
        let occupied = field.sources().iter().map(|&g| {
            let mut count = 0u64;
            for c in 0..field.ring(g).placements().len() {
                if source.phase_counts(g,c)?.iter().any(|n| *n != 0) {
                    count = count.checked_add(1).ok_or(HnnError::CountOverflow)?;
                }
            }
            Ok(count)
        }).collect::<Result<Vec<_>, HnnError>>()?.into_iter().max().unwrap_or(0);
        // The deposit's loci are the distinct reached loci in first-reached order, as
        // `compose_return` reads them: a contact returns one step per form (C, K and D).
        let mut reached = Vec::new();
        for step in &steps {
            let locus = step.gradient.locus();
            if !reached.contains(&locus) {
                reached.push(locus);
            }
        }
        let deposit = Deposit::new(&theta, vec![], steps, reached)
            .with_reach(Reach {
                receiver: phases.ring(), stations: ratio.stations().iter()
                    .map(|&j| (phases.first_epoch() + j) as u64).collect(),
                entries: vec![0], phases: occupied,
                loci: diamond.retained(field),
            });
        cut.deposit = Some(deposit.clone());
        let read = ComparedRead {
            current,
            source,
            phases,
            classes,
            target_phases: target_reading,
            ticks,
        };
        Ok((ratio, InteractionReturn {
            forward: Component::Present(cut), pullback: Component::Present(back),
            deposit: Component::Present(deposit), order: returned.order,
            phases: returned.phases, receipt: returned.receipt,
        }.validated(&CONTACT_COMPARISON).map_err(crate::holon::HolonError::from)?, read))
    }

    /// Capture the actual full-tick end before consuming this Word's adjoint. Both ordinary
    /// and continuing-material comparisons use this one producer/clock/phase admission.
    pub(super) fn contact_cut(&self) -> Result<ContactCut,HnnError> {
        let (producing, current, source, opening_support) = self.native_source.as_ref().ok_or(HnnError::Shape {
            what: "a contact return requires its native source producer",
            expected: 1,
            found: 0,
        })?;
        let change = self.change()?;
        if self.fields.len() != self.ticks() || self.balances.len() != self.ticks() {
            return Err(HnnError::Shape {
                what: "a contact return requires a complete tick",
                expected: self.ticks(),
                found: self.fields.len(),
            });
        }
        let next_tick = self
            .opened_at
            .checked_add(self.ticks())
            .ok_or(HnnError::CountOverflow)?;
        let recording = self.is_recorded().then(|| self.recording_carry()).transpose()?;
        if recording.as_ref().is_some_and(|carry| carry.ticks() != next_tick) {
            return Err(HnnError::Unadmitted {
                reason: "the contact cut and recording carry share the actual complete-tick clock",
            });
        }
        if self.clock.ticks() != BigUint::from(next_tick) {
            return Err(HnnError::Shape {
                what: "the full-tick cut carries its actual hop clock",
                expected: next_tick,
                found: self.opened_at,
            });
        }
        for (ring, resonator) in self.operands.resonators().iter().enumerate() {
            if let Some(resonator) = resonator {
                if change.resonator_phases[ring]
                    != Some(resonator.phase_at(next_tick.saturating_sub(1)))
                {
                    return Err(HnnError::Resonator {
                        ring,
                        what: "the contact return carries the actual last pump phase",
                    });
                }
            }
        }
        let released = self
            .resonators
            .iter()
            .flatten()
            .fold(self.released_feedback(), |reading, resonance| {
                reading.join(&Remainders::of(resonance.remainders.all()))
            });
        Ok(ContactCut {
            execution: self.station_execution_issuance().map(|issued| issued.witness()),
            released,
            recording,
            recording_kind: self.recording_input_kind(),
            contact_feedback: self.contact_solve_feedback(),
            deposit: None,
            opening: self.opened_on.clone(),
            landing: None,
            held: false,
            field: self.field.clone(),
            producing: producing.clone(),
            current: current.clone(),
            source: source.clone(),
            opening_support: opening_support.clone(),
            operands: self.operands.clone(),
            change,
            opened_at: self.opened_at,
            next_tick,
        })

    }

    /// Consume the actual comparison return and retain its reached full-tick change. A terminal
    /// junction has different arriving/outgoing ports and cannot issue this cut. The pulled-back
    /// covector uses the actual producing operands, including warm charts and pump phases.
    pub(crate) fn return_contact(
        self,
        covector: &RatioCovector,
        map: &ExactRatMatrix,
        lift: &num_bigint::BigInt,
        phases: &ReceivingPhases,
    ) -> Result<
        InteractionReturn<ContactCut, WordReturn, (), Vec<Option<usize>>, Remainders>,
        HnnError,
    > {
        let cut = self.contact_cut()?;
        let phase_carry = cut.change.resonator_phases.clone();
        let back = self.pull_back(covector, map, lift, phases)?;
        let released = back.released.clone();
        Ok(InteractionReturn {
            forward: Component::Present(cut),
            pullback: Component::Present(back),
            deposit: Component::Absent("the comparison return stages no successor here"),
            order: Component::Absent("a contact cut carries no new source order"),
            phases: Component::Present(phase_carry),
            receipt: released,
        }
        .validated(&CONTACT_RETURN)
        .map_err(crate::holon::HolonError::from)?)
    }
}

impl ContactCut {
    pub(super) fn matches_station_execution(&self, witness: &StationExecutionWitness) -> bool {
        self.execution.as_ref() == Some(witness)
    }
    pub(super) fn recorded_selector_scope(
        &self,
    ) -> Result<crate::hnn::constitution::ContactCandidateScope, HnnError> {
        if self.recording.is_none() || self.execution.is_none() {
            return Err(HnnError::Unadmitted {
                reason: "the recorded selector is issued by its actual full native cut and execution witness",
            });
        }
        Ok(
            crate::hnn::constitution::ContactCandidateScope::recorded_conditional(
                Arc::as_ptr(&self.source) as usize,
                None,
                self.producing.commit(),
                self.opened_at,
                self.next_tick,
                self.operands.lattice().map(|l| l.transient_exponent()),
                self.recording.as_ref().map(RecordingCarry::ring),
                self.recording_kind,
                self.contact_feedback.is_some(),
            ),
        )
    }
    /// Source-private binding by the actual comparison consumer. A caller cannot replace the
    /// covector once the native cut has been issued.
    pub(super) fn bind_comparison(mut self, deposit:Deposit) -> Self {
        self.deposit = Some(deposit);
        // The held-variation route's combined covector pairs the opening's `J_open`; no landing
        // admits its cut ([`LandingRefusal::HeldVariation`]).
        self.held = true;
        self
    }

    /// The support captured before this Word's first tick, not the reached cut's support.
    pub fn opening_support(&self) -> &[usize] {
        &self.opening_support
    }

    pub fn change(&self) -> &EndChange {
        &self.change
    }
    pub fn next_tick(&self) -> usize {
        self.next_tick
    }

    /// The external recording captured at this full-tick cut, including its port lattice and
    /// every unreleased resonator remainder. A last-junction Word cannot issue this cut.
    pub fn recording_carry(&self) -> Option<&RecordingCarry> {
        self.recording.as_ref()
    }

    /// Reopen the actual boundary law, with no source re-injection. The recording remains bound
    /// before the native source identity is installed by the caller. `continuing_recorded` checks
    /// the actual next operands, port clock and resonator state, and restores its rate remainders.
    fn reopen<'c>(
        &self,
        field: &'c Field,
        operands: Operands,
        change: &EndChange,
    ) -> Result<Word<'c>, HnnError> {
        let nothing: Vec<_> = change.storage.iter().map(|wave| zeros(wave.len())).collect();
        match &self.recording {
            Some(recording) => {
                if recording.ticks() != self.next_tick {
                    return Err(HnnError::Unadmitted {
                        reason: "the recording reopens at its own native contact cut clock",
                    });
                }
                let mut word = Word::continuing_recorded(field, operands, change, &nothing, recording)?;
                if let Some(feedback) = &self.contact_feedback {
                    feedback.restore(&mut word, self.next_tick)?;
                }
                if self.recording_kind == Some(RecordingInputKind::FreeTermination) {
                    word.declare_recorded_free_termination()?;
                }
                Ok(word)
            },
            None => Word::continuing(field, operands, change, &nothing, self.next_tick),
        }
    }

    /// The displacement each contact holds across the commit (`state[0]` of the cut's change; the
    /// continuation keeps it exactly), for the commit's held-state certificate.
    fn held_displacements(&self) -> Vec<Vec<Rat>> {
        self.change.states.iter().map(|state| state[0].clone()).collect()
    }

    /// [definition; agent-inferred, October 11; the library endgame record §3d] **The free
    /// continuation**: this cut continued on its own producing constitution with no deposit, the foil
    /// a deposited continuation's later readings are read against. It opens on the same change at the
    /// same tick, with the cut's operands, and keeps the same producing constitution, Current and
    /// source bound, so a later comparison on it differs from the deposited continuation's only by
    /// the published material. Refused, as the deposited continuation is, on another field, Current or
    /// source.
    pub fn continue_free<'c>(
        &self,
        field: &'c Field,
        current: &Current,
        source: &Arc<SourceMoment>,
    ) -> Result<Word<'c>, HnnError> {
        if field != &self.field || current != &self.current || !Arc::ptr_eq(source, &self.source) {
            return Err(HnnError::Shape {
                what: "the contact continuation keeps its field/current/source producer",
                expected: 1,
                found: 0,
            });
        }
        let mut word = self.reopen(field, self.operands.clone(), &self.change)?;
        word.native_source = Some((
            self.producing.clone(),
            current.clone(),
            source.clone(),
            self.change.support(field),
        ));
        Ok(word)
    }

    /// Apply a native contact-factor deposit, read its work at the held momentum, and open the
    /// next Word on the held change (`C′ w′ = C w` per contact; `HnnError::HeldMomentum` where
    /// `C′` cannot hold it).
    /// The source and Current stay bound. The native deposit checks commit/reach/certificate and
    /// returns the actual whole successor/publication; no caller-supplied successor is accepted.
    /// The native coordinates and complete last pump phase carry; successor inverse charts are
    /// re-certified by Operands::at_cut_charted before the private chart cache is published.
    pub fn continue_deposited<'c>(
        self,
        field: &'c Field,
        current: &Current,
        source: &Arc<SourceMoment>,
        deposit: &Deposit,
        charts: &mut Charts,
    ) -> Result<
        (
            Constitution,
            InteractionReturn<
                Word<'c>,
                (),
                DepositReading,
                Vec<Option<usize>>,
                ContinuationReceipt,
            >,
        ),
        HnnError,
    > {
        let prepared = self.prepare(field, current, source, deposit, charts, None)?;
        Ok(self.finish(prepared, charts))
    }

    /// [definition; agent-inferred, October 9] **The admitted continuation**: the same laws as
    /// [`ContactCut::continue_deposited`], on the admitted candidate `θ′` instead of the certified
    /// successor: [`ContactCut::prepare_admitted`], then [`ContactCut::finish`]. The admission
    /// certifies only the declared re-read comparison; the held continuation's outcome is not
    /// asserted, and a refusal here is returned, never answered by another step.
    pub fn continue_admitted<'c>(
        self,
        field: &'c Field,
        current: &Current,
        source: &Arc<SourceMoment>,
        deposit: &Deposit,
        admission: &FiniteDecrease,
        charts: &mut Charts,
    ) -> Result<(Constitution, Continued<'c>), LandingRefusal> {
        let prepared = self.prepare_admitted(field, current, source, deposit, admission, charts)?;
        Ok(self.finish(prepared, charts))
    }

    /// [definition; agent-inferred, October 9] **The admitted continuation, prepared without
    /// consuming the cut.** It first checks that every binding of the admission equals this cut's
    /// own ([`BindingRefusal`]: the producing `θ` as a whole value, the source by identity and
    /// value, the opening by value, both supports, the cut's change and absolute ticks, the deposit, the
    /// receiver, targets, mask, the producing ratio and the candidate's tick). It then recomputes
    /// `θ′` with the declared-step producer and requires its full equality, material and carries,
    /// with the admitted `θ′`, its publication and its committed reach
    /// ([`BindingRefusal::Candidate`]), and re-reads the admission's decision from its two ratios
    /// ([`BindingRefusal::Decision`]). Every existing check and the held law `C′w′ = Cw` then run
    /// unchanged on `θ′` (the one fallible body both continuations share), with
    /// `e = candidate_end − held` ([`LandingDifference`]). A refusal of that body at `θ′` (the held
    /// law, a preservation check, the held-momentum growth, the work closure, the next Word) is the
    /// typed post-admission refusal [`LandingRefusal::Continuation`]. The cut is untouched either
    /// way, so the route that issued the admission continues on the certified step exactly as before.
    pub(crate) fn prepare_admitted<'c>(
        &self,
        field: &'c Field,
        current: &Current,
        source: &Arc<SourceMoment>,
        deposit: &Deposit,
        admission: &FiniteDecrease,
        charts: &Charts,
    ) -> Result<PreparedContinuation<'c>, LandingRefusal> {
        self.binds(admission, source, deposit)?;
        let reach = deposit.reach().ok_or(HnnError::MissingReach)?;
        let spans = super::finite_gain::FiniteContactSpans::of(&self.operands, self.opened_at, reach)?
            .holding(self.held_displacements());
        let (successor, publication, committed) = self
            .producing
            .deposited_with_contact_spans_at(deposit, &spans, &admission.candidate.declared)?
            .map_err(LandingRefusal::Declared)?;
        if successor != admission.candidate.theta
            || publication != admission.candidate.publication
            || committed != admission.candidate.committed
        {
            return Err(LandingRefusal::Binding(BindingRefusal::Candidate));
        }
        // The admission's decision re-read from its two bound ratios.
        if admit(&admission.ratio, &admission.candidate.ratio) != Ok(admission.admitted) {
            return Err(LandingRefusal::Binding(BindingRefusal::Decision));
        }
        let declared = DeclaredSuccessor {
            successor,
            publication,
            end: admission.candidate.end.clone(),
            tick: admission.candidate.tick,
        };
        self.prepare(field, current, source, deposit, charts, Some(declared))
            .map_err(|reason| LandingRefusal::Continuation {
                admitted: admission.admitted,
                reason,
            })
    }

    /// The one fallible body of both continuations, read without consuming the cut: the native
    /// successor (or the admitted declared one), its operands and preservation checks, the applied
    /// material movements, the held-momentum growth, the held law `C′w′ = Cw` and its work closure,
    /// the admitted `e`, and the next Word on the held change. Nothing is published here: the charts
    /// are read, and [`ContactCut::finish`] alone moves the cut's released remainders and pump phases
    /// and assigns the charts.
    fn prepare<'c>(
        &self,
        field: &'c Field,
        current: &Current,
        source: &Arc<SourceMoment>,
        deposit: &Deposit,
        charts: &Charts,
        declared: Option<DeclaredSuccessor>,
    ) -> Result<PreparedContinuation<'c>, HnnError> {
        if field != &self.field || current != &self.current || !Arc::ptr_eq(source, &self.source) {
            return Err(HnnError::Shape {
                what: "the contact continuation keeps its field/current/source producer",
                expected: 1,
                found: 0,
            });
        }
        if self.deposit.as_ref() != Some(deposit) {
            return Err(HnnError::Shape {
                what: "the deposited contact covector is this cut's actual comparison return",
                expected: 1, found: 0,
            });
        }
        let joint_receiving = self.recording.is_some() && self.held
            && recorded_contact_receiving_only(deposit, &self.producing, field);
        if !contact_only(deposit) && !joint_receiving {
            return Err(HnnError::Shape {
                what: "this native return changes contact factors in their same physical coordinates",
                expected: deposit.factors().len(),
                found: 0,
            });
        }
        #[cfg(test)] let started = std::time::Instant::now();
        #[cfg(test)] eprintln!("unit certificate begin elapsed_ms=0");
        // The exact contact route reads the entire loaded field, at the producing
        // absolute clock, rather than multiplying undriven local ring certificates. An admitted
        // landing supplies its declared successor, recomputed and compared whole by the caller.
        let (successor, publication, landing) = match declared {
            Some(DeclaredSuccessor { successor, publication, end, tick }) => {
                (successor, publication, Some((end, tick)))
            }
            None => {
                let conditional_deposit = if self.operands.lattice().is_some() || self.recording.is_some() {
                    deposit.clone().with_contact_candidate_scope(
                        crate::hnn::constitution::ContactCandidateScope::recorded_conditional(
                            Arc::as_ptr(&self.source) as usize,
                            deposit.cut(),
                            self.producing.commit(),
                            self.opened_at,
                            self.next_tick,
                            self.operands.lattice().map(|lattice| lattice.transient_exponent()),
                            self.recording.as_ref().map(RecordingCarry::ring),
                            self.recording_kind,
                            self.contact_feedback.is_some(),
                        ),
                    )?
                } else {
                    deposit.clone()
                };
                let (successor, publication) = if self.operands.lattice().is_none() && self.recording.is_none() {
                    let spans = super::finite_gain::FiniteContactSpans::of(&self.operands, self.opened_at,
                        conditional_deposit.reach().ok_or(HnnError::MissingReach)?)?
                        .holding(self.held_displacements());
                    self.producing.deposited_with_contact_spans(&conditional_deposit, &spans)?
                } else {
                    // The charted or conditional recorded consumer keeps the native deposit's
                    // conditional gates. It issues no exact unrecorded loaded-ray witness:
                    // recording termination and rounding/split residuals have their own scope.
                    self.producing.deposited(&conditional_deposit)?
                };
                (successor, publication, None)
            }
        };
        #[cfg(test)] eprintln!("unit certificate end elapsed_ms={}", started.elapsed().as_millis());
        let mut next_charts = charts.clone();
        let mut operands = if self.operands.lattice().is_some() {
            Operands::at_cut_charted(field, &successor, current, &mut next_charts)?
        } else {
            Operands::exact_at_cut(field, &successor, current)?
        };
        // The bound exterior port is exact independently of the field's transient lattice.
        // Compare like producing laws before the common preservation checks below.
        if let Some(recording) = &self.recording {
            operands.exact_resonator(recording.ring())?;
        }
        if joint_receiving {
            let receiver = deposit.reach().ok_or(HnnError::MissingReach)?.receiver;
            for g in 0..field.rings().len() {
                let before = self.producing.receiving_map(g);
                let after = successor.receiving_map(g);
                let same_receiving = if g == receiver {
                    before.zip(after).is_some_and(|(before, after)|
                        before.rows() == after.rows() && before.columns() == after.columns())
                } else { before == after };
                if !same_receiving
                    || self.producing.receiving_carrier(g) != successor.receiving_carrier(g)
                    || self.producing.source_port(g) != successor.source_port(g)
                    || self.producing.source_symmetry(g) != successor.source_symmetry(g)
                    || self.producing.transport(g) != successor.transport(g)
                    || self.producing.standing(g) != successor.standing(g)
                    || field.offsets().iter().any(|&offset|
                        self.producing.pair_port(g, offset) != successor.pair_port(g, offset))
                {
                    return Err(HnnError::Unadmitted {
                        reason: "the recorded joint return changes only its compared receiving map and contact factors",
                    });
                }
            }
        }
        #[cfg(test)] eprintln!("unit successor-operands elapsed_ms={}", started.elapsed().as_millis());
        // The unchanged material families preserve ring storage, coupling ports and every lifted
        // pump. This comparison uses their actual declarations, not inverse-chart seed equality.
        for (old, new) in self.operands.rings().iter().zip(operands.rings()) {
            if old.element() != new.element()
                || old.passive() != new.passive()
                || old.contrast() != new.contrast()
                || old.sheets() != new.sheets()
                || old.admittance() != new.admittance()
            {
                return Err(HnnError::Shape {
                    what: "contact deposition preserves the ring and junction constitution",
                    expected: 0,
                    found: 1,
                });
            }
        }
        if self.operands.resonators() != operands.resonators()
            || self.operands.surfaces() != operands.surfaces()
            || self.operands.step() != operands.step()
        {
            return Err(HnnError::Shape {
                what: "contact deposition preserves the pump/surface/hop declarations",
                expected: 0,
                found: 1,
            });
        }
        for (old, new) in self.operands.contacts().iter().zip(operands.contacts()) {
            if old.ends() != new.ends()
                || old.exponent() != new.exponent()
                || old.conductance() != new.conductance()
            {
                return Err(HnnError::Shape {
                    what: "contact deposition preserves the geometric coupling and ports",
                    expected: 0,
                    found: 1,
                });
            }
        }
        // Read the applied movement, not eta times the unrounded proposal. Cross terms between
        // contacts act through the next full coupled Word; none is removed by a local surrogate.
        let mut material = Vec::new();
        for step in deposit.factors() {
            let (contact, family) = match step.gradient {
                FactorGradient::Storage { contact, .. } => (contact, Family::Factor(0)),
                FactorGradient::Stiffness { contact, .. } => (contact, Family::Factor(1)),
                FactorGradient::Dissipation { contact, .. } => (contact, Family::Factor(2)),
                _ => unreachable!("the bound contact deposit was admitted above"),
            };
            material.push(ContactMaterialMove::between(&self.producing, &successor,
                &self.operands, &operands, contact, family)?);
        }
        let before_capacity: Vec<_> = self.operands.contacts().iter()
            .map(|contact| contact.forms().0.clone()).collect();
        let after_capacity: Vec<_> = operands.contacts().iter()
            .map(|contact| contact.forms().0.clone()).collect();
        let held_momentum_growth = certify_held_momentum_growth(
            &before_capacity, &after_capacity,
        )?;
        // [definition; the storage-resolution record §9, the deposit record §2–§3] The deposit is
        // a sudden change of the constitution between two ticks of one continuing motion, so the
        // contact's canonical state `(u, π = C w)` holds across it and the rate solves
        // `C′ w′ = C w` ([`PowerForm::held`]); a momentum `C′` cannot hold is refused.
        let old = PowerForm::read(field, &self.producing, current)?;
        let new = PowerForm::read(field, &successor, current)?;
        let held = old.held(&new, &self.change)?;
        // [definition; agent-inferred, October 9] The admitted candidate's end against the held
        // change, both at the successor and at the same absolute tick: `e = candidate − held`.
        let landing = match landing {
            Some((end, tick)) => {
                if tick != self.next_tick {
                    return Err(HnnError::Shape {
                        what: "the landing's candidate ends at the held change's absolute tick",
                        expected: self.next_tick,
                        found: tick,
                    });
                }
                Some(LandingDifference {
                    tick,
                    difference: end_difference(&end, &held.change)?,
                })
            }
            None => None,
        };
        let before = old.power(&self.change)? + old.resonator_power(&self.change)?;
        let committed = new.power(&held.change)? + new.resonator_power(&held.change)?;
        let deposition_work = held.deposition;
        if &committed - &before != deposition_work {
            return Err(HnnError::Shape {
                what: "the native contact return's work at the held momentum closes",
                expected: 0,
                found: 1,
            });
        }
        // The held state is the actual unsplit opening; a zero lattice representative does not
        // remove a carried coordinate's support from the comparison horizon.
        let support = held.change.support(field);
        let mut word = self.reopen(field, operands, &held.change)?;
        word.native_source = Some((successor.clone(), current.clone(), source.clone(), support));
        #[cfg(test)] eprintln!("unit next-word-open elapsed_ms={}", started.elapsed().as_millis());
        let opened = word.change()?;
        let opening = new.power(&opened)? + new.resonator_power(&opened)?;
        let opening_difference = &opening - &committed;
        let held = ReceptionCarry {
            ticks: self.next_tick,
            conductances: word.operands.contacts().iter().map(|c| c.conductance().clone()).collect(),
            momenta: word.operands.contacts().iter().zip(&held.change.states)
                .map(|(c, state)| c.forms().0.apply(&state[1])).collect::<Result<_, _>>()?,
            resonator_momenta: word.operands.resonators().iter().zip(&held.change.resonators)
                .map(|(r, state)| match (r, state) {
                    (Some(r), Some(state)) => r.material().forms().0.apply(&state[1]).map(Some),
                    _ => Ok(None),
                }).collect::<Result<_, _>>()?,
            change: held.change,
            contact_feedback: self.contact_feedback.clone(),
        };
        let opened = word.reception_end()?;
        let opening_contact_remainders = word.carried.states.clone();
        Ok(PreparedContinuation {
            successor,
            publication,
            next_charts,
            word,
            before,
            committed,
            deposition_work,
            opening,
            opening_difference,
            held,
            opened,
            opening_contact_remainders,
            material,
            held_momentum_growth,
            landing,
        })
    }

    /// The infallible end of both continuations: it moves the cut's released remainders and last
    /// pump phases into the return and assigns the prepared charts, and nothing else.
    pub(crate) fn finish<'c>(
        self,
        prepared: PreparedContinuation<'c>,
        charts: &mut Charts,
    ) -> (Constitution, Continued<'c>) {
        let PreparedContinuation {
            successor,
            publication,
            next_charts,
            word,
            before,
            committed,
            deposition_work,
            opening,
            opening_difference,
            held,
            opened,
            opening_contact_remainders,
            material,
            held_momentum_growth,
            landing,
        } = prepared;
        *charts = next_charts;
        (
            successor,
            InteractionReturn {
                forward: Component::Present(word),
                pullback: Component::Absent("the native deposit consumes the reached covectors"),
                deposit: Component::Present(publication),
                order: Component::Absent("contact deposition keeps source order"),
                phases: Component::Present(self.change.resonator_phases),
                receipt: ContinuationReceipt {
                    before,
                    committed,
                    deposition_work,
                    opening,
                    opening_difference,
                    held,
                    opened,
                    opening_contact_remainders,
                    released: self.released,
                    material,
                    held_momentum_growth,
                    landing,
                },
            },
        )
    }
}

/// [definition; agent-inferred, October 9] **A continuation with every fallible law already read
/// on its cut and nothing consumed**: the successor and its publication, the prepared charts, the
/// next Word on the held change, and the receipt's readings. Only [`ContactCut::prepare_admitted`]
/// and the certified continuation's own body build one, and only [`ContactCut::finish`] spends it.
pub(crate) struct PreparedContinuation<'c> {
    successor: Constitution,
    publication: DepositReading,
    next_charts: Charts,
    word: Word<'c>,
    before: Rat,
    committed: Rat,
    deposition_work: Rat,
    opening: Rat,
    opening_difference: Rat,
    held: ReceptionCarry,
    opened: ReceptionCarry,
    opening_contact_remainders: Vec<[Vec<Rat>; 2]>,
    material: Vec<ContactMaterialMove>,
    held_momentum_growth: Option<Rat>,
    landing: Option<LandingDifference>,
}

/// The continuation's return: the held next Word, the publication and the receipt.
pub type Continued<'c> =
    InteractionReturn<Word<'c>, (), DepositReading, Vec<Option<usize>>, ContinuationReceipt>;

/// What a contact comparison read beside its return ([`Word::compare_contacts`]): the current
/// and source of its producer binding, the receiving phases, the target classes and phases read in
/// the cut's frame, and the junction steps the Word ran. The landing re-reads the same declared
/// comparison from these; nothing here is retained past the comparison.
struct ComparedRead {
    current: Current,
    source: Arc<SourceMoment>,
    phases: ReceivingPhases,
    classes: Vec<usize>,
    target_phases: TargetPhases,
    ticks: usize,
}

/// An admitted landing's declared successor and its candidate's end, passed to the one body.
struct DeclaredSuccessor {
    successor: Constitution,
    publication: DepositReading,
    end: EndChange,
    tick: usize,
}

/// The native contact return's scope: every locus a channel, no linear, landmark or receiving
/// step, and every factor step a contact's `C`, `K` or `D` in its own physical coordinates.
fn contact_only(deposit: &Deposit) -> bool {
    deposit
        .loci()
        .iter()
        .all(|locus| matches!(locus, Locus::Channel(_)))
        && deposit.linear().is_empty()
        && deposit.landmarks().is_empty()
        && deposit.receiving().is_empty()
        && deposit.factors().iter().all(|step| {
            matches!(
                step.gradient,
                FactorGradient::Storage { .. }
                    | FactorGradient::Stiffness { .. }
                    | FactorGradient::Dissipation { .. }
            )
        })
}

/// The named recorded continuation's additional linear scope. The historical exact contact
/// landing keeps `contact_only`; this accepts no tree/population, source, ring or pump update.
fn recorded_contact_receiving_only(deposit: &Deposit, producing: &Constitution, field: &Field) -> bool {
    let Some(reach) = deposit.reach() else { return false; };
    let receiver = reach.receiver;
    let Some(ring) = field.rings().get(receiver) else { return false; };
    let Some(map) = producing.receiving_map(receiver) else { return false; };
    deposit.linear().len() == 1 && deposit.loci().iter().all(|locus|
        matches!(locus, Locus::Channel(_)) || *locus == Locus::ReceivingMap(receiver))
        && deposit.landmarks().is_empty() && deposit.receiving().is_empty()
        && deposit.linear().iter().all(|step|
            step.locus == LinearLocus::Receiving(receiver)
                && step.samples.iter().all(|sample|
                    sample.feature.len() == ring.width() && sample.covector.len() == map.rows()))
        && deposit.factors().iter().all(|step| matches!(step.gradient,
            FactorGradient::Storage { .. } | FactorGradient::Stiffness { .. }
                | FactorGradient::Dissipation { .. }))
}

/// `a − b` in every coordinate of two ends of one field at one pump phase; refused where their
/// shapes or phases differ.
fn end_difference(a: &EndChange, b: &EndChange) -> Result<EndChange, HnnError> {
    let refuse = || HnnError::Shape {
        what: "a landing difference reads two ends of one field at one pump phase",
        expected: 0,
        found: 1,
    };
    if a.resonator_phases != b.resonator_phases
        || a.storage.len() != b.storage.len()
        || a.arrivals.len() != b.arrivals.len()
        || a.states.len() != b.states.len()
        || a.resonators.len() != b.resonators.len()
    {
        return Err(refuse());
    }
    let wave = |x: &[Rat], y: &[Rat]| -> Result<Vec<Rat>, HnnError> {
        if x.len() != y.len() {
            return Err(refuse());
        }
        Ok(x.iter().zip(y).map(|(p, q)| p - q).collect())
    };
    let pair = |x: &[Vec<Rat>; 2], y: &[Vec<Rat>; 2]| -> Result<[Vec<Rat>; 2], HnnError> {
        Ok([
            wave(x[0].as_slice(), y[0].as_slice())?,
            wave(x[1].as_slice(), y[1].as_slice())?,
        ])
    };
    Ok(EndChange {
        storage: a
            .storage
            .iter()
            .zip(&b.storage)
            .map(|(x, y)| wave(x.as_slice(), y.as_slice()))
            .collect::<Result<_, _>>()?,
        arrivals: a
            .arrivals
            .iter()
            .zip(&b.arrivals)
            .map(|(x, y)| pair(x, y))
            .collect::<Result<_, _>>()?,
        states: a
            .states
            .iter()
            .zip(&b.states)
            .map(|(x, y)| pair(x, y))
            .collect::<Result<_, _>>()?,
        resonators: a
            .resonators
            .iter()
            .zip(&b.resonators)
            .map(|(x, y)| match (x, y) {
                (Some(x), Some(y)) => pair(x, y).map(Some),
                (None, None) => Ok(None),
                _ => Err(refuse()),
            })
            .collect::<Result<_, _>>()?,
        resonator_phases: a.resonator_phases.clone(),
    })
}

// -------------------------------------------------------------------------------------------
// the finite-decrease landing

impl<'c> Word<'c> {
    /// [definition; agent-inferred, October 9] **The comparison, its deposit, and the landing it
    /// issues** (the W0 flow's route, `hnn::physical::contact`). The comparison and its return are
    /// exactly [`Word::compare_contacts`]'s, and its cut binds this comparison (receiver, targets,
    /// mask, producing ratio, opening). `opening` is the one the caller declares this Word was opened
    /// at; it must equal, by value, the opening the Word itself records ([`Word::open_exact_received`]).
    /// Any other declaration, a completely absorbing opening, or a clock that is not the opening's
    /// own (zero at Rest, the carry's ticks on a received carry) issues no candidate and refuses typed
    /// ([`LandingRefusal::Opening`]), as charted operands do ([`LandingRefusal::ChartedOperands`]).
    ///
    /// At a Rest opening, or a received carry with nothing absorbed, on exact operands the landing
    /// reads ONE declared candidate: the native
    /// deposit law's first reach `k_f` per reached family (`Constitution::first_reach`), its
    /// candidate `θ′` (`Constitution::deposited_with_contact_spans_at`), and a transient Word on `θ′`
    /// with its own producer, the same opening entered through `θ′` (a received carry crosses at held
    /// momentum; module header) and the same source, run for the same junction
    /// steps, read at the same receiver and compared with the same targets and mask
    /// ([`HolonRatio::compare_partition`]). Its support must equal the producing support. The
    /// candidate's end change and absolute tick are captured before it is dropped. The landing is
    /// admitted ([`FiniteDecrease`]) only on [`decide`]'s exact strict improvement; every other
    /// outcome is a typed refusal ([`LandingRefusal`]), a measurement, never retried. A refusal of
    /// the landing never refuses the comparison: the cut and the deposit return either way.
    pub(crate) fn compare_contacts_landing(
        self,
        receiver: usize,
        targets: &Encoded,
        compared: &[bool],
        opening: &WordOpening,
    ) -> Result<
        (
            HolonRatio,
            InteractionReturn<ContactCut, WordReturn, Deposit, Vec<Option<usize>>, Remainders>,
            Landing,
        ),
        HnnError,
    > {
        let field = self.field;
        let declaration = field.receivers().get(receiver).cloned().ok_or(HnnError::Shape {
            what: "the native admitted receiver",
            expected: field.receivers().len(),
            found: receiver,
        })?;
        let (ratio, returned, read) = self.compare_contacts_read(receiver, targets, compared)?;
        let InteractionReturn { forward, pullback, deposit, order, phases, receipt } = returned;
        let mut cut = forward.into_present().ok_or(HnnError::Realization {
            what: "the actual compared contact cut",
        })?;
        let issued = deposit.into_present().ok_or(HnnError::Realization {
            what: "the actual compared contact deposit",
        })?;
        cut.landing = Some(LandingBinding {
            receiver,
            declaration: declaration.clone(),
            targets: targets.clone(),
            compared: compared.to_vec(),
            ratio: ratio.clone(),
            opening: opening.clone(),
        });
        let mut landing = Landing {
            declared: None,
            candidate: None,
            outcome: Err(LandingRefusal::Unconstrained),
        };
        landing.outcome = cut.land(
            field,
            &issued,
            &ratio,
            &read,
            opening,
            (receiver, &declaration),
            (targets, compared),
            (&mut landing.declared, &mut landing.candidate),
        );
        Ok((
            ratio,
            InteractionReturn {
                forward: Component::Present(cut),
                pullback,
                deposit: Component::Present(issued),
                order,
                phases,
                receipt,
            }
            .validated(&CONTACT_COMPARISON)
            .map_err(crate::holon::HolonError::from)?,
            landing,
        ))
    }
}

/// [definition; agent-inferred, October 9] **The landing a comparison issues**: the
/// declared exponents when the first reach was read, the transient candidate when it was read, and
/// the admission or its typed refusal. Every value is the machine's; none is retained.
#[derive(Debug)]
pub struct Landing {
    pub declared: Option<DeclaredExponents>,
    pub candidate: Option<LandingCandidate>,
    pub outcome: Result<FiniteDecrease, LandingRefusal>,
}

/// [definition; agent-inferred, October 9] **The transient candidate as read**: its declared
/// exponents, its `θ′` with the declared publication and committed reach, its comparison on the
/// same passage from the same opening, its opening support, and its end change and absolute tick, captured
/// before its Word was dropped. Only the landing builds one.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LandingCandidate {
    pub(crate) declared: DeclaredExponents,
    pub(crate) theta: Constitution,
    pub(crate) publication: DepositReading,
    pub(crate) committed: CommittedReach,
    pub(crate) ratio: HolonRatio,
    pub(crate) support: Vec<usize>,
    pub(crate) end: EndChange,
    pub(crate) tick: usize,
}

impl LandingCandidate {
    pub fn declared(&self) -> &DeclaredExponents {
        &self.declared
    }
    pub fn theta(&self) -> &Constitution {
        &self.theta
    }
    pub fn publication(&self) -> &DepositReading {
        &self.publication
    }
    pub fn committed(&self) -> &CommittedReach {
        &self.committed
    }
    pub fn ratio(&self) -> &HolonRatio {
        &self.ratio
    }
    pub fn support(&self) -> &[usize] {
        &self.support
    }
    pub fn end(&self) -> &EndChange {
        &self.end
    }
    pub fn tick(&self) -> usize {
        self.tick
    }
}

/// Which case of the admission held (Lean `HNN/FiniteDecrease.admission_sound`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Admitted {
    /// `upper(L′) < lower(L)` and `X′ ≤ X`: strictly better classically, no worse in phase.
    Classical,
    /// The reading-identity witness and `X′ < X`: the same code, strictly better in phase.
    Phase,
}

/// [definition; agent-inferred, October 9; Lean `HNN/FiniteDecrease.admission_sound`] **The
/// finite-decrease admission of one declared candidate.** Its claim is only this: the candidate
/// `θ′`, in force from the Word's opening cut, reads the declared comparison (the same source, the
/// same opening entered through `θ′`, junction steps, receiver, targets and mask) no worse
/// classically and strictly better in one part, exactly:
/// `upper(L′) < lower(L)` with `X′ ≤ X`, or equal code expressions (the reading-identity witness)
/// with `X′ < X`. It does not claim that the held continuation improves, that a later perception
/// changes, or that any other comparison descends; those stay measured outcomes. It is the
/// certificate of the declared step, and nothing moves without it.
///
/// Issued only by [`Word::compare_contacts_landing`], the comparison consumer of the cut whose
/// deposit it binds; its fields are crate-private and it has no public constructor. It binds by
/// equality, never by a commit counter: the full producing `θ` and candidate `θ′` with their carries,
/// the declared exponents and each family's committed reach, the source (identity and value), the
/// opening by value and both supports, the cut's change and absolute ticks, the deposit, the receiving
/// declaration and index, the targets and mask, both evaluated ratios, and the candidate's end
/// change and tick ([`ContactCut::continue_admitted`]).
#[derive(Clone, Debug, PartialEq)]
pub struct FiniteDecrease {
    pub(crate) producing: Constitution,
    pub(crate) source: Arc<SourceMoment>,
    pub(crate) opening: WordOpening,
    pub(crate) support: Vec<usize>,
    pub(crate) change: EndChange,
    pub(crate) opened_at: usize,
    pub(crate) next_tick: usize,
    pub(crate) deposit: Deposit,
    pub(crate) receiver: usize,
    pub(crate) declaration: ReceiverDeclaration,
    pub(crate) targets: Encoded,
    pub(crate) compared: Vec<bool>,
    pub(crate) ratio: HolonRatio,
    pub(crate) candidate: LandingCandidate,
    pub(crate) admitted: Admitted,
}

impl FiniteDecrease {
    /// Which case admitted the candidate.
    pub fn admitted(&self) -> Admitted {
        self.admitted
    }
    /// The producing comparison.
    pub fn ratio(&self) -> &HolonRatio {
        &self.ratio
    }
    /// The candidate as read.
    pub fn candidate(&self) -> &LandingCandidate {
        &self.candidate
    }
    /// The declared exponents.
    pub fn declared(&self) -> &DeclaredExponents {
        &self.candidate.declared
    }
    /// Each claimed family's committed reach.
    pub fn committed(&self) -> &CommittedReach {
        &self.candidate.committed
    }
}

/// [definition; agent-inferred, October 9] **Why a landing was not admitted**, typed. Each is a
/// measurement of this one candidate: none is answered by a larger limit, a halving or a second
/// candidate.
#[derive(Debug, PartialEq)]
pub enum LandingRefusal {
    /// A shared native law refused (its owner's own typed refusal).
    Native(HnnError),
    /// An opening the landing does not re-read: a declaration that is not the Word's own opening
    /// (by value), a completely absorbing carry, or a clock that is not the opening's own.
    Opening,
    /// Charted (lattice or split) operands: outside the exact scope.
    ChartedOperands,
    /// The held-variation route's cut.
    HeldVariation,
    /// The candidate re-read has no recorded-pressure producer. The recorded native consumer
    /// continues its supplied covector through the actual held end and makes no landing claim.
    RecordedBoundary,
    /// A deposit that is not contact-only.
    ContactOnly,
    /// No compared station or no reached family: nothing was compared or nothing steps.
    Unconstrained,
    /// The declared step's own refusal.
    Declared(DeclaredStepRefusal),
    /// The candidate's passage differs from the producing one (receiving phases, opening tick or
    /// absolute end tick).
    Passage,
    /// The candidate's opening support differs from the producing support.
    Support,
    /// The exact comparison did not strictly improve.
    Admission(AdmissionRefusal),
    /// An admission does not bind this cut.
    Binding(BindingRefusal),
    /// [definition; agent-inferred, October 9] **A post-admission refusal**: the admitted
    /// candidate's continuation refused at `θ′` (the held law, a preservation check, the
    /// held-momentum growth, the work closure or the next Word), with its native reason. The cut
    /// was not consumed, and the route that issued the admission continues on the certified step.
    Continuation { admitted: Admitted, reason: HnnError },
}

impl From<HnnError> for LandingRefusal {
    fn from(refusal: HnnError) -> Self {
        LandingRefusal::Native(refusal)
    }
}

/// The admission's typed refusals ([`decide`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AdmissionRefusal {
    /// `X′ > X`: the phase part grew.
    PhaseWorse,
    /// `upper(L) < lower(L′)`: the classical part grew.
    CodeWorse,
    /// Identical code endpoints without the reading-identity witness: equal endpoints are not
    /// equal codes.
    EqualEndpoints,
    /// The code enclosures overlap: the inequality is not separated.
    Overlap,
    /// The witness holds and `X′ = X`: neither part strictly improved.
    Unchanged,
}

/// The binding's typed refusals ([`ContactCut::continue_admitted`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BindingRefusal {
    /// The cut was not issued by a landing comparison.
    ForeignCut,
    Producing,
    Source,
    Opening,
    Support,
    Cut,
    Deposit,
    Receiver,
    Targets,
    Mask,
    Ratio,
    Tick,
    /// The admission's decision does not re-read from its two ratios.
    Decision,
    /// The recomputed `θ′`, publication or committed reach is not the admitted one.
    Candidate,
}

/// The gauge-normalized cells of one face, `(n_c − n_max, k_c)` for every class, `n_max` the
/// largest carry VALUE at the station, as [`Face`] normalizes (no argmax class is read). The
/// unresolved fibre is never read.
fn gauge(face: &Face) -> Option<Vec<(BigInt, u64)>> {
    let top = face.cells().iter().map(|cell| &cell.carry).max()?;
    Some(
        face.cells()
            .iter()
            .map(|cell| (&cell.carry - top, cell.phase))
            .collect(),
    )
}

/// [definition; agent-inferred, October 9; Lean `HNN/FiniteDecrease.witness_code_eq`] **The exact
/// reading-identity witness**: at every compared station the grain `L`, the target class, the
/// target phase and the branch are the same, and every class's gauge-normalized cell
/// `(n_c − n_max, k_c)` is equal. Equal inputs give equal exact code expressions
/// (`log₂ Z − (n_c − n_max) − k_c/L`, `Z = Σ_d 2^(n_d − n_max) θ^(k_d)`). The fibre is never read as a
/// value, and identical enclosure endpoints alone never count as equality.
pub(crate) fn reading_identity(producing: &HolonRatio, candidate: &HolonRatio) -> bool {
    if producing.stations() != candidate.stations()
        || producing.phases().len() != candidate.phases().len()
    {
        return false;
    }
    producing
        .stations()
        .iter()
        .zip(producing.phases().iter().zip(candidate.phases()))
        .all(|(&station, (ours, theirs))| {
            let (Some(face), Some(other)) = (
                producing.faces().faces.get(station),
                candidate.faces().faces.get(station),
            ) else {
                return false;
            };
            face.grain() == other.grain()
                && ours.target == theirs.target
                && ours.target_phase == theirs.target_phase
                && ours.branch == theirs.branch
                && gauge(face) == gauge(other)
        })
}

/// [definition; agent-inferred, October 9; the held-carry record §5b] **The reading-identity
/// witness of a receiving face ratio**: the same compared stations, and at every compared station
/// the same grain and gauge-normalized cells `(n_c − n_max, k_c)` on both the produced and the
/// observed face. `ReceivingFaceRatio::code_length` reads exactly these inputs: the produced class
/// codes `log₂ Z − (n_c − n_max) − k_c/L`, weighted by the observed odometer masses
/// `2^(n_c)(L + k_c)/Σ_d 2^(n_d)(L + k_d)`, which a common carry shift leaves unchanged. Equal inputs
/// therefore give equal exact code expressions. The phases are not code inputs; the excess reads them,
/// and the admission compares the excesses. Identical enclosure endpoints alone never count, and the
/// fibre is never read as a value.
pub(crate) fn receiving_reading_identity(
    producing: &crate::hnn::ratio::ReceivingFaceRatio,
    candidate: &crate::hnn::ratio::ReceivingFaceRatio,
) -> bool {
    if producing.stations() != candidate.stations() {
        return false;
    }
    let same = |face: Option<&Face>, other: Option<&Face>| match (face, other) {
        (Some(face), Some(other)) => {
            face.grain() == other.grain() && gauge(face).is_some() && gauge(face) == gauge(other)
        }
        _ => false,
    };
    producing.stations().iter().all(|&station| {
        same(
            producing.faces().faces.get(station),
            candidate.faces().faces.get(station),
        ) && same(
            producing.observed().get(station).and_then(Option::as_ref),
            candidate.observed().get(station).and_then(Option::as_ref),
        )
    })
}

/// [definition; agent-inferred, October 9; Lean `HNN/FiniteDecrease.admission_sound`] **The
/// admission**: with `L`, `L′` the producing and candidate code enclosures and `X`, `X′` their exact
/// phase excesses, admit iff `upper(L′) < lower(L)` and `X′ ≤ X`
/// ([`strictly_better`]`(L, L′)`), or the witness holds and `X′ < X`. Everything else refuses,
/// typed: `X′ > X`, the candidate's code strictly above, identical endpoints without the witness,
/// overlap, and an unchanged witnessed reading.
pub(crate) fn decide(
    code: &ExactInterval,
    excess: &Rat,
    candidate_code: &ExactInterval,
    candidate_excess: &Rat,
    witness: bool,
) -> Result<Admitted, AdmissionRefusal> {
    if candidate_excess > excess {
        return Err(AdmissionRefusal::PhaseWorse);
    }
    if strictly_better(code, candidate_code) {
        return Ok(Admitted::Classical);
    }
    if witness {
        return if candidate_excess < excess {
            Ok(Admitted::Phase)
        } else {
            Err(AdmissionRefusal::Unchanged)
        };
    }
    if strictly_better(candidate_code, code) {
        return Err(AdmissionRefusal::CodeWorse);
    }
    if candidate_code == code {
        return Err(AdmissionRefusal::EqualEndpoints);
    }
    Err(AdmissionRefusal::Overlap)
}

/// [definition; agent-inferred, October 10; the held-carry record §7] **The admission over several
/// waves**: one candidate read at each admitted wave's prospect ([`decide`] per wave). Admitted only
/// when every wave is admitted or exactly unchanged (the witness with an equal excess) and at least
/// one is admitted; `Classical` when any wave's code strictly improved. The first other refusal is
/// returned; all unchanged is `Unchanged`.
pub(crate) fn decide_over(
    decisions: &[Result<Admitted, AdmissionRefusal>],
) -> Result<Admitted, AdmissionRefusal> {
    let mut admitted = None;
    for decision in decisions {
        match decision {
            Ok(Admitted::Classical) => admitted = Some(Admitted::Classical),
            Ok(Admitted::Phase) => {
                admitted.get_or_insert(Admitted::Phase);
            }
            Err(AdmissionRefusal::Unchanged) => {}
            Err(refusal) => return Err(*refusal),
        }
    }
    admitted.ok_or(AdmissionRefusal::Unchanged)
}

/// The admission read from two evaluated ratios: their code enclosures, exact excesses and the
/// reading-identity witness ([`decide`]).
pub(crate) fn admit(producing: &HolonRatio, candidate: &HolonRatio) -> Result<Admitted, LandingRefusal> {
    let witness = reading_identity(producing, candidate);
    decide(
        &producing.code_length()?,
        &producing.excess(),
        &candidate.code_length()?,
        &candidate.excess(),
        witness,
    )
    .map_err(LandingRefusal::Admission)
}

impl ContactCut {
    /// The landing of this cut's comparison (see [`Word::compare_contacts_landing`]).
    #[allow(clippy::too_many_arguments)]
    fn land(
        &self,
        field: &Field,
        deposit: &Deposit,
        ratio: &HolonRatio,
        read: &ComparedRead,
        opening: &WordOpening,
        (receiver, declaration): (usize, &ReceiverDeclaration),
        (targets, compared): (&Encoded, &[bool]),
        (declared, candidate): (&mut Option<DeclaredExponents>, &mut Option<LandingCandidate>),
    ) -> Result<FiniteDecrease, LandingRefusal> {
        if self.recording.is_some() {
            return Err(LandingRefusal::RecordedBoundary);
        }
        if self.held {
            return Err(LandingRefusal::HeldVariation);
        }
        // Scope: the Word's own opening, Rest at zero or a received carry with nothing absorbed at
        // the carry's ticks; the candidate re-enters it through `θ′` (module header).
        if self.opening.as_ref() != Some(opening) {
            return Err(LandingRefusal::Opening);
        }
        let own_clock = match opening {
            WordOpening::Rest => self.opened_at == 0,
            WordOpening::Received { carry, absorption: Absorption::Nothing } => {
                carry.ticks == self.opened_at
            }
            WordOpening::Received { absorption: Absorption::Complete, .. } => false,
        };
        if !own_clock {
            return Err(LandingRefusal::Opening);
        }
        if self.operands.lattice().is_some()
            || self.operands.rings().iter().any(|ring| ring.chart().is_some())
            || self.operands.contacts().iter().any(|contact| contact.chart().is_some())
        {
            return Err(LandingRefusal::ChartedOperands);
        }
        if !contact_only(deposit) {
            return Err(LandingRefusal::ContactOnly);
        }
        if ratio.stations().is_empty() || deposit.factors().is_empty() {
            return Err(LandingRefusal::Unconstrained);
        }
        // The declared step, produced by the native deposit law at its first reach.
        let reach = deposit.reach().ok_or(HnnError::MissingReach)?;
        let spans = super::finite_gain::FiniteContactSpans::of(&self.operands, self.opened_at, reach)?
            .holding(self.held_displacements());
        let exponents = self
            .producing
            .first_reach(deposit, &spans)?
            .map_err(LandingRefusal::Declared)?;
        *declared = Some(exponents.clone());
        let (theta, publication, committed) = self
            .producing
            .deposited_with_contact_spans_at(deposit, &spans, &exponents)?
            .map_err(LandingRefusal::Declared)?;
        // The transient candidate Word: its own producer, the same opening entered through `θ′`
        // (Rest, or the carry crossed at held momentum; a momentum `θ′` cannot hold refuses), the
        // same source, the same junction steps, receiver, targets and mask.
        let (mut word, _) = Word::open_source_exact_received(
            field,
            &theta,
            &read.current,
            Arc::clone(&read.source),
            opening,
        )?;
        word.run(read.ticks)?;
        let (phases, faces) = word.contact_receiving(receiver)?;
        if phases != read.phases {
            return Err(LandingRefusal::Passage);
        }
        let candidate_ratio =
            HolonRatio::compare_partition(faces, &read.classes, &read.target_phases, compared)?;
        let support = word
            .native_source
            .as_ref()
            .map(|(_, _, _, support)| support.clone())
            .ok_or(HnnError::Realization {
                what: "the candidate Word keeps its source producer",
            })?;
        // Its end and absolute tick, captured before the Word is dropped.
        let end = word.contact_cut()?;
        if end.opened_at != self.opened_at || end.next_tick != self.next_tick {
            return Err(LandingRefusal::Passage);
        }
        let read_candidate = LandingCandidate {
            declared: exponents,
            theta,
            publication,
            committed,
            ratio: candidate_ratio,
            support,
            end: end.change,
            tick: end.next_tick,
        };
        *candidate = Some(read_candidate.clone());
        if read_candidate.support != self.opening_support {
            return Err(LandingRefusal::Support);
        }
        let admitted = admit(ratio, &read_candidate.ratio)?;
        Ok(FiniteDecrease {
            producing: self.producing.clone(),
            source: Arc::clone(&self.source),
            opening: opening.clone(),
            support: self.opening_support.clone(),
            change: self.change.clone(),
            opened_at: self.opened_at,
            next_tick: self.next_tick,
            deposit: deposit.clone(),
            receiver,
            declaration: declaration.clone(),
            targets: targets.clone(),
            compared: compared.to_vec(),
            ratio: ratio.clone(),
            candidate: read_candidate,
            admitted,
        })
    }

    /// Every binding of an admission against this cut's own, typed ([`BindingRefusal`]).
    fn binds(
        &self,
        admission: &FiniteDecrease,
        source: &Arc<SourceMoment>,
        deposit: &Deposit,
    ) -> Result<(), LandingRefusal> {
        if self.recording.is_some() {
            return Err(LandingRefusal::RecordedBoundary);
        }
        if self.held {
            return Err(LandingRefusal::HeldVariation);
        }
        let Some(landing) = &self.landing else {
            return Err(LandingRefusal::Binding(BindingRefusal::ForeignCut));
        };
        let refuse = |refusal: BindingRefusal| -> Result<(), LandingRefusal> {
            Err(LandingRefusal::Binding(refusal))
        };
        if admission.producing != self.producing {
            return refuse(BindingRefusal::Producing);
        }
        if !Arc::ptr_eq(&admission.source, &self.source)
            || !Arc::ptr_eq(source, &self.source)
            || *admission.source != *self.source
        {
            return refuse(BindingRefusal::Source);
        }
        if admission.opening != landing.opening || self.opening.as_ref() != Some(&landing.opening) {
            return refuse(BindingRefusal::Opening);
        }
        if admission.support != self.opening_support
            || admission.candidate.support != self.opening_support
        {
            return refuse(BindingRefusal::Support);
        }
        if admission.change != self.change
            || admission.opened_at != self.opened_at
            || admission.next_tick != self.next_tick
        {
            return refuse(BindingRefusal::Cut);
        }
        if &admission.deposit != deposit || self.deposit.as_ref() != Some(deposit) {
            return refuse(BindingRefusal::Deposit);
        }
        if admission.receiver != landing.receiver || admission.declaration != landing.declaration {
            return refuse(BindingRefusal::Receiver);
        }
        if admission.targets != landing.targets {
            return refuse(BindingRefusal::Targets);
        }
        if admission.compared != landing.compared {
            return refuse(BindingRefusal::Mask);
        }
        if admission.ratio != landing.ratio {
            return refuse(BindingRefusal::Ratio);
        }
        if admission.candidate.tick != self.next_tick {
            return refuse(BindingRefusal::Tick);
        }
        Ok(())
    }
}

#[cfg(test)]
mod recorded_cut_tests {
    use super::*;
    use crate::hnn::constitution::Lattice;
    use crate::hnn::ring::ResonatorMaterial;
    use crate::hnn::tests::{learning, support};
    use crate::hnn::wave::MatchedWave;
    use crate::ratio::rat;

    #[test]
    fn a_full_tick_native_contact_cut_keeps_its_recording_and_refuses_a_terminal_junction() {
        for field in [support::small_field(&[2, 2], vec![support::contact(0, 1, 1, 0)], 1),
            support::small_field(&[2, 2], vec![support::contact(0, 1, 1, 0)], 1).with_exact_word()] {
            let width = field.ring(0).width();
            let identity = ExactRatMatrix::identity(width).unwrap();
            let theta = learning::generic(&field, 81).with_ring_resonator(&field, 0,
                ResonatorMaterial::new(identity.clone(), identity,
                    ExactRatMatrix::zero(width, width).unwrap(), None).unwrap()).unwrap();
            let current = Current::at_rest(&field);
            let source = Arc::new(SourceMoment::open_with(&field, &current, &theta).unwrap());
            let mut charts = Charts::new();
            let (mut word, opening) = Word::open_source_received_recorded(&field, &theta,
                &current, source.clone(), &mut charts, &WordOpening::Rest,
                RecordingOpening::Bind { ring: 0, coordinate: 0, lattice: Some(Lattice::new(32)) }).unwrap();
            assert!(opening.closes());
            let law = word.operands().resonators()[0].as_ref().unwrap();
            let wave = MatchedWave::new(law.admittance().clone(), law.hop().clone(),
                vec![rat(1, 7), rat(2, 9), -rat(3, 11), rat(4, 13)]).unwrap();
            for sample in 0..3 { word.receive_recorded(&wave, sample).unwrap(); }
            let end = word.recording_carry().unwrap();
            let cut = word.contact_cut().unwrap();
            assert_eq!(cut.recording_carry(), Some(&end));
            assert_eq!(cut.next_tick(), 3);
            let mut next = cut.continue_free(&field, &current, &source).unwrap();
            assert!(next.is_recorded());
            assert_eq!(next.recording_carry().unwrap(), end);
            assert_eq!(next.change().unwrap(), *cut.change());
            let rides = Rides::of(&next).unwrap();
            let declaration = next.recording.take();
            assert!(!rides.binds(&next), "a recorded conditional operator is another producing law");
            next.recording = declaration;
            assert!(rides.binds(&next));
            let before = next.recording_carry().unwrap();
            assert!(next.tick().is_err(), "no pressure may be invented at a recorded continuation");
            assert_eq!(next.recording_carry().unwrap(), before);
            next.receive_recorded(&wave, 3).unwrap();
            assert_eq!(next.recording_carry().unwrap().ticks(), 4);
            assert!(word.last_junction().is_err(), "a native full-tick future cannot enter the old terminal-junction release");
            assert!(word.contact_cut().is_ok(), "terminal refusal preserves the actual complete native point");
            assert_eq!(word.recording_carry().unwrap(), end);
            let mut wrong = cut;
            let [u, w] = end.state();
            wrong.recording = Some(RecordingCarry::restored(end.ring(), end.coordinate(),
                end.ticks() + 1, end.lattice(), end.operands().clone(),
                [u.to_vec(), w.to_vec()], end.remainders().clone()));
            assert!(wrong.continue_free(&field, &current, &source).is_err());
        }
    }
}

/// [definition; agent-inferred, October 9; the held-carry record §3] **One contact-material
/// direction**: the derivatives `δC`, `δK`, `δD` of one contact's forms along a declared parameter
/// direction, in the contact's own coordinates. A factor direction `H` of `C = c cᵀ` reads
/// `δC = H cᵀ + c Hᵀ`; `D` is analogous, and `K = b Σ bᵀ` reads `δK = H Σ bᵀ + b Σ Hᵀ` at the
/// declared signature. The finite factor move's `H Σ Hᵀ` is not a tangent term. `None` is a form the
/// direction leaves fixed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MaterialDirection {
    pub contact: usize,
    pub storage: Option<ExactRatMatrix>,
    pub stiffness: Option<ExactRatMatrix>,
    pub dissipation: Option<ExactRatMatrix>,
}

impl MaterialDirection {
    /// **The direction of one raw Gram-factor coordinate** (`word::variation::coordinate_forms`):
    /// its family's form derivative, the other two forms fixed.
    pub fn of_coordinate(
        field: &Field,
        theta: &Constitution,
        coordinate: &super::variation::ContactCoordinate,
    ) -> Result<Self, HnnError> {
        let [storage, stiffness, dissipation] =
            super::variation::coordinate_forms(field, theta, coordinate)?;
        Ok(Self {
            contact: coordinate.contact,
            storage: (coordinate.family == 0).then_some(storage),
            stiffness: (coordinate.family == 1).then_some(stiffness),
            dissipation: (coordinate.family == 2).then_some(dissipation),
        })
    }

    /// The three form derivatives `[δC, δK, δD]` at the contact's width, a fixed form zero.
    fn forms(&self, width: usize) -> Result<[ExactRatMatrix; 3], HnnError> {
        let form = |f: &Option<ExactRatMatrix>| match f {
            Some(f) => Ok(f.clone()),
            None => ExactRatMatrix::zero(width, width),
        };
        Ok([
            form(&self.storage)?,
            form(&self.stiffness)?,
            form(&self.dissipation)?,
        ])
    }
}

/// [definition; agent-inferred, October 9; the held-carry record §3, eqs. (1)–(3)] **A contact
/// material's forward tangent, carried beside a Word**: `χ = ∂x/∂θ · H`, the change of the Word's
/// whole state along one material direction, of the change's own shape.
///
/// - **Within the Word** (eq. 2): `χ_(k+1) = T_k χ_k + b_(a,k)`, where `T_k` is the tick's full
///   fixed-operand state map ([`crate::hnn::prediction::physical_signed_tick`]) and `b_(a,k)` the
///   transit's variation at the direction's forms with zero state variation
///   (`propagation::transit_variation`). Both are [`ExecutedTick::contact_variation`], the one tick
///   law it shares with the held contact variation's columns. The start state `(u_k, w_k)` and
///   midpoint `ω_k` are the Word's own passage record.
/// - **At the opening:** `χ_0 = 0`, the held, parameter-independent opening.
/// - **Across the passage boundary** (eq. 3, [`Self::opened`]): the linear part of
///   [`ReceptionCarry::crossed`] (the arriving waves transmitted at `2G_old/(G_old + G_new)`; the
///   contact and resonator states as carried, because for the same material on both sides the two
///   `δC w` terms cancel, singular `C` included) and every source ring's storage replaced (`Π_int`).
///   No contact factor enters the source opening.
///
/// - **At the encounter's own compared stations** (the held-carry record §3d): the participation
///   anchor is linear in the change at the junction's fixed weights, so the receiving ring's anchor
///   tangent is `δv = ŵ_s δs + Σ_a ŵ_a δa`, and the read `R P^τ v` (`τ` the receiving ring's integer
///   lift, which no first variation moves) has tangent `R P^τ δv`. Where the World is located with a
///   declared face, the World's observed face, affine in its state, has tangent
///   `C_S δψ_S + C_R δψ_R`. [`Self::comparison_credit`] pairs both with the encounter's own covector.
///
/// It retains no Word, event or trajectory: `χ` is overwritten at each tick. The scope is an exact,
/// unsplit Word on fixed operands with nothing deposited or released between the two Words; a
/// lattice Word, a deposited parameter or a nonlinear passage owes its own differential and is
/// refused or out of scope.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MaterialTangent {
    direction: MaterialDirection,
    /// The producing material commit the direction is based at.
    commit: u64,
    /// The Word's opening tick and the full ticks the tangent has followed.
    opened_at: usize,
    ticks: usize,
    tangent: EndChange,
    /// The World port, where the Word meets a participating World: the source ring and the World's
    /// own state tangent `ψ` (its extent's coordinates). `None` for a Word with no World.
    port: Option<(usize, Vec<Rat>)>,
    /// The tangent's reading at each compared station of its own encounter, bounded by the
    /// receiver's aperture and consumed by that encounter's comparison.
    stations: Vec<StationTangent>,
    /// The direction's contact's executed forms `(C, K, D)` at the opening it was based on: a
    /// continuation crosses only into a Word whose contact material is the same.
    forms: [ExactRatMatrix; 3],
    /// The applied source wave of the encounter the tangent rides (its control's identity), bound at
    /// that encounter's execution; empty before.
    source: Vec<Rat>,
    /// The held opening the tangent started from: its producing commit and opening tick. A
    /// continuation keeps it, so a chain of observations names the one opening it descends from.
    origin: (u64, usize),
    /// The Word this tangent rides (its field, fixed operands and source), bound at the held opening
    /// or the rebinding: every method that is handed a Word refuses another one.
    rides: Rides,
}

/// [definition; agent-inferred, October 11] **The producing context of the Word a tangent rides**: its
/// field and fixed operands by value (so the contact material `C, K, D`, the junction weights, the pump
/// and the tick are the Word's), the producing material's commit, the current it was opened at and
/// the opening it was entered on (all by value), and the weak identity of its source moment, which
/// keeps no source alive. A Word with no declared producer or source (a raw chart opener) has no
/// such context and is refused, never treated as equal to another raw Word. A re-run of the same unrun
/// Word (the coupled prospective passage's) copies the opening, the operands, the producer and the
/// opening, so it is the same Word for the tangent; a Word of the same shape with changed material,
/// commit, current, opening, field or source is another one. A tangent never advances along a
/// context it was not opened on. The recording declaration is part of that producing law:
/// replacing a loaded incident wave by an exterior pressure changes its conditional operator.
#[derive(Clone, Debug)]
pub(crate) struct Rides {
    field: Field,
    operands: Operands,
    commit: u64,
    current: Current,
    opened_on: Option<WordOpening>,
    recording: Option<(usize, usize, Option<Lattice>, RecordingInputKind)>,
    source: std::sync::Weak<crate::hnn::moment::SourceMoment>,
}

impl PartialEq for Rides {
    fn eq(&self, other: &Self) -> bool {
        self.field == other.field
            && self.operands == other.operands
            && self.commit == other.commit
            && self.current == other.current
            && self.opened_on == other.opened_on
            && self.recording == other.recording
            && self.source.ptr_eq(&other.source)
    }
}

impl Eq for Rides {}

impl Rides {
    /// The context of `word`, refused when it declares no producer and source.
    pub(crate) fn of(word: &Word<'_>) -> Result<Self, HnnError> {
        let (theta, current, moment, _) =
            word.native_source.as_ref().ok_or(HnnError::Unadmitted {
                reason: "a material tangent follows a Word with a declared producer and source: its material commit, current and source moment",
            })?;
        Ok(Self {
            field: word.field.clone(),
            operands: word.operands.clone(),
            commit: theta.commit(),
            current: current.clone(),
            opened_on: word.opened_on.clone(),
            recording: word.recording.as_ref().map(|recording|
                (recording.ring, recording.coordinate, recording.lattice, recording.kind)),
            source: Arc::downgrade(moment),
        })
    }

    pub(crate) fn binds(&self, word: &Word<'_>) -> bool {
        let Some((theta, current, moment, _)) = &word.native_source else {
            return false;
        };
        *word.field == self.field
            && word.operands == self.operands
            && theta.commit() == self.commit
            && *current == self.current
            && word.opened_on == self.opened_on
            && word.recording.as_ref().map(|recording|
                (recording.ring, recording.coordinate, recording.lattice, recording.kind)) == self.recording
            && self.source.ptr_eq(&Arc::downgrade(moment))
    }
}

/// [definition; agent-inferred, October 9] **The tangent at one compared station** of the encounter
/// that carried it: the receiving anchor's tangent `δv`, the produced logits' tangent `R P^τ δv` once
/// read, and the observed face's tangent through the located key's declared face (`None` when the
/// key declares no face: the World's face is then not located).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StationTangent {
    pub station: usize,
    pub anchor: Vec<Rat>,
    pub produced: Option<Vec<Rat>>,
    pub observed: Option<Vec<Rat>>,
}

/// [definition; agent-inferred, October 9; the held-carry record §3d] **The first variation of the
/// encounter's own comparison** along one material direction, as its series. With `g_j` the
/// comparison's covector at station `j` (`ReceivingFaceRatio::covector`: real entries `p̃ − q̃`,
/// imaginary entries `−q̃ (φ_q − φ_p)/2`):
/// - `magnitude = Σ_j ⟨Re g_j, δℓ_p,j⟩`, the produced real logits against the smooth score at the
///   grain representative;
/// - `produced_phase = Σ_j ⟨Im g_j, δℓ_p,j⟩`, the produced phases;
/// - `observed_phase = −Σ_j ⟨Im g_j, δℓ_q,j⟩`, the observed phases: the phase term reads only the
///   gap `φ_q − φ_p`, so the target's covector is the produced one's negative.
///
/// The observed masses `q̃` are the World face's reading at its grain, constant inside its cell, so
/// they contribute no first variation; a finite step that moves the target across a cell boundary is
/// a jump the landing must re-read, not a tangent.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ComparisonCredit {
    pub magnitude: Rat,
    pub produced_phase: Rat,
    pub observed_phase: Rat,
}

impl ComparisonCredit {
    /// The series' sum: the directional derivative of the comparison's smooth score.
    pub fn total(&self) -> Rat {
        &(&self.magnitude + &self.produced_phase) + &self.observed_phase
    }
}

impl MaterialTangent {
    /// **The tangent at a held opening** (`χ_0 = 0`) of an exact, unrun Word, along `direction`,
    /// based at the producing material `commit`.
    pub fn held_opening(
        word: &Word<'_>,
        commit: u64,
        direction: MaterialDirection,
    ) -> Result<Self, HnnError> {
        // The tick law is a homogeneous linear transport only under the quadratic support the held
        // variation enforces ([`super::variation::admit`]): a charted, split or saturating law owes
        // its own differential and is refused.
        super::variation::admit(word.operands())?;
        if word.ticks() != 0 {
            return Err(HnnError::Unadmitted {
                reason: "a material tangent opens with its Word, before any junction step",
            });
        }
        // It follows each tick through the Word's record of it, which a live Word does not keep.
        if !word.keeps_record() {
            return Err(HnnError::Unadmitted {
                reason: "a material tangent follows a recording Word; a live Word keeps no tick record",
            });
        }
        let rides = Rides::of(word)?;
        if rides.commit != commit {
            return Err(HnnError::Unadmitted {
                reason: "a material tangent is based at the producing material commit of its Word",
            });
        }
        let contacts = word.operands().contacts();
        let contact = contacts
            .get(direction.contact)
            .ok_or(HnnError::Unadmitted {
                reason: "a material direction names a contact of the Word",
            })?;
        let width = contact.width();
        for form in [
            &direction.storage,
            &direction.stiffness,
            &direction.dissipation,
        ]
        .into_iter()
        .flatten()
        {
            if form.rows() != width || form.columns() != width {
                return Err(HnnError::Shape {
                    what: "a material direction's form derivative (the contact's width)",
                    expected: width,
                    found: form.rows(),
                });
            }
        }
        let (c, k, d) = contact.forms();
        let forms = [c.clone(), k.clone(), d.clone()];
        let opening = word.change()?;
        let zero = |v: &Vec<Rat>| vec![Rat::zero(); v.len()];
        let tangent = EndChange {
            storage: opening.storage.iter().map(zero).collect(),
            arrivals: opening
                .arrivals
                .iter()
                .map(|[g, h]| [zero(g), zero(h)])
                .collect(),
            states: opening
                .states
                .iter()
                .map(|[u, w]| [zero(u), zero(w)])
                .collect(),
            resonators: opening
                .resonators
                .iter()
                .map(|state| state.as_ref().map(|[u, w]| [zero(u), zero(w)]))
                .collect(),
            resonator_phases: opening.resonator_phases.clone(),
        };
        Ok(Self {
            direction,
            commit,
            opened_at: word.opened_at(),
            ticks: 0,
            tangent,
            port: None,
            stations: Vec::new(),
            forms,
            source: Vec::new(),
            origin: (commit, word.opened_at()),
            rides,
        })
    }

    /// [definition; agent-inferred, October 9; the held-carry record §6] **The tangent continued
    /// into the next encounter**: eq. (3)'s crossing `χ_open = Π_int B_ref χ_carry` of this tangent's
    /// carry into the next opening, with the World's state tangent `ψ` carried as it is (the World's
    /// state persists between encounters), and the station readings cleared. The continued tangent is
    /// rebound to the next Word at its opening ([`Self::rebind`]); until then it carries the commit it
    /// was based at.
    pub fn continued(
        &self,
        carry: &ReceptionCarry,
        conductances: &[Rat],
        field: &Field,
    ) -> Result<Self, HnnError> {
        Ok(Self {
            direction: self.direction.clone(),
            commit: self.commit,
            opened_at: carry.ticks,
            ticks: 0,
            tangent: self.opened(carry, conductances, field)?,
            port: self.port.clone(),
            stations: Vec::new(),
            forms: self.forms.clone(),
            source: Vec::new(),
            origin: self.origin,
            rides: self.rides.clone(),
        })
    }

    /// [definition; agent-inferred, October 10; the held-carry record §7g] **A state tangent**: the
    /// passage's change along a change `χ₀` of its opening state and `ψ₀` of the World's state across
    /// `ring`'s port, with no material direction. The tick law's material term vanishes, so it carries
    /// the passage's linear part alone (`χ_(k+1) = T_k χ_k`, eq. 2). `contact` names the contact whose
    /// executed forms its crossings compare. `χ₀` has the opening change's own shape.
    pub fn state_seed(
        word: &Word<'_>,
        commit: u64,
        contact: usize,
        chi: EndChange,
        psi: Vec<Rat>,
        ring: usize,
    ) -> Result<Self, HnnError> {
        let direction = MaterialDirection {
            contact,
            storage: None,
            stiffness: None,
            dissipation: None,
        };
        let mut tangent = Self::held_opening(word, commit, direction)?;
        let shaped = chi.storage.len() == tangent.tangent.storage.len()
            && chi
                .storage
                .iter()
                .zip(&tangent.tangent.storage)
                .all(|(a, b)| a.len() == b.len())
            && chi.arrivals.len() == tangent.tangent.arrivals.len()
            && chi.states.len() == tangent.tangent.states.len()
            && chi.resonators.len() == tangent.tangent.resonators.len();
        if !shaped {
            return Err(HnnError::Unadmitted {
                reason: "a state tangent's opening change has the Word's own shape",
            });
        }
        let phases = tangent.tangent.resonator_phases.clone();
        tangent.tangent = EndChange {
            resonator_phases: phases,
            ..chi
        };
        tangent.port = Some((ring, psi));
        Ok(tangent)
    }

    /// [definition; agent-inferred, October 10; the held-carry record §7b] **The opening's own
    /// tangent where a Word opens on a carry crossed into this material at held momentum**
    /// (`ReceptionCarry::crossed`, `C′ w′ = π`): at fixed carried momentum `π`, a storage direction
    /// `δC` at the direction's contact `a` moves the opening rate by `δw_a`, with
    /// `C_a δw_a = −δC w_a` (the preimage the crossing's own law takes, `held_rate`), where `w_a` is
    /// the rate the Word opened with. The conductances are the rings' (`G_a = 2^(n_a) Y_a`), so the
    /// carried waves do not move; a stiffness or dissipation direction moves nothing at the opening.
    /// Call on a fresh held opening, before any tick.
    pub fn crossed_at_held_momentum(mut self, word: &Word<'_>) -> Result<Self, HnnError> {
        if self.ticks != 0 {
            return Err(HnnError::Unadmitted {
                reason: "the opening's crossing tangent is read at the opening, before any tick",
            });
        }
        self.rides_word(word)?;
        let Some(delta) = &self.direction.storage else {
            return Ok(self);
        };
        let a = self.direction.contact;
        let opening = word.change()?;
        let rate = &opening
            .states
            .get(a)
            .ok_or(HnnError::Unadmitted {
                reason: "a storage direction names a contact of its Word",
            })?[1];
        let target: Vec<Rat> = delta.apply(rate)?.into_iter().map(|x| -x).collect();
        if target.iter().all(Zero::is_zero) {
            return Ok(self);
        }
        let (jump, _) = self.forms[0]
            .preimage_fibre(&target)?
            .ok_or(HnnError::HeldMomentum { contact: a })?;
        let state = &mut self.tangent.states[a][1];
        *state = add(state, &jump);
        Ok(self)
    }

    /// **Rebind a continued tangent to the Word it now rides**, before any junction step: the same
    /// opening tick, the same contact material (the executed contact forms unchanged), the change's
    /// own shape, and the Word's producing commit. A receiving publication between the encounters
    /// changes the commit, never the contact; the receiving map stays an exterior control the tangent
    /// does not differentiate.
    pub(crate) fn rebind(&mut self, word: &Word<'_>, commit: u64) -> Result<(), HnnError> {
        let contact = word
            .operands()
            .contacts()
            .get(self.direction.contact)
            .ok_or(HnnError::Unadmitted {
                reason: "a continued tangent names a contact of its next Word",
            })?;
        let (c, k, d) = contact.forms();
        let opening = word.change()?;
        let shaped = opening.storage.len() == self.tangent.storage.len()
            && opening
                .storage
                .iter()
                .zip(&self.tangent.storage)
                .all(|(a, b)| a.len() == b.len())
            && opening.arrivals.len() == self.tangent.arrivals.len()
            && opening.states.len() == self.tangent.states.len();
        super::variation::admit(word.operands())?;
        let rides = Rides::of(word)?;
        if word.opened_at() != self.opened_at
            || word.ticks() != 0
            || !word.keeps_record()
            || [c, k, d] != [&self.forms[0], &self.forms[1], &self.forms[2]]
            || !shaped
            || rides.commit != commit
        {
            return Err(HnnError::Unadmitted {
                reason: "a continued tangent rides the next exact Word from its own opening, on the same contact material and at that Word's producing commit",
            });
        }
        self.commit = commit;
        self.rides = rides;
        Ok(())
    }

    /// Bind the applied source wave of the encounter this tangent rides, at that encounter's
    /// execution.
    pub(crate) fn bind_source(&mut self, wave: &[Rat]) {
        self.source = wave.to_vec();
    }

    /// The applied source wave of the encounter the tangent rode (empty before it rode one).
    pub fn source(&self) -> &[Rat] {
        &self.source
    }

    /// The tangent's World port: its ring and the World state tangent's extent.
    pub fn port(&self) -> Option<(usize, usize)> {
        self.port.as_ref().map(|(ring, world)| (*ring, world.len()))
    }

    /// The same tangent at a World port on `ring`: the World's state tangent starts at `ψ = 0` of
    /// `extent` coordinates, a World state no earlier material moved (a held opening of both).
    pub fn with_port(mut self, ring: usize, extent: usize) -> Self {
        self.port = Some((ring, vec![Rat::zero(); extent]));
        self
    }

    /// **Follow one tick through the World port** (the held-carry record §3, the World-sensitive
    /// tangent): the native tick ([`Self::step`]), then the World's tangent exchange at the port
    /// with the World's charts `ξ⁺ = F ξ + G a`, `b = P ξ + Q a` at that tick's commit,
    /// `δb = P ψ + Q δa`, `ψ ← F ψ + G δa`, where `δa` is the tangent's emitted source storage; the
    /// returned `δb` replaces it, as `Word::return_source_wave` replaces the storage with the actual
    /// reflected wave. Call after the Word's actual return of that tick.
    pub fn step_through_port(
        &mut self,
        word: &Word<'_>,
        f: &ExactRatMatrix,
        g: &ExactRatMatrix,
        p: &ExactRatMatrix,
        q: &ExactRatMatrix,
    ) -> Result<(), HnnError> {
        // The port, the tick and the exchange are all staged; the tangent, the World's tangent and
        // the tick count are published together or not at all.
        let (ring, world) = self.port.as_ref().ok_or(HnnError::Unadmitted {
            reason: "a World-port tangent declares its port",
        })?;
        let ring = *ring;
        // The exchange's full shapes, before anything advances: with `n` the World's extent and `r` the
        // port ring's width, `F` is `n × n`, `G` is `n × r`, `P` is `r × n` and `Q` is `r × r`. A sum of
        // vectors truncates by zip, so an output of the wrong length would silently shrink the World's
        // tangent or the reflected storage.
        let rings = self.tangent.storage.len();
        let width = self
            .tangent
            .storage
            .get(ring)
            .ok_or(HnnError::RingOutside { ring, rings })?
            .len();
        let extent = world.len();
        for (what, matrix, rows, columns) in [
            ("the World exchange F (world × world)", f, extent, extent),
            ("the World exchange G (world × port ring)", g, extent, width),
            ("the World exchange P (port ring × world)", p, width, extent),
            ("the World exchange Q (port ring × port ring)", q, width, width),
        ] {
            if matrix.rows() != rows {
                return Err(HnnError::Shape {
                    what,
                    expected: rows,
                    found: matrix.rows(),
                });
            }
            if matrix.columns() != columns {
                return Err(HnnError::Shape {
                    what,
                    expected: columns,
                    found: matrix.columns(),
                });
            }
        }
        let mut next = self.advanced(word)?;
        let incident = next.storage[ring].clone();
        let reflected = add(&p.apply(world)?, &q.apply(&incident)?);
        let next_world = add(&f.apply(world)?, &g.apply(&incident)?);
        next.storage[ring] = reflected;
        self.tangent = next;
        self.ticks += 1;
        self.port = Some((ring, next_world));
        Ok(())
    }

    /// The World's state tangent `ψ`, where the tangent crosses a World port.
    pub fn world(&self) -> Option<&[Rat]> {
        self.port.as_ref().map(|(_, world)| world.as_slice())
    }

    /// **The anchor tangent** `δv = ŵ_s δs + Σ_a ŵ_a δa` that ring `ring`'s next junction reads: the
    /// participation at the junction's own weights, which a contact-material direction does not move.
    pub fn anchor(&self, word: &Word<'_>, ring: usize) -> Result<Vec<Rat>, HnnError> {
        self.rides_word(word)?;
        let operands = word.operands();
        let storage = self.tangent.storage.get(ring).ok_or(HnnError::RingOutside {
            ring,
            rings: self.tangent.storage.len(),
        })?;
        let incoming: Vec<&[Rat]> = operands
            .incident(ring)
            .iter()
            .map(|&a| self.tangent.arrivals[a][operands.end_slot(a, ring)].as_slice())
            .collect();
        crate::hnn::propagation::participation(operands.weights(ring), storage, &incoming)
    }

    /// **Hold the tangent at a compared station** of its own encounter, at the tick the World's
    /// target face is received: the receiving ring's anchor tangent, and `observed`, the World face's
    /// tangent through the located key (`None` when not located).
    pub fn observe_station(
        &mut self,
        word: &Word<'_>,
        ring: usize,
        station: usize,
        observed: Option<Vec<Rat>>,
    ) -> Result<(), HnnError> {
        if self.stations.iter().any(|held| held.station == station) {
            return Err(HnnError::Unadmitted {
                reason: "a compared station is held once per encounter",
            });
        }
        let anchor = self.anchor(word, ring)?;
        self.stations.push(StationTangent {
            station,
            anchor,
            produced: None,
            observed,
        });
        Ok(())
    }

    /// **Read the held anchor tangents** through the actual read's own linear part `read` (the
    /// receiving map at the read's lift, `δv ↦ R P^τ δv`), after the encounter's reads.
    pub fn read_stations(
        &mut self,
        mut read: impl FnMut(&[Rat]) -> Result<Vec<Rat>, HnnError>,
    ) -> Result<(), HnnError> {
        for held in &mut self.stations {
            held.produced = Some(read(&held.anchor)?);
        }
        Ok(())
    }

    /// The tangent's held stations, in the order they were compared.
    pub fn stations(&self) -> &[StationTangent] {
        &self.stations
    }

    /// **The first variation of the encounter's own comparison** ([`ComparisonCredit`]): every
    /// compared station of `ratio` must be held, read, and located on the World's side.
    pub fn comparison_credit(
        &self,
        ratio: &crate::hnn::ratio::ReceivingFaceRatio,
    ) -> Result<ComparisonCredit, HnnError> {
        let covector = ratio.covector()?;
        let mut credit = ComparisonCredit {
            magnitude: Rat::zero(),
            produced_phase: Rat::zero(),
            observed_phase: Rat::zero(),
        };
        for &station in ratio.stations() {
            let held = self
                .stations
                .iter()
                .find(|held| held.station == station)
                .ok_or(HnnError::Unadmitted {
                    reason: "the comparison credit holds the tangent at every compared station",
                })?;
            let (Some(produced), Some(observed)) = (&held.produced, &held.observed) else {
                return Err(HnnError::Unadmitted {
                    reason: "the comparison credit reads the produced tangent and the located World face's tangent",
                });
            };
            let g = &covector.logits()[station];
            if produced.len() != g.len() || observed.len() != g.len() {
                return Err(HnnError::Shape {
                    what: "a station's logit tangents against its covector",
                    expected: g.len(),
                    found: produced.len().min(observed.len()),
                });
            }
            for class in 0..g.len() / 2 {
                credit.magnitude += &g[2 * class] * &produced[2 * class];
                credit.produced_phase += &g[2 * class + 1] * &produced[2 * class + 1];
                credit.observed_phase -= &g[2 * class + 1] * &observed[2 * class + 1];
            }
        }
        Ok(credit)
    }

    /// The Word handed to a method is the one this tangent rides ([`Rides`]).
    fn rides_word(&self, word: &Word<'_>) -> Result<(), HnnError> {
        if self.rides.binds(word) {
            Ok(())
        } else {
            Err(HnnError::Unadmitted {
                reason: "a material tangent rides the Word it was opened on: its field, operands and source",
            })
        }
    }

    /// The tangent after the Word's next full tick (eq. 2), staged and not yet published: the tick
    /// just executed, the one law of the held columns ([`ExecutedTick::contact_variation`]).
    fn advanced(&self, word: &Word<'_>) -> Result<EndChange, HnnError> {
        self.rides_word(word)?;
        if word.opened_at() != self.opened_at {
            return Err(HnnError::Unadmitted {
                reason: "a material tangent follows the Word it opened with",
            });
        }
        let k = self.ticks;
        if word.recorded()?.get(k).is_none_or(|record| record.rates.is_empty()) {
            return Err(HnnError::Unadmitted {
                reason: "a material tangent follows a full tick the Word has executed, not a last junction",
            });
        }
        // A Word that has run ahead of its tangent would need the earlier ticks' records, which the
        // tangent does not read.
        let tick = word.last_executed().filter(|tick| tick.index == k).ok_or(HnnError::Unadmitted {
            reason: "a material tangent follows each full tick as it executes, never an earlier one",
        })?;
        let a = self.direction.contact;
        let width = word.operands().contacts()[a].width();
        tick.contact_variation(&self.tangent, a, &self.direction.forms(width)?)
    }

    /// **Follow the Word's next full tick** (eq. 2): call after the Word has executed it. All or
    /// none: a refused tick changes neither the tangent nor its tick count.
    pub fn step(&mut self, word: &Word<'_>) -> Result<(), HnnError> {
        let next = self.advanced(word)?;
        self.tangent = next;
        self.ticks += 1;
        Ok(())
    }

    /// The tangent `χ` after the full ticks it has followed: at a Word that ended at a last
    /// junction, the tangent of its reception carry ([`Word::reception_end`]).
    pub fn tangent(&self) -> &EndChange {
        &self.tangent
    }

    pub fn direction(&self) -> &MaterialDirection {
        &self.direction
    }

    pub fn commit(&self) -> u64 {
        self.commit
    }

    /// The opening tick of the Word this tangent rides.
    pub fn opened_at(&self) -> usize {
        self.opened_at
    }

    /// The held opening the tangent started from (its producing commit and opening tick), kept by
    /// every continuation.
    pub fn origin(&self) -> (u64, usize) {
        self.origin
    }

    /// The full ticks the tangent has followed.
    pub fn ticks(&self) -> usize {
        self.ticks
    }

    /// **The tangent at the next opening** (eq. 3): `χ_open = Π_int B_ref χ_carry`, for a Word
    /// opened on `carry` with the same material, whose contacts take `conductances`. The carry must
    /// be the one this tangent followed (its tick).
    pub fn opened(
        &self,
        carry: &ReceptionCarry,
        conductances: &[Rat],
        field: &Field,
    ) -> Result<EndChange, HnnError> {
        if carry.ticks != self.opened_at + self.ticks {
            return Err(HnnError::Unadmitted {
                reason: "a material tangent crosses with the carry of the ticks it followed",
            });
        }
        if conductances.len() != carry.conductances.len()
            || self.tangent.arrivals.len() != conductances.len()
        {
            return Err(HnnError::Shape {
                what: "the next opening's contacts against the carry's",
                expected: carry.conductances.len(),
                found: conductances.len(),
            });
        }
        let mut crossed = self.tangent.clone();
        for (pair, (from, to)) in crossed
            .arrivals
            .iter_mut()
            .zip(carry.conductances.iter().zip(conductances))
        {
            for wave in pair.iter_mut() {
                *wave = transmitted(wave, from, to);
            }
        }
        Ok(interior_of(field, crossed))
    }

    /// **The delayed material credit** `⟨μ_open, χ_open⟩` (eq. 3): the next Word's full returned
    /// opening covector paired with this tangent crossed into its opening.
    pub fn credit(
        &self,
        carry: &ReceptionCarry,
        conductances: &[Rat],
        field: &Field,
        opening: &ChangeCovector,
    ) -> Result<Rat, HnnError> {
        Ok(opening.pairing(&self.opened(carry, conductances, field)?))
    }
}

/// [definition; agent-inferred, October 10; the held-carry record §7b] **Law (6) over several
/// observations: the common descent.** Each observation `o` has a classical gradient `L_o` and a
/// phase gradient `X_o` over one family's entries, and the admission reads each observation's
/// comparison on its own (`decide_over`). The step starts at `−Σ_o L_o` and is projected, exactly,
/// off the span of every gradient it would raise at first order: classical ones first, then phase
/// ones, adding one violated gradient at a time and re-projecting `−Σ_o L_o` until none is raised.
/// The result `d` has `⟨L_o, d⟩ ≤ 0` and `⟨X_o, d⟩ ≤ 0` for every observation, with equality on
/// the projected ones; it is zero when the violated gradients span the start. With one observation
/// it is law (6) exactly: `⟨L, −L⟩ ≤ 0` never violates, and `X` is projected off iff
/// `⟨L, X⟩ < 0`, giving `−L + (⟨L, X⟩/|X|²) X`. When no classical descent is left (the start
/// projects to zero), the descent takes the admission's next term, the phase: for two observations
/// the negated minimum-norm point of their phase gradients' segment, a strict common descent
/// (record §7k); otherwise `−Σ_o X_o` projected the same way. The classical gradients stay
/// constraints.
fn common_descent(classical: &[Vec<Rat>], phase: &[Vec<Rat>]) -> Vec<Rat> {
    let constraints: Vec<&Vec<Rat>> = classical.iter().chain(phase).collect();
    let descent = projected_descent(classical, &constraints);
    if !descent.iter().all(Zero::is_zero) {
        return descent;
    }
    // [agent-inferred, October 10; the held-carry record §7i, §7k] The admission is lexicographic:
    // with no classical descent left, the next term is the phase. The admission reads each
    // observation's phase on its own and refuses any that rises, so the step is a strict common
    // descent of the phases: the negated minimum-norm point of their convex hull (two observations,
    // exact), which lowers every observation's phase at first order. Every classical gradient
    // stays a constraint.
    if phase.len() == 2 {
        let common = minimum_norm_pair(&phase[0], &phase[1]);
        let classical_constraints: Vec<&Vec<Rat>> = classical.iter().collect();
        return projected_descent(&[common], &classical_constraints);
    }
    projected_descent(phase, &constraints)
}

/// The minimum-norm point of the segment `[a, b]`, exact: `λ a + (1 − λ) b` with
/// `λ = clamp(⟨b − a, b⟩ / |b − a|², 0, 1)` (`b` itself when `a = b`).
fn minimum_norm_pair(a: &[Rat], b: &[Rat]) -> Vec<Rat> {
    use num_traits::One;
    let dot = |x: &[Rat], y: &[Rat]| x.iter().zip(y).map(|(p, q)| p * q).sum::<Rat>();
    let difference: Vec<Rat> = b.iter().zip(a).map(|(p, q)| p - q).collect();
    let length = dot(&difference, &difference);
    if length.is_zero() {
        return b.to_vec();
    }
    let mut lambda = dot(&difference, b) / length;
    if lambda < Rat::zero() {
        lambda = Rat::zero();
    }
    if lambda > Rat::one() {
        lambda = Rat::one();
    }
    a.iter()
        .zip(b)
        .map(|(p, q)| &lambda * p + (Rat::one() - &lambda) * q)
        .collect()
}

/// `−Σ start` projected, exactly, off the span of every constraint it would raise at first order,
/// one violated constraint at a time in their order, re-projecting until none is raised.
fn projected_descent(start: &[Vec<Rat>], constraints: &[&Vec<Rat>]) -> Vec<Rat> {
    let width = start.first().map_or(0, Vec::len);
    let dot = |a: &[Rat], b: &[Rat]| a.iter().zip(b).map(|(x, y)| x * y).sum::<Rat>();
    let mut origin = vec![Rat::zero(); width];
    for gradient in start {
        for (s, g) in origin.iter_mut().zip(gradient) {
            *s -= g;
        }
    }
    // An exact orthogonal basis of the projected gradients (Gram–Schmidt over the rationals).
    let mut basis: Vec<Vec<Rat>> = Vec::new();
    let project = |basis: &[Vec<Rat>], v: &[Rat]| -> Vec<Rat> {
        let mut out = v.to_vec();
        for q in basis {
            let coefficient = dot(&out, q) / dot(q, q);
            for (o, x) in out.iter_mut().zip(q) {
                *o -= &coefficient * x;
            }
        }
        out
    };
    let mut used = vec![false; constraints.len()];
    loop {
        let descent = project(&basis, &origin);
        let violated = constraints
            .iter()
            .enumerate()
            .find(|(k, c)| !used[*k] && dot(c, &descent) > Rat::zero());
        let Some((k, c)) = violated else {
            return descent;
        };
        used[k] = true;
        let orthogonal = project(&basis, c);
        if !orthogonal.iter().all(Zero::is_zero) {
            basis.push(orthogonal);
        }
    }
}

/// [definition; agent-inferred, October 9; the held-carry record §5a, §7] **The World-sensitive
/// contact descent of a chain of observations' comparisons**, one factor step per (contact, family),
/// in the admission's own order. Each observation is its tangents (one per coordinate) with its own
/// comparison; a chain's later tangents are the earlier ones continued, and the credits of all
/// observations are read per observation by the common descent ([`common_descent`]), law (6) over
/// several observations (one observation is the October 9 case exactly). The admission is lexicographic: a strict classical improvement with no
/// worse phase excess, or, at an exactly equal code, a smaller excess. For each declared raw
/// Gram-factor coordinate the tangent's comparison credit (5) gives the classical gradient `g_L` (its
/// magnitude part) and the phase gradient `g_X` (its two phase parts). Per family the step is the
/// steepest classical descent that does not raise the phase at first order: `d = −g_L` when
/// `⟨g_L, g_X⟩ ≥ 0`, and otherwise its projection off `g_X`,
/// `d = −g_L + (⟨g_L, g_X⟩ / |g_X|²) g_X` (exact and rational), so `⟨g_X, d⟩ = 0` and
/// `⟨g_L, d⟩ = −|g_L|² + ⟨g_L, g_X⟩²/|g_X|² ≤ 0`. Both bounds hold per family, so they hold for any
/// positive per-family step. A family with `d = 0` contributes no step. Each step keeps the
/// normalization the held contact comparison gives its reached covector: the family's within-Word
/// feature energy and covector scale, read from the last encounter's own composed return (`held`).
/// The first observation's tangents open at a held opening (`χ_0 = 0`). It is a proposal: only the landing's admission moves
/// the material. Refused for a coordinate declared twice, a tangent that does not carry its
/// coordinate's direction, or a family the composed return did not reach.
pub fn world_descent(
    field: &Field,
    theta: &Constitution,
    coordinates: &[super::variation::ContactCoordinate],
    observations: &[(&[MaterialTangent], &crate::hnn::ratio::ReceivingFaceRatio)],
    held: &[crate::hnn::constitution::FactorStep],
) -> Result<Vec<crate::hnn::constitution::FactorStep>, HnnError> {
    if observations.is_empty() {
        return Err(HnnError::Unadmitted {
            reason: "a World-sensitive descent reads at least one observation",
        });
    }
    if let Some((tangents, _)) = observations
        .iter()
        .find(|(tangents, _)| tangents.len() != coordinates.len())
    {
        return Err(HnnError::Shape {
            what: "one material tangent per declared contact coordinate",
            expected: coordinates.len(),
            found: tangents.len(),
        });
    }
    let mut credits = Vec::with_capacity(coordinates.len());
    for (index, coordinate) in coordinates.iter().enumerate() {
        let direction = MaterialDirection::of_coordinate(field, theta, coordinate)?;
        if observations
            .iter()
            .any(|(tangents, _)| tangents[index].direction() != &direction)
        {
            return Err(HnnError::Unadmitted {
                reason: "each material tangent carries its declared coordinate's direction",
            });
        }
        let mut per = Vec::with_capacity(observations.len());
        for (tangents, ratio) in observations {
            let credit = tangents[index].comparison_credit(ratio)?;
            per.push((
                credit.magnitude.clone(),
                &credit.produced_phase + &credit.observed_phase,
            ));
        }
        credits.push(per);
    }
    descent_from_credits(theta, coordinates, &credits, held)
}

/// [definition; agent-inferred, October 10; the held-carry record §7g] **The descent from declared
/// credits**: [`world_descent`]'s law on credits already formed, one `(classical, phase)` pair per
/// observation for each declared coordinate (the cycle's credits are combinations of tangents' credits,
/// not one tangent's). Refused for a coordinate declared twice, unequal observation counts, or a
/// family the held return did not reach.
pub fn descent_from_credits(
    theta: &Constitution,
    coordinates: &[super::variation::ContactCoordinate],
    credits: &[Vec<(Rat, Rat)>],
    held: &[crate::hnn::constitution::FactorStep],
) -> Result<Vec<crate::hnn::constitution::FactorStep>, HnnError> {
    let observations = credits.first().map_or(0, Vec::len);
    if credits.len() != coordinates.len()
        || observations == 0
        || credits.iter().any(|c| c.len() != observations)
    {
        return Err(HnnError::Shape {
            what: "one credit per observation for each declared coordinate",
            expected: coordinates.len(),
            found: credits.len(),
        });
    }
    // Per family, each entry's classical and phase gradients, one pair per observation.
    type Entries = Vec<Vec<Option<Vec<(Rat, Rat)>>>>;
    let mut families: std::collections::BTreeMap<(usize, usize), Entries> =
        std::collections::BTreeMap::new();
    for (coordinate, per) in coordinates.iter().zip(credits) {
        let a = coordinate.contact;
        let factor = [
            theta.contact_storage(a),
            theta.contact_stiffness(a),
            theta.contact_dissipation(a),
        ][coordinate.family];
        let entries = families
            .entry((a, coordinate.family))
            .or_insert_with(|| vec![vec![None; factor.columns()]; factor.rows()]);
        let slot = &mut entries[coordinate.row][coordinate.column];
        if slot.is_some() {
            return Err(HnnError::Unadmitted {
                reason: "a contact coordinate is declared once",
            });
        }
        *slot = Some(per.clone());
    }
    let mut steps = Vec::new();
    for ((a, family), entries) in families {
        let rows = entries.len();
        let columns = entries.first().map_or(0, Vec::len);
        let zero = vec![(Rat::zero(), Rat::zero()); observations];
        let entries: Vec<Vec<(Rat, Rat)>> = entries
            .into_iter()
            .flatten()
            .map(|x| x.unwrap_or_else(|| zero.clone()))
            .collect();
        // Each observation's classical and phase gradients over the family's entries.
        let classical: Vec<Vec<Rat>> = (0..observations)
            .map(|o| entries.iter().map(|e| e[o].0.clone()).collect())
            .collect();
        let phase: Vec<Vec<Rat>> = (0..observations)
            .map(|o| entries.iter().map(|e| e[o].1.clone()).collect())
            .collect();
        let descent = common_descent(&classical, &phase);
        if descent.iter().all(Zero::is_zero) {
            continue;
        }
        let descent = descent.chunks(columns.max(1)).map(<[Rat]>::to_vec).collect();
        steps.push(((a, family), rows, columns, descent));
    }
    steps
        .into_iter()
        .map(|((a, family), rows, columns, descent)| {
            let tag = Family::Factor(family);
            let reached = held
                .iter()
                .find(|s| s.gradient.locus() == Locus::Channel(a) && s.gradient.family() == tag)
                .ok_or(HnnError::Unadmitted {
                    reason: "a World-sensitive descent is normalized by its family's reached within-Word metric",
                })?;
            let gradient = ExactRatMatrix::shaped(rows, columns, descent)?;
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
            Ok(crate::hnn::constitution::FactorStep {
                gradient,
                energy: reached.energy.clone(),
                covector: reached.covector.clone(),
            })
        })
        .collect()
}
