//! **The host reference: the exact implementation of the execution port, and the exposure.**
//!
//! [definition] [`Reference`] implements [`ExecutionPort`] exactly (design (c), "The host
//! reference"). Its [`Resident`] holds the field, the lift point, the receiving parametron's active
//! suffix address ([`ActiveAddress`], shifted at every ingested cell as the lift point is), the
//! constitution, the open moments, the open pending ratios, the staged deposits and the executed
//! charts ([`Charts`]).
//! Every value is in ℚ, in `ℚ(θ)` at a face, or an enclosure read at the exterior, and no float
//! exists. A word carries its inverses as certified lattice charts and its transients on the
//! field's declared lattice with error feedback (the lattice word; [`crate::hnn::chart`]): nothing is
//! rounded away unreported, since every chart's certificate and every released remainder is in the
//! receipts, and every tick's balance closes up to its reported residual within its certified bound.
//!
//! [definition; agent-inferred] **The word's declared precisions** ([`crate::hnn::WordLattice`],
//! coded in [`Field::describe`]), by rule from the finest receiver grain `L_R`, the receiving fan-in
//! `X_w = 2d_R`, the widest local solve `w` and the junction steps `e_max`: the certificate's target
//! `δ = 2^(−D_c)`, `D_c = ⌈log₂(8 L_R X_w w e_max)⌉`; the charts' lattice `L_c = 2D_c`; the
//! transients' lattice `L_w = ⌈log₂(4 L_R X_w e_max s)⌉`, `s = 3` splits a tick. A chart moves one
//! read by at most `1/(4L_R)` over a word (`inverse_chart_deviation`, `executed_adjoint_deviation`
//! with `‖A⁻¹‖∞ ≤ w` by passivity), and the transients by less than `1/(4L_R)`
//! (`feedback_tick_deviation`, at most three splits a tick), so a read moves by less than
//! `1/(2L_R)`, below the grain; the assumptions are `L_ℓ`'s (unit-scale waves) and a non-expansive
//! propagation through the later ticks (the counterfactual bound owed in #62). Campaign 1: `D_c = 19`, `L_c = 38`, `L_w = 15`. Each window
//! warm-starts every chart from the one the resident kept for its operator (a ring's `I − ½K_r`, a
//! contact's `m_a` per conductance carry), refines it by rounded Newton–Schulz steps while its
//! certificate is above the target, and starts cold from the scaled transpose where the warm
//! certificate is above `1/2` (a deposit moves campaign 1's ring elements by 1.4 to 2.3 in the
//! certificate's norm); a chart at an unchanged operator is read again with no step, so a word is a
//! function of the pending ratio's operands, the published constitution and the kept charts.
//!
//! [definition] **The resident's clock law** (design (c), R2 M12). `ingest` stops at the joint
//! clock's carry-out and the resident then refuses further cells until `close_aeon`, which it refuses
//! at any other time. Keys are located only between `close_aeon` and the next ingest, from the crib
//! that closed the aeon: at most the closed aeon's own last cells, already ingested and read
//! (review D1; [`crate::hnn::keys::locate_closing`]). Re-keying moves only `λ`'s phase classes and
//! leaves every open moment untouched.
//!
//! [definition] **The compare's composition** ([`compose`]): the word's return
//! ([`crate::hnn::Word::pull_back`]) is carried to every locus:
//!
//! ```text
//! R        sample (P_R^(τ_R) v_R(e_j), −g_j) per receiving phase                   normal law
//! tree     each target t_j on the paths its address a_j opens, in cell order        landmark tree (`compression::landmark::context`)
//! W_c,g    sample (c_t, −u_t) at each tick of the element's window                  normal law
//! E_g      sample (M_g[c] ν̂(n_g), −P^(c−τ_g) s̄_g(0)) per phase with counts           normal law (ruling B's normalized marginal)
//! f_g      G = (K̄ + K̄ᵀ) f,  K̄ = Σ_t u_t x̄_tᵀ;   slices ∂/∂u_ρ = σ_ρ[(x̄·v)u − (u·v)x̄], ∂/∂v_ρ likewise
//! q_g      the class covector g_σρ = Σ_t Re⟨u_t, A_ρ x̄_t⟩ carried to q by the transpose of q ↦ Δ
//! E_g^(δ)  ∂/∂e_ρ = Σ_c w_ρc h_c,  ∂/∂a_ρ = Σ_c (e_ρ·h_c) Ĉ_c b_ρ, ∂/∂b_ρ likewise, h_c = P^(c−τ) s̄(0),
//!          Ĉ_c = C_g(δ)[c, ·, a_δ] ν̂(N_a) ⊗ e_(a_δ), the indexed normalized column (ruling B)
//! c,b,F    C̄ = Σ 2 r̄ (w − ω)ᵀ,  K̄ = −h Σ r̄ (u + ½hω)ᵀ,  D̄ = −h Σ r̄ ωᵀ;  ∂/∂c = (C̄ + C̄ᵀ) c, …
//! ```
//!
//! each only at loci inside the causal diamond of the source rings and the pending ratio's
//! receiver, and each statistic only over the locus's time-indexed window
//! ([`crate::hnn::retention::Diamond`]).
//!
//! [definition] **The Holarchy and its aeon at the mount.** A mount is the resident's
//! declaration: it certifies that the field at the mounted constitution is a Holarchy that glues
//! (`Field::holarchy`, `Holon::interconnect`'s typed gluing, refused with its defect), and it keeps
//! that Holarchy's parametric orientation ([`crate::holarchy::Holarchy::parametric`], the lift of
//! the rings' joint clock torus) as the complex of every aeon it reads. The resident's aeon is an
//! [`crate::aeon::Aeon`] on it, carried by its opening lift point and read at the boundary through
//! the aeon owners ([`crate::hnn::retention::aeon_readings`]).
//!
//! [definition] **The first law over an aeon** ([`crate::aeon::EnclosedLedger`], Lean
//! `Aeon/Production/FirstLaw.{ledger_telescopes, enclosed_telescopes}`). A compare's code length
//! `ℓ_k(Θ_k)` arrives through the unchanged constitution, an exchange step
//! `ℓ_k(Θ_k) − ℓ_(k−1)(Θ_k)` from the occurrence reached; a deposit re-reads the arrived targets at
//! the successor, a deposition step `ℓ_k(Θ_(k+1)) − ℓ_k(Θ_k)`; a collapse that releases a locus the
//! arrived targets' diamond reads re-reads them, the released part counted as exchange (otherwise
//! the collapse changes no admitted reading, exactly). The steps chain, so they telescope to the
//! aeon's change of code length, and `close_aeon` returns the aeon's balance with the face against
//! the literal beside it.
//!
//! [definition] **The exposure** ([`Reference::expose`], design (d), campaign 1's protocol under
//! prequential scoring): the cut, exactly the field's declared population (so the `n*` guard holds), is
//! read in order, as one stream, into one moment; at each receiving window (an epoch of the cut's
//! cell clock at the receiver's section, `hnn::receiving::ReceivingPhases::windows`; U5) `refine`
//! runs on the moment and `compare` against the window's `A` cells, whose return is then deposited, held-out
//! windows included (prequential: every comparison is scored at the standing before its own
//! deposit, as the online baselines are); then those cells are ingested; the aeon boundary is the joint clock's carry-out,
//! and after it keys are located on the crib that closed the aeon: its last `W_crib` cells, past
//! and already scored, truncated after the last held-out cell so no held-out cell is read (review
//! D1). A deposit whose successor exceeds `B_Θ` is answered by forgetting in the constitution
//! (`Constitution::deposited_within`, the
//! [forgetting record](../../../../research/records/2026-10-11_A_BUDGET_NEVER_STOPS_DEPOSITION_IT_FORGETS_PRECISION_AND_CONFIDENCE_AT_RETAINED_ADDRESSES.md));
//! a deposit no forgetting fits is refused, its window counted in [`Exposure::refused`], and
//! the next window deposits on its own: the budget never stops deposition. A
//! deadline ([`Reference::with_deadline`]) ends the reading after its windows, reported incomplete
//! at the cell it stopped at. Its readout ([`Exposure`]) is design (f)'s measurement, with `Kt`
//! charging the published keys, and beside it, exterior, the host's wall time by phase
//! ([`WallTimes`]).
//!
//! [definition; agent-inferred] **The kept read.** `refine` keeps the word it ran (its operands and
//! per-tick waves without the borrow of its field, `hnn::word::KeptWord`) and the wave's faces it
//! read, in the pending slot, tagged with the commit of the constitution it read them at. `compare`
//! takes them when that commit is still the published one and reads again otherwise (a comparison
//! observed after an update is read through the contemporary constitution); a deposit and a
//! collapse publish a constitution and drop every kept read. A word is a function of the pending
//! ratio's operands, the published constitution and the resident's kept charts (a chart at an
//! unchanged operator is read again with no step), so the kept read is that function's value and
//! the compare returns the same either way (the test
//! `a_compare_returns_the_same_with_and_without_the_refines_kept_read`). The tree part of the
//! combined face is read at compare in either case, at the published constitution and each phase's
//! causal address (the landmark tree, `PendingRatio::against`). The pending ratio still holds operands
//! only (guard 3), the kept word is consumed by its own return (guard 2), and the
//! kept read is not state: the state bits do not count it, and a clone of the resident drops it.
//!
//! [definition; agent-inferred] **The host realization** (CLAUDE.md, the hardware law;
//! `hnn::realization`). Within a method the host runs these regions together on its cores:
//! the work-stealing pool of the `rayon` crate, one task per region, regions nested in regions, each
//! region's own arithmetic on one worker. Every region reads operands no region writes and writes
//! only its own slot; the slots are collected in index order and every reduction runs afterwards in
//! that order, so every value is the serial realization's, which is the same code on one worker
//! (the test `one_worker_and_many_return_the_same_values`).
//!
//! | Where | Regions that run together | Why they commute |
//! |---|---|---|
//! | a word's open (`refine`, `compare`'s read, the deposit's re-read) | the rings' operands, then the contacts', each refining its own chart from its own kept chart; within them, a Gram's rows | each reads its own material (the standings, its own screws) and its own kept chart, and writes its own operands; the refined charts are kept afterwards, by key |
//! | a tick of the word | the junctions, then the elements, then the transits; the rings' and contacts' power terms | a junction reads its own storage, arrivals and anchor remainder, an element its own junction and storage remainder, a transit its two ends' outgoing waves, its own state and its own remainders; the balance terms and the power are summed afterwards in ring, then contact, order |
//! | the receiving read | the receiving epochs; within each, the map's `2\|A\|` rows, then the classes' grain cells | each row and class reads the shared anchor and writes its own logit or cell |
//! | the tree read at compare | the receiving phases, each reading the published tree at its own address through its own working overlay (the window's earlier phases' deposits, built first in cell order by `compression::landmark::context::Landmarks::window`; run together by `hnn::receiving::window_faces`) | the published tree and every overlay are read, never written, until the deposit |
//! | the faces and the Holon ratio | the receiving phases' faces, then their ratios and code lengths | each reads its own read and target |
//! | the compare phase ([`compare_phase`], campaign 2) | the tree face at the grain's code lengths (its phases together), beside the receiver's population's score, the target phases, the Holon ratio and its covector (the population's steps in cell order inside) | both read the shared immutable faces and targets and write their own readings |
//! | `pull_back` | per step in reverse, the junctions at their recorded anchors, then the elements (each through its executed chart's transpose), then the transits (each through its executed chart's transpose, and each channel coordinate), then the junctions' reverse Swings at their executed weights (and each coordinate) | each reads its step's record, its own covectors and its own adjoint remainders, and writes its own; the conductance terms are added afterwards, in contact, then ring and incidence, order |
//! | [`compose`] | the receiving map's gradient by row blocks; the rings (their ticks' charts, slices and contrast port's rows); the standings; the source ring's phases and pair-port ranks; the contacts (their ticks' charts and three forms) | each reads the word's return and its own material; the parts are joined in ring and contact order, so the deposit's steps stand in the serial order |
//! | `deposit` ([`Constitution::deposited`]) | the loci the deposit names, each running its own steps in the deposit's order with its own budgeted carry; within a normal law, its samples' terms, its map update's row blocks, its Gram's rows and its carried entries | loci share no material, remainder or budgeted carry, and entries share nothing; the refusal returned is the first in the deposit's order |
//!
//! The regions stay serial where their arithmetic is one owner's integer loop: a chart's
//! refinement and product (`crate::hnn::chart`, 64-bit words and 128-bit sums under the ℓ1
//! certificate) and `IntegralMatrix::{outer_sum, symmetric_times}` (`crate::ratio::linear`) run on
//! one worker each; the exact inversion runs only where a chart's cold start fails (never on the
//! standing real cut's first 24 windows) and in the observability rank at the mount. The receipts
//! (24 windows of the standing real cut: the host realization's, serial against parallel with
//! identical readouts; and the lattice word's, before and after it landed) are the notebook's
//! (`research/notebook/hnn_design/README.md`).
//!
//! [open] **`ExactWork`'s operation counts.** The exposure's work counts the entries written, their
//! bits, the peak, the resident entries and the span; its additions, multiplications and divisions
//! stay zero. They are the integer multiply-adds and the normalizations (one `gcd` each) of
//! `ratio::linear::vector::{integer_dot, row_dot, IntegralMatrix::{outer_sum, to_rows,
//! symmetric_times}, combination}`, `ExactRatMatrix::{apply, inverse}`, the ticks'
//! `propagation::{Rows::apply, junction_scattering, element_step, transit, global_power}`, the return,
//! [`compose`], and the deposit's `gram_sum`, normal law and carry; counting them needs an
//! `ExactWork` threaded through each of those owners' loops (most outside `hnn`), so they are left
//! uncounted rather than estimated from shapes.

use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;
use std::sync::Arc;
use std::time::{Duration, Instant};

use num_bigint::{BigInt, BigUint};
use num_traits::{One, Signed, Zero};

use crate::aeon::{ClockLift, EnclosedLedger};
use crate::compression::cost::ceil_log2;
use crate::compression::landmark::context::baseline::{BaselineCodes, Baselines};
use crate::compression::landmark::context::{
    ChartReport, LandmarkDeclaration, Landmarks, Letter, PassageCode, Widths, code_length,
    letter_address,
};
use crate::geometry::RatVec3;
use crate::hnn::HnnError;
use crate::hnn::chart::{ChartReading, ChartStart, Charts, Remainders};
use crate::hnn::constitution::{
    CAMPAIGN_ONE_BUDGET, Carrier, CarrierBits, Constitution, FactorGradient,
    FactorStep, Family, LandmarkStep, LinearLocus, LinearStep, Locus, PriorCertificate, Reach,
    Sample,
};
use crate::hnn::contact::{SiteReading, site_readings};
use crate::hnn::field::{ConstitutionRead, Current, Field};
use crate::hnn::encoding::Encoded;
use crate::hnn::keys;
use crate::hnn::moment::{PopulationChart, SourceCapacity, SourceMoment};
use crate::hnn::pending::{Against, PendingRatio};
use crate::hnn::port::{
    Census, CompareReturn, ContactPullback, Deposit, DepositReturn, Emission, ExecutionPort,
    Handle, IngestReturn, Issued, Issuer, MomentId, Occurrence, PendingId, PortReceipt, Pullback,
    ReceiptDetail, ReleaseReturnOf, CloseAeonOperation, CloseAeonReturn, DiscardOperation, DiscardReturn, LocateKeysOperation,
    LocateKeysReturn, RefineOperation, RefineReturn, ReturnCapability, TrustedBackend, ResonatorPullback, RingPullback, StagedId, Transpose, WordReturn,
    port_receipt, release_width, resonance_reading, source_order, wrote_all,
};
use crate::hnn::propagation::{Operands, contact_exponent, path_attenuation};
use crate::hnn::ratio::{
    Faces, HolonRatio, PhaseRatio, RatioCovector, TargetPhases, target_phases,
};
use crate::hnn::realization::{apply_rows, indexed, outer_rows};
use crate::hnn::receiving::{
    ActiveAddress, ReceivingPhases, ReceivingStep, Scored, grain_logits, tree_code_length,
};
use crate::hnn::retention::{
    AeonBoundary, Diamond, Opens, aeon_readings, collapse, contained, separator,
};
use crate::hnn::word::{
    Absorption, ChainedBalance, EndChange, KeptWord, PowerForm, ReceptionCarry, Word, WordBalance,
    WordOpening,
};
use crate::holon::contact::FeatureCovector;
use crate::ratio::algebraic::{ExactInterval, interval_difference, interval_sum};
use crate::ratio::exponentiated::power_of_two;
use crate::ratio::linear::ExactRatMatrix;
use crate::ratio::linear::vector::{add, dot, scale};
use crate::ratio::work::ExactWork;
use crate::ratio::{Rat, integer};
use crate::receiver::population::PortPopulation;
use crate::receiver::reception::{Component, InteractionReturn, SourceOrder};
use crate::receiver::release::{DecisionRule, LawfulOptions, ReleaseReturn, release};

// -------------------------------------------------------------------------------------------
// the resident

#[derive(Debug)]
struct PendingSlot {
    ratio: PendingRatio,
    emitted: Vec<Vec<Rat>>,
    kept: Option<KeptRead>,
    /// The opening the refine's word opened on (the resident's carried change at the refine, under a
    /// declared reception carry), so that a compare that reads again opens on the same change.
    opening: WordOpening,
    /// The reception policy and the source moment the refine actually ran under (`None` for a recorded refine's empty
    /// moment): a matched free read's arrival is bound to the producer by these, not by the consumer's reference.
    reception: Reception,
    moment: Option<MomentId>,
    /// A recorded refine's exterior passage ([`RecordedPassage`]): what a successor reads the same recorded
    /// passage from.
    recorded: Option<RecordedPassage>,
    /// Whether the slot's release was committed ([`Reference::commit_release`]): its read decided an action, once.
    committed: bool,
    emission: Option<generation::JointEmissionState>,
    /// The strand founded for a slot whose read had none, by its committed emission or, where none entered (held,
    /// undeclared, or no action), by its returned consequence: the strand its consequence returns to. A read with a
    /// strand acts on that strand only.
    founded: Option<MomentId>,
    /// The exterior consequence returned to this slot ([`Reference::return_consequence`]), as the compare consumes it
    /// ([`ReturnedTarget`]): an arrival that entered the slot's own strand after its read, the only target a generating
    /// resident compares the slot against.
    returned: Option<ReturnedTarget>,
    /// One complete source-chart/clock witness for a partially acknowledged actual section.
    return_source: Option<SectionSourceBinding>,
}

/// [definition; agent-inferred, October 12; R6's M3, Codex's review 218d2081] **A returned consequence as the compare
/// consumes it**: its classes and its target phases, read from the slot's anchor on the slot's receiving ring
/// ([`target_phases`], which steps a located route by its moves, so two admitted targets of equal classes can differ
/// here). A target's chart enters the compare only through these two (`Field::admit` is its admission), so they are
/// the whole retained target; the decoder, fibre and labels are not retained.
#[derive(Clone, Debug, PartialEq, Eq)]
struct ReturnedTarget {
    cells: Vec<crate::hnn::encoding::PortCell>,
    phases: TargetPhases,
    /// A section's actual acknowledged extent; absent on the scalar return path.
    acknowledged: Option<usize>,
}

impl ReturnedTarget {
    /// The target `cells` as the slot's compare would read it: refused as `target_phases` refuses (the field's
    /// admission included), before anything moves.
    fn read(field: &Field, ratio: &PendingRatio, cells: &Encoded) -> Result<Self, HnnError> {
        Ok(Self {
            cells: cells.cells().to_vec(),
            phases: target_phases(field, ratio.anchor(), ratio.phases().ring(), cells)?,
            acknowledged: None,
        })
    }

    /// Its exact bits: each class by its value's bits and its unit denominator's, the branch's, and each phase by its
    /// numerator's and denominator's.
    fn bits(&self) -> u64 {
        self.cells.iter().map(|cell| u64::from(usize::BITS - cell.class().leading_zeros()) + 1).sum::<u64>()
            + self.phases.branch.bits()
            + self.phases.phases.iter().map(|x| x.numer().bits() + x.denom().bits()).sum::<u64>()
            + self.acknowledged.map_or(0, |n| u64::from(usize::BITS - n.leading_zeros()) + 1)
    }
}

/// [definition; agent-inferred] **The refine's read, kept for its compare** (module header, "The
/// kept read"): the word the refine ran, without the borrow of its field, and the faces it read,
/// tagged with the commit of the constitution it read them at.
#[derive(Debug)]
struct KeptRead {
    commit: u64,
    word: KeptWord,
    faces: Faces,
}

/// A clone of a slot drops its kept read: a word is not `Clone` (guard 2), and the clone's compare
/// reads again, to the same values.
impl Clone for PendingSlot {
    fn clone(&self) -> Self {
        Self {
            ratio: self.ratio.clone(),
            emitted: self.emitted.clone(),
            kept: None,
            opening: self.opening.clone(),
            reception: self.reception,
            moment: self.moment,
            recorded: self.recorded.clone(),
            committed: self.committed,
            emission: self.emission.clone(),
            founded: self.founded,
            returned: self.returned.clone(),
            return_source: self.return_source.clone(),
        }
    }
}

impl Resident {
    /// A pending slot's exact bits, as [`Resident::state_bits`] counts them (tests read the slot's own census).
    #[cfg(test)]
    pub(crate) fn pending_bits(&self, pending: PendingId) -> Option<u64> {
        self.pending.get(&pending).map(PendingSlot::bits)
    }

    /// A pending slot's returned target, its classes and target phases (tests read the retained operand).
    #[cfg(test)]
    pub(crate) fn returned_target(
        &self,
        pending: PendingId,
    ) -> Option<(Vec<crate::hnn::encoding::PortCell>, TargetPhases)> {
        let returned = self.pending.get(&pending)?.returned.as_ref()?;
        Some((returned.cells.clone(), returned.phases.clone()))
    }

    /// [measured-diagnostic; agent-inferred, October 2; the contact loop record §17] **What the
    /// receiving map reads at a refined pending ratio** (read-only): the kept word's anchor on the
    /// receiving ring at each of the phases' epochs, rotated by the ratio's lift exactly as
    /// [`ReceivingPhases::read`] applies `R` to it. `None` when the pending ratio holds no kept read.
    pub(crate) fn receiving_inputs(
        &self,
        pending: &PendingId,
        phases: &ReceivingPhases,
    ) -> Result<Option<Vec<Vec<Rat>>>, HnnError> {
        let Some(slot) = self.pending.get(pending) else {
            return Ok(None);
        };
        let Some(kept) = &slot.kept else {
            return Ok(None);
        };
        let current = slot.ratio.current(&self.field)?;
        let ring = self.field.ring(phases.ring());
        Ok(phases
            .epochs()
            .map(|epoch| {
                kept.word
                    .anchor(epoch, phases.ring())
                    .map(|anchor| ring.rotate(anchor, &current.lift()[phases.ring()]))
            })
            .collect())
    }

    /// [measured-diagnostic; agent-inferred, October 2; the contact loop record §21] **The tree's
    /// exponents at a pending ratio, as its compare reads them** (read-only): the contemporary
    /// landmark tree at each phase's causal address given the window's known targets
    /// ([`PendingRatio::against`]'s tree faces), its grain exponents `k_c/L` per phase: what the
    /// combined face adds to the wave.
    pub(crate) fn receiving_tree_exponents(
        &self,
        pending: &PendingId,
        known: &[usize],
    ) -> Result<Option<Vec<Vec<Rat>>>, HnnError> {
        let Some(slot) = self.pending.get(pending) else {
            return Ok(None);
        };
        let trees = slot.ratio.tree_faces(&self.constitution, known)?;
        Ok(Some(
            trees
                .iter()
                .map(|tree| grain_logits(tree).into_iter().step_by(2).collect())
                .collect(),
        ))
    }

    /// [definition; agent-inferred, October 2; the contact loop record §23] **The contacts'
    /// refining grain**: every retained channel re-based by `levels` onto its finer lattice
    /// ([`Constitution::rebased`]), published as one commit per channel. Returns the channels
    /// re-based. The ring loci keep their lattice (their re-base is refused). Each re-base is
    /// admitted against the resident's retention ([`Resident::retention`], record B §8).
    pub fn refine_contact_grain(&mut self, levels: u32) -> Result<usize, HnnError> {
        self.admit_exact_current()?;
        if levels == 0 {
            return Ok(0);
        }
        let reads = self.retention();
        let mut next = self.constitution.clone();
        let mut count = 0;
        for contact in 0.. {
            let locus = Locus::Channel(contact);
            if next.lattice(locus).is_err() {
                break;
            }
            if next.released().contains(&locus) {
                continue;
            }
            next = next.rebased(locus, levels, &reads)?;
            count += 1;
        }
        self.constitution = next;
        self.prepared_recorded.invalidate();
        Ok(count)
    }
}

/// [definition; agent-inferred, October 2; the contact loop record §23] **The dyadic exponent of
/// the refining grain** (Lean `HNN/Ratio/Resolution.refiningGrain`, `grainRead_of_refined`): the
/// least `k` with `2^k ≥ L(N) = ⌈√(N ln 2/2)⌉`, which is the least `k` with `2^(2k+1) ≥ N ln 2`
/// (`2^k ≥ L` exactly when `2^k ≥ √(N ln 2/2)`, since `2^k` is an integer). `ln 2` is read through
/// its enclosure; a count whose comparison falls inside it is refused, never rounded.
pub fn refining_grain_exponent(readings: u64) -> Result<u32, HnnError> {
    let ln2 = crate::hnn::executed::ln_two()?;
    let n = Rat::from_integer(BigInt::from(readings));
    for k in 0u32..64 {
        let power = Rat::from_integer(BigInt::from(2u8).pow(2 * k + 1));
        if power >= &n * &ln2.upper {
            return Ok(k);
        }
        if power >= &n * &ln2.lower {
            return Err(HnnError::Shape {
                what: "the refining grain's comparison inside ln 2's enclosure",
                expected: 0,
                found: readings as usize,
            });
        }
    }
    Err(HnnError::Shape {
        what: "a refining grain exponent below 64",
        expected: 64,
        found: readings as usize,
    })
}

impl PendingSlot {
    /// Its exact bits: the pending ratio's and the emitted logits' (the face a delayed compare
    /// returns its residual against), each value by its numerator's and denominator's bits, and a
    /// recorded refine's exterior passage. The kept read is not counted: it is a function of these
    /// operands at the published constitution, and dropping it changes no value.
    fn bits(&self) -> u64 {
        self.ratio.bits()
            + self
                .emitted
                .iter()
                .flatten()
                .map(|x| x.numer().bits() + x.denom().bits())
                .sum::<u64>()
            + opening_bits(&self.opening)
            + self.recorded.as_ref().map_or(0, RecordedPassage::bits)
            // A returned consequence is an independent comparison operand ([`ReturnedTarget::bits`]).
            + self.returned.as_ref().map_or(0, ReturnedTarget::bits)
            + self.return_source.as_ref().map_or(0, SectionSourceBinding::bits)
            // The lifecycle's status: the committed mark and a founded strand's handle number.
            + u64::from(self.committed)
            + self.emission.as_ref().map_or(0, generation::JointEmissionState::bits)
            + self.founded.map_or(0, |id| u64::from(u64::BITS - id.number().leading_zeros()))
    }
}

/// The exact bits of a carried change: every nonzero value by its numerator's and denominator's
/// bits (a zero coordinate is the rest, which holds nothing), plus its references, canonical
/// momenta, pump phases and absolute crossing. Public so a
/// device realization's resident counts its carried change as the reference does
/// (`holonics-cuda`'s `hnn::carry`).
pub fn carry_bits(carry: &ReceptionCarry) -> u64 {
    let EndChange {
        storage,
        arrivals,
        states,
        resonators,
        ..
    } = &carry.change;
    let values = storage
        .iter()
        .chain(arrivals.iter().flatten())
        .chain(states.iter().flatten())
        .chain(resonators.iter().flatten().flatten())
        .flatten()
        .chain(carry.conductances.iter())
        .chain(carry.momenta.iter().flatten())
        .chain(carry.resonator_momenta.iter().flatten().flatten());
    values
        .filter(|x| !x.is_zero())
        .map(|x| x.numer().bits() + x.denom().bits())
        .sum::<u64>()
        + u64::from(usize::BITS - carry.ticks.leading_zeros())
        + carry.change.resonator_phases.iter().flatten()
            .map(|phase| u64::from(usize::BITS - phase.leading_zeros())).sum::<u64>()
        + carry.contact_feedback.as_ref().map_or(0, |feedback| feedback.bits())
}

/// The exact bits of a reception's opening: none at rest.
fn opening_bits(opening: &WordOpening) -> u64 {
    match opening {
        WordOpening::Rest => 0,
        WordOpening::Received { carry, .. } => carry_bits(carry),
    }
}

#[derive(Clone, Debug)]
struct StagedSlot {
    /// Current compared operands for a legitimate cold in-flight continuation, never a prior material.
    capture_resume: Option<PendingSlot>,
    deposit: Deposit,
    consolidation: Option<consolidation::ConsolidationWitness>,
}

/// [definition] **The first law's arrived operand** (design (c), the resident; guard 3's list of
/// what persists names it): the last compared pending ratio (its producing anchor `λ`, its moment
/// copy `M` and its receiving phases) and its `A` target cells. It is the one operand the ledger's
/// next step reads: a deposit re-reads it at the successor (the deposition step), a collapse that
/// releases a locus its diamond reads re-reads it at the collapsed constitution (the release, an
/// exchange step), and the next compare replaces it. It is bounded (one), counted in
/// [`Resident::state_bits`], and no other method reads it. [agent-inferred] It is kept in the
/// resident rather than in a [`StagedSlot`]: the collapse's re-read needs it after the staged deposit
/// is consumed or discarded.
#[derive(Clone, Debug)]
struct Arrived {
    /// The compared window, its target phases and its staged handle ([`ArrivedComparison`], the
    /// owner every realization of the port shares).
    comparison: ArrivedComparison,
    /// The opening the compared word opened on, so the successor's re-read opens on it too.
    opening: WordOpening,
    /// A recorded comparison's exterior passage: its successor re-reads the same recorded passage.
    recorded: Option<RecordedPassage>,
}

/// One re-read of the arrived targets on the host: its reading ([`ArrivedReading`]) and the charts'
/// readings.
struct Reread {
    reading: ArrivedReading,
    readings: Vec<ChartReading>,
}

impl Arrived {
    /// The arrived targets re-read at a constitution: the executed faces (the resident's charts
    /// warm-started and refined), the constitution's tree at the targets' addresses and its
    /// population's likelihoods ([`ArrivedComparison::read`]).
    ///
    /// [definition; agent-inferred, October 12; the ring columns record §5f] A recorded comparison is
    /// re-read on its own recorded passage ([`RecordedPassage`]): the same recording opening and pressure
    /// through `constitution`, so a successor certifies the read its comparison made, not a zero-drive
    /// one. The recorded ring's material is excluded from every deposit, so the successor's recording
    /// reaches the producing Word's end carry exactly; a re-read that does not is refused.
    fn reread(
        &self,
        field: &Field,
        constitution: &Constitution,
        charts: &mut Charts,
    ) -> Result<Reread, HnnError> {
        self.reread_owned(field, constitution, charts, false)
            .map(|(read, _, _)| read)
    }

    /// The full precision candidate prices this SAME actual successor passage.
    /// Its scratch population and algebraic work are counted before the Word is
    /// dropped. Ordinary publication keeps its original unmeasured route.
    fn reread_costed(
        &self,
        field: &Field,
        constitution: &Constitution,
        charts: &mut Charts,
    ) -> Result<(ArrivedReading, u64, usize), HnnError> {
        let (read, bits, products) = self.reread_owned(field, constitution, charts, true)?;
        Ok((read.reading, bits, products))
    }

    fn reread_owned(
        &self,
        field: &Field,
        constitution: &Constitution,
        charts: &mut Charts,
        costed: bool,
    ) -> Result<(Reread, u64, usize), HnnError> {
        let ratio = self.comparison.ratio();
        let (word, against) = match &self.recorded {
            None => ratio.read_against_on(
                field,
                constitution,
                charts,
                self.comparison.targets(),
                &self.opening,
            )?,
            Some(passage) => {
                let (word, wave) = ratio.read_recorded_on(
                    field,
                    constitution,
                    charts,
                    &self.opening,
                    passage.opening.as_opening(),
                    &passage.pressure,
                    0,
                )?;
                if word.recording_carry()? != passage.end {
                    return Err(HnnError::Unadmitted {
                        reason: "a recorded comparison's successor re-reads its own recorded passage to the recording's end carry",
                    });
                }
                // Test builds read the ordinary (zero-drive) read beside it, on their own charts, so a
                // test can show the recorded passage is the one the successor certifies. The diagnostic
                // never refuses the re-read: where the ordinary read leaves its carrier, nothing is
                // recorded.
                #[cfg(test)]
                if let Ok((_, ordinary)) =
                    ratio.read_on(field, constitution, &mut charts.clone(), &self.opening)
                {
                    recorded_reread::record(constitution.commit(), wave.clone(), ordinary);
                }
                let against = ratio.against(constitution, &wave, self.comparison.targets())?;
                (word, against)
            }
        };
        let readings = word.operands().charts();
        let (workspace_bits, products) = if costed {
            // This temporary code covers the complete actual Word: its executed
            // operands, carried transients and passage/balance populations. The
            // code itself is materialized and charged too. It is neither retained
            // history nor a rational-layout/RSS measurement, and never leaves
            // this private numeric preview.
            let scratch = format!("{word:?}");
            let bytes = u64::try_from(scratch.len()).map_err(|_| HnnError::CountOverflow)?;
            let scratch_bits = bytes.checked_mul(8).ok_or(HnnError::CountOverflow)?;
            let workspace = scratch_bits
                .checked_mul(2)
                .and_then(|n| n.checked_add(charts.bits()))
                .and_then(|n| n.checked_add(self.bits()))
                .ok_or(HnnError::CountOverflow)?;
            // Dense matrix applications are counted separately from scalar
            // code/phase arithmetic. The call inventory is the actual native
            // owner: element contrast/solve/passive/defect (four); contact right
            // C/K, solve, D, defect, four split-energy forms, two split-bound
            // forms and four before/after power forms (fifteen); resonator right,
            // solve, D, defect, pump, six local energy forms, two bounds and four
            // global power forms (eighteen). Optional absent calls only reduce it.
            let dense = |width: usize, calls: usize| {
                width
                    .checked_mul(width)
                    .and_then(|n| n.checked_mul(calls))
                    .ok_or(HnnError::CountOverflow)
            };
            let mut tick_products = 0usize;
            for ring in word.operands().rings() {
                tick_products = tick_products
                    .checked_add(dense(ring.width(), 4)?)
                    .ok_or(HnnError::CountOverflow)?;
            }
            for contact in word.operands().contacts() {
                tick_products = tick_products
                    .checked_add(dense(contact.width(), 15)?)
                    .ok_or(HnnError::CountOverflow)?;
            }
            for resonator in word.operands().resonators().iter().flatten() {
                tick_products = tick_products
                    .checked_add(dense(resonator.width(), 18)?)
                    .ok_or(HnnError::CountOverflow)?;
            }
            let mut products = tick_products
                .checked_mul(word.ticks())
                .ok_or(HnnError::CountOverflow)?;
            for chart in &readings {
                let dense = chart
                    .width
                    .checked_mul(chart.width)
                    .and_then(|n| n.checked_mul(chart.width))
                    .and_then(|n| n.checked_mul(6))
                    .and_then(|n| n.checked_mul(usize::try_from(chart.steps).ok()?.checked_add(1)?))
                    .ok_or(HnnError::CountOverflow)?;
                products = products.checked_add(dense).ok_or(HnnError::CountOverflow)?;
            }
            for resonator in word.operands().resonators().iter().flatten() {
                for chart in resonator.charts() {
                    let dense = resonator
                        .width()
                        .checked_mul(resonator.width())
                        .and_then(|n| n.checked_mul(resonator.width()))
                        .and_then(|n| n.checked_mul(6))
                        .and_then(|n| {
                            n.checked_mul(usize::try_from(chart.steps).ok()?.checked_add(1)?)
                        })
                        .ok_or(HnnError::CountOverflow)?;
                    products = products.checked_add(dense).ok_or(HnnError::CountOverflow)?;
                }
            }
            (workspace, products)
        } else {
            (0, 0)
        };
        Ok((
            Reread {
                reading: if self.comparison.is_paired() {
                    self.comparison.read_paired(against.faces)?
                } else {
                    self.comparison.read(constitution, against)?
                },
                readings,
            },
            workspace_bits,
            products,
        ))
    }

    /// The arrived targets' code length at a constitution under its receiver's population (ruling
    /// A), with the charts' readings ([`Arrived::reread`]).
    fn code_length(
        &self,
        field: &Field,
        constitution: &Constitution,
        charts: &mut Charts,
    ) -> Result<(ExactInterval, Vec<ChartReading>), HnnError> {
        let read = self.reread(field, constitution, charts)?;
        Ok((read.reading.code, read.readings))
    }

    fn bits(&self) -> u64 {
        self.comparison.bits()
            + opening_bits(&self.opening)
            + self.recorded.as_ref().map_or(0, RecordedPassage::bits)
    }
}

/// **A window's code length under the receiver's population**: the phases' enclosures summed on
/// the grid.
pub fn window_code_length(model: &[ExactInterval]) -> Result<ExactInterval, HnnError> {
    model
        .iter()
        .try_fold(ExactInterval::point(Rat::zero()), |sum, phase| {
            Ok(interval_sum(&sum, phase)?)
        })
}

#[derive(Clone, Debug)]
struct AeonState {
    awaiting: bool,
    keys_admitted: bool,
    opening: Vec<BigInt>,
    cells: u64,
    /// The cells the last closed aeon ingested since its last forward-only residual: the most a
    /// closing crib may read, so that a crib is always a contiguous encoded suffix.
    closed: u64,
    /// [definition; agent-inferred, October 10; the departure record §15, B0] **The encoded cells
    /// since the aeon's last forward-only residual** (or its opening). A residual elapses with no
    /// class, so a key located across it would step only the encoded occurrences and reconstruct the
    /// wrong clock (`keys::crib_opening`, `keys::ring_steps`). A count, never an arrival list.
    contiguous: u64,
}

/// [definition; agent-inferred, October 12; R6's M3] **A region's committed release**: the class release its face
/// read, the constitution's commit it was read at, and what entered the strand.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReleaseCommit {
    pub release: crate::hnn::prediction::ClassRelease,
    pub commit: u64,
    pub arrival: CommittedArrival,
}

/// What a committed release entered.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CommittedArrival {
    /// The released class's label entered the strand through the driven arrival.
    Entered { label: usize, moment: MomentId, ingested: IngestReturn },
    /// The released class has no declared label: nothing entered.
    Undeclared,
    /// The region held: no emission.
    Held,
}

/// [definition] **The resident of the host reference**: the field, the lift point, the receiving
/// parametron's active suffix address, the constitution, the open moments, pending ratios and
/// staged deposits, the admitted family of the
/// last boundary, the aeon's clock state on the certified Holarchy's parametric orientation, the
/// first law's ledger with the targets it has reached, and the bits the collapses released.
///
/// [definition; agent-inferred, October 11; the enforcement record §2] **One occurrence.** Its
/// handles are issued by its own [`Issuer`] and admitted nowhere else. It is not `Clone`: a copy of a
/// resident is a fork ([`Resident::fork`]), a new occurrence that re-issues its origin's handles only
/// on request ([`Resident::reissued`]).
#[derive(Debug)]
pub struct Resident {
    field: Field,
    current: Current,
    address: ActiveAddress,
    constitution: Constitution,
    moments: BTreeMap<MomentId, SourceMoment>,
    pending: BTreeMap<PendingId, PendingSlot>,
    staged: BTreeMap<StagedId, StagedSlot>,
    issuer: Issuer,
    admitted: Vec<ReceivingPhases>,
    parametric: ClockLift,
    aeon: AeonState,
    ledger: EnclosedLedger,
    arrived: Option<Arrived>,
    released_bits: u64,
    charts: Charts,
    /// One derived recorded coefficient cut; pressure, trajectory and clock remain live inputs.
    prepared_recorded: crate::hnn::propagation::PreparedOperands,
    tally: ChartTally,
    wall: WallTimes,
    /// [definition; agent-inferred, October 3; the reception carry §2.6] **The one carried change**
    /// and its tick: the end of the last word read, written by the refine that ran it, under the
    /// reception carry ([`Reference::with_reception`]; record §8). `None` at a plain
    /// mount, whose first reception opens with zero carry; a saved state brings its carried end
    /// back through [`Reference::mount_continued`].
    carried: Option<ReceptionCarry>,
    /// The current in a certified boundary/kernel representation; no stale fine carry is held.
    folded: Option<folding::NativeBoundaryMemory>,
    /// The charted current's enclosure at that same carried crossing. A receiver view cannot
    /// discard it; consumers without its transport refuse before changing the resident.
    carried_error: Option<EndChange>,
    /// Prospective full-state contact-factor first variation in its explicitly held domain.
    /// Other consumers refuse this admitted future until their transport/rebase exists.
    held_contact_variation: Option<crate::hnn::word::variation::HeldContactVariation>,
    /// The complete cell-free codec chart admitted by receiving views.
    receiving_chart: Option<Encoded>,
    /// Actual participating World law/current on its common native clock. No step history.
    participating_world: Option<crate::hnn::physical::action::BoundJointWorld>,
    /// The World's learned model beside the actual World (`physical::action::model`): every key's
    /// fibre at the current crossing and the tick it reached; no step list.
    world_model: Option<crate::hnn::physical::action::WorldModel>,
    /// [definition; agent-inferred, October 4; record B §8] **What the admitted future's words open
    /// on** (the port's declared reception, [`Reception::opens`]): the retention a re-base of the
    /// contacts' grain is admitted against ([`Resident::refine_contact_grain`]).
    opens: Opens,
    /// [definition; agent-inferred, October 10; the LibriSpeech record §9] **The recording's continuing
    /// point** beside the carried change: the recorded ring's state, remainders, operands, lattice and
    /// clock, written by each recorded refine ([`Reference::refine_recorded`]). Other consumers have no
    /// transport for it and refuse while it is held, as for a participating World.
    recording: Option<crate::hnn::word::RecordingCarry>,
    /// The present imposed source moment and its native frame, not a history of arrivals.
    /// Recorded continuation reads this binding without imposing that source again.
    recorded_source: Option<ingress::RecordedSourceBinding>,
    /// [definition; agent-inferred, October 12; R6's M3] **The releases this resident committed as arrivals**
    /// ([`Reference::commit_release`]). Once one has entered, the resident is generating, and every slot compares only
    /// against the exterior consequence returned to it ([`Reference::return_consequence`]: an arrival that entered the
    /// slot's own strand after its read), never against a caller's label, which may be the resident's own emission (R6:
    /// "feeding the field's own decoded label back and grading it as independent truth would be self-echo, and is
    /// refused"; "a teaching comparison then uses only an actually returned receiver consequence at its own section").
    /// Genuine correction after an action stays learnable through that route. Comparisons staged before the first
    /// release still deposit. That a returned consequence is exterior is the caller's declaration, the trusted boundary
    /// that remains. Completed-boundary passage version 6 saves this count with the present
    /// material/source/carry; pending actions and staged depositions still refuse serialization.
    generated: u64,
    /// The reverse control of the ring columns record §5: the rings' parts read from the reverse
    /// sweep even on an exact Word. Tests only.
    #[cfg(test)]
    reverse_ring_control: bool,
}

/// [definition] **The executed charts' tally** over a resident's words (the lattice word): the chart
/// refinements read, how many started cold (from the scaled transpose) and how many from one exact
/// inverse, the rounded Newton–Schulz steps they took, and the largest certificate read against the
/// declared target.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ChartTally {
    pub reads: u64,
    pub cold: u64,
    pub seeded: u64,
    /// Uses of an unchanged certified coefficient cut; these perform no new solve steps.
    pub reused: u64,
    pub steps: u64,
    pub largest: Rat,
    pub target: Rat,
}

impl ChartTally {
    /// No chart read yet, against the field's declared target.
    pub fn new(field: &Field) -> Self {
        Self {
            reads: 0,
            cold: 0,
            seeded: 0,
            reused: 0,
            steps: 0,
            largest: Rat::zero(),
            target: field
                .word_lattice()
                .map_or_else(Rat::zero, |word| word.target()),
        }
    }

    /// Count one word's chart readings.
    pub fn read(&mut self, readings: &[ChartReading]) {
        for reading in readings {
            self.reads += 1;
            match reading.start {
                ChartStart::Warm => {}
                ChartStart::Transpose => self.cold += 1,
                ChartStart::Exact => self.seeded += 1,
                ChartStart::Reused => self.reused += 1,
            }
            self.steps += u64::from(reading.steps);
            if reading.certificate > self.largest {
                self.largest = reading.certificate.clone();
            }
        }
    }
}

/// [definition; agent-inferred] **The host's wall time by phase**, summed over the resident's
/// methods: the host's wall clock read around each phase, in the exterior chart of a person
/// (milliseconds when printed). No law, receipt, state bits or description reads it, and it holds
/// no clock of the machine (guard 6 names those): two runs with identical exact readouts differ
/// here. Each phase is timed only when it completes.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct WallTimes {
    /// `refine`: the word opened at the cut, run over its window and read at the grain.
    pub refine_read: Duration,
    /// `refine`: the word's end read (the released change), the path at the cut and the loci
    /// reached.
    pub release: Duration,
    /// `refine`: a card's resident resonator ticks and the host's reading of their balance
    /// (campaign 2, `hnn::ring`); zero on the host, whose resonators tick inside the word.
    pub resonators: Duration,
    /// `compare`: the contemporary read, when the refine's kept read is not at the published
    /// commit.
    pub compare_read: Duration,
    /// `compare`: the landmark tree read at each phase's causal address and added to the wave's
    /// faces (the landmark tree; `PendingRatio::against`); on a card, its launches and the host's
    /// completion of the class faces, the transfers apart.
    pub tree_read: Duration,
    /// `compare`: a card's transfers of the tree read (the letters and digits up, the splits
    /// down); zero on the host.
    pub tree_transfer: Duration,
    /// `compare`: the residual, the target phases, the Holon ratio and its covector, and the tree
    /// face alone's code lengths.
    pub holon: Duration,
    /// `compare`: the word's return.
    pub pull_back: Duration,
    /// `compare`: the composition onto the loci ([`compose`]).
    pub compose: Duration,
    /// `deposit`: the successor constitution ([`Constitution::deposited`]).
    pub deposited: Duration,
    /// `deposit`: a card's mirror of the landmark tree moved by the deposit's steps (the
    /// opened-path update, its transfers included); zero on the host, whose tree moves inside
    /// `deposited`.
    pub tree_deposit: Duration,
    /// `deposit`: a card's normal-law mirror (the Gram's and the map's outer updates, their
    /// budgeted splits and the reaches, campaign 2), read against the successor's, when the mirror
    /// runs (the GPU suite's parity tests); zero on the exposure's path and on the host.
    pub normal_deposit: Duration,
    /// `deposit`: the arrived targets re-read at the successor.
    pub reread: Duration,
    /// `ingest`: the cells taken into the moment.
    pub ingest: Duration,
}

impl WallTimes {
    /// The phases by name, in the order the methods run them.
    pub fn phases(&self) -> [(&'static str, Duration); 14] {
        [
            ("refine read", self.refine_read),
            ("release", self.release),
            ("resonators", self.resonators),
            ("compare read", self.compare_read),
            ("tree transfer", self.tree_transfer),
            ("tree read", self.tree_read),
            ("holon and covector", self.holon),
            ("pull_back", self.pull_back),
            ("compose", self.compose),
            ("deposited", self.deposited),
            ("tree deposit", self.tree_deposit),
            ("normal deposit", self.normal_deposit),
            ("re-read", self.reread),
            ("ingest", self.ingest),
        ]
    }

    /// The phases' sum.
    pub fn total(&self) -> Duration {
        self.phases().iter().map(|(_, time)| *time).sum()
    }
}

impl std::ops::AddAssign for WallTimes {
    fn add_assign(&mut self, other: Self) {
        self.refine_read += other.refine_read;
        self.release += other.release;
        self.resonators += other.resonators;
        self.compare_read += other.compare_read;
        self.tree_read += other.tree_read;
        self.tree_transfer += other.tree_transfer;
        self.holon += other.holon;
        self.pull_back += other.pull_back;
        self.compose += other.compose;
        self.deposited += other.deposited;
        self.tree_deposit += other.tree_deposit;
        self.normal_deposit += other.normal_deposit;
        self.reread += other.reread;
        self.ingest += other.ingest;
    }
}

/// [definition] **The compare phase's readings** ([`compare_phase`]): the tree face at the grain's
/// code lengths, the window scored by the receiver's population, the Holon ratio and its covector,
/// and the comparison's binding ([`Comparison`]), which [`compose`] composes a return under.
#[derive(Clone, Debug)]
pub struct ComparePhase {
    pub tree_grain: Vec<ExactInterval>,
    pub scored: Scored,
    pub holon: HolonRatio,
    pub covector: RatioCovector,
    pub comparison: Comparison,
}

/// [definition; agent-inferred, October 11; the enforcement record §4] **A comparison, issued**
/// (G14; Codex's d8b963a4, 3454ad18, bfc7da55) by [`compare_phase`] alone (no public constructor): the
/// compared targets, the receiving face's steps the receiver's population took on them, the ratio's
/// covector, and its producer's identity: the pending read (by value), the material it read (by
/// value, shared with the deposit it mints), the opening its word opened on and the faces it compared.
/// It is one occurrence: its clones share it, and a [`WordReturn`] is bound to it
/// ([`WordReturn::issued`], or the host's own binding), so [`compose`] composes only a return bound to
/// this very comparison, from its own material, pending read and opening, never a caller's.
#[derive(Clone, Debug)]
pub struct Comparison {
    /// Shared, so a clone is this very comparison (one identity); the issuance is not `Clone`.
    issuance: std::sync::Arc<ComparisonIssuance>,
}

/// [definition; agent-inferred, October 11; the common issuance, `receiver::reception::comparison`]
/// **The HNN comparison's provenance**: the resident occurrence its loan named (none for a comparison
/// issued without a loan, whose deposits no resident stages) and the commit of the published material
/// it read. Two are the same producer on the same present law exactly when both are equal: an
/// occurrence is issued and never constructed outside its owner (G14), and a commit is that resident's
/// own publication count.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct ComparisonProvenance {
    pub(crate) occurrence: Option<Occurrence>,
    pub(crate) commit: u64,
}

impl crate::receiver::reception::comparison::Provenance for ComparisonProvenance {
    fn same(&self, other: &Self) -> bool {
        self == other
    }
}

/// The HNN comparison as the common issuance: its provenance, no separate chart (the receiving phases
/// and targets are the core's, checked by the adapter law), its commit as declaration, and its core.
pub(crate) type ComparisonIssuance = crate::receiver::reception::comparison::Issuance<
    ComparisonProvenance,
    (),
    u64,
    ComparisonCore,
>;

/// The identity witness a return and a deposit carry of the comparison they were composed under.
pub(crate) type ComparisonWitness = crate::receiver::reception::comparison::IssuanceWitness<
    ComparisonProvenance,
    (),
    u64,
    ComparisonCore,
>;

/// The issued comparison's parts and producer.
#[derive(Debug)]
pub(crate) struct ComparisonCore {
    /// The producing field, by value: [`compose`] reads this one and takes no other.
    pub(crate) field: Field,
    pub(crate) targets: Vec<usize>,
    pub(crate) steps: Vec<ReceivingStep>,
    pub(crate) covector: RatioCovector,
    pub(crate) ratio: PendingRatio,
    pub(crate) material: std::sync::Arc<Constitution>,
    pub(crate) opening: WordOpening,
    pub(crate) faces: Faces,
    /// The loan's request when a backend's comparison prepared it (`ReturnCapability::prepare`):
    /// only its deposits are staged, under its exact handle.
    pub(crate) request: Option<crate::hnn::port::ReturnRequest>,
}

impl ComparisonCore {
    /// Bind a read-only receiving precision price to the immutable actual comparison.
    /// Its Faces include the tree contribution; a bare receiving-map product is not
    /// a substitute for this exact producing face. The original request determines
    /// classes, target phases and branch through the same owner that issued the ratio.
    pub(crate) fn admit_receiving_precision_return(
        &self, returned: &CompareReturn,
    ) -> Result<(), HnnError> {
        let refuse = || HnnError::Unadmitted {
            reason: "a precision price consumes its immutable issued faces, stations, full request and phases",
        };
        let request = self.request.as_ref().ok_or_else(refuse)?;
        if !returned.deposit.matches_request(request)
            || !returned.deposit.produced_on(self.material.as_ref())
            || returned.phases.as_slice() != std::slice::from_ref(self.ratio.phases())
            || returned.forward.faces() != &self.faces
        {
            return Err(refuse());
        }
        let crate::hnn::port::ReturnTarget::Encoded(target) = &request.target else {
            return Err(refuse());
        };
        self.field.admit(target)?;
        if target.classes_read().collect::<Vec<_>>() != self.targets {
            return Err(refuse());
        }
        let phases = target_phases(
            &self.field, self.ratio.anchor(), self.ratio.phases().ring(), target,
        )?;
        let expected = HolonRatio::compare(self.faces.clone(), &self.targets, &phases)?;
        if returned.forward != expected || expected.covector()? != self.covector {
            return Err(refuse());
        }
        Ok(())
    }
}

impl Comparison {
    /// The compared targets.
    pub fn targets(&self) -> &[usize] {
        &self.issuance.payload().targets
    }

    /// The constitution commit the comparison read.
    pub fn commit(&self) -> u64 {
        self.issuance.payload().material.commit()
    }

    /// The faces it compared.
    pub fn faces(&self) -> &Faces {
        &self.issuance.payload().faces
    }

    /// The shared core a return binds to.
    pub(crate) fn core(&self) -> &ComparisonCore {
        self.issuance.payload()
    }

    /// The identity witness of this comparison, for the return and deposit composed under it.
    pub(crate) fn witness(&self) -> ComparisonWitness {
        self.issuance.witness()
    }

    /// Refused unless `back` was bound to this very comparison (its occurrence) and its source is
    /// this comparison's covector; returns the loan's request the deposit carries.
    fn binds(
        &self,
        back: &WordReturn,
    ) -> Result<Option<crate::hnn::port::ReturnRequest>, HnnError> {
        let core = self.issuance.payload();
        let same_source = back.reads.len() == core.covector.logits().len()
            && back
                .reads
                .iter()
                .zip(core.covector.logits())
                .all(|((_, gradient), logits)| gradient == logits);
        let bound = back
            .binding
            .as_ref()
            .filter(|binding| binding.comparison.witnesses(&self.issuance));
        match bound {
            Some(_) if same_source => Ok(core.request.clone()),
            _ => Err(HnnError::Unadmitted {
                reason: "a return is composed only under the comparison it was bound to, from that comparison's covector (G14)",
            }),
        }
    }
}

/// [definition; agent-inferred] **The compare phase under the hardware law** (CLAUDE.md; campaign
/// 2): the tree face at the grain's code length of each phase (`tree_code_length`, a reading of the
/// exposure), and, beside it, the receiver's population's score, the target phases, the Holon ratio
/// and its covector. The two regions read the shared immutable faces and targets and write their
/// own readings, so they run together (`rayon::join`), and the phases of the first run together
/// (`hnn::realization`); the population's steps stay in cell order inside the second. Every value is
/// the serial realization's. The host reference and every device realization call it.
///
/// [agent-inferred, October 11; the enforcement record §4] A comparison issued here carries no loan's
/// request: its returns compose, but no resident stages their deposit. A backend's compare prepares its
/// comparison under the loan its port lent ([`crate::hnn::port::ReturnCapability::prepare`]).
pub fn compare_phase(
    field: &Field,
    constitution: &Constitution,
    ratio: &PendingRatio,
    opening: &WordOpening,
    against: Against,
    target: &Encoded,
) -> Result<ComparePhase, HnnError> {
    compare_phase_for(field, constitution, ratio, opening, against, target, None)
}

/// [`compare_phase`] under a loan's request (`ReturnCapability::prepare`'s law).
pub(crate) fn compare_phase_for(
    field: &Field,
    constitution: &Constitution,
    ratio: &PendingRatio,
    opening: &WordOpening,
    against: Against,
    target: &Encoded,
    request: Option<crate::hnn::port::ReturnRequest>,
) -> Result<ComparePhase, HnnError> {
    field.admit(target)?;
    let classes: Vec<usize> = target.classes_read().collect();
    let targets = classes.as_slice();
    if against.trees.len() != targets.len() {
        return Err(HnnError::Shape {
            what: "one tree face per target",
            expected: targets.len(),
            found: against.trees.len(),
        });
    }
    let phases = ratio.phases();
    let (tree_grain, rest) = rayon::join(
        || {
            indexed(against.trees.len(), |j| {
                tree_code_length(&against.trees[j], targets[j])
            })
        },
        || -> Result<(Scored, HolonRatio, RatioCovector), HnnError> {
            let score_cost = crate::hnn::constitution::migration_profile::Span::begin("compare.scored", None);
            let scored = ratio.scored(constitution, &against, targets)?;
            drop(score_cost);
            let phase_cost = crate::hnn::constitution::migration_profile::Span::begin("compare.target_phases", None);
            let anchors = target_phases(field, ratio.anchor(), phases.ring(), target)?;
            drop(phase_cost);
            let ratio_cost = crate::hnn::constitution::migration_profile::Span::begin("compare.holon_ratio", None);
            let holon = HolonRatio::compare(against.faces.clone(), targets, &anchors)?;
            drop(ratio_cost);
            let covector_cost = crate::hnn::constitution::migration_profile::Span::begin("compare.covector", None);
            let covector = holon.covector()?;
            drop(covector_cost);
            Ok((scored, holon, covector))
        },
    );
    let (scored, holon, covector) = rest?;
    let provenance = ComparisonProvenance {
        occurrence: request.as_ref().map(|request| request.pending.resident()),
        commit: constitution.commit(),
    };
    let comparison = Comparison {
        issuance: std::sync::Arc::new(ComparisonIssuance::issue(
            provenance,
            (),
            constitution.commit(),
            num_bigint::BigUint::from(constitution.commit()),
            ComparisonCore {
                field: field.clone(),
                targets: classes.clone(),
                steps: scored.steps.clone(),
                covector: covector.clone(),
                ratio: ratio.clone(),
                material: std::sync::Arc::new(constitution.clone()),
                opening: opening.clone(),
                faces: against.faces.clone(),
                request,
            },
        )),
    };
    Ok(ComparePhase {
        tree_grain: tree_grain?,
        scored,
        holon,
        covector,
        comparison,
    })
}

/// [definition; agent-inferred, October 11; the forgetting record §6] **A deposit the budget
/// refused** past every forgetting ([`HnnError::ConstitutionBudget`]): the cell of its window,
/// the successor's exact bits after every forgetting, the budget, the commit the predecessor
/// stays published at, and the loci that grew most. The resident is not stopped: its next window
/// deposits on its own.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BudgetRefusal {
    pub cell: u64,
    pub bits: u64,
    pub budget: u64,
    pub commit: u64,
    pub loci: Vec<Locus>,
}

impl BudgetRefusal {
    fn of(refusal: &HnnError, cell: u64) -> Option<Self> {
        match refusal {
            HnnError::ConstitutionBudget {
                bits,
                budget,
                commit,
                loci,
            } => Some(Self {
                cell,
                bits: *bits,
                budget: *budget,
                commit: *commit,
                loci: loci.clone(),
            }),
            _ => None,
        }
    }
}

impl Resident {
    /// [definition; agent-inferred, October 12; the ring columns record §5] **Whether this resident's
    /// Word reads let the ring population ride**: always, where the Word's operands are exact and
    /// unsplit ([`crate::hnn::pending::PendingRatio::read_riding`]); the test-only reverse control
    /// reads the rings from the reverse sweep.
    pub(crate) fn rides_rings(&self) -> bool {
        #[cfg(test)]
        if self.reverse_ring_control {
            return false;
        }
        true
    }

    /// The reverse control of the ring columns record §5. Tests only.
    #[cfg(test)]
    pub(crate) fn with_reverse_ring_control(mut self) -> Self {
        self.reverse_ring_control = true;
        self
    }

    pub fn field(&self) -> &Field {
        &self.field
    }

    pub fn current(&self) -> &Current {
        &self.current
    }

    /// The receiving parametron's active suffix address (the landmark tree): the last cells ingested,
    /// newest first, at the deepest declared receiver's depth.
    pub fn address(&self) -> &ActiveAddress {
        &self.address
    }

    /// The published constitution.
    pub fn constitution(&self) -> &Constitution {
        &self.constitution
    }

    /// The admitted family of the last boundary (the declared receivers before the first).
    pub fn admitted(&self) -> &[ReceivingPhases] {
        &self.admitted
    }

    /// [definition; agent-inferred, October 4; record B §8] **The resident's retention**: the loci
    /// its admitted family's collapse keeps at its reception's opening
    /// ([`crate::hnn::retention::retained`]), what it holds after that collapse. `B_Θ` bounds their
    /// bits at every deposit, lock and re-base ([`Constitution::deposited_within`]).
    pub fn retention(&self) -> BTreeSet<Locus> {
        crate::hnn::retention::retained(&self.field, &self.admitted, self.opens)
    }

    /// What the resident's admitted future's words open on (its reception's opening law).
    pub(crate) fn opens(&self) -> Opens {
        self.opens
    }

    /// An open moment.
    pub fn moment(&self, id: &MomentId) -> Option<&SourceMoment> {
        self.moments.get(id)
    }

    /// Whether the joint clock has carried out and the aeon awaits `close_aeon`.
    #[cfg(test)]
    pub(crate) fn awaiting_boundary(&self) -> bool {
        self.aeon.awaiting
    }

    /// **The parametric orientation** of the Holarchy the mount certified: the lift of the rings'
    /// joint clock torus, the complex of every aeon the resident reads.
    pub fn parametric(&self) -> &ClockLift {
        &self.parametric
    }

    /// The first law's ledger over the aeon in progress.
    pub fn ledger(&self) -> &EnclosedLedger {
        &self.ledger
    }

    /// The host's wall time by phase since the mount (exterior; [`WallTimes`]).
    pub fn wall(&self) -> &WallTimes {
        &self.wall
    }

    /// Preview a handle before any producing work mutates the resident. The caller holds the
    /// resident exclusively and publishes this exact handle only when it publishes its slot.
    fn next_handle<H: Issued>(&self) -> Result<H, HnnError> {
        self.issuer.next()
    }

    /// The occurrence that issues this resident's handles (the enforcement record §2).
    pub fn occurrence(&self) -> Occurrence {
        self.issuer.occurrence()
    }

    /// The resident's issuance, for the tests that show its publication refuses another's.
    #[cfg(test)]
    pub(crate) fn issuer(&self) -> &Issuer {
        &self.issuer
    }

    /// The resident's issuance, mutable, for the tests that stage outside the port.
    #[cfg(test)]
    pub(crate) fn issuer_mut(&mut self) -> &mut Issuer {
        &mut self.issuer
    }

    /// A pending ratio's read, for the tests that compare it outside the port.
    #[cfg(test)]
    pub(crate) fn pending_ratio(&self, pending: &PendingId) -> Option<&PendingRatio> {
        self.pending.get(pending).map(|slot| &slot.ratio)
    }

    /// [definition; agent-inferred, October 11; the enforcement record §2] **A fork**: a new
    /// occurrence holding a copy of every represented value (the pending slots without their kept
    /// words, a participating World as a non-executable copy), its slots re-issued under its own
    /// occurrence. A handle of the origin is admitted here only through [`Resident::reissued`].
    ///
    /// Refused while a deposit is staged ([`HnnError::Unadmitted`]): a staged deposit is the
    /// comparing occurrence's (its cut, [`Issuer::stage`]), so a copied slot would be advertised and
    /// never publishable here. Deposit or discard it first, or fork without it
    /// ([`Resident::fork_unstaged`]).
    pub fn fork(&self) -> Result<Self, HnnError> {
        if !self.staged.is_empty() {
            return Err(HnnError::Unadmitted {
                reason: "a resident forks with no staged deposit: a staged deposit is its comparing occurrence's (G14)",
            });
        }
        self.forked()
    }

    /// [definition; agent-inferred, October 11; the enforcement record §2] **A fork that leaves every
    /// staged deposit with its origin**: [`Resident::fork`] holding no staged slot, and no arrived
    /// comparison's staged handle, named as such. The origin's staged handles re-issue here to no
    /// slot ([`HnnError::UnknownHandle`]).
    pub fn fork_unstaged(&self) -> Result<Self, HnnError> {
        let mut fork = self.forked()?;
        fork.staged.clear();
        if let Some(arrived) = fork.arrived.as_mut() {
            arrived.comparison.unstage();
        }
        Ok(fork)
    }

    /// The fork's copy, staged slots included; only [`Resident::fork`] and
    /// [`Resident::fork_unstaged`] call it.
    fn forked(&self) -> Result<Self, HnnError> {
        let issuer = self.issuer.forked()?;
        let moments = self
            .moments
            .iter()
            .map(|(id, moment)| Ok((issuer.reissued(*id)?, moment.clone())))
            .collect::<Result<_, HnnError>>()?;
        let pending = self
            .pending
            .iter()
            .map(|(id, slot)| {
                let mut slot = slot.clone();
                slot.moment = slot.moment.map(|id| issuer.reissued(id)).transpose()?;
                // A committed emission's founded strand is a moment handle like the read's own: reissued by the same
                // join, so the fork's return reaches the fork's strand.
                slot.founded = slot.founded.map(|id| issuer.reissued(id)).transpose()?;
                if let Some(binding) = &mut slot.return_source {
                    binding.reissue(&issuer)?;
                }
                if let Some(emission) = &mut slot.emission {
                    emission.reissue(&issuer)?;
                }
                Ok((issuer.reissued(*id)?, slot))
            })
            .collect::<Result<_, HnnError>>()?;
        let staged = self
            .staged
            .iter()
            .map(|(id, slot)| {
                let mut slot = slot.clone();
                if let Some(resume) = &mut slot.capture_resume {
                    resume.moment = resume.moment.map(|h| issuer.reissued(h)).transpose()?;
                    resume.founded = resume.founded.map(|h| issuer.reissued(h)).transpose()?;
                    if let Some(binding) = &mut resume.return_source { binding.reissue(&issuer)?; }
                    if let Some(emission) = &mut resume.emission { emission.reissue(&issuer)?; }
                }
                Ok((issuer.reissued(*id)?, slot))
            })
            .collect::<Result<_, HnnError>>()?;
        let mut arrived = self.arrived.clone();
        if let Some(arrived) = arrived.as_mut() {
            arrived.comparison.reissue(&issuer)?;
        }
        let recorded_source = self.recorded_source.as_ref().map(|binding| -> Result<_, HnnError> {
            Ok(match binding {
                ingress::RecordedSourceBinding::EnteredId { moment, current } =>
                    ingress::RecordedSourceBinding::EnteredId { moment: issuer.reissued(*moment)?, current: current.clone() },
                ingress::RecordedSourceBinding::PresentArc { moment, current } =>
                    ingress::RecordedSourceBinding::PresentArc { moment: moment.clone(), current: current.clone() },
            })
        }).transpose()?;
        Ok(Self {
            field: self.field.clone(),
            current: self.current.clone(),
            address: self.address.clone(),
            constitution: self.constitution.clone(),
            moments,
            pending,
            staged,
            issuer,
            admitted: self.admitted.clone(),
            parametric: self.parametric.clone(),
            aeon: self.aeon.clone(),
            ledger: self.ledger.clone(),
            arrived,
            released_bits: self.released_bits,
            charts: self.charts.clone(),
            prepared_recorded: self.prepared_recorded.clone(),
            tally: self.tally.clone(),
            wall: self.wall,
            carried: self.carried.clone(),
            folded: self.folded.clone(),
            carried_error: self.carried_error.clone(),
            held_contact_variation: self.held_contact_variation.clone(),
            receiving_chart: self.receiving_chart.clone(),
            participating_world: self.participating_world.clone(),
            world_model: self.world_model.clone(),
            opens: self.opens,
            recording: self.recording.clone(),
            recorded_source,
            generated: self.generated,
            #[cfg(test)]
            reverse_ring_control: self.reverse_ring_control,
        })
    }

    /// **A fork's re-issue** of a handle its origin issued before the fork ([`Issuer::reissued`]);
    /// a handle of this resident is returned as it is, and any other is refused
    /// ([`HnnError::ForeignHandle`]).
    pub fn reissued<H: Issued>(&self, handle: H) -> Result<H, HnnError> {
        self.issuer.reissued(handle)
    }

    /// The open moments' handles, in issue order: after a remount, the handles its own law
    /// re-issued.
    pub fn moments(&self) -> impl Iterator<Item = MomentId> + '_ {
        self.moments.keys().copied()
    }

    /// **Drop every kept read** when a constitution is published (a deposit's successor, a
    /// collapse's descent): each was read at the constitution published before, so each pending
    /// ratio's compare reads again at the contemporary one (module header, "The kept read").
    fn forget_kept_reads(&mut self) {
        for slot in self.pending.values_mut() {
            slot.kept = None;
        }
    }

    /// Whether a pending ratio holds its refine's kept read (the tests' view of the reuse).
    #[cfg(test)]
    pub(crate) fn holds_kept_read(&self, pending: &PendingId) -> bool {
        self.pending
            .get(pending)
            .is_some_and(|slot| slot.kept.is_some())
    }

    /// The exact bits of the resident's state: the lift point, the active suffix address, the open
    /// moments, the pending ratios with their emitted logits, the staged deposits, the first law's
    /// arrived operand, the constitution, the executed charts ([`Charts`], the representation
    /// of the solves the words execute), the participating World's current and the World model's
    /// current key states.
    pub fn state_bits(&self) -> u64 {
        let lift: u64 = self
            .current
            .lift()
            .iter()
            .map(|x| x.bits() + 1)
            .sum::<u64>()
            + self.address.bits(self.field.alphabet());
        let moments: u64 = self.moments.values().map(SourceMoment::dense_bits).sum();
        let pending: u64 = self.pending.values().map(PendingSlot::bits).sum();
        let staged: u64 = self.staged.values().map(|slot| slot.deposit.bits()
            + slot.capture_resume.as_ref().map_or(0, PendingSlot::bits)
            + slot.consolidation.as_ref().map_or(0, consolidation::ConsolidationWitness::bits)).sum();
        let arrived = self.arrived.as_ref().map_or(0, Arrived::bits);
        let carried = self.carried.as_ref().map_or(0, carry_bits);
        let recording = self.recording.as_ref().map_or(0, recording_bits);
        let receiving_chart = self.receiving_chart.as_ref().map_or(0, |chart| {
            chart.decoder().entries().iter().filter(|x| !x.is_zero())
                .map(|x| x.numer().bits() + x.denom().bits()).sum::<u64>()
        });
        lift + moments
            + carried
            + self.folded.as_ref().map_or(0, folding::NativeBoundaryMemory::bits)
            + recording
            + self.carry_error_bits()
            + self.held_contact_variation.as_ref().map_or(0, |j| j.reading().retained_bits)
            + receiving_chart
            + self.recorded_source.as_ref().map_or(0, ingress::RecordedSourceBinding::bits)
            + self.participating_world.as_ref().map_or(0, |world| world.current_bits())
            + self.world_model.as_ref().map_or(0, |model| model.current_bits())
            + pending
            + staged
            + arrived
            + self.constitution.exact_bits()
            + self.charts.bits()
    }

    /// **The carried change** the next reception opens on under a declared reception carry
    /// ([`Reference::with_reception`]); `None` at rest and at the mount.
    pub fn carried(&self) -> Option<&ReceptionCarry> {
        self.carried.as_ref()
    }

    /// **The executed charts** the resident keeps between windows (the lattice word).
    pub fn charts(&self) -> &Charts {
        &self.charts
    }

    /// The executed charts' tally since the mount.
    pub fn tally(&self) -> &ChartTally {
        &self.tally
    }

    /// **The state's bits without the collapse**: the state's bits plus every locus the collapses
    /// released, at its bits when released. A released locus receives no covector, so without the
    /// collapse it would have stayed exactly as it was (Lean `HNN/Retention.deposit_descends`,
    /// `HNN/LatticeDeposit.carry_zero`) and its bits with it.
    pub fn state_bits_without_collapse(&self) -> u64 {
        self.state_bits() + self.released_bits
    }
}

// -------------------------------------------------------------------------------------------
// the reference

/// What a refine reads its source state from: one strand's moment, the joint moment of sibling strands, or an
/// empty moment at the current (a recorded refine reads pressure only).
enum ReadSource<'m> {
    Moment(&'m MomentId),
    Joint(&'m [MomentId]),
    Empty,
}

/// [definition] **The exact host reference** of the execution port, with its declared pending
/// capacity and constitution budget, and an exposure's deadline if one is set. No step is declared:
/// every locus's step is certified at its deposit (`hnn::constitution`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Reference {
    pending_capacity: usize,
    budget: u64,
    deadline: Option<u64>,
    refining: bool,
    reception: Reception,
    consolidation: Option<ConsolidationContact>,
    boundary_memory: bool,
    material_continuation: bool,
}

/// [definition; agent-inferred, October 3; the
/// [reception carry](../../../../research/records/2026-10-03_THE_RECEPTION_CARRIES_THE_INTERIOR_CHANGE_THE_SOURCE_PORT_IMPOSES_THE_MOMENT_AND_REST_IS_COMPLETE_ABSORPTION.md)]
/// **How a reception's word opens.** The law is [`Reception::Carry`] at
/// [`Absorption::Nothing`] (`A = 0`, the record's §8): the declared constitution has no port that
/// absorbs an interior coordinate, so each reception opens on the change arriving at the last
/// crossing of the previous word read ([`Word::open_received`]), and it is the default.
/// [`Reception::Rest`] is the `A = I` limit: every word opens at rest at tick zero. Under the
/// carry the resident holds the one carried change, which each refine writes: several pending
/// ratios are consecutive words of one chain in refine order, and a commit acts on the motion where
/// it stands (record §8). The return stops at the opening.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reception {
    Rest,
    Carry(Absorption),
}

impl Reception {
    /// [definition; October 4, the reception carry §8] **What the admitted future's words open
    /// on**: on the continuing motion under the carry at `A = 0`, at rest otherwise (rest, and the
    /// carry at its `A = I` limit). The aeon's collapse keeps that future's diamond.
    pub fn opens(&self) -> Opens {
        match self {
            Reception::Carry(Absorption::Nothing) => Opens::OnMotion,
            Reception::Rest | Reception::Carry(Absorption::Complete) => Opens::AtRest,
        }
    }
}

/// [definition; agent-inferred, October 10; the LibriSpeech record §9] **The recording a first recorded
/// refine binds** ([`Reference::refine_recorded`]): the source ring whose resonator it drives, the driven
/// coordinate and the port's state lattice (`None`: the exact law).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RecordingDeclaration {
    pub ring: usize,
    pub coordinate: usize,
    pub lattice: Option<crate::hnn::constitution::Lattice>,
}

/// The recorded read a recorded refine runs: the wave, the first amplitude its Word consumes, and the
/// recording it binds, if first.
struct RecordedRead<'w> {
    wave: &'w crate::hnn::wave::MatchedWave,
    from: usize,
    bind: Option<RecordingDeclaration>,
    /// A committed projection's expected tick ([`Reference::refine_released`]): the recording's state, every
    /// remainder and the clock the tick must leave, checked before anything is published; the read then runs on a
    /// staged copy of the charts.
    expected: Option<ExpectedTick<'w>>,
}

/// [definition; agent-inferred, October 12; the ring columns record §5f; Codex's M2b review] **A recorded
/// refine's exterior passage**, kept with its pending slot and its arrived comparison so that a successor
/// reads the same recorded passage ([`Arrived::reread`]): the recording's opening (the carry it continued,
/// or the declaration it bound), the pressure amplitudes its Word consumed in order (one scalar per
/// consumed tick of one Word), and the recording carry the producing Word left. It is the participating
/// source boundary's exterior input of one comparison, the recorded counterpart of the pending ratio's
/// moment copy. It is released with its slot, or replaced with its arrived comparison at the next compare,
/// and counted in [`Resident::state_bits`]. It is never a record of the field's states, and no later Word
/// reads it: the recording continues from the resident's own carry.
#[derive(Clone, Debug, PartialEq)]
struct RecordedPassage {
    opening: RecordedOpening,
    pressure: crate::hnn::wave::MatchedWave,
    end: crate::hnn::word::RecordingCarry,
}

/// A recorded Word's recording opening, owned: the carry it continued, or the declaration it bound.
#[derive(Clone, Debug, PartialEq)]
enum RecordedOpening {
    Continue(crate::hnn::word::RecordingCarry),
    Bind(RecordingDeclaration),
}

impl RecordedOpening {
    fn as_opening(&self) -> crate::hnn::word::RecordingOpening<'_> {
        match self {
            RecordedOpening::Continue(carry) => crate::hnn::word::RecordingOpening::Continue(carry),
            RecordedOpening::Bind(bind) => crate::hnn::word::RecordingOpening::Bind {
                ring: bind.ring,
                coordinate: bind.coordinate,
                lattice: bind.lattice,
            },
        }
    }
}

impl RecordedPassage {
    /// Its exact bits: the opening carry's, every pressure amplitude's and the end carry's.
    fn bits(&self) -> u64 {
        let values = |values: &[Rat]| -> u64 {
            values.iter().map(|x| x.numer().bits() + x.denom().bits()).sum()
        };
        let opening = match &self.opening {
            RecordedOpening::Continue(carry) => recording_bits(carry),
            RecordedOpening::Bind(_) => 0,
        };
        opening + values(self.pressure.samples()) + recording_bits(&self.end)
    }
}

/// The exact bits of a recording carry: its state and its remainders, each value by its numerator's
/// and denominator's bits (its operands are the constitution's).
fn recording_bits(carry: &crate::hnn::word::RecordingCarry) -> u64 {
    let remainders = carry.remainders();
    carry
        .state()
        .into_iter()
        .chain([remainders.rate.as_slice(), &remainders.state[0], &remainders.state[1]])
        .flatten()
        .map(|x| x.numer().bits() + x.denom().bits())
        .sum()
}

/// The tick a committed projection expects: the selected (or the held zero-drive) executed step's state, every
/// remainder, its executed rate and the clock it reaches, with the prior carry's velocity and velocity remainder from
/// which the actual rate is derived (`ω = (w′ + ρ′_w − ρ_w + w)/2`, the inverse tick's identity).
pub(crate) struct ExpectedTick<'w> {
    pub(crate) state: [&'w [Rat]; 2],
    pub(crate) remainders: &'w crate::hnn::ring::ResonatorRemainders,
    pub(crate) rate: &'w [Rat],
    pub(crate) clock: usize,
    pub(crate) prior_velocity: &'w [Rat],
    pub(crate) prior_velocity_remainder: &'w [Rat],
}

impl ExpectedTick<'_> {
    /// Whether the held recording `carry` is this tick: state, every remainder, clock, and the actual rate derived
    /// from the carried states and remainders equal to the executed rate.
    fn met_by(&self, carry: &crate::hnn::word::RecordingCarry) -> bool {
        let width = self.rate.len();
        let remainder = |part: &[Rat], k: usize| part.get(k).cloned().unwrap_or_else(Rat::zero);
        let velocity = carry.state()[1];
        let rate_met = velocity.len() == width
            && (0..width).all(|k| {
                let derived = (&velocity[k] + remainder(&carry.remainders().state[1], k)
                    - remainder(self.prior_velocity_remainder, k)
                    + &self.prior_velocity[k])
                    / integer(2);
                derived == self.rate[k]
            });
        rate_met && carry.state() == self.state && carry.remainders() == self.remainders && carry.ticks() == self.clock
    }
}

/// [definition; agent-inferred, October 10; the departure record §17] **The producing carrier bound to its
/// pending ratio**: the actual Word's carrier `f_j = P^τ v_j` on the receiving ring at each of the slot's own
/// phases' epochs (the kept word's anchor rotated by the ratio's lift, as `R` reads it), with the commit of
/// the constitution the refine read at.
///
/// [definition] **A diagnostic copy, never deposit authority.** It is an owned value, so nothing revalidates
/// it after the producing read changes, and its pending and commit numbers are resident-local. A learned
/// relation is stepped only through [`Reference::step_physical_receiving`], which reads the carrier from the
/// held slot within the same call.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BoundCarrier {
    pub pending: PendingId,
    pub commit: u64,
    pub epochs: Vec<usize>,
    pub carriers: Vec<Vec<Rat>>,
    /// Each ring's phase `φ_g = ℓ_g mod P_g` at the slot's own current, ring 0 first, with its period.
    pub phase: Vec<(u64, u64)>,
}

/// [definition; agent-inferred, October 11; the LibriSpeech record §14; Codex's consumer 989b4a18] **A staged
/// recorded prospect** ([`Reference::recorded_prospect`]): immutable once staged; it binds the pending read and
/// its commit, the receiving chart `(ring, epoch)`, the reader, the carrier `f`, the recording's continuing point
/// (ring, coordinate, operands, lattice, clock, state and remainders) and the base `y_free` read from its
/// zero-drive prospect. Nothing that grows with the stream.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecordedProspect {
    pending: PendingId,
    commit: u64,
    chart: (usize, usize),
    reader: crate::hnn::wave::ModalReader,
    carrier: Vec<Rat>,
    carry: crate::hnn::word::RecordingCarry,
    base: Vec<Rat>,
}

impl RecordedProspect {
    /// The base `y_free`: the reader's reading of the recording ring's zero-drive prospect.
    pub fn base(&self) -> &[Rat] {
        &self.base
    }

    /// The receiving carrier `f` at the chart's epoch.
    pub fn carrier(&self) -> &[Rat] {
        &self.carrier
    }

    /// The receiving chart `(ring, epoch)`.
    pub fn chart(&self) -> (usize, usize) {
        self.chart
    }

    /// The clock the recording's next hop meets.
    pub fn clock(&self) -> usize {
        self.carry.ticks()
    }

    /// The correction `n = W f` a face stages on this prospect; refused for a face of another chart or reader.
    pub fn correction(&self, face: &crate::hnn::wave::TargetReceiving) -> Result<Vec<Rat>, HnnError> {
        if face.chart() != self.chart {
            return Err(HnnError::Unadmitted {
                reason: "a target face reads a prospect only at the chart it was founded on",
            });
        }
        face.predict(&self.reader, &self.carrier)
    }

    /// The prediction `y_free + W f`.
    pub fn predict(&self, face: &crate::hnn::wave::TargetReceiving) -> Result<Vec<Rat>, HnnError> {
        Ok(self.correction(face)?.iter().zip(&self.base).map(|(n, b)| n + b).collect())
    }

    /// [definition; agent-inferred, October 11; the LibriSpeech record §15 and §3 (M4, the certified choice);
    /// Codex's release contract, 989b4a18, and owner placement c87e737c] **Project a face's correction onto one
    /// admitted pressure**, read-only, before the next refine, from a caller-declared finite scalar control family:
    /// the index `s` within `admitted` (inclusive) on the declared `control` lattice, pressure `a = s·u_control`, that
    /// minimizes the ACTUAL carried objective `Φ_c(a) = ½(v_c(a) − n)ᵀG(v_c(a) − n)`, where `n = W f` is the face's
    /// correction and `v_c(a) = R(F_L(s_k, r_k; a)) − y_free` the executed carried step's news. The
    /// law projects onto the port's admitted drive image; `inverse_step` certifies the selected executed tick. Any
    /// modality's codec (its sample format, endpoints and grain) lives at the exterior caller.
    /// Certified: with `b` the exact unsplit drive column per unit pressure, `ε` an exact bound of `‖v_c(a) − a·b‖_G`
    /// over the declared family, the difference of two executed carried steps from the same prior carry (the driven
    /// and the free step, both splits) against the unsplit column, carried through the fixed reader and metric
    /// ([`crate::hnn::word::RecordingCarry`]'s split bounds; not the face's map enclosure), and
    /// `Q ≥ ‖v_c(a₀) − n‖_G = √(2Φ_c(a₀))` at the nearest admitted index `s₀` to the affine minimizer `a*`, any
    /// candidate with `Φ_c(a) ≤ Φ_c(a₀)` satisfies the closed inequality `‖a·b − n‖_G ≤ Q + ε`, its orthogonal part
    /// included. Every admitted index in that complete interval is evaluated on the executed step, the argmin fibre
    /// is kept whole, and the tie rule (the smaller `|s|`, then the smaller `s`) only chooses within it. The chosen
    /// step read backwards by the ring's exact inverse tick returns exactly its drive (the consumer equation).
    /// With `n = 0` the minimum is zero and silence lies in its fibre. With `n` an arrival's actual news the minimum
    /// is zero, and unique pressure recovery is certified exactly when the zero-cost fibre at the actual reading,
    /// `{a ∈ A : (v_c(a) − v)ᵀG(v_c(a) − v) = 0}`, is a singleton; otherwise the canonical choice may equal the actual
    /// pressure, but no identification is certified. Injectivity of `a ↦ [v_c(a)]` modulo `ker G` over all of `A` is a
    /// sufficient family-wide guarantee of singleton fibres; raw state injectivity is not, when `G` is semidefinite.
    /// A control grain inside the port's rounding cell aliases, and the tie rule then chooses silence. It is a
    /// certified projection, not the port's unique inverse (the reviewer, 983f574d, b597c450, e5012048). Refused, never
    /// truncated: a ceiling below one, a complete interval of more than `ceiling` unique candidate indices, and a
    /// null drive image (`bᵀGb = 0`).
    pub fn project_pressure(
        &self,
        face: &crate::hnn::wave::TargetReceiving,
        control: crate::hnn::constitution::Lattice,
        admitted: (i64, i64),
        ceiling: u64,
    ) -> Result<PressureProjection, HnnError> {
        let n = self.correction(face)?;
        self.project_of(&n, control, admitted, ceiling)
    }

    /// [definition; agent-inferred, October 11; the LibriSpeech record §16 (R2); Codex's R2 contract 427645916] **Project
    /// and authorize**: [`Self::project_pressure`]'s receipt with its private authority, the only route to a committed
    /// projection ([`Reference::refine_released`]). The authority binds this prospect's pending read and commit, the
    /// recording's continuing point (ring, coordinate, operands, lattice, clock, state and remainders), the selected
    /// index and pressure, its selected executed step whole, the clock it reaches and the argmin fibre's pressures.
    pub fn authorize(
        &self,
        face: &crate::hnn::wave::TargetReceiving,
        control: crate::hnn::constitution::Lattice,
        admitted: (i64, i64),
        ceiling: u64,
    ) -> Result<(PressureProjection, ProjectionAuthority), HnnError> {
        let n = self.correction(face)?;
        let projection = self.project_of(&n, control, admitted, ceiling)?;
        let unit = control.unit();
        let authority = ProjectionAuthority {
            pending: self.pending,
            commit: self.commit,
            chart: self.chart,
            carrier: self.carrier.clone(),
            carry: self.carry.clone(),
            pressure: projection.pressure.clone(),
            step: projection.step.clone(),
            clock: projection.clock,
            fibre: projection.fibre.iter().map(|s| Rat::from_integer((*s).into()) * &unit).collect(),
        };
        Ok((projection, authority))
    }

    pub(crate) fn project_of(&self, n: &[Rat], control: crate::hnn::constitution::Lattice, admitted: (i64, i64), ceiling: u64) -> Result<PressureProjection, HnnError> {
        let (lo, hi) = admitted;
        if lo > 0 || hi < 0 || n.len() != self.base.len() {
            return Err(HnnError::Unadmitted { reason: "a projection's admitted indices contain silence and its correction has the reading's width" });
        }
        // The ceiling counts the window's unique candidate indices; at least the seed's.
        if ceiling < 1 {
            return Err(HnnError::Unadmitted { reason: "a projection's candidate ceiling admits at least its seed" });
        }
        let within = |low: i64, high: i64| (i128::from(high) - i128::from(low) + 1) <= i128::from(ceiling);
        let reader = &self.reader;
        let carry = &self.carry;
        let unit = control.unit();
        let quadratic = |x: &[Rat]| -> Result<Rat, HnnError> { Ok(x.iter().zip(&reader.metric(x)?).map(|(a, b)| a * b).sum()) };
        let read = |state: &[Vec<Rat>; 2]| reader.read([&state[0], &state[1]]);
        // The exact unsplit drive image b, per unit pressure.
        let (one, zero) = (carry.prospect_step(&Rat::one(), None)?.state, carry.prospect_step(&Rat::zero(), None)?.state);
        let b: Vec<Rat> = read(&one)?.iter().zip(&read(&zero)?).map(|(x, y)| x - y).collect();
        let gb = reader.metric(&b)?;
        let kappa: Rat = b.iter().zip(&gb).map(|(x, y)| x * y).sum();
        // A null drive image (`bᵀGb = 0`: no pressure moves the reading) has no release: refused, never a
        // window truncated and credited as a minimization.
        if kappa.is_zero() {
            return Err(HnnError::Unadmitted { reason: "a release through a drive image that moves the reading (bᵀGb > 0)" });
        }
        let affine = n.iter().zip(&gb).map(|(x, y)| x * y).sum::<Rat>() / &kappa;
        // ε: the split bounds carried through the reader and the metric, |·| entrywise.
        let width = carry.operands().width();
        let (bound_u, bound_w) = carry.split_bounds();
        let basis = |j: usize| -> [Vec<Rat>; 2] {
            let mut state = [vec![Rat::zero(); width], vec![Rat::zero(); width]];
            state[j / width][j % width] = Rat::one();
            state
        };
        let rows = self.base.len();
        let mut reach = vec![Rat::zero(); rows];
        for j in 0..2 * width {
            let column = read(&basis(j))?;
            let m = if j < width { &bound_u } else { &bound_w };
            for (r, x) in reach.iter_mut().zip(&column) {
                *r += x.abs() * m;
            }
        }
        let mut epsilon_squared = Rat::zero();
        for i in 0..rows {
            let mut e = vec![Rat::zero(); rows];
            e[i] = Rat::one();
            let column = reader.metric(&e)?;
            for (k, g) in column.iter().enumerate() {
                epsilon_squared += g.abs() * &reach[i] * &reach[k];
            }
        }
        let epsilon = crate::ratio::disk::root_upper(&epsilon_squared);
        let evaluate = |s: i64| -> Result<(Vec<Rat>, Rat), HnnError> {
            let next = carry.prospect(&(Rat::from_integer(s.into()) * &unit))?;
            let v: Vec<Rat> = read(&next)?.iter().zip(&self.base).map(|(y, b)| y - b).collect();
            let r: Vec<Rat> = v.iter().zip(n).map(|(x, y)| x - y).collect();
            Ok((v, quadratic(&r)? / integer(2)))
        };
        let nearest = {
            let x = &affine / &unit;
            let floor = x.floor().to_integer();
            let s = if (&x - Rat::from_integer(floor.clone())) * integer(2) >= Rat::one() { floor + 1 } else { floor };
            num_traits::ToPrimitive::to_i64(&s).map_or(if x > Rat::zero() { hi } else { lo }, |s| s.clamp(lo, hi))
        };
        let (_, phi_nearest) = evaluate(nearest)?;
        let window_radius = &crate::ratio::disk::root_upper(&(&phi_nearest * integer(2))) + &epsilon;
        let window_squared = &window_radius * &window_radius;
        let affine_distance = |s: i64| -> Result<Rat, HnnError> {
            let p = Rat::from_integer(s.into()) * &unit;
            let x: Vec<Rat> = b.iter().zip(n).map(|(bb, nn)| bb * &p - nn).collect();
            quadratic(&x)
        };
        let (mut low, mut high) = (nearest, nearest);
        while low > lo && affine_distance(low - 1)? <= window_squared {
            if !within(low - 1, high) {
                return Err(HnnError::Unadmitted { reason: "a projection's complete window within its declared candidate ceiling" });
            }
            low -= 1;
        }
        while high < hi && affine_distance(high + 1)? <= window_squared {
            if !within(low, high + 1) {
                return Err(HnnError::Unadmitted { reason: "a projection's complete window within its declared candidate ceiling" });
            }
            high += 1;
        }
        let mut evaluated = Vec::new();
        for s in low..=high {
            let (v, phi) = evaluate(s)?;
            evaluated.push((s, v, phi));
        }
        let least = evaluated.iter().map(|(_, _, phi)| phi).min().expect("the window holds its nearest index").clone();
        // The physical argmin fibre, kept whole; the declared tie rule only chooses within it.
        let fibre: Vec<i64> = evaluated.iter().filter(|(_, _, phi)| *phi == least).map(|(s, _, _)| *s).collect();
        let chosen = *fibre.iter().min_by_key(|s| (s.unsigned_abs(), **s)).expect("a nonempty fibre");
        let (index, reached, phi) = evaluated.into_iter().find(|(s, _, _)| *s == chosen).expect("the chosen index was evaluated");
        let pressure = Rat::from_integer(index.into()) * &unit;
        // The consumer equation: the executed release step read backwards returns exactly its drive.
        let step = carry.prospect_step(&pressure, carry.lattice().as_ref())?;
        let drive = carry.operands().inverse_step(
            carry.ticks(),
            carry.state(),
            [&step.state[0], &step.state[1]],
            carry.remainders(),
            step.remainders(),
            carry.lattice().as_ref(),
        )?;
        if drive != carry.drive(&pressure) {
            return Err(HnnError::Unadmitted { reason: "a released step read backwards returns its own drive" });
        }
        let unreachable = n.iter().zip(&reached).map(|(x, y)| x - y).collect();
        Ok(PressureProjection { index, pressure, step, clock: carry.ticks() + 1, reached, unreachable, phi, fibre, affine, window: (low, high), epsilon })
    }
}

/// [definition; agent-inferred, October 11; the LibriSpeech record §15; the reviewer's contract 6dc4c9e0] **A certified
/// pressure projection** ([`RecordedProspect::project_pressure`]), a read-only receipt: the chosen admitted index and its
/// pressure `index·u_control`; the selected executed carried step whole (state, rate and every remainder) and the
/// clock it reaches; the news `v_c(s)` it reaches, the unresolved part `n − v_c(s)` and `Φ_c(s)`; the physical argmin
/// fibre (every evaluated index at the least `Φ_c`; the declared tie rule only chooses within it, and no
/// identifiability follows); the affine minimizer `a*` in pressure units; the evaluated window `[low, high]`; the
/// split bound `ε`. Its fields are diagnostics of a read-only projection, not an authority a consumer may commit. It is a
/// certified projection with an unresolved residual, not an inverse of a learned state, and not an emission: every
/// machine emission goes through `receiver::release`'s decision law, which a later consumer must join.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PressureProjection {
    pub index: i64,
    pub pressure: Rat,
    pub step: crate::hnn::ring::ResonatorStep,
    pub clock: usize,
    pub reached: Vec<Rat>,
    pub unreachable: Vec<Rat>,
    pub phi: Rat,
    pub fibre: Vec<i64>,
    pub affine: Rat,
    pub window: (i64, i64),
    pub epsilon: Rat,
}

/// [definition; agent-inferred, October 11; the LibriSpeech record §16 (R2); the reviewer's 4b2c7b59] **A
/// projection's commit receipt** ([`Reference::refine_released`]): the decision `receiver::release` returned; the
/// ACTUAL incident and executed step when committed (under `Hold`, zero and the zero-drive step, distinct from the
/// authority's selected ones); and the new pending read. Nothing is committed under any other arm.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProjectionCommit {
    pub decision: crate::receiver::release::ReleaseReturn,
    pub incident: Option<Rat>,
    pub step: Option<crate::hnn::ring::ResonatorStep>,
    pub pending: Option<PendingId>,
}

/// [definition; agent-inferred, October 11; the LibriSpeech record §17 (R3); the reviewer's 21a28ef2] **Constitutive
/// equality under the admitted retention quotient**: both constitutions collapsed by the admitted family's collapse
/// ([`crate::hnn::retention::collapse`], which keeps every retained locus's value, remainders and clock and releases the
/// rest whole), then compared whole. A collapse at an aeon's close is admitted; a changed retained value, transport
/// modulus or source law is not, whatever the commit counter says.
pub(crate) fn retained_equal(
    field: &Field,
    admitted: &[ReceivingPhases],
    opens: Opens,
    a: &Constitution,
    b: &Constitution,
) -> Result<bool, HnnError> {
    let quotient = |c: &Constitution| -> Result<Constitution, HnnError> {
        let mut c = c.clone();
        crate::hnn::retention::collapse(field, &mut c, admitted, opens)?;
        Ok(c)
    };
    Ok(quotient(a)? == quotient(b)?)
}

/// [definition; agent-inferred, October 11; the LibriSpeech record §17 (R3); the reviewer's 63f70d4b, c0329d5d] **A
/// staged endpoint prediction** ([`Reference::stage_endpoint`]): the pair's caller-declared binding identity (exterior
/// codec information, compared only for equality), the acoustic producing read (pending, commit, chart) and its
/// rotated terminal carrier `f_A`, the prediction `ŷ_T = W f_A` staged before the transcript's reception, and the
/// transcript resident's handle counter at staging (its endpoint read must be produced after it).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EndpointStage {
    pair: String,
    pending: PendingId,
    commit: u64,
    chart: (usize, usize),
    carrier: Vec<Rat>,
    prediction: Vec<Rat>,
    /// The producing contact whole (its map, statistics, metric, chart and grains): a receipt is admitted only on
    /// this exact contact, so a deposit in between, or a second deposit from a copy of this stage, is refused.
    contact: crate::hnn::wave::TargetReceiving<crate::hnn::wave::DeclaredMetric>,
    /// The transcript's static producing declaration before its reception (the reviewer's 2332f6fa): its constitution's
    /// receiving map `R_T` itself, the declared receiving phases' ring, terminal epoch and grain, and its handle counter
    /// (its endpoint read must come after). Its current and lift are not frozen: they advance as the passage is
    /// ingested, and the read's own rotation carries the terminal transport.
    transcript_map: ExactRatMatrix,
    transcript_phases: ReceivingPhases,
    transcript_field: Field,
    /// The transcript constitution at staging, bound under the admitted retention quotient
    /// ([`retained_equal`]): the retention law's collapse at an aeon's close is admitted, while any change of the
    /// retained producing data (a deposition, a changed transport modulus or source law) is refused, commit or not.
    transcript_constitution: Constitution,
    /// The admitted future the retention quotient is read under, fixed at staging (the reviewer's 9c330980): the
    /// admitted family and the opening law. The recipient may not choose the quotient that certifies it.
    transcript_admitted: Vec<ReceivingPhases>,
    transcript_opens: Opens,
    transcript_commit: u64,
    /// The transcript resident's occurrence and its handle count at staging: the endpoint read is a
    /// later handle of that occurrence or of a fork of it taken after the stage (G14: a count is
    /// compared only along its occurrence's lineage).
    staged_before: (Occurrence, u64),
    /// The participant's matched free read, when the stage reads the endpoint's news ([`Reference::stage_endpoint_news`]).
    free: Option<EndpointFree>,
}

impl EndpointStage {
    /// The acoustic terminal carrier `f_A`.
    pub fn carrier(&self) -> &[Rat] {
        &self.carrier
    }

    /// The staged prediction `ŷ_T`.
    pub fn prediction(&self) -> &[Rat] {
        &self.prediction
    }

    /// The matched free read `y°` the stage's news is read against, when bound.
    pub fn free(&self) -> Option<&[Rat]> {
        self.free.as_ref().map(|free| free.reading.as_slice())
    }
}

/// [definition; agent-inferred, October 11; the LibriSpeech record §17 (R4, revised on the reviewer's e3171a35,
/// 85374641)] **A participant's executed matched free read** ([`Reference::endpoint_free`]): its own refine at its
/// declared phases with nothing arriving, run on a transient copy from the opening the next arrival's refine will open
/// on (the same moment, carried change, current, commit and phases), read by [`Reference::receiving_carrier`] at the
/// declared terminal epoch, with its consumer equation `R y°` = the free read's returned logits checked. It keeps `y°`,
/// those logits and the opening's identity; the copy is dropped, so nothing grows with the stream. It is executed,
/// never transported: a moment is population-normalized and a contact solve reads the whole lift, so no
/// transport of an earlier read stands in for it. The cofuture of a driven participant is its next refine (its clock
/// advances only with arrivals). Implemented for an exact-current source-moment participant only: the free read runs
/// [`ExecutionPort::refine`], whose `admit_exact_current` refuses a participating world and a recording; a recording's
/// free read is its own owner ([`Reference::recorded_prospect`]), not interchangeable.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EndpointFree {
    reading: Vec<Rat>,
    logits: Vec<Rat>,
    /// The free read's actual opening (its carried change and absorption): the arrival's pending must open on it.
    opening: WordOpening,
    /// The reception policy and source moment the free refine actually ran under (its pending slot's).
    reception: Reception,
    moment: Option<MomentId>,
    /// The participant's aeon opening at the free read: an arrival whose feed closed an aeon opens on the carry that
    /// close released, so its opening is compared with this opening released by the same collapse.
    aeon: Vec<BigInt>,
    /// The participant's lifts at the free read (`λ_s`, every ring): the arrival's own lifts are read against them.
    lift: Vec<BigInt>,
}

impl EndpointFree {
    /// The free read `y°`.
    pub fn reading(&self) -> &[Rat] {
        &self.reading
    }

    /// Its returned logits `R y°`.
    pub fn logits(&self) -> &[Rat] {
        &self.logits
    }
}

/// [definition; agent-inferred, October 11; the LibriSpeech record §17 (R3)] **An endpoint contact's receipt**
/// ([`Reference::receive_endpoint`]): the transcript's terminal carrier `y_T`; the comparison `r = ŷ_T − y_T` and
/// `Φ = ½ rᵀ G_T r`; the newly reached comparison covectors (reported, never returned to either source: both
/// constitutions stay frozen) `g_W = G_T r f_Aᵀ`, `g_A = Wᵀ G_T r`, `g_T = −G_T r`; the terminal decoder's actual and
/// predicted logits through the transcript's own receiving map `R_T` and the predicted read at the receiving grain;
/// the exact kernel basis of `R_T` (the linear directions the terminal decoder discards; the class grain cells' fibres
/// are in the read, separately); and the contact's deposit under its cumulative certified law, when admitted.
#[derive(Debug, PartialEq)]
pub struct EndpointReceipt {
    /// The matched free read `y°`, the news `v = y_T − y°` and the free read's own leaders at the grain, when the stage
    /// bound a free read (R4); `None` for an R3 stage.
    pub free: Option<Vec<Rat>>,
    pub news: Option<Vec<Rat>>,
    pub free_leaders: Option<Vec<usize>>,
    /// Whether an aeon closed between the free read and the arrival (its opening then compared released); `None` for R3.
    pub aeon_closed: Option<bool>,
    /// Each ring's lift advance `λ_a − λ_s` from the free read to the arrival; `None` for R3.
    pub lift_advance: Option<Vec<BigInt>>,
    /// The free read's partial carrier covector `+G r`, reported only; `None` for R3.
    pub reached_free: Option<Vec<Rat>>,
    pub reading: Vec<Rat>,
    pub residual: Vec<Rat>,
    pub phi: Rat,
    pub reached_contact: Vec<Vec<Rat>>,
    pub reached_acoustic: Vec<Rat>,
    pub reached_transcript: Vec<Rat>,
    pub actual_logits: Vec<Rat>,
    pub predicted_logits: Vec<Rat>,
    pub predicted: crate::hnn::receiving::ReceivingRead,
    pub kernel: Vec<Vec<Rat>>,
    /// The release over the staged read's action family: every leading class of `predicted` at the receiving grain
    /// (a tie kept plural), decided by `receiver::release` at tolerance zero under the holding rule over the discrete
    /// class separation; the class emitted only when released. Labels denote classes at this endpoint receiver only.
    pub leaders: Vec<usize>,
    pub release: crate::receiver::release::ReleaseReturn,
    pub emitted: Option<usize>,
    pub deposit: Option<Result<crate::hnn::wave::TargetStep, HnnError>>,
}

/// [definition; agent-inferred, October 11; the LibriSpeech record §16 (R2)] **A projection's authority**
/// ([`RecordedProspect::authorize`]): opaque; every field is private and the only constructor is `authorize`.
/// [`Reference::refine_released`] borrows it and alone may commit it. A commit advances the held recording, so the
/// same authority is then spent by producer mismatch; reuse of an equal copy on equivalent producer data is what the
/// scoped contract permits (no resident identity is claimed).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProjectionAuthority {
    pending: PendingId,
    commit: u64,
    chart: (usize, usize),
    carrier: Vec<Rat>,
    carry: crate::hnn::word::RecordingCarry,
    pressure: Rat,
    step: crate::hnn::ring::ResonatorStep,
    clock: usize,
    fibre: Vec<Rat>,
}

impl ProjectionAuthority {
    /// The same authority read at another chart (a guard's differing-chart case only).
    #[cfg(test)]
    pub(crate) fn at_chart(&self, chart: (usize, usize)) -> Self {
        Self { chart, ..self.clone() }
    }

    /// The selected pressure.
    pub fn pressure(&self) -> &Rat {
        &self.pressure
    }

    /// The clock the selected tick reaches.
    pub fn clock(&self) -> usize {
        self.clock
    }

    /// **The argmin fibre's width**, through the receiver's width owner ([`crate::receiver::face::ReceiverWidth::
    /// issued`], computed here exactly): the fibre is one-dimensional and kept whole in increasing order, so its
    /// supremum diameter is `max(a) − min(a)`, attained by its two extrema (a `Pair` witness over the whole fibre), or
    /// zero with a `Point` witness for a singleton. A lawful partition of the width computation: no pairwise
    /// enumeration and no family cap trims the fibre.
    pub fn width(&self) -> Result<crate::receiver::face::ReceiverWidth, HnnError> {
        use crate::receiver::face::{DiameterNorm, ReceiverWidth, WidthWitness};
        let read = self.fibre.len();
        let (diameter, attaining) = match (self.fibre.first(), self.fibre.last()) {
            (Some(low), Some(high)) if read > 1 => (high - low, WidthWitness::Pair { left: 0, right: read - 1 }),
            _ => (Rat::zero(), WidthWitness::Point),
        };
        Ok(ReceiverWidth::issued(
            "the recording port",
            "a pressure projection's whole argmin fibre (one-dimensional, in increasing order)",
            DiameterNorm::Supremum,
            diameter,
            attaining,
            read,
        )?)
    }
}

/// [definition; agent-inferred, October 11; Codex's consumer 989b4a18] **A recorded arrival**
/// ([`Reference::recorded_arrival`]): the reading `y` and the news `v = y − y_free` of the hop its prospect
/// awaited, read for scoring before any deposit. [`RecordedArrival::deposit`] consumes this value; the consumer
/// issues and deposits one arrival per hop and retires the pending read. No general at-most-once guarantee is
/// claimed: [`Reference::recorded_arrival`] is read-only and may issue another value from the same prospect.
#[derive(Debug, PartialEq, Eq)]
pub struct RecordedArrival<'p> {
    prospect: &'p RecordedProspect,
    reading: Vec<Rat>,
    news: Vec<Rat>,
}

impl RecordedArrival<'_> {
    /// The reading `y` of the actual successor.
    pub fn reading(&self) -> &[Rat] {
        &self.reading
    }

    /// The news `v = y − y_free`.
    pub fn news(&self) -> &[Rat] {
        &self.news
    }

    /// **Deposit the arrival** under the face's unchanged law: `TargetReceiving::receive(reader, f, v)`, so the
    /// face's `H = H₀ + Σ f fᵀ`, `B = Σ v fᵀ` and its carried certificate are the existing law's on the news.
    /// Two comparisons, apart: the scored own-arrival news comparison `Φ(y_free + W f, y) = ½(v − W f)ᵀ G (v − W f)`,
    /// which a published step may raise; and the cumulative prior-weighted `J` over the absorbed `(f, v)`, whose
    /// nonincrease the step certifies (publish iff `J(W′) ≤ J(W)`). Refused whole for a face of another chart or
    /// reader, or an arrival off the face's lattices or bound.
    pub fn deposit(self, face: &mut crate::hnn::wave::TargetReceiving) -> Result<crate::hnn::wave::TargetStep, HnnError> {
        if face.chart() != self.prospect.chart {
            return Err(HnnError::Unadmitted {
                reason: "a target face receives a prospect's arrival only at the chart it was founded on",
            });
        }
        face.receive(&self.prospect.reader, &self.prospect.carrier, &self.news)
    }
}

impl BoundCarrier {
    /// The joint phase `φ = Σ_g φ_g Π_(h<g) P_h` and the joint ring's cell count `Π_g P_g`; `None` past `u64`.
    pub fn joint_phase(&self) -> Option<(u64, u64)> {
        let (mut phase, mut cells) = (0u64, 1u64);
        for &(p, period) in &self.phase {
            phase = phase.checked_add(cells.checked_mul(p)?)?;
            cells = cells.checked_mul(period)?;
        }
        Some((phase, cells))
    }
}

impl Reference {
    /// [definition; agent-inferred, October 10; the departure record §17] **Read the producing carrier at a
    /// pending ratio** (host `Reference` only, read-only): the slot's own phases, its kept word and its lift,
    /// so the provenance is the producer's own. Refused at an unknown pending ratio, at a slot whose kept read
    /// was dropped (a clone reads again), at a kept read whose commit is not the resident's contemporary
    /// constitution, and at an epoch with no anchor. It returns no comparison and changes nothing.
    pub fn receiving_carrier(&self, resident: &Resident, pending: &PendingId) -> Result<BoundCarrier, HnnError> {
        let slot = resident
            .pending
            .get(pending)
            .ok_or(HnnError::UnknownHandle { handle: Handle::Pending(*pending) })?;
        let kept = slot.kept.as_ref().ok_or(HnnError::Unadmitted {
            reason: "a pending ratio's kept read (a cloned slot reads again)",
        })?;
        if kept.commit != resident.constitution.commit() {
            return Err(HnnError::Unadmitted {
                reason: "the kept read is the contemporary constitution's",
            });
        }
        let phases = slot.ratio.phases();
        let current = slot.ratio.current(&resident.field)?;
        let ring = resident.field.ring(phases.ring());
        let phase = resident
            .field
            .rings()
            .iter()
            .zip(current.lift())
            .map(|(r, lift)| {
                let period = BigInt::from(r.period());
                let p = ((lift % &period) + &period) % &period;
                num_traits::ToPrimitive::to_u64(&p).map(|p| (p, r.period()))
            })
            .collect::<Option<Vec<_>>>()
            .ok_or(HnnError::Unadmitted { reason: "a ring's phase below its period" })?;
        let epochs: Vec<usize> = phases.epochs().collect();
        let carriers = epochs
            .iter()
            .map(|&epoch| {
                kept.word
                    .anchor(epoch, phases.ring())
                    .map(|anchor| ring.rotate(anchor, &current.lift()[phases.ring()]))
                    .ok_or(HnnError::WordEnded { ticks: epoch })
            })
            .collect::<Result<Vec<_>, _>>()?;
        Ok(BoundCarrier { pending: *pending, commit: kept.commit, epochs, carriers, phase })
    }

    /// [definition; agent-inferred, October 11; the library endgame record §6, L2] **Refine on the joint moment
    /// of sibling strands** ([`SourceMoment::joined`]): the field's source state at the cut when several strands
    /// share its Current, each entering only its own source rings. The pending ratio holds the joint counts, so
    /// the later compare's return reaches each strand's source port through the counts that strand placed, and
    /// no other. Every other disposition is [`ExecutionPort::refine`]'s.
    pub fn refine_joint(
        &self,
        resident: &mut Resident,
        moments: &[MomentId],
        phases: &ReceivingPhases,
    ) -> Result<
        (PendingId, RefineReturn),
        HnnError,
    > {
        resident.admit_exact_current()?;
        for moment in moments {
            resident.issuer.admit(moment)?;
        }
        self.refine_read(resident, ReadSource::Joint(moments), phases, None)
    }

    /// The read shared by [`ExecutionPort::refine`], [`Reference::refine_joint`] and
    /// [`Reference::refine_recorded`], after each one's admission.
    fn refine_read(
        &self,
        resident: &mut Resident,
        moment: ReadSource<'_>,
        phases: &ReceivingPhases,
        recorded: Option<RecordedRead<'_>>,
    ) -> Result<
        (PendingId, RefineReturn),
        HnnError,
    > {
        if resident.pending.len() >= self.pending_capacity {
            return Err(HnnError::PendingCapacity {
                capacity: self.pending_capacity,
            });
        }
        // One chain in refine order under the carry: the word opens on the end of the last word
        // read, whether or not that word's comparison is still pending (the reception carry §8).
        let opening = match self.reception {
            Reception::Rest => WordOpening::Rest,
            Reception::Carry(absorption) => match &resident.carried {
                Some(carry) => WordOpening::Received {
                    carry: carry.clone(),
                    absorption,
                },
                None => WordOpening::Rest,
            },
        };
        // A recorded refine reads pressure only: its moment is opened empty at the current, with no
        // `Encoded` passage behind it.
        let opened;
        let source = match moment {
            ReadSource::Moment(moment) => resident
                .moments
                .get(moment)
                .ok_or(HnnError::UnknownHandle {
                    handle: Handle::Moment(*moment),
                })?,
            ReadSource::Joint(moments) => {
                let strands = moments
                    .iter()
                    .map(|moment| {
                        resident.moments.get(moment).ok_or(HnnError::UnknownHandle {
                            handle: Handle::Moment(*moment),
                        })
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                opened = SourceMoment::joined(&resident.field, &strands)?;
                &opened
            }
            ReadSource::Empty => {
                opened = SourceMoment::open(&resident.field, &resident.current);
                &opened
            }
        };
        let ratio = PendingRatio::produce(
            &resident.current,
            source,
            &resident.address,
            phases,
            resident.constitution.commit(),
        )?;
        let id: PendingId = resident.next_handle()?;
        // A committed projection reads on a staged copy of the charts, published only with the rest.
        let mut staged_charts = recorded.as_ref().filter(|read| read.expected.is_some()).map(|_| resident.charts.clone());
        let field = &resident.field;
        let start = Instant::now();
        let rides = resident.rides_rings();
        let mut recorded_opening = None;
        let (word, faces) = match &recorded {
            None => {
                #[cfg(test)]
                if let Some(read) = consolidation::partitioned_read_for_test(
                    &ratio, field, &resident.constitution, &mut resident.charts,
                    &opening, rides,
                )? { read } else {
                    ratio.read_riding(field, &resident.constitution, &mut resident.charts, &opening, rides)?
                }
                #[cfg(not(test))]
                ratio.read_riding(field, &resident.constitution, &mut resident.charts, &opening, rides)?
            }
            Some(read) => {
                let recording = match (&resident.recording, &read.bind) {
                    (Some(carry), None) => RecordedOpening::Continue(carry.clone()),
                    (None, Some(bind)) => RecordedOpening::Bind(*bind),
                    _ => {
                        return Err(HnnError::Unadmitted {
                            reason: "a recording binds at its first recorded refine and continues after it",
                        });
                    }
                };
                recorded_opening = Some(recording.clone());
                let recording = recording.as_opening();
                let charts = match staged_charts.as_mut() {
                    Some(staged) => staged,
                    None => &mut resident.charts,
                };
                ratio.read_recorded_riding(
                    field,
                    &resident.constitution,
                    rides.then_some(&resident.constitution),
                    charts,
                    &opening,
                    recording,
                    read.wave,
                    read.from,
                    Some(&mut resident.prepared_recorded),
                )?
            }
        };
        let recording_carry = match &recorded {
            Some(_) => Some(word.recording_carry()?),
            None => None,
        };
        // The exterior passage the recorded Word consumed, kept with its slot for a successor's re-read.
        let recorded_passage = match (&recorded, recorded_opening, &recording_carry) {
            (Some(read), Some(opening), Some(end)) => {
                let consumed = phases.junction_steps().saturating_sub(1);
                let samples = read
                    .wave
                    .samples()
                    .get(read.from..read.from + consumed)
                    .ok_or(HnnError::Wave {
                        what: "the amplitudes a recorded forward word consumes",
                    })?
                    .to_vec();
                Some(RecordedPassage {
                    opening,
                    pressure: crate::hnn::wave::MatchedWave::new(
                        read.wave.admittance().clone(),
                        read.wave.hop().clone(),
                        samples,
                    )?,
                    end: end.clone(),
                })
            }
            _ => None,
        };
        // The consumer equation of a committed projection, before anything is published.
        if let (Some(RecordedRead { expected: Some(expected), .. }), Some(carry)) = (&recorded, &recording_carry) {
            if !expected.met_by(carry) {
                return Err(HnnError::Unadmitted {
                    reason: "a committed tick equals its projection's expected executed step, checked before publication",
                });
            }
        }
        let read = start.elapsed();
        let ended = match self.reception {
            Reception::Rest => None,
            Reception::Carry(absorption) => Some(word.reception_end()?.absorbed(absorption)),
        };
        let start = Instant::now();
        let released = word.released()?;
        let path = path_attenuation(
            field,
            ratio.anchor(),
            phases.ring(),
            phases.last_epoch(),
            phases.grain(),
        )?;
        let reached: Vec<Locus> = Diamond::opened(field, phases, &opening.support(field))
            .retained(field)
            .into_iter()
            .filter(|locus| !resident.constitution.released().contains(locus))
            .collect();
        let mut work = ExactWork::nothing();
        wrote_all(&mut work, faces.logits.iter().flatten());
        for _ in 0..released.ticks {
            work.stepped();
        }
        let ticks = vec![released.ticks as u64; field.rings().len()];
        let mut receipt = receipt(
            field,
            &ticks,
            field.step(),
            work,
            ReceiptDetail::Refine {
                reached,
                released_power: released.power.clone(),
                peak_bits: released.peak_bits,
                path,
                charts: released.charts.clone(),
                remainders: released.remainders.clone(),
                last: released.last.clone(),
                resonators: released.resonators.clone(),
                // Under `A = 0` the word's motion carries from its last crossing (record B §2.4):
                // its balance is read to that crossing, whose change the carry holds.
                word: Box::new(match (&ended, &self.reception) {
                    (Some(carry), Reception::Carry(Absorption::Nothing)) => {
                        WordBalance::carried(&released, carry.change.clone())
                    }
                    _ => WordBalance::of(&released),
                }),
            },
        )?;
        receipt.balances = released.balances.whole()?.to_vec();
        receipt.unresolved = faces.faces.iter().map(|face| face.fibres()).collect();
        let order = source_order(field, ratio.anchor(), ratio.moment().cells());
        let kept = KeptRead {
            commit: resident.constitution.commit(),
            word: word.keep(),
            faces: faces.clone(),
        };
        // Publication. On the expected-tick (staged) path nothing before this line changed the resident; an ordinary
        // read has already refined the resident's charts in place.
        resident.tally.read(&released.charts);
        if let Some(staged) = staged_charts {
            resident.charts = staged;
        }
        resident.wall.refine_read += read;
        resident.wall.release += start.elapsed();
        resident.issuer.publish(&id)?;
        resident.pending.insert(
            id,
            PendingSlot {
                ratio,
                emitted: faces.logits.clone(),
                kept: Some(kept),
                opening,
                reception: self.reception,
                // One strand's read names its moment; a joint or recorded read names none.
                moment: match moment {
                    ReadSource::Moment(moment) => Some(*moment),
                    ReadSource::Joint(_) | ReadSource::Empty => None,
                },
                recorded: recorded_passage,
                committed: false,
                emission: None,
                return_source: None,
                founded: None,
                returned: None,
            },
        );
        // The word ran: its end is the motion the next refine opens on, and the motion every
        // commit until then acts on (the reception carry §8).
        if ended.is_some() {
            resident.carried = ended;
            resident.carried_error = None;
        }
        if recording_carry.is_some() {
            resident.recording = recording_carry;
        }
        Ok((
            id,
            InteractionReturn {
                forward: Component::Present(faces),
                pullback: Component::Absent(
                    "refine is forward only; its word is kept for the compare at its commit",
                ),
                deposit: Component::Absent("refine publishes only faces"),
                order: Component::Present(order),
                phases: Component::Present(vec![phases.clone()]),
                receipt,
            }
            .issued::<RefineOperation>()
            .map_err(crate::holon::HolonError::from)?,
        ))
    }

    /// [definition; agent-inferred, October 10; the LibriSpeech record §9] **The boundary-driven pending
    /// producer**: a refine on pressure alone (its moment opened empty at the current, no `Encoded`)
    /// whose Word a recording drives at a loaded source ring
    /// ([`crate::hnn::word::Word::open_received_recorded`]): its `e_max − 1` ticks consume the wave's
    /// amplitudes from `from` on, its anchors are frozen in the pending slot with the commit they were
    /// read at, the carried change is written as any refine writes it, and the recording's continuing
    /// point beside it. The first recorded refine binds the recording (`bind`); each later one continues
    /// it and takes no `bind`. Refused before any change unless the reception carries motion absorbing
    /// nothing, and on the participating World, a held contact variation or an inexact current, as the
    /// plain refine is; the slot's carrier is read and `W_phys` stepped through
    /// [`Reference::receiving_carrier`] and [`Reference::step_physical_receiving`], which need no material
    /// return. Every consumer without the recording's transport refuses while it is held.
    #[allow(clippy::too_many_arguments)]
    pub fn refine_recorded(
        &self,
        resident: &mut Resident,
        phases: &ReceivingPhases,
        wave: &crate::hnn::wave::MatchedWave,
        from: usize,
        bind: Option<RecordingDeclaration>,
    ) -> Result<
        (PendingId, RefineReturn),
        HnnError,
    > {
        if !matches!(self.reception, Reception::Carry(Absorption::Nothing)) {
            return Err(HnnError::Unadmitted {
                reason: "a recorded refine carries the motion, absorbing nothing",
            });
        }
        resident.admit_recorded_current()?;
        self.refine_read(resident, ReadSource::Empty, phases, Some(RecordedRead { wave, from, bind, expected: None }))
    }

    /// [definition; agent-inferred, October 12; the R6 contract's J1, the source-role join] **A recorded refine joined
    /// to a source strand**: [`Self::refine_recorded`] with the resident's open strand `moment` read on the same Word
    /// beside the recording. The recording drives its ring by pressure alone and the strand enters its own source ring
    /// (`hnn::moment` strands: a strand's open storage is zero off its own ring), so the Word's receiver hears both
    /// sources through the field's contacts. Refused before any change where the strand imposes on the recorded ring's
    /// port ([`crate::hnn::word::Word::open_received_recorded`]). The pending slot names its strand and keeps its
    /// recorded passage, so a successor re-reads the same pressure with the same strand.
    pub fn refine_recorded_with(
        &self,
        resident: &mut Resident,
        moment: &MomentId,
        phases: &ReceivingPhases,
        wave: &crate::hnn::wave::MatchedWave,
        from: usize,
        bind: Option<RecordingDeclaration>,
    ) -> Result<(PendingId, RefineReturn), HnnError> {
        if !matches!(self.reception, Reception::Carry(Absorption::Nothing)) {
            return Err(HnnError::Unadmitted {
                reason: "a recorded refine carries the motion, absorbing nothing",
            });
        }
        resident.admit_recorded_current()?;
        resident.issuer.admit(moment)?;
        self.refine_read(resident, ReadSource::Moment(moment), phases, Some(RecordedRead { wave, from, bind, expected: None }))
    }

    /// The staged recorded refine with a declared expected tick (crate-private): the transaction
    /// [`Self::refine_released`] runs, exposed so a guard can reach its post-tick refusal with a wrong expectation.
    pub(crate) fn refine_expected(
        &self,
        resident: &mut Resident,
        phases: &ReceivingPhases,
        wave: &crate::hnn::wave::MatchedWave,
        expected: ExpectedTick<'_>,
    ) -> Result<PendingId, HnnError> {
        if !matches!(self.reception, Reception::Carry(Absorption::Nothing)) {
            return Err(HnnError::Unadmitted { reason: "a recorded refine carries the motion, absorbing nothing" });
        }
        resident.admit_recorded_current()?;
        Ok(self.refine_read(resident, ReadSource::Empty, phases, Some(RecordedRead { wave, from: 0, bind: None, expected: Some(expected) }))?.0)
    }

    /// The kept native Word's blind combined complex diagnostic, at the contemporary material.
    /// No read is substituted when absent or stale. This remains the lower release's physical
    /// fibre reading; it is not the learned conditional output selector. Whole-section
    /// generation uses [`Reference::conditional_receiving_read`] with detached output prefixes
    /// and the scored population, retaining the combined phase/fibre separately.
    pub fn release_faces(&self, resident: &Resident, pending: &PendingId) -> Result<Faces, HnnError> {
        resident.issuer.admit(pending)?;
        let commit = resident.constitution.commit();
        let slot = resident.pending.get(pending).ok_or(HnnError::UnknownHandle {
            handle: Handle::Pending(*pending),
        })?;
        let kept = slot.kept.as_ref().filter(|kept| kept.commit == commit).ok_or(HnnError::Unadmitted {
            reason: "a release reads its slot's own kept read at the contemporary constitution",
        })?;
        Ok(slot.ratio.against(&resident.constitution, &kept.faces, &[])?.faces)
    }

    /// [definition; agent-inferred, October 12; R6's M3] **An arrival's admission before anything moves**, one owner
    /// for a committed release and a returned consequence: the aeon not awaiting its close, the cells admitted by the
    /// field, and, onto an existing strand, the strand issued by this resident, present, and of the cells' source
    /// incidence. A refusal here changes nothing. The capacity, sibling and recorded-lift refusals inside `ingest` come
    /// after, before its publication, and their disposition restores the strand (the callers' own law).
    fn admit_arrival(
        resident: &Resident,
        strand: Option<&MomentId>,
        cells: &crate::hnn::encoding::Encoded,
    ) -> Result<(), HnnError> {
        if resident.aeon.awaiting {
            return Err(HnnError::AeonAwaitingClose);
        }
        resident.field.admit(cells)?;
        if let Some(id) = strand {
            resident.issuer.admit(id)?;
            let moment = resident.moments.get(id).ok_or(HnnError::UnknownHandle { handle: Handle::Moment(*id) })?;
            if !cells.sources().iter().map(|&(ring, _)| ring).eq(moment.incidence().iter().copied()) {
                return Err(HnnError::Unadmitted { reason: "an arrival enters a strand of its own source incidence" });
            }
        }
        Ok(())
    }

    /// [definition; agent-inferred, October 12; R6's M3, "a teaching comparison then uses only an actually returned
    /// receiver consequence at its own section"] **Return an exterior consequence to a slot**: `cells`, declared by the
    /// caller as the world's return after the slot's read (the trusted boundary), enters the slot's own strand (its
    /// read's, or the one its committed emission founded) as its next arrival through the existing driven arrival
    /// (`ingest`), and is bound to the slot as the one target it compares against while the resident is generating.
    /// A slot with no strand (a pressure-only read whose response was held, undeclared, or not acted on) has its
    /// strand founded by the consequence, as a committed emission founds one, so a first held response is corrected
    /// like an emitted one.
    /// Its window is the slot's, admitted before anything moves: one cell for the slot's one receiving phase (a wider
    /// aperture is not admitted here), which always enters whole. The bound cell is retained as the compare consumes it, its
    /// classes and its target phases from the slot's anchor ([`ReturnedTarget`]), and counted in the slot's bits.
    /// Refused with nothing moved when the slot is unknown, already
    /// holds a consequence, or the aeon awaits its close; an arrival refused before publication
    /// restores the strand's moment, as [`Self::commit_release`] does.
    pub fn return_consequence(
        &self,
        resident: &mut Resident,
        pending: PendingId,
        cells: &crate::hnn::encoding::Encoded,
    ) -> Result<IngestReturn, HnnError> {
        resident.issuer.admit(&pending)?;
        let slot = resident.pending.get(&pending).ok_or(HnnError::UnknownHandle {
            handle: Handle::Pending(pending),
        })?;
        if slot.returned.is_some() {
            return Err(HnnError::Unadmitted { reason: "a slot's consequence is returned once" });
        }
        // The slot's own strand, or none: the consequence then founds it.
        let strand = slot.moment.or(slot.founded);
        // The target as the slot's compare consumes it, read before anything moves.
        let target = ReturnedTarget::read(&resident.field, &slot.ratio, cells)?;
        // The return's window is the slot's: one cell for its one receiving phase, admitted before anything moves (a
        // single cell always enters; a wider span could stop at a carry-out with part of it unentered).
        if slot.ratio.phases().aperture() != 1 || cells.len() != 1 {
            return Err(HnnError::Unadmitted {
                reason: "a returned consequence is one cell, the slot's one receiving phase",
            });
        }
        Self::admit_arrival(resident, strand.as_ref(), cells)?;
        let kept = strand.and_then(|id| resident.moments.get(&id).cloned());
        // A founding return's strand is the one handle the ingest adds.
        let open: Option<std::collections::BTreeSet<MomentId>> =
            strand.is_none().then(|| resident.moments.keys().copied().collect());
        let (moment, ingested) = match self.ingest(resident, strand.as_ref(), cells) {
            Ok(entered) => entered,
            Err(error) => {
                if let (Some(id), Some(moment)) = (strand, &kept) {
                    resident.moments.entry(id).or_insert_with(|| moment.clone());
                }
                // A refusal after the cell published leaves it in the strand: it is bound all the same (with the
                // strand it founded), so a retry is refused as returned once rather than ingested twice.
                let founded = open
                    .as_ref()
                    .and_then(|before| resident.moments.keys().find(|id| !before.contains(id)).copied());
                let moved = match strand {
                    Some(id) => resident.moments.get(&id) != kept.as_ref(),
                    None => founded.is_some(),
                };
                if moved && let Some(slot) = resident.pending.get_mut(&pending) {
                    slot.returned = Some(target);
                    if strand.is_none() {
                        slot.founded = founded;
                    }
                }
                return Err(error);
            }
        };
        if ingested.forward.cells != 1 {
            return Err(HnnError::Unadmitted { reason: "a returned consequence enters whole before it is bound" });
        }
        if let Some(slot) = resident.pending.get_mut(&pending) {
            slot.returned = Some(target);
            if strand.is_none() {
                slot.founded = Some(moment);
            }
        }
        Ok(ingested)
    }

    /// [definition; agent-inferred, October 12; R6's M3, "the joined-decoder-to-continuation authority"] **Commit a
    /// region's release as the strand's next driven arrival.** The release is read from the slot's blind combined face
    /// ([`Self::release_faces`]: its own kept read at the contemporary constitution with the landmark tree, no
    /// target known), its one region's face, by the class-release law ([`ClassRelease`]). A slot without that read is
    /// refused, with no read substituted. The slot stays open and committed: no comparison grades it against a caller's
    /// label, only against the exterior consequence returned to it ([`Self::return_consequence`]), which is how a
    /// failed action is learned from. A caller that awaits no consequence discards it.
    /// - `Released` with a class the entrance's declared incidence enters: that class's label enters the strand
    ///   `strand` (or founds it) through the existing driven arrival (`ingest`). Slots read afterwards compare only a
    ///   returned exterior consequence (`Resident::generated`).
    /// - `Released` with a class no declared label enters: no arrival, and the commit says so.
    /// - `Hold`: no emission and no arrival.
    ///
    /// **Refusals.** Checked before the release is read, with nothing moved: an unknown slot, a slot already committed
    /// (one decision, one action), a slot whose consequence returned, a strand other than the slot's own read's (a read
    /// without one founds a strand, bound to the slot), a stale or absent kept read, an aeon awaiting its close, an
    /// unknown strand, and a strand whose source incidence is not the entrance's.
    /// A refusal from the arrival itself leaves the slot open. Where `ingest` refuses before publishing (the moment's
    /// own refusals, the sibling synchronization, the recorded-lift check), it discards the open and restores the
    /// `Current`, and the strand's moment is restored here, so the resident reads as before. A strand this commit
    /// would have founded consumes the handle it was issued. A refusal after `ingest` publishes (the address
    /// register's clock check, an internal shape) follows `ingest`'s own disposition; since the emission then stands in
    /// the strand, the resident is marked generating all the same. The caller closes an aeon whose
    /// clock the arrival carries out, as for any ingest.
    ///
    /// [`ClassRelease`]: crate::hnn::prediction::ClassRelease
    pub fn commit_release(
        &self,
        resident: &mut Resident,
        pending: PendingId,
        entrance: &crate::hnn::encoding::DrivenEntrance,
        strand: Option<&MomentId>,
    ) -> Result<ReleaseCommit, HnnError> {
        resident.issuer.admit(&pending)?;
        // One decision, one action, before its consequence: a slot commits once, never after a consequence returned to
        // it, and acts on its own read's strand (or founds one where its read had none).
        let own = resident.pending.get(&pending).ok_or(HnnError::UnknownHandle {
            handle: Handle::Pending(pending),
        })?;
        if own.committed {
            return Err(HnnError::Unadmitted { reason: "a slot's release is committed once" });
        }
        if own.returned.is_some() {
            return Err(HnnError::Unadmitted { reason: "a slot whose consequence returned commits no release" });
        }
        if strand != own.moment.as_ref() {
            return Err(HnnError::Unadmitted { reason: "a release enters its slot's own strand" });
        }
        // The strand is the entrance's own: an arrival of its first label is admitted onto it before the release is read.
        let probe = entrance.admit(&resident.field, &[vec![0]]).map_err(HnnError::from)?;
        Self::admit_arrival(resident, strand, &probe[0])?;
        let commit = resident.constitution.commit();
        let faces = self.release_faces(resident, &pending)?;
        let [face] = faces.faces.as_slice() else {
            return Err(HnnError::Unadmitted { reason: "a committed release reads one region per slot" });
        };
        let release = crate::hnn::prediction::ClassRelease::of_face(face)?;
        let label = release.emitted.map(|class| entrance.incidence().label(class));
        let arrival = match label {
            Some(Some(label)) => {
                let encoded = entrance.admit(&resident.field, &[vec![label]]).map_err(HnnError::from)?;
                let kept = strand.and_then(|id| resident.moments.get(id).cloned().map(|moment| (*id, moment)));
                // A founding emission's strand is the one handle the ingest adds.
                let open: Option<std::collections::BTreeSet<MomentId>> =
                    strand.is_none().then(|| resident.moments.keys().copied().collect());
                let (moment, ingested) = match self.ingest(resident, strand, &encoded[0]) {
                    Ok(entered) => entered,
                    Err(error) => {
                        if let Some((id, moment)) = &kept {
                            resident.moments.entry(*id).or_insert_with(|| moment.clone());
                        }
                        // A refusal after the arrival published leaves the emission in the strand: the resident is
                        // generating all the same, so input and generation are marked together, and the slot's one
                        // action is spent, its consequence returning to the strand the emission entered.
                        let founded = open
                            .as_ref()
                            .and_then(|before| resident.moments.keys().find(|id| !before.contains(id)).copied());
                        let moved = match &kept {
                            Some((id, moment)) => resident.moments.get(id) != Some(moment),
                            None => founded.is_some(),
                        };
                        if moved {
                            resident.generated += 1;
                            if let Some(slot) = resident.pending.get_mut(&pending) {
                                slot.committed = true;
                                slot.founded = founded;
                            }
                        }
                        return Err(error);
                    }
                };
                resident.generated += 1;
                CommittedArrival::Entered { label, moment, ingested }
            }
            Some(None) => CommittedArrival::Undeclared,
            None => CommittedArrival::Held,
        };
        // The slot stays open, committed: it compares only against the consequence returned to it, on the strand its
        // emission entered.
        let founded = match &arrival {
            CommittedArrival::Entered { moment, .. } if strand.is_none() => Some(*moment),
            _ => None,
        };
        if let Some(slot) = resident.pending.get_mut(&pending) {
            slot.committed = true;
            slot.founded = founded;
        }
        Ok(ReleaseCommit { release, commit, arrival })
    }

    /// [definition; agent-inferred, October 11; the LibriSpeech record §16 (R2); Codex's R2 contract 427645916 and the
    /// reviewer's 4b2c7b59] **Commit a projection to the native port** (host `Reference` only), the closed loop's one
    /// step. The emission is decided by `receiver::release`'s one decision law: the options are assembled from the
    /// authority's own argmin fibre width at the caller's declared `tolerance` (no probe offered; `bridges` declared),
    /// and `law` decides through [`crate::receiver::release::release`], which checks every return. The fibre's width
    /// certifies this argmin action family; it is not an uncertainty about learned material, nor an identification of
    /// a true future pressure.
    /// - `Released`: the authority's selected pressure is the port's incident, and its selected executed step is the
    ///   expected tick.
    /// - `Hold`: nothing is emitted; the port meets no pressure (declared free evolution), and the expected tick is
    ///   the full zero-drive step from the same carry, distinct from the selected one.
    /// - `Widen`, `Ask`, `NoContinuation`: returned uncommitted; nothing changes and the caller's loop stops.
    ///
    /// Admitted on equivalent prospective data, with no resident identity claimed (pending and commit identifiers are
    /// resident-local): the resident's held recording, its pending read's kept recording carry, that read's carrier at
    /// the authority's chart and both commits must equal, in every part the projection read, the authority's producer;
    /// so the commit is exactly one hop from that producer. The commit is the ordinary recorded refine on a
    /// one-amplitude matched wave of the incident (a slot of more than one recorded tick is refused before any
    /// change), staged: its charts are read on a copy and its consumer equation (the held recording's state, every
    /// remainder and clock equal the expected tick, and the actual rate derived through the inverse tick's identity
    /// `ω = (w′ + ρ′_w − ρ_w + w)/2` equals the expected executed rate) is checked before anything is published, so a
    /// refusal leaves the resident whole. Returns the receipt; the new pending
    /// read's kept Word supplies the next carrier. No teacher pressure, archive or refresh enters.
    #[allow(clippy::too_many_arguments)]
    pub fn refine_released(
        &self,
        resident: &mut Resident,
        phases: &ReceivingPhases,
        authority: &ProjectionAuthority,
        law: &dyn crate::receiver::release::DecisionLaw,
        tolerance: Rat,
        bridges: bool,
    ) -> Result<ProjectionCommit, HnnError> {
        use crate::receiver::release::{LawfulOptions, ReleaseReturn, release};
        let producer = resident
            .pending
            .get(&authority.pending)
            .and_then(|slot| slot.kept.as_ref())
            .filter(|kept| kept.commit == authority.commit)
            .map(|kept| kept.word.recording_carry())
            .transpose()?;
        if phases.junction_steps().checked_sub(1) != Some(1) {
            return Err(HnnError::Unadmitted { reason: "a committed projection is exactly one recorded tick per slot" });
        }
        let ring = resident.pending.get(&authority.pending).map(|slot| slot.ratio.phases().ring());
        let carrier = self.receiving_carrier(resident, &authority.pending).ok().and_then(|read| {
            read.epochs.iter().position(|&e| e == authority.chart.1).map(|at| read.carriers[at].clone())
        });
        if ring != Some(authority.chart.0)
            || producer.as_ref() != Some(&authority.carry)
            || carrier.as_ref() != Some(&authority.carrier)
            || resident.constitution.commit() != authority.commit
            || resident.recording.as_ref() != Some(&authority.carry)
        {
            return Err(HnnError::Unadmitted {
                reason: "a committed projection is one hop from an equal producer: held recording, pending read, chart and carrier, commits",
            });
        }
        let options = LawfulOptions::assemble(&authority.width()?, tolerance, None, bridges)?;
        let decision = release(law, &options)?;
        let carry = &authority.carry;
        let (incident, step) = match &decision {
            ReleaseReturn::Released { .. } => (authority.pressure.clone(), authority.step.clone()),
            ReleaseReturn::Hold => (Rat::zero(), carry.prospect_step(&Rat::zero(), carry.lattice().as_ref())?),
            _ => return Ok(ProjectionCommit { decision, incident: None, step: None, pending: None }),
        };
        let operands = carry.operands();
        let wave = crate::hnn::wave::MatchedWave::new(operands.admittance().clone(), operands.hop().clone(), vec![incident.clone()])?;
        let expected = ExpectedTick {
            state: [&step.state[0], &step.state[1]],
            remainders: step.remainders(),
            rate: &step.rate,
            clock: authority.clock,
            prior_velocity: carry.state()[1],
            prior_velocity_remainder: &carry.remainders().state[1],
        };
        let pending = self.refine_expected(resident, phases, &wave, expected)?;
        Ok(ProjectionCommit { decision, incident: Some(incident), step: Some(step), pending: Some(pending) })
    }

    /// [definition; agent-inferred, October 11; the LibriSpeech record §17 (R3); the reviewer's 63f70d4b, c0329d5d]
    /// **Stage an endpoint prediction** (read-only): the acoustic resident's terminal carrier `f_A` at `epoch`, read by
    /// [`Self::receiving_carrier`] from the pending read's own kept Word and lift (its chart the contact's), and
    /// `ŷ_T = W f_A` under the contact's declared metric, before the transcript is received. The stage keeps the producing
    /// contact whole and the transcript's producing declaration (its field, its receiving map `R_T`, its declared
    /// receiving phases, its constitution's commit and its handle counter), so the endpoint read it meets must be that
    /// producer's terminal read after the stage, with no deposition between (the retention collapse at an aeon's close,
    /// which commits none, is admitted); its current and lift advance freely. Scope:
    /// equivalent producer data, no resident identity (handles and commits are resident-local), as R2's.
    #[allow(clippy::too_many_arguments)]
    pub fn stage_endpoint(
        &self,
        acoustic: &Resident,
        pending: &PendingId,
        epoch: usize,
        transcript: &Resident,
        transcript_phases: &ReceivingPhases,
        pair: &str,
        contact: &crate::hnn::wave::TargetReceiving<crate::hnn::wave::DeclaredMetric>,
        metric: &crate::hnn::wave::DeclaredMetric,
    ) -> Result<EndpointStage, HnnError> {
        let read = self.receiving_carrier(acoustic, pending)?;
        let ring = acoustic
            .pending
            .get(pending)
            .map(|slot| slot.ratio.phases().ring())
            .ok_or(HnnError::UnknownHandle { handle: Handle::Pending(*pending) })?;
        if contact.chart() != (ring, epoch) {
            return Err(HnnError::Unadmitted { reason: "an endpoint contact reads the acoustic chart it was founded on" });
        }
        let at = read
            .epochs
            .iter()
            .position(|&e| e == epoch)
            .ok_or(HnnError::Unadmitted { reason: "an epoch of the pending ratio's own phases" })?;
        let carrier = read.carriers[at].clone();
        let prediction = contact.predict(metric, &carrier)?;
        let transcript_map = transcript
            .constitution
            .receiving_map(transcript_phases.ring())
            .ok_or(HnnError::MissingReceivingMap { ring: transcript_phases.ring() })?
            .clone();
        Ok(EndpointStage {
            pair: pair.to_owned(),
            pending: *pending,
            commit: read.commit,
            chart: (ring, epoch),
            carrier,
            prediction,
            contact: contact.clone(),
            transcript_map,
            transcript_phases: transcript_phases.clone(),
            transcript_field: transcript.field.clone(),
            transcript_constitution: transcript.constitution.clone(),
            transcript_admitted: transcript.admitted.clone(),
            transcript_opens: transcript.opens,
            transcript_commit: transcript.constitution.commit(),
            staged_before: (transcript.issuer.occurrence(), transcript.issuer.count()),
            free: None,
        })
    }

    /// [definition; agent-inferred, October 11; the LibriSpeech record §17 (R4, revised on the reviewer's e3171a35,
    /// 85374641)] **A participant's executed matched free read** ([`EndpointFree`]), read-only: `participant` is
    /// copied, the copy refines `moment` at `phases` with nothing arriving under this reference's reception carry (the
    /// participant's own reference, so the copy opens on the participant's carried change exactly as its next
    /// arrival's refine will), and the terminal carrier `y°` at the phases' last epoch is read with its consumer
    /// equation `R y°` = the copy's returned logits. The copy is dropped; the participant is untouched.
    pub fn endpoint_free(&self, participant: &Resident, moment: &MomentId, phases: &ReceivingPhases) -> Result<EndpointFree, HnnError> {
        // The copy is a fork (a new occurrence, G14): it reads the participant's moment through its
        // own re-issue, and the free read names the participant's own handle.
        let mut copy = participant.fork()?;
        let copied = copy.reissued(*moment)?;
        let (pending, _) = ExecutionPort::refine(self, &mut copy, &copied, phases)?;
        let read = self.receiving_carrier(&copy, &pending)?;
        let at = read
            .epochs
            .iter()
            .position(|&e| e == phases.last_epoch())
            .ok_or(HnnError::Unadmitted { reason: "an epoch of the pending ratio's own phases" })?;
        let slot = copy.pending.get(&pending).ok_or(HnnError::UnknownHandle { handle: Handle::Pending(pending) })?;
        let map = copy
            .constitution
            .receiving_map(phases.ring())
            .ok_or(HnnError::MissingReceivingMap { ring: phases.ring() })?;
        let reading = read.carriers[at].clone();
        let logits = apply_rows(map, &reading)?;
        if slot.emitted.get(at) != Some(&logits) {
            return Err(HnnError::Unadmitted {
                reason: "the free read's terminal decoder on the rotated carrier reproduces its returned logits",
            });
        }
        Ok(EndpointFree {
            reading,
            logits,
            opening: slot.opening.clone(),
            reception: slot.reception,
            moment: slot.moment.filter(|id| *id == copied).map(|_| *moment),
            aeon: participant.aeon.opening.clone(),
            lift: participant.current.lift().to_vec(),
        })
    }

    /// [definition; agent-inferred, October 11; the LibriSpeech record §17 (R4, on the reviewer's 1ed286cb)] **Stage an
    /// endpoint prediction that reads the news**: [`Self::stage_endpoint`] and the transcript's executed matched free
    /// read ([`Self::endpoint_free`], run by `transcript_reference`, the transcript's own reference) on the same
    /// `transcript` borrow, bound together, so the free read is the staged producer's at staging by construction. A free
    /// read is bound only this way. The receipt then reads `v = y_T − y°` against `p = y° + W f_A`, and the arrival's own
    /// pending opening (its carried change and absorption) is the provenance checked against the free read's.
    #[allow(clippy::too_many_arguments)]
    pub fn stage_endpoint_news(
        &self,
        acoustic: &Resident,
        pending: &PendingId,
        epoch: usize,
        transcript: &Resident,
        transcript_reference: &Reference,
        moment: &MomentId,
        transcript_phases: &ReceivingPhases,
        pair: &str,
        contact: &crate::hnn::wave::TargetReceiving<crate::hnn::wave::DeclaredMetric>,
        metric: &crate::hnn::wave::DeclaredMetric,
    ) -> Result<EndpointStage, HnnError> {
        let mut stage = self.stage_endpoint(acoustic, pending, epoch, transcript, transcript_phases, pair, contact, metric)?;
        stage.free = Some(transcript_reference.endpoint_free(transcript, moment, transcript_phases)?);
        Ok(stage)
    }

    /// [definition; agent-inferred, October 11; the LibriSpeech record §17 (R3); the reviewer's 63f70d4b, c0329d5d]
    /// **Receive the transcript endpoint** the stage awaited, binding it by the same pair identity, refused unless the
    /// contact is exactly the staged producing contact (so nothing deposited in between, and a copy of a spent stage is
    /// refused), the acoustic producer still yields the staged carrier at its commit, and the transcript read comes under the
    /// staged static declaration (receiving map, ring, epoch, grain) after the stage. Its terminal carrier `y_T` is
    /// read by [`Self::receiving_carrier`]. The terminal decoder is the transcript's own receiving map `R_T` on the
    /// already-rotated carrier (no second rotation): `R_T y_T` must equal the actual pending read's returned logits at
    /// that epoch exactly (the consumer equation), and the prediction is read by the same map and grain. The
    /// comparison `r = ŷ_T − y_T` and its reached covectors are reported; with `deposit` (training material only) the
    /// contact takes `(f_A, y_T)` under its cumulative certified law (`TargetReceiving::receive`), whose refusal is
    /// returned in the receipt, never hidden. The stage is consumed.
    ///
    /// A stage bound to a matched free read ([`Reference::stage_endpoint_news`], R4) reads the endpoint's news instead: the
    /// predicted read is `p = y° + W f_A`, the residual `r = p − y_T = W f_A − v` with `v = y_T − y°`, the decoder reads
    /// `R_T p`, and the deposit takes `(f_A, v)`. The arrival's own pending opening must be the free read's opening,
    /// released by the collapse when the arrival's own feed closed an aeon (reported).
    #[allow(clippy::too_many_arguments)]
    pub fn receive_endpoint(
        &self,
        acoustic: &Resident,
        transcript: &Resident,
        pending: &PendingId,
        stage: EndpointStage,
        pair: &str,
        contact: &mut crate::hnn::wave::TargetReceiving<crate::hnn::wave::DeclaredMetric>,
        metric: &crate::hnn::wave::DeclaredMetric,
        deposit: bool,
    ) -> Result<EndpointReceipt, HnnError> {
        use crate::hnn::wave::ReadingMetric;
        if stage.pair != pair {
            return Err(HnnError::Unadmitted { reason: "an endpoint is received for the pair its prediction was staged for" });
        }
        // G14: the endpoint is the transcript's own handle, and the transcript is the staging occurrence or a fork of it
        // taken after the stage, whose count continues the stage's; a count is compared only along that lineage.
        transcript.issuer.admit(pending)?;
        if !transcript.issuer.descends_from(stage.staged_before.0, stage.staged_before.1) {
            return Err(HnnError::ForeignHandle { handle: Handle::Pending(*pending), resident: stage.staged_before.0 });
        }
        if pending.number() <= stage.staged_before.1 {
            return Err(HnnError::Unadmitted { reason: "a transcript endpoint is produced after its prediction was staged" });
        }
        if *contact != stage.contact {
            return Err(HnnError::Unadmitted {
                reason: "an endpoint is received by the exact contact that staged its prediction (no deposit in between, deposited once)",
            });
        }
        // The founded metric, admitted before any comparison (with or without a deposit).
        if contact.reader() != metric {
            return Err(HnnError::Unadmitted { reason: "an endpoint comparison reads under the contact's founded metric" });
        }
        // The acoustic producer, checked as a bound operand: its ring is the staged chart's, and its read still yields
        // the staged carrier at its commit.
        let source_ring = acoustic.pending.get(&stage.pending).map(|slot| slot.ratio.phases().ring());
        if source_ring != Some(stage.chart.0) {
            return Err(HnnError::Unadmitted { reason: "an endpoint's acoustic producer reads on the staged chart's ring" });
        }
        let source = self.receiving_carrier(acoustic, &stage.pending)?;
        let staged_at = source.epochs.iter().position(|&e| e == stage.chart.1);
        if source.commit != stage.commit || staged_at.map(|at| &source.carriers[at]) != Some(&stage.carrier) {
            return Err(HnnError::Unadmitted { reason: "an endpoint's acoustic producer still yields its staged carrier" });
        }
        // The transcript's producing declaration: its commit and declared terminal chart; the read follows the stage.
        let read = self.receiving_carrier(transcript, pending)?;
        let slot = transcript
            .pending
            .get(pending)
            .ok_or(HnnError::UnknownHandle { handle: Handle::Pending(*pending) })?;
        let phases = slot.ratio.phases();
        let declared = &stage.transcript_phases;
        let epoch = declared.last_epoch();
        if transcript.field != stage.transcript_field
            || transcript.constitution.commit() != stage.transcript_commit
            || read.commit != stage.transcript_commit
            || phases != declared
            || transcript.constitution.receiving_map(phases.ring()) != Some(&stage.transcript_map)
            || transcript.admitted != stage.transcript_admitted
            || transcript.opens != stage.transcript_opens
            || !retained_equal(&transcript.field, &stage.transcript_admitted, stage.transcript_opens, &transcript.constitution, &stage.transcript_constitution)?
        {
            return Err(HnnError::Unadmitted {
                reason: "a transcript endpoint is its declared producer's terminal read: field, commit, admitted future and opening law, retained constitution, receiving map and the whole declared phases",
            });
        }
        let at = read
            .epochs
            .iter()
            .position(|&e| e == epoch)
            .ok_or(HnnError::Unadmitted { reason: "an epoch of the pending ratio's own phases" })?;
        let reading = read.carriers[at].clone();
        let map = &stage.transcript_map;
        let actual_logits = apply_rows(map, &reading)?;
        if slot.emitted.get(at) != Some(&actual_logits) {
            return Err(HnnError::Unadmitted {
                reason: "the terminal decoder on the rotated carrier reproduces the read's returned logits",
            });
        }
        if stage.prediction.len() != reading.len() {
            return Err(HnnError::Shape { what: "an endpoint prediction against its transcript reading", expected: reading.len(), found: stage.prediction.len() });
        }
        // The news (R4): against the matched free read the predicted read is `p = y° + W f_A` and the contact's target
        // the news `v = y_T − y°`, refused unless the arrival opened on the free read's own opening (the same carried
        // change); without a free read, `p = W f_A` and the target is `y_T` (R3). Either way `r = p − y_T`.
        let (predicted_read, news, aeon_closed, lift_advance) = match &stage.free {
            None => (stage.prediction.clone(), None, None, None),
            Some(free) => {
                // The arrival is the first handle issued since the stage (so no refine, compare or moment open, the
                // handle-issuing actions, lies between), under the reception policy and on the source moment the free read
                // actually ran under. That only native ingestion of the same target on the same moment lies between, with
                // no intervening constitutive change, is the caller-controlled scope hypothesis: the counter does not
                // exclude every non-handle action, and no resident identity is claimed.
                if stage.staged_before.1.checked_add(1) != Some(pending.number()) {
                    return Err(HnnError::Unadmitted { reason: "a news arrival is the first handle issued after its stage" });
                }
                if slot.reception != free.reception || slot.moment != free.moment {
                    return Err(HnnError::Unadmitted {
                        reason: "a news arrival runs under its free read's reception policy and on its source moment",
                    });
                }
                // The arrival's own pending opening (its carried change and absorption) must be the free read's opening:
                // exactly within one aeon, and, when the arrival's own feed closed one, released as the close releases the
                // carried change, by the collapse reconstructed from the stage's constitution, admitted future and opening
                // law. `Collapse::released` also reads the materialized resonators and loci already released, so this
                // reconstruction repeats the actual close only under the scope above (no intervening constitutive change).
                let closed = transcript.aeon.opening != free.aeon;
                let expected = if closed {
                    let mut constitution = stage.transcript_constitution.clone();
                    let collapsed = collapse(&stage.transcript_field, &mut constitution, &stage.transcript_admitted, stage.transcript_opens)?;
                    free.opening.released(&collapsed.released)
                } else {
                    free.opening.clone()
                };
                if slot.opening != expected {
                    return Err(HnnError::Unadmitted { reason: "a news arrival opens on its free read's opening (released by any aeon close)" });
                }
                if free.reading.len() != reading.len() {
                    return Err(HnnError::Shape { what: "a free read against its transcript reading", expected: reading.len(), found: free.reading.len() });
                }
                let p: Vec<Rat> = free.reading.iter().zip(&stage.prediction).map(|(z, n)| z + n).collect();
                let v: Vec<Rat> = reading.iter().zip(&free.reading).map(|(y, z)| y - z).collect();
                // Each ring's lift advance from the free read's `λ_s` to the arrival's `λ_a` (reported; no free
                // trajectory at `λ_a` is formed).
                let arrived = slot.ratio.current(&transcript.field)?;
                let advance: Vec<BigInt> = arrived.lift().iter().zip(&free.lift).map(|(a, s)| a - s).collect();
                (p, Some(v), Some(closed), Some(advance))
            }
        };
        let free_leaders = stage.free.as_ref().map(|free| {
            crate::hnn::prediction::grain_leaders(&crate::hnn::receiving::ReceivingRead::of_logits(free.logits.clone(), phases.grain()))
        });
        let predicted_logits = apply_rows(map, &predicted_read)?;
        let predicted = crate::hnn::receiving::ReceivingRead::of_logits(predicted_logits.clone(), phases.grain());
        let kernel = map.kernel_basis()?;
        // The release over the staged read's action family (the reviewer's e71efed8): its complete leaders at the grain,
        // width zero for one leader and the discrete metric's one at the first rival otherwise, at tolerance zero.
        let crate::hnn::prediction::ClassRelease { leaders, decision: release, emitted } =
            crate::hnn::prediction::ClassRelease::of_leaders(
                crate::hnn::prediction::grain_leaders(&predicted),
                "the transcript's endpoint receiver",
                "the staged prediction's leading classes at the receiving grain (an action family; no learned-material uncertainty)",
            )?;
        let residual: Vec<Rat> = predicted_read.iter().zip(&reading).map(|(p, y)| p - y).collect();
        let gr = metric.metric(&residual)?;
        let phi = residual.iter().zip(&gr).map(|(a, b)| a * b).sum::<Rat>() / integer(2);
        let reached_contact = gr.iter().map(|g| stage.carrier.iter().map(|f| g * f).collect()).collect();
        // Every covector from the producing operands: the staged contact's map.
        let w = stage.contact.map();
        let reached_acoustic = (0..stage.carrier.len()).map(|j| w.iter().zip(&gr).map(|(row, g)| &row[j] * g).sum()).collect();
        let reached_transcript = gr.iter().map(|g| -g.clone()).collect();
        // The free read's partial carrier covector `+G r` (R4), reported only: no producer deposits.
        let reached_free = stage.free.as_ref().map(|_| gr.clone());
        let target = news.as_deref().unwrap_or(reading.as_slice());
        let deposit = deposit.then(|| contact.receive(metric, &stage.carrier, target));
        Ok(EndpointReceipt {
            free: stage.free.as_ref().map(|free| free.reading.clone()),
            news,
            free_leaders,
            aeon_closed,
            lift_advance,
            reached_free,
            reading,
            residual,
            phi,
            reached_contact,
            reached_acoustic,
            reached_transcript,
            actual_logits,
            predicted_logits,
            predicted,
            kernel,
            leaders,
            release,
            emitted,
            deposit,
        })
    }

    /// [definition; agent-inferred, October 10; the departure record §17] **One certified step of the port's
    /// learned physical receiving relation, bound to its producing read** (host `Reference` only). The carrier
    /// `f_j` at `epoch` is read from the pending slot's kept word under its own phases and lift, with the
    /// refusals of [`Reference::receiving_carrier`], and the relation is compared and stepped within the same
    /// call, so no copied or altered carrier can train it. `observed` is the reader's reading of the actual
    /// physical motion at the declared tick the consumer binds to `epoch`. It moves no field material.
    ///
    /// `chart` declares which carrier of the same live slot the relation reads
    /// ([`crate::hnn::wave::PhysicalCarrier`]): the receiving ring's anchor, or the slot's joint phase in the
    /// residue basis `e_φ` of the joint ring (refused unless the relation's width is `Π_g P_g` and the pending
    /// ratio has one epoch: the slot's one current gives one phase).
    #[allow(clippy::too_many_arguments)]
    pub fn step_physical_receiving(
        &self,
        resident: &Resident,
        pending: &PendingId,
        epoch: usize,
        chart: crate::hnn::wave::PhysicalCarrier,
        receiving: &mut crate::hnn::wave::PhysicalReceiving,
        reader: &crate::hnn::wave::ModalReader,
        observed: &[Rat],
    ) -> Result<crate::hnn::wave::PhysicalStep, HnnError> {
        let read = self.receiving_carrier(resident, pending)?;
        let at = read
            .epochs
            .iter()
            .position(|&e| e == epoch)
            .ok_or(HnnError::Unadmitted { reason: "an epoch of the pending ratio's own phases" })?;
        match chart {
            crate::hnn::wave::PhysicalCarrier::Anchor => receiving.step(reader, &read.carriers[at], observed),
            crate::hnn::wave::PhysicalCarrier::JointResidue => {
                // The slot carries one current, so its joint phase is one epoch's; a multi-epoch clock chart
                // is owed before a pending ratio with several epochs is read in this chart.
                if read.epochs.len() != 1 {
                    return Err(HnnError::Unadmitted {
                        reason: "the joint residue chart reads a pending ratio of one epoch",
                    });
                }
                let (phase, cells) = read
                    .joint_phase()
                    .ok_or(HnnError::Unadmitted { reason: "a joint ring's cell count within u64" })?;
                let width = receiving.map().first().map_or(0, Vec::len);
                if u64::try_from(width).ok() != Some(cells) {
                    return Err(HnnError::Shape {
                        what: "a joint residue carrier against the relation's width",
                        expected: width,
                        found: usize::try_from(cells).unwrap_or(usize::MAX),
                    });
                }
                let mut residue = vec![Rat::zero(); width];
                residue[phase as usize] = Rat::one();
                receiving.step(reader, &residue, observed)
            }
        }
    }

    /// [definition; agent-inferred, October 10; the LibriSpeech record §12] **One arrival of the physical target
    /// face, bound to its producing read** ([`crate::hnn::wave::TargetReceiving`]; host `Reference` only): the
    /// carrier `f_j` at `epoch` read from the pending slot's kept word under its own phases and lift, with the
    /// refusals of [`Reference::receiving_carrier`], received in the same call, so no copied or altered carrier
    /// reaches the face's statistics or map. `observed` is the reader's reading of the actual physical motion at
    /// the tick the consumer binds to `epoch`. The receiving chart is the anchor. It moves no field material.
    pub fn step_target_receiving(
        &self,
        resident: &Resident,
        pending: &PendingId,
        epoch: usize,
        receiving: &mut crate::hnn::wave::TargetReceiving,
        reader: &crate::hnn::wave::ModalReader,
        observed: &[Rat],
    ) -> Result<crate::hnn::wave::TargetStep, HnnError> {
        let read = self.receiving_carrier(resident, pending)?;
        let ring = resident
            .pending
            .get(pending)
            .map(|slot| slot.ratio.phases().ring())
            .ok_or(HnnError::UnknownHandle { handle: Handle::Pending(*pending) })?;
        if receiving.chart() != (ring, epoch) {
            return Err(HnnError::Unadmitted { reason: "a target face receives only from the receiving ring and epoch it was founded on" });
        }
        let at = read
            .epochs
            .iter()
            .position(|&e| e == epoch)
            .ok_or(HnnError::Unadmitted { reason: "an epoch of the pending ratio's own phases" })?;
        receiving.receive(reader, &read.carriers[at], observed)
    }

    /// [definition; agent-inferred, October 11; the LibriSpeech record §14; Codex's consumer 989b4a18, 62bc01df]
    /// **Stage a recorded prospect** (host `Reference` only, read-only): from the pending slot's kept word, the
    /// receiving carrier `f` at `epoch` ([`Reference::receiving_carrier`]'s refusals) and the recording's
    /// continuing point that same word left ([`crate::hnn::word::RecordingCarry`]); its zero-drive prospect
    /// `F_L(s, r; 0)` on the carry's own operands, lattice, clock, state and remainders, read by `reader`, is the
    /// base `y_free`. The base is the recording ring's own continuation, a source-side reading newer than `f`: a
    /// face predicting `y_free + W f` reads the family `{s, r} ∪ {f}`, never the receiver's anchor alone.
    ///
    /// Refused unless that carry is the resident's held recording, so a prospect is staged after the pending's
    /// refine and before the next one. Nothing changes: no live state advances and no tick is recorded. The binding
    /// is local to `resident`: pending and commit identifiers carry no portable resident identity, so a foreign
    /// resident with matching identifiers, declarations and clock is not a certified lineage.
    pub fn recorded_prospect(
        &self,
        resident: &Resident,
        pending: &PendingId,
        epoch: usize,
        reader: &crate::hnn::wave::ModalReader,
    ) -> Result<RecordedProspect, HnnError> {
        let read = self.receiving_carrier(resident, pending)?;
        let slot = resident
            .pending
            .get(pending)
            .ok_or(HnnError::UnknownHandle { handle: Handle::Pending(*pending) })?;
        let kept = slot.kept.as_ref().ok_or(HnnError::Unadmitted {
            reason: "a pending ratio's kept read (a cloned slot reads again)",
        })?;
        let at = read
            .epochs
            .iter()
            .position(|&e| e == epoch)
            .ok_or(HnnError::Unadmitted { reason: "an epoch of the pending ratio's own phases" })?;
        let carry = kept.word.recording_carry()?;
        if resident.recording.as_ref() != Some(&carry) {
            return Err(HnnError::Unadmitted {
                reason: "a recorded prospect is staged from the read the recording last left, before the next refine",
            });
        }
        let next = carry.free_prospect()?;
        let base = reader.read([&next[0], &next[1]])?;
        Ok(RecordedProspect {
            pending: *pending,
            commit: kept.commit,
            chart: (slot.ratio.phases().ring(), epoch),
            reader: reader.clone(),
            carrier: read.carriers[at].clone(),
            carry,
            base,
        })
    }

    /// [definition; agent-inferred, October 11; the LibriSpeech record §14; Codex's consumer 989b4a18] **The
    /// arrival a prospect awaited** (host `Reference` only, read-only): the resident's recording after exactly one
    /// recorded hop of the prospect's own ring, coordinate, operands and lattice (clock `+1`), its pending read
    /// still held at the prospect's commit and the field's commit unchanged, read by the prospect's reader. It
    /// returns the reading `y` and the news `v = y − y_free` for scoring before any deposit. `v` is the difference
    /// of two executed carried steps from the same prior carry, so it carries their differing split residuals;
    /// it is not the unsplit drive image. Refused otherwise. Its scope is the prospect's own resident
    /// ([`Reference::recorded_prospect`]).
    pub fn recorded_arrival<'p>(
        &self,
        resident: &Resident,
        prospect: &'p RecordedProspect,
    ) -> Result<RecordedArrival<'p>, HnnError> {
        let slot = resident
            .pending
            .get(&prospect.pending)
            .ok_or(HnnError::UnknownHandle { handle: Handle::Pending(prospect.pending) })?;
        let held = slot.kept.as_ref().is_some_and(|kept| kept.commit == prospect.commit);
        if !held || resident.constitution.commit() != prospect.commit {
            return Err(HnnError::Unadmitted {
                reason: "an arrival meets its prospect's own pending read at an unchanged field commit",
            });
        }
        let next = resident.recording.as_ref().ok_or(HnnError::Unadmitted {
            reason: "an arrival reads a held recording",
        })?;
        let before = &prospect.carry;
        let same = next.ring() == before.ring()
            && next.coordinate() == before.coordinate()
            && next.operands() == before.operands()
            && next.lattice() == before.lattice();
        if !same || before.ticks().checked_add(1) != Some(next.ticks()) {
            return Err(HnnError::Unadmitted {
                reason: "an arrival is one recorded hop of its prospect's own ring, coordinate, operands and lattice",
            });
        }
        let reading = prospect.reader.read(next.state())?;
        let news = reading.iter().zip(&prospect.base).map(|(y, b)| y - b).collect();
        Ok(RecordedArrival { prospect, reading, news })
    }

    /// [definition; agent-inferred, October 10; the departure record §15, B0] **A forward-only
    /// residual** (host `Reference` only): an occurrence of `moment`'s source that elapsed at the
    /// receiver's section with no class read, passed by its declared per-ring digits (a located
    /// advance's digits, published by its consumer). The lift point and the moment step by the digits
    /// and their carries ([`SourceMoment::pass_residual`]: one external cell of its clock, its counts and
    /// offset pairs declared over the encodable subsequence); every other open moment pays the same
    /// ticks as one external cell
    /// ([`SourceMoment::check_clock_synchronization`], then `synchronize_clock`); the address register
    /// takes [`Letter::Unread`] at the tick (`ActiveAddress::receive_unread`), so its next letters keep
    /// their actual distance. No `Encoded` passage, no source injection, no comparison and no deposit:
    /// it is clock accounting, and the tick's physical observation stays eligible for another receiving
    /// relation. Refused while the aeon awaits its close, as ingest is. The aeon admits no key after it,
    /// its contiguous encoded suffix restarts (a closing crib never spans it), and it is awaiting when the
    /// last ring carries out. The address register keeps the tick's adjacency; the moment's offset pairs
    /// do not. Atomic: every part is staged and checked before any is committed.
    pub fn pass_residual(
        &self,
        resident: &mut Resident,
        moment: &MomentId,
        digits: &[u64],
    ) -> Result<crate::hnn::field::SelectiveStep, HnnError> {
        resident.admit_exact_current()?;
        if resident.aeon.awaiting {
            return Err(HnnError::AeonAwaitingClose);
        }
        let field = resident.field.clone();
        let mut own = resident
            .moments
            .get(moment)
            .ok_or(HnnError::UnknownHandle { handle: Handle::Moment(*moment) })?
            .clone();
        let mut current = resident.current.clone();
        let step = own.pass_residual(&field, &mut current, digits)?;
        for (id, other) in &resident.moments {
            if id != moment {
                other.check_clock_synchronization(&field, &current, 1, &step.ticks)?;
            }
        }
        let mut address = resident.address.clone();
        address.receive_unread(digits)?;
        let opening = if step.carry_out { current.lift() } else { &resident.aeon.opening };
        if !address.reader().agrees(&field, &current, opening) {
            return Err(HnnError::Shape {
                what: "the address register's clock against the lift point",
                expected: field.rings().len(),
                found: 0,
            });
        }
        for (id, other) in &mut resident.moments {
            if id != moment {
                other.synchronize_clock(&field, &current, 1, &step.ticks)?;
            }
        }
        resident.moments.insert(*moment, own);
        resident.current = current;
        resident.prepared_recorded.invalidate();
        resident.address = address;
        resident.aeon.keys_admitted = false;
        resident.aeon.contiguous = 0;
        if step.carry_out {
            resident.aeon.awaiting = true;
        }
        Ok(step)
    }

    /// Campaign 1's declarations: `B_Θ = 2^33` and a pending capacity of 64 (every locus's step
    /// certified at every deposit).
    pub fn campaign_one() -> Self {
        Self::new(64, CAMPAIGN_ONE_BUDGET)
    }

    pub fn new(pending_capacity: usize, budget: u64) -> Self {
        Self {
            pending_capacity,
            budget,
            deadline: None,
            refining: false,
            reception: Reception::Carry(Absorption::Nothing),
            consolidation: None,
            boundary_memory: false,
            material_continuation: false,
        }
    }

    /// [definition; October 4, the reception carry §8] **The reception's opening** ([`Reception`]):
    /// the carry at `A = 0` unless declared; [`Reception::Rest`] declares its `A = I` limit.
    pub fn with_reception(self, reception: Reception) -> Self {
        Self { reception, ..self }
    }

    /// The declared reception.
    pub fn reception(&self) -> Reception {
        self.reception
    }

    /// [definition; agent-inferred, October 2; the contact loop record §23] **The contacts on the
    /// refining grain**: after each deposit, every retained channel is re-based by the levels the
    /// readings' dyadic grain exponent grew ([`refining_grain_exponent`]).
    pub fn with_refining_grain(self) -> Self {
        Self {
            refining: true,
            ..self
        }
    }

    /// [definition; agent-inferred] **An exposure's deadline** (design (d), the deadline
    /// rule: "a timeout is reported the same way: an unfinished run at its deadline"). With one set,
    /// [`Reference::expose`] reads at most `windows` receiving windows of its cut, then stops and
    /// reports the run incomplete at the cell it stopped at ([`Exposure::deadline`]). The cut is
    /// still exactly the declared population, so the `n*` guard holds; the deadline only cuts the
    /// reading short and changes nothing it reads. The deadline is counted in the exposure's own
    /// windows, not in wall time. It limits one run from outside: it enters no law of the port and
    /// no description (`Field::describe`). [agent-inferred: a smoke run on campaign 1's field needs
    /// a limit below `n*`, which a shorter cut cannot give, since the field refuses any population
    /// shorter than `n*`.] A continued passage ([`expose_continuing`]) counts its windows from
    /// the epoch it resumes at.
    pub fn with_deadline(self, windows: u64) -> Self {
        Self {
            deadline: Some(windows),
            ..self
        }
    }

    /// **Mount on a declared constitution** (a transfer, and the resident's declaration): the field
    /// at the constitution is certified a Holarchy that glues (`Field::holarchy`, refused with its
    /// gluing defect), whose parametric orientation is the field's joint clock lift and carries the
    /// resident's aeons; the admitted family is the field's declared receivers at that
    /// constitution.
    pub fn mount_with(
        &self,
        field: &Field,
        current: &Current,
        constitution: Constitution,
    ) -> Result<Resident, HnnError> {
        self.mount_with_family(field, current, constitution, None)
    }

    /// A restored declaring family is already read from the saved operands. A new mount
    /// declares one at its current material; a cold passage restore must not do that again.
    fn mount_with_family(
        &self,
        field: &Field,
        current: &Current,
        constitution: Constitution,
        saved_family: Option<Vec<ReceivingPhases>>,
    ) -> Result<Resident, HnnError> {
        let parametric = field.holarchy(&constitution)?.parametric();
        if parametric != field.parametric() {
            return Err(HnnError::Shape {
                what: "the Holarchy's parametric orientation against the field's joint clock lift",
                expected: field.rings().len(),
                found: parametric.navigators(),
            });
        }
        let admitted = match saved_family {
            Some(admitted) => admitted,
            None => field
                .receivers()
                .iter()
                .map(|receiver| ReceivingPhases::declare(field, &constitution, current, receiver))
                .collect::<Result<Vec<_>, _>>()?,
        };
        Ok(Resident {
            field: field.clone(),
            current: current.clone(),
            address: ActiveAddress::of_field(field, current, &constitution)?,
            constitution,
            moments: BTreeMap::new(),
            pending: BTreeMap::new(),
            staged: BTreeMap::new(),
            // The host reference is the library's own trusted backend: its compare stages only its
            // own Word's return (G14 §4).
            issuer: Issuer::trusted(&TrustedBackend::declared("the host reference"))?,
            admitted,
            parametric,
            aeon: AeonState {
                awaiting: false,
                keys_admitted: false,
                opening: current.lift().to_vec(),
                cells: 0,
                closed: 0,
                contiguous: 0,
            },
            ledger: EnclosedLedger::new(),
            arrived: None,
            released_bits: 0,
            charts: Charts::new(),
            prepared_recorded: crate::hnn::propagation::PreparedOperands::new(),
            tally: ChartTally::new(field),
            wall: WallTimes::default(),
            carried: None,
            folded: None,
            carried_error: None,
            held_contact_variation: None,
            receiving_chart: None,
            participating_world: None,
            world_model: None,
            opens: self.reception.opens(),
            recording: None,
            recorded_source: None,
            generated: 0,
            #[cfg(test)]
            reverse_ring_control: false,
        })
    }

    /// [definition; agent-inferred, October 3; the reception carry §2.4] **Mount on a declared
    /// constitution with a reception's carried end restored** ([`Reference::mount_with`]): the next
    /// reception's word opens on the restored carry's interior (its end change and its elapsed
    /// ticks, read back from [`crate::hnn::constitution::ContinuingState`]). Refused where the carry
    /// has another field's shape ([`ReceptionCarry::fits`]) or this reference receives at rest.
    ///
    /// [agent-inferred, October 5] This is the **narrower remount**: it holds no kept chart, and a
    /// word is a function of its operands, the constitution and the kept charts (module header). Its
    /// next word is the uninterrupted chain's exactly where every kept chart is its operator's cold
    /// chart (no deposit has moved the operator since its chart was founded, or the warm certificate
    /// was above `1/2`); where a deposit moved an operator whose kept chart still certifies within the
    /// target, a cold start reaches another lattice point at the same target, and the read
    /// separates (the fold-free chain's window 6). The whole continuation, the kept charts included,
    /// is [`Reference::mount_continued`] on a resident's state, whose passage carries them.
    ///
    /// [agent-inferred, October 11; the enforcement record §6] The carry is a [`DeclaredCarry`]: this
    /// mount binds nothing between the current, the constitution and the carry, so it is a declared
    /// initial state, a new occurrence, never the continuation of the resident that carried it.
    pub fn mount_carried(
        &self,
        field: &Field,
        current: &Current,
        constitution: Constitution,
        carry: crate::hnn::word::DeclaredCarry,
    ) -> Result<Resident, HnnError> {
        let carry = carry.into_carry();
        if !matches!(self.reception, Reception::Carry(_)) || !carry.fits(field) {
            return Err(HnnError::ContinuingState {
                what: "a carried end mounted at rest or of another field's shape",
            });
        }
        let mut resident = self.mount_with(field, current, constitution)?;
        resident.carried = Some(carry);
        Ok(resident)
    }

    /// [definition; October 4, the reception carry §8] **Mount a saved state**: the declared opening
    /// continued from it ([`Constitution::continued`], which refuses another opening's material or
    /// a moved opening; a damaged text is refused when it is read), with its carried end beside it
    /// ([`Reference::mount_carried`]). A state written at rest carries none and mounts with none, so
    /// its next reception opens with zero carry at tick zero, the `A = I` opening from which the
    /// chain carries. A state that carries the resident's passage ([`Resident::continuing_state`])
    /// mounts its versioned passage: the lift, optional moment, aeon, balance, charts, register
    /// with held site kinds, declaring family and one arrived comparison/opening. Saved declaring
    /// phases are restored before mounting, and `current` gives way to the saved lift point.
    pub fn mount_continued(
        &self,
        field: &Field,
        current: &Current,
        opening: Constitution,
        state: &crate::hnn::constitution::ContinuingState,
    ) -> Result<Resident, HnnError> {
        let constitution = opening.continued(state)?;
        if let Some(passage) = state.passage() {
            let (saved_current, family, opens) = Resident::passage_opening(field, passage)?;
            if opens != self.reception.opens() {
                return Err(HnnError::ContinuingState {
                    what: "the saved passage against the declared reception",
                });
            }
            if let Some(carry) = state.carry()
                && (!matches!(self.reception, Reception::Carry(_)) || !carry.fits(field))
            {
                return Err(HnnError::ContinuingState {
                    what: "a carried end mounted at rest or of another field's shape",
                });
            }
            let mut resident =
                self.mount_with_family(field, &saved_current, constitution, Some(family))?;
            resident.carried = state.carry().cloned();
            return resident.with_passage(self, passage);
        }
        // A constitution-only save remains a declared narrower material/carry remount.
        match state.carry() {
            Some(carry) => self.mount_carried(
                field,
                current,
                constitution,
                crate::hnn::word::DeclaredCarry::declared(carry.clone()),
            ),
            None => self.mount_with(field, current, constitution),
        }
    }
}

/// Per-ring regions in their own clocks: each ring's tick count, a count (clock exponent 0) whose
/// clock unit is the ring's step.
fn receipt(
    field: &Field,
    ticks: &[u64],
    unit: &Rat,
    work: ExactWork,
    detail: ReceiptDetail,
) -> Result<PortReceipt, HnnError> {
    let _ = field;
    port_receipt(ticks, unit, work, detail)
}

impl ExecutionPort for Reference {
    type Resident = Resident;

    fn census(&self) -> Census {
        Census {
            pending_capacity: self.pending_capacity,
            budget: self.budget,
            arithmetic: "exact: ℚ, ℚ(θ) at a face; enclosures only at the exterior",
        }
    }

    fn mount(&self, field: &Field, current: &Current) -> Result<Resident, HnnError> {
        let constitution = Constitution::initial(field, self.budget)?;
        self.mount_with(field, current, constitution)
    }

    fn read(&self, resident: &Resident) -> Result<(Field, Current, Vec<(Handle, u64)>), HnnError> {
        let mut handles: Vec<(Handle, u64)> = resident
            .moments
            .iter()
            .map(|(id, moment)| (Handle::Moment(*id), moment.dense_bits()))
            .collect();
        handles.extend(
            resident
                .pending
                .iter()
                .map(|(id, slot)| (Handle::Pending(*id), slot.bits())),
        );
        handles.extend(
            resident
                .staged
                .iter()
                .map(|(id, slot)| (Handle::Staged(*id), slot.deposit.bits()
                    + slot.capture_resume.as_ref().map_or(0, PendingSlot::bits)
                    + slot.consolidation.as_ref().map_or(0, consolidation::ConsolidationWitness::bits))),
        );
        Ok((resident.field.clone(), resident.current.clone(), handles))
    }

    fn ingest(
        &self,
        resident: &mut Resident,
        moment: Option<&MomentId>,
        cells: &Encoded,
    ) -> Result<(MomentId, IngestReturn), HnnError> {
        if resident.folded.is_some() {
            return self.ingest_boundary_current(resident, moment, cells);
        }
        // [definition; agent-inferred, October 12; the R6 contract's J1, continuing input] A held recording
        // admits an ingest that neither enters its ring nor moves that ring's lift: the recording's continuing
        // point stays in its own frame, and its next Word crosses the carried change into the moved cut
        // (`Word::open_received_recorded`). Checked before anything moves (the passage's sources) and after the
        // passage (the lift), with the failed-open disposition.
        let recorded = resident.recording.as_ref().map(crate::hnn::word::RecordingCarry::ring);
        match recorded {
            Some(ring) => {
                resident.admit_recorded_current()?;
                if cells.sources().iter().any(|&(source, _)| source == ring) {
                    return Err(HnnError::Unadmitted {
                        reason: "an ingest under a held recording enters no recorded ring",
                    });
                }
            }
            None => resident.admit_exact_current()?,
        }
        if let Some(moment) = moment {
            resident.issuer.admit(moment)?;
        }
        if resident.aeon.awaiting {
            return Err(HnnError::AeonAwaitingClose);
        }
        let field = resident.field.clone();
        field.admit(cells)?;
        // The active address's register reads each class's fixed located digits (`ActiveAddress::receive_at`), so a
        // unit-affine passage, whose advance depends on the lift, is refused here before anything moves; the
        // resident path's unit-affine reading is owed (the LibriSpeech record §17, R3.1).
        if !cells.is_translation() {
            return Err(HnnError::Unadmitted {
                reason: "the resident address reads translation moves; its unit-affine reading is owed",
            });
        }
        // [definition; agent-inferred, October 6] **The capacity preflight, before anything moves**
        // (`hnn::moment`, "The checked reading"): a nonempty passage's clock family must have a
        // certificate this field admits (`Field::capacity_for`: a located passage on a field whose
        // population is below the located `n*` is refused here), and a continuing moment must read
        // its capacity at its current state. A refusal leaves the lift, the moments, the address and
        // the aeon as the call found them.
        if !cells.is_empty() {
            field.capacity_for(cells)?;
        }
        // Every open shares Current: admit each source before moving it through this passage.
        // Sibling sources keep their own bins/ticks; only their shared-clock population moves.
        for open in resident.moments.values() {
            SourceCapacity::checked_of(open, &field, &resident.current)?;
        }
        let id = match moment {
            Some(id) if resident.moments.contains_key(id) => *id,
            Some(id) => {
                return Err(HnnError::UnknownHandle {
                    handle: Handle::Moment(*id),
                });
            }
            None => {
                let id: MomentId = resident.next_handle()?;
                // A moment opens on the passage's source incidence: one strand (the library endgame record §6, L2).
                let incidence: Vec<usize> = cells.sources().iter().map(|&(ring, _)| ring).collect();
                let opened =
                    SourceMoment::open_with_on(&field, &resident.current, &resident.constitution, &incidence)?;
                resident.issuer.publish(&id)?;
                resident.moments.insert(id, opened);
                id
            }
        };
        let before = resident.current.lift().to_vec();
        let found = resident.current.clone();
        let open = resident
            .moments
            .get_mut(&id)
            .expect("the moment was checked or opened");
        let start = Instant::now();
        // [definition; agent-inferred, October 5] A failed ingest discards its open, on both ports
        // (the device port's `ingest_open`: a failed card open holds no checked state, and the
        // parity law reads the same handles after the same refusal). The refused occurrence left
        // the lift as it was (`Field::step_occurrence`); on a founded chart only a passage's first
        // occurrence can leave the reached span, a union of transport orbits.
        let ingested = match open.ingest(&field, &mut resident.current, cells) {
            Ok(ingested) => ingested,
            Err(error) => {
                resident.moments.remove(&id);
                resident.current = found;
                return Err(error);
            }
        };
        // [definition; agent-inferred, October 6] The receipt's capacity is the checked reading
        // against the moment's producing partition and the reached lift point
        // (`SourceCapacity::checked_of`). The preflight admitted the clock family and the moment's
        // state, so a refusal here is a reached state outside the certificate: the whole open is
        // discarded (the failed-open disposition), and the lift returns to where the call found it,
        // so the address and aeon, which have not received the cells, stay consistent with it.
        let capacity = match SourceCapacity::checked_of(open, &field, &resident.current) {
            Ok(capacity) => capacity,
            Err(error) => {
                resident.moments.remove(&id);
                resident.current = found;
                return Err(error);
            }
        };
        let n = open.cells();
        let moment_bits = open.dense_bits();
        // The physical aging operand is each ring's actual elapsed ticks, not the number of
        // cells consumed. Every sibling carrying a Leaky source pays these same ring ticks.
        let ticks: Vec<u64> = resident
            .current
            .lift()
            .iter()
            .zip(&before)
            .map(|(after, before)| {
                u64::try_from(after - before).expect("a lift only advances at ingest")
            })
            .collect();
        // The actual prefix must also fit every sibling clock before address/aeon publication.
        // On a refused synchronization discard this open and restore the call's shared Current.
        let synchronization = resident.moments.iter().try_for_each(|(other_id, other)| {
            if *other_id != id && ingested.cells != 0 {
                other.check_clock_synchronization(&field, &resident.current, ingested.cells as u64, &ticks)
            } else {
                Ok(())
            }
        });
        if let Err(error) = synchronization {
            resident.moments.remove(&id);
            resident.current = found;
            return Err(error);
        }
        if let Some(ring) = recorded
            && resident.current.lift()[ring] != before[ring]
        {
            resident.moments.remove(&id);
            resident.current = found;
            return Err(HnnError::Unadmitted {
                reason: "an ingest under a held recording leaves the recorded ring's lift unmoved",
            });
        }
        // The receiving parametron's active suffix address receives the cells the moment took, each
        // tick's letter read by its register's clock, which stays the lift point's (its windings
        // since the aeon's opening, which the carry-out moves to its own lift point), and its
        // contact letters' site kinds then refresh from the published constitution, after the
        // ingest and never inside it (`hnn::receiving::LetterReader`).
        for (at, code) in cells.classes_read().take(ingested.cells).enumerate() {
            resident.address.receive_at(code, cells.advance(at))?;
        }
        let opening = if ingested.carry_out {
            resident.current.lift()
        } else {
            &resident.aeon.opening
        };
        if !resident
            .address
            .reader()
            .agrees(&field, &resident.current, opening)
        {
            return Err(HnnError::Shape {
                what: "the address register's clock against the lift point",
                expected: field.rings().len(),
                found: 0,
            });
        }
        resident.address.refresh(&field, &resident.constitution)?;
        resident.wall.ingest += start.elapsed();
        if ingested.cells > 0 {
            resident.aeon.keys_admitted = false;
        }
        resident.aeon.cells += ingested.cells as u64;
        resident.aeon.contiguous += ingested.cells as u64;
        if ingested.carry_out {
            resident.aeon.awaiting = true;
        }
        let detail = ReceiptDetail::Ingest {
            cells: ingested.cells as u64,
            moment_bits,
            capacity,
            source_bits: n * ceil_log2(&BigUint::from(field.alphabet())),
            carry_out: ingested.carry_out,
        };
        let mut work = ExactWork::nothing();
        work.resident(moment_bits);
        for _ in 0..ingested.cells {
            work.stepped();
        }
        let order = source_order(&field, resident.current.lift(), n);
        // Sibling advancement is declared by the actual consumed prefix, never requested cells.
        // Validate every synchronization before publishing any of the sibling metadata.
        if ingested.cells != 0 {
            for (other_id, other) in &mut resident.moments {
                if *other_id != id {
                    other.synchronize_clock(&field, &resident.current, ingested.cells as u64, &ticks)?;
                }
            }
        }
        Ok((
            id,
            IngestReturn {
                forward: ingested,
                order,
                receipt: receipt(&field, &ticks, &Rat::one(), work, detail)?,
            },
        ))
    }

    fn locate_keys(
        &self,
        resident: &mut Resident,
        crib: &Encoded,
        offset: usize,
    ) -> Result<LocateKeysReturn, HnnError> {
        resident.admit_exact_current()?;
        if !resident.aeon.keys_admitted {
            return Err(HnnError::KeysNotAdmitted);
        }
        let field = resident.field.clone();
        field.admit(crib)?;
        if crib.len() as u64 > resident.aeon.closed {
            return Err(HnnError::Shape {
                what: "a closing crib's cells against the closed aeon's",
                expected: usize::try_from(resident.aeon.closed).unwrap_or(usize::MAX),
                found: crib.len(),
            });
        }
        let location = keys::locate_closing(&field, &resident.current, crib, offset)?;
        // Rekey changes phase without elapsed source time. Stage the shared Current, validate
        // all ingest sources, then publish the new frame and clock certificates together.
        let mut rekeyed = resident.current.clone();
        let jumps = location.rekey(&field, &mut rekeyed)?;
        let external_ticks = vec![0; field.rings().len()];
        for open in resident.moments.values() {
            SourceCapacity::checked_of(open, &field, &resident.current)?;
            open.check_clock_synchronization(&field, &rekeyed, 0, &external_ticks)?;
        }
        for open in resident.moments.values_mut() {
            open.synchronize_clock(&field, &rekeyed, 0, &external_ticks)?;
        }
        resident.current = rekeyed;
        resident.prepared_recorded.invalidate();
        resident.address.synchronize(&field, &resident.current)?;
        resident.aeon.opening = resident.current.lift().to_vec();
        // The published ring clocks: each published ring's clock at the boundary, its phase class
        // the carried key and its winding kept; none where the ring fell back.
        let published = location
            .rings
            .iter()
            .map(|ring| match ring.carried {
                Some(_) => field
                    .ring(ring.ring)
                    .clock_at(&resident.current.lift()[ring.ring])
                    .map(Some),
                None => Ok(None),
            })
            .collect::<Result<Vec<_>, HnnError>>()?;
        let detail = ReceiptDetail::Keys {
            fibres: location.rings.iter().map(|ring| ring.fibre.len()).collect(),
            orbits: location.rings.iter().map(|ring| ring.orbits).collect(),
            fell_back: location.rings.iter().map(|ring| ring.fell_back).collect(),
            failing_loops: location
                .rings
                .iter()
                .map(|ring| ring.failing_loop.clone())
                .collect(),
            candidates: location.rings.iter().map(|ring| ring.seeds).collect(),
            work: location.rings.iter().map(|ring| ring.work).collect(),
            jumps,
        };
        let mut work = ExactWork::nothing();
        for ring in &location.rings {
            work.added(ring.work);
        }
        let order = source_order(&field, resident.current.lift(), crib.len() as u64);
        let zero_ticks = vec![0u64; field.rings().len()];
        Ok(InteractionReturn {
            forward: Component::Present(location),
            pullback: Component::Absent("key location is discrete; the key covector is a reading"),
            deposit: Component::Present(published),
            order: Component::Present(order),
            phases: Component::Absent("nothing is read when keys are located"),
            receipt: receipt(&field, &zero_ticks, &Rat::one(), work, detail)?,
        }
        .issued::<LocateKeysOperation>()
        .map_err(crate::holon::HolonError::from)?)
    }

    fn refine(
        &self,
        resident: &mut Resident,
        moment: &MomentId,
        phases: &ReceivingPhases,
    ) -> Result<
        (PendingId, RefineReturn),
        HnnError,
    > {
        resident.admit_exact_current()?;
        resident.issuer.admit(moment)?;
        self.refine_read(resident, ReadSource::Moment(moment), phases, None)
    }

    fn compare_issued(
        &self,
        resident: &mut Resident,
        pending: PendingId,
        target: &Encoded,
        capability: ReturnCapability,
    ) -> Result<(StagedId, CompareReturn), HnnError> {
        let _compare_cost = crate::hnn::constitution::migration_profile::Span::begin("compare.total", None);
        // The loan is for this exact handle, read before any slot is admitted, read or changed.
        capability.admits(&pending)?;

        // [agent-inferred, October 12; the ring columns record §5f; R6's M2b] A resident holding a
        // recording compares only its contemporary kept recorded Word, whose return is built forward.
        let recorded = resident.recording.is_some();
        if recorded {
            resident.admit_recorded_current()?;
        } else {
            resident.admit_exact_current()?;
        }
        resident.issuer.admit(&pending)?;
        // Everything is read from the borrowed pending ratio; it is consumed only once the compare
        // has succeeded, so a refused target or a refused read leaves it open (review S11).
        let field = resident.field.clone();
        let commit = resident.constitution.commit();
        let rides = resident.rides_rings();
        let slot = resident
            .pending
            .get(&pending)
            .ok_or(HnnError::UnknownHandle {
                handle: Handle::Pending(pending),
            })?;
        // [agent-inferred, October 12; R6's M3, the returned consequence] A generating resident, or a slot whose release
        // was committed, compares a slot only against the exterior consequence returned to it
        // (`Reference::return_consequence`): never against a caller's label, which may be the resident's own emission.
        // The compare consumes a target as its classes and its target phases from the slot's anchor, so the supplied
        // target is read the same way and must equal the returned one.
        if slot.returned.as_ref().is_some_and(|returned|
            returned.acknowledged.is_some_and(|extent| extent < returned.cells.len()))
        {
            return Err(HnnError::Unadmitted {
                reason: "a returned section enters completely before its deciding slot compares",
            });
        }
        let section = slot.returned.as_ref().is_some_and(|returned| returned.acknowledged.is_some());
        let actual = if section {
            slot.returned.as_ref().map(|returned| ReturnedTarget {
                acknowledged: None,
                ..returned.clone()
            })
        } else {
            slot.returned.clone()
        };
        if (resident.generated > 0 || slot.committed || section)
            && actual.as_ref() != Some(&ReturnedTarget::read(&field, &slot.ratio, target)?)
        {
            return Err(HnnError::Unadmitted {
                reason: "a generating resident compares a slot only against the exterior consequence returned to it",
            });
        }
        field.admit(target)?;
        let targets: Vec<usize> = target.classes_read().collect();
        let phases = slot.ratio.phases().clone();
        if targets.len() != phases.aperture() {
            return Err(HnnError::Shape {
                what: "targets against the aperture",
                expected: phases.aperture(),
                found: targets.len(),
            });
        }
        let id: StagedId = resident.next_handle()?;
        let slot = resident.pending.get_mut(&pending).expect("checked above");
        // The kept read is the contemporary read when the constitution is still the one it was
        // read at; otherwise the word is read again at the published constitution (module header,
        // "The kept read").
        let kept = slot.kept.take().filter(|kept| kept.commit == commit);
        let slot = &*slot;
        // A compare reads by its slot's own origin: a recorded slot carries its recorded passage into its
        // arrival, for its successor's re-read, and is compared under the recording it continued; an
        // ordinary slot is not compared while a recording is held (the delayed mixed mode is refused).
        if recorded != slot.recorded.is_some() {
            return Err(HnnError::Unadmitted {
                reason: "a compare reads by its slot's origin: a recorded slot under its recording, an ordinary slot without one",
            });
        }
        let ratio = &slot.ratio;
        let mut wall = WallTimes::default();
        let forward_cost = crate::hnn::constitution::migration_profile::Span::begin("compare.forward", None);
        let (word, faces) = match kept {
            Some(KeptRead { word, faces, .. }) => (word.resume(&field), faces),
            // A recorded slot whose kept read was dropped (a clone, or a deposit since its refine) reads its
            // own recorded passage again at the published constitution: the recording's opening and the
            // pressure its Word consumed. The recorded ring's material is excluded from every deposit, so
            // the read reaches the recording's end carry exactly; one that does not is refused.
            None if recorded => {
                let passage = slot.recorded.as_ref().expect("checked above");
                let start = Instant::now();
                let read = ratio.read_recorded_riding(
                    &field,
                    &resident.constitution,
                    rides.then_some(&resident.constitution),
                    &mut resident.charts,
                    &slot.opening,
                    passage.opening.as_opening(),
                    &passage.pressure,
                    0,
                    Some(&mut resident.prepared_recorded),
                )?;
                if read.0.recording_carry()? != passage.end {
                    return Err(HnnError::Unadmitted {
                        reason: "a recorded compare re-reads its own recorded passage to the recording's end carry",
                    });
                }
                resident.tally.read(&read.0.operands().charts());
                wall.compare_read = start.elapsed();
                read
            }
            None => {
                let start = Instant::now();
                let read = ratio.read_riding(
                    &field,
                    &resident.constitution,
                    &mut resident.charts,
                    &slot.opening,
                    rides,
                )?;
                resident.tally.read(&read.0.operands().charts());
                wall.compare_read = start.elapsed();
                read
            }
        };
        drop(forward_cost);
        crate::hnn::constitution::migration_profile::Span::rats("compare.forward", "logits", faces.logits.iter().flatten());
        let tree_cost = crate::hnn::constitution::migration_profile::Span::begin("compare.tree", None);
        // The tree part of the combined face at each phase's causal address (the landmark tree).
        let start = Instant::now();
        let against = ratio.against(&resident.constitution, &faces, &targets)?;
        wall.tree_read = start.elapsed();
        drop(tree_cost);
        let start = Instant::now();
        let residual: Vec<Vec<Rat>> = faces
            .logits
            .iter()
            .zip(&slot.emitted)
            .map(|(now, then)| now.iter().zip(then).map(|(a, b)| a - b).collect())
            .collect();
        // The tree face at the grain, the receiver's scored face (its population over the tree's
        // and the combined face, ruling A, received phase by phase; beside it the tree's executed
        // face alone), the Holon ratio and its covector ([`compare_phase`]).
        let holon_cost = crate::hnn::constitution::migration_profile::Span::begin("compare.holon_covector", None);
        let ComparePhase {
            tree_grain,
            scored,
            holon,
            covector,
            comparison,
        } = capability.prepare(&field, &resident.constitution, ratio, &slot.opening, against, target)?;
        drop(holon_cost);
        crate::hnn::constitution::migration_profile::Span::rats("compare.issued", "covector", covector.logits().iter().flatten());
        let map = resident
            .constitution
            .receiving_map(phases.ring())
            .ok_or(HnnError::MissingReceivingMap {
                ring: phases.ring(),
            })?
            .clone();
        wall.holon = start.elapsed();
        let start = Instant::now();
        // The comparison owner binds its return to the material, pending read and opening its word
        // ran on (G14 §4): compose admits no other.
        let contact_interval = self.consolidation.map(|declaration| {
            let supported = resident.constitution.contact_surface_storage(declaration.contact).is_none()
                && resident.constitution.contact_stiffness_signature(declaration.contact).is_none();
            (if supported { consolidation::read_contact_interval(&word, declaration) } else { Ok(None) })
                .map(|contact| (declaration, contact))
        }).transpose()?;
        let pullback_cost = crate::hnn::constitution::migration_profile::Span::begin("compare.pullback", None);
        let back = word
            .pull_back(&covector, &map, &ratio.anchor()[phases.ring()], &phases)?
            .bound_to(&comparison);
        wall.pull_back = start.elapsed();
        drop(pullback_cost);
        let start = Instant::now();
        let compose_cost = crate::hnn::constitution::migration_profile::Span::begin("compare.compose", None);
        let (pullback, deposit) = compose(&back, &comparison)?;
        drop(compose_cost);
        // The staged deposit is this compare's own: its request names the admitted handle.
        if deposit.requested_for() != Some(pending) {
            return Err(HnnError::Unadmitted {
                reason: "a compare stages only the deposit of its own admitted handle (G14)",
            });
        }
        // The deposit is staged under this resident's occurrence (G14 §3): no other resident's
        // constitution publishes it.
        let deposit = resident.issuer.stage(deposit)?;
        wall.compose = start.elapsed();
        let code_length = window_code_length(&scored.model)?;
        let order = source_order(&field, ratio.anchor(), ratio.moment().cells());
        let consolidation = contact_interval.map(|(declaration, contact)| {
            consolidation::ConsolidationWitness::capture(resident, declaration, contact)
        }).transpose()?;
        let mut work = ExactWork::nothing();
        wrote_all(&mut work, covector.logits().iter().flatten());
        wrote_all(&mut work, back.opening.iter().flatten());
        let detail = ReceiptDetail::Compare {
            code_length: code_length.clone(),
            excess: holon.excess(),
            windings: holon.phases().iter().map(PhaseRatio::winding).collect(),
            residual,
            reached: deposit.loci(),
            released: back.released.clone(),
            tree: scored.tree,
            tree_grain,
            model: scored.model,
        };
        let steps = phases.junction_steps() as u64;
        let ticks = vec![steps; field.rings().len()];
        let mut port_receipt = receipt(&field, &ticks, field.step(), work, detail)?;
        port_receipt.unresolved = holon
            .faces()
            .faces
            .iter()
            .map(|face| face.fibres())
            .collect();
        let capture_resume = resident.pending.get(&pending).cloned();
        let Some(PendingSlot { ratio, opening, recorded: passage, .. }) = resident.pending.remove(&pending) else {
            return Err(HnnError::UnknownHandle {
                handle: Handle::Pending(pending),
            });
        };
        resident.ledger.arrive(code_length, targets.len() as u64);
        resident.wall += wall;
        resident.issuer.publish(&id)?;
        resident.staged.insert(
            id,
            StagedSlot {
                capture_resume,
                deposit: deposit.clone(),
                consolidation,
            },
        );
        resident.arrived = Some(Arrived {
            comparison: ArrivedComparison::compared(ratio, targets, &holon, id),
            opening,
            recorded: passage,
        });
        Ok((
            id,
            CompareReturn {
                forward: holon,
                pullback,
                deposit,
                order,
                phases: vec![phases],
                receipt: port_receipt,
            },
        ))
    }

    fn deposit(
        &self,
        resident: &mut Resident,
        staged: StagedId,
    ) -> Result<DepositReturn, HnnError> {
        let prepared = mutual::PreparedDepositPublication::prepare(resident, staged);
        match prepared {
            Ok(prepared) => Ok(prepared.commit()),
            Err(refusal @ HnnError::ConstitutionBudget { .. }) => {
                // Preserve the ordinary budget-refusal disposition: consume only this staged
                // deposit. Paired publication makes its own explicit two-handle disposition.
                resident.staged.remove(&staged);
                Err(refusal)
            }
            Err(refusal) => Err(refusal),
        }
    }

    fn release(
        &self,
        resident: &mut Resident,
        pending: &PendingId,
        decision: &DecisionRule,
    ) -> Result<ReleaseReturnOf, HnnError> {
        resident.admit_exact_current()?;
        resident.issuer.admit(pending)?;
        let slot = resident
            .pending
            .get(pending)
            .ok_or(HnnError::UnknownHandle {
                handle: Handle::Pending(*pending),
            })?;
        let field = &resident.field;
        let phases = slot.ratio.phases().clone();
        let current = slot.ratio.current(field)?;
        let mut word = slot.ratio.open_on(
            field,
            &resident.constitution,
            &mut resident.charts,
            &slot.opening,
        )?;
        resident.tally.read(&word.operands().charts());
        let anchors = word.forward(&phases)?;
        let reads = anchors
            .iter()
            .map(|anchor| phases.read(field, &resident.constitution, &current, anchor))
            .collect::<Result<Vec<_>, _>>()?;
        // No cell of the window is released yet: every phase reads the tree at the window's
        // opening address (`ActiveAddress::phase`).
        let wave = Faces::of_reads(&reads, phases.grain())?;
        let faces = slot
            .ratio
            .against(&resident.constitution, &wave, &[])?
            .faces;
        // The width is read from the receiving phases' fibres; the tolerance is their grain.
        let width = release_width(&phases, &faces)?;
        let tolerance = Rat::new(BigInt::one(), BigInt::from(phases.grain()));
        let options = LawfulOptions::assemble(&width, tolerance.clone(), None, false)?;
        let decided = release(decision, &options)?;
        let released = matches!(decided, ReleaseReturn::Released { .. });
        let split = if resident
            .constitution
            .ring_resonator(phases.ring())
            .is_some()
        {
            [
                Component::Absent("the loaded resonator has no campaign-3 RIDE/FOUND read"),
                Component::Absent("the loaded resonator has no campaign-3 RIDE/FOUND read"),
            ]
        } else {
            match anchors.last() {
                Some(anchor) => resonance_reading(field.ring(phases.ring()), anchor)?,
                None => [
                    Component::Absent("the window read no anchor"),
                    Component::Absent("the window read no anchor"),
                ],
            }
        };
        let order = source_order(field, slot.ratio.anchor(), slot.ratio.moment().cells());
        let ticks = vec![phases.junction_steps() as u64; field.rings().len()];
        let mut port_receipt = receipt(
            field,
            &ticks,
            field.step(),
            ExactWork::nothing(),
            ReceiptDetail::Release {
                width: width.clone(),
                tolerance,
                decision: decided.clone(),
                split,
            },
        )?;
        port_receipt.unresolved = faces.faces.iter().map(|face| face.fibres()).collect();
        // A hold is a typed non-emission with its actual decision, width and fibres (G14 §7).
        let forward = if released {
            Emission::Released(faces)
        } else {
            Emission::Held {
                decision: decided,
                width,
                unresolved: port_receipt.unresolved.clone(),
            }
        };
        Ok(ReleaseReturnOf {
            forward,
            order,
            phases: vec![phases],
            receipt: port_receipt,
        })
    }

    fn close_aeon(
        &self,
        resident: &mut Resident,
        admitted: &[ReceivingPhases],
    ) -> Result<CloseAeonReturn, HnnError> {
        self.close_aeon_with(resident, admitted, |ledger| {
            if ledger.complete_balance().is_none() {
                return Err(HnnError::Unadmitted {
                    reason: "missing code attribution requires close_aeon_observed",
                });
            }
            Ok(ledger.close())
        }, |balance, literal| balance.against_literal(literal))
    }

    fn discard(
        &self,
        resident: &mut Resident,
        handle: Handle,
    ) -> Result<DiscardReturn, HnnError> {
        match handle {
            Handle::Moment(id) => resident.issuer.admit(&id)?,
            Handle::Pending(id) => resident.issuer.admit(&id)?,
            Handle::Staged(id) => resident.issuer.admit(&id)?,
        }
        let bits = match handle {
            Handle::Moment(id) => resident.moments.remove(&id).map(|m| m.dense_bits()),
            // The discarded refinement's word ran, and its refine already carried its end.
            Handle::Pending(id) => resident.pending.remove(&id).map(|slot| slot.bits()),
            Handle::Staged(id) => resident.staged.remove(&id).map(|s| s.deposit.bits()),
        }
        .ok_or(HnnError::UnknownHandle { handle })?;
        let zero_ticks = vec![0u64; resident.field.rings().len()];
        Ok(InteractionReturn {
            forward: Component::Present(()),
            pullback: Component::Absent("a discard returns nothing"),
            deposit: Component::Absent("a discard deposits nothing"),
            order: Component::Absent("a discard leaves the source order unchanged"),
            phases: Component::Absent("nothing is read by a discard"),
            receipt: receipt(
                &resident.field,
                &zero_ticks,
                &Rat::one(),
                ExactWork::nothing(),
                ReceiptDetail::Discard { bits },
            )?,
        }
        .issued::<DiscardOperation>()
        .map_err(crate::holon::HolonError::from)?)
    }
}

// -------------------------------------------------------------------------------------------
// the compare's composition

fn negated(values: &[Rat]) -> Vec<Rat> {
    values.iter().map(|x| -x).collect()
}

fn matrix_of(rows: Vec<Vec<Rat>>, columns: usize) -> Result<ExactRatMatrix, HnnError> {
    Ok(ExactRatMatrix::shaped(rows.len(), columns, rows)?)
}

/// **The compare's composition** (module header): the complete pullback and the deposit staged
/// inside the pending ratio's causal diamond.
///
/// [definition; agent-inferred] **Its exact chart.** Each gradient is a sum of rank-one terms over
/// the word's ticks (`Σ_t u_t x̄_tᵀ`, `Σ_t 2 r̄_t (w − ω)_tᵀ`, the slices' `σ[(x̄·v)u − (u·v)x̄]`, …)
/// whose vectors carry the word's large common denominators. Each tick's vectors are read once in
/// the integral chart (integers over their least common denominator), the sums are formed over
/// integers on one common denominator, and each entry is normalized once
/// ([`crate::ratio::linear::vector::IntegralMatrix`]). A reduced ratio is canonical, so every entry
/// equals the termwise rational sum. The offset counts enter the pair port through their nonzero
/// slots only, summed over the small counts as `C_c b_ρ`, `C_cᵀ a_ρ` and `a_ρᵀ C_c b_ρ` before the
/// word's `e_ρ·h_c` and `h_c` multiply them (distributivity over ℚ).
///
/// [definition; agent-inferred] **Its realization** (module header, "The host realization"): the
/// receiving map's gradient by row blocks, then the rings (each reading only its own ticks and
/// material, the slices of a ring each reading only their own pair), the standings, the source
/// rings (the pair port's ranks each reading only their own reads) and the contacts (each reading
/// only its own ticks and factors) run together, each writing only its own part; the parts are
/// joined afterwards in ring and contact order, so the deposit's steps stand in the serial order.
///
/// [definition; agent-inferred, October 11; the enforcement record §4] **Bound to its comparison**
/// (G14): composed only from a return bound to this very [`Comparison`] (its occurrence) and whose
/// source is its covector; the material, pending read, opening, targets and receiving steps are the
/// comparison's own, never a caller's. It is public for a device backend's compare, whose resident
/// then stages the deposit under the occurrence its return's loan was minted for
/// ([`crate::hnn::port::Issuer::stage`]). The deposit shares the comparison's material.
///
/// [definition; agent-inferred, October 12; the ring columns record §5c] **The declared chart of its
/// gradients.** On a lattice Word every returned gradient is read in the executed straight-through chart
/// (the executed charts, splits as the identity): the ring families exactly forward where a ring
/// population rode the Word, the other families from the reverse reading, which splits its adjoints.
/// No derivative of a split or of a recalculated chart is claimed, and the certified step certifies the
/// declared local step, not a finite decrease of the quantized score. A recorded Word's return is built
/// forward and excludes its recorded ring's own material.
pub fn compose(back: &WordReturn, comparison: &Comparison) -> Result<(Pullback, Deposit), HnnError> {
    let request = comparison.binds(back)?;
    let core = comparison.core();
    let (pullback, deposit) = compose_on(
        &core.field,
        std::sync::Arc::clone(&core.material),
        &core.ratio,
        &core.opening,
        back,
        &core.targets,
        &core.steps,
    )?;
    Ok((
        pullback,
        deposit.requested(request).compared_under(comparison.witness()).with_reached_opening(back),
    ))
}

/// [`compose`]'s law on caller-supplied targets and receiving steps: crate-private, for the owners
/// and tests that hold their own comparison.
pub(crate) fn compose_raw(
    field: &Field,
    constitution: &Constitution,
    ratio: &PendingRatio,
    opening: &WordOpening,
    back: &WordReturn,
    targets: &[usize],
    steps: &[ReceivingStep],
) -> Result<(Pullback, Deposit), HnnError> {
    compose_on(
        field,
        std::sync::Arc::new(constitution.clone()),
        ratio,
        opening,
        back,
        targets,
        steps,
    )
}

/// The composition on its producing material, shared with the deposit it mints.
fn compose_on(
    field: &Field,
    material: std::sync::Arc<Constitution>,
    ratio: &PendingRatio,
    opening: &WordOpening,
    back: &WordReturn,
    targets: &[usize],
    steps: &[ReceivingStep],
) -> Result<(Pullback, Deposit), HnnError> {
    let constitution = material.as_ref();
    let phases = ratio.phases();
    // The word's diamond opened on what it opened on (the reception carry §8): under the carry the
    // carried interior moves from tick 0, so its ticks enter each locus's window.
    let diamond = Diamond::opened(field, phases, &opening.support(field));
    let released = constitution.released();
    let retained = |locus: Locus| diamond.retains(field, locus) && !released.contains(&locus);
    let receiving = phases.ring();
    let composed = compose_return(
        field,
        constitution,
        &diamond,
        ratio.anchor(),
        &ratio.current(field)?,
        ratio.moment(),
        back,
    )?;
    // The receiving parametron's landmark tree (`compression::landmark::context`): each compared target deposits on
    // the paths its phase's causal address opens, in cell order, when the comparison reached the
    // receiving locus.
    if targets.len() != back.reads.len() {
        return Err(HnnError::Shape {
            what: "the compared targets against the receiving reads",
            expected: back.reads.len(),
            found: targets.len(),
        });
    }
    let landmarks: Vec<LandmarkStep> = if retained(Locus::ReceivingMap(receiving)) {
        ratio
            .addresses(targets)?
            .into_iter()
            .zip(targets)
            .map(|(address, &class)| LandmarkStep {
                ring: receiving,
                address,
                class,
            })
            .collect()
    } else {
        Vec::new()
    };
    // The word's reach (the certified step's reading): the receiver reads its anchor at each
    // receiving epoch `e_j`, after `e_j` full ticks, and the moment enters once, at the open.
    let reach = Reach {
        receiver: receiving,
        stations: phases.epochs().map(|epoch| epoch as u64).collect(),
        entries: vec![0],
        phases: composed.phases,
        loci: diamond.retained(field),
    };
    Ok((
        composed.pullback,
        Deposit::new_on(std::sync::Arc::clone(&material),
            composed.linear,
            composed.factors,
            composed.reached,
        )
        .with_reach(reach)
        .with_landmarks(landmarks)
        .with_receiving(if retained(Locus::ReceivingMap(receiving)) {
            steps.to_vec()
        } else {
            Vec::new()
        }),
    ))
}

/// [definition; agent-inferred] **A word return composed onto the loci** ([`compose_return`]): the
/// complete pullback, the linear loci's windows, the factor families' steps, the loci reached, and
/// the most phases one source moment occupied (the phase-binned counts one injection sums, which
/// the certified step's reach reads), before any landmark tree or receiving face is joined to them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ComposedReturn {
    pub pullback: Pullback,
    pub linear: Vec<LinearStep>,
    pub factors: Vec<FactorStep>,
    pub reached: Vec<Locus>,
    pub phases: u64,
}

/// **A word return composed onto every locus inside a causal diamond** ([`compose`]'s law, read
/// from its operands directly): the receiving map `R` of the diamond's receiver from the return's
/// reads, every ring's element and standing, the source rings' ports and moment from the return's
/// opening covector against the moment's counts at the lift `anchor`, the loaded resonators and
/// the contacts, each only at loci the diamond retains and the constitution has not released.
/// The compare composes a word's return in its pending ratio's diamond and joins the landmark tree
/// to it; U6's retired linear readout (batch H) composed a refinement's joined return in the
/// refinement's diamond and joined nothing else.
pub fn compose_return(
    field: &Field,
    constitution: &Constitution,
    diamond: &Diamond,
    anchor: &[BigInt],
    current: &Current,
    moment: &SourceMoment,
    back: &WordReturn,
) -> Result<ComposedReturn, HnnError> {
    use crate::ratio::linear::vector::{Chart, combination, integral};
    let released = constitution.released();
    let retained = |locus: Locus| diamond.retains(field, locus) && !released.contains(&locus);
    let alphabet = field.alphabet();
    let h = field.step().clone();
    let mut linear: Vec<LinearStep> = Vec::new();
    let mut factors: Vec<FactorStep> = Vec::new();
    let mut phases = 0u64;
    let one = Rat::one();

    // The receiving map: Σ_j g_j ⊗ P_R^(τ_R) v_R(e_j), by row blocks.
    let receiving = diamond.receiver();
    let width_r = field.ring(receiving).width();
    crate::hnn::constitution::migration_profile::Span::rats("compose.input", "f", back.reads.iter().flat_map(|(f,_)| f));
    crate::hnn::constitution::migration_profile::Span::rats("compose.input", "g", back.reads.iter().flat_map(|(_,g)| g));
    let read_charts: Vec<[Chart; 2]> = back
        .reads
        .iter()
        .map(|(feature, gradient)| [integral(gradient), integral(feature)])
        .collect();
    let map_gradient = outer_rows(
        2 * alphabet,
        width_r,
        &read_charts
            .iter()
            .map(|[gradient, feature]| (&one, gradient, feature))
            .collect::<Vec<_>>(),
    );
    let samples = crate::hnn::port::receiving_normal_samples(&back.reads);
    if retained(Locus::ReceivingMap(receiving)) {
        linear.push(LinearStep {
            locus: LinearLocus::Receiving(receiving),
            samples,
        });
    }

    // A ring population's returns compose only on the material, current and receiving map that
    // produced them (the ring columns record §5).
    if let Some(returns) = &back.rings {
        returns.binds(constitution, current, receiving)?;
        #[cfg(test)]
        ring_parity::read(returns.reading.clone());
    }
    // The rings' element material and class covectors, the rings together.
    let parts = indexed(field.rings().len(), |g| {
        compose_ring(field, constitution, back, diamond, &retained, g)
    })?;
    let mut ring_pullbacks = Vec::with_capacity(parts.len());
    let mut classes_all: Vec<Vec<Rat>> = Vec::with_capacity(parts.len());
    let mut midpoint_energy: Vec<Rat> = Vec::with_capacity(parts.len());
    let mut element_covector: Vec<Rat> = Vec::with_capacity(parts.len());
    for (g, part) in parts.into_iter().enumerate() {
        // The test oracle's readings, recorded on the composing thread.
        #[cfg(test)]
        if let Some((reverse, forward, explained)) = &part.parity {
            ring_parity::record(g, reverse.clone(), forward.clone(), *explained);
        }
        #[cfg(not(test))]
        let _ = g;
        linear.extend(part.contrast);
        factors.extend(part.factors);
        ring_pullbacks.push(part.pullback);
        classes_all.push(part.classes);
        midpoint_energy.push(part.energy);
        element_covector.push(part.covector);
    }

    // The standing, through the declared lock chart: Δ = M q with the contrast map `M`, which is
    // symmetric, so ∂ℓ/∂q = Mᵀ g_σ = M g_σ ([`Field::contrast`]). A move of `q_g` moves the
    // contrast of `g` and of the other end of each contact at `g`: its chart's reach, each ring with
    // its element window's energy, and its covector scale the largest of their elements' adjoints
    // (`hnn::constitution`, "The factor families' certified step").
    let class_fields: Vec<&[Rat]> = classes_all.iter().map(Vec::as_slice).collect();
    let standings = indexed(field.rings().len(), |g| field.contrast(g, &class_fields))?;
    for (g, standing) in standings.into_iter().enumerate() {
        if retained(Locus::Standing(g)) {
            let mut rings = vec![g];
            for contact in field.contacts() {
                let (from, to) = contact.ends();
                for (end, other) in [(from, to), (to, from)] {
                    if end == g && !rings.contains(&other) {
                        rings.push(other);
                    }
                }
            }
            let covector = rings
                .iter()
                .map(|&r| element_covector[r].clone())
                .max()
                .unwrap_or_else(Rat::zero);
            factors.push(FactorStep {
                gradient: FactorGradient::Standing {
                    ring: g,
                    gradient: negated(&standing),
                    reach: rings
                        .iter()
                        .map(|&r| (r, midpoint_energy[r].clone()))
                        .collect(),
                },
                energy: midpoint_energy[g].clone(),
                covector,
            });
        }
        ring_pullbacks[g].standing = standing;
    }

    // The source rings: E_g, E_g^(δ) and the moment's covector, from the covector on the opening storage
    // (a recorded Word's from its population's sweep, record §5m). A recorded ring's source port is its
    // own material, excluded from its Word's variation.
    let excluded = back.rings.as_ref().and_then(|returns| returns.excluded);
    for &g in field.sources().iter().filter(|&&g| excluded != Some(g)) {
        let ring = field.ring(g);
        let n = ring.width();
        let d = ring.placements().len();
        let opening = &back.opening[g];
        let turned: Vec<Vec<Rat>> = (0..d)
            .map(|c| ring.rotate(opening, &(BigInt::from(c) - &anchor[g])))
            .collect();
        let turned_charts: Vec<Chart> = indexed(turned.len(), |c| Ok(integral(&turned[c])))?;
        let source = constitution
            .source_port(g)
            .ok_or(HnnError::MissingSourcePort { ring: g })?;
        // The passage (the request, continued by any placed section, in its one population,
        // `hnn::moment`) enters through `E_g` at the request's frame.
        let modulus = constitution.transport(g);
        let gradient = moment.encoder_covector(field, &current, g, opening, &modulus)?;
        let source_t = source.transpose()?;
        // The covector on the moment's counts at their weights (ruling B: the open reads
        // `M[c] w(c)`, so `∂/∂M[c] = w(c) Eᵀ h` with the weights held; at a transport of modulus
        // one `w = ν̂(n)` at every phase, an empty one included).
        let weights = if modulus.is_one() {
            vec![PopulationChart::of(field).value(moment.population(g)?); turned.len()]
        } else {
            moment.phase_weights(field, g, &modulus)?
        };
        let moment_covector = indexed(turned.len(), |c| {
            Ok(apply_rows(&source_t, &turned[c])?
                .into_iter()
                .map(|x| x * &weights[c])
                .collect())
        })?;
        // One sample per occupied phase: its feature the passage's normalized counts.
        let mut source_samples = Vec::new();
        for (c, h) in turned.iter().enumerate() {
            if moment.phase_counts(g, c)?.iter().all(|x| *x == 0) {
                continue;
            }
            let feature = moment.normalized_counts(field, g, c, &modulus)?;
            source_samples.push(Sample {
                weight: one.clone(),
                feature,
                covector: negated(h),
                masses: None,
            });
        }
        let mut pair_pullbacks = Vec::new();
        let mut pair_steps = Vec::new();
        for &offset in field.offsets() {
            let pair = constitution
                .pair_port(g, offset)
                .ok_or(HnnError::MissingSourcePort { ring: g })?;
            let rank = pair.rank();
            // The whole normalized offset moment of each phase `(x, a, C_c[x, a] ν̂)` over its pair
            // population (`hnn::moment`: the open reads no held cell), read once; none at an empty
            // population.
            let tables = [moment.offset_table(field, g, offset)?];
            let mut nonzero: Vec<Vec<(usize, usize, Rat)>> = Vec::with_capacity(d);
            let mut energy = Rat::zero();
            for c in 0..d {
                let mut slots = Vec::new();
                for table in tables.iter().flatten() {
                    for (slot, value) in table.normalized(c, alphabet) {
                        energy += &value * &value;
                        slots.push((slot / alphabet, slot % alphabet, value));
                    }
                }
                nonzero.push(slots);
            }
            // Each rank reads only its own reads `a_ρ`, `b_ρ`, `e_ρ`: the ranks run together.
            let ranks = indexed(rank, |rho| {
                let (a_rho, b_rho, e_rho) = (
                    &pair.current_reads()[rho],
                    &pair.earlier_reads()[rho],
                    &pair.outputs()[rho],
                );
                // Per phase: w_ρc = a_ρᵀ C_c b_ρ, C_c b_ρ (by the current cell) and C_cᵀ a_ρ (by
                // the earlier cell), over the small counts.
                let mut weights = Vec::with_capacity(d);
                let mut by_current: Vec<(Rat, Chart)> = Vec::with_capacity(d);
                let mut by_earlier: Vec<(Rat, Chart)> = Vec::with_capacity(d);
                for (slots, h) in nonzero.iter().zip(&turned) {
                    let mut weight = Rat::zero();
                    let e_h = dot(e_rho, h);
                    let mut current_row = vec![Rat::zero(); alphabet];
                    let mut earlier_row = vec![Rat::zero(); alphabet];
                    for (x, y, count) in slots {
                        weight += count * &a_rho[*x] * &b_rho[*y];
                        if !e_h.is_zero() {
                            current_row[*x] += count * &b_rho[*y];
                            earlier_row[*y] += count * &a_rho[*x];
                        }
                    }
                    weights.push(weight);
                    if !e_h.is_zero() {
                        by_current.push((e_h.clone(), integral(&current_row)));
                        by_earlier.push((e_h, integral(&earlier_row)));
                    }
                }
                Ok((
                    combination(n, weights.iter().zip(&turned_charts)),
                    combination(
                        alphabet,
                        by_current.iter().map(|(weight, chart)| (weight, chart)),
                    ),
                    combination(
                        alphabet,
                        by_earlier.iter().map(|(weight, chart)| (weight, chart)),
                    ),
                ))
            })?;
            let mut outputs = Vec::with_capacity(rank);
            let mut current_reads = Vec::with_capacity(rank);
            let mut earlier_reads = Vec::with_capacity(rank);
            for (output, current_read, earlier_read) in ranks {
                outputs.push(output);
                current_reads.push(current_read);
                earlier_reads.push(earlier_read);
            }
            // The covector one phase's injection carries: the turned opening at each phase the
            // offset moment occupies.
            let covector = nonzero
                .iter()
                .zip(&turned)
                .filter(|(slots, _)| !slots.is_empty())
                .flat_map(|(_, h)| h.iter().map(Signed::abs))
                .max()
                .unwrap_or_else(Rat::zero);
            pair_steps.push(FactorStep {
                gradient: FactorGradient::PairPort {
                    ring: g,
                    offset,
                    outputs: outputs.iter().map(|x| negated(x)).collect(),
                    current: current_reads.iter().map(|x| negated(x)).collect(),
                    earlier: earlier_reads.iter().map(|x| negated(x)).collect(),
                },
                energy,
                covector,
            });
            pair_pullbacks.push((offset, [outputs, current_reads, earlier_reads]));
        }
        phases = phases.max(source_samples.len() as u64);
        if retained(Locus::SourcePort(g)) {
            linear.push(LinearStep {
                locus: LinearLocus::SourcePort(g),
                samples: source_samples,
            });
            factors.extend(pair_steps);
        }
        ring_pullbacks[g].source = Some(gradient);
        ring_pullbacks[g].pair = pair_pullbacks;
        ring_pullbacks[g].moment = Some(moment_covector);
    }

    // The loaded resonators: reverse their transient local state in reverse tick order (the word
    // returns each tick's transposed solve and operands), then pull the declared scalar amplitudes onto
    // their immutable base forms. The exact inverse/material derivative and the executed chart's
    // adjoint residual remain separate readings in `WordReturn`.
    if back.resonators.len() != field.rings().len() {
        return Err(HnnError::Shape {
            what: "the loaded resonator pullbacks by ring",
            expected: field.rings().len(),
            found: back.resonators.len(),
        });
    }
    // [agent-inferred, October 12; the ring columns record §5h] A ring population that rode the Word
    // returns its free loaded rings' gains forward ([`ring::GainReturn`]); the reverse resonator ticks
    // are read otherwise. A recorded ring's resonator is excluded from its Word's variation and composes
    // nothing.
    let mut resonator_pullbacks = Vec::new();
    for g in 0..back.resonators.len() {
        let excluded = back.rings.as_ref().is_some_and(|returns| returns.excluded == Some(g));
        let forward = back
            .rings
            .as_ref()
            .and_then(|returns| returns.rings.get(g))
            .and_then(|part| part.resonator.as_ref());
        let read = match forward {
            Some(forward) => {
                #[cfg(test)]
                gain_parity(constitution, back, diamond, &h, g, forward)?;
                Some(forward.clone())
            }
            None if excluded => None,
            None => reverse_gains(constitution, back, diamond, &h, g)?,
        };
        let Some(crate::hnn::word::variation::ring::GainReturn {
            gradients,
            energies,
            covector,
            reached,
        }) = read
        else {
            continue;
        };
        if retained(Locus::Resonator(g)) && reached {
            for family in 0..gradients.len() {
                factors.push(FactorStep {
                    gradient: FactorGradient::Resonator {
                        ring: g,
                        family,
                        gradient: -gradients[family].clone(),
                    },
                    energy: energies[family].clone(),
                    covector: covector.clone(),
                });
            }
        }
        resonator_pullbacks.push(ResonatorPullback {
            ring: g,
            gains: gradients,
            energy: energies,
        });
    }

    // The contacts: their channel factors, conductance and pair geometry, the contacts together (a
    // recorded Word's transit ticks and conductance covectors from its population, record §5m).
    #[cfg(test)]
    contact_parity(back)?;
    let parts = indexed(field.contacts().len(), |a| {
        compose_contact(field, constitution, back, diamond, &retained, anchor, &h, a)
    })?;
    let mut contact_pullbacks = Vec::with_capacity(parts.len());
    for (steps, pullback) in parts {
        factors.extend(steps);
        contact_pullbacks.push(pullback);
    }

    // A recorded ring's own material (its element, resonator and source port) is excluded from its
    // Word's variation and reached no locus through this return.
    let excluded_locus = |locus: &Locus| match locus {
        Locus::Element(g) | Locus::Resonator(g) | Locus::SourcePort(g) => excluded == Some(*g),
        _ => false,
    };
    let reached: Vec<Locus> = crate::hnn::retention::loci(field)
        .into_iter()
        .filter(|locus| retained(*locus) && !excluded_locus(locus))
        .collect();
    let pullback = Pullback {
        rings: ring_pullbacks,
        contacts: contact_pullbacks,
        resonators: resonator_pullbacks,
        receiving: (receiving, matrix_of(map_gradient, width_r)?),
    };
    Ok(ComposedReturn {
        pullback,
        linear,
        factors,
        reached,
        phases,
    })
}

/// **One ring's part of the composition**: its contrast port's window (when retained), its
/// passive and slice factor steps (when retained), its pullback without the standing and the
/// source parts, its class covector and its midpoints' energy.
pub(crate) struct RingPart {
    pub(crate) contrast: Option<LinearStep>,
    pub(crate) factors: Vec<FactorStep>,
    /// The largest entry of an adjoint `u_t` in the element's window (its families' covector scale).
    pub(crate) covector: Rat,
    pub(crate) pullback: RingPullback,
    pub(crate) classes: Vec<Rat>,
    pub(crate) energy: Rat,
    /// The test oracle's reading of a forward part: the reverse covector scale, the forward one, and
    /// the count of entries the residual pairing moved.
    #[cfg(test)]
    pub(crate) parity: Option<(Rat, Rat, usize)>,
}

/// **Ring `g`'s part of the composition** (see [`compose`]): its ticks' vectors read once in the
/// integral chart, `K̄ = Σ_t u_t x̄_tᵀ`, the contrast port's `Σ_t u_t c_tᵀ`, and per slice the class
/// and the slice's gradients, the slices together.
pub(crate) fn compose_ring(
    field: &Field,
    constitution: &Constitution,
    back: &WordReturn,
    diamond: &Diamond,
    retained: &(impl Fn(Locus) -> bool + Sync),
    g: usize,
) -> Result<RingPart, HnnError> {
    use crate::ratio::linear::vector::{Chart, IntegralMatrix, integer_dot, integral, lcm};
    // A recorded ring's material is excluded from its Word's variation: it composes no step.
    if back.rings.as_ref().is_some_and(|returns| returns.excluded == Some(g)) {
        let passive = constitution.passive_factor(g);
        let n = field.ring(g).width();
        let slices = constitution.slices(g);
        return Ok(RingPart {
            contrast: None,
            factors: Vec::new(),
            covector: Rat::zero(),
            pullback: RingPullback {
                ring: g,
                passive: ExactRatMatrix::zero(passive.rows(), passive.columns())?,
                contrast: ExactRatMatrix::zero(n, n)?,
                slices: slices
                    .iter()
                    .map(|(u, v)| (vec![Rat::zero(); u.len()], vec![Rat::zero(); v.len()]))
                    .collect(),
                classes: vec![Rat::zero(); slices.len()],
                standing: Vec::new(),
                source: None,
                pair: Vec::new(),
                moment: None,
            },
            classes: vec![Rat::zero(); slices.len()],
            energy: Rat::zero(),
            #[cfg(test)]
            parity: None,
        });
    }
    if let Some(forward) = back.rings.as_ref().and_then(|returns| returns.rings.get(g)) {
        return compose_ring_forward(field, constitution, back, diamond, retained, g, forward);
    }
    let one = Rat::one();
    let n = field.ring(g).width();
    let passive = constitution.passive_factor(g);
    let slices = constitution.slices(g);
    let ticks = &back.elements[g];
    // The sheet classes this word read.
    let sheets = sheet_classes(field, constitution, g)?;
    // Each tick's adjoint `u`, midpoint `x̄` and contrast `c`, read once in the integral chart.
    let charts: Vec<[Chart; 3]> = indexed(ticks.len(), |t| {
        let tick = &ticks[t];
        Ok([
            integral(&tick.adjoint),
            integral(&tick.midpoint),
            integral(&tick.contrast),
        ])
    })?;
    // K̄ = Σ_t u_t x̄_tᵀ and the contrast port's Σ_t u_t c_tᵀ.
    let element_gradient =
        IntegralMatrix::outer_sum(n, n, charts.iter().map(|[u, x, _]| (&one, u, x)));
    let contrast_gradient = outer_rows(
        n,
        n,
        &charts
            .iter()
            .map(|[u, _, c]| (&one, u, c))
            .collect::<Vec<_>>(),
    );
    // The classes `Σ_t (u·s)(x̄·v) − (u·v)(x̄·s)` and the slices' gradients
    // `σ Σ_t [(x̄·v)u − (u·v)x̄]`, `σ Σ_t [(u·s)x̄ − (x̄·s)u]`, on the common denominator
    // `D = lcm_t(d_u d_x̄)` of the ticks' `u x̄ᵀ`.
    let common = charts
        .iter()
        .fold(BigInt::one(), |d, [u, x, _]| lcm(&d, &(&u.1 * &x.1)));
    let lifted: Vec<(Vec<BigInt>, Vec<BigInt>)> = charts
        .iter()
        .map(|[u, x, _]| {
            let factor = &common / (&u.1 * &x.1);
            (
                u.0.iter().map(|value| value * &factor).collect(),
                x.0.iter().map(|value| value * &factor).collect(),
            )
        })
        .collect();
    // Each slice reads only its own pair `(s, v)` against the shared ticks: the slices run
    // together.
    let per_slice = indexed(slices.len(), |rho| {
        let (su, sv) = &slices[rho];
        let ((su, d_su), (sv, d_sv)) = (integral(su), integral(sv));
        let mut class = Rat::zero();
        let mut du = vec![BigInt::zero(); n];
        let mut dv = vec![BigInt::zero(); n];
        for ([u, x, _], (u_lift, x_lift)) in charts.iter().zip(&lifted) {
            let (u_su, x_sv, u_sv, x_su) = (
                integer_dot(&u.0, &su),
                integer_dot(&x.0, &sv),
                integer_dot(&u.0, &sv),
                integer_dot(&x.0, &su),
            );
            class += Rat::new(&u_su * &x_sv - &u_sv * &x_su, &u.1 * &x.1 * &d_su * &d_sv);
            if !(x_sv.is_zero() && u_sv.is_zero()) {
                for (entry, (ui, xi)) in du.iter_mut().zip(u_lift.iter().zip(x_lift)) {
                    *entry += &x_sv * ui - &u_sv * xi;
                }
            }
            if !(u_su.is_zero() && x_su.is_zero()) {
                for (entry, (ui, xi)) in dv.iter_mut().zip(u_lift.iter().zip(x_lift)) {
                    *entry += &u_su * xi - &x_su * ui;
                }
            }
        }
        let signed = |value: BigInt| if sheets[rho] { value } else { -value };
        Ok((
            class,
            (
                du.into_iter()
                    .map(|value| Rat::new(signed(value), &common * &d_sv))
                    .collect::<Vec<Rat>>(),
                dv.into_iter()
                    .map(|value| Rat::new(signed(value), &common * &d_su))
                    .collect::<Vec<Rat>>(),
            ),
        ))
    })?;
    let mut classes = vec![Rat::zero(); n];
    let mut slice_gradient = Vec::with_capacity(slices.len());
    for (rho, (class, gradient)) in per_slice.into_iter().enumerate() {
        classes[rho] += class;
        slice_gradient.push(gradient);
    }
    let mut energy = Rat::zero();
    let mut contrast_samples = Vec::new();
    // The covector one tick carries at the element's drive, its adjoint `u_t`: the element's
    // families' covector scale, as the contrast port's samples carry it.
    let mut covector = Rat::zero();
    for tick in ticks {
        if diamond.element_window(g, tick.tick) {
            energy += dot(&tick.midpoint, &tick.midpoint);
            for value in &tick.adjoint {
                if value.abs() > covector {
                    covector = value.abs();
                }
            }
            contrast_samples.push(Sample {
                weight: one.clone(),
                feature: tick.contrast.clone(),
                covector: negated(&tick.adjoint),
                masses: None,
            });
        }
    }
    // K = −f fᵀ + …: ∂ℓ/∂f = −(K̄ + K̄ᵀ) f.
    let passive_gradient = element_gradient.symmetric_times(passive, true)?;
    let window = ticks
        .iter()
        .any(|tick| diamond.element_window(g, tick.tick));
    let (mut contrast, mut factors) = (None, Vec::new());
    if retained(Locus::Element(g)) && window {
        contrast = Some(LinearStep {
            locus: LinearLocus::Contrast(g),
            samples: contrast_samples,
        });
        factors.push(FactorStep {
            gradient: FactorGradient::Passive {
                ring: g,
                gradient: matrix_of(
                    passive_gradient.iter().map(|row| negated(row)).collect(),
                    passive.columns(),
                )?,
            },
            energy: energy.clone(),
            covector: covector.clone(),
        });
        factors.push(FactorStep {
            gradient: FactorGradient::Slices {
                ring: g,
                gradient: slice_gradient
                    .iter()
                    .map(|(du, dv)| (negated(du), negated(dv)))
                    .collect(),
            },
            energy: energy.clone(),
            covector: covector.clone(),
        });
    }
    Ok(RingPart {
        contrast,
        factors,
        covector,
        pullback: RingPullback {
            ring: g,
            passive: matrix_of(passive_gradient, passive.columns())?,
            contrast: matrix_of(contrast_gradient, n)?,
            slices: slice_gradient,
            classes: classes.clone(),
            standing: Vec::new(),
            source: None,
            pair: Vec::new(),
            moment: None,
        },
        classes,
        energy,
        #[cfg(test)]
        parity: None,
    })
}

/// [definition; agent-inferred, October 12; the ring columns record §5h] **Ring `g`'s gains read from the
/// reverse resonator ticks**: per declared gain `Σ_(t∈W) ⟨r̄_t, φ_k(t)⟩` and `Σ_(t∈W)|φ_k(t)|²`, the
/// covector `max_(t∈W)|r̄_t|_∞`, and whether a window tick reached the ring; `None` for an unloaded ring.
pub(crate) fn reverse_gains(
    constitution: &Constitution,
    back: &WordReturn,
    diamond: &Diamond,
    h: &Rat,
    g: usize,
) -> Result<Option<crate::hnn::word::variation::ring::GainReturn>, HnnError> {
    let ticks = back.resonators.get(g).map_or(&[][..], Vec::as_slice);
    let Some(material) = constitution.ring_resonator(g) else {
        if !ticks.is_empty() {
            return Err(HnnError::Resonator {
                ring: g,
                what: "the return has a resonator tick without a declared material",
            });
        }
        return Ok(None);
    };
    let mut gradients = vec![Rat::zero(); material.gain_count()];
    let mut energies = vec![Rat::zero(); material.gain_count()];
    let mut reached = false;
    // The covector one tick carries at the resolvent's right-hand side, its solved `r̄`.
    let mut covector = Rat::zero();
    for tick in ticks {
        if !diamond.element_window(g, tick.tick) {
            continue;
        }
        reached = true;
        for value in &tick.solved {
            if value.abs() > covector {
                covector = value.abs();
            }
        }
        let features =
            material.gain_features(tick.phase, h, &tick.displacement, &tick.velocity, &tick.rate)?;
        for ((gradient, energy), feature) in gradients.iter_mut().zip(&mut energies).zip(&features) {
            *gradient += dot(&tick.solved, feature);
            *energy += dot(feature, feature);
        }
    }
    Ok(Some(crate::hnn::word::variation::ring::GainReturn {
        gradients,
        energies,
        covector,
        reached,
    }))
}

/// Whether a return was built forward (a recorded Word's, [`crate::hnn::port`]'s recorded return), so
/// that no reverse reading of its Word exists for a test oracle to compare.
#[cfg(test)]
fn forward_built(back: &WordReturn) -> bool {
    back.rings.as_ref().is_some_and(|returns| returns.excluded.is_some())
}

/// Test builds compare the population's opening covector, transit ticks and conductance covectors with
/// the reverse reading of the same Word where one exists (record §5m): at every transit tick both
/// read, the executed point is equal, and `r̂_t − r̄_t` is the split's residual (zero on an exact Word).
/// The readings are kept for the chain tests ([`ring_parity::contacts`]).
#[cfg(test)]
fn contact_parity(back: &WordReturn) -> Result<(), HnnError> {
    let Some(returns) = back.rings.as_ref() else {
        return Ok(());
    };
    if forward_built(back) {
        return Ok(());
    }
    let mut residual = 0usize;
    let mut compared = 0usize;
    for (reverse, forward) in back.transits.iter().zip(&returns.transits) {
        for tick in forward {
            let Some(other) = reverse.iter().find(|r| r.tick == tick.tick) else {
                if tick.solved.iter().any(|x| !x.is_zero()) {
                    return Err(HnnError::Unadmitted {
                        reason: "(test oracle) a forward transit covector the reverse reading does not read is zero",
                    });
                }
                continue;
            };
            if (&other.displacement, &other.rate, &other.midpoint)
                != (&tick.displacement, &tick.rate, &tick.midpoint)
            {
                return Err(HnnError::Unadmitted {
                    reason: "(test oracle) a forward transit tick reads the reverse reading's executed point",
                });
            }
            compared += 1;
            if other.solved != tick.solved {
                residual += 1;
            }
        }
    }
    ring_parity::contacts(ring_parity::ContactParity {
        compared,
        residual,
        conductance: [back.conductance.clone(), returns.conductance.clone()],
        opening: [back.opening.clone(), returns.opening.clone()],
    });
    Ok(())
}

/// Test builds compare a forward gain return with the reverse reading of the same Word where one
/// exists: `reverse_k − forward_k = Σ_t ⟨r̂_t − r̄_t, φ_k(t)⟩` exactly, `r̂_t` the reverse reading's
/// covector (split on a lattice Word) and `r̄_t` the sweep's (zero off the window); on an exact Word the
/// two are equal. The window energies and reach are equal on both.
#[cfg(test)]
fn gain_parity(
    constitution: &Constitution,
    back: &WordReturn,
    diamond: &Diamond,
    h: &Rat,
    g: usize,
    forward: &crate::hnn::word::variation::ring::GainReturn,
) -> Result<(), HnnError> {
    if forward_built(back) || back.resonators.get(g).is_none_or(Vec::is_empty) {
        return Ok(());
    }
    let reverse = reverse_gains(constitution, back, diamond, h, g)?.ok_or(HnnError::Unadmitted {
        reason: "(test oracle) a forward gain return has a declared resonator",
    })?;
    let returns = back.rings.as_ref().ok_or(HnnError::Unadmitted {
        reason: "(test oracle) a forward gain return has its ring returns",
    })?;
    let swept: std::collections::BTreeMap<usize, &Vec<Rat>> =
        returns.resonator_covectors[g].iter().map(|(t, r)| (*t, r)).collect();
    let material = constitution.ring_resonator(g).expect("checked above");
    let mut explained = vec![Rat::zero(); reverse.gradients.len()];
    for tick in &back.resonators[g] {
        let zero = vec![Rat::zero(); tick.solved.len()];
        let r = swept.get(&tick.tick).copied().unwrap_or(&zero);
        let difference = crate::ratio::linear::vector::sub(&tick.solved, r);
        let features =
            material.gain_features(tick.phase, h, &tick.displacement, &tick.velocity, &tick.rate)?;
        for (sum, feature) in explained.iter_mut().zip(&features) {
            *sum += dot(&difference, feature);
        }
    }
    let identity = reverse
        .gradients
        .iter()
        .zip(&forward.gradients)
        .zip(&explained)
        .all(|((r, f), e)| r - f == *e);
    if !identity || reverse.energies != forward.energies || reverse.reached != forward.reached {
        return Err(HnnError::Unadmitted {
            reason: "(test oracle) a forward gain return differs from the reverse reading by exactly its covectors' residual pairing",
        });
    }
    ring_parity::gains(g, reverse.covector, forward.covector.clone(), explained.iter().filter(|e| !e.is_zero()).count());
    Ok(())
}

/// Test builds' readings of a recorded comparison's successor re-reads: per re-read, the constitution's
/// commit, the recorded passage's faces and the ordinary (zero-drive) read's faces beside them.
#[cfg(test)]
pub(crate) mod recorded_reread {
    use crate::hnn::ratio::Faces;
    use std::cell::RefCell;

    thread_local! {
        static READS: RefCell<Vec<(u64, Faces, Faces)>> = const { RefCell::new(Vec::new()) };
    }

    pub(crate) fn record(commit: u64, recorded: Faces, ordinary: Faces) {
        READS.with(|r| r.borrow_mut().push((commit, recorded, ordinary)));
    }

    /// The re-reads since the last take, taken.
    pub(crate) fn take() -> Vec<(u64, Faces, Faces)> {
        READS.with(|r| std::mem::take(&mut *r.borrow_mut()))
    }
}

/// The test oracle's readings of the forward ring returns: per composed ring, the reverse reading's
/// covector scale and the forward ceiling, in composition order on this thread. Tests only.
#[cfg(test)]
pub(crate) mod ring_parity {
    use crate::ratio::Rat;
    use std::cell::RefCell;

    thread_local! {
        static READINGS: RefCell<Vec<(usize, Rat, Rat, usize)>> = const { RefCell::new(Vec::new()) };
        static WORK: RefCell<Vec<crate::hnn::word::variation::ring::RingReading>> =
            const { RefCell::new(Vec::new()) };
        static GAINS: RefCell<Vec<(usize, Rat, Rat, usize)>> = const { RefCell::new(Vec::new()) };
        static CONTACTS: RefCell<Vec<ContactParity>> = const { RefCell::new(Vec::new()) };
    }

    /// A return's contact and opening parity: the transit ticks both readings read, those whose covectors
    /// differ (the split's residual), and the reverse and forward conductance and opening covectors.
    #[derive(Clone, Debug)]
    pub(crate) struct ContactParity {
        pub(crate) compared: usize,
        pub(crate) residual: usize,
        pub(crate) conductance: [Vec<Rat>; 2],
        pub(crate) opening: [Vec<Vec<Rat>>; 2],
    }

    pub(crate) fn contacts(parity: ContactParity) {
        CONTACTS.with(|r| r.borrow_mut().push(parity));
    }

    /// The contact parities since the last take, taken.
    pub(crate) fn take_contacts() -> Vec<ContactParity> {
        CONTACTS.with(|r| std::mem::take(&mut *r.borrow_mut()))
    }

    pub(crate) fn read(reading: crate::hnn::word::variation::ring::RingReading) {
        WORK.with(|r| r.borrow_mut().push(reading));
    }

    /// The population readings since the last take, taken.
    pub(crate) fn work() -> Vec<crate::hnn::word::variation::ring::RingReading> {
        WORK.with(|r| std::mem::take(&mut *r.borrow_mut()))
    }

    pub(crate) fn record(ring: usize, reverse: Rat, forward: Rat, explained: usize) {
        READINGS.with(|r| r.borrow_mut().push((ring, reverse, forward, explained)));
    }

    /// A gain parity: the ring, the reverse and forward covector scales, and the gains the residual moved.
    pub(crate) fn gains(ring: usize, reverse: Rat, forward: Rat, explained: usize) {
        GAINS.with(|r| r.borrow_mut().push((ring, reverse, forward, explained)));
    }

    /// The gain parities since the last take, taken.
    pub(crate) fn take_gains() -> Vec<(usize, Rat, Rat, usize)> {
        GAINS.with(|r| std::mem::take(&mut *r.borrow_mut()))
    }

    /// The readings since the last take, taken.
    pub(crate) fn take() -> Vec<(usize, Rat, Rat, usize)> {
        READINGS.with(|r| std::mem::take(&mut *r.borrow_mut()))
    }
}

/// [definition; agent-inferred, October 12; the ring columns record §5] **Ring `g`'s part from its
/// forward return** (a ring population rode the producing Word): the passive, slice and sheet entries
/// are `A(U)ᵀg`, the energy the live window sum, the covector the per-return scale
/// `max_(t∈W)|u_t|_∞` read from the adjoint-only sweep, and the contrast port's samples
/// `(c_t, −u_t)` at the window ticks, the features read live and the covectors exact. It reads no
/// element tick of the reverse return.
// The reverse return and the diamond are read only by the test oracle: the forward ring part reads no
// element tick.
#[cfg_attr(not(test), allow(unused_variables))]
fn compose_ring_forward(
    field: &Field,
    constitution: &Constitution,
    back: &WordReturn,
    diamond: &Diamond,
    retained: &(impl Fn(Locus) -> bool + Sync),
    g: usize,
    forward: &crate::hnn::word::variation::ring::RingReturn,
) -> Result<RingPart, HnnError> {
    let n = field.ring(g).width();
    let passive = constitution.passive_factor(g);
    let slices = constitution.slices(g);
    if forward.passive.rows() != passive.rows()
        || forward.passive.columns() != passive.columns()
        || forward.contrast.rows() != n
        || forward.slices.len() != slices.len()
        || forward.classes.len() != slices.len()
    {
        return Err(HnnError::Shape {
            what: "a ring's forward return against its producing element material",
            expected: n,
            found: forward.passive.rows(),
        });
    }
    // Test builds read the reverse composition of the same Word beside it and check the residual
    // identity on every raw coordinate `d` (the ring columns record §5c): every reverse entry is
    // `Σ_t ⟨û_t, forcing_t(d)⟩` with `û_t` the reverse reading's element adjoint (split on a lattice
    // Word), and every forward entry the same with the exact `u_t` (zero off the window ticks before
    // the last station, by causality), so `reverse(d) − forward(d) = Σ_t ⟨û_t − u_t, forcing_t(d)⟩`
    // exactly. On an exact Word `û_t = u_t` and the two are equal. The window energies are equal on
    // both.
    #[cfg(test)]
    let mut parity = None;
    // A forward-built return (a recorded Word's) has no reverse reading to compare.
    #[cfg(test)]
    if !forward_built(back) {
        use crate::hnn::word::variation::ring::{RingCoordinate, RingFactors, element_forcing, entry_of};
        let mut reverse_back = back.clone();
        reverse_back.rings = None;
        let reverse = compose_ring(field, constitution, &reverse_back, diamond, retained, g)?;
        let returns = back.rings.as_ref().ok_or(HnnError::Unadmitted {
            reason: "(test oracle) a forward ring part has its returns",
        })?;
        let exact: std::collections::BTreeMap<usize, &Vec<Rat>> = returns.element_covectors[g]
            .iter()
            .map(|(t, u)| (*t, u))
            .collect();
        let factors = RingFactors::of(constitution, g);
        let sheets = sheet_classes(field, constitution, g)?;
        let zero = vec![Rat::zero(); n];
        let mut explained_nonzero = 0usize;
        // The gains are the resonator's return, checked by `gain_parity`.
        for d in RingCoordinate::of_factors(&factors, g)
            .into_iter()
            .filter(|d| d.family != crate::hnn::word::variation::ring::RingFamily::Gain)
        {
            let reverse_entry = entry_of(
                &reverse.pullback.passive,
                &reverse.pullback.contrast,
                &reverse.pullback.slices,
                &reverse.classes,
                &d,
            )?;
            let forward_entry = entry_of(
                &forward.passive,
                &forward.contrast,
                &forward.slices,
                &forward.classes,
                &d,
            )?;
            let mut explained = Rat::zero();
            for tick in &back.elements[g] {
                let u = exact.get(&tick.tick).copied().unwrap_or(&zero);
                let forcing = element_forcing(&factors, &sheets, &d, &tick.midpoint, &tick.contrast)?;
                explained += dot(&crate::ratio::linear::vector::sub(&tick.adjoint, u), &forcing);
            }
            if !explained.is_zero() {
                explained_nonzero += 1;
            }
            if reverse_entry - forward_entry != explained {
                return Err(HnnError::Unadmitted {
                    reason: "(test oracle) a forward ring entry differs from the reverse reading by exactly its element adjoints' residual pairing",
                });
            }
        }
        if reverse.energy != forward.energy {
            return Err(HnnError::Unadmitted {
                reason: "(test oracle) a forward ring part's window energy equals the reverse reading's",
            });
        }
        // The contrast samples: one per window tick, the same feature as the reverse sample's, and the
        // covector `−u_t` against the reverse's `−û_t`.
        let reverse_samples = reverse.contrast.as_ref().map_or(&[][..], |step| &step.samples[..]);
        let forward_window: Vec<&crate::hnn::port::ElementTick> = back.elements[g]
            .iter()
            .filter(|tick| diamond.element_window(g, tick.tick))
            .collect();
        let same_samples = forward.contrast_samples.len() == forward_window.len()
            && forward.contrast_samples.iter().zip(&forward_window).all(|(sample, tick)| {
                let u = exact.get(&tick.tick).copied().unwrap_or(&zero);
                sample.feature == tick.contrast && sample.covector == negated(u)
            })
            && (reverse_samples.is_empty()
                || reverse_samples.iter().zip(&forward.contrast_samples).all(|(r, f)| {
                    r.feature == f.feature && r.weight == f.weight
                }));
        if !same_samples {
            return Err(HnnError::Unadmitted {
                reason: "(test oracle) the forward contrast samples are the window ticks' features with their exact covectors",
            });
        }
        parity = Some((reverse.covector.clone(), forward.covector.clone(), explained_nonzero));
    }
    // The window is the forward return's own: its contrast samples are one per element-window tick.
    let window = !forward.contrast_samples.is_empty();
    let (mut contrast, mut factors) = (None, Vec::new());
    if retained(Locus::Element(g)) && window {
        contrast = Some(LinearStep {
            locus: LinearLocus::Contrast(g),
            samples: forward.contrast_samples.clone(),
        });
        let descent = (0..forward.passive.rows())
            .map(|i| {
                (0..forward.passive.columns())
                    .map(|j| Ok(-forward.passive.get(i, j)?.clone()))
                    .collect::<Result<Vec<Rat>, HnnError>>()
            })
            .collect::<Result<Vec<_>, HnnError>>()?;
        factors.push(FactorStep {
            gradient: FactorGradient::Passive {
                ring: g,
                gradient: matrix_of(descent, passive.columns())?,
            },
            energy: forward.energy.clone(),
            covector: forward.covector.clone(),
        });
        factors.push(FactorStep {
            gradient: FactorGradient::Slices {
                ring: g,
                gradient: forward
                    .slices
                    .iter()
                    .map(|(du, dv)| (negated(du), negated(dv)))
                    .collect(),
            },
            energy: forward.energy.clone(),
            covector: forward.covector.clone(),
        });
    }
    Ok(RingPart {
        contrast,
        factors,
        covector: forward.covector.clone(),
        pullback: RingPullback {
            ring: g,
            passive: forward.passive.clone(),
            contrast: forward.contrast.clone(),
            slices: forward.slices.clone(),
            classes: forward.classes.clone(),
            standing: Vec::new(),
            source: None,
            pair: Vec::new(),
            moment: None,
        },
        classes: forward.classes.clone(),
        energy: forward.energy.clone(),
        #[cfg(test)]
        parity,
    })
}

/// **Contact `a`'s part of the composition** (see [`compose`]): its ticks' vectors read once in the
/// integral chart, the three forms' pulls `C̄ = Σ 2 r̄ (w − ω)ᵀ`, `K̄ = −h Σ r̄ (u + ½hω)ᵀ`,
/// `D̄ = −h Σ r̄ ωᵀ` (the three together), its factor steps (when retained) and its pullback.
#[allow(clippy::too_many_arguments)]
pub(crate) fn compose_contact(
    field: &Field,
    constitution: &Constitution,
    back: &WordReturn,
    diamond: &Diamond,
    retained: &(impl Fn(Locus) -> bool + Sync),
    anchor: &[BigInt],
    h: &Rat,
    a: usize,
) -> Result<(Vec<FactorStep>, ContactPullback), HnnError> {
    use crate::ratio::linear::vector::{Chart, IntegralMatrix, integral};
    let contact = field.contact(a);
    let k = contact.width();
    let (two, minus_h, half_h) = (integer(2), -h.clone(), h / integer(2));
    // Each tick's r̄, slip w − ω, strain u + ½hω and ω, read once in the integral chart, the ticks
    // together; the window's energies are summed afterwards in tick order.
    let ticks = &back.transits[a];
    let read = indexed(ticks.len(), |t| {
        let tick = &ticks[t];
        let (r, u, w, omega) = (&tick.solved, &tick.displacement, &tick.rate, &tick.midpoint);
        let slip: Vec<Rat> = w.iter().zip(omega).map(|(w, o)| w - o).collect();
        let strain = add(u, &scale(&half_h, omega));
        // The window's energies, and the covector the tick carries at the transit's right-hand
        // side, its solved `r̄` (the channel's families' covector scale).
        let energies = diamond.channel_window(field, a, tick.tick).then(|| {
            (
                [dot(&slip, &slip), dot(&strain, &strain), dot(omega, omega)],
                r.iter().map(Signed::abs).max().unwrap_or_else(Rat::zero),
            )
        });
        Ok((
            [
                integral(r),
                integral(&slip),
                integral(&strain),
                integral(omega),
            ],
            energies,
        ))
    })?;
    let mut energies = [Rat::zero(), Rat::zero(), Rat::zero()];
    let mut covector = Rat::zero();
    let mut window = false;
    let mut charts: Vec<[Chart; 4]> = Vec::with_capacity(read.len());
    for (chart, terms) in read {
        if let Some((terms, widest)) = terms {
            window = true;
            for (energy, term) in energies.iter_mut().zip(terms) {
                *energy += term;
            }
            if widest > covector {
                covector = widest;
            }
        }
        charts.push(chart);
    }
    // C̄ = Σ 2 r̄ (w − ω)ᵀ,  K̄ = −h Σ r̄ (u + ½hω)ᵀ,  D̄ = −h Σ r̄ ωᵀ, each pulled onto its factor.
    let forms = [
        constitution.contact_storage(a),
        constitution.contact_stiffness(a),
        constitution.contact_dissipation(a),
    ];
    let pulled = indexed(3, |index| {
        let weight = if index == 0 { &two } else { &minus_h };
        Ok(IntegralMatrix::outer_sum(
            k,
            k,
            charts
                .iter()
                .map(|chart| (weight, &chart[0], &chart[index + 1])),
        )
        .symmetric_times(forms[index], false)?)
    })?;
    let mut steps = Vec::new();
    if retained(Locus::Channel(a)) && window {
        let descent = |index: usize| {
            matrix_of(
                pulled[index].iter().map(|row| negated(row)).collect(),
                forms[index].columns(),
            )
        };
        steps.push(FactorStep {
            gradient: FactorGradient::Storage {
                contact: a,
                gradient: descent(0)?,
            },
            energy: energies[0].clone(),
            covector: covector.clone(),
        });
        steps.push(FactorStep {
            gradient: FactorGradient::Stiffness {
                contact: a,
                gradient: descent(1)?,
            },
            energy: energies[1].clone(),
            covector: covector.clone(),
        });
        steps.push(FactorStep {
            gradient: FactorGradient::Dissipation {
                contact: a,
                gradient: descent(2)?,
            },
            energy: energies[2].clone(),
            covector,
        });
    }
    // λ_Q: G_a = 2^(−β Q / 2) Y_a, so ∂ℓ/∂Q = −(β/2) G_a λ_G in units of ln 2.
    let exponent = contact_exponent(field, a, anchor)?;
    let conductance = power_of_two(&exponent.carry)? * contact.admittance();
    let quadrance = -(contact.exponent() / integer(2)) * &conductance * &back.conductance[a];
    let feature = FeatureCovector {
        delta: RatVec3::zero(),
        quadrance,
        gradient: [Rat::zero(), Rat::zero()],
    };
    let key = contact.pair(field, anchor).feature_pullback(&feature)?;
    let [storage, stiffness, dissipation]: [Vec<Vec<Rat>>; 3] =
        pulled.try_into().expect("three forms were pulled");
    Ok((
        steps,
        ContactPullback {
            contact: a,
            feature,
            conductance: back.conductance[a].clone(),
            storage: matrix_of(storage, forms[0].columns())?,
            stiffness: matrix_of(stiffness, forms[1].columns())?,
            dissipation: matrix_of(dissipation, forms[2].columns())?,
            key,
        },
    ))
}

/// [definition; agent-inferred, October 10; the held-carry record §7l] **The opening's crossing
/// joined to contact `a`'s storage step** ([`crate::hnn::port::opening_crossings`]): its term
/// `2 r̄ w_aᵀ` pulled onto the storage factor as the ticks' are in [`compose_contact`], the step's
/// energy raised by the opening columns' power and its covector ceiling by the opening dual's bound
/// (the reached-contact metric). A contact whose storage family the return did not reach is left.
pub(crate) fn join_crossing(
    constitution: &Constitution,
    crossing: &crate::hnn::port::OpeningCrossing,
    steps: &mut [FactorStep],
) -> Result<(), HnnError> {
    use crate::ratio::linear::vector::{IntegralMatrix, integral};
    let a = crossing.contact;
    let Some(step) = steps.iter_mut().find(|step| {
        matches!(&step.gradient, FactorGradient::Storage { contact, .. } if *contact == a)
    }) else {
        return Ok(());
    };
    let factor = constitution.contact_storage(a);
    let k = crossing.rate.len();
    let two = integer(2);
    let (solved, rate) = (integral(&crossing.solved), integral(&crossing.rate));
    let pulled = IntegralMatrix::outer_sum(k, k, [(&two, &solved, &rate)])
        .symmetric_times(factor, true)?;
    let FactorGradient::Storage { gradient, .. } = &mut step.gradient else {
        unreachable!("the step was found as a storage step");
    };
    let mut joined = Vec::with_capacity(gradient.rows());
    for (i, row) in pulled.iter().enumerate() {
        let mut out = Vec::with_capacity(row.len());
        for (j, term) in row.iter().enumerate() {
            out.push(gradient.get(i, j)? + term);
        }
        joined.push(out);
    }
    *gradient = matrix_of(joined, factor.columns())?;
    step.energy += &crossing.column_power;
    step.covector += &crossing.dual_bound;
    Ok(())
}

/// The sheet classes `σ_ρ = sign(Δ_r[ρ])` (`sign 0 = +1`) of ring `g`'s standing contrast
/// ([`Field::standing_contrast`]).
fn sheet_classes(
    field: &Field,
    constitution: &impl ConstitutionRead,
    g: usize,
) -> Result<Vec<bool>, HnnError> {
    Ok(field
        .standing_contrast(constitution, g)?
        .iter()
        .map(|x| *x >= Rat::zero())
        .collect())
}

// -------------------------------------------------------------------------------------------
// the exposure

/// [definition] **A cut**: the stream's encoded cells in order (THE_MACHINE guard 9: a stream enters
/// only as `hnn::encoding::Encoded`, never as exterior codes), and its pinned held-out positions.
/// Every cell is compared and then deposited (prequential scoring): "held out" means only that no design
/// choice (depth, precision, step, grain) was made on those cells, and that no crib reads them.
#[derive(Clone, Debug, PartialEq)]
pub struct Cut {
    pub cells: Encoded,
    pub held_out: Vec<Range<usize>>,
}

impl Cut {
    /// Whether the cell at `position` is held out.
    pub fn held_out(&self, position: usize) -> bool {
        self.held_out.iter().any(|range| range.contains(&position))
    }

    /// **The crib that closed an aeon at cell `at`**: at most `window` cells before `at`, none
    /// before the aeon's opening `start`, and none at or before a held-out cell, so the crib holds
    /// only cells already read and never a held-out one (review D1).
    pub fn closing_crib(&self, start: usize, at: usize, window: usize) -> Range<usize> {
        let mut from = at.saturating_sub(window).max(start);
        for range in &self.held_out {
            if range.start < at && range.end > from {
                from = from.max(range.end.min(at));
            }
        }
        from..at
    }
}

/// [definition] **Bits on a population of targets**: the model's code length on its scored face,
/// the receiver's population over the tree's face and the combined face (ruling A, THE_REBUILD U1);
/// the landmark tree's executed face alone (`tree`, the landmark tree: the receiving parametron's
/// tree at each cell's causal address and at the standing after every earlier cell, with no wave:
/// the face `q_T` the population weighs); the same tree's face at the grain (`tree_grain`: its
/// grain logits alone, the face the combined read opens at when the wave reads zero); the combined
/// face alone (the tree's grain logits plus the wave, whose covector the wave learns from). So
/// `combined − tree` (`L_C − L_T`) is the wave's contribution against the tree's executed face, the
/// population's log-odds of the tree over the combined face (it includes the grain's rounding,
/// `tree_grain − tree`, which the combined face inherits), and `model − tree` (`L_model − L_T`) is
/// what the population keeps of it: over the whole passage (both populations) `L_model` lies
/// between `min(L_T, L_C)` and one bit above it (Lean
/// `Compression/Landmark/Context/Tree.sequential_mixture_bounds`, the two-family population at
/// ½/½); and the online
/// baselines' (uniform;
/// order-0 and order-1 with the Krichevsky–Trofimov prior; PPM of order
/// [`PPM_ORDER`](crate::compression::landmark::context::baseline::PPM_ORDER) with escape
/// rule C), each an enclosure, over `cells` targets. xz and zstd, with their description cost, are
/// exterior codecs: the crate runs no process, so they are owed to the application, computed there
/// on the same cut and joined to this report.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Bits {
    pub model: ExactInterval,
    pub tree: ExactInterval,
    pub tree_grain: ExactInterval,
    pub combined: ExactInterval,
    pub uniform: ExactInterval,
    pub order_zero: ExactInterval,
    pub order_one: ExactInterval,
    pub ppm: ExactInterval,
    pub cells: u64,
}

impl Bits {
    fn empty() -> Self {
        let zero = ExactInterval::point(Rat::zero());
        Self {
            model: zero.clone(),
            tree: zero.clone(),
            tree_grain: zero.clone(),
            combined: zero.clone(),
            uniform: zero.clone(),
            order_zero: zero.clone(),
            order_one: zero.clone(),
            ppm: zero,
            cells: 0,
        }
    }
}

/// [definition] **One key location of the exposure**: the cell it ran at, and per ring the fibre's
/// size, orbits, failing loop and fallback, with each ring's re-keying jump.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KeyReport {
    pub cell: u64,
    pub detail: ReceiptDetail,
}

/// [definition] **The state against the source, in bits**: the lift point, the open moment, the
/// constitution, and the whole resident with and without the collapse
/// ([`Resident::state_bits_without_collapse`]: equal on a field inside one diamond, review D6); the
/// moment's dense bits and its source-state capacity (the checked reading on its admitted clock,
/// with the retained leaky coordinates where carried: [`SourceCapacity`]) against the source's
/// `n ⌈log₂|A|⌉`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StateReport {
    pub lift_bits: u64,
    pub moment_bits: u64,
    pub moment_capacity: SourceCapacity,
    pub constitution_bits: u64,
    pub resident_bits: u64,
    pub resident_bits_without_collapse: u64,
    pub source_bits: u64,
}

/// [definition] **One point of the constitution's curve** (design (f) item 4): the commit reached,
/// the constitution's exact bits by carrier (lattice entries, carried remainders, solved charts),
/// what the deposit that reached it released (its residuals' exact bits) and stepped (the entries
/// whose lattice coordinate moved), and each contact's site reading at the commit (campaign 2's
/// contact-kind census, `hnn::contact::site_readings`, certified from the factors in one prime
/// chart and read exactly otherwise: the kinds a register refreshed after the next ingest reads),
/// the deposit's certified steps (each stepped family at its locus with its exponent `k`, the step `2^k`)
/// and its certified storage growth `ε_k`. The mount's point releases and steps nothing.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CurvePoint {
    pub commit: u64,
    pub bits: CarrierBits,
    pub released_bits: u64,
    pub stepped: u64,
    pub contacts: Vec<SiteReading>,
    pub steps: Vec<(Locus, Family, i64)>,
    /// The deposit's rounding refusals ([`DepositReading::vanished`]): the certified families that
    /// moved no lattice coordinate.
    pub vanished: Vec<(Locus, Family)>,
    pub storage_growth: Rat,
    /// [definition; agent-inferred, October 11] The forgetting the budget took in this
    /// commit ([`crate::hnn::constitution::Forgetting`]): empty where the deposit fit `B_Θ`
    /// as it stood.
    pub forgotten: Vec<crate::hnn::constitution::Forgetting>,
}

/// [definition] **The exposure's readout** (design (f)): bits on the training and held-out targets
/// against the baselines, the key reports, each aeon boundary (its length, collapse, readings,
/// first law and the face against the literal), the constitution's bits per deposit by carrier with
/// each deposit's released and stepped entries, the receiving windows whose source-to-receiver path
/// was open at their cut against all windows read (the refine receipt's located cause, review C2),
/// the peak bits of the change inside any word, the deposits the budget refused, the deadline, the description bits
/// (`Field::describe` plus the constitution's self-delimiting campaign-2 material declaration; the
/// field code includes its step rule, budget and pending capacity), the final resonator gains,
/// the located keys' bits (`⌈log₂ d_g⌉` per published key: the model pays for what
/// learning located) and `Kt = |describe| + key bits + L_target|model + ⌈log₂ work⌉` against the
/// literal over the cells read, the work counted and the state against the source. The run is
/// complete when it read the whole cut and deposited every compared window. Beside the readout, exterior, the host's
/// wall time by phase ([`WallTimes`]): it enters no law and no description, and it is the one field
/// two runs of one cut do not share.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Exposure {
    pub training: Bits,
    pub held_out: Bits,
    pub keys: Vec<KeyReport>,
    pub aeons: Vec<AeonBoundary>,
    /// The receiving face's course by aeon (ruling A): each aeon's model, tree and combined code
    /// lengths and the population's log-odds at its boundary, the run's last, open aeon at its end.
    pub course: Vec<AeonCourse>,
    pub constitution_curve: Vec<CurvePoint>,
    /// The receiving windows read: the closed epochs of the cut's cell clock at the receiver's
    /// section that the run compared (`hnn::receiving::ReceivingPhases::windows`).
    pub windows: u64,
    pub open_windows: u64,
    pub peak_word_bits: u64,
    /// [definition; agent-inferred, October 11] The deposits the budget refused past every
    /// forgetting ([`BudgetRefusal`]), in window order; each refused window's staged deposit is
    /// discarded and the next window deposits on its own.
    pub refused: Vec<BudgetRefusal>,
    /// The cell at which the run stopped at its deadline ([`Reference::with_deadline`]), if it did.
    pub deadline: Option<u64>,
    pub complete: bool,
    pub description_bits: u64,
    /// Final scalar gains of declared resonators, in ring order (a constitutive reading, not an
    /// event archive).
    pub resonator_gains: Vec<(usize, Vec<Rat>)>,
    /// The carried remainders of those gains, in ring order: what reached each family below its
    /// lattice's unit.
    pub resonator_remainders: Vec<(usize, Vec<Rat>)>,
    pub key_bits: u64,
    pub kt: ExactInterval,
    pub literal_bits: u64,
    pub work: ExactWork,
    pub state: StateReport,
    /// [definition; agent-inferred, U5] The program's own counters, disclosed as such: the
    /// compares and the deposits the loop made. They are not clocks of the Holarchy; the
    /// constitution's clock at a locus is its deposit clock (`Constitution::clock`), an epoch count.
    pub compares: u64,
    pub deposits: u64,
    /// The executed word's readout (the lattice word).
    pub word: WordReport,
    /// The receiver's population at the end of the run (ruling A, THE_REBUILD U1).
    pub population: Option<PopulationReport>,
    /// The host's wall time by phase (exterior).
    pub wall: WallTimes,
    /// The exposure's own readings' wall time (exterior): the word balances and the census.
    pub readout: ReadoutWall,
    /// [definition; agent-inferred, October 4] **The returned state**: the constitution the
    /// receiver's own chain retained at the run's end, every admitted locus as its last deposit
    /// left it. Its consumer is the next exposure, mounted on it ([`Reference::mount_with`]), and
    /// its commit and carrier bits are the curve's last point.
    pub retained: Constitution,
    /// [definition; agent-inferred, October 4] **The carried end**: the reception carry the run's
    /// last word left for the next reception to open on (record B §2.4); `None` at rest (`A = I`).
    /// It is resident motion, not constitution, and its consumer mounts it beside the retained
    /// constitution ([`Reference::mount_carried`]).
    pub carried: Option<ReceptionCarry>,
}

/// [definition] **The receiver's population at the end of a run** (ruling A, THE_REBUILD U1,
/// `receiver::population::PortPopulation` over the tree `T` and the combined face `C` at ½/½): its
/// code `−log₂(½ L_T + ½ L_C)` read once from the families' likelihoods (the telescope), each
/// family's code alone, their log-odds `log₂(L_T/L_C) = L_C − L_T`, the cells received and its
/// exact bits.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PopulationReport {
    pub code: ExactInterval,
    pub tree: Option<ExactInterval>,
    pub combined: Option<ExactInterval>,
    pub odds: Option<ExactInterval>,
    pub cells: u64,
    pub bits: u64,
}

impl PopulationReport {
    /// **The receiver's population's readings** (the struct's header).
    pub fn of(population: &PortPopulation) -> Result<Self, HnnError> {
        let refusal = crate::hnn::receiving::population_refusal;
        let tree = population
            .family_code(crate::hnn::receiving::TREE)
            .map_err(refusal)?;
        let combined = population
            .family_code(crate::hnn::receiving::COMBINED)
            .map_err(refusal)?;
        Ok(Self {
            code: population.code().map_err(refusal)?,
            odds: log_odds(tree.as_ref(), combined.as_ref())?,
            tree,
            combined,
            cells: population.cells(),
            bits: population.bits(),
        })
    }
}

/// **The log-odds of the tree over the combined face** `log₂(L_T/L_C) = L_C − L_T`, enclosed from
/// the families' codes; none while either is unbounded (a dead or undecided family).
fn log_odds(
    tree: Option<&ExactInterval>,
    combined: Option<&ExactInterval>,
) -> Result<Option<ExactInterval>, HnnError> {
    match (tree, combined) {
        (Some(tree), Some(combined)) => Ok(Some(ExactInterval::new(
            &combined.lower - &tree.upper,
            &combined.upper - &tree.lower,
        )?)),
        _ => Ok(None),
    }
}

/// [definition] **One aeon's leg of the receiving face's course** (ruling A): the cell at which it
/// closed (the joint clock's carry-out, or the run's end), the cells compared since the previous
/// boundary (every phase of the windows compared in it, a window counted in the aeon its compare
/// ran in), their code lengths under the model (the receiver's population), the tree's executed
/// face alone and the combined face alone, and the population's log-odds `log₂(L_T/L_C)` at the
/// boundary (`L_C − L_T` over every cell so far): whether the combined face stops losing as its
/// features stop growing.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AeonCourse {
    pub cell: u64,
    pub cells: u64,
    pub model: ExactInterval,
    pub tree: ExactInterval,
    pub combined: ExactInterval,
    pub odds: Option<ExactInterval>,
}

/// The sums of the aeon in progress.
struct Leg {
    cells: u64,
    model: ExactInterval,
    tree: ExactInterval,
    combined: ExactInterval,
}

impl Leg {
    fn open() -> Self {
        let zero = ExactInterval::point(Rat::zero());
        Self {
            cells: 0,
            model: zero.clone(),
            tree: zero.clone(),
            combined: zero,
        }
    }

    fn add(
        &mut self,
        model: &ExactInterval,
        tree: &ExactInterval,
        combined: &ExactInterval,
    ) -> Result<(), HnnError> {
        self.cells += 1;
        self.model = interval_sum(&self.model, model)?;
        self.tree = interval_sum(&self.tree, tree)?;
        self.combined = interval_sum(&self.combined, combined)?;
        Ok(())
    }

    /// Close the leg at a cell, with the population's log-odds read off the published
    /// constitution, and open the next.
    fn close(
        &mut self,
        cell: u64,
        constitution: &Constitution,
        ring: usize,
    ) -> Result<AeonCourse, HnnError> {
        let leg = std::mem::replace(self, Self::open());
        Ok(AeonCourse {
            cell,
            cells: leg.cells,
            model: leg.model,
            tree: leg.tree,
            combined: leg.combined,
            odds: match constitution.population(ring) {
                Some(population) => PopulationReport::of(population)?.odds,
                None => None,
            },
        })
    }
}

/// [definition] **The executed word's readout over an exposure** (the lattice word): the charts' tally
/// (reads, seeds, rounded Newton–Schulz steps, the largest certificate against the target), the
/// carried remainders the refines' words released at their ends (`forward`) and the compares'
/// returns released at their opens (`adjoint`), joined over the run; over every refine's full
/// ticks, how many balances were read, whether every one closed up to its residual within its
/// certified bound, and the largest residual in magnitude with the bound at that tick; and every
/// word's whole balance carried across its commit ([`WordBalances`], campaign 2).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WordReport {
    pub charts: ChartTally,
    pub forward: Remainders,
    pub adjoint: Remainders,
    pub balances: u64,
    pub closed: bool,
    pub largest_residual: Rat,
    pub residual_bound: Rat,
    pub words: WordBalances,
    pub chained: ChainedBalances,
}

/// [definition; agent-inferred, October 3; the reception carry §2.3] **Every reception's chained
/// balance over an exposure** ([`ChainedBalance`]): one per reception opened on a carried change,
/// how many were read, whether every one closed exactly, how many were dissipative with respect to
/// the declared supply (the law), how many held the stronger reading that the work between the
/// words is within the next word's loss (read, not asserted), how many lifts only emitted (§2.3a),
/// and the work, the reflected power, the opening splits, the loss and the excess summed, with the largest excess.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ChainedBalances {
    pub read: u64,
    pub closed: bool,
    pub dissipative: u64,
    pub within_loss: u64,
    pub lift_emits: u64,
    pub work: Rat,
    pub reflected: Rat,
    pub split: Rat,
    pub loss: Rat,
    pub excess: Rat,
    pub largest_excess: Rat,
}

impl ChainedBalances {
    fn record(&mut self, balance: &ChainedBalance) {
        self.read += 1;
        self.closed &= balance.closes();
        self.dissipative += u64::from(balance.dissipative());
        self.within_loss += u64::from(balance.within_loss());
        self.lift_emits += u64::from(balance.lift_emits());
        self.work += balance.work();
        self.reflected += &balance.reflected;
        self.split += &balance.split;
        self.loss += &balance.loss;
        let excess = balance.excess();
        if excess > self.largest_excess {
            self.largest_excess = excess.clone();
        }
        self.excess += excess;
    }
}

/// [definition] **Every word's balance over an exposure** (campaign 2, `hnn::word::WordBalance`,
/// formed from each refine's release on every realization of the port and carried across the commit
/// that follows it): the balances formed and carried across a commit, whether every one closed
/// (the combined identity with the deposition work and the interconnection's defect, and the
/// executed residual, the resonators' chart and split included, within its bound), the largest
/// executed residual in magnitude with its bound, the deposition work summed over the commits with
/// the largest in magnitude, and the interconnection's defect summed (the resonator's port work
/// plus the field's signed port term: zero by construction when loaded, since the field's term is
/// formed as the negative of the resonator's work, and the resonator's port work when unloaded;
/// the loaded evidence is the bounded executed residual).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct WordBalances {
    pub formed: u64,
    pub committed: u64,
    pub closed: bool,
    pub largest_residual: Rat,
    pub residual_bound: Rat,
    pub deposition: Rat,
    pub largest_deposition: Rat,
    pub interconnection: Rat,
}

impl WordBalances {
    fn record(&mut self, balance: &WordBalance) {
        self.closed &= balance.closes();
        self.formed += 1;
        let residual = balance.residual().abs();
        if self.formed == 1 || residual > self.largest_residual {
            self.largest_residual = residual;
            self.residual_bound = balance.bound.clone();
        }
        if let Some(commit) = &balance.commit {
            self.committed += 1;
            self.deposition += &commit.deposition;
            if commit.deposition.abs() > self.largest_deposition {
                self.largest_deposition = commit.deposition.abs();
            }
        }
        self.interconnection += &balance.interconnection;
    }
}

/// [definition] **The exposure's own readings' wall time** (exterior; no law reads it): the word
/// balances' power forms and commits, and the contact-kind census at every commit (the contact
/// site readings of the constitution curve).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ReadoutWall {
    pub balance: Duration,
    pub census: Duration,
}

/// **Code one cell in every baseline into `bits`, then count it** (the exposure's population sums).
fn code_baselines(baselines: &mut Baselines, bits: &mut Bits, code: usize) -> Result<(), HnnError> {
    let codes = baselines.code_cell(code)?;
    bits.uniform = interval_sum(&bits.uniform, &codes.uniform)?;
    bits.order_zero = interval_sum(&bits.order_zero, &codes.order_zero)?;
    bits.order_one = interval_sum(&bits.order_one, &codes.order_one)?;
    bits.ppm = interval_sum(&bits.ppm, &codes.ppm)?;
    bits.cells += 1;
    Ok(())
}

impl Reference {
    /// **Run campaign 1's exposure protocol on a cut** and read its measurement (module header):
    /// [`expose`] on this reference, at its declared budget, pending capacity and deadline.
    /// The admitted family is the field's declared receivers throughout. Refused unless the cut is
    /// exactly the field's declared population, which `Field::declare` checked against `n*`. Under a
    /// deadline ([`Reference::with_deadline`]) the reading stops after that many receiving windows.
    pub fn expose(&self, field: &Field, cut: &Cut) -> Result<Exposure, HnnError> {
        expose(self, &self.declared(), field, cut)
    }

    /// The declarations an exposure reads off this reference.
    pub fn declared(&self) -> Declared {
        Declared {
            budget: self.budget,
            pending_capacity: self.pending_capacity,
            deadline: self.deadline,
            refining: self.refining,
        }
    }

    /// [definition; agent-inferred, October 4; the reception carry §10] **Continue a resident's
    /// passage on a cut** ([`expose_continuing`]): the exposure from the epoch its moment's cells
    /// reach, with the resident it leaves.
    pub fn expose_continuing(
        &self,
        field: &Field,
        cut: &Cut,
        resident: Resident,
    ) -> Result<(Exposure, Resident), HnnError> {
        expose_continuing(self, &self.declared(), field, cut, resident)
    }

    /// Run the same prequential protocol from a caller-declared initial constitution.
    pub fn expose_with(
        &self,
        field: &Field,
        cut: &Cut,
        constitution: Constitution,
    ) -> Result<Exposure, HnnError> {
        let current = Current::at_rest(field);
        let resident = self.mount_with(field, &current, constitution)?;
        expose_from(self, &self.declared(), field, cut, resident)
    }
}

/// [measured-diagnostic; agent-inferred, October 2; the
/// [contact loop record](../../../../research/records/2026-10-02_THE_CONTACT_LOOP_THE_RETURN_REACHES_EVERY_CONTACT_AND_ITS_CHANGE_IS_RELEASED_BEFORE_THE_LATER_CUT.md)
/// §7] **One window's contact ablation** ([`contact_ablation`]): the contact families the window's
/// own return moved when its deposit is restricted to the contacts, the deposition work of that
/// contacts-only commit on the window's end change (`½⟨x, ΔΘ x⟩`, `PowerForm::deposition_work`),
/// and the next window's code read at the predecessor and at the contacts-only successor, each
/// after the window's own ingest.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ContactAblation {
    pub position: usize,
    /// The aeon the window lies in (0 the first).
    pub aeon: usize,
    pub moved: Vec<(Locus, Family)>,
    pub vanished: Vec<(Locus, Family)>,
    pub work: Rat,
    pub held: ExactInterval,
    pub contacts: ExactInterval,
    /// Whether the next window's word (the exposure's consumer, a fresh word at the next cut) ends
    /// with different contact states, reads different exact logits, and different grain faces, at
    /// the contacts-only successor.
    pub states_differ: bool,
    pub logits_differ: bool,
    pub faces_differ: bool,
    /// The continuing consumer (Astra's check): the window's own retained end change continued at
    /// the predecessor's and at the successor's operands with nothing injected, on the clock after
    /// the window's junction steps, read through the receiving phases: whether its anchors, its
    /// exact logits and its grain faces differ.
    pub continued_anchors_differ: bool,
    pub continued_logits_differ: bool,
    pub continued_faces_differ: bool,
    /// Whether the next window's grain cells differ above the fibre (some class's carry or phase
    /// class, what the code reads), fresh and continued; a face can differ in its fibres alone.
    pub cells_differ: bool,
    pub continued_cells_differ: bool,
    /// The largest change of the next window's exponents `v = carry + phase/L + fibre` (bits of
    /// log-mass, before normalization) over its phases and classes, fresh and continued: the
    /// contacts' change in the receiver's own units.
    pub exponent_shift: Rat,
    pub continued_exponent_shift: Rat,
    /// The contacts-only commit's largest relative factor change: over the contacts and their three
    /// factors, the largest entry change over that factor's largest entry.
    pub factor_change: Rat,
    /// The contacts-only commit's certified channel families, how many of them vanished below
    /// the lattice, and the sum of their certified decreases `a` (the size of the return that
    /// reached the contacts, `a = |G|²/h′`).
    pub contact_families: usize,
    pub contact_vanished: usize,
    pub contact_alignment: Rat,
    /// The continued consumer's largest relative anchor change (largest entry change over the
    /// largest anchor entry), and its exponent spread: the largest `|v_c − v_d|` within a phase.
    pub anchor_change: Rat,
    pub exponent_spread: Rat,
}

/// [measured-diagnostic; agent-inferred, October 2; the contact loop record §13] **The contacts'
/// cumulative change at an aeon's close**: at the first window after each aeon boundary, that
/// window read at the published constitution and at the same constitution with every contact's
/// factors returned to the opening's, from the same resident state: the largest change of its
/// exponents, the receiver's exponent span there, and both codes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CumulativeContacts {
    pub aeon: usize,
    pub position: usize,
    pub exponent_shift: Rat,
    pub spread: Rat,
    pub held: ExactInterval,
    pub reverted: ExactInterval,
    /// Over the following windows with both constitutions frozen (no deposit), up to the next
    /// carry-out or [`AblationOptions::information`] windows: the readings compared, and `Σ Var_p(δ)` over them in
    /// bits² (`δ_c = v′_c − v_c` between the opening-contacts and the learned readings, `p` the
    /// learned face's masses at their enclosures' midpoints). The information the receiver gains
    /// about the contacts is `(ln 2/2) Σ Var_p(δ)` to second order (the record's §11, step 2).
    pub readings: usize,
    pub variance: Rat,
    /// Over the same frozen windows, the code with the opening's contacts less the code with the
    /// learned contacts, summed (enclosed), and the windows where it is strictly positive, strictly
    /// negative or undecided: the first-order difference on the actual targets.
    pub code_difference: ExactInterval,
    pub better: usize,
    pub worse: usize,
    pub undecided: usize,
    /// The receiving map `R` at this close: its largest entry, and its largest entry change since
    /// the previous close (the opening for the first) over that largest entry.
    pub receiving_largest: Rat,
    pub receiving_change: Rat,
}

/// [measured-diagnostic] **What [`contact_ablation`] reads beside its windows**: the frozen windows
/// of the information read at each close (`0` skips it) and whether each deposit's realized descent
/// is read (two more reads a window).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AblationOptions {
    pub information: usize,
    pub descent: bool,
    /// Whether to collect the receiving map's inputs and targets ([`AblationRun::samples`]).
    pub samples: bool,
    /// Whether the source rings' transport is founded off the lossless boundary
    /// ([`Constitution::founded_transport`]), read by the leaky count (the contact loop record §24).
    pub founded: bool,
    /// [measured-diagnostic] A source transport at the modulus `1 − 2^(−k)` instead, a memory of
    /// about `2^k` ticks (the contact loop record §26–27).
    pub memory: Option<u32>,
}

/// [measured-diagnostic; agent-inferred, October 2; the contact loop record §15] **One deposit's
/// realized descent, split** (the Lean thread's condition, PR #151): the window read against its own
/// targets at the predecessor and at the successor. At each phase, with `δ_c` the change of class
/// `c`'s exponent and `Δ_c = δ_c − δ_t` its change relative to the target `t`, and `p̃` the
/// predecessor face's odometer masses: `A⁺ = Σ_(c≠t) p̃_c max(−Δ_c, 0)` (the part favouring the
/// target), `A⁻ = Σ_(c≠t) p̃_c max(Δ_c, 0)` (the part lifting other classes above it), summed over
/// the phases; and both codes. The realized secant, not the tangent the certificate reads.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DepositDescent {
    pub aeon: usize,
    pub a_plus: Rat,
    pub a_minus: Rat,
    pub before: ExactInterval,
    pub after: ExactInterval,
}

/// [measured-diagnostic; the contact loop record §15] **The run of [`contact_ablation`]**: its
/// windows, its aeon closes, `R`'s steps, each deposit's realized descent, and for every contact
/// factor entry the residuals its deposits released below the lattice: their sum, the sum of their
/// magnitudes, and their count (coherent when the sum's magnitude approaches the magnitudes' sum).
#[derive(Clone, Debug, Default)]
pub struct AblationRun {
    pub windows: Vec<ContactAblation>,
    pub cumulative: Vec<CumulativeContacts>,
    pub receiver: Vec<ReceiverStep>,
    pub descents: Vec<DepositDescent>,
    pub released: BTreeMap<(Locus, Carrier, usize), Released>,
    /// When collected: each refined phase's receiving input (the rotated anchor `R` reads), its
    /// target class and its aeon; and `R` at each close (the opening's first).
    pub samples: Vec<(usize, Vec<Rat>, usize)>,
    /// When collected and on the grain: each sample's tree exponents, aligned with `samples`.
    pub trees: Vec<Option<Vec<Rat>>>,
    pub receiving_maps: Vec<crate::ratio::linear::ExactRatMatrix>,
}

/// One contact factor entry's released residuals over a run: their sum `S`, the sum of their
/// magnitudes, the sum of their squares `Q` and their count. The coherence statistic is
/// `Z = S/√Q` (the Lean thread's test: coherent when `|Z| > √(2 ln(2/α))`).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Released {
    pub sum: Rat,
    pub magnitude: Rat,
    pub squares: Rat,
    pub count: usize,
}

/// [measured-diagnostic] **One deposit's receiving-map step** in [`contact_ablation`]: its aeon, the
/// certified decrease `a` of `R`'s step, its step `η`, and whether it moved a lattice coordinate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReceiverStep {
    pub aeon: usize,
    pub alignment: Rat,
    pub step: Rat,
    pub moved: bool,
}

/// [measured-diagnostic] **The contact loop on a cut** (Astra's check, on the host reference): the
/// exposure's own order over the first `windows` receiving windows (refine, compare, deposit, then
/// the window's ingest). At each window whose successor window exists, before the full deposit, the
/// compare's deposit is restricted to its contact families and deposited alone on the predecessor;
/// the same later drive (the next window, read against its own cells) is then read at the
/// predecessor and at that contacts-only successor, each after the window's ingest
/// ([`ContactAblation`]). The full deposit then proceeds as in the exposure. At an aeon's
/// carry-out the aeon is closed (no keys are located: the exposure's crib step is omitted), and the
/// next window reads the contacts' cumulative change ([`CumulativeContacts`]). Stops at the
/// deadline or at a budget refusal.
pub fn contact_ablation(
    reference: &Reference,
    field: &Field,
    cells: &Encoded,
    windows: usize,
    options: AblationOptions,
    on_boundary: &mut dyn FnMut(
        &CumulativeContacts,
        &[ContactAblation],
        &[ReceiverStep],
        &[(usize, Vec<Rat>, usize)],
        &[Option<Vec<Rat>>],
        &[crate::ratio::linear::ExactRatMatrix],
    ),
) -> Result<AblationRun, HnnError> {
    let mut resident = if let Some(k) = options.memory {
        let mut initial = Constitution::initial(field, reference.budget)?;
        let modulus = Rat::one() - Rat::new(BigInt::one(), BigInt::one() << k as usize);
        for &ring in field.sources() {
            initial = initial.with_transport(ring, modulus.clone())?;
        }
        reference.mount_with(field, &Current::at_rest(field), initial)?
    } else if options.founded {
        let mut initial = Constitution::initial(field, reference.budget)?;
        for &ring in field.sources() {
            initial = initial.founded_transport(field, ring)?;
        }
        reference.mount_with(field, &Current::at_rest(field), initial)?
    } else {
        reference.mount(field, &Current::at_rest(field))?
    };
    let opening = resident.constitution().clone();
    let receiving_ring = resident
        .admitted()
        .first()
        .map(|p| p.ring())
        .ok_or(HnnError::Shape {
            what: "a declared receiver",
            expected: 1,
            found: 0,
        })?;
    let mut last_receiving = opening.receiving_map(receiving_ring).cloned();
    let family = resident.admitted().to_vec();
    let mut aeon = 0usize;
    let mut cumulative = Vec::new();
    let mut receiver = Vec::new();
    let mut descents = Vec::new();
    let mut samples = Vec::new();
    let mut trees: Vec<Option<Vec<Rat>>> = Vec::new();
    let mut receiving_maps: Vec<crate::ratio::linear::ExactRatMatrix> = opening
        .receiving_map(receiving_ring)
        .cloned()
        .into_iter()
        .collect();
    let mut released: BTreeMap<(Locus, Carrier, usize), Released> = BTreeMap::new();
    let mut boundary = false;
    let phases = resident
        .admitted()
        .first()
        .cloned()
        .ok_or(HnnError::Shape {
            what: "a declared receiver",
            expected: 1,
            found: 0,
        })?;
    let aperture = phases.aperture();
    let spans: Vec<Range<usize>> = phases.windows(cells.len())?.into_iter().collect();
    let (moment, _) = reference.ingest(&mut resident, None, &cells.part(0..0)?)?;
    let feed = |reference: &Reference,
                resident: &mut Resident,
                window: &Encoded|
     -> Result<bool, HnnError> {
        let mut fed = 0;
        while fed < window.len() {
            let (_, ingested) =
                reference.ingest(resident, Some(&moment), &window.part(fed..window.len())?)?;
            let ingested = ingested.forward;
            fed += ingested.cells;
            if ingested.carry_out {
                return Ok(false);
            }
        }
        Ok(true)
    };
    type Read = (ExactInterval, Vec<[Vec<Rat>; 2]>, Option<Faces>);
    let read = |reference: &Reference,
                resident: &mut Resident,
                window: &Encoded|
     -> Result<Read, HnnError> {
        let (pending, refined) = reference.refine(resident, &moment, &phases)?;
        let states = match &refined.receipt.detail {
            ReceiptDetail::Refine { word, .. } => word.change.states.clone(),
            _ => Vec::new(),
        };
        let faces = refined.forward.present().cloned();
        let (_, compared) = reference.compare(resident, pending, window)?;
        let holon = compared.forward;
        let mut total = ExactInterval::point(Rat::zero());
        for phase in holon.phases() {
            total = interval_sum(&total, &phase.code_length)?;
        }
        Ok((total, states, faces))
    };
    // Each face's grain cells above the fibre: (carry, phase class) per class.
    let grained = |faces: Option<&Faces>| -> Option<Vec<Vec<(BigInt, u64)>>> {
        faces.map(|f| {
            f.faces
                .iter()
                .map(|face| {
                    face.cells()
                        .iter()
                        .map(|c| (c.carry.clone(), c.phase))
                        .collect()
                })
                .collect()
        })
    };
    // The largest exponent change between two windows' faces, in bits.
    let shift = |a: Option<&Faces>, b: Option<&Faces>| -> Rat {
        let (Some(a), Some(b)) = (a, b) else {
            return Rat::zero();
        };
        let value = |c: &crate::receiver::face::GrainCell, grain: u64| {
            Rat::from_integer(c.carry.clone())
                + Rat::new(BigInt::from(c.phase), BigInt::from(grain))
                + &c.fibre
        };
        a.faces
            .iter()
            .zip(&b.faces)
            .flat_map(|(x, y)| {
                x.cells()
                    .iter()
                    .zip(y.cells())
                    .map(move |(p, q)| (value(p, x.grain()) - value(q, y.grain())).abs())
            })
            .max()
            .unwrap_or_else(Rat::zero)
    };
    let factor_change = |a: &Constitution, b: &Constitution| -> Rat {
        let largest = |m: &crate::ratio::linear::ExactRatMatrix| {
            m.entries()
                .iter()
                .map(|x| x.abs())
                .max()
                .unwrap_or_else(Rat::zero)
        };
        let mut most = Rat::zero();
        for c in 0..field.contacts().len() {
            for (x, y) in [
                (a.contact_storage(c), b.contact_storage(c)),
                (a.contact_stiffness(c), b.contact_stiffness(c)),
                (a.contact_dissipation(c), b.contact_dissipation(c)),
            ] {
                let scale = largest(x);
                if scale.is_positive() {
                    let moved = x
                        .entries()
                        .iter()
                        .zip(y.entries())
                        .map(|(p, q)| (p - q).abs())
                        .max()
                        .unwrap_or_else(Rat::zero);
                    most = most.max(moved / scale);
                }
            }
        }
        most
    };
    let mut out = Vec::new();
    for (k, span) in spans.iter().enumerate().take(windows) {
        let window = &cells.part(span.clone())?;
        if window.len() != aperture {
            break;
        }
        let next = spans
            .get(k + 1)
            .map(|s| cells.part(s.clone()))
            .transpose()?
            .filter(|w| w.len() == aperture);
        if std::mem::take(&mut boundary) {
            let mut reverted = resident.constitution().clone();
            for c in 0..field.contacts().len() {
                reverted = reverted.with_channel(
                    c,
                    opening.contact_storage(c).clone(),
                    opening.contact_stiffness(c).clone(),
                    opening.contact_dissipation(c).clone(),
                )?;
            }
            let mut held = resident.fork()?;
            let mut back = resident.fork()?;
            back.constitution = reverted;
            back.forget_kept_reads();
            let (held_code, _, held_faces) = read(reference, &mut held, window)?;
            let (back_code, _, back_faces) = read(reference, &mut back, window)?;
            let spread = held_faces
                .as_ref()
                .map(|f| {
                    f.faces
                        .iter()
                        .map(|face| {
                            let v: Vec<Rat> = face
                                .cells()
                                .iter()
                                .map(|c| {
                                    Rat::from_integer(c.carry.clone())
                                        + Rat::new(
                                            BigInt::from(c.phase),
                                            BigInt::from(face.grain()),
                                        )
                                        + &c.fibre
                                })
                                .collect();
                            v.iter().max().cloned().unwrap_or_else(Rat::zero)
                                - v.iter().min().cloned().unwrap_or_else(Rat::zero)
                        })
                        .max()
                        .unwrap_or_else(Rat::zero)
                })
                .unwrap_or_else(Rat::zero);
            // The information over the following windows, both constitutions frozen.
            let (mut readings, mut variance) = (0usize, Rat::zero());
            let mut code_difference = interval_difference(&back_code, &held_code)?;
            let tally = |d: &ExactInterval, counts: &mut (usize, usize, usize)| {
                if d.lower.is_positive() {
                    counts.0 += 1;
                } else if d.upper.is_negative() {
                    counts.1 += 1;
                } else {
                    counts.2 += 1;
                }
            };
            let mut counts = (0usize, 0usize, 0usize);
            tally(&code_difference.clone(), &mut counts);
            let mut faces_pair = (held_faces.clone(), back_faces.clone());
            let mut j = k;
            // The information windows: none when the option declares none; each ends at a failed feed,
            // the span's end or the declared count.
            if options.information > 0 {
                loop {
                    if let (Some(a), Some(b)) = (&faces_pair.0, &faces_pair.1) {
                        for (fa, fb) in a.faces.iter().zip(&b.faces) {
                            let value = |c: &crate::receiver::face::GrainCell, grain: u64| {
                                Rat::from_integer(c.carry.clone())
                                    + Rat::new(BigInt::from(c.phase), BigInt::from(grain))
                                    + &c.fibre
                            };
                            let delta: Vec<Rat> = fa
                                .cells()
                                .iter()
                                .zip(fb.cells())
                                .map(|(p, q)| value(q, fb.grain()) - value(p, fa.grain()))
                                .collect();
                            let masses: Vec<Rat> = (0..delta.len())
                                .map(|c| -> Result<Rat, HnnError> {
                                    let e = fa.mass(c)?.enclosure()?;
                                    Ok((&e.lower + &e.upper) / Rat::from_integer(BigInt::from(2)))
                                })
                                .collect::<Result<_, _>>()?;
                            let total: Rat = masses.iter().sum();
                            if total.is_positive() {
                                let mean: Rat =
                                    masses.iter().zip(&delta).map(|(p, d)| p * d).sum::<Rat>() / &total;
                                let second: Rat = masses
                                    .iter()
                                    .zip(&delta)
                                    .map(|(p, d)| p * d * d)
                                    .sum::<Rat>()
                                    / &total;
                                variance += second - &mean * &mean;
                                readings += 1;
                            }
                        }
                    }
                    if !feed(reference, &mut held, &cells.part(spans[j].clone())?)?
                        || !feed(reference, &mut back, &cells.part(spans[j].clone())?)?
                    {
                        break;
                    }
                    j += 1;
                    if j >= spans.len()
                        || j >= k + options.information
                        || spans[j].len() != aperture
                    {
                        break;
                    }
                    let next_window = &cells.part(spans[j].clone())?;
                    let (ca, _, fa) = read(reference, &mut held, next_window)?;
                    let (cb, _, fb) = read(reference, &mut back, next_window)?;
                    let d = interval_difference(&cb, &ca)?;
                    tally(&d, &mut counts);
                    code_difference = interval_sum(&code_difference, &d)?;
                    faces_pair = (fa, fb);
                }
            }
            cumulative.push(CumulativeContacts {
                aeon,
                position: span.start,
                exponent_shift: shift(held_faces.as_ref(), back_faces.as_ref()),
                spread,
                held: held_code,
                reverted: back_code,
                readings,
                variance,
                code_difference,
                better: counts.0,
                worse: counts.1,
                undecided: counts.2,
                receiving_largest: resident
                    .constitution()
                    .receiving_map(receiving_ring)
                    .map(|m| {
                        m.entries()
                            .iter()
                            .map(|x| x.abs())
                            .max()
                            .unwrap_or_else(Rat::zero)
                    })
                    .unwrap_or_else(Rat::zero),
                receiving_change: {
                    let now = resident
                        .constitution()
                        .receiving_map(receiving_ring)
                        .cloned();
                    let change = match (&last_receiving, &now) {
                        (Some(a), Some(b)) => {
                            let scale = b
                                .entries()
                                .iter()
                                .map(|x| x.abs())
                                .max()
                                .unwrap_or_else(Rat::zero);
                            let moved = a
                                .entries()
                                .iter()
                                .zip(b.entries())
                                .map(|(x, y)| (x - y).abs())
                                .max()
                                .unwrap_or_else(Rat::zero);
                            if scale.is_positive() {
                                moved / scale
                            } else {
                                Rat::zero()
                            }
                        }
                        _ => Rat::zero(),
                    };
                    if let Some(map) = &now {
                        receiving_maps.push(map.clone());
                    }
                    last_receiving = now;
                    change
                },
            });
            on_boundary(
                cumulative.last().expect("pushed"),
                &out,
                &receiver,
                &samples,
                &trees,
                &receiving_maps,
            );
        }
        let (pending, refined) = reference.refine(&mut resident, &moment, &phases)?;
        if options.samples {
            if let Some(inputs) = resident.receiving_inputs(&pending, &phases)? {
                let known: Vec<usize> = window.classes_read().collect();
                let tree = resident.receiving_tree_exponents(&pending, &known)?;
                for (j, (z, target)) in inputs.into_iter().zip(window.classes_read()).enumerate() {
                    samples.push((aeon, z, target));
                    trees.push(tree.as_ref().map(|t| t[j].clone()));
                }
            }
        }
        let word = match &refined.receipt.detail {
            ReceiptDetail::Refine { word, .. } => word.as_ref().clone(),
            _ => {
                return Err(HnnError::Shape {
                    what: "a refine's word balance",
                    expected: 1,
                    found: 0,
                });
            }
        };
        let (staged, compared) = reference.compare(&mut resident, pending, window)?;
        if let Some(next) = next {
            let deposit = &compared.deposit;
            let theta = resident.constitution().clone();
            let contacts: Vec<FactorStep> = deposit
                .factors()
                .iter()
                .filter(|s| matches!(s.gradient.locus(), Locus::Channel(_)))
                .cloned()
                .collect();
            if !contacts.is_empty() {
                let loci: Vec<Locus> = contacts.iter().map(|s| s.gradient.locus()).collect();
                let mut alone = deposit.part(Vec::new(), contacts, loci);
                if let Some(reach) = deposit.reach() {
                    alone = alone.with_reach(reach.clone());
                }
                let (successor, reading) = theta.deposited_within(&alone, &resident.retention())?;
                let successor_kept = successor.clone();
                let continued = |c: &Constitution| -> Result<(Vec<Vec<Rat>>, Faces), HnnError> {
                    let operands = Operands::at_cut(field, c, resident.current())?;
                    let nothing: Vec<Vec<Rat>> = word
                        .change
                        .storage
                        .iter()
                        .map(|w| vec![Rat::zero(); w.len()])
                        .collect();
                    let mut carried = Word::continuing(
                        field,
                        operands,
                        &word.change,
                        &nothing,
                        phases.junction_steps(),
                    )?;
                    let anchors = carried.forward(&phases)?;
                    let reads = anchors
                        .iter()
                        .map(|anchor| phases.read(field, c, resident.current(), anchor))
                        .collect::<Result<Vec<_>, _>>()?;
                    Ok((anchors, Faces::of_reads(&reads, phases.grain())?))
                };
                let (held_anchors, held_continued) = continued(&theta)?;
                let (moved_anchors, moved_continued) = continued(&successor)?;
                let before = PowerForm::read(field, &theta, resident.current())?;
                let after = PowerForm::read(field, &successor, resident.current())?;
                let work = before.deposition_work(&after, &word.change)?;
                let mut held = resident.fork()?;
                let mut moved_res = resident.fork()?;
                moved_res.constitution = successor;
                moved_res.forget_kept_reads();
                let (open_held, open_moved) = (
                    feed(reference, &mut held, window)?,
                    feed(reference, &mut moved_res, window)?,
                );
                if open_held && open_moved {
                    let (held_code, held_states, held_faces) = read(reference, &mut held, &next)?;
                    let (moved_code, moved_states, moved_faces) =
                        read(reference, &mut moved_res, &next)?;
                    out.push(ContactAblation {
                        position: span.start,
                        aeon,
                        moved: reading
                            .steps
                            .iter()
                            .filter(|(l, s)| !reading.vanished.contains(&(*l, s.family)))
                            .map(|(l, s)| (*l, s.family))
                            .collect(),
                        vanished: reading.vanished.clone(),
                        work,
                        held: held_code,
                        contacts: moved_code,
                        states_differ: held_states != moved_states,
                        logits_differ: held_faces.as_ref().map(|f| &f.logits)
                            != moved_faces.as_ref().map(|f| &f.logits),
                        faces_differ: held_faces.as_ref().map(|f| &f.faces)
                            != moved_faces.as_ref().map(|f| &f.faces),
                        continued_anchors_differ: held_anchors != moved_anchors,
                        continued_logits_differ: held_continued.logits != moved_continued.logits,
                        continued_faces_differ: held_continued.faces != moved_continued.faces,
                        cells_differ: grained(held_faces.as_ref()) != grained(moved_faces.as_ref()),
                        continued_cells_differ: grained(Some(&held_continued))
                            != grained(Some(&moved_continued)),
                        factor_change: factor_change(&theta, &successor_kept),
                        contact_families: reading.steps.len(),
                        contact_vanished: reading.vanished.len(),
                        contact_alignment: reading
                            .steps
                            .iter()
                            .map(|(_, s)| s.step.alignment.clone())
                            .sum(),
                        anchor_change: {
                            let scale = held_anchors
                                .iter()
                                .flatten()
                                .map(|x| x.abs())
                                .max()
                                .unwrap_or_else(Rat::zero);
                            let moved = held_anchors
                                .iter()
                                .flatten()
                                .zip(moved_anchors.iter().flatten())
                                .map(|(p, q)| (p - q).abs())
                                .max()
                                .unwrap_or_else(Rat::zero);
                            if scale.is_positive() {
                                moved / scale
                            } else {
                                Rat::zero()
                            }
                        },
                        exponent_spread: held_continued
                            .faces
                            .iter()
                            .map(|face| {
                                let v: Vec<Rat> = face
                                    .cells()
                                    .iter()
                                    .map(|c| {
                                        Rat::from_integer(c.carry.clone())
                                            + Rat::new(
                                                BigInt::from(c.phase),
                                                BigInt::from(face.grain()),
                                            )
                                            + &c.fibre
                                    })
                                    .collect();
                                let hi = v.iter().max().cloned().unwrap_or_else(Rat::zero);
                                let lo = v.iter().min().cloned().unwrap_or_else(Rat::zero);
                                hi - lo
                            })
                            .max()
                            .unwrap_or_else(Rat::zero),
                        exponent_shift: shift(held_faces.as_ref(), moved_faces.as_ref()),
                        continued_exponent_shift: shift(
                            Some(&held_continued),
                            Some(&moved_continued),
                        ),
                    });
                }
            }
        }
        let before = if options.descent {
            let mut pre = resident.fork()?;
            Some(read(reference, &mut pre, window)?)
        } else {
            None
        };
        match reference.deposit(&mut resident, staged) {
            Ok(returned) => {
                if let Some((before_code, _, before_faces)) = before {
                    let mut post = resident.fork()?;
                    let (after_code, _, after_faces) = read(reference, &mut post, window)?;
                    let (mut a_plus, mut a_minus) = (Rat::zero(), Rat::zero());
                    if let (Some(fa), Some(fb)) = (&before_faces, &after_faces) {
                        let value = |c: &crate::receiver::face::GrainCell, grain: u64| {
                            Rat::from_integer(c.carry.clone())
                                + Rat::new(BigInt::from(c.phase), BigInt::from(grain))
                                + &c.fibre
                        };
                        for ((x, y), target) in fa.faces.iter().zip(&fb.faces).zip(window.classes_read()) {
                            let masses = x.odometer_masses()?;
                            let delta: Vec<Rat> = x
                                .cells()
                                .iter()
                                .zip(y.cells())
                                .map(|(p, q)| value(q, y.grain()) - value(p, x.grain()))
                                .collect();
                            for (c, (d, p)) in delta.iter().zip(&masses).enumerate() {
                                if c == target {
                                    continue;
                                }
                                let relative = d - &delta[target];
                                if relative.is_negative() {
                                    a_plus -= p * &relative;
                                } else {
                                    a_minus += p * &relative;
                                }
                            }
                        }
                    }
                    descents.push(DepositDescent {
                        aeon,
                        a_plus,
                        a_minus,
                        before: before_code,
                        after: after_code,
                    });
                }
                {
                    let reading = &returned.deposit;
                    for (locus, carrier, entry, residual) in &reading.released {
                        if matches!(locus, Locus::Channel(_)) {
                            let slot = released.entry((*locus, *carrier, *entry)).or_default();
                            slot.sum += residual;
                            slot.magnitude += residual.abs();
                            slot.squares += residual * residual;
                            slot.count += 1;
                        }
                    }
                    for (locus, step) in &reading.steps {
                        if matches!(locus, Locus::ReceivingMap(_)) {
                            receiver.push(ReceiverStep {
                                aeon,
                                alignment: step.step.alignment.clone(),
                                step: step.step.step.clone(),
                                moved: !reading.vanished.contains(&(*locus, step.family)),
                            });
                        }
                    }
                }
            }
            Err(HnnError::ConstitutionBudget { .. }) => break,
            Err(other) => return Err(other),
        }
        let mut fed = 0;
        while fed < window.len() {
            let (_, ingested) =
                reference.ingest(&mut resident, Some(&moment), &window.part(fed..window.len())?)?;
            let ingested = ingested.forward;
            fed += ingested.cells;
            if ingested.carry_out {
                reference.close_aeon(&mut resident, &family)?;
                aeon += 1;
                boundary = true;
            }
        }
    }
    Ok(AblationRun {
        windows: out,
        cumulative,
        receiver,
        descents,
        released,
        samples,
        trees,
        receiving_maps,
    })
}

/// [definition] **What an exposure reads of a port's resident** beside the port's own methods: the
/// admitted family, the published constitution, an open moment, the lift point,
/// the state's bits with and without the collapse, the executed charts' tally and the wall time by
/// phase. The host reference's [`Resident`] answers them, and so does a device's resident, so the
/// exposure protocol is stated once ([`expose`]) for every realization of the port.
pub trait ExposedResident {
    fn admitted(&self) -> &[ReceivingPhases];
    fn constitution(&self) -> &Constitution;
    fn moment(&self, id: &MomentId) -> Option<&SourceMoment>;
    fn current(&self) -> &Current;
    fn state_bits(&self) -> u64;
    fn state_bits_without_collapse(&self) -> u64;
    fn tally(&self) -> &ChartTally;
    fn wall(&self) -> &WallTimes;
    /// The carried change the next reception opens on (the reception carry); a realization that
    /// opens every reception at rest carries none.
    fn carried(&self) -> Option<&ReceptionCarry> {
        None
    }
    /// [definition; agent-inferred, October 4; the reception carry §10] **The passage this resident
    /// continues**: its open source moment and the cells its aeon in progress has ingested. An
    /// exposure continues that moment at the epoch its cells reach, so a restored resident resumes
    /// the cut where it stopped; a realization that opens a fresh moment for every exposure holds
    /// none.
    fn continuing(&self) -> Option<(MomentId, u64)> {
        None
    }
    /// The contacts' refining grain ([`Resident::refine_contact_grain`]); a realization without it
    /// refuses.
    fn refine_contact_grain(&mut self, _levels: u32) -> Result<usize, HnnError> {
        Err(HnnError::Shape {
            what: "the contacts' refining grain on this realization",
            expected: 1,
            found: 0,
        })
    }
}

impl ExposedResident for Resident {
    fn admitted(&self) -> &[ReceivingPhases] {
        Resident::admitted(self)
    }
    fn continuing(&self) -> Option<(MomentId, u64)> {
        let mut open = self.moments.keys();
        match (open.next(), open.next()) {
            (Some(id), None) => Some((*id, self.aeon.cells)),
            _ => None,
        }
    }
    fn carried(&self) -> Option<&ReceptionCarry> {
        Resident::carried(self)
    }
    fn refine_contact_grain(&mut self, levels: u32) -> Result<usize, HnnError> {
        Resident::refine_contact_grain(self, levels)
    }
    fn constitution(&self) -> &Constitution {
        Resident::constitution(self)
    }
    fn moment(&self, id: &MomentId) -> Option<&SourceMoment> {
        Resident::moment(self, id)
    }
    fn current(&self) -> &Current {
        Resident::current(self)
    }
    fn state_bits(&self) -> u64 {
        Resident::state_bits(self)
    }
    fn state_bits_without_collapse(&self) -> u64 {
        Resident::state_bits_without_collapse(self)
    }
    fn tally(&self) -> &ChartTally {
        Resident::tally(self)
    }
    fn wall(&self) -> &WallTimes {
        Resident::wall(self)
    }
}

/// [definition] **The declarations an exposure reads off its port**: the constitution's budget and
/// the pending capacity (which [`Field::describe`] codes), and the deadline in windows
/// ([`Reference::with_deadline`]).
#[derive(Clone, Copy, Debug)]
pub struct Declared {
    pub budget: u64,
    pub pending_capacity: usize,
    pub deadline: Option<u64>,
    /// The contacts' lattices follow the refining grain of the readings deposited
    /// ([`refining_grain_exponent`]), re-based after each deposit by the levels its exponent grew.
    pub refining: bool,
}

/// **Run campaign 1's exposure protocol on a cut through any execution port** (module header, "The
/// exposure"): the one protocol the host reference ([`Reference::expose`]) and a device realization
/// run, so their readouts are comparable line for line.
pub fn expose<P>(
    port: &P,
    declared: &Declared,
    field: &Field,
    cut: &Cut,
) -> Result<Exposure, HnnError>
where
    P: ExecutionPort,
    P::Resident: ExposedResident,
{
    if cut.cells.len() as u64 != field.population() {
        return Err(HnnError::Shape {
            what: "the cut's cells against the declared population",
            expected: usize::try_from(field.population()).unwrap_or(usize::MAX),
            found: cut.cells.len(),
        });
    }
    let resident = port.mount(field, &Current::at_rest(field))?;
    expose_from(port, declared, field, cut, resident)
}

/// Continue the standard exposure protocol from an already mounted resident.
pub fn expose_from<P>(
    port: &P,
    declared: &Declared,
    field: &Field,
    cut: &Cut,
    resident: P::Resident,
) -> Result<Exposure, HnnError>
where
    P: ExecutionPort,
    P::Resident: ExposedResident,
{
    expose_continuing(port, declared, field, cut, resident).map(|(exposure, _)| exposure)
}

/// [definition; agent-inferred, October 4; the reception carry §10] **The exposure with the
/// resident it leaves**: [`expose_from`], returning the resident beside its readings, so the
/// passage can be saved where the run stopped and continued from there. A resident that continues
/// an open moment ([`ExposedResident::continuing`]) resumes at the epoch of the cut's cell clock its
/// moment's cells reach, `[kA, min((k + 1)A, n))` with `kA` the cells received; a resident with no
/// moment opens one at cell zero. Refused where the moment's cells are not an epoch's opening.
pub fn expose_continuing<P>(
    port: &P,
    declared: &Declared,
    field: &Field,
    cut: &Cut,
    mut resident: P::Resident,
) -> Result<(Exposure, P::Resident), HnnError>
where
    P: ExecutionPort,
    P::Resident: ExposedResident,
{
    if cut.cells.len() as u64 != field.population() {
        return Err(HnnError::Shape {
            what: "the cut's cells against the declared population",
            expected: usize::try_from(field.population()).unwrap_or(usize::MAX),
            found: cut.cells.len(),
        });
    }
    let declared_physics = resident.constitution().describe_physics();
    let declared_physics_bits = declared_physics.len() as u64;
    let phases = resident
        .admitted()
        .first()
        .cloned()
        .ok_or(HnnError::Shape {
            what: "a declared receiver for the exposure",
            expected: 1,
            found: 0,
        })?;
    let family = resident.admitted().to_vec();
    let aperture = phases.aperture();
    let alphabet = field.alphabet();
    let crib = field.crib();
    let cells = &cut.cells;
    let mut keys = Vec::new();
    let mut locate = |resident: &mut P::Resident, span: Range<usize>| -> Result<(), HnnError> {
        if span.len() > crib.offset {
            let at = span.end as u64;
            let located = port.locate_keys(resident, &cells.part(span)?, crib.offset)?;
            keys.push(KeyReport {
                cell: at,
                detail: located.into_return().receipt.detail,
            });
        }
        Ok(())
    };
    // The passage continues: the moment the resident holds and the cells it has received, or a
    // moment opened at cell zero.
    let (moment, aeon_cells) = match resident.continuing() {
        Some(continuing) => continuing,
        None => (port.ingest(&mut resident, None, &cells.part(0..0)?)?.0, 0),
    };
    let start = resident
        .moment(&moment)
        .expect("the continued moment")
        .cells();
    let start = usize::try_from(start).unwrap_or(usize::MAX);
    let epochs = phases.windows(cells.len())?;
    if start > 0 && !epochs.iter().any(|span| span.start == start) {
        return Err(HnnError::Shape {
            what: "a continued moment's cells against an epoch's opening of the cut",
            expected: epochs
                .iter()
                .map(|span| span.start)
                .find(|&opening| opening > start)
                .unwrap_or(cells.len()),
            found: start,
        });
    }
    let mut aeon_start = start - usize::try_from(aeon_cells).unwrap_or(start).min(start);
    let mut training = Bits::empty();
    let mut held_out = Bits::empty();
    let mut baselines = Baselines::new(alphabet)?;
    let mut aeons = Vec::new();
    let mut course = Vec::new();
    let mut leg = Leg::open();
    let mut readout = ReadoutWall::default();
    let started = Instant::now();
    let contacts = site_readings(field, resident.constitution())?;
    readout.census += started.elapsed();
    let mut curve = vec![CurvePoint {
        commit: resident.constitution().commit(),
        bits: resident.constitution().carrier_bits(),
        released_bits: 0,
        stepped: 0,
        contacts,
        steps: Vec::new(),
        vanished: Vec::new(),
        storage_growth: Rat::zero(),
        forgotten: Vec::new(),
    }];
    let mut words = WordBalances {
        closed: true,
        ..WordBalances::default()
    };
    let mut chained = ChainedBalances {
        closed: true,
        ..ChainedBalances::default()
    };
    // The previous word's balance, carried across its commit: the chained balance's first term.
    let mut previous: Option<WordBalance> = None;
    let (mut windows, mut open_windows, mut peak_word_bits) = (0u64, 0u64, 0u64);
    let (mut forward, mut adjoint) = (Remainders::default(), Remainders::default());
    let (mut balances, mut closed) = (0u64, true);
    let (mut largest_residual, mut residual_bound) = (Rat::zero(), Rat::zero());
    let mut refused = Vec::new();
    let mut work = ExactWork::nothing();
    let (mut compares, mut deposits) = (0u64, 0u64);
    let mut deadline = None;
    // The receiving windows are the epochs of the cut's cell clock at the receiver's section
    // (`ReceivingPhases::windows`): the loop reads them, and its position is the epoch's opening.
    let mut position = start;
    for span in epochs.into_iter().filter(|span| span.start >= start) {
        let unit = Instant::now();
        position = span.start;
        let end = span.end;
        let window = &cells.part(position..end)?;
        if window.len() == aperture && declared.deadline.is_some_and(|windows| compares >= windows)
        {
            deadline = Some(position as u64);
            break;
        }
        if window.len() == aperture {
            // Under the reception carry: the power form and the opening change at this opening,
            // read before the refine (the chained balance, §2.3).
            // Read only where the carried change is the previous word's end (`A = 0`): at
            // `A = I` the end is absorbed and nothing is carried.
            let opening = match (resident.carried(), &previous) {
                (Some(carry), Some(previous)) if carry.change == previous.change => {
                    let started = Instant::now();
                    let current = resident.current();
                    let constitution = resident.constitution();
                    let form = PowerForm::read(field, constitution, current)?;
                    let source = resident
                        .moment(&moment)
                        .expect("the exposure's moment")
                        .open_storage(field, constitution, current)?;
                    let mut opened = form.opening(field, carry)?;
                    for (wave, added) in opened.storage.iter_mut().zip(&source) {
                        *wave = crate::ratio::linear::vector::add(wave, added);
                    }
                    readout.balance += started.elapsed();
                    Some((form, carry.clone(), opened))
                }
                _ => None,
            };
            let (pending, refined) = port.refine(&mut resident, &moment, &phases)?;
            work = work.then(&refined.receipt.work);
            if let ReceiptDetail::Refine {
                path,
                peak_bits,
                remainders,
                ..
            } = &refined.receipt.detail
            {
                windows += 1;
                open_windows += u64::from(path.open);
                peak_word_bits = peak_word_bits.max(*peak_bits);
                forward = forward.join(remainders);
            }
            for balance in &refined.receipt.balances {
                balances += 1;
                closed &= balance.closes();
                if balance.residual.abs() > largest_residual {
                    largest_residual = balance.residual.abs();
                    residual_bound = balance.bound.clone();
                }
            }
            // The word's whole balance, carried across the commit that follows (campaign 2).
            let mut word = match &refined.receipt.detail {
                ReceiptDetail::Refine { word, .. } => word.as_ref().clone(),
                _ => {
                    return Err(HnnError::Shape {
                        what: "a refine's receipt with the word's balance",
                        expected: 1,
                        found: 0,
                    });
                }
            };
            if let (Some((form, carried, opened)), Some(previous)) = (&opening, &previous) {
                chained.record(&ChainedBalance::read(
                    field, previous, form, carried, opened, &word,
                )?);
            }
            let (staged, compared) = port.compare(&mut resident, pending, window)?;
            work = work.then(&compared.receipt.work);
            if let ReceiptDetail::Compare { released, .. } = &compared.receipt.detail {
                adjoint = adjoint.join(released);
            }
            compares += 1;
            let holon = compared.forward;
            // The model's (the population's) and the tree face alone's code lengths, its executed face
            // and its face at the grain (ruling A, the landmark tree): the compare's readings, each
            // phase at the standing after the window's earlier phases, before the deposit and the
            // window's ingest; the combined face's are the Holon ratio's.
            let (tree, tree_grain, model) = match &compared.receipt.detail {
                ReceiptDetail::Compare {
                    tree,
                    tree_grain,
                    model,
                    ..
                } => (tree.clone(), tree_grain.clone(), model.clone()),
                _ => {
                    return Err(HnnError::Shape {
                        what: "a compare's receipt with the tree face and the model",
                        expected: 1,
                        found: 0,
                    });
                }
            };
            for (offset, ((((phase, tree), grained), model), code)) in holon
                .phases()
                .iter()
                .zip(&tree)
                .zip(&tree_grain)
                .zip(&model)
                .zip(window.classes_read())
                .enumerate()
            {
                let bits = if cut.held_out(position + offset) {
                    &mut held_out
                } else {
                    &mut training
                };
                bits.model = interval_sum(&bits.model, model)?;
                bits.tree = interval_sum(&bits.tree, tree)?;
                bits.tree_grain = interval_sum(&bits.tree_grain, grained)?;
                bits.combined = interval_sum(&bits.combined, &phase.code_length)?;
                code_baselines(&mut baselines, bits, code)?;
                leg.add(model, tree, &phase.code_length)?;
            }
            // Prequential scoring: every compared window is deposited, held-out windows
            // included; a deposit past `B_Θ` is answered by forgetting, and one that no
            // forgetting fits is refused and counted, never a stop.
            {
                // The power form at the word's cut before the deposit: the commit's `Θ`.
                let started = Instant::now();
                let before = PowerForm::read(field, resident.constitution(), resident.current())?;
                readout.balance += started.elapsed();
                match port.deposit(&mut resident, staged) {
                    Ok(returned) => {
                        work = work.then(&returned.receipt.work);
                        deposits += 1;
                        let reading = &returned.deposit;
                        let (released_bits, stepped) = (reading.released_bits, reading.stepped);
                        let vanished = reading.vanished.clone();
                        let forgotten = reading.forgotten.clone();
                        let (steps, storage_growth): (Vec<_>, Rat) = (
                            reading
                                .steps
                                .iter()
                                .map(|(locus, step)| (*locus, step.family, step.step.exponent))
                                .collect(),
                            reading.storage_growth.clone(),
                        );
                        let started = Instant::now();
                        let after =
                            PowerForm::read(field, resident.constitution(), resident.current())?;
                        // Under the carry the motion crosses the deposit at held momentum (the
                        // deposit record §3); at rest the end is emitted and read at its state.
                        if resident
                            .carried()
                            .is_some_and(|carry| carry.change == word.change)
                        {
                            word.commit_held(&before, &after)?;
                        } else {
                            word.commit(&before, &after)?;
                        }
                        readout.balance += started.elapsed();
                        let started = Instant::now();
                        let contacts = site_readings(field, resident.constitution())?;
                        readout.census += started.elapsed();
                        curve.push(CurvePoint {
                            commit: resident.constitution().commit(),
                            bits: resident.constitution().carrier_bits(),
                            released_bits,
                            stepped,
                            contacts,
                            steps,
                            vanished,
                            storage_growth,
                            forgotten,
                        });
                        if declared.refining {
                            let readings = aperture as u64 * deposits;
                            let before = refining_grain_exponent(readings - aperture as u64)?;
                            let after = refining_grain_exponent(readings)?;
                            resident.refine_contact_grain(after - before)?;
                        }
                    }
                    Err(refusal @ HnnError::ConstitutionBudget { .. }) => {
                        refused.extend(BudgetRefusal::of(&refusal, position as u64));
                    }
                    Err(other) => return Err(other),
                }
            }
            words.record(&word);
            previous = Some(word);
            // The run's progress, one line per compared window (a receipt only, exterior).
            eprintln!(
                "  window {compares}, cells {position} to {end}; {} ms",
                unit.elapsed().as_millis()
            );
        } else {
            for code in window.classes_read() {
                baselines.update(code);
            }
        }
        let mut fed = 0;
        while fed < window.len() {
            let (_, ingested) =
                port.ingest(&mut resident, Some(&moment), &window.part(fed..window.len())?)?;
            let ingested = ingested.forward;
            fed += ingested.cells;
            if ingested.carry_out {
                let at = position + fed;
                course.push(leg.close(at as u64, resident.constitution(), phases.ring())?);
                let closed = port.close_aeon(&mut resident, &family)?;
                aeons.push(closed.into_return().forward.into_present().expect("a boundary"));
                locate(&mut resident, cut.closing_crib(aeon_start, at, crib.window))?;
                aeon_start = at;
            }
        }
        position = end;
    }
    let description_bits = field
        .describe(declared.budget, declared.pending_capacity)
        .len() as u64
        + declared_physics_bits;
    let key_bits: u64 = keys
        .iter()
        .map(|report| match &report.detail {
            ReceiptDetail::Keys { fell_back, .. } => field
                .rings()
                .iter()
                .zip(fell_back)
                .filter(|(_, fell)| !**fell)
                .map(|(ring, _)| ceil_log2(&BigUint::from(ring.period())))
                .sum(),
            _ => 0,
        })
        .sum();
    let model_bits = interval_sum(&training.model, &held_out.model)?;
    let counted = work.entries_written.clone().max(BigUint::one());
    let kt = interval_sum(
        &model_bits,
        &ExactInterval::point(Rat::from_integer(BigInt::from(
            description_bits + key_bits + ceil_log2(&counted),
        ))),
    )?;
    let open = resident.moment(&moment).expect("the exposure's moment");
    let n = open.cells();
    let symbol = ceil_log2(&BigUint::from(alphabet));
    let state = StateReport {
        lift_bits: resident.current().lift().iter().map(|x| x.bits() + 1).sum(),
        moment_bits: open.dense_bits(),
        moment_capacity: SourceCapacity::checked_of(open, field, resident.current())?,
        constitution_bits: resident.constitution().exact_bits(),
        resident_bits: resident.state_bits(),
        resident_bits_without_collapse: resident.state_bits_without_collapse(),
        source_bits: n * symbol,
    };
    let exposure = Exposure {
        training,
        held_out,
        keys,
        aeons,
        course: {
            course.push(leg.close(position as u64, resident.constitution(), phases.ring())?);
            course
        },
        constitution_curve: curve,
        windows,
        open_windows,
        peak_word_bits,
        complete: refused.is_empty() && deadline.is_none(),
        refused,
        deadline,
        description_bits,
        resonator_gains: resident.constitution().resonator_gains(),
        resonator_remainders: resident.constitution().resonator_gain_remainders(),
        key_bits,
        kt,
        literal_bits: symbol * (position - start) as u64,
        work,
        state,
        compares,
        deposits,
        word: WordReport {
            charts: resident.tally().clone(),
            forward,
            adjoint,
            balances,
            closed,
            largest_residual,
            residual_bound,
            words,
            chained,
        },
        wall: *resident.wall(),
        readout,
        population: resident
            .constitution()
            .population(phases.ring())
            .map(PopulationReport::of)
            .transpose()?,
        retained: resident.constitution().clone(),
        carried: resident.carried().cloned(),
    };
    Ok((exposure, resident))
}

// -------------------------------------------------------------------------------------------
// the landmark tree's prequential measurement on a cut

/// [definition; agent-inferred] **The landmark tree's prequential measurement on a cut** (the tree
/// is `compression::landmark::context`'s; the cut is the exposure's, [`Cut`]): the tree over the
/// ticks' letters and the online baselines (`compression::landmark::context::baseline`) over the
/// same cells in the same order, each cell scored at the current standing and then deposited, with
/// exact enclosures on the development and held-out populations ([`prequential`], and the tree alone
/// `tree_prequential` (retired September 30 after batch P; last at `8a1b41cf`)). [historical; September 30, batch H] The count-only development choices
/// are retired with their last consumer, the notebook's `hnn_landmark` (N1): source at
/// [`f5fd8f3b`](https://github.com/brandonrdug/holonics/blob/f5fd8f3b/crates/holonics/src/hnn/reference.rs),
/// their readings in the landmark tree's September 26 records. Their rules, read on the
/// development cells only: the depth sweep (`choose_depth`, `choose_depth_within`) raised `D` from
/// `max(1, forced)` while the development code fell strictly by disjoint enclosures (or to a
/// declared deepest depth), charged `⌈log₂⌉` of the depths tried; the stop-prior sweep
/// (`choose_prior`) ran each declared law at its own depth sweep and chose the least charged law
/// only when its enclosure lay strictly below the `½` incumbent's, charged `⌈log₂⌉` of the laws;
/// `oracle_cost` compared the executed face with the reference oracle (`IdealLandmarks`) cell by
/// cell against the certificate plus the oracle's own rule.

fn measurement_shape(what: &'static str, expected: usize, found: usize) -> HnnError {
    HnnError::Shape {
        what,
        expected,
        found,
    }
}

/// [definition] **Code lengths on one population**, each an enclosure of the population's faces'
/// product ([`PassageCode`]) over `cells` cells: the tree's executed face and the online baselines.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Coded {
    pub tree: ExactInterval,
    pub uniform: ExactInterval,
    pub order_zero: ExactInterval,
    pub order_one: ExactInterval,
    pub ppm: ExactInterval,
    pub cells: u64,
}

/// [definition] **One tree's run**: its declaration and widths, its chart's report, its stored nodes,
/// its label pool's letters (stored where paths part) and stored bits, the rule's a-priori residual a cell and
/// the largest per-cell certified residual over the run.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TreeRun {
    pub declaration: LandmarkDeclaration,
    pub widths: Widths,
    pub chart: ChartReport,
    pub nodes: usize,
    pub held: usize,
    pub bits: u64,
    pub face_rule: Rat,
    pub largest_residual: Rat,
}

/// [definition] **The prequential measurement** ([`prequential`]): the development and held-out
/// populations' code lengths and the tree's run.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Prequential {
    pub development: Coded,
    pub held_out: Coded,
    pub run: TreeRun,
}

/// Refused unless there is one letter per cell.
fn aligned(cells: &[usize], letters: &[Letter]) -> Result<(), HnnError> {
    if cells.len() != letters.len() {
        return Err(measurement_shape(
            "one tick's letter per cell",
            cells.len(),
            letters.len(),
        ));
    }
    Ok(())
}

/// A tree's prequential sums over one stream, `[development, held-out]`, and the run.
fn run_tree(
    cells: &[usize],
    letters: &[Letter],
    held_out: &(dyn Fn(usize) -> bool + Sync),
    declaration: &LandmarkDeclaration,
) -> Result<([ExactInterval; 2], TreeRun), HnnError> {
    aligned(cells, letters)?;
    let mut tree = Landmarks::new(declaration.clone())?;
    let mut codes = [PassageCode::new(), PassageCode::new()];
    let mut largest_residual = Rat::zero();
    for (position, &class) in cells.iter().enumerate() {
        let reading = tree.receive(&letter_address(letters, position, declaration.depth), class)?;
        codes[usize::from(held_out(position))].face(&reading.executed)?;
        if reading.residual > largest_residual {
            largest_residual = reading.residual;
        }
    }
    Ok((
        [codes[0].bits()?, codes[1].bits()?],
        TreeRun {
            declaration: declaration.clone(),
            widths: tree.widths(),
            chart: tree.chart(),
            nodes: tree.nodes(),
            held: tree.held(),
            bits: tree.bits(),
            face_rule: tree.face_rule(),
            largest_residual,
        },
    ))
}

/// The baselines' prequential sums over one stream, `[development, held-out]`, and the counts.
fn run_baselines(
    cells: &[usize],
    held_out: &(dyn Fn(usize) -> bool + Sync),
    alphabet: usize,
) -> Result<([BaselineCodes; 2], [u64; 2]), HnnError> {
    let mut baselines = Baselines::new(alphabet)?;
    let mut codes = [[PassageCode::new(); 4]; 2];
    let mut counts = [0u64; 2];
    for (position, &class) in cells.iter().enumerate() {
        let faces = baselines.face_cell(class)?;
        let part = usize::from(held_out(position));
        for (code, face) in codes[part].iter_mut().zip([
            &faces.uniform,
            &faces.order_zero,
            &faces.order_one,
            &faces.ppm,
        ]) {
            code.face(face)?;
        }
        counts[part] += 1;
    }
    let sums = |[uniform, order_zero, order_one, ppm]: [PassageCode; 4]| {
        Ok::<_, HnnError>(BaselineCodes {
            uniform: uniform.bits()?,
            order_zero: order_zero.bits()?,
            order_one: order_one.bits()?,
            ppm: ppm.bits()?,
        })
    };
    let [development, held] = codes;
    Ok(([sums(development)?, sums(held)?], counts))
}

/// **The prequential measurement on a cut** (the section header): the tree over the ticks' letters and
/// the online baselines over the same cells in the same order, each cell scored at the current
/// standing and then deposited, with enclosures on the development and held-out populations.
pub fn prequential(
    cut: &Cut,
    letters: &[Letter],
    declaration: &LandmarkDeclaration,
) -> Result<Prequential, HnnError> {
    let held_out = |position: usize| cut.held_out(position);
    let classes: Vec<usize> = cut.cells.classes_read().collect();
    let (tree, baselines) = rayon::join(
        || run_tree(&classes, letters, &held_out, declaration),
        || run_baselines(&classes, &held_out, declaration.alphabet),
    );
    let ([development_tree, held_tree], run) = tree?;
    let ([development, held], counts) = baselines?;
    let coded = |tree: ExactInterval, baselines: BaselineCodes, cells: u64| Coded {
        tree,
        uniform: baselines.uniform,
        order_zero: baselines.order_zero,
        order_one: baselines.order_one,
        ppm: baselines.ppm,
        cells,
    };
    Ok(Prequential {
        development: coded(development_tree, development, counts[0]),
        held_out: coded(held_tree, held, counts[1]),
        run,
    })
}

#[cfg(test)]
mod continuation;
mod passage;
mod capture;
pub use capture::{AwaitingIngressCapture, CapturedIngress, IngressCaptureFailure, IngressAcknowledgmentFailure, IngressAcknowledgment, PublicationStage, AcknowledgmentFailure, AwaitingCapture, CaptureContext, CaptureError, CaptureFailure, CapturedPublication, LearningAcknowledgment, PublicationImage, UnpublishedLocalResponse};
mod interaction;
mod ingress;
pub use interaction::{ForgottenReceivingResponse, ForgottenRecordedSource};
mod arrived;
mod consequence;
mod section;
mod generation;
mod situated;
pub use situated::{SituatedProgress, SituatedSection};
mod section_binding;
use section_binding::SectionSourceBinding;
mod source_relation;
mod mutual;
mod local_response;
mod observation;
pub use observation::{ArrivedObservation, PendingContributionObservation};
mod consolidation;
mod folding;
mod aeon_continuation;
mod construction;
mod mode_birth;
pub use construction::ContinuingConstruction;
pub use mode_birth::{ReachedModeClosure, ReachedModePort};
pub use folding::BoundaryContinuation;
pub use consolidation::ConsolidationContact;
pub use local_response::{DeclarationReserve, ModeBirthGate, ModeBirthOutcome, ModeBirthReceipt, ModeBirthReturn, LocalResponseAudit, LocalResponseAuditRequest, LocalResponseAuditWork, LocalResponseReturn};
pub use local_response::{AeonReturnOf, ObservedCloseAeonReturn};
pub(crate) use local_response::NativeHeldContext;
mod precision;
pub use precision::ReceivingPrecisionReturn;
mod map_release;
pub use map_release::ReceivingReleaseDeclaration;

pub use arrived::{ArrivedComparison, ArrivedRatio, ArrivedReading, Successor, Successors};
pub use consequence::ConsequenceCorrection;
pub use section::SectionAcknowledgement;
pub use generation::{JointEmissionAcknowledgement, JointSectionCommit, JointWordFamily, JointWordResponse, PreparedJointSection};
pub use generation::{ConditionalGenerationWork, JointConditionalWord};
pub use source_relation::{SourcePairPhase, SourcePairReading, SourceRelation, SourceRelationReading};

pub use mutual::{RecordedPairedContact, PairedContact, MutualComparison, MutualDeposition, PairedMaterialRefusal, PairedDisposition, Participant};

pub(crate) use mutual::PairedReturnBinding;

impl Reference {
    /// The same physical close, with its first-law observation law selected by the caller.
    fn close_aeon_with<B>(
        &self,
        resident: &mut Resident,
        admitted: &[ReceivingPhases],
        close_ledger: impl FnOnce(&mut EnclosedLedger) -> Result<B, HnnError>,
        read_literal: impl FnOnce(&B, &ExactInterval) -> crate::aeon::LiteralComparison,
    ) -> Result<local_response::AeonReturnOf<B>, HnnError> {
        // [definition; agent-inferred, October 12; the R6 contract's J1, continuing input across an aeon] A held
        // recording closes its aeon when the collapse releases none of the recorded ring's material: the recording's
        // continuing point is that ring's exact trajectory under its own resonator operands and its pressure (its
        // element output is absorbed), so the close keeps it. Pending slots carry or are refused by the close's
        // separator law, and an arrived comparison whose diamond reads a released locus re-reads, as without a
        // recording. Checked on the collapse's copies, before anything is published.
        let recorded = resident.recording.as_ref().map(crate::hnn::word::RecordingCarry::ring);
        match recorded {
            Some(_) => resident.admit_recorded_current()?,
            None => resident.admit_exact_current()?,
        }
        if !resident.aeon.awaiting {
            return Err(HnnError::NotAtCarryOut);
        }
        contained(admitted, &resident.admitted)?;
        let before = resident.state_bits();
        let field = resident.field.clone();
        // Nothing the resident holds moves until every step below has succeeded: the collapse, the
        // carried motion's release with its material, the handles' separators and the first law's
        // re-read are formed on copies and published together, so a refusal leaves the aeon
        // awaiting its boundary as it stood.
        let (folded, fold_work) = if self.boundary_memory {
            let (folded, work) = folding::NativeBoundaryMemory::prepare(resident, admitted)?;
            (Some(folded), work)
        } else { (None, ExactWork::nothing()) };
        let mut constitution = resident.constitution.clone();
        // The staged deposits the collapse carries, re-bound to the collapsed material (G14 §3).
        let staged: Vec<(StagedId, &Deposit)> =
            resident.staged.iter().map(|(id, slot)| (*id, &slot.deposit)).collect();
        let (collapsed, carried) = if folded.is_some() {
            // Reopening is an admitted future of the boundary representation.
            // Its decoder therefore retains the actual material, including
            // currently unheard loci; an ordinary erasure cannot stand in
            // for this reversible representation.
            (folding::retaining_material(&field, &constitution), Vec::new())
        } else if self.material_continuation {
            // Every original material locus is part of the admitted later
            // learning future. No quotient or numerical fold is claimed here:
            // the full actual constitution and each original staged deposit
            // remain unchanged. The common close transaction below still owns
            // carry, source clocks, separators, ledger and publication.
            (
                folding::retaining_material(&field, &constitution),
                staged.iter().map(|(_, deposit)| Some((*deposit).clone())).collect(),
            )
        } else { crate::hnn::retention::collapse_carrying(
            &field,
            &mut constitution,
            admitted,
            self.reception.opens(),
            &staged.iter().map(|(_, deposit)| *deposit).collect::<Vec<_>>(),
        )? };
        if let Some(ring) = recorded
            && collapsed
                .released
                .iter()
                .any(|locus| matches!(locus, Locus::Element(g) | Locus::Junction(g) | Locus::SourcePort(g)
                    | Locus::Standing(g) | Locus::Resonator(g) if *g == ring))
        {
            return Err(HnnError::Unadmitted {
                reason: "an aeon's collapse under a held recording releases none of the recorded ring's material",
            });
        }
        let carried_staged: Vec<(StagedId, Deposit)> = staged
            .iter()
            .zip(carried)
            .filter_map(|((id, _), carried)| carried.map(|deposit| (*id, deposit)))
            .collect();
        // The carried motion the released material held leaves with it (record B §8): the next
        // opening, each kept pending ratio's re-read and the first law's re-read cross the carry
        // onto the collapsed constitution.
        let carry = resident
            .carried
            .as_ref()
            .map(|carry| carry.released(&collapsed.released).0);
        let mut carried = Vec::new();
        let mut refused = Vec::new();
        let mut transposes = Vec::new();
        for (id, slot) in &resident.pending {
            let diamond =
                Diamond::opened(&field, slot.ratio.phases(), &slot.opening.support(&field));
            let separating = separator(&field, &diamond, &collapsed.retained);
            if separating.is_empty() {
                // `Vᵀ` on the carried ratio: the retained loci its diamond reads.
                let reads: Vec<Locus> = diamond
                    .retained(&field)
                    .into_iter()
                    .filter(|locus| collapsed.retained.contains(locus))
                    .collect();
                transposes.push((*id, Transpose::Retained(reads)));
                carried.push(*id);
            } else {
                transposes.push((*id, Transpose::Separator(separating.clone())));
                refused.push((*id, separating));
            }
        }
        // A staged deposit that reaches a released locus is refused with the loci it would reach,
        // and discarded; the others are carried (design (c): `close_aeon` carries every open handle
        // or refuses it).
        let refused_staged: Vec<(StagedId, Vec<Locus>)> = resident
            .staged
            .iter()
            .filter_map(|(id, slot)| {
                let separating: Vec<Locus> = slot
                    .deposit
                    .loci()
                    .into_iter()
                    .filter(|locus| !collapsed.retained.contains(locus))
                    .collect();
                (!separating.is_empty()).then_some((*id, separating))
            })
            .collect();
        // The first law across the collapse: it changes no admitted reading, so the arrived
        // targets read alike unless their own diamond reads a locus it newly released; then the
        // released part is an exchange step.
        let (mut ledger, mut tally, mut charts) = (
            resident.ledger.clone(),
            resident.tally.clone(),
            resident.charts.clone(),
        );
        let arrived = resident.arrived.clone().map(|arrived| Arrived {
            opening: arrived.opening.released(&collapsed.released),
            ..arrived
        });
        if let (Some(arrived), Some(held)) = (&arrived, &resident.arrived) {
            // The ledger holds the reading on the opening before its release, so the diamond that
            // decides whether the collapse moves it is seeded on that opening's support: the motion
            // the release removes may be all that put a ring in it.
            let reads = Diamond::opened(
                &field,
                held.comparison.ratio().phases(),
                &held.opening.support(&field),
            )
                .retained(&field);
            if collapsed.released.iter().any(|locus| reads.contains(locus)) {
                let (reread, readings) = arrived.code_length(&field, &constitution, &mut charts)?;
                tally.read(&readings);
                ledger.release(reread)?;
            }
        }
        let first_law = close_ledger(&mut ledger)?;
        let literal = read_literal(&first_law, &code_length(&Rat::new(
            BigInt::one(),
            BigInt::from(field.alphabet()),
        ))?);
        let opening = resident.aeon.opening.clone();
        let carry_out = resident.current.lift().to_vec();
        let (readings, epochs, closing) =
            aeon_readings(&resident.parametric, &opening, &carry_out)?;
        // Published together.
        resident.constitution = constitution;
        resident.prepared_recorded.invalidate();
        resident.carried = if folded.is_some() { None } else { carry };
        resident.folded = folded;
        resident.carried_error = None;
        resident.forget_kept_reads();
        for (id, _) in &refused {
            resident.pending.remove(id);
        }
        for slot in resident.pending.values_mut() {
            slot.opening = slot.opening.released(&collapsed.released);
        }
        for (id, deposit) in carried_staged {
            if let Some(slot) = resident.staged.get_mut(&id) {
                slot.deposit = deposit;
            }
        }
        for (id, _) in &refused_staged {
            resident.staged.remove(id);
        }
        resident.released_bits += collapsed.bits[0].saturating_sub(collapsed.bits[1]);
        resident.ledger = ledger;
        resident.tally = tally;
        resident.charts = charts;
        resident.arrived = arrived;
        let cells = resident.aeon.cells;
        // A closing crib reads at most the contiguous encoded suffix since the aeon's last residual.
        let closed = resident.aeon.contiguous;
        resident.aeon = AeonState {
            awaiting: false,
            keys_admitted: true,
            opening: carry_out.clone(),
            cells: 0,
            closed,
            contiguous: 0,
        };
        resident.admitted = admitted.to_vec();
        let after = resident.state_bits();
        let boundary = AeonBoundary {
            admitted: admitted.to_vec(),
            collapse: collapsed,
            value_kernel: Component::Absent(
                "the value kernel of a frozen aeon is campaign 3's; campaign 1 aeons all learn",
            ),
            opening,
            carry_out,
            readings: readings.clone(),
            epochs,
            closing,
            cells,
            first_law,
            literal,
            view: Component::Absent(
                "the field's Holarchy glues its rings and contacts at their ports, with no glued cell \
                 complex, so no receiver has regions to view or count; owed with the cellular gluing",
            ),
            carried,
            refused,
            refused_staged,
            state_bits: [before, after],
        };
        let zero_ticks = vec![0u64; field.rings().len()];
        Ok(InteractionReturn {
            forward: Component::Present(boundary),
            pullback: Component::Present(transposes),
            deposit: Component::Absent("the released loci are the boundary's collapse"),
            order: Component::Present(SourceOrder {
                rings: readings,
                cells,
            }),
            phases: Component::Present(admitted.to_vec()),
            receipt: receipt(
                &field,
                &zero_ticks,
                &Rat::one(),
                fold_work,
                ReceiptDetail::Boundary,
            )?,
        }
        .issued::<CloseAeonOperation>()
        .map_err(crate::holon::HolonError::from)?)
    }
}
