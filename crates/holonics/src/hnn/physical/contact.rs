//! The same circuit's complete contact reaction reaches its existing communication boundary.
//!
//! [agent-inferred] A complete source-opened Word executes all its declared ticks. Only after
//! its blind complex boundary is observed may a declared comparison return through that same
//! Word to every reached C/K/D factor. ContactCut transports the actual end at held Cw and charges
//! its work. The returned library HolonState is published into the common Resident; the next
//! existing communicate call consumes that material and carry. No target enters the opening,
//! no source is reinjected at deposition and no coordinate error is replaced by a work residual.

mod cohort;
pub use cohort::{RecordedPhysicalCohortMember, RecordedPhysicalStationCohortReception,
    receive_recorded_physical_cohort_blind, receive_recorded_physical_cohort_stations};

use super::communication::PhysicalBoundary;
use super::PhysicalReceiver;
use crate::hnn::HnnError;
use crate::hnn::constitution::{ContactCandidateScope, Constitution, DepositReading, LinearLocus};
use crate::hnn::field::ConstitutionRead;
use crate::hnn::encoding::Encoded;
use crate::hnn::field::ReceiverDeclaration;
use crate::hnn::chart::Charts;
use crate::hnn::moment::SourceMoment;
use crate::hnn::port::{Deposit, WordReturn};
use crate::hnn::prediction::{DamagedSection, PhysicalRepair, RepairedCell, StationRead, Unresolved};
use crate::hnn::ratio::{FramedTargetRegion, HolonRatio};
use crate::hnn::word::continuation::{ContactCut, ContinuationReceipt, Landing, RecordedSourceOpeningReceipt};
use crate::hnn::port::{IngestReturn, MomentId};
use crate::hnn::word::{ EndChange, FieldBalance, ReceptionCarry, RecordingCarry, RecordingInputKind, RecordingOpening,
    SourceOpeningReceipt, Word, WordBalance};
use crate::hnn::reference::RecordingDeclaration;
use crate::hnn::wave::MatchedWave;
use crate::hnn::word::variation::{ContactVariationAction, HeldContactComparison,
    HeldContactVariation, VariationBudget, VariationReading, ConditionalColumnRealization};
use crate::hnn::word::variation::gain::{ContactStationResponse, StationResponseReading};
use crate::hnn::word::variation::region::{ContactRegionAnswer, ContactRegionIssuance,
    NativeContactDeclaration, NativeContactScope, RegionContactReaction};
use crate::holon::HolonState;
use std::sync::Arc;
use crate::ratio::linear::ExactRatMatrix;
use crate::ratio::Rat;
use num_traits::Zero;

/// A realized panel advances before its native point is published. The backend is
/// usable again only after that SAME passage has been acknowledged by Resident.
/// This covers outer receipt/source/publication errors as well as executor errors.
struct NativeRealizationTransaction<'a> {
    realization: Option<&'a mut dyn ConditionalColumnRealization>,
    armed: bool,
}

impl<'a> NativeRealizationTransaction<'a> {
    fn new(realization: Option<&'a mut dyn ConditionalColumnRealization>) -> Self {
        Self { realization, armed: false }
    }

    fn for_execution(&mut self) -> Option<&mut (dyn ConditionalColumnRealization + 'a)> {
        match self.realization.as_mut() {
            Some(realization) => {
                self.armed = true;
                Some(&mut **realization)
            },
            None => None,
        }
    }

    fn acknowledged(&mut self) { self.armed = false; }

    #[cfg(test)]
    fn check_publication_clock(&self, point: &mut HolonState<ReceptionCarry>) {
        if self.armed && REALIZED_PUBLICATION_CLOCK_MISMATCH.with(|flag| flag.replace(false)) {
            // Exercise the publisher's actual immutable recording-clock refusal,
            // after valid images/ticks and before any Resident publication writes.
            point.configuration.ticks += 1;
        }
    }
}

impl Drop for NativeRealizationTransaction<'_> {
    fn drop(&mut self) {
        if self.armed {
            if let Some(realization) = self.realization.as_mut() { realization.invalidate(); }
        }
    }
}

#[cfg(test)]
std::thread_local! {
    static REALIZED_PUBLICATION_CLOCK_MISMATCH: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

#[cfg(test)]
pub(crate) fn with_realized_publication_clock_mismatch<T>(run: impl FnOnce() -> T) -> T {
    struct Clear;
    impl Drop for Clear {
        fn drop(&mut self) { REALIZED_PUBLICATION_CLOCK_MISMATCH.with(|flag| flag.set(false)); }
    }
    REALIZED_PUBLICATION_CLOCK_MISMATCH.with(|flag| assert!(!flag.replace(true)));
    let _clear = Clear;
    run()
}

/// The observed full consequence and its receiving partition. Prefix cells remain unclamped
/// by the comparison: they certify the producing source, not an additional desired answer.
pub struct ContactObservation {
    pub observed: Encoded,
    pub compared: Vec<bool>,
}

/// An ephemeral reached adjoint and actual finite material/work return, never resident history.
#[derive(Debug)]
pub struct ContactPublication {
    pub ratio: HolonRatio,
    pub pullback: WordReturn,
    /// The actual reached comparison return consumed by this deposition, exposed transiently
    /// so its direction/energy can be joined to the scale, certified step and applied factor.
    /// Neither this return nor its producing Word is installed in the common resident.
    pub comparison_return: Deposit,
    /// `stepped` includes normalization-statistic coordinates. Physical factor movement is
    /// the actual finite differences in `continuation.material`, not that aggregate count.
    pub publication: DepositReading,
    pub continuation: ContinuationReceipt,
    /// [agent-inferred, October 9; the medium-of-joints record §7] The finite-decrease landing
    /// this comparison issued: its declared exponents, its transient candidate's re-read (`L′`,
    /// `X′`, the candidate `θ′`, its committed reach) and the admission or its typed refusal, a
    /// measured outcome either way. When admitted, `publication` is the declared candidate's and
    /// `continuation.landing` carries `e = candidate_end − held`; when refused, including the
    /// post-admission refusal of the candidate's continuation (`LandingRefusal::Continuation`), the
    /// continuation is the certified one exactly as before. `ratio` is the producing comparison
    /// (`L`, `X`).
    pub landing: Landing,
}

/// The reached current+delayed covector's actual native material return. The existing loaded
/// ray, joint proposal and storage gates admit this supplied direction; they do not bound the
/// old trajectory's second variation or prove historical score decrease. The explicit P=I
/// identifies the realized applied-factor-translation action, not the learner-policy derivative.
#[derive(Debug)]
pub struct HeldContactPublication {
    pub comparison_return: Deposit,
    pub publication: DepositReading,
    pub continuation: ContinuationReceipt,
    pub parameter_transport: ExactRatMatrix,
    pub rebase: VariationReading,
    /// Actual applied observer movement on the same producing station features and clocks.
    /// Normal-law statistics or a changed commit alone are not observer movement.
    pub receiving: Option<ReceivingMaterialMove>,
    /// Provenance and selector grade for a charted/recorded conditional candidate, retained even
    /// when the comparison radii are zero. This scope does not claim a native finite-ray decrease.
    pub contact_candidate_scope: Option<ContactCandidateScope>,
}

/// A declared fixed applied receiving-map translation, separate from canonical physical work.
/// `reading_changes[j] = (R_after-R_before) feature[j]` uses the actual comparison's rotated
/// anchor at its actual clock. It does not substitute a later contact response for that feature.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReceivingMaterialMove {
    pub receiver: usize,
    pub station_ticks: Vec<usize>,
    pub before: ExactRatMatrix,
    pub after: ExactRatMatrix,
    pub difference: ExactRatMatrix,
    pub features: Vec<Vec<Rat>>,
    pub reading_changes: Vec<Vec<Rat>>,
}

impl ReceivingMaterialMove {
    pub fn moved(&self) -> bool {
        self.difference.entries().iter().any(|entry| !entry.is_zero())
    }

    fn of(
        producing: &Constitution,
        successor: &Constitution,
        deposit: &Deposit,
        receiver: usize,
        station_ticks: Vec<usize>,
    ) -> Result<Option<Self>, HnnError> {
        let Some(step) = deposit.linear().iter().find(|step|
            step.locus == LinearLocus::Receiving(receiver)) else { return Ok(None); };
        let before = producing.receiving_map(receiver).ok_or(HnnError::MissingReceivingMap { ring: receiver })?;
        let after = successor.receiving_map(receiver).ok_or(HnnError::MissingReceivingMap { ring: receiver })?;
        if station_ticks.len() != step.samples.len()
            || before.rows() != after.rows() || before.columns() != after.columns()
        {
            return Err(HnnError::Unadmitted {
                reason: "the observer movement keeps its actual producing sample clocks and same-shaped map",
            });
        }
        let difference = after.subtract(before)?;
        let features: Vec<_> = step.samples.iter().map(|sample| sample.feature.clone()).collect();
        let reading_changes = features.iter().map(|feature| {
            let change = difference.apply(feature)?;
            let old = before.apply(feature)?;
            let new = after.apply(feature)?;
            if new.iter().zip(&old).map(|(new, old)| new-old).collect::<Vec<_>>() != change {
                return Err(HnnError::Realization {
                    what: "the applied observer map changes its same-clock reading by its actual translation",
                });
            }
            Ok(change)
        }).collect::<Result<_, HnnError>>()?;
        Ok(Some(Self { receiver, station_ticks, before: before.clone(), after: after.clone(),
            difference, features, reading_changes }))
    }
}

/// Whole blind communication, then the comparison and the actual current it leaves behind.
/// `blind_carry` belongs to the forward receipt; `carry` may include the held-momentum material
/// reaction. The complex boundary is unchanged by any subsequent observation.
#[derive(Debug)]
pub struct ContactCommunication {
    pub boundary: PhysicalBoundary,
    pub opening: SourceOpeningReceipt,
    /// Actual opening split work on a charted recorded Word; zero on the exact native route.
    pub opening_split: Rat,
    pub opening_error: Option<EndChange>,
    pub balances: crate::hnn::word::kept::Kept<FieldBalance>,
    pub word: WordBalance,
    pub blind_carry: ReceptionCarry,
    pub carry: ReceptionCarry,
    /// The exterior recording at the blind end and the published end. Contact publication keeps
    /// these equal; every value includes its actual port law, clock, state and rate remainders.
    pub blind_recording: Option<RecordingCarry>,
    pub recording: Option<RecordingCarry>,
    /// Optional transient returns are indirect: an absent comparison must not
    /// reserve its complete native payload in every blind receipt/caller frame.
    pub comparison: Result<Option<Box<ContactPublication>>, HnnError>,
    /// Opt-in continuing-material full differential at the actually producing material.
    pub held_comparison: Result<Option<Box<HeldContactComparison>>, HnnError>,
    pub held_publication: Result<Option<Box<HeldContactPublication>>, HnnError>,
    /// Actual transient raw-factor station matrix, independent of local RHS gain bounds.
    pub station_response: Option<ContactStationResponse>,
    pub compared_response: Option<StationResponseReading>,
    /// Each actual station's rotated anchor, in the same producing receiver frame as its
    /// logit series. These are transient readings, not source-storage sensitivity columns.
    pub station_features: Vec<Vec<Rat>>,
    /// A sparse answer's actual original packet span and receiving partition, when issued.
    pub region: Option<RecordedRegionSelection>,
    /// Observer/read rejection after a completed admitted native passage. It is NoScore;
    /// physical/J admission failure remains the outer error and is never relabelled here.
    pub observer_refusal: Option<HnnError>,
    pub recorded_input: Option<RecordedPassageScope>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecordedPassageScope {
    pub kind: RecordingInputKind,
    pub ticks: std::ops::Range<usize>,
    pub supplied_samples: Option<std::ops::Range<usize>>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecordedRegionSelection {
    pub occurrences: std::ops::Range<usize>,
    pub delivered_extent: usize,
    pub observed: Vec<bool>,
    pub compared: Vec<bool>,
    pub station_ticks: Vec<usize>,
}

/// The actual blind native boundary and its issuing Word/run relation. No constructor lets a
/// caller replace the issuer. A target region is answered only after these pressure ticks ran.
pub struct RecordedRegionBoundary<'a, 'c> {
    boundary: &'a PhysicalBoundary,
    issuer: &'a ContactRegionIssuance<'c>,
}

impl RecordedRegionBoundary<'_, '_> {
    pub fn boundary(&self) -> &PhysicalBoundary { self.boundary }
    pub fn declaration(&self) -> &NativeContactDeclaration { self.issuer.declaration() }
    pub fn scope(&self) -> &NativeContactScope { self.issuer.scope() }

    pub fn answer<'t>(
        &self, region: FramedTargetRegion<'t>, compared: Vec<bool>,
    ) -> Result<RecordedRegionAnswer<'t>, HnnError> {
        let selection = RecordedRegionSelection {
            occurrences: region.occurrences(), delivered_extent: region.delivered_extent(),
            observed: region.observations().iter().map(Option::is_some).collect(),
            compared: compared.clone(), station_ticks: self.scope().station_ticks().to_vec(),
        };
        Ok(RecordedRegionAnswer { answered: self.issuer.answer(region, compared)?, selection })
    }
}

/// An answer to the exact adapter issuance, with no public constructor or cloning authority.
pub struct RecordedRegionAnswer<'t> {
    answered: ContactRegionAnswer<'t>,
    selection: RecordedRegionSelection,
}

enum ContactObservationKind<'o, 't> {
    Whole(Box<dyn FnOnce(&PhysicalBoundary) -> Option<ContactObservation> + 'o>),
    Region(Box<dyn FnOnce(&RecordedRegionBoundary<'_, '_>)
        -> Result<Option<RecordedRegionAnswer<'t>>, HnnError> + 'o>),
}

enum NativeContactReaction {
    Whole(ContactCut, Deposit),
    Region(RegionContactReaction),
}

/// Keep the optional observed return's workspace off the blind Word opening's
/// call chain. This transfers the same operands and transaction guard exactly
/// once; it changes no admission, numerical law, publication or test stack size.
/// Agent-inferred from the measured default-stack cohort fault and the earlier
/// coupled station repair, recorded on October 13.
#[inline(never)]
fn complete_contact_observation(
    observe: impl FnOnce() -> Result<ContactPassage, HnnError>,
) -> Result<ContactPassage, HnnError> {
    observe()
}

impl ContactCommunication {
    pub fn closes(&self) -> bool {
        (&self.opening.after - &self.opening.before + &self.opening_split
            == &self.opening.imposed - &self.opening.absorbed) && self.word.closes()
            && self.balances.closes()
            && self.comparison.as_ref().ok().and_then(|p| p.as_ref()).is_none_or(|p| {
                &p.continuation.committed - &p.continuation.before == p.continuation.deposition_work
                    && &p.continuation.opening - &p.continuation.committed == p.continuation.opening_difference
            })
            && self.held_publication.as_ref().ok().and_then(|p| p.as_ref()).is_none_or(|p| {
                &p.continuation.committed - &p.continuation.before == p.continuation.deposition_work
                    && &p.continuation.opening - &p.continuation.committed == p.continuation.opening_difference
                    && p.rebase.next_tick==self.carry.ticks
            })
    }
}

/// A named forward-only recorded Word: no station observation, comparison callback or issued
/// contact cut exists. The actual medium and every carried contact column remain admitted for
/// future receptions. Work/counter readings describe only what this path actually consumed.
#[derive(Debug)]
pub struct RecordedContactBlindReception {
    pub opening: SourceOpeningReceipt,
    pub opening_split: Rat,
    pub opening_error: Option<EndChange>,
    pub balances: crate::hnn::word::kept::Kept<FieldBalance>,
    pub word: WordBalance,
    pub carry: ReceptionCarry,
    pub recording: RecordingCarry,
    pub variation: VariationReading,
    pub full_ticks: usize,
    pub input: RecordedPassageScope,
}

/// The actual source intake and its separately named zero-pressure, zero-crossing opening.
/// The returned source handle names the one present moment; no received passage is retained.
#[derive(Debug)]
pub struct RecordedSourceIngressReceipt {
    pub moment: MomentId,
    pub ingested: IngestReturn,
    pub opening: RecordedSourceOpeningReceipt,
    /// None is an unavailable/explicitly ended response scope, never a zero historical gradient.
    pub variation: Option<VariationReading>,
    /// Source-plane codec fibre discarded/replaced by this actual source projection.
    /// Interior contact solve feedback continues separately; no World tick is taken.
    pub projected_world_boundary: Option<crate::hnn::word::SourceBoundaryCarry>,
}

impl RecordedContactBlindReception {
    pub fn closes(&self) -> bool {
        &self.opening.after - &self.opening.before + &self.opening_split
            == &self.opening.imposed - &self.opening.absorbed
            && self.word.closes() && self.balances.closes()
            && self.carry.ticks == self.recording.ticks()
            && self.variation.next_tick == self.carry.ticks
    }
}

enum ContactPassage {
    // These are transient receipts. Keeping both private alternatives indirect
    // prevents an unused communication from enlarging every blind return frame.
    Communicated(Box<ContactCommunication>),
    Blind(Box<RecordedContactBlindReception>),
}

impl ContactPassage {
    fn communicated(self) -> Result<ContactCommunication, HnnError> {
        match self {
            Self::Communicated(receipt) => Ok(*receipt),
            Self::Blind(_) => Err(HnnError::Realization { what: "the named communicating return" }),
        }
    }
}

/// A finite supplied pressure span for the named complete-full-tick consumer. Fetch boundaries
/// never choose ticks or receiving sections: this consumer consumes exactly the declared section.
struct RecordedContactInput<'w> {
    drive: RecordedContactDrive<'w>,
    bind: Option<RecordingDeclaration>,
    begin: Option<VariationBudget>,
}

enum RecordedContactDrive<'w> {
    Supplied { wave: &'w MatchedWave, from: usize },
    FreeTermination,
}

impl<'w> RecordedContactInput<'w> {
    fn supplied(wave: &'w MatchedWave, from: usize, bind: Option<RecordingDeclaration>,
        begin: Option<VariationBudget>) -> Self {
        Self { drive: RecordedContactDrive::Supplied { wave, from }, bind, begin }
    }
    fn kind(&self) -> RecordingInputKind {
        match self.drive { RecordedContactDrive::Supplied { .. } => RecordingInputKind::SuppliedPressure,
            RecordedContactDrive::FreeTermination => RecordingInputKind::FreeTermination }
    }
    fn scope(&self, opened_at: usize, ticks: usize) -> RecordedPassageScope {
        RecordedPassageScope { kind: self.kind(), ticks: opened_at..opened_at + ticks,
            supplied_samples: match self.drive {
                RecordedContactDrive::Supplied { from, .. } => Some(from..from + ticks),
                RecordedContactDrive::FreeTermination => None,
            } }
    }
}

impl PhysicalReceiver<'_> {
    pub fn begin_held_contact_variation(&mut self, budget:VariationBudget) -> Result<VariationReading,HnnError> {
        self.resident.begin_held_contact_variation(budget)
    }

    pub fn begin_continuing_contact_variation(&mut self,budget:VariationBudget) -> Result<VariationReading,HnnError> {
        self.resident.begin_continuing_contact_variation(budget)
    }

    pub fn end_held_contact_variation(&mut self) -> Option<VariationReading> {
        self.resident.end_held_contact_variation()
    }

    pub fn begin_recorded_contact_translation_scope(&mut self, budget: VariationBudget)
        -> Result<VariationReading, HnnError>
    {
        self.resident.begin_recorded_contact_translation_scope(budget)
    }

    /// Declare a finite differential representation at the actual recorded current.
    /// The dimensionless grain scales native reference units; the full shaped envelopes
    /// bound error only. Source, material, primal, recording and physical clocks continue
    /// unchanged. This declaration is admitted once and cannot narrow an existing radius.
    pub fn declare_finite_contact_error_future(
        &mut self,
        differential_grain: Rat,
        envelopes: Vec<EndChange>,
    ) -> Result<VariationReading, HnnError> {
        self.resident.declare_finite_contact_error_future(differential_grain, envelopes)
    }

    pub fn declare_finite_contact_error_box(&mut self, grain: Rat, radius: Rat)
        -> Result<VariationReading, HnnError>
    {
        self.resident.declare_finite_contact_error_box(grain, radius)
    }

    /// A declared Field receiver observes a full-tick native passage, then optionally changes
    /// reached C/K/D through the existing contact return. The later communication is the ordinary
    /// receiver of the same common resident, not another contact experiment or saved Word.
    pub fn communicate_contact(
        &mut self,
        source: &Encoded,
        receiver: &ReceiverDeclaration,
        observation: impl FnOnce(&PhysicalBoundary) -> Option<ContactObservation>,
    ) -> Result<ContactCommunication, HnnError> {
        self.communicate_contact_on(source, receiver, None, false,
            Some(ContactObservationKind::Whole(Box::new(observation))))?.communicated()
    }

    /// Continue the common recorded medium through complete full ticks, carrying the executed
    /// contact variation to its comparison and publication. The pressure span supplies every hop,
    /// including the final hop; the phased `forward_recorded` last-junction law is a distinct
    /// consumer and cannot issue this full-tick cut. Zero supplied pressure still runs the full
    /// evolving medium. A recording binds once and thereafter uses the Resident's own carry.
    /// `begin` declares the bounded contact-column future at the first actual unrun producer;
    /// a later call supplies `None` and cannot reset its accumulated columns or budget. An empty
    /// encoded source preserves its chart and permits an acoustic-only arrival.
    #[allow(clippy::too_many_arguments)]
    pub fn communicate_recorded_contact(
        &mut self,
        source: &Encoded,
        receiver: &ReceiverDeclaration,
        wave: &MatchedWave,
        from: usize,
        bind: Option<RecordingDeclaration>,
        begin: Option<VariationBudget>,
        observation: impl FnOnce(&PhysicalBoundary) -> Option<ContactObservation>,
    ) -> Result<ContactCommunication, HnnError> {
        self.communicate_contact_on(source, receiver,
            Some(RecordedContactInput::supplied(wave, from, bind, begin)), false,
            Some(ContactObservationKind::Whole(Box::new(observation))))?.communicated()
    }

    /// Receive the same declared full-tick recording and carry J, with no observation of this
    /// Word and therefore no O/station-response population. This is selected by the admitted
    /// future, never by a target or by the values the current Word might have read. A later
    /// communicating Word consumes all its carried columns in the usual current+carried return.
    #[allow(clippy::too_many_arguments)]
    pub fn receive_recorded_contact_blind(
        &mut self,
        source: &Encoded,
        receiver: &ReceiverDeclaration,
        wave: &MatchedWave,
        from: usize,
        bind: Option<RecordingDeclaration>,
        begin: Option<VariationBudget>,
    ) -> Result<RecordedContactBlindReception, HnnError> {
        let receipt = self.communicate_contact_on(source, receiver,
            Some(RecordedContactInput::supplied(wave, from, bind, begin)),
            false, None)?;
        match receipt {
            ContactPassage::Blind(receipt) => Ok(*receipt),
            ContactPassage::Communicated(_) => Err(HnnError::Realization {
                what: "the named blind recorded return carries no observation",
            }),
        }
    }

    /// Impose the actual consumed source prefix at its reached Current, without a pressure
    /// tick, comparison or deposit. All source owners, the canonical physical point and its
    /// projected contact columns are prepared before the one native publication.
    pub fn ingest_recorded_contact_source(
        &mut self,
        moment: Option<&MomentId>,
        cells: &Encoded,
    ) -> Result<RecordedSourceIngressReceipt, HnnError> {
        self.resident.admit_recorded_ingress_current()?;
        let before = self.resident.carried().cloned().ok_or(HnnError::Unadmitted {
            reason: "native recorded source ingress has an actual carried physical point",
        })?;
        let recording = self.resident.recording().cloned().ok_or(HnnError::Unadmitted {
            reason: "native source ingress preserves an already bound recording",
        })?;
        let held = self.resident.held_contact_variation().cloned();
        let stage = self.resident.prepare_recorded_source_ingress(moment, cells)?;
        let mut charts = self.resident.reception_charts();
        let mut prepared = self.resident.reception_prepared_operands();
        // Read the actual old coefficient view without imposing a source or advancing it.
        let old_source = Arc::new(SourceMoment::open_with(self.field, self.resident.current(),
            self.resident.constitution())?);
        let (before_word, _) = Word::continue_source_received_recorded_prepared(self.field,
            self.resident.constitution(), self.resident.current(), old_source, &mut charts,
            &before, &recording, &mut prepared)?;
        let before_operands = before_word.operands().clone();
        let (word, opening) = Word::open_source_received_recorded_point_prepared(self.field,
            self.resident.constitution(), stage.current(), Arc::new(stage.moment().clone()),
            &mut charts, &crate::hnn::word::WordOpening::Received {
                carry: before.clone(), absorption: crate::hnn::word::Absorption::Nothing,
            }, RecordingOpening::Continue(&recording), &mut prepared)?;
        crate::hnn::word::variation::admit_recorded_source_coefficients(&before_operands, word.operands())?;
        let next = held.map(|held| held.entered_source_opening(&before, &before_operands, &word,
            &opening.admitted, &opening.canonical, &recording)).transpose()?;
        let projected_world_boundary=self.resident.participating_world()
            .and_then(|world|world.source_boundary()).cloned();
        let boundary=projected_world_boundary.as_ref().map(|old|word.source_boundary_carry(old.ring())).transpose()?;
        let receipt = RecordedSourceIngressReceipt {
            moment: stage.id(), ingested: stage.ingested().clone(),
            opening, variation: next.as_ref().map(|held| held.reading().clone()),projected_world_boundary,
        };
        let chart = cells.part(0..0)?;
        self.resident.publish_recorded_source_ingress_on(stage, receipt.opening.canonical.clone(),
            receipt.opening.recording.clone(), charts, prepared, next, &chart,boundary)?;
        Ok(receipt)
    }

    /// Continue pressure on the source/current actually published by native ingress. No empty
    /// moment is opened and no source storage is projected or reimposed between these Words.
    pub fn communicate_recorded_contact_continuing(
        &mut self,
        chart: &Encoded,
        receiver: &ReceiverDeclaration,
        wave: &MatchedWave,
        from: usize,
        observation: impl FnOnce(&PhysicalBoundary) -> Option<ContactObservation>,
    ) -> Result<ContactCommunication, HnnError> {
        self.communicate_contact_on(chart, receiver,
            Some(RecordedContactInput::supplied(wave, from, None, None)), true,
            Some(ContactObservationKind::Whole(Box::new(observation))))?.communicated()
    }

    pub fn communicate_recorded_contact_continuing_with_realization(
        &mut self, chart: &Encoded, receiver: &ReceiverDeclaration, wave: &MatchedWave,
        from: usize, realization: &mut dyn ConditionalColumnRealization,
        observation: impl FnOnce(&PhysicalBoundary) -> Option<ContactObservation>,
    ) -> Result<ContactCommunication, HnnError> {
        self.communicate_contact_realized_on(chart, receiver,
            Some(RecordedContactInput::supplied(wave, from, None, None)), true,
            Some(ContactObservationKind::Whole(Box::new(observation))), Some(realization))?.communicated()
    }

    /// The same bound-source pressure continuation without observing or comparing this Word.
    pub fn receive_recorded_contact_continuing_blind(
        &mut self,
        chart: &Encoded,
        receiver: &ReceiverDeclaration,
        wave: &MatchedWave,
        from: usize,
    ) -> Result<RecordedContactBlindReception, HnnError> {
        match self.communicate_contact_on(chart, receiver,
            Some(RecordedContactInput::supplied(wave, from, None, None)), true,
            None)? {
            ContactPassage::Blind(receipt) => Ok(*receipt),
            ContactPassage::Communicated(_) => Err(HnnError::Realization {
                what: "the bound blind recorded return carries no observation",
            }),
        }
    }

    /// Observe an actual packet region through this complete pressure Word's own issuance.
    /// The first sparse source-imposition scope is empty; no tail labels or pressures are made.
    #[allow(clippy::too_many_arguments)]
    pub fn communicate_recorded_contact_region<'t>(
        &mut self,
        chart: &Encoded,
        receiver: &ReceiverDeclaration,
        wave: &MatchedWave,
        from: usize,
        bind: Option<RecordingDeclaration>,
        begin: Option<VariationBudget>,
        observation: impl FnOnce(&RecordedRegionBoundary<'_, '_>)
            -> Result<Option<RecordedRegionAnswer<'t>>, HnnError>,
    ) -> Result<ContactCommunication, HnnError> {
        self.communicate_contact_on(chart, receiver,
            Some(RecordedContactInput::supplied(wave, from, bind, begin)), false,
            Some(ContactObservationKind::Region(Box::new(observation))))?.communicated()
    }

    /// The same issued sparse observation on the source/current published by native ingress.
    pub fn communicate_recorded_contact_region_continuing<'t>(
        &mut self,
        chart: &Encoded,
        receiver: &ReceiverDeclaration,
        wave: &MatchedWave,
        from: usize,
        observation: impl FnOnce(&RecordedRegionBoundary<'_, '_>)
            -> Result<Option<RecordedRegionAnswer<'t>>, HnnError>,
    ) -> Result<ContactCommunication, HnnError> {
        self.communicate_contact_on(chart, receiver,
            Some(RecordedContactInput::supplied(wave, from, None, None)), true,
            Some(ContactObservationKind::Region(Box::new(observation))))?.communicated()
    }

    /// The SAME native region/comparison/publication with an explicitly selected finite
    /// column realization. The finite policy must already be installed at this source-bound
    /// point. A device refusal is a native transport refusal, never a host fallback.
    pub fn communicate_recorded_contact_region_continuing_with_realization<'t>(
        &mut self, chart: &Encoded, receiver: &ReceiverDeclaration, wave: &MatchedWave,
        from: usize, realization: &mut dyn ConditionalColumnRealization,
        observation: impl FnOnce(&RecordedRegionBoundary<'_, '_>)
            -> Result<Option<RecordedRegionAnswer<'t>>, HnnError>,
    ) -> Result<ContactCommunication, HnnError> {
        self.communicate_contact_realized_on(chart, receiver,
            Some(RecordedContactInput::supplied(wave, from, None, None)), true,
            Some(ContactObservationKind::Region(Box::new(observation))), Some(realization))?.communicated()
    }

    pub fn communicate_recorded_contact_region_free_with_realization<'t>(
        &mut self, chart: &Encoded, receiver: &ReceiverDeclaration,
        realization: &mut dyn ConditionalColumnRealization,
        observation: impl FnOnce(&RecordedRegionBoundary<'_, '_>)
            -> Result<Option<RecordedRegionAnswer<'t>>, HnnError>,
    ) -> Result<ContactCommunication, HnnError> {
        self.communicate_contact_realized_on(chart, receiver,
            Some(RecordedContactInput { drive: RecordedContactDrive::FreeTermination,
                bind: None, begin: None }), true,
            Some(ContactObservationKind::Region(Box::new(observation))), Some(realization))?.communicated()
    }

    pub fn receive_recorded_contact_continuing_blind_with_realization(
        &mut self, chart: &Encoded, receiver: &ReceiverDeclaration, wave: &MatchedWave,
        from: usize, realization: &mut dyn ConditionalColumnRealization,
    ) -> Result<RecordedContactBlindReception, HnnError> {
        match self.communicate_contact_realized_on(chart, receiver,
            Some(RecordedContactInput::supplied(wave, from, None, None)), true,
            None, Some(realization))? {
            ContactPassage::Blind(receipt) => Ok(*receipt),
            ContactPassage::Communicated(_) => Err(HnnError::Realization {
                what: "a realized blind passage carries no observation",
            }),
        }
    }

    pub fn receive_recorded_contact_free_with_realization(
        &mut self, chart: &Encoded, receiver: &ReceiverDeclaration,
        realization: &mut dyn ConditionalColumnRealization,
    ) -> Result<RecordedContactBlindReception, HnnError> {
        match self.communicate_contact_realized_on(chart, receiver,
            Some(RecordedContactInput { drive: RecordedContactDrive::FreeTermination,
                bind: None, begin: None }), true, None, Some(realization))? {
            ContactPassage::Blind(receipt) => Ok(*receipt),
            ContactPassage::Communicated(_) => Err(HnnError::Realization {
                what: "a realized free blind passage carries no observation",
            }),
        }
    }

    /// Observe a new actual complete Word on the explicitly connected matched termination.
    /// It fetches no amplitude and continues the present source without projection/imposition.
    pub fn communicate_recorded_contact_region_free<'t>(
        &mut self, chart: &Encoded, receiver: &ReceiverDeclaration,
        observation: impl FnOnce(&RecordedRegionBoundary<'_, '_>)
            -> Result<Option<RecordedRegionAnswer<'t>>, HnnError>,
    ) -> Result<ContactCommunication, HnnError> {
        self.communicate_contact_on(chart, receiver,
            Some(RecordedContactInput { drive: RecordedContactDrive::FreeTermination,
                bind: None, begin: None }), true,
            Some(ContactObservationKind::Region(Box::new(observation))))?.communicated()
    }

    pub fn receive_recorded_contact_free(
        &mut self, chart: &Encoded, receiver: &ReceiverDeclaration,
    ) -> Result<RecordedContactBlindReception, HnnError> {
        match self.communicate_contact_on(chart, receiver,
            Some(RecordedContactInput { drive: RecordedContactDrive::FreeTermination,
                bind: None, begin: None }), true, None)? {
            ContactPassage::Blind(receipt) => Ok(*receipt),
            ContactPassage::Communicated(_) => Err(HnnError::Realization {
                what: "the matched-termination blind return carries no observation",
            }),
        }
    }

    /// Consume the receiver's actual declaration through this view's existing DeclaringFace.
    /// A backing-input adapter uses this count to fetch a complete logical Word. It introduces
    /// no new phase declaration, physical section or target-dependent choice; equal producing
    /// material/current reuse the same checked family that reception itself consumes.
    pub fn declared_contact_steps(&mut self, receiver: &ReceiverDeclaration) -> Result<usize, HnnError> {
        self.resident.admit_recorded_contact_current()?;
        if !self.field.receivers().contains(receiver) {
            return Err(HnnError::Unadmitted {
                reason: "the contact step count belongs to an actually declared Field receiver",
            });
        }
        Ok(self.declaring.declare(self.resident.constitution(), self.resident.current(), receiver)?
            .0.junction_steps())
    }

    fn communicate_contact_on(
        &mut self,
        source: &Encoded,
        receiver: &ReceiverDeclaration,
        recorded: Option<RecordedContactInput<'_>>,
        continuing_source: bool,
        observation: Option<ContactObservationKind<'_, '_>>,
    ) -> Result<ContactPassage, HnnError> {
        self.communicate_contact_realized_on(source, receiver, recorded, continuing_source,
            observation, None)
    }

    fn communicate_contact_realized_on(
        &mut self, source: &Encoded, receiver: &ReceiverDeclaration,
        recorded: Option<RecordedContactInput<'_>>, continuing_source: bool,
        observation: Option<ContactObservationKind<'_, '_>>,
        realization: Option<&mut dyn ConditionalColumnRealization>,
    ) -> Result<ContactPassage, HnnError> {
        if recorded.is_some() {
            self.resident.admit_recorded_contact_current()?;
        } else {
            self.resident.admit_no_participating_world()?;
            self.resident.admit_exact_current_point()?;
        }
        if !continuing_source && self.resident.has_bound_recorded_source() {
            return Err(HnnError::Unadmitted {
                reason: "fresh recorded source imposition requires explicit forgetting of the bound source future",
            });
        }
        if matches!(observation.as_ref(), Some(ContactObservationKind::Region(_)))
            && (recorded.is_none() || !source.is_empty())
        {
            return Err(HnnError::Unadmitted {
                reason: "the native sparse recorded consumer has an empty symbolic source boundary",
            });
        }
        let mut held = self.resident.held_contact_variation().cloned();
        if realization.is_some() && (!continuing_source || recorded.is_none()
            || held.as_ref().is_none_or(|j| j.finite_error_future().is_none())) {
            return Err(HnnError::Unadmitted {
                reason: "the realized recorded consumer continues an already declared source-bound finite differential",
            });
        }
        if continuing_source && (recorded.is_none() || !source.is_empty()) {
            return Err(HnnError::Unadmitted {
                reason: "a bound recorded pressure continuation supplies its empty producing chart, not a fresh symbolic imposition",
            });
        }
        if let Some(input) = &recorded {
            if input.begin.is_some() == held.is_some() {
                return Err(HnnError::Unadmitted {
                    reason: "recorded contact columns begin once on actual executed operands, then continue without a new budget",
                });
            }
        }
        let old_recording = self.resident.recording().cloned();
        let recording = recorded.as_ref().map(|input| match (&old_recording, input.bind) {
            (Some(carry), None) => Ok(RecordingOpening::Continue(carry)),
            (None, Some(bind)) => Ok(RecordingOpening::Bind {
                ring: bind.ring, coordinate: bind.coordinate, lattice: bind.lattice,
            }),
            _ => Err(HnnError::Unadmitted {
                reason: "a recorded contact passage binds once and then continues its own Resident recording",
            }),
        }).transpose()?;
        let recorded_ring = recording.map(|recording| match recording {
            RecordingOpening::Bind { ring, .. } => ring,
            RecordingOpening::Continue(carry) => carry.ring(),
        });
        let first = source.len();
        if (first == 0 && recorded.is_none()) || first >= receiver.aperture {
            return Err(HnnError::Unadmitted {
                reason: "a complete contact communication needs source and future receiving stations",
            });
        }
        let receiver_index = self.field.receivers().iter().position(|r| r == receiver)
            .ok_or(HnnError::Unadmitted {
                reason: "the native contact return consumes an actually declared Field receiver",
            })?;
        let runs = if source.is_empty() { Vec::new() } else { vec![(0, source.clone())] };
        let section = DamagedSection::of_runs(receiver.aperture, source, runs)?;
        self.resident.admit_receiving_chart(section.chart())?;
        let (phases, _) = self.declaring.declare(
            self.resident.constitution(), self.resident.current(), receiver)?;
        if recorded.is_some() && source.is_empty() {
            section.admit_empty_recorded(self.field, self.resident.constitution(), &phases)?;
        } else {
            section.admit(self.field, self.resident.constitution(), &phases)?;
        }
        if let Some(input) = &recorded {
            if let RecordedContactDrive::Supplied { wave, from } = input.drive {
            let end = from.checked_add(phases.junction_steps()).ok_or(HnnError::CountOverflow)?;
            if end > wave.len() {
                return Err(HnnError::Wave {
                    what: "every pressure of the complete-full-tick recorded contact section",
                });
            }
            }
        }
        let mut moment = if continuing_source {
            self.resident.recorded_continuation_source()?.clone()
        } else {
            SourceMoment::open_with(self.field, self.resident.current(), self.resident.constitution())?
        };
        let placed = section.placed();
        // An empty recorded boundary imposes no symbolic station or selective source tick.
        // Keep its fresh moment at the contemporary source lifts. Calling station_section even
        // with all holes would assert a hypothetical class-independent unit clock on every
        // nonrecorded source. Actual occurrences still owe that owner's complete clock guard.
        if !continuing_source && placed.iter().any(Option::is_some) {
            for &g in self.field.sources() {
                if Some(g) == recorded_ring { continue; }
                moment = moment.station_section(self.field, self.resident.current(), g, &placed)?;
            }
        }
        let moment = Arc::new(moment);
        // The opening this Word opens at. The Word records it (`opened_on`), and the landing re-reads
        // only that same value.
        let reception = self.resident.reception_opening();
        let mut opening_charts = self.resident.reception_charts();
        let mut prepared = self.resident.reception_prepared_operands();
        let prepared_material = self.resident.constitution().clone();
        let (word, opening, opening_split, opening_error) = match recording {
            Some(recording) => {
                if continuing_source {
                    let carry = self.resident.carried().ok_or(HnnError::Unadmitted {
                        reason: "bound recorded pressure continues its actual native point",
                    })?;
                    let RecordingOpening::Continue(recording) = recording else {
                        return Err(HnnError::Unadmitted {
                            reason: "bound recorded pressure keeps its already admitted recording",
                        });
                    };
                    let (word, opened) = Word::continue_source_received_recorded_prepared(self.field,
                        self.resident.constitution(), self.resident.current(), moment.clone(),
                        &mut opening_charts, carry, recording, &mut prepared)?;
                    (word, opened.source.source, opened.source.split, Some(opened.source.error))
                } else {
                    let (word, opened) = Word::open_source_received_recorded_prepared(self.field,
                        self.resident.constitution(), self.resident.current(), moment.clone(),
                        &mut opening_charts, &reception, recording, &mut prepared)?;
                    (word, opened.source, opened.split, Some(opened.error))
                }
            },
            None => {
                let (word, opened) = Word::open_source_exact_received(self.field,
                    self.resident.constitution(), self.resident.current(), moment.clone(), &reception)?;
                (word, opened, Rat::zero(), None)
            },
        };
        // With a held variation the comparison returns through the live columns and the stations are
        // read in the live tick, so the Word keeps no per-tick record (`Word::without_record`).
        // Without one, an observed comparison returns through the reverse sweep, which reads it.
        let mut word = if recorded.is_none() && held.is_some() && !self.record_held {
            word.without_record()?
        } else { word };
        if recorded.as_ref().is_some_and(|input| input.kind() == RecordingInputKind::FreeTermination) {
            word.declare_recorded_free_termination()?;
        }
        if let Some(budget) = recorded.as_ref().and_then(|input| input.begin) {
            held = Some(HeldContactVariation::begin_on_word(&word, budget,
                ContactVariationAction::RealizedFactorTranslation)?);
        }
        let opened_at = word.opened_at();
        let mut held_opening = held.as_ref().map(|j| {
            j.admit_ticks(phases.junction_steps())?;
            j.opened(&word)
        }).transpose()?;
        let mut realization = NativeRealizationTransaction::new(realization);
        if observation.is_none() {
            let input = recorded.as_ref().ok_or(HnnError::Unadmitted {
                reason: "the blind native contact path has an actual recorded pressure law",
            })?;
            let held = held.as_ref().ok_or(HnnError::Unadmitted {
                reason: "the blind recorded passage carries its admitted contact variation",
            })?;
            let opened = held_opening.as_ref().expect("the admitted blind opening");
            let next = if let Some(realization) = realization.for_execution() {
                let drive = match input.drive {
                    RecordedContactDrive::Supplied { wave, from } => Some((wave, from)),
                    RecordedContactDrive::FreeTermination => None,
                };
                held.run_recorded_tick_only_realized(&mut word, phases.junction_steps(), &phases, opened,
                    drive, realization)?
            } else { match input.drive {
                RecordedContactDrive::Supplied { wave, from } => held.run_recorded_tick_only(
                    &mut word, wave, from, phases.junction_steps(), opened, |_| Ok(()))?,
                RecordedContactDrive::FreeTermination => held.run_recorded_free_tick_only(
                    &mut word, phases.junction_steps(), opened, |_| Ok(()))?,
            }};
            let balances = word.field_record().clone();
            let balance = WordBalance::of(&word.released()?);
            let carry = word.reception_end()?;
            let recording = word.recording_carry()?;
            let receipt = RecordedContactBlindReception {
                opening, opening_split, opening_error, balances, word: balance,
                carry: carry.clone(), recording: recording.clone(), variation: next.reading().clone(),
                full_ticks: phases.junction_steps(),
                input: input.scope(opened_at, phases.junction_steps()),
            };
            if !receipt.closes() {
                return Err(HnnError::Unadmitted {
                    reason: "the complete blind recorded contact passage has unclosed work or clocks",
                });
            }
            let commit = self.resident.constitution().commit();
            let source_operand = word.recorded_source_operand()?;
            #[allow(unused_mut)]
            let mut point = HolonState::at(carry, commit);
            #[cfg(test)]
            realization.check_publication_clock(&mut point);
            self.resident.publish_recorded_reception_with_variation(None,
                point, Some(opening_charts), None, section.chart(),
                recording, Some(next), source_operand)?;
            realization.acknowledged();
            self.resident.publish_prepared_operands(prepared);
            return Ok(ContactPassage::Blind(Box::new(receipt)));
        }
        complete_contact_observation(move || {
        // The held columns advance in the Word's live ticks (`run_with_station_response`); with no
        // held variation the Word simply runs.
        let held_response = match held.as_ref().zip(held_opening.as_ref()) {
            Some((j, opened)) => Some(if let Some(realization) = realization.for_execution() {
                let input = recorded.as_ref().expect("realization preflight requires recording");
                let drive = match input.drive {
                    RecordedContactDrive::Supplied { wave, from } => Some((wave, from)),
                    RecordedContactDrive::FreeTermination => None,
                };
                j.run_recorded_station_response_realized(&mut word, opened, &phases,
                    j.station_response_budget(), drive, realization)?
            } else { match &recorded {
                Some(input) => match input.drive {
                    RecordedContactDrive::Supplied { wave, from } =>
                        j.run_recorded_with_station_response_preserving(&mut word, opened, &phases,
                            j.station_response_budget(), wave, from)?,
                    RecordedContactDrive::FreeTermination =>
                        j.run_recorded_free_with_station_response_preserving(&mut word, opened, &phases,
                            j.station_response_budget())?,
                },
                None => j.run_with_station_response_preserving(&mut word, opened, &phases,
                    j.station_response_budget())?,
            }}),
            None => {
                word.run(phases.junction_steps())?;
                None
            }
        };
        let (next_held, mut held_run, station_anchors, mut observer_refusal) = match held_response {
            Some(completed) => {
                let (run, refusal) = match completed.response {
                    Ok(run) => (Some(run), None), Err(error) => (None, Some(error)),
                };
                (Some(completed.next), run, Some(completed.station_anchors), refusal)
            },
            None => (None, None, None, None),
        };
        // The exported station response is a reading of the run; the run itself stays in custody.
        let station_response = held_run.as_ref().map(|run| run.response().clone());
        let mut compared_response = None;
        let station_readings = phases.epochs().enumerate().map(|(station, crossing)| {
            // The live run's station anchor, or the recording Word's own.
            let anchor = match station_anchors.as_ref() {
                Some(anchors) => anchors.get(station).map(Vec::as_slice),
                None => word.anchor(crossing, phases.ring()),
            }.ok_or(HnnError::WordEnded { ticks: word.ticks() })?;
            let feature = self.field.ring(phases.ring()).rotate(anchor,
                &self.resident.current().lift()[phases.ring()]);
            Ok((StationRead { station, crossing, tick: opened_at + crossing,
                read: phases.read(self.field, self.resident.constitution(), self.resident.current(),
                    anchor)? }, feature))
        }).collect::<Result<Vec<_>, HnnError>>();
        let (reads, station_features): (Vec<_>, Vec<_>) = match station_readings {
            Ok(readings) => readings.into_iter().unzip(),
            Err(error) => {
                if observer_refusal.is_none() { observer_refusal = Some(error); }
                (Vec::new(), Vec::new())
            },
        };
        let blind_recording = recorded.as_ref().map(|_| word.recording_carry()).transpose()?;
        let blind_source = recorded.as_ref().map(|_| word.recorded_source_operand()).transpose()?;
        let blind = PhysicalRepair {
            cells: section.placed().into_iter().map(|cell| match cell {
                Some(class) => RepairedCell::Intact(class),
                None => RepairedCell::Held { fibre: (0..self.field.alphabet()).collect(),
                    unresolved: Unresolved::UncertifiedDomain },
            }).collect(),
            reads, domains: vec![None; receiver.aperture], opening,
            balances: word.field_record().clone(), word: WordBalance::of(&word.released()?),
            carry: word.reception_end()?,
        };
        if (&blind.opening.after - &blind.opening.before + &opening_split
                != &blind.opening.imposed - &blind.opening.absorbed) || !blind.word.closes()
            || !blind.balances.closes() {
            return Err(HnnError::Unadmitted { reason: "the complete blind contact passage has unclosed work" });
        }
        let boundary = PhysicalBoundary::of_suffix(&blind, section.chart().clone(), first, phases.grain(), false);
        let mut comparison = Ok(None);
        let mut held_comparison = Ok(None);
        let mut held_publication = Ok(None);
        let mut region = None;
        if observer_refusal.is_none() {
        match observation.expect("the admitted communicating callback") {
        ContactObservationKind::Whole(observe) => {
        if let Some(observed) = observe(&boundary) {
            if let Some(held) = &held {
                let joined = (|| {
                    if observed.observed.len() != receiver.aperture
                        || observed.observed.part(0..0)? != *section.chart()
                        || observed.observed.part(0..first)? != *source
                        || observed.compared.len() != receiver.aperture
                        || observed.compared[..first].iter().any(|x| *x)
                        || !observed.compared[first..].iter().any(|x| *x) {
                        return Err(HnnError::Unadmitted {
                            reason:"the held observation keeps its producing chart/source and actual partition",
                        });
                    }
                    // The comparison returns through this Word's own live run, which it consumes.
                    let run = held_run.take().expect("the admitted live run");
                    compared_response = Some(run.response().select(&observed.compared)?);
                    let credit = word.compare_contacts_held(receiver_index,&observed.observed,&observed.compared,
                        held,held_opening.as_ref().expect("the admitted held opening"),run,
                        next_held.as_ref().expect("the admitted next differential").reading().clone())?;
                    Ok(credit)
                })();
                held_comparison = match joined {
                    Ok(mut credit) => {
                        if let Some((cut,deposit)) = credit.reaction.take() {
                            held_publication = self.publish_native_contact_reaction(
                                NativeContactReaction::Whole(cut, deposit), &credit, held,
                                next_held.as_ref().expect("the admitted next differential"), recorded.is_some(),
                                &opening_charts, &blind.carry, blind_recording.as_ref(), &moment,
                                section.chart(), phases.ring(), station_response.as_ref().expect("the actual held response"))
                                .map(Some);
                        }
                        Ok(Some(credit))
                    },
                    Err(error) => Err(error),
                };
            } else {
            let joined = (|| {
                if observed.observed.len() != receiver.aperture
                    || observed.observed.part(0..0)? != *section.chart()
                    || observed.observed.part(0..first)? != *source
                    || observed.compared.len() != receiver.aperture
                    || observed.compared[..first].iter().any(|x| *x)
                    || !observed.compared[first..].iter().any(|x| *x) {
                    return Err(HnnError::Unadmitted {
                        reason: "the native contact observation keeps its producing chart/source and requested partition",
                    });
                }
                // [agent-inferred, October 9; the medium-of-joints record §7] The same comparison
                // and return as `compare_contacts`, and the finite-decrease landing issued from its
                // cut: on exact operands, at Rest or on the received carry this Word opened on, one
                // declared candidate re-read on a transient Word from that opening entered through
                // `θ′` (the carry crossed at held momentum); charted operands issue none.
                let (ratio, returned, mut landing) = word.compare_contacts_landing(receiver_index,
                    &observed.observed, &observed.compared, &reception)?;
                let cut = returned.forward.into_present().ok_or(HnnError::Realization { what: "the reached contact cut" })?;
                let pullback = returned.pullback.into_present().ok_or(HnnError::Realization { what: "the reached contact covector" })?;
                let deposit = returned.deposit.into_present().ok_or(HnnError::Realization { what: "the reached contact deposition" })?;
                let mut charts = self.resident.reception_charts();
                // Admitted: the admitted continuation is prepared on the cut without consuming it.
                // A refusal there (the held law, a preservation or work check at θ′) is recorded as
                // the typed post-admission refusal, and the certified continuation then runs on the
                // same cut exactly as before; so does a refused landing. No step is tried twice.
                let admitted = match &landing.outcome {
                    Ok(admission) => Some(cut.prepare_admitted(self.field, self.resident.current(),
                        &moment, &deposit, admission, &charts)),
                    Err(_) => None,
                };
                let (material, returned) = match admitted {
                    Some(Ok(prepared)) => cut.finish(prepared, &mut charts),
                    Some(Err(refusal)) => {
                        landing.outcome = Err(refusal);
                        cut.continue_deposited(self.field, self.resident.current(), &moment,
                            &deposit, &mut charts)?
                    }
                    None => cut.continue_deposited(self.field, self.resident.current(), &moment,
                        &deposit, &mut charts)?,
                };
                let next_word = returned.forward.into_present().ok_or(HnnError::Realization { what: "the held current" })?;
                let carry = next_word.reception_end()?;
                let publication = returned.deposit.into_present().ok_or(HnnError::Realization { what: "the finite material return" })?;
                let continuation = returned.receipt;
                self.resident.publish_reception(Some(material.clone()),
                    HolonState::at(carry, material.commit()), Some(charts), None, section.chart())?;
                Ok(ContactPublication { ratio, pullback, comparison_return: deposit, publication, continuation,
                    landing })
            })();
            comparison = joined.map(Some);
            }
        }
        },
        ContactObservationKind::Region(observe) => {
            let joined = (|| {
                let held = held.as_ref().ok_or(HnnError::Unadmitted {
                    reason: "an issued region consumes the actual recorded contact response",
                })?;
                let run = held_run.take().ok_or(HnnError::Unadmitted {
                    reason: "an issued region owns its actual live native run",
                })?;
                let opened = held_opening.take().expect("the admitted region opening");
                let issuer = word.issue_contact_region(receiver_index, section.chart(), opened, run)?;
                let boundary = RecordedRegionBoundary { boundary: &boundary, issuer: &issuer };
                let Some(answer) = observe(&boundary)? else { return Ok(None); };
                let selected = answer.selection;
                let next = next_held.as_ref().expect("the admitted next differential");
                let mut issued = issuer.compare_contacts_held_region(held, answer.answered,
                    next.reading().clone())?;
                compared_response = Some(station_response.as_ref().expect("the actual region response")
                    .select(&selected.compared)?);
                region = Some(selected);
                let reaction = issued.take_reaction();
                let credit = issued.into_comparison();
                if let Some(reaction) = reaction {
                    held_publication = self.publish_native_contact_reaction(
                        NativeContactReaction::Region(reaction), &credit, held, next, true,
                        &opening_charts, &blind.carry, blind_recording.as_ref(), &moment,
                        section.chart(), phases.ring(), station_response.as_ref().expect("the actual region response"))
                        .map(Some);
                }
                Ok(Some(credit))
            })();
            held_comparison = joined;
        },
        }
        }
        if !matches!(comparison, Ok(Some(_))) && !matches!(held_publication, Ok(Some(_))) {
            let commit = self.resident.constitution().commit();
            if let Some(recording) = &blind_recording {
                #[allow(unused_mut)]
                let mut point = HolonState::at(blind.carry.clone(), commit);
                #[cfg(test)]
                realization.check_publication_clock(&mut point);
                self.resident.publish_recorded_reception_with_variation(None,
                    point,Some(opening_charts),None,section.chart(),
                    recording.clone(),next_held,blind_source.expect("the actual blind source producer"))?;
            } else {
                self.resident.publish_reception_with_variation(None,
                    HolonState::at(blind.carry.clone(), commit),None,None,section.chart(),next_held)?;
            }
        }
        // Either the exact native material return or its completed blind fallback
        // has published. A handled comparison/material refusal is not an escape.
        realization.acknowledged();
        if recorded.is_some() {
            if self.resident.constitution() != &prepared_material {
                prepared.invalidate();
            }
            self.resident.publish_prepared_operands(prepared);
        }
        let recorded_input = recorded.as_ref().map(|input| input.scope(opened_at, phases.junction_steps()));
        Ok(ContactPassage::Communicated(Box::new(ContactCommunication { boundary, opening: blind.opening, opening_split, opening_error,
            balances: blind.balances, blind_recording, recording: self.resident.recording().cloned(),
            word: blind.word, blind_carry: blind.carry,
            carry: self.resident.carried().expect("the returned physical point was published").clone(),
            comparison: comparison.map(|value| value.map(Box::new)),
            held_comparison: held_comparison.map(|value| value.map(Box::new)),
            held_publication: held_publication.map(|value| value.map(Box::new)),
            station_response,compared_response,
            station_features, region, observer_refusal, recorded_input })))
        })
    }

    /// Common canonical material publication for full and sealed sparse contact reactions.
    /// A sparse reaction carries its native issuance witness into its own continue_deposited;
    /// neither path can substitute a new source, cut, pressure run or comparison covector.
    #[allow(clippy::too_many_arguments)]
    fn publish_native_contact_reaction(
        &mut self,
        reaction: NativeContactReaction,
        credit: &HeldContactComparison,
        held: &HeldContactVariation,
        next: &HeldContactVariation,
        recorded: bool,
        opening_charts: &Charts,
        blind: &ReceptionCarry,
        blind_recording: Option<&RecordingCarry>,
        moment: &Arc<SourceMoment>,
        chart: &Encoded,
        receiver: usize,
        response: &ContactStationResponse,
    ) -> Result<HeldContactPublication, HnnError> {
        let mut charts = if recorded { opening_charts.clone() } else { self.resident.reception_charts() };
        let (material, returned, deposit) = match reaction {
            NativeContactReaction::Whole(cut, deposit) => {
                let (material, returned) = cut.continue_deposited(self.field,
                    self.resident.current(), moment, &deposit, &mut charts)?;
                (material, returned, deposit)
            },
            NativeContactReaction::Region(reaction) => reaction.continue_deposited(self.field,
                self.resident.current(), &mut charts)?,
        };
        let next_word = returned.forward.into_present().ok_or(HnnError::Realization {
            what: "the continuing comparison's actual held current",
        })?;
        let carry = if recorded { returned.receipt.held.clone() } else { next_word.reception_end()? };
        let publication = returned.deposit.into_present().ok_or(HnnError::Realization {
            what: "the continuing comparison's actual material publication",
        })?;
        let parameter_transport = ExactRatMatrix::identity(held.coordinates().len())?;
        let rebased = if recorded {
            next.rebased_with_receiving_translation(self.field, self.resident.current(), &material,
                blind, &carry, &parameter_transport, receiver)?
        } else {
            next.rebased(self.field, self.resident.current(), &material, blind, &carry, &parameter_transport)?
        };
        let rebased = if recorded {
            rebased.rebound_opening(&next_word, &returned.receipt.held.change)?
        } else { rebased };
        let rebase = rebased.reading().clone();
        let sample_ticks = credit.receiving_stations.iter().map(|&station|
            response.station_ticks.get(station).copied().ok_or(HnnError::Unadmitted {
                reason: "the observer movement is bound to its actual native station clock",
            })).collect::<Result<Vec<_>, _>>()?;
        let receiving = ReceivingMaterialMove::of(self.resident.constitution(), &material,
            &deposit, receiver, sample_ticks)?;
        if recorded {
            let recording = next_word.recording_carry()?;
            if blind_recording != Some(&recording) {
                return Err(HnnError::Unadmitted {
                    reason: "contact publication keeps its external recording unchanged",
                });
            }
            self.resident.publish_recorded_reception_with_variation(Some(material.clone()),
                HolonState::at(carry, material.commit()), Some(charts), None, chart,
                recording, Some(rebased), next_word.recorded_source_operand()?)?;
        } else {
            self.resident.publish_reception_with_variation(Some(material.clone()),
                HolonState::at(carry, material.commit()), Some(charts), None, chart, Some(rebased))?;
        }
        let contact_candidate_scope = publication.contact_candidate_scope;
        Ok(HeldContactPublication { comparison_return: deposit, publication,
            continuation: returned.receipt, parameter_transport, rebase, receiving,
            contact_candidate_scope })
    }
}

#[cfg(test)]
pub(crate) mod recorded_contact_tests {
    use super::*;
    use crate::hnn::constitution::{CAMPAIGN_ONE_BUDGET, Lattice, Locus};
    use crate::hnn::field::{ConstitutionRead, Current, Field};
    use crate::hnn::chart::Charts;
    use crate::hnn::propagation::Operands;
    use crate::hnn::ring::ResonatorMaterial;
    use crate::hnn::tests::{learning, support};
    use crate::hnn::word::WordOpening;
    use crate::ratio::{integer, rat};

    pub(crate) fn fixture() -> (Field, crate::hnn::constitution::Constitution, Current) {
        let mut coupled = support::contact(0, 1, 1, 0);
        // With Y_ring=2 and G_contact=1, the declared junction weights are 2/3 and 1/3.
        // The realized solve is of the normalized operator
        // m=I+(G/2h)(2C+hD+(h²/2)K), here (11/4)I; neither chart is dyadic-exact.
        coupled.admittance = integer(1);
        let field = support::small_field(&[2, 2], vec![coupled], 1);
        let width = field.ring(0).width();
        let identity = ExactRatMatrix::identity(width).unwrap();
        let contact = ExactRatMatrix::identity(field.contacts()[0].width()).unwrap();
        // Use the existing native contact-return test's lossless material resolution. It changes
        // no covector, proposal or source law; the realized finite movement is still asserted below.
        let retained = crate::hnn::retention::loci(&field).into_iter().collect();
        let theta = learning::generic(&field, 81)
            .with_channel(0, contact.clone(), contact.clone(), contact).unwrap()
            .with_ring_resonator(&field, 0, ResonatorMaterial::new(identity.clone(), identity,
                ExactRatMatrix::zero(width, width).unwrap(), None).unwrap()).unwrap()
            .rebased(Locus::Channel(0), 8, &retained).unwrap();
        let current = Current::at_rest(&field);
        (field, theta, current)
    }

    fn budget(field: &Field, theta: &crate::hnn::constitution::Constitution,
        current: &Current, sections: usize) -> VariationBudget {
        let ops = Operands::at_cut_charted(field, theta, current, &mut Charts::new()).unwrap();
        let shape = EndChange::rest(field, &ops);
        let states = shape.storage.iter().flatten().count()
            + shape.arrivals.iter().flatten().flatten().count()
            + shape.states.iter().flatten().flatten().count()
            + shape.resonators.iter().flatten().flatten().flatten().count();
        let parameters: usize = (0..field.contacts().len()).map(|a|
            [theta.contact_storage(a), theta.contact_stiffness(a), theta.contact_dissipation(a)]
                .iter().map(|f| f.rows() * f.columns()).sum::<usize>()).sum();
        let phases = learning::phases(field, theta, current);
        let receiver_rows = theta.receiving_map(phases.ring()).unwrap().rows();
        assert_eq!(receiver_rows, 2 * field.alphabet());
        // The chosen receiver reads both A(J) and A(O) at EVERY actual station: its transient
        // response extent is (P+S)*(2|A|*aperture), beside the retained P*S contact columns.
        // The same bound is declared before either population runs, rather than copied from
        // the one-station fixture. Work budgets admit every declared Word being observed.
        let response_extent = (parameters + states) * receiver_rows * phases.aperture();
        VariationBudget { ratios: (states * parameters).max(response_extent),
            bits: CAMPAIGN_ONE_BUDGET,
            column_ticks: sections * phases.junction_steps() * (states + parameters) }
    }

    fn region_fixture() -> (Field, Constitution, Current) {
        use crate::hnn::field::{CribDeclaration, FieldDeclaration, RingDeclaration};
        use crate::geometry::{RatVec3, screw::ScrewGenerator};
        let ring = || RingDeclaration {
            period: 2, screw: ScrewGenerator::new(RatVec3::from_i64(0, 0, 1), RatVec3::zero()),
            placements: (0..2).map(|node| FieldDeclaration::quarter_turn(node, 2)).collect(),
            lock: vec![0], reflector: vec![0, 1], admittance: integer(2), initial: 0,
        };
        let mut contact = support::contact(0, 1, 1, 0);
        contact.admittance = integer(1);
        let field = Field::declare(FieldDeclaration {
            rings: vec![ring(), ring()], contacts: vec![contact], loops: Vec::new(),
            sources: vec![0], offsets: vec![], alphabet: 2, step: integer(1), exponent_grain: 1,
            receivers: vec![ReceiverDeclaration {
                ring: 1, aperture: 3, tolerance: rat(1, 16), depth: 2,
                prior: crate::compression::landmark::context::StopPrior::half(), mass: 1,
                base: crate::compression::landmark::context::BaseMeasure::Even, receiving_prior: 0,
            }],
            crib: CribDeclaration { window: 16, offset: 1 }, population: 1 << 16,
            lattice: Default::default(),
        }.by_lattice_rule()).unwrap();
        let ring_identity = ExactRatMatrix::identity(field.ring(0).width()).unwrap();
        let contact_identity = ExactRatMatrix::identity(field.contact(0).width()).unwrap();
        let retained = crate::hnn::retention::loci(&field).into_iter().collect();
        let theta = learning::generic(&field, 81)
            .with_channel(0, contact_identity.clone(), contact_identity.clone(), contact_identity).unwrap()
            .with_ring_resonator(&field, 0, ResonatorMaterial::new(ring_identity.clone(),
                ring_identity, ExactRatMatrix::zero(field.ring(0).width(), field.ring(0).width()).unwrap(),
                None).unwrap()).unwrap()
            .rebased(Locus::Channel(0), 8, &retained).unwrap();
        let current = Current::at_rest(&field);
        (field, theta, current)
    }

    #[test]
    fn actual_recorded_region_tail_publishes_only_its_observed_station_and_full_packet_span() {
        use crate::hnn::ratio::PacketPhaseCursor;
        let (field, theta, current) = region_fixture();
        let receiver = field.receivers()[0].clone();
        let steps = learning::phases(&field, &theta, &current).junction_steps();
        let allowance = budget(&field, &theta, &current, 3);
        let packet = support::encoded(&field, &[1, 0, 1, 0]);
        let empty = packet.part(0..0).unwrap();
        let mut cursor = PacketPhaseCursor::open(&field, &packet, &current, &receiver).unwrap();
        let wave = MatchedWave::new(integer(2), field.step().clone(),
            (0..3 * steps).map(|tick| rat((tick as i64 % 3) + 1, 7)).collect()).unwrap();
        let mut medium = PhysicalReceiver::new(&field, theta, current, WordOpening::Rest).unwrap();
        medium.receive_recorded_contact_blind(&empty, &receiver, &wave, 0,
            Some(RecordingDeclaration { ring: 0, coordinate: 0, lattice: Some(Lattice::new(32)) }),
            Some(allowance)).unwrap();
        let whole = medium.communicate_recorded_contact_region(&empty, &receiver, &wave,
            steps, None, None, |issued| {
                assert_eq!(issued.boundary().readings().len(), receiver.aperture);
                let region = cursor.next_region(&field, issued.scope().current(), &receiver)?.unwrap();
                Ok(Some(issued.answer(region, vec![true; receiver.aperture])?))
            }).unwrap();
        assert!(whole.closes());
        let selection = whole.region.as_ref().unwrap();
        assert_eq!(selection.occurrences, 0..3);
        assert_eq!(selection.delivered_extent, 4);
        assert_eq!(selection.observed, vec![true; 3]);
        assert!(whole.held_publication.as_ref().unwrap().is_some());
        let tail = medium.communicate_recorded_contact_region(&empty, &receiver, &wave,
            2 * steps, None, None, |issued| {
                let region = cursor.next_region(&field, issued.scope().current(), &receiver)?.unwrap();
                Ok(Some(issued.answer(region, vec![true, false, false])?))
            }).unwrap();
        assert!(tail.closes());
        assert_eq!(tail.boundary.readings().len(), receiver.aperture,
            "all forward faces come from actual native stations, including unobserved tail stations");
        let selection = tail.region.as_ref().unwrap();
        assert_eq!(selection.occurrences, 3..4);
        assert_eq!(selection.delivered_extent, 4);
        assert_eq!(selection.observed, vec![true, false, false]);
        assert_eq!(selection.compared, vec![true, false, false]);
        let credit = tail.held_comparison.as_ref().unwrap().as_ref().unwrap();
        let covector = credit.ratio.covector().unwrap();
        assert_eq!(credit.ratio.phases().len(), 1);
        assert!(covector.logits()[1..].iter().flatten().all(Rat::is_zero));
        let publication = tail.held_publication.as_ref().unwrap().as_ref().unwrap();
        let receiving = publication.receiving.as_ref().unwrap();
        assert_eq!(receiving.station_ticks, vec![selection.station_ticks[0]]);
        assert_eq!(receiving.features.len(), 1);
        assert!(receiving.moved(), "the actual tail's observer response must land, not only statistics");
        assert_eq!(tail.blind_recording, tail.recording);
        assert_eq!(tail.recording.as_ref().unwrap().ticks(), 3 * steps);
        assert_eq!(cursor.offset(), packet.len());
        assert!(cursor.next_region(&field, medium.current(), &receiver).unwrap().is_none());
    }

    #[test]
    fn an_equal_foreign_region_issuance_refuses_but_publishes_the_actual_blind_passage() {
        use crate::hnn::ratio::PacketPhaseCursor;
        let (field, theta, current) = region_fixture();
        let receiver = field.receivers()[0].clone();
        let steps = learning::phases(&field, &theta, &current).junction_steps();
        let allowance = budget(&field, &theta, &current, 2);
        let packet = support::encoded(&field, &[1, 0, 1]);
        let empty = packet.part(0..0).unwrap();
        let mut cursor = PacketPhaseCursor::open(&field, &packet, &current, &receiver).unwrap();
        let wave = MatchedWave::new(integer(2), field.step().clone(),
            vec![rat(1, 7); 2 * steps]).unwrap();
        let mut medium = PhysicalReceiver::new(&field, theta, current, WordOpening::Rest).unwrap();
        medium.receive_recorded_contact_blind(&empty, &receiver, &wave, 0,
            Some(RecordingDeclaration { ring: 0, coordinate: 0, lattice: Some(Lattice::new(32)) }),
            Some(allowance)).unwrap();
        let before = medium.resident().fork().unwrap();
        let mut peer = PhysicalReceiver::from_resident(&field, medium.resident().fork().unwrap()).unwrap();
        let mut foreign = None;
        let foil = peer.communicate_recorded_contact_region(&empty, &receiver, &wave,
            steps, None, None, |issued| {
                let region = cursor.next_region(&field, issued.scope().current(), &receiver)?.unwrap();
                foreign = Some(issued.answer(region, vec![true; receiver.aperture])?);
                Ok(None)
            }).unwrap();
        let refused = medium.communicate_recorded_contact_region(&empty, &receiver, &wave,
            steps, None, None, |_| Ok(foreign.take())).unwrap();
        assert!(refused.closes());
        assert!(refused.held_comparison.is_err(), "equal run values do not answer another actual issuance");
        assert!(matches!(refused.held_publication, Ok(None)));
        assert!(refused.region.is_none());
        assert_eq!(refused.boundary, foil.boundary);
        assert_eq!(medium.constitution(), before.constitution());
        assert_eq!(medium.current(), before.current());
        assert_eq!(medium.resident().carried(), peer.resident().carried());
        assert_eq!(medium.resident().recording(), peer.resident().recording());
        assert_eq!(medium.resident().recording().unwrap().ticks(), 2 * steps);
        assert_eq!(medium.resident().held_contact_variation().unwrap().columns(),
            peer.resident().held_contact_variation().unwrap().columns());
        assert_eq!(medium.resident().held_contact_variation().unwrap().reading(),
            peer.resident().held_contact_variation().unwrap().reading());
    }

    #[test]
    fn first_pressure_publishes_a_present_source_for_actual_free_termination_without_intake() {
        let (field, theta, current) = fixture();
        let receiver = field.receivers()[0].clone();
        let steps = learning::phases(&field, &theta, &current).junction_steps();
        let allowance = budget(&field, &theta, &current, 2);
        let empty = support::encoded(&field, &[]);
        let wave = MatchedWave::new(integer(2), field.step().clone(), vec![rat(1, 7); steps]).unwrap();
        let mut medium = PhysicalReceiver::new(&field, theta, current.clone(), WordOpening::Rest).unwrap();
        let first = medium.receive_recorded_contact_blind(&empty, &receiver, &wave, 0,
            Some(RecordingDeclaration { ring: 0, coordinate: 0, lattice: Some(Lattice::new(32)) }),
            Some(allowance)).unwrap();
        assert_eq!(first.input.kind, RecordingInputKind::SuppliedPressure);
        assert_eq!(medium.resident().moments().count(), 0, "no moment handle or fake intake was issued");
        assert!(!medium.resident().has_bound_recorded_source(), "the present operand is not entered intake");
        let source = medium.resident().recorded_continuation_source().unwrap().clone();
        let mut expected = medium.resident().recording().unwrap().clone();
        for _ in 0..steps {
            let next = expected.prospect_step(&Rat::zero(), expected.lattice().as_ref()).unwrap();
            assert!(next.closes());
            expected = RecordingCarry::restored(expected.ring(), expected.coordinate(),
                expected.ticks() + 1, expected.lattice(), expected.operands().clone(),
                next.state.clone(), next.remainders().clone());
        }
        let free = medium.receive_recorded_contact_free(&empty, &receiver).unwrap();
        assert!(free.closes());
        assert_eq!(free.input.kind, RecordingInputKind::FreeTermination);
        assert_eq!(free.input.ticks, steps..2 * steps);
        assert!(free.input.supplied_samples.is_none());
        assert_eq!(free.recording, expected, "actual inner free state/remainders obey the independent prospect law");
        assert_eq!(medium.current(), &current);
        assert_eq!(medium.resident().moments().count(), 0);
        assert_eq!(medium.resident().recorded_continuation_source().unwrap(), &source);
        assert_ne!(free.carry.change, first.carry.change, "zero new inflow still evolves the carried whole medium");
        medium.end_held_contact_variation();
        assert!(medium.resident().continuing_state(0).is_err(), "save cannot silently omit the present source future");
        let mut resident = medium.into_resident();
        let forgotten = resident.forget_receiving_response().unwrap();
        assert!(matches!(forgotten.source, Some(crate::hnn::reference::ForgottenRecordedSource::Present { .. })));
        let mut medium = PhysicalReceiver::from_resident(&field, resident).unwrap();
        let preserved = medium.resident().fork().unwrap();
        assert!(medium.receive_recorded_contact_free(&empty, &receiver).is_err());
        assert_eq!(medium.current(), preserved.current());
        assert_eq!(medium.resident().carried(), preserved.carried());
        assert_eq!(medium.resident().recording(), preserved.recording());
    }

    #[test]
    fn completed_native_response_refusal_is_no_score_and_retains_the_same_blind_future() {
        let (field, theta, current) = region_fixture();
        let receiver = field.receivers()[0].clone();
        let steps = learning::phases(&field, &theta, &current).junction_steps();
        let mut allowance = budget(&field, &theta, &current, 1);
        let ops = Operands::at_cut_charted(&field, &theta, &current, &mut Charts::new()).unwrap();
        let shape = EndChange::rest(&field, &ops);
        let states = change_values_mut(&mut shape.clone()).count();
        let parameters: usize = (0..field.contacts().len()).map(|a|
            [theta.contact_storage(a), theta.contact_stiffness(a), theta.contact_dissipation(a)]
                .iter().map(|f| f.rows() * f.columns()).sum::<usize>()).sum();
        // Declare the actual J-only extent, then request an unadmitted larger observer future.
        // Its refusal must not erase the independently admitted pressure/J passage.
        allowance.ratios = states * parameters;
        assert!(allowance.ratios < (states + parameters) * 2 * field.alphabet() * receiver.aperture);
        let empty = support::encoded(&field, &[]);
        let wave = MatchedWave::new(integer(2), field.step().clone(), vec![rat(1, 7); steps]).unwrap();
        let mut rich = PhysicalReceiver::new(&field, theta.clone(), current.clone(), WordOpening::Rest).unwrap();
        let mut blind = PhysicalReceiver::new(&field, theta, current, WordOpening::Rest).unwrap();
        let bind = RecordingDeclaration { ring: 0, coordinate: 0, lattice: Some(Lattice::new(32)) };
        let actual = rich.communicate_recorded_contact_region(&empty, &receiver, &wave, 0,
            Some(bind), Some(allowance), |_| panic!("an unadmitted observer cannot issue a target answer")).unwrap();
        let expected = blind.receive_recorded_contact_blind(&empty, &receiver, &wave, 0,
            Some(bind), Some(allowance)).unwrap();
        assert!(actual.closes());
        assert!(actual.observer_refusal.is_some());
        assert!(actual.region.is_none());
        assert!(matches!(actual.held_comparison, Ok(None)));
        assert!(matches!(actual.held_publication, Ok(None)));
        assert_eq!(actual.carry, expected.carry);
        assert_eq!(actual.recording.as_ref(), Some(&expected.recording));
        assert_eq!(rich.resident().held_contact_variation().unwrap().columns(),
            blind.resident().held_contact_variation().unwrap().columns());
        assert_eq!(rich.resident().recorded_continuation_source().unwrap(),
            blind.resident().recorded_continuation_source().unwrap());
        assert_eq!(rich.resident().moments().count(), 0);
    }

    #[test]
    fn actual_free_termination_and_supplied_zero_have_equal_motion_but_distinct_native_input_scopes() {
        let (field, theta, current) = fixture();
        let receiver = field.receivers()[0].clone();
        let steps = learning::phases(&field, &theta, &current).junction_steps();
        let allowance = budget(&field, &theta, &current, 2);
        let empty = support::encoded(&field, &[]);
        let wave = MatchedWave::new(integer(2), field.step().clone(), vec![rat(1, 7); steps]).unwrap();
        let mut free = PhysicalReceiver::new(&field, theta, current, WordOpening::Rest).unwrap();
        free.receive_recorded_contact_blind(&empty, &receiver, &wave, 0,
            Some(RecordingDeclaration { ring: 0, coordinate: 0, lattice: Some(Lattice::new(32)) }),
            Some(allowance)).unwrap();
        let mut supplied = PhysicalReceiver::from_resident(&field, free.resident().fork().unwrap()).unwrap();
        let actual = free.communicate_recorded_contact_region_free(&empty, &receiver, |issued| {
            assert_eq!(issued.declaration().input_kind(), Some(RecordingInputKind::FreeTermination));
            assert!(issued.scope().pressures().is_none(), "free ticks supply no amplitude samples");
            assert_eq!(issued.scope().free_ticks(), Some(steps..2 * steps));
            let ticks = issued.scope().inputs().unwrap();
            assert_eq!(ticks.len(), steps);
            for tick in ticks {
                assert_eq!(tick.kind, RecordingInputKind::FreeTermination);
                assert!(tick.incident.is_zero() && tick.incident_energy.is_zero());
                assert_eq!(tick.work, -&tick.absorbed_energy);
                assert_eq!(tick.port, -&tick.reflected_energy);
                assert!(tick.closes());
            }
            Ok(None)
        }).unwrap();
        // This is a declared external control fixture. Production free reception constructs no wave.
        let zero = MatchedWave::new(integer(2), field.step().clone(), vec![Rat::zero(); steps]).unwrap();
        let foil = supplied.communicate_recorded_contact_region_continuing(&empty, &receiver,
            &zero, 0, |issued| {
                assert_eq!(issued.declaration().input_kind(), Some(RecordingInputKind::SuppliedPressure));
                assert_eq!(issued.scope().pressures().unwrap().len(), steps);
                assert!(issued.scope().free_ticks().is_none());
                assert!(issued.scope().inputs().unwrap().iter().all(|tick|
                    tick.kind == RecordingInputKind::SuppliedPressure));
                Ok(None)
            }).unwrap();
        assert!(actual.closes() && foil.closes());
        assert_eq!(actual.boundary, foil.boundary);
        assert_eq!(actual.station_features, foil.station_features);
        assert_eq!(actual.carry, foil.carry);
        assert_eq!(actual.recording, foil.recording);
        assert_eq!(free.resident().held_contact_variation().unwrap().columns(),
            supplied.resident().held_contact_variation().unwrap().columns());
        assert_ne!(actual.recorded_input, foil.recorded_input,
            "equal numerical zero input does not relabel the native producing relation");
    }

    #[test]
    fn a_lattice_recorded_resident_lands_total_contact_return_and_continues_the_same_port() {
        let (field, theta, current) = fixture();
        let receiver = field.receivers()[0].clone();
        let phases = learning::phases(&field, &theta, &current);
        let steps = phases.junction_steps();
        let empty = support::encoded(&field, &[]);
        let budget = budget(&field, &theta, &current, 3);
        let wave = MatchedWave::new(integer(2), field.step().clone(),
            (0..3 * steps).map(|k| rat((k as i64 % 3) + 1, 7)).collect()).unwrap();
        let mut learner = PhysicalReceiver::new(&field, theta, current, WordOpening::Rest).unwrap();
        let mut charts = learner.resident().reception_charts();
        let mut executed = Operands::at_cut_charted(&field, learner.constitution(),
            learner.current(), &mut charts).unwrap();
        executed.exact_resonator(0).unwrap();
        let exact = Operands::exact_at_cut(&field, learner.constitution(), learner.current()).unwrap();
        assert!(executed.lattice().is_some());
        assert_ne!(executed.contacts()[0].solve().unwrap(), exact.contacts()[0].solve().unwrap(),
            "the fixture executes an approximated inverse, not the exact oracle");
        assert_ne!(executed.weights(receiver.ring), executed.exact_weights(receiver.ring),
            "the fixture executes rounded junction weights");
        assert_eq!(exact.contacts()[0].solve().unwrap(),
            exact.contacts()[0].operator().inverse().unwrap(),
            "the exact oracle inverts the declared normalized transit operator");
        let producing = learner.constitution().clone();
        let current = learner.current().clone();
        let first = learner.communicate_recorded_contact(&empty, &receiver, &wave, 0,
            Some(RecordingDeclaration { ring: 0, coordinate: 0, lattice: Some(Lattice::new(32)) }),
            Some(budget), |_| None).unwrap();
        assert!(first.closes());
        assert_eq!(first.recording.as_ref().unwrap().ticks(), steps);
        assert_eq!(first.boundary.chart(), &empty);
        assert_eq!(learner.resident().reception_prepared_operands().len(), 1);
        let mut free = PhysicalReceiver::from_resident(&field, learner.resident().fork().unwrap()).unwrap();
        let old_recording = learner.resident().recording().unwrap().clone();
        let comparison = learner.communicate_recorded_contact(&empty, &receiver, &wave, steps,
            None, None, |_| Some(ContactObservation {
                observed: support::encoded(&field, &[0]), compared: vec![true],
            })).unwrap();
        assert!(comparison.closes());
        assert_eq!(comparison.boundary.chart(), &empty);
        let credit = comparison.held_comparison.as_ref().unwrap().as_ref().unwrap();
        assert_eq!(credit.total, credit.within_word.iter().zip(&credit.carried)
            .map(|(current, carried)| current + carried).collect::<Vec<_>>());
        assert!(credit.carried.iter().any(|x| !x.is_zero()));
        let publication = comparison.held_publication.as_ref().unwrap().as_ref().unwrap();
        assert!(publication.continuation.material.iter().any(|movement|
            movement.factor.entries().iter().any(|x| !x.is_zero())));
        let continued = &publication.continuation;
        assert!(continued.opening_contact_remainders.iter().any(|[_, rate]|
            rate.iter().any(|x| !x.is_zero())), "the material crossing produces a real opening rate split");
        assert_ne!(continued.held.change.states, continued.opened.change.states);
        for (a, [_, rate]) in continued.opening_contact_remainders.iter().enumerate() {
            assert_eq!(continued.opened.change.states[a][1].iter().zip(rate)
                .map(|(opened, remainder)| opened + remainder).collect::<Vec<_>>(),
                continued.held.change.states[a][1]);
            assert_eq!(continued.held.momenta[a], comparison.blind_carry.momenta[a],
                "publication preserves canonical momentum, not rounded opening momentum");
        }
        assert_eq!(learner.resident().carried(), Some(&continued.held));
        assert!(learner.resident().reception_prepared_operands().is_empty(),
            "material publication invalidates the one derived predecessor cut");
        let covector = credit.ratio.covector().unwrap();
        let response = first.station_response.as_ref().unwrap();
        let executed_costate = opening_costate(&field, &producing, &current,
            &executed.clone().unsplit().unwrap(), phases.first_epoch(), &covector);
        assert_eq!(response.opening_costate(&covector).unwrap(), executed_costate,
            "the live opening columns transpose the executed conditional coefficients");
        assert_ne!(executed_costate,
            opening_costate(&field, &producing, &current, &exact,
                phases.first_epoch(), &covector),
            "substituting the exact inverse/weights must fail this executed-map witness");
        assert_eq!(comparison.blind_recording, comparison.recording);
        assert_eq!(comparison.recording.as_ref().unwrap().operands(), old_recording.operands());
        let foil = free.communicate_recorded_contact(&empty, &receiver, &wave, steps,
            None, None, |_| None).unwrap();
        assert!(foil.closes());
        assert_eq!(foil.recording, comparison.recording);
        let later = learner.communicate_recorded_contact(&empty, &receiver, &wave, 2 * steps,
            None, None, |_| None).unwrap();
        let free_later = free.communicate_recorded_contact(&empty, &receiver, &wave, 2 * steps,
            None, None, |_| None).unwrap();
        assert!(later.closes() && free_later.closes());
        assert_eq!(later.recording, free_later.recording,
            "adaptable contact response changes no external recording history");
        assert_ne!(later.boundary, free_later.boundary,
            "a realized contact response must change its later receiving face");
    }

    /// Independent basis construction of A(O)^Tg. It invokes the existing conditional signed
    /// tick directly, then the declared participation/rotation/read equation at the station;
    /// it does not use TickColumns or the response's stored matrix. This is a differential of
    /// frozen executed coefficients with split identity, not a quantizer finite difference.
    fn opening_costate(field: &Field, theta: &crate::hnn::constitution::Constitution,
        current: &Current, operands: &Operands, station: usize,
        covector: &crate::hnn::ratio::RatioCovector) -> Vec<Rat> {
        let shape = EndChange::rest(field, operands);
        let mut counted = shape.clone();
        let count = change_values_mut(&mut counted).count();
        let ring = field.receivers()[0].ring;
        let g = covector.logits().concat();
        (0..count).map(|column| {
            let mut chi = shape.clone();
            *change_values_mut(&mut chi).nth(column).unwrap() = integer(1);
            for tick in 0..station {
                chi = crate::hnn::prediction::physical_signed_tick_driven(
                    operands, &chi, tick, None, Some(0)).unwrap();
            }
            let incoming: Vec<_> = operands.incident(ring).iter().map(|&a|
                chi.arrivals[a][operands.end_slot(a, ring)].as_slice()).collect();
            let anchor = crate::hnn::propagation::participation(operands.weights(ring),
                &chi.storage[ring], &incoming).unwrap();
            let read = theta.receiving_map(ring).unwrap().apply(
                &field.ring(ring).rotate(&anchor, &current.lift()[ring])).unwrap();
            read.iter().zip(&g).map(|(x, g)| x * g).sum()
        }).collect()
    }

    fn change_values_mut(shape: &mut EndChange) -> impl Iterator<Item = &mut Rat> {
        shape.storage.iter_mut().chain(shape.arrivals.iter_mut().flatten())
            .chain(shape.states.iter_mut().flatten())
            .chain(shape.resonators.iter_mut().flatten().flatten()).flatten()
    }

    #[test]
    fn a_recorded_contact_span_refuses_missing_pressure_and_a_second_initializer_atomically() {
        let (field, theta, current) = fixture();
        let receiver = field.receivers()[0].clone();
        let empty = support::encoded(&field, &[]);
        let budget = budget(&field, &theta, &current, 2);
        let steps = learning::phases(&field, &theta, &current).junction_steps();
        let wave = MatchedWave::new(integer(2), field.step().clone(), vec![rat(1, 3); steps]).unwrap();
        let mut medium = PhysicalReceiver::new(&field, theta, current, WordOpening::Rest).unwrap();
        let before = medium.resident().fork().unwrap();
        assert!(medium.communicate_recorded_contact(&empty, &receiver, &wave, 1,
            Some(RecordingDeclaration { ring: 0, coordinate: 0, lattice: Some(Lattice::new(32)) }),
            Some(budget), |_| None).is_err());
        assert_eq!(medium.constitution(), before.constitution());
        assert_eq!(medium.resident().carried(), before.carried());
        assert_eq!(medium.resident().recording(), before.recording());
        assert!(medium.resident().held_contact_variation().is_none());
        medium.communicate_recorded_contact(&empty, &receiver, &wave, 0,
            Some(RecordingDeclaration { ring: 0, coordinate: 0, lattice: Some(Lattice::new(32)) }),
            Some(budget), |_| None).unwrap();
        let before = medium.resident().fork().unwrap();
        assert!(medium.communicate_recorded_contact(&empty, &receiver, &wave, 0,
            None, Some(budget), |_| None).is_err());
        assert_eq!(medium.constitution(), before.constitution());
        assert_eq!(medium.resident().carried(), before.carried());
        assert_eq!(medium.resident().recording(), before.recording());
        assert_eq!(medium.resident().held_contact_variation().unwrap().reading(),
            before.held_contact_variation().unwrap().reading());
    }

    #[test]
    fn an_empty_driven_recording_chart_owes_no_hypothetical_source_tick() {
        use crate::hnn::encoding::{BoundaryIncidence, DrivenEntrance};
        let (field, theta, current) = fixture();
        let phases = learning::phases(&field, &theta, &current);
        let entrance = DrivenEntrance::found(&field, 0,
            BoundaryIncidence::declared(vec![0, 1]).unwrap()).unwrap();
        let mut admitted = entrance.admit(&field, &[vec![], vec![1]]).unwrap();
        let empty = admitted.remove(0);
        let arrived = admitted.remove(0);
        let section = DamagedSection::of_runs(phases.aperture(), &empty, vec![]).unwrap();
        section.admit_empty_recorded(&field, &theta, &phases).unwrap();
        assert!(section.admit(&field, &theta, &phases).is_err(),
            "the ordinary sparse symbolic contract keeps its identity/clock restriction");
        let nonempty = DamagedSection::of_runs(phases.aperture(), &arrived,
            vec![(0, arrived.clone())]).unwrap();
        assert!(nonempty.admit_empty_recorded(&field, &theta, &phases).is_err(),
            "actual symbolic arrivals cannot skip their source law");
        let foreign_extent = DamagedSection::of_runs(phases.aperture() + 1, &empty, vec![]).unwrap();
        assert!(foreign_extent.admit_empty_recorded(&field, &theta, &phases).is_err());
        let allowance = budget(&field, &theta, &current, 1);
        let wave = MatchedWave::new(integer(2), field.step().clone(),
            vec![rat(1, 7); phases.junction_steps()]).unwrap();
        let mut medium = PhysicalReceiver::new(&field, theta, current, WordOpening::Rest).unwrap();
        let actual = medium.communicate_recorded_contact(&empty, &field.receivers()[0], &wave, 0,
            Some(RecordingDeclaration { ring: 0, coordinate: 0, lattice: Some(Lattice::new(32)) }),
            Some(allowance), |_| None).unwrap();
        assert!(actual.closes());
        assert_eq!(actual.boundary.chart(), &empty);
        assert_eq!(actual.recording.as_ref().unwrap().ticks(), phases.junction_steps());
    }

    #[test]
    fn an_empty_recorded_multisource_passage_imposes_no_class_dependent_symbolic_clock() {
        use crate::hnn::encoding::{BoundaryIncidence, DrivenEntrance};
        use crate::hnn::field::{CribDeclaration, FieldDeclaration, RingDeclaration};
        use crate::geometry::{RatVec3, screw::ScrewGenerator};
        let ring = |period: u64, lock: Vec<u64>| RingDeclaration {
            period,
            screw: ScrewGenerator::new(RatVec3::from_i64(0, 0, 1), RatVec3::zero()),
            placements: (0..period).map(|node| FieldDeclaration::quarter_turn(node, period)).collect(),
            lock,
            reflector: (0..period).map(|p| ((period - p) % period) as usize).collect(),
            admittance: integer(2), initial: 0,
        };
        // This is the general three-ring input boundary: recording source 1 and a separate
        // class-dependent source 2. No symbolic class arrives in either pressure-only Word.
        let field = Field::declare(FieldDeclaration {
            rings: vec![ring(2, vec![0]), ring(2, vec![0]), ring(3, vec![1, 2])],
            contacts: vec![support::contact(0, 1, 2, 0), support::contact(0, 2, 2, 0)],
            loops: Vec::new(), sources: vec![1, 2], offsets: Vec::new(), alphabet: 3,
            step: integer(1), exponent_grain: 1,
            receivers: vec![ReceiverDeclaration {
                ring: 0, aperture: 3, tolerance: rat(1, 16), depth: 2,
                prior: crate::compression::landmark::context::StopPrior::half(), mass: 1,
                base: crate::compression::landmark::context::BaseMeasure::Even,
                receiving_prior: 0,
            }],
            crib: CribDeclaration { window: 16, offset: 1 }, population: 1 << 16,
            lattice: Default::default(),
        }.by_lattice_rule()).unwrap();
        let width = field.ring(1).width();
        let identity = ExactRatMatrix::identity(width).unwrap();
        let theta = Constitution::initial(&field, CAMPAIGN_ONE_BUDGET).unwrap()
            .with_ring_resonator(&field, 1, ResonatorMaterial::new(identity.clone(), identity,
                ExactRatMatrix::zero(width, width).unwrap(), None).unwrap()).unwrap();
        let current = Current::at_rest(&field);
        assert!(!field.ring(2).fits(field.ring(2).port(0)));
        assert!(field.ring(2).fits(field.ring(2).port(1)),
            "the second source really has a class-dependent selective clock");
        let receiver = field.receivers()[0].clone();
        let phases = learning::phases(&field, &theta, &current);
        let steps = phases.junction_steps();
        let allowance = budget(&field, &theta, &current, 2);
        let entrance = DrivenEntrance::found(&field, 2,
            BoundaryIncidence::declared(vec![1, 2]).unwrap()).unwrap();
        let arrived = entrance.admit(&field, &[vec![1]]).unwrap().remove(0);
        let empty = arrived.part(0..0).unwrap();
        let section = DamagedSection::of_runs(receiver.aperture, &empty, Vec::new()).unwrap();
        section.admit_empty_recorded(&field, &theta, &phases).unwrap();
        let fresh = SourceMoment::open_with(&field, &current, &theta).unwrap();
        assert!(matches!(fresh.station_section(&field, &current, 2, &section.placed()),
            Err(HnnError::Unadmitted { reason: "the physical station source has no class-independent unit clock" })),
            "all holes cannot certify the hypothetical symbolic station clock");
        let wave = MatchedWave::new(integer(2), field.step().clone(),
            vec![rat(1, 7); 3 * steps]).unwrap();
        let mut medium = PhysicalReceiver::new(&field, theta, current.clone(), WordOpening::Rest).unwrap();
        let first = medium.communicate_recorded_contact(&empty, &receiver, &wave, 0,
            Some(RecordingDeclaration { ring: 1, coordinate: 0, lattice: Some(Lattice::new(32)) }),
            Some(allowance), |_| None).unwrap();
        assert!(first.closes());
        assert_eq!(first.boundary.chart(), &empty);
        assert_eq!(first.recording.as_ref().unwrap().ticks(), steps);
        assert_eq!(medium.current(), &current, "pressure introduces no selective symbolic source tick");
        let second = medium.receive_recorded_contact_blind(&empty, &receiver, &wave, steps,
            None, None).unwrap();
        assert!(second.closes());
        assert_eq!(second.recording.ticks(), 2 * steps);
        assert_eq!(medium.current(), &current);
        assert_eq!(medium.resident().held_contact_variation().unwrap().reading().words, 2);
        let before = medium.resident().fork().unwrap();
        assert!(medium.communicate_recorded_contact(&arrived, &receiver, &wave, 2 * steps,
            None, None, |_| None).is_err(),
            "a later symbolic arrival still owes the existing source station-clock contract");
        assert_eq!(medium.constitution(), before.constitution());
        assert_eq!(medium.current(), before.current());
        assert_eq!(medium.resident().carried(), before.carried());
        assert_eq!(medium.resident().recording(), before.recording());
        assert_eq!(medium.resident().held_contact_variation().unwrap().columns(),
            before.held_contact_variation().unwrap().columns());
        assert_eq!(medium.resident().held_contact_variation().unwrap().reading(),
            before.held_contact_variation().unwrap().reading());
    }

    #[test]
    fn recorded_source_ingress_reopens_the_raw_lattice_point_before_pressure_continuation() {
        use crate::hnn::encoding::{BoundaryIncidence, DrivenEntrance};
        use crate::hnn::field::{CribDeclaration, FieldDeclaration, RingDeclaration};
        use crate::geometry::{RatVec3, screw::ScrewGenerator};
        let ring = |lock: Vec<u64>| RingDeclaration {
            period: 2,
            screw: ScrewGenerator::new(RatVec3::from_i64(0, 0, 1), RatVec3::zero()),
            placements: (0..2).map(|node| FieldDeclaration::quarter_turn(node, 2)).collect(),
            lock, reflector: vec![0, 1], admittance: integer(2), initial: 0,
        };
        let field = Field::declare(FieldDeclaration {
            rings: vec![ring(vec![]), ring(vec![0, 1]), ring(vec![])],
            contacts: vec![support::contact(0, 2, 1, 0), support::contact(1, 2, 1, 0)],
            loops: Vec::new(), sources: vec![0, 1], offsets: Vec::new(), alphabet: 2,
            step: integer(1), exponent_grain: 1,
            receivers: vec![ReceiverDeclaration {
                ring: 2, aperture: 2, tolerance: rat(1, 16), depth: 2,
                prior: crate::compression::landmark::context::StopPrior::half(), mass: 1,
                base: crate::compression::landmark::context::BaseMeasure::Even,
                receiving_prior: 0,
            }],
            crib: CribDeclaration { window: 16, offset: 1 }, population: 1 << 16,
            lattice: Default::default(),
        }.by_lattice_rule()).unwrap();
        let mut theta = Constitution::initial(&field, CAMPAIGN_ONE_BUDGET).unwrap();
        for g in 0..field.rings().len() {
            let n = field.ring(g).width();
            // The element owner requires one shaped slice per standing coordinate. Null
            // slices keep this fixed numeric ingress fixture independent of the moved lift.
            let slices = (0..n).map(|_| (vec![Rat::zero(); n], vec![Rat::zero(); n])).collect();
            theta = theta.with_element(g, ExactRatMatrix::identity(n).unwrap(),
                ExactRatMatrix::zero(n, n).unwrap(), slices).unwrap();
        }
        for a in 0..field.contacts().len() {
            let identity = ExactRatMatrix::identity(field.contact(a).width()).unwrap();
            theta = theta.with_channel(a, identity.clone(), identity.clone(), identity).unwrap();
        }
        let width = field.ring(0).width();
        let identity = ExactRatMatrix::identity(width).unwrap();
        theta = theta.with_ring_resonator(&field, 0, ResonatorMaterial::new(identity.clone(),
            identity, ExactRatMatrix::zero(width, width).unwrap(), None).unwrap()).unwrap();
        // This fixed physical-port fixture is off the transient lattice. It is a split-law
        // falsifier, not a learned source prior or an authored answer.
        let source_port = theta.source_port(1).unwrap().scaled(&rat(2, 3));
        theta = theta.with_ports(1, None, Some(source_port), None).unwrap();
        let current = Current::at_rest(&field);
        let receiver = field.receivers()[0].clone();
        let steps = learning::phases(&field, &theta, &current).junction_steps();
        let mut allowance = budget(&field, &theta, &current, 4);
        let ops = Operands::at_cut(&field, &theta, &current).unwrap();
        let mut shape = EndChange::rest(&field, &ops);
        let states = change_values_mut(&mut shape).count();
        let parameters: usize = (0..field.contacts().len()).map(|a|
            [theta.contact_storage(a),theta.contact_stiffness(a),theta.contact_dissipation(a)]
                .iter().map(|m| m.rows()*m.columns()).sum::<usize>()).sum();
        allowance.ratios = allowance.ratios.max(6*parameters*states+states+parameters+1)
            .max(receiver.aperture*2*field.alphabet()*(2*parameters+states));
        allowance.bits = u64::MAX; // Transport fixture, no semantic capacity claim.
        let entrance = DrivenEntrance::found(&field, 1,
            BoundaryIncidence::declared(vec![0, 1]).unwrap()).unwrap();
        let cells = entrance.admit(&field, &[vec![1]]).unwrap().remove(0);
        let empty = cells.part(0..0).unwrap();
        let wave = MatchedWave::new(integer(2), field.step().clone(),
            (0..4 * steps).map(|tick| rat((tick as i64 % 3) + 1, 7)).collect()).unwrap();
        let mut medium = PhysicalReceiver::new(&field, theta.clone(), current, WordOpening::Rest).unwrap();
        medium.receive_recorded_contact_blind(&empty, &receiver, &wave, 0,
            Some(RecordingDeclaration { ring: 0, coordinate: 0, lattice: Some(Lattice::new(32)) }),
            Some(allowance)).unwrap();
        medium.declare_finite_contact_error_box(rat(1,65536),
            Rat::from_integer(num_bigint::BigInt::from(1)<<32)).unwrap();
        let old_policy = medium.resident().held_contact_variation().unwrap().finite_error_future().unwrap().clone();
        let old_columns = medium.resident().held_contact_variation().unwrap().columns();
        let mut expected_radii = medium.resident().held_contact_variation().unwrap().column_radii();
        for radius in &mut expected_radii {
            let start = field.ring(0).width();
            radius[start..start+field.ring(1).width()].fill(Rat::zero());
        }
        let before = medium.resident().fork().unwrap();
        let stage = medium.resident().prepare_recorded_source_ingress(None, &cells).unwrap();
        let staged_current = stage.current().clone();
        let source = Arc::new(stage.moment().clone());
        let mut charts = medium.resident().reception_charts();
        let mut prepared = medium.resident().reception_prepared_operands();
        let recording = medium.resident().recording().unwrap().clone();
        let carried = medium.resident().carried().unwrap().clone();
        let old_moment = Arc::new(SourceMoment::open_with(&field, medium.current(), medium.constitution()).unwrap());
        let (old_word, _) = Word::continue_source_received_recorded_prepared(&field, &theta,
            medium.current(), old_moment, &mut charts, &carried, &recording, &mut prepared).unwrap();
        let (mut direct, point) = Word::open_source_received_recorded_point_prepared(&field,
            &theta, &staged_current, source.clone(), &mut charts, &WordOpening::Received {
                carry: carried.clone(), absorption: crate::hnn::word::Absorption::Nothing,
            }, RecordingOpening::Continue(&recording), &mut prepared).unwrap();
        let direct_j = medium.resident().held_contact_variation().unwrap()
            .entered_source_opening(&carried, old_word.operands(), &direct,
                &point.admitted, &point.canonical, &recording).unwrap();
        let preview_id = stage.id();
        assert!(medium.resident.publish_recorded_source_ingress(stage, point.canonical.clone(),
            point.recording.clone(), charts.clone(), prepared.clone(), None, &empty).is_err(),
            "Some-to-None cannot silently end the response during source publication");
        assert_eq!(medium.current(), before.current());
        assert_eq!(medium.resident().carried(), before.carried());
        assert_eq!(medium.resident().recording(), before.recording());
        assert_eq!(medium.resident().moments().count(), before.moments().count());
        assert_eq!(medium.resident().held_contact_variation().unwrap().columns(), old_columns);
        assert_eq!(medium.resident().held_contact_variation().unwrap().finite_error_future(), Some(&old_policy));
        let ingress = medium.ingest_recorded_contact_source(None, &cells).unwrap();
        assert_eq!(ingress.moment, preview_id, "the refused publication consumed no issuer handle");
        assert_eq!(medium.resident().held_contact_variation().unwrap().column_radii(), expected_radii,
            "actual Pi zeros only non-recorded source uncertainty and preserves every other coordinate");
        assert_eq!(medium.resident().held_contact_variation().unwrap().finite_error_future(), Some(&old_policy));
        let mut absent = PhysicalReceiver::from_resident(&field, medium.resident().fork().unwrap()).unwrap();
        let old = absent.resident().held_contact_variation().unwrap().clone();
        absent.end_held_contact_variation().unwrap();
        let absent_frame = absent.current().clone();
        let absent_carry = absent.resident().carried().unwrap().clone();
        let absent_recording = absent.resident().recording().unwrap().clone();
        let absent_address = absent.resident().address().clone();
        let count = absent.resident().moments().count();
        let stage = absent.resident().prepare_recorded_source_ingress(None, &cells).unwrap();
        let mut staged_charts = absent.resident().reception_charts();
        let mut staged_prepared = absent.resident().reception_prepared_operands();
        let (_, staged_opening) = Word::open_source_received_recorded_point_prepared(&field,
            absent.constitution(), stage.current(), Arc::new(stage.moment().clone()),
            &mut staged_charts, &WordOpening::Received { carry: absent_carry.clone(),
                absorption: crate::hnn::word::Absorption::Nothing },
            RecordingOpening::Continue(&absent_recording), &mut staged_prepared).unwrap();
        assert!(absent.resident.publish_recorded_source_ingress(stage, staged_opening.canonical,
            staged_opening.recording, staged_charts, staged_prepared, Some(old), &empty).is_err(),
            "None-to-Some cannot manufacture a derivative at source publication");
        assert_eq!(absent.current(), &absent_frame);
        assert_eq!(absent.resident().carried(), Some(&absent_carry));
        assert_eq!(absent.resident().recording(), Some(&absent_recording));
        assert_eq!(absent.resident().address(), &absent_address);
        assert_eq!(absent.resident().moments().count(), count);
        assert!(absent.resident().held_contact_variation().is_none());
        assert!(absent.ingest_recorded_contact_source(Some(&ingress.moment), &cells).is_err(),
            "a foreign reissued resident handle is not source authority");
        let recorded_packet = support::encoded(&field, &[1]);
        assert!(absent.ingest_recorded_contact_source(None, &recorded_packet).is_err(),
            "an ended differential never permits symbolic imposition on the recording");
        assert_eq!(absent.current(), &absent_frame);
        assert_eq!(absent.resident().carried(), Some(&absent_carry));
        assert_eq!(absent.resident().recording(), Some(&absent_recording));
        assert_eq!(absent.resident().moments().count(), count);
        assert_eq!(ingress.opening, point);
        assert!(ingress.opening.source.closes());
        assert_ne!(point.canonical.change.storage[1], point.opened.change.storage[1],
            "publishing the rounded source input would omit a nonzero opening remainder");
        assert!(point.source.error.storage[1].iter().any(|value| !value.is_zero()));
        assert_eq!(medium.resident().carried(), Some(&point.canonical));
        assert_eq!(medium.current(), &staged_current);
        assert_eq!(medium.current().lift()[0], before.current().lift()[0]);
        assert_ne!(medium.current().lift()[1], before.current().lift()[1]);
        assert_eq!(medium.constitution(), before.constitution());
        assert_eq!(medium.resident().recording(), before.recording());
        assert_eq!(ingress.variation.as_ref().expect("existing transported response").words, before.held_contact_variation().unwrap().reading().words);
        assert_eq!(ingress.variation.as_ref().expect("existing transported response").column_ticks, before.held_contact_variation().unwrap().reading().column_ticks);
        assert_eq!(ingress.variation.as_ref().expect("existing transported response").next_tick, before.held_contact_variation().unwrap().reading().next_tick);
        assert_eq!(medium.resident().held_contact_variation().unwrap().columns(), direct_j.columns());
        assert_eq!(medium.resident().bound_recorded_source().unwrap(), source.as_ref());

        // The direct zero-tick Word and the published canonical input must run the SAME actual
        // pressures, solves and nonzero split feedback. No source injection is repeated here.
        let opened = direct_j.opened(&direct).unwrap();
        let mut direct_j = direct_j.run_recorded_live(&mut direct, &wave, steps, steps,
            &opened, |_, _| Ok(())).unwrap();
        let actual = medium.receive_recorded_contact_continuing_blind(&empty, &receiver,
            &wave, steps).unwrap();
        assert!(actual.closes());
        assert!(actual.opening.imposed.is_zero() && actual.opening.absorbed.is_zero());
        assert_eq!(actual.carry, direct.reception_end().unwrap());
        assert_eq!(actual.recording, direct.recording_carry().unwrap());
        assert_eq!(medium.resident().held_contact_variation().unwrap().columns(), direct_j.columns());
        assert_eq!(medium.resident().held_contact_variation().unwrap().reading(), direct_j.reading());
        let direct_carry = direct.reception_end().unwrap();
        let direct_recording = direct.recording_carry().unwrap();
        let (mut direct_next, _) = Word::continue_source_received_recorded_prepared(&field,
            &theta, &staged_current, source, &mut charts, &direct_carry,
            &direct_recording, &mut prepared).unwrap();
        let opened = direct_j.opened(&direct_next).unwrap();
        direct_j = direct_j.run_recorded_live(&mut direct_next, &wave, 2 * steps, steps,
            &opened, |_, _| Ok(())).unwrap();
        let later = medium.receive_recorded_contact_continuing_blind(&empty, &receiver,
            &wave, 2 * steps).unwrap();
        assert!(later.closes());
        assert_eq!(later.carry, direct_next.reception_end().unwrap());
        assert_eq!(later.recording, direct_next.recording_carry().unwrap());
        assert_eq!(medium.resident().held_contact_variation().unwrap().columns(), direct_j.columns());
        // An unscored source future is not silently replaced by the pre-existing fresh entry.
        // Both old communicating and blind impositions refuse before any native publication.
        let preserved = medium.resident().fork().unwrap();
        let bound = medium.resident().bound_recorded_source().unwrap().clone();
        assert!(medium.communicate_recorded_contact(&empty, &receiver, &wave, 3 * steps,
            None, None, |_| None).is_err());
        assert!(medium.receive_recorded_contact_blind(&empty, &receiver, &wave, 3 * steps,
            None, None).is_err());
        assert_eq!(medium.constitution(), preserved.constitution());
        assert_eq!(medium.current(), preserved.current());
        assert_eq!(medium.resident().carried(), preserved.carried());
        assert_eq!(medium.resident().recording(), preserved.recording());
        assert_eq!(medium.resident().held_contact_variation().unwrap().columns(),
            preserved.held_contact_variation().unwrap().columns());
        assert_eq!(medium.resident().held_contact_variation().unwrap().reading(),
            preserved.held_contact_variation().unwrap().reading());
        assert_eq!(medium.resident().bound_recorded_source().unwrap(), &bound);
        assert_eq!(medium.resident().moment(&ingress.moment), Some(&bound));
        let mut cursor = crate::hnn::ratio::PacketPhaseCursor::open(&field, &cells,
            medium.current(), &receiver).unwrap();
        let selected = medium.communicate_recorded_contact_region_continuing(&empty, &receiver,
            &wave, 3 * steps, |issued| {
                assert_eq!(issued.scope().current(), &staged_current);
                let region = cursor.next_region(&field, issued.scope().current(), &receiver)?.unwrap();
                Ok(Some(issued.answer(region, vec![true, false])?))
            }).unwrap();
        assert!(selected.closes());
        assert!(selected.held_comparison.as_ref().unwrap().is_some());
        assert!(selected.held_publication.as_ref().unwrap().is_some());
        let region = selected.region.as_ref().unwrap();
        assert_eq!(region.occurrences, 0..1);
        assert_eq!(region.delivered_extent, 1);
        assert_eq!(region.observed, vec![true, false]);
        assert_eq!(medium.current(), &staged_current);
        assert_eq!(selected.recording.as_ref().unwrap().ticks(), 4 * steps);
        assert_eq!(medium.resident().bound_recorded_source().unwrap(), &bound);
        assert_eq!(medium.resident().moment(&ingress.moment), Some(&bound));
        medium.end_held_contact_variation();
        assert!(medium.resident().continuing_state(1).is_err(),
            "cold save cannot silently omit the entered source future after ending J");
    }

    #[test]
    fn a_zero_observer_bootstraps_from_the_same_recorded_comparison_then_returns_to_contacts() {
        let (field, theta, current) = fixture();
        let receiver = field.receivers()[0].clone();
        let theta = theta.with_ports(receiver.ring, None, None,
            Some(ExactRatMatrix::zero(2 * field.alphabet(), field.ring(receiver.ring).width()).unwrap()))
            .unwrap();
        let phases = learning::phases(&field, &theta, &current);
        let steps = phases.junction_steps();
        let allowance = budget(&field, &theta, &current, 4);
        let empty = support::encoded(&field, &[]);
        let wave = MatchedWave::new(integer(2), field.step().clone(),
            (0..4 * steps).map(|tick| rat((tick as i64 % 3) + 1, 7)).collect()).unwrap();
        let mut medium = PhysicalReceiver::new(&field, theta, current, WordOpening::Rest).unwrap();
        medium.communicate_recorded_contact(&empty, &receiver, &wave, 0,
            Some(RecordingDeclaration { ring: 0, coordinate: 0, lattice: Some(Lattice::new(32)) }),
            Some(allowance), |_| None).unwrap();
        let bootstrap = medium.communicate_recorded_contact(&empty, &receiver, &wave, steps,
            None, None, |_| Some(ContactObservation {
                observed: support::encoded(&field, &[0]), compared: vec![true],
            })).unwrap();
        assert!(bootstrap.closes());
        let credit = bootstrap.held_comparison.as_ref().unwrap().as_ref().unwrap();
        assert!(credit.total.iter().all(Rat::is_zero), "R=0 returns no contact covector");
        let publication = bootstrap.held_publication.as_ref().unwrap().as_ref().unwrap();
        assert!(publication.comparison_return.factors().is_empty());
        assert!(publication.continuation.material.is_empty());
        let receiving = publication.receiving.as_ref().unwrap();
        assert!(receiving.before.entries().iter().all(Rat::is_zero));
        assert!(receiving.moved(), "bootstrap must move R itself, not only normal statistics");
        assert!(receiving.reading_changes.iter().flatten().any(|x| !x.is_zero()));
        assert_eq!(receiving.station_ticks, vec![steps + phases.first_epoch()]);
        assert!(publication.continuation.deposition_work.is_zero(),
            "observer-coordinate work is separate from canonical port storage");
        assert_eq!(bootstrap.blind_recording, bootstrap.recording);

        let joined = medium.communicate_recorded_contact(&empty, &receiver, &wave, 2 * steps,
            None, None, |_| Some(ContactObservation {
                observed: support::encoded(&field, &[0]), compared: vec![true],
            })).unwrap();
        assert!(joined.closes());
        let credit = joined.held_comparison.as_ref().unwrap().as_ref().unwrap();
        assert!(credit.total.iter().any(|x| !x.is_zero()),
            "the learned observer returns this later actual pressure comparison to contacts");
        let publication = joined.held_publication.as_ref().unwrap().as_ref().unwrap();
        let feedback = joined.blind_carry.contact_feedback.as_ref().unwrap();
        assert!(feedback.remainders().iter().flatten().any(|r| !r.is_zero()),
            "the actual CKD crossing must exercise a nonzero primal solve fibre");
        assert_eq!(publication.continuation.held.contact_feedback.as_ref(), Some(feedback));
        assert_eq!(publication.continuation.opened.contact_feedback.as_ref(), Some(feedback));
        assert_eq!(joined.carry.contact_feedback.as_ref(), Some(feedback));
        assert!(!publication.comparison_return.factors().is_empty());
        assert_eq!(publication.comparison_return.linear().len(), 1);
        assert!(publication.continuation.material.iter().any(|movement|
            movement.factor.entries().iter().any(|x| !x.is_zero())));
        let receiving = publication.receiving.as_ref().unwrap();
        assert!(receiving.moved());
        assert_eq!(receiving.station_ticks, vec![2 * steps + phases.first_epoch()]);
        assert_eq!(&publication.continuation.committed - &publication.continuation.before,
            publication.continuation.deposition_work);
        assert_eq!(joined.blind_recording, joined.recording);
        let later = medium.communicate_recorded_contact(&empty, &receiver, &wave, 3 * steps,
            None, None, |_| None).unwrap();
        assert!(later.closes());
        assert_eq!(later.recording.as_ref().unwrap().ticks(), 4 * steps);
    }

    #[test]
    fn actual_pressure_changes_the_bootstrapped_recorded_receiving_and_learning_response() {
        let (field, theta, current) = fixture();
        let receiver = field.receivers()[0].clone();
        let theta = theta.with_ports(receiver.ring, None, None,
            Some(ExactRatMatrix::zero(2 * field.alphabet(), field.ring(receiver.ring).width()).unwrap()))
            .unwrap();
        let phases = learning::phases(&field, &theta, &current);
        let steps = phases.junction_steps();
        let probe_words = 4;
        let allowance = budget(&field, &theta, &current, 2 + probe_words);
        let empty = support::encoded(&field, &[]);
        let observed = support::encoded(&field, &[0]);
        let warm = MatchedWave::new(integer(2), field.step().clone(),
            (0..2 * steps).map(|tick| rat((tick as i64 % 3) + 1, 7)).collect()).unwrap();
        let mut medium = PhysicalReceiver::new(&field, theta, current, WordOpening::Rest).unwrap();
        medium.communicate_recorded_contact(&empty, &receiver, &warm, 0,
            Some(RecordingDeclaration { ring: 0, coordinate: 0, lattice: Some(Lattice::new(32)) }),
            Some(allowance), |_| None).unwrap();
        let bootstrap = medium.communicate_recorded_contact(&empty, &receiver, &warm, steps,
            None, None, |_| Some(ContactObservation { observed: observed.clone(), compared: vec![true] }))
            .unwrap();
        assert!(bootstrap.closes());
        assert!(bootstrap.held_publication.as_ref().unwrap().as_ref().unwrap()
            .receiving.as_ref().unwrap().moved());
        let mut driven = PhysicalReceiver::from_resident(&field, medium.resident().fork().unwrap()).unwrap();
        let mut free = PhysicalReceiver::from_resident(&field, medium.resident().fork().unwrap()).unwrap();
        assert_eq!(driven.constitution(), free.constitution());
        assert_eq!(driven.current(), free.current());
        assert_eq!(driven.resident().carried(), free.resident().carried());
        assert_eq!(driven.resident().recording(), free.resident().recording());
        assert_eq!(driven.resident().held_contact_variation().unwrap().columns(),
            free.resident().held_contact_variation().unwrap().columns());
        let drive = MatchedWave::new(integer(2), field.step().clone(),
            (0..probe_words * steps).map(|tick| rat((tick as i64 % 3) + 1, 7)).collect()).unwrap();
        let zero = MatchedWave::new(integer(2), field.step().clone(),
            vec![Rat::zero(); probe_words * steps]).unwrap();
        eprintln!("{{\"kind\":\"recorded_pressure_intervention_input\",\"recorded_ring\":0,\"coordinate\":0,\"starting_tick\":{},\"words\":{probe_words},\"full_ticks_per_word\":{steps},\"pressure\":{},\"zero_new_inflow\":{}}}",
            driven.resident().recording().unwrap().ticks(), exact_json(drive.samples()),
            exact_json(zero.samples()));
        let fixed_reader = driven.constitution().receiving_map(receiver.ring).unwrap().clone();
        let mut feature_difference = false;
        let mut logit_difference = false;
        let mut grain_difference = false;
        let mut driven_last = None;
        let mut free_last = None;
        for word in 0..probe_words {
            let compare = word + 1 == probe_words;
            let actual = driven.communicate_recorded_contact(&empty, &receiver, &drive, word * steps,
                None, None, |_| compare.then(|| ContactObservation {
                    observed: observed.clone(), compared: vec![true],
                })).unwrap();
            let control = free.communicate_recorded_contact(&empty, &receiver, &zero, word * steps,
                None, None, |_| compare.then(|| ContactObservation {
                    observed: observed.clone(), compared: vec![true],
                })).unwrap();
            assert!(actual.closes() && control.closes());
            assert_eq!(actual.boundary.chart(), control.boundary.chart());
            for (station, (a, z)) in actual.boundary.readings().iter()
                .zip(control.boundary.readings()).enumerate() {
                assert_eq!(a.tick, z.tick);
                assert_eq!(a.crossing, z.crossing);
                assert_eq!(fixed_reader.apply(&actual.station_features[station]).unwrap(), a.read.logits);
                assert_eq!(fixed_reader.apply(&control.station_features[station]).unwrap(), z.read.logits);
                feature_difference |= actual.station_features[station] != control.station_features[station];
                logit_difference |= a.read.logits != z.read.logits;
                grain_difference |= a.read.cells.iter().zip(&z.read.cells)
                    .any(|(a, z)| a.carry != z.carry || a.phase != z.phase);
                emit_pressure_station("pressure", word, receiver.ring, actual.boundary.grain(), a,
                    &actual.station_features[station]);
                emit_pressure_station("zero_new_inflow", word, receiver.ring, control.boundary.grain(), z,
                    &control.station_features[station]);
                let difference = |a: &[Rat], z: &[Rat]| a.iter().zip(z)
                    .map(|(a, z)| a-z).collect::<Vec<_>>();
                let feature_delta = difference(&actual.station_features[station],
                    &control.station_features[station]);
                let logit_delta = difference(&a.read.logits, &z.read.logits);
                assert_eq!(fixed_reader.apply(&feature_delta).unwrap(), logit_delta,
                    "the two actual input passages are read through the same learned observer");
                eprintln!("{{\"kind\":\"recorded_pressure_station_difference\",\"word\":{word},\"receiver\":{},\"tick\":{},\"feature_delta\":{},\"logit_delta\":{},\"phase_delta\":{}}}",
                    receiver.ring, a.tick, exact_json(&feature_delta), exact_json(&logit_delta),
                    exact_json(&difference(&a.read.phases, &z.read.phases)));
            }
            if !compare {
                assert_eq!(driven.constitution(), free.constitution(),
                    "no material is changed during the matched blind pressure intervention");
            }
            driven_last = Some(actual);
            free_last = Some(control);
        }
        assert!(feature_difference && logit_difference,
            "actual exterior pressure must change the receiving feature and learned-reader series");
        let driven_last = driven_last.unwrap();
        let free_last = free_last.unwrap();
        let actual_credit = driven_last.held_comparison.as_ref().unwrap().as_ref().unwrap();
        let zero_credit = free_last.held_comparison.as_ref().unwrap().as_ref().unwrap();
        emit_pressure_return("pressure", &driven_last);
        emit_pressure_return("zero_new_inflow", &free_last);
        eprintln!("{{\"kind\":\"recorded_pressure_intervention_scope\",\"words\":{probe_words},\"full_ticks_per_word\":{steps},\"receiver\":{},\"feature_distinguished\":{feature_difference},\"logits_distinguished\":{logit_difference},\"amplitude_grain_distinguished\":{grain_difference}}}", receiver.ring);
        let difference = |a: &[Rat], z: &[Rat]| a.iter().zip(z)
            .map(|(a, z)| a-z).collect::<Vec<_>>();
        eprintln!("{{\"kind\":\"recorded_pressure_material_return_difference\",\"within_word_delta\":{},\"carried_delta\":{},\"total_delta\":{}}}",
            exact_json(&difference(&actual_credit.within_word, &zero_credit.within_word)),
            exact_json(&difference(&actual_credit.carried, &zero_credit.carried)),
            exact_json(&difference(&actual_credit.total, &zero_credit.total)));
        assert_ne!(actual_credit.total, zero_credit.total,
            "the same counterpart must return different material covectors from different pressure arrivals");
        let actual_publication = driven_last.held_publication.as_ref().unwrap().as_ref().unwrap();
        let zero_publication = free_last.held_publication.as_ref().unwrap().as_ref().unwrap();
        assert!(actual_publication.receiving.as_ref().is_some_and(ReceivingMaterialMove::moved)
            || actual_publication.continuation.material.iter().any(|movement|
                movement.factor.entries().iter().any(|value| !value.is_zero())));
        assert_ne!((actual_publication.receiving.as_ref().map(|move_| &move_.difference),
                    &actual_publication.continuation.material),
                   (zero_publication.receiving.as_ref().map(|move_| &move_.difference),
                    &zero_publication.continuation.material),
            "pressure changes an actual applied response, not merely the commit stamp");
    }

    #[test]
    fn named_blind_recording_keeps_rich_columns_and_later_actual_joint_return() {
        let (field, theta, current) = fixture();
        let receiver = field.receivers()[0].clone();
        let phases = learning::phases(&field, &theta, &current);
        let steps = phases.junction_steps();
        let blind_words = 3;
        let allowance = budget(&field, &theta, &current, blind_words + 1);
        let wave = MatchedWave::new(integer(2), field.step().clone(),
            (0..(blind_words + 1) * steps).map(|tick| rat((tick as i64 % 3) + 1, 7)).collect()).unwrap();
        let empty = support::encoded(&field, &[]);
        let mut rich = PhysicalReceiver::new(&field, theta.clone(), current.clone(), WordOpening::Rest).unwrap();
        let mut blind = PhysicalReceiver::new(&field, theta, current, WordOpening::Rest).unwrap();
        for word in 0..blind_words {
            let bind = (word == 0).then_some(RecordingDeclaration {
                ring: 0, coordinate: 0, lattice: Some(Lattice::new(32)),
            });
            let begin = (word == 0).then_some(allowance);
            assert_eq!(rich.declared_contact_steps(&receiver).unwrap(), steps);
            assert_eq!(blind.declared_contact_steps(&receiver).unwrap(), steps);
            let expected = rich.communicate_recorded_contact(&empty, &receiver, &wave,
                word * steps, bind, begin, |_| None).unwrap();
            let actual = blind.receive_recorded_contact_blind(&empty, &receiver, &wave,
                word * steps, bind, begin).unwrap();
            assert!(expected.closes() && actual.closes());
            assert_eq!(actual.opening, expected.opening);
            assert_eq!(actual.opening_split, expected.opening_split);
            assert_eq!(actual.opening_error, expected.opening_error);
            assert_eq!(actual.balances, expected.balances);
            assert_eq!(actual.word, expected.word);
            assert_eq!(actual.carry, expected.carry);
            assert_eq!(Some(&actual.recording), expected.recording.as_ref());
            assert_eq!(rich.constitution(), blind.constitution());
            assert_eq!(rich.current(), blind.current());
            let rich_j = rich.resident().held_contact_variation().unwrap();
            let blind_j = blind.resident().held_contact_variation().unwrap();
            assert_eq!(rich_j.columns(), blind_j.columns());
            assert!(blind_j.columns().iter().any(|column|
                column.storage.iter().chain(column.arrivals.iter().flatten())
                    .chain(column.states.iter().flatten())
                    .chain(column.resonators.iter().flatten().flatten()).flatten()
                    .any(|value| !value.is_zero())),
                "the matched blind passage must carry an actual material response");
            assert_eq!(rich_j.coordinates(), blind_j.coordinates());
            assert_eq!(rich_j.action(), blind_j.action());
            assert_eq!(rich_j.linearization(), blind_j.linearization());
            assert_eq!(rich_j.reading().words, blind_j.reading().words);
            assert_eq!(rich_j.reading().next_tick, blind_j.reading().next_tick);
            assert_eq!(rich_j.reading().parameters, blind_j.reading().parameters);
            assert_eq!(rich_j.reading().state_coordinates, blind_j.reading().state_coordinates);
            assert_eq!(rich_j.reading().retained_ratios, blind_j.reading().retained_ratios);
            assert!(rich_j.reading().column_ticks > blind_j.reading().column_ticks,
                "omitted opening-state columns are not falsely charged or reset");
            assert_eq!(blind_j.reading().column_ticks,
                (word + 1) * steps * blind_j.coordinates().len());
        }
        let expected = rich.communicate_recorded_contact(&empty, &receiver, &wave,
            blind_words * steps, None, None, |_| Some(ContactObservation {
                observed: support::encoded(&field, &[0]), compared: vec![true],
            })).unwrap();
        let actual = blind.communicate_recorded_contact(&empty, &receiver, &wave,
            blind_words * steps, None, None, |_| Some(ContactObservation {
                observed: support::encoded(&field, &[0]), compared: vec![true],
            })).unwrap();
        assert!(expected.closes() && actual.closes());
        assert_eq!(expected.boundary, actual.boundary);
        assert_eq!(expected.station_features, actual.station_features);
        let expected_credit = expected.held_comparison.as_ref().unwrap().as_ref().unwrap();
        let actual_credit = actual.held_comparison.as_ref().unwrap().as_ref().unwrap();
        assert_eq!(expected_credit.ratio, actual_credit.ratio);
        assert_eq!(expected_credit.within_word, actual_credit.within_word);
        assert_eq!(expected_credit.carried, actual_credit.carried);
        assert!(actual_credit.carried.iter().any(|value| !value.is_zero()),
            "later comparison must consume a nonzero delayed return from the blind Words");
        assert_eq!(expected_credit.total, actual_credit.total);
        assert_eq!(expected_credit.metric, actual_credit.metric);
        let expected_publication = expected.held_publication.as_ref().unwrap().as_ref().unwrap();
        let actual_publication = actual.held_publication.as_ref().unwrap().as_ref().unwrap();
        assert_eq!(expected_publication.comparison_return, actual_publication.comparison_return);
        // These are two actual producers, so their source identities must differ even when
        // all executed coefficients, returned covectors and material actions agree. Check
        // each receipt against its own retained source before comparing the numerical read.
        let rich_source = rich.resident().recorded_continuation_source().unwrap()
            as *const SourceMoment as usize;
        let blind_source = blind.resident().recorded_continuation_source().unwrap()
            as *const SourceMoment as usize;
        assert_ne!(rich_source, blind_source);
        let numerical_publication = |publication: &HeldContactPublication, own_source: usize| {
            let scope = publication.contact_candidate_scope.unwrap();
            let ContactCandidateScope::RecordedConditional { source_identity, .. } = scope;
            assert_eq!(source_identity, own_source);
            assert_eq!(publication.publication.contact_candidate_scope, Some(scope));
            for (_, step) in &publication.publication.steps {
                assert_eq!(step.contact_candidate_scope, Some(scope));
            }
            let mut reading = publication.publication.clone();
            if let Some(ContactCandidateScope::RecordedConditional { source_identity, .. }) =
                &mut reading.contact_candidate_scope
            {
                *source_identity = 0;
            }
            for (_, step) in &mut reading.steps {
                if let Some(ContactCandidateScope::RecordedConditional { source_identity, .. }) =
                    &mut step.contact_candidate_scope
                {
                    *source_identity = 0;
                }
            }
            reading
        };
        assert_eq!(numerical_publication(expected_publication, rich_source),
            numerical_publication(actual_publication, blind_source));
        assert_eq!(expected_publication.continuation, actual_publication.continuation);
        assert_eq!(expected_publication.receiving, actual_publication.receiving);
        assert!(actual_publication.receiving.as_ref().is_some_and(ReceivingMaterialMove::moved),
            "the matched publication must move its actual receiving map");
        assert!(actual_publication.continuation.material.iter().any(|movement|
            movement.factor.entries().iter().any(|value| !value.is_zero())),
            "the matched publication must move actual contact material, not only statistics");
        assert_eq!(rich.constitution(), blind.constitution());
        assert_eq!(rich.resident().carried(), blind.resident().carried());
        assert_eq!(rich.resident().recording(), blind.resident().recording());
        assert_eq!(rich.resident().held_contact_variation().unwrap().columns(),
            blind.resident().held_contact_variation().unwrap().columns());
        assert!(rich.resident().held_contact_variation().unwrap().reading().column_ticks
            > blind.resident().held_contact_variation().unwrap().reading().column_ticks);
    }

    fn exact_json(values: &[Rat]) -> String {
        format!("[{}]", values.iter().map(|value| format!("\"{value}\""))
            .collect::<Vec<_>>().join(","))
    }

    fn emit_pressure_station(arm: &str, word: usize, receiver: usize, grain: u64,
        reading: &StationRead, feature: &[Rat]) {
        let cells = reading.read.cells.iter().map(|cell| format!(
            "{{\"carry\":\"{}\",\"phase\":{},\"fibre\":\"{}\"}}", cell.carry, cell.phase, cell.fibre))
            .collect::<Vec<_>>().join(",");
        eprintln!("{{\"kind\":\"recorded_pressure_station\",\"arm\":\"{arm}\",\"word\":{word},\"receiver\":{receiver},\"tick\":{},\"crossing\":{},\"grain\":{grain},\"feature\":{},\"logits\":{},\"phases\":{},\"amplitude_cells\":[{cells}]}}",
            reading.tick, reading.crossing, exact_json(feature), exact_json(&reading.read.logits),
            exact_json(&reading.read.phases));
    }

    fn emit_pressure_return(arm: &str, response: &ContactCommunication) {
        let credit = response.held_comparison.as_ref().unwrap().as_ref().unwrap();
        let publication = response.held_publication.as_ref().unwrap().as_ref().unwrap();
        eprintln!("{{\"kind\":\"recorded_pressure_material_return\",\"arm\":\"{arm}\",\"within_word\":{},\"carried\":{},\"total\":{},\"canonical_work\":\"{}\"}}",
            exact_json(&credit.within_word), exact_json(&credit.carried), exact_json(&credit.total),
            publication.continuation.deposition_work);
        if let Some(receiving) = &publication.receiving {
            eprintln!("{{\"kind\":\"recorded_pressure_observer_move\",\"arm\":\"{arm}\",\"receiver\":{},\"rows\":{},\"columns\":{},\"difference\":{}}}",
                receiving.receiver, receiving.difference.rows(), receiving.difference.columns(),
                exact_json(receiving.difference.entries()));
            for (tick, change) in receiving.station_ticks.iter().zip(&receiving.reading_changes) {
                eprintln!("{{\"kind\":\"recorded_pressure_observer_reading_change\",\"arm\":\"{arm}\",\"tick\":{tick},\"change\":{}}}", exact_json(change));
            }
        }
        for movement in &publication.continuation.material {
            eprintln!("{{\"kind\":\"recorded_pressure_contact_move\",\"arm\":\"{arm}\",\"contact\":{},\"family\":\"{:?}\",\"rows\":{},\"columns\":{},\"factor_difference\":{}}}",
                movement.contact, movement.family, movement.factor.rows(), movement.factor.columns(),
                exact_json(movement.factor.entries()));
        }
    }

    #[test]
    fn prospective_recorded_origin_preserves_nonzero_canonical_rate_and_pairs_an_independent_local_return() {
        let (field, theta, current) = fixture();
        let receiver = field.receivers()[0].clone();
        let empty = support::encoded(&field, &[]);
        let allowance = budget(&field, &theta, &current, 4);
        let steps = learning::phases(&field, &theta, &current).junction_steps();
        let wave = MatchedWave::new(integer(2), field.step().clone(),
            (0..3*steps).map(|k| rat((k as i64 % 3)+1,7)).collect()).unwrap();
        let targets = [support::encoded(&field, &[0]), support::encoded(&field, &[1])];
        let mut medium = PhysicalReceiver::new(&field, theta, current, WordOpening::Rest).unwrap();
        medium.receive_recorded_contact_blind(&empty, &receiver, &wave, 0,
            Some(RecordingDeclaration { ring: 0, coordinate: 0, lattice: Some(Lattice::new(32)) }),
            Some(allowance)).unwrap();
        let warm = medium.communicate_recorded_contact_continuing(&empty, &receiver, &wave, steps,
            |_| Some(ContactObservation { observed: targets[0].clone(), compared: vec![true] })).unwrap();
        let published = warm.held_publication.as_ref().unwrap().as_ref().unwrap();
        assert!(published.continuation.material.iter().any(|m| m.factor.entries().iter().any(|x| !x.is_zero())));
        let canonical = medium.resident().carried().unwrap().clone();
        assert!(canonical.change.states.iter().any(|[_,w]| w.iter().any(|x| !x.is_zero())));
        let material = medium.constitution().clone();
        let frame = medium.current().clone();
        let recording = medium.resident().recording().unwrap().clone();
        let source = medium.resident().recorded_continuation_source().unwrap().clone();
        let charts_before = format!("{:?}", medium.resident().reception_charts());
        let prepared_before = format!("{:?}", medium.resident().reception_prepared_operands());
        let mut charts = medium.resident().reception_charts();
        let mut prepared = medium.resident().reception_prepared_operands();
        let (mut oracle_word, opened) = Word::continue_source_received_recorded_prepared(
            &field, &material, &frame, Arc::new(source.clone()), &mut charts,
            &canonical, &recording, &mut prepared).unwrap();
        assert!(opened.source.error.states.iter().any(|[_, rate]| rate.iter().any(|x| !x.is_zero())),
            "the canonical origin differs from its rounded opened representative");
        medium.end_held_contact_variation().unwrap();
        let origin = medium.begin_recorded_contact_translation_scope(allowance).unwrap();
        assert_eq!(origin.words, 0);
        assert_eq!(origin.next_tick, canonical.ticks);
        assert_eq!(medium.resident().carried(), Some(&canonical));
        assert_eq!(medium.resident().recording(), Some(&recording));
        assert_eq!(medium.constitution(), &material);
        assert_eq!(medium.current(), &frame);
        assert_eq!(medium.resident().recorded_continuation_source().unwrap(), &source);
        assert_eq!(format!("{:?}", medium.resident().reception_charts()), charts_before);
        assert_eq!(format!("{:?}", medium.resident().reception_prepared_operands()), prepared_before);
        let held = medium.resident().held_contact_variation().unwrap().clone();
        assert!(held.columns().iter().all(|c| change_values_mut(&mut c.clone()).all(|x| x.is_zero())));
        let mut foreign = canonical.clone();
        foreign.change.storage[receiver.ring][0] += rat(1,7);
        assert!(HeldContactVariation::begin_on_canonical_word(&oracle_word, &foreign, allowance,
            ContactVariationAction::RealizedFactorTranslation).is_err());
        let mut columns = held.columns();
        let mut station_columns = None;
        let phases = learning::phases(&field, &material, &frame);
        for sample in 0..steps {
            oracle_word.receive_recorded_with(&wave, 2*steps+sample, Some(&mut |tick| {
                if tick.index == phases.first_epoch() { station_columns = Some(columns.clone()); }
                for (column, coordinate) in columns.iter_mut().zip(held.coordinates()) {
                    let forms = crate::hnn::word::variation::coordinate_forms(&field, &material, coordinate)?;
                    *column = tick.contact_variation(column, coordinate.contact, &forms)?;
                }
                Ok(())
            })).unwrap();
        }
        let actual = medium.communicate_recorded_contact_continuing(&empty, &receiver, &wave, 2*steps,
            |_| Some(ContactObservation { observed: targets[1].clone(), compared: vec![true] })).unwrap();
        assert_eq!(actual.blind_carry, oracle_word.reception_end().unwrap());
        assert_eq!(actual.blind_recording.as_ref(), Some(&oracle_word.recording_carry().unwrap()));
        let comparison = actual.held_comparison.as_ref().unwrap().as_ref().unwrap();
        assert!(comparison.carried.iter().all(Rat::is_zero), "earlier ended passage has no returned derivative");
        let covector = comparison.ratio.covector().unwrap().logits().concat();
        let ops = oracle_word.operands().clone().unsplit().unwrap();
        let independent: Vec<Rat> = station_columns.unwrap().iter().map(|column| {
            let incoming: Vec<_> = ops.incident(receiver.ring).iter().map(|&a|
                column.arrivals[a][ops.end_slot(a, receiver.ring)].as_slice()).collect();
            let anchor = crate::hnn::propagation::participation(ops.weights(receiver.ring),
                &column.storage[receiver.ring], &incoming).unwrap();
            let face = material.receiving_map(receiver.ring).unwrap().apply(
                &field.ring(receiver.ring).rotate(&anchor, &frame.lift()[receiver.ring])).unwrap();
            face.iter().zip(&covector).map(|(x,g)| x*g).sum()
        }).collect();
        assert_eq!(comparison.total, independent);
        assert!(comparison.total.iter().any(|x| !x.is_zero()));
        assert!(actual.held_publication.as_ref().unwrap().is_some(), "the local native return reaches publication");
    }

}
