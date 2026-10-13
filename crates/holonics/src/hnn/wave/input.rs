//! Bounded backing input for the existing recorded reception.
//!
//! [definition; agent-inferred] Fetching amplitudes is not a physical section. For each explicitly
//! declared `ReceivingPhases`, the phased adapter gathers exactly `junction_steps() - 1` pressures
//! and calls `Reference::refine_recorded` (or its joined strand variant) once. The separately named
//! complete-contact adapter supplies all `junction_steps()` pressures to the actual full-tick
//! physical consumer, including the final hop. Both use `from = 0` and report their law. Varying the backing fetch size therefore leaves the
//! logical Words, their openings/remainder releases, receiver sections and publication events
//! unchanged. It does not assert invariance under changing those physical sections.
//!
//! The source-local span and the recording ring's actual clock are different coordinates. Both
//! are reported. The native `RecordingCarry` continues the ring and its remainders; this adapter
//! retains at most one Word's unaccepted exterior input, never a history of field states. Input
//! exhaustion or a refused forward does not acknowledge those amplitudes or advance the logical
//! source cursor. A typed comparison refusal can follow an admitted blind passage and does
//! acknowledge that passage. A partial backing read is kept for retry. The physical consumer owns
//! comparison/deposition; no filesystem, PCM codec, alignment or substitute learner belongs here.

use std::fmt;
use std::convert::Infallible;
use std::num::NonZeroUsize;
use std::ops::Range;

use crate::hnn::HnnError;
use crate::hnn::encoding::Encoded;
use crate::hnn::field::{Current, ReceiverDeclaration};
use crate::hnn::physical::PhysicalReceiver;
use crate::hnn::physical::communication::PhysicalBoundary;
use crate::hnn::physical::contact::{ContactCommunication, ContactObservation, RecordedContactBlindReception,
    RecordedPassageScope, RecordedRegionAnswer, RecordedRegionBoundary, RecordedSourceIngressReceipt};
use crate::hnn::port::{MomentId, PendingId, RefineReturn};
use crate::hnn::receiving::ReceivingPhases;
use crate::hnn::reference::{RecordingDeclaration, Reference, Resident};
use crate::hnn::word::variation::VariationBudget;
use crate::ratio::Rat;

use super::MatchedWave;

/// A finite backing fetch of exact pressure amplitudes. Each successful nonempty result contains
/// at most `maximum` consecutive amplitudes; empty means exhaustion at the current backing cursor.
/// An error must consume no amplitudes from the source. Fetch boundaries have no physical meaning.
pub trait ExactChunkSource {
    type Error;

    fn read_chunk(&mut self, maximum: NonZeroUsize) -> Result<Vec<Rat>, Self::Error>;
}

/// Refusals distinguish backing input from the existing native admission. They carry no fabricated
/// pressures and never turn an incomplete Word into a successful reception.
#[derive(Debug)]
pub enum InputError<E> {
    Source(E),
    Native(HnnError),
    Exhausted { required: usize, available: usize },
    ChunkTooLarge { maximum: usize, found: usize },
    SectionChanged { prepared: usize, requested: usize },
    CursorOverflow,
    Interface { what: &'static str },
}

impl<E: fmt::Display> fmt::Display for InputError<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Source(error) => write!(f, "backing input: {error}"),
            Self::Native(error) => write!(f, "recorded reception: {error}"),
            Self::Exhausted { required, available } => {
                write!(f, "incomplete recorded Word: needs {required} pressures, has {available}")
            }
            Self::ChunkTooLarge { maximum, found } => {
                write!(f, "backing fetch exceeds its declared maximum {maximum}: {found}")
            }
            Self::SectionChanged { prepared, requested } => {
                write!(f, "unaccepted Word needs {prepared} pressures, replacement asks for {requested}")
            }
            Self::CursorOverflow => write!(f, "the source-local or recording clock span exceeds its carrier"),
            Self::Interface { what } => write!(f, "recorded input interface: {what}"),
        }
    }
}

impl<E: std::error::Error + 'static> std::error::Error for InputError<E> {}

/// Actual admitted arrival metadata. `samples` is source-local; `ticks` is the continuing
/// recording ring's clock. Its exact arrival times are `h * ticks`, with `h = hop`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AcceptedSpan {
    pub source: String,
    pub samples: Range<usize>,
    pub recording: RecordingDeclaration,
    pub ticks: Range<usize>,
    pub hop: Rat,
    pub law: RecordedInputLaw,
}

/// The existing issued recorded read together with the exterior amplitudes it actually consumed.
/// Its pending handle still requires the caller's explicit comparison, release or discard.
pub struct InputReception {
    pub span: AcceptedSpan,
    pub pending: PendingId,
    pub returned: RefineReturn,
}

/// A complete-full-tick reception. Its comparison and publication results are the native
/// communication's actual results, including typed refusals after the blind carry was published.
/// Unlike [`InputReception`], there is no pending phased refine and no final junction-only tick.
pub struct ContactInputReception {
    pub span: AcceptedSpan,
    pub communication: ContactCommunication,
}

/// The same complete-full-tick passage with no observation issued on this Word. The native
/// blind owner retains the actual motion/recording/J and omits only the unused response read.
pub struct BlindContactInputReception {
    pub span: AcceptedSpan,
    pub reception: RecordedContactBlindReception,
}

/// A newly executed complete native Word on the declared matched termination. Its scope carries
/// actual physical ticks and `FreeTermination`, with no supplied samples. It cannot acknowledge a
/// backing-input span, and is not a fallback for missing pressure amplitudes.
pub struct FreeContactReception {
    pub input: RecordedPassageScope,
    pub communication: ContactCommunication,
}

pub struct BlindFreeContactReception {
    pub input: RecordedPassageScope,
    pub reception: RecordedContactBlindReception,
}

/// A separately named exterior connection, continuing the present source and contact differential
/// without reimposition. Each invocation executes one actual receiver-declared full-tick Word;
/// target phase projection alone never invokes it. No filesystem/fetch/cursor belongs to this law.
pub struct MatchedFreeTermination;

impl MatchedFreeTermination {
    pub fn communicate_recorded_contact_region<'t>(
        medium: &mut PhysicalReceiver<'_>, chart: &Encoded, receiver: &ReceiverDeclaration,
        observation: impl FnOnce(&RecordedRegionBoundary<'_, '_>)
            -> Result<Option<RecordedRegionAnswer<'t>>, HnnError>,
    ) -> Result<FreeContactReception, InputError<Infallible>> {
        let communication = medium.communicate_recorded_contact_region_free(chart, receiver, observation)
            .map_err(InputError::Native)?;
        let input = communication.recorded_input.as_ref()
            .expect("the named recorded free consumer reports its actual input law").clone();
        Ok(FreeContactReception { input, communication })
    }

    pub fn receive_recorded_contact(
        medium: &mut PhysicalReceiver<'_>, chart: &Encoded, receiver: &ReceiverDeclaration,
    ) -> Result<BlindFreeContactReception, InputError<Infallible>> {
        let reception = medium.receive_recorded_contact_free(chart, receiver).map_err(InputError::Native)?;
        let input = reception.input.clone();
        Ok(BlindFreeContactReception { input, reception })
    }
}

/// Actual symbolic information intake, separately from comparison/deposition. Source-lift movement
/// and the recording's pressure clock are different coordinates; the zero-tick ingress changes no
/// recording tick. `cells` is the prefix the native owner actually consumed, not the requested span.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AcceptedPacketSpan {
    pub source: String,
    pub sources: Vec<(usize, u64)>,
    pub requested: Range<usize>,
    pub cells: Range<usize>,
    pub before: Current,
    pub after: Current,
    pub recording_ticks: Range<usize>,
    pub carry_out: bool,
}

pub struct PacketInputReception {
    pub span: AcceptedPacketSpan,
    pub ingress: RecordedSourceIngressReceipt,
}

/// A finite actual packet borrowed at an exterior source boundary. Its zero-full-tick native
/// ingress is independent of prediction, target masks, score or publication success. The present
/// source moment is continued after every admitted prefix. Fetch partitions create no pressure
/// Word/comparison/deposit, and an ingress refusal leaves the offset and handle unchanged.
///
/// This is the native owner's declared constant-coefficient/source-opening scope, not arbitrary
/// physical repartition invariance. A joint-clock carry-out is returned explicitly; the caller
/// cannot silently close/rekey/reset an admitted source or omit the unconsumed suffix.
pub struct PacketInput<'p> {
    packet: &'p Encoded,
    identity: String,
    moment: Option<MomentId>,
    fetch: NonZeroUsize,
    offset: usize,
}

impl<'p> PacketInput<'p> {
    pub fn new(
        packet: &'p Encoded, identity: String, moment: Option<MomentId>, fetch: NonZeroUsize,
    ) -> Result<Self, InputError<Infallible>> {
        if identity.is_empty() {
            return Err(InputError::Interface { what: "actual packet intake declares its exterior source identity" });
        }
        Ok(Self { packet, identity, moment, fetch, offset: 0 })
    }

    pub fn offset(&self) -> usize { self.offset }
    pub fn moment(&self) -> Option<MomentId> { self.moment }
    pub fn complete(&self) -> bool { self.offset == self.packet.len() }

    /// Admit at most one bounded symbolic fragment through the existing actual native source
    /// owner, with no extra pressure, station face, teaching phase, comparison or publication.
    pub fn ingest_next(
        &mut self, medium: &mut PhysicalReceiver<'_>,
    ) -> Result<Option<PacketInputReception>, InputError<Infallible>> {
        if self.complete() { return Ok(None); }
        let end = self.offset.checked_add((self.packet.len() - self.offset).min(self.fetch.get()))
            .ok_or(InputError::CursorOverflow)?;
        let requested = self.offset..end;
        let part = self.packet.part(requested.clone()).map_err(HnnError::from)
            .map_err(InputError::Native)?;
        let before = medium.current().clone();
        let tick = medium.resident().recording().map_or(0, |recording| recording.ticks());
        let ingress = medium.ingest_recorded_contact_source(self.moment.as_ref(), &part)
            .map_err(InputError::Native)?;
        let count = ingress.ingested.forward.cells;
        debug_assert!(count <= requested.len(), "native ingress consumes only its supplied prefix");
        let next = self.offset + count;
        let span = AcceptedPacketSpan { source: self.identity.clone(), sources: self.packet.sources().to_vec(),
            requested, cells: self.offset..next, before, after: medium.current().clone(),
            recording_ticks: tick..medium.resident().recording().expect("native ingress retains the recording").ticks(),
            carry_out: ingress.ingested.forward.carry_out };
        self.offset = next;
        self.moment = Some(ingress.moment);
        Ok(Some(PacketInputReception { span, ingress }))
    }
}

/// The producing native law, retained beside each span; matching sample/tick counts do not
/// identify a junction-only phased section with a complete-full-tick physical section.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RecordedInputLaw {
    Phased,
    CompleteContact,
    CompleteWorld,
}

/// A source matched to a declared recording port. `fetch` bounds an I/O request, not the corpus,
/// constitution, number of arrivals or physical Word length. Buffering is bounded by the caller's
/// single logical Word. The constructor's `offset` must be the actual position of the supplied
/// backing source; it is exterior provenance, not an authenticated checkpoint identity.
pub struct MatchedInput<S> {
    source: S,
    identity: String,
    recording: RecordingDeclaration,
    admittance: Rat,
    hop: Rat,
    offset: usize,
    fetch: NonZeroUsize,
    required: Option<usize>,
    partial: Vec<Rat>,
    ready: Option<MatchedWave>,
    broken_source: bool,
    prepared_law: Option<RecordedInputLaw>,
}

impl<S: ExactChunkSource> MatchedInput<S> {
    pub fn new(
        source: S,
        identity: String,
        recording: RecordingDeclaration,
        admittance: Rat,
        hop: Rat,
        offset: usize,
        fetch: NonZeroUsize,
    ) -> Result<Self, InputError<S::Error>> {
        // Reuse the wave owner's positivity admission rather than restating it.
        MatchedWave::new(admittance.clone(), hop.clone(), Vec::new()).map_err(InputError::Native)?;
        if identity.is_empty() {
            return Err(InputError::Interface { what: "the exterior source identity is declared" });
        }
        Ok(Self {
            source, identity, recording, admittance, hop, offset, fetch,
            required: None, partial: Vec::new(), ready: None, broken_source: false,
            prepared_law: None,
        })
    }

    /// The first source-local amplitude not yet acknowledged by a successful native refine.
    pub fn offset(&self) -> usize {
        self.offset
    }

    /// Unacknowledged exterior amplitudes held for the current logical Word, including a partial
    /// fetch after exhaustion or a backing error. No earlier successful input is retained here.
    pub fn buffered(&self) -> usize {
        self.ready.as_ref().map_or(self.partial.len(), MatchedWave::len)
    }

    /// Whether this common resident has an actual native source binding to continue. This is a
    /// read of the native owner, not inferred from a target, handle value or nonzero storage.
    pub fn has_bound_source(&self, medium: &PhysicalReceiver<'_>) -> bool {
        medium.resident().recorded_continuation_source().is_ok()
    }

    fn prepare(&mut self, required: usize, law: RecordedInputLaw) -> Result<(), InputError<S::Error>> {
        if self.broken_source {
            return Err(InputError::Interface { what: "a backing source that violated its fetch bound cannot resume" });
        }
        if self.prepared_law.is_some_and(|prepared| prepared != law) {
            return Err(InputError::Interface {
                what: "an unaccepted section cannot switch between phased and complete-full-tick laws",
            });
        }
        self.prepared_law = Some(law);
        if let Some(prepared) = self.required {
            if prepared != required {
                return Err(InputError::SectionChanged { prepared, requested: required });
            }
        } else {
            self.required = Some(required);
        }
        if self.ready.is_some() {
            return Ok(());
        }
        while self.partial.len() < required {
            let remaining = required - self.partial.len();
            let maximum = self.fetch.get().min(remaining);
            let amplitudes = self.source.read_chunk(NonZeroUsize::new(maximum).expect("remaining is positive"))
                .map_err(InputError::Source)?;
            if amplitudes.len() > maximum {
                self.broken_source = true;
                return Err(InputError::ChunkTooLarge { maximum, found: amplitudes.len() });
            }
            if amplitudes.is_empty() {
                return Err(InputError::Exhausted { required, available: self.partial.len() });
            }
            self.partial.extend(amplitudes);
        }
        self.ready = Some(MatchedWave::new(
            self.admittance.clone(), self.hop.clone(), std::mem::take(&mut self.partial),
        ).map_err(InputError::Native)?);
        Ok(())
    }

    fn admission(&self, resident: &Resident) -> Result<(usize, Option<RecordingDeclaration>), InputError<S::Error>> {
        match resident.recording() {
            Some(carry) => {
                if carry.ring() != self.recording.ring
                    || carry.coordinate() != self.recording.coordinate
                    || carry.lattice() != self.recording.lattice
                    || carry.operands().admittance() != &self.admittance
                    || carry.operands().hop() != &self.hop
                {
                    return Err(InputError::Interface {
                        what: "source ring, coordinate, lattice, admittance and step must match the actual recording carry",
                    });
                }
                Ok((carry.ticks(), None))
            }
            None => Ok((resident.carried().map_or(0, |carry| carry.ticks), Some(self.recording))),
        }
    }

    /// Only the caller that has received actual native publication reaches this acknowledgment.
    /// All consuming laws release the same pending backing section here, never on a refusal.
    fn acknowledge(&mut self, next: usize, ticks: Range<usize>, law: RecordedInputLaw) -> AcceptedSpan {
        let span = AcceptedSpan {
            source: self.identity.clone(), samples: self.offset..next,
            recording: self.recording, ticks, hop: self.hop.clone(), law,
        };
        self.offset = next;
        self.required = None;
        self.ready = None;
        self.prepared_law = None;
        span
    }

    /// Consume exactly one declared logical Word, with pressure alone. Fetching may happen several
    /// times; the native refine happens once, and decides whether the amplitudes were admitted.
    pub fn refine_recorded(
        &mut self,
        reference: &Reference,
        resident: &mut Resident,
        phases: &ReceivingPhases,
    ) -> Result<InputReception, InputError<S::Error>> {
        self.refine(reference, resident, phases, None)
    }

    /// The same Word also reads this resident's actual source strand, through the existing joined
    /// recording operation. It creates no strand, comparison, zero-drive interval or alignment.
    pub fn refine_recorded_with(
        &mut self,
        reference: &Reference,
        resident: &mut Resident,
        phases: &ReceivingPhases,
        moment: &MomentId,
    ) -> Result<InputReception, InputError<S::Error>> {
        self.refine(reference, resident, phases, Some(moment))
    }

    fn refine(
        &mut self,
        reference: &Reference,
        resident: &mut Resident,
        phases: &ReceivingPhases,
        moment: Option<&MomentId>,
    ) -> Result<InputReception, InputError<S::Error>> {
        let (tick, bind) = self.admission(resident)?;
        let count = phases.junction_steps().saturating_sub(1);
        let next = self.offset.checked_add(count).ok_or(InputError::CursorOverflow)?;
        tick.checked_add(count).ok_or(InputError::CursorOverflow)?;
        self.prepare(count, RecordedInputLaw::Phased)?;
        let wave = self.ready.as_ref().expect("a complete Word is prepared");
        let (pending, returned) = match moment {
            None => reference.refine_recorded(resident, phases, wave, 0, bind),
            Some(moment) => reference.refine_recorded_with(resident, moment, phases, wave, 0, bind),
        }.map_err(InputError::Native)?;
        // The clock is read from the producing native carry, never inferred from a file fetch.
        let end = resident.recording().expect("a successful recorded refine publishes its carry").ticks();
        let span = self.acknowledge(next, tick..end, RecordedInputLaw::Phased);
        Ok(InputReception { span, pending, returned })
    }

    /// Consume one complete-full-tick pressure Word through the common physical receiver.
    /// Exactly `junction_steps()` pressures are supplied, including the final hop. The declared
    /// source and receiver remain explicit, and the observation callback executes only after the
    /// blind physical boundary exists. A delayed packet is admissible there only when its actual
    /// producing chart/receiving partition meets the native contact owner's contract.
    ///
    /// Forward or column-budget refusal leaves this input's cursor unchanged and its pressures
    /// retryable. A refused comparison returned inside an otherwise successful communication
    /// still acknowledges the published blind passage; callers must report that refusal from
    /// `communication`, and must not replay those already admitted pressures as a retry.
    pub fn communicate_recorded_contact(
        &mut self,
        medium: &mut PhysicalReceiver<'_>,
        source: &Encoded,
        receiver: &ReceiverDeclaration,
        begin: Option<VariationBudget>,
        observation: impl FnOnce(&PhysicalBoundary) -> Option<ContactObservation>,
    ) -> Result<ContactInputReception, InputError<S::Error>> {
        if medium.resident().has_bound_recorded_source() {
            return Err(InputError::Interface { what: "a bound native source continues without fresh source imposition" });
        }
        let resident = medium.resident();
        let (tick, bind) = self.admission(resident)?;
        let count = medium.declared_contact_steps(receiver).map_err(InputError::Native)?;
        let next = self.offset.checked_add(count).ok_or(InputError::CursorOverflow)?;
        tick.checked_add(count).ok_or(InputError::CursorOverflow)?;
        self.prepare(count, RecordedInputLaw::CompleteContact)?;
        let communication = medium.communicate_recorded_contact(
            source, receiver, self.ready.as_ref().expect("a complete Word is prepared"),
            0, bind, begin, observation,
        ).map_err(InputError::Native)?;
        let end = medium.resident().recording()
            .expect("a successful recorded contact passage publishes its carry").ticks();
        let span = self.acknowledge(next, tick..end, RecordedInputLaw::CompleteContact);
        Ok(ContactInputReception { span, communication })
    }

    /// Consume the named native blind-only full-tick owner when this Word has no counterpart.
    /// Fetch/cursor admission is exactly the rich consumer's: all declared pressures, same
    /// recording identity and exact clock, and acknowledgment only after native publication.
    /// No source is reset, comparison manufactured or historical column discarded.
    pub fn receive_recorded_contact_blind(
        &mut self,
        medium: &mut PhysicalReceiver<'_>,
        source: &Encoded,
        receiver: &ReceiverDeclaration,
        begin: Option<VariationBudget>,
    ) -> Result<BlindContactInputReception, InputError<S::Error>> {
        if medium.resident().has_bound_recorded_source() {
            return Err(InputError::Interface { what: "a bound native source continues without fresh source imposition" });
        }
        let (tick, bind) = self.admission(medium.resident())?;
        let count = medium.declared_contact_steps(receiver).map_err(InputError::Native)?;
        let next = self.offset.checked_add(count).ok_or(InputError::CursorOverflow)?;
        tick.checked_add(count).ok_or(InputError::CursorOverflow)?;
        self.prepare(count, RecordedInputLaw::CompleteContact)?;
        let reception = medium.receive_recorded_contact_blind(
            source, receiver, self.ready.as_ref().expect("a complete Word is prepared"), 0, bind, begin,
        ).map_err(InputError::Native)?;
        let span = self.acknowledge(next, tick..reception.recording.ticks(), RecordedInputLaw::CompleteContact);
        Ok(BlindContactInputReception { span, reception })
    }

    /// Observe an actual packet region only after this complete pressure Word issues its native
    /// boundary. Backing fetch/acknowledgment is the same full-tick law, including on a typed
    /// comparison refusal after admitted pressure. An already bound native source must use the
    /// separately named continuation; it is never fresh-imposed by this adapter.
    pub fn communicate_recorded_contact_region<'t>(
        &mut self, medium: &mut PhysicalReceiver<'_>, chart: &Encoded,
        receiver: &ReceiverDeclaration, begin: Option<VariationBudget>,
        observation: impl FnOnce(&RecordedRegionBoundary<'_, '_>)
            -> Result<Option<RecordedRegionAnswer<'t>>, HnnError>,
    ) -> Result<ContactInputReception, InputError<S::Error>> {
        if medium.resident().has_bound_recorded_source() {
            return Err(InputError::Interface { what: "a bound native source continues without fresh source imposition" });
        }
        let (tick, bind) = self.admission(medium.resident())?;
        let count = medium.declared_contact_steps(receiver).map_err(InputError::Native)?;
        let next = self.offset.checked_add(count).ok_or(InputError::CursorOverflow)?;
        tick.checked_add(count).ok_or(InputError::CursorOverflow)?;
        self.prepare(count, RecordedInputLaw::CompleteContact)?;
        let communication = medium.communicate_recorded_contact_region(chart, receiver,
            self.ready.as_ref().expect("a complete Word is prepared"), 0, bind, begin, observation)
            .map_err(InputError::Native)?;
        let end = medium.resident().recording().expect("actual recorded region publishes its carry").ticks();
        let span = self.acknowledge(next, tick..end, RecordedInputLaw::CompleteContact);
        Ok(ContactInputReception { span, communication })
    }

    /// The same issued region on the source/current actually published by native packet ingress.
    /// No source moment, material-column future or clock is reset between real pressure Words.
    pub fn communicate_recorded_contact_region_continuing<'t>(
        &mut self, medium: &mut PhysicalReceiver<'_>, chart: &Encoded,
        receiver: &ReceiverDeclaration,
        observation: impl FnOnce(&RecordedRegionBoundary<'_, '_>)
            -> Result<Option<RecordedRegionAnswer<'t>>, HnnError>,
    ) -> Result<ContactInputReception, InputError<S::Error>> {
        let (tick, bind) = self.admission(medium.resident())?;
        if bind.is_some() || medium.resident().recorded_continuation_source().is_err() {
            return Err(InputError::Interface { what: "recorded source continuation follows its actual present native source" });
        }
        let count = medium.declared_contact_steps(receiver).map_err(InputError::Native)?;
        let next = self.offset.checked_add(count).ok_or(InputError::CursorOverflow)?;
        tick.checked_add(count).ok_or(InputError::CursorOverflow)?;
        self.prepare(count, RecordedInputLaw::CompleteContact)?;
        let communication = medium.communicate_recorded_contact_region_continuing(chart, receiver,
            self.ready.as_ref().expect("a complete Word is prepared"), 0, observation)
            .map_err(InputError::Native)?;
        let end = medium.resident().recording().expect("actual continuing region publishes its carry").ticks();
        let span = self.acknowledge(next, tick..end, RecordedInputLaw::CompleteContact);
        Ok(ContactInputReception { span, communication })
    }

    /// Continue a whole observation on the actual retained native source, without fresh source
    /// imposition. The supplied pressure still uses exactly one logical Word and its normal ACK.
    pub fn communicate_recorded_contact_continuing(
        &mut self, medium: &mut PhysicalReceiver<'_>, chart: &Encoded,
        receiver: &ReceiverDeclaration,
        observation: impl FnOnce(&PhysicalBoundary) -> Option<ContactObservation>,
    ) -> Result<ContactInputReception, InputError<S::Error>> {
        let (tick, bind) = self.admission(medium.resident())?;
        if bind.is_some() || medium.resident().recorded_continuation_source().is_err() {
            return Err(InputError::Interface { what: "recorded source continuation follows an actual retained native source" });
        }
        let count = medium.declared_contact_steps(receiver).map_err(InputError::Native)?;
        let next = self.offset.checked_add(count).ok_or(InputError::CursorOverflow)?;
        tick.checked_add(count).ok_or(InputError::CursorOverflow)?;
        self.prepare(count, RecordedInputLaw::CompleteContact)?;
        let communication = medium.communicate_recorded_contact_continuing(chart, receiver,
            self.ready.as_ref().expect("a complete Word is prepared"), 0, observation)
            .map_err(InputError::Native)?;
        let end = medium.resident().recording().expect("actual continuing contact publishes its carry").ticks();
        let span = self.acknowledge(next, tick..end, RecordedInputLaw::CompleteContact);
        Ok(ContactInputReception { span, communication })
    }

    /// Consume real pressure without observing it, on the actual source published by ingress.
    pub fn receive_recorded_contact_continuing_blind(
        &mut self, medium: &mut PhysicalReceiver<'_>, chart: &Encoded, receiver: &ReceiverDeclaration,
    ) -> Result<BlindContactInputReception, InputError<S::Error>> {
        let (tick, bind) = self.admission(medium.resident())?;
        if bind.is_some() || medium.resident().recorded_continuation_source().is_err() {
            return Err(InputError::Interface { what: "blind source continuation follows its actual present native source" });
        }
        let count = medium.declared_contact_steps(receiver).map_err(InputError::Native)?;
        let next = self.offset.checked_add(count).ok_or(InputError::CursorOverflow)?;
        tick.checked_add(count).ok_or(InputError::CursorOverflow)?;
        self.prepare(count, RecordedInputLaw::CompleteContact)?;
        let reception = medium.receive_recorded_contact_continuing_blind(chart, receiver,
            self.ready.as_ref().expect("a complete Word is prepared"), 0).map_err(InputError::Native)?;
        let span = self.acknowledge(next, tick..reception.recording.ticks(), RecordedInputLaw::CompleteContact);
        Ok(BlindContactInputReception { span, reception })
    }
}

/// Actual supplied pressure acknowledged by a native World publication. A partial stopped
/// passage carries its consumed prefix; remaining amplitudes stay buffered and are never EOF.
pub struct WorldInputReception {
    pub span: AcceptedSpan,
    pub reception: crate::hnn::physical::action::RecordedWorldReception,
}

pub struct WorldConsequenceInputReception {
    /// Absent after Hold: the prepared backing section has not crossed or been acknowledged.
    pub span: Option<AcceptedSpan>,
    pub returned: crate::hnn::physical::action::RecordedWorldConsequenceReturn,
}

impl<S: ExactChunkSource> MatchedInput<S> {
    fn prepare_world_input(&mut self,medium:&PhysicalReceiver<'_>,receiver:&ReceiverDeclaration)
        ->Result<(usize,usize),InputError<S::Error>> {
        let (tick,bind)=self.admission(medium.resident())?;
        if bind.is_some() {return Err(InputError::Interface {what:"a World pressure passage continues the actually bound recording"});}
        let count=medium.declared_recorded_world_steps(receiver).map_err(InputError::Native)?;
        self.offset.checked_add(count).ok_or(InputError::CursorOverflow)?;
        tick.checked_add(count).ok_or(InputError::CursorOverflow)?;
        self.prepare(count,RecordedInputLaw::CompleteWorld)?;
        Ok((tick,count))
    }

    fn acknowledge_world_prefix(&mut self,tick:usize,count:usize,after:usize)
        ->Result<AcceptedSpan,InputError<S::Error>> {
        let consumed=after.checked_sub(tick).filter(|n|*n>0 && *n<=count)
            .ok_or(InputError::Interface {what:"World intake acknowledges only its actual published recording prefix"})?;
        let next=self.offset.checked_add(consumed).ok_or(InputError::CursorOverflow)?;
        if consumed==count {return Ok(self.acknowledge(next,tick..after,RecordedInputLaw::CompleteWorld));}
        let wave=self.ready.as_ref().expect("the supplied section");
        let remaining=MatchedWave::new(self.admittance.clone(),self.hop.clone(),wave.samples()[consumed..].to_vec())
            .map_err(InputError::Native)?;
        let span=AcceptedSpan {source:self.identity.clone(),samples:self.offset..next,
            recording:self.recording,ticks:tick..after,hop:self.hop.clone(),law:RecordedInputLaw::CompleteWorld};
        self.offset=next;self.ready=Some(remaining);self.required=Some(count-consumed);
        Ok(span)
    }

    /// Fetch boundaries do not choose physical ticks. The work declaration/control closure
    /// reads the SAME prepared native port; only its actual World reception can acknowledge.
    pub fn encounter_recorded_world(&mut self,medium:&mut PhysicalReceiver<'_>,chart:&Encoded,
        receiver:&ReceiverDeclaration,preparation:&crate::hnn::word::action::PortPreparation,
        compared:&[bool],declare:impl FnOnce(&crate::hnn::word::action::NativePortPreparation)
            ->Result<(crate::hnn::physical::action::AdmittedWaves,Vec<Rat>),HnnError>,
    )->Result<WorldInputReception,InputError<S::Error>> {
        let (tick,count)=self.prepare_world_input(medium,receiver)?;
        let prepared=medium.prepare_recorded_world(chart,receiver,preparation,compared,
            crate::hnn::word::RecordedDrive::Supplied {wave:self.ready.as_ref().expect("prepared pressure").clone(),from:0})
            .map_err(InputError::Native)?;
        let (admitted,control)=declare(prepared.preparation()).map_err(InputError::Native)?;
        let reception=prepared.encounter(&admitted,&control).map_err(InputError::Native)?;
        let span=self.acknowledge_world_prefix(tick,count,reception.recording.ticks())?;
        Ok(WorldInputReception {span,reception})
    }

    /// Requested consequence uses the common native release owner, never a backing codec's
    /// authored predictor. Hold keeps the entire prepared section unacknowledged. The actual
    /// returned face alone teaches; comparison/material refusal still acknowledges blind passage.
    #[allow(clippy::too_many_arguments)]
    pub fn encounter_recorded_world_consequence(&mut self,medium:&mut PhysicalReceiver<'_>,chart:&Encoded,
        receiver:&ReceiverDeclaration,preparation:&crate::hnn::word::action::PortPreparation,
        compared:&[bool],requested:&crate::hnn::ratio::FaceObservation,
        declare:impl FnOnce(&crate::hnn::word::action::NativePortPreparation)
            ->Result<crate::hnn::physical::action::AdmittedWaves,HnnError>,
    )->Result<WorldConsequenceInputReception,InputError<S::Error>> {
        let (tick,count)=self.prepare_world_input(medium,receiver)?;
        let prepared=medium.prepare_recorded_world(chart,receiver,preparation,compared,
            crate::hnn::word::RecordedDrive::Supplied {wave:self.ready.as_ref().expect("prepared pressure").clone(),from:0})
            .map_err(InputError::Native)?;
        let admitted=declare(prepared.preparation()).map_err(InputError::Native)?;
        let returned=prepared.encounter_world_consequence(&admitted,requested).map_err(InputError::Native)?;
        let span=match &returned {
            crate::hnn::physical::action::RecordedWorldConsequenceReturn::Held(_)=>None,
            crate::hnn::physical::action::RecordedWorldConsequenceReturn::Executed {reception,..}=>
                Some(self.acknowledge_world_prefix(tick,count,reception.recording.ticks())?),
        };
        Ok(WorldConsequenceInputReception {span,returned})
    }
}
