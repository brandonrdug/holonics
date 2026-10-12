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
use std::num::NonZeroUsize;
use std::ops::Range;

use crate::hnn::HnnError;
use crate::hnn::encoding::Encoded;
use crate::hnn::field::ReceiverDeclaration;
use crate::hnn::physical::PhysicalReceiver;
use crate::hnn::physical::communication::PhysicalBoundary;
use crate::hnn::physical::contact::{ContactCommunication, ContactObservation, RecordedContactBlindReception};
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

/// The producing native law, retained beside each span; matching sample/tick counts do not
/// identify a junction-only phased section with a complete-full-tick physical section.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RecordedInputLaw {
    Phased,
    CompleteContact,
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
}
