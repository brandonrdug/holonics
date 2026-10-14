//! A recording's matched pressure at a loaded source ring, by replacement.
//!
//! [definition; agent-inferred, October 10; the
//! [LibriSpeech record](../../../../../research/records/2026-10-10_LIBRISPEECH_IS_THE_PAIRED_ACOUSTIC_PROGRAMME_AND_ITS_INGESTION_CONTRACT.md)
//! §9; Codex's review, adopted; Refs #73 #62] **The ideal three-port circulator.** At a source ring
//! whose resonator is loaded, a nonparticipating recording replaces the field's incident wave. Its three
//! ports share one reference `Y` and one hop `h`, and the incoming waves
//! `(a_pressure, b_ring, e_field)` leave as `(e_field, a_pressure, b_ring)`:
//! - the recording's pressure `a` drives the ring's resonator on its declared coordinate;
//! - the resonator's reflected wave `b` becomes that ring's storage, so the field hears the ring;
//! - the field's element output `e` is absorbed by the recording's matched termination.
//!
//! The scattering is a permutation, so `SᵀS = I` and the interconnection is power-neutral. The books:
//! - `W_boundary = hY(‖a‖² − ‖e‖²)/4`, the exterior port's net power, booked once in the tick's balance
//!   (`TickBalance::boundary`, `FieldBalance::boundary`);
//! - `W_ring_port = hY(‖a‖² − ‖b‖²)/4`, the ring's existing port term (`ResonatorStep::port`), internal
//!   between the ring and field storage and never booked again as exterior work;
//! - the field's gain `hY(‖b‖² − ‖e‖²)/4 = W_boundary − W_ring_port`, which the loaded-port term
//!   `loaded_port = −W_ring_port` and the boundary carry together.
//!
//! It is an ideal boundary relation; no hardware realization is claimed. The ring hears only the
//! recording, so its trajectory, remainders and `b` are those of the standalone
//! [`crate::hnn::wave::WavePort`] on the same operands, lattice and coordinate, and D1 (the exact cell
//! codec over that port) decodes it unchanged. The element output is absorbed exactly: it is not split,
//! so the element's drive remainder carries over unchanged and that ring books no element split.
//!
//! [definition; agent-inferred, Codex's review] **The continuation.** A Word's ordinary opening releases
//! every rate remainder ([`Word::continuing`]). The recording's ring keeps its rate and state remainders,
//! its lattice, operands, coordinate and clock across Words ([`RecordingCarry`],
//! [`Word::continuing_recorded`]), so a stream chunked into Words runs the port's one continuous lattice
//! law. Every other locus keeps its release semantics.
//!
//! [definition; agent-inferred, Codex's review] **The conditional return is not built.** The loaded
//! adjoint returns the resonator's drive covector into the element's output; the replacement disconnects
//! that path, so a recorded Word refuses the return ([`Word::admit_unrecorded`]) until the boundary's
//! exact conditional transpose exists. A forward read of the Word's carrier (the anchor at an epoch) is
//! unaffected.

use super::*;
use crate::hnn::chart::Charts;
use crate::hnn::field::ConstitutionRead;
use crate::hnn::ring::ResonatorOperands;
use crate::hnn::wave::{MatchedWave, WavePort};

/// A declared complete native pressure span, or the existing still-bound free termination.
/// Preparation and prospects read it without acknowledging samples or moving the recording.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RecordedDrive {
    Supplied { wave: MatchedWave, from: usize },
    FreeTermination,
}

impl RecordedDrive {
    pub(crate) fn admit(&self, word: &mut Word<'_>, ticks: usize) -> Result<(), HnnError> {
        let record = word.recording_carry()?;
        match self {
            Self::Supplied { wave, from } => {
                if from.checked_add(ticks).is_none_or(|end| end > wave.len())
                    || wave.admittance() != record.operands().admittance()
                    || wave.hop() != record.operands().hop()
                    || word.recording_input_kind() != Some(RecordingInputKind::SuppliedPressure)
                {
                    return Err(HnnError::Unadmitted {
                        reason: "every supplied native pressure hop has its actual amplitude and recording frame",
                    });
                }
            }
            Self::FreeTermination => word.declare_recorded_free_termination()?,
        }
        Ok(())
    }
    pub(crate) fn tick(&self, word: &mut Word<'_>, offset: usize) -> Result<(), HnnError> {
        self.tick_with_columns(word, offset, None)
    }

    /// The same pressure/free full tick with its actual incoming column hook. No second
    /// primal pass or pressure sample is introduced by a participating World tangent.
    pub(crate) fn tick_with_columns(&self, word: &mut Word<'_>, offset: usize,
        hook: Option<&mut TickHook<'_>>) -> Result<(), HnnError> {
        match self {
            Self::Supplied { wave, from } => {
                word.receive_recorded_with(
                    wave,
                    from.checked_add(offset).ok_or(HnnError::CountOverflow)?, hook,
                )?;
            }
            Self::FreeTermination => {
                word.receive_recorded_free_with(hook)?;
            }
        }
        Ok(())
    }
}

/// The recording bound to a Word: its ring and coordinate, the pressure staged for the next full tick,
/// and the receipts of the ticks it drove.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Recording {
    pub(crate) ring: usize,
    pub(crate) coordinate: usize,
    /// The port's own state lattice (`None`: the exact law), the recording's declaration.
    pub(crate) lattice: Option<Lattice>,
    pub(crate) kind: RecordingInputKind,
    pub(crate) staged: Option<StagedInput>,
    pub(crate) ticks: Vec<RecordedTick>,
    /// A resident section returns the circulation's count and fold, not a fabricated history.
    pub(crate) section: Option<super::realization::SectionCirculation>,
    /// The actual BEFORE-execution input declaration of this one aggregate Word.
    /// It is transient comparison binding, absent from RecordingCarry/Resident retention.
    pub(crate) section_input: Option<super::realization::SectionDrive>,
    /// Set when a recorded tick failed after the Word began to change (Codex's review, c2742a32): the
    /// Word's clock may then claim a hop the ring did not complete, so receiving, the carry and the
    /// release refuse.
    pub(crate) broken: bool,
}

/// Actual completed input binding, with individual tick receipts only where they exist.
/// A section binds its declared supplied extent or free relation and actual circulation fold;
/// it does not fabricate prior absorbed/reflected waves for an observer or reverse sweep.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum RecordedInputBinding {
    Ticks(Vec<RecordedTick>),
    Section { input: super::realization::SectionDrive,
        circulation: super::realization::SectionCirculation },
}
impl RecordedInputBinding {
    pub(crate) fn of(recording:&Recording) -> Result<Self,HnnError> {
        match (&recording.section,&recording.section_input) {
            (None,None)=>Ok(Self::Ticks(recording.ticks.clone())),
            (Some(circulation),Some(input)) if recording.ticks.is_empty()
                && input.kind()==recording.kind && circulation.kind==recording.kind =>
                Ok(Self::Section { input:input.clone(),circulation:circulation.clone() }),
            _=>Err(HnnError::Unadmitted {reason:"a recorded input binds either actual tick receipts or its declared aggregate section"}),
        }
    }
}

/// The admitted exterior relation for this Word. A matched termination is a physical
/// zero-incident boundary, not a supplied sample, missing-input fallback or disconnected ring.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RecordingInputKind {
    SuppliedPressure,
    FreeTermination,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct StagedInput {
    kind: RecordingInputKind,
    incident: Rat,
}

/// The pressure staged for one tick, with its ring, coordinate and the port's lattice.
pub(crate) struct Staged {
    pub(crate) ring: usize,
    pub(crate) coordinate: usize,
    pub(crate) lattice: Option<Lattice>,
    pub(crate) incident: Rat,
    pub(crate) kind: RecordingInputKind,
}

/// [definition] **One recorded tick's circulation** (module header): the actual clock, the pressure `a`
/// on the driven coordinate, the field's absorbed element output `e`, the ring's reflected wave `b`
/// (before its storage split), the three wave energies `hY‖·‖²/4`, and the two works.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecordedTick {
    /// The actual clock: `Word::opened_at() + local tick`.
    pub tick: usize,
    pub ring: usize,
    pub coordinate: usize,
    pub incident: Rat,
    /// Supplied data and an explicitly connected matched termination remain distinct even
    /// when their numerical incident waves are equal.
    pub kind: RecordingInputKind,
    pub absorbed: Vec<Rat>,
    pub reflected: Vec<Rat>,
    pub incident_energy: Rat,
    pub absorbed_energy: Rat,
    pub reflected_energy: Rat,
    /// `W_boundary`, the exterior work.
    pub work: Rat,
    /// `W_ring_port`, the ring's received port work.
    pub port: Rat,
}

impl RecordedTick {
    /// **The circulation closes**: `W_boundary = E_a − E_e` and `W_ring_port = E_a − E_b`, so the field's
    /// gain `E_b − E_e` is their difference.
    pub fn closes(&self) -> bool {
        (self.kind != RecordingInputKind::FreeTermination || self.incident.is_zero())
            && self.work == &self.incident_energy - &self.absorbed_energy
            && self.port == &self.incident_energy - &self.reflected_energy
    }
}

/// [definition; agent-inferred] **The recording ring's continuing point** across Words: its identity
/// (ring, coordinate, the resonator's operands, the transients' lattice) and its future-sufficient state
/// (the clock it meets next, the mode state and the remainders). Nothing that grows with the stream.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecordingCarry {
    ring: usize,
    coordinate: usize,
    ticks: usize,
    lattice: Option<Lattice>,
    operands: ResonatorOperands,
    state: [Vec<Rat>; 2],
    remainders: ResonatorRemainders,
}

impl RecordingCarry {
    /// [definition; agent-inferred, October 12; the ring columns record §5i, M7] **A recording carry
    /// restored from a saved passage**: its ring, coordinate, clock, port lattice, state and remainders as
    /// saved, on `operands`, the resonator operands the next recorded Word opens with at the restored
    /// constitution, current and charts. A carry whose operands are not the next Word's is refused there
    /// ([`Word::continuing_recorded`]).
    pub(crate) fn restored(
        ring: usize,
        coordinate: usize,
        ticks: usize,
        lattice: Option<Lattice>,
        operands: ResonatorOperands,
        state: [Vec<Rat>; 2],
        remainders: ResonatorRemainders,
    ) -> Self {
        Self {
            ring,
            coordinate,
            ticks,
            lattice,
            operands,
            state,
            remainders,
        }
    }

    /// The ring the recording drives.
    pub fn ring(&self) -> usize {
        self.ring
    }

    /// The coordinate the pressure drives.
    pub fn coordinate(&self) -> usize {
        self.coordinate
    }

    /// The actual clock the ring meets next.
    pub fn ticks(&self) -> usize {
        self.ticks
    }

    /// The mode state `[u, w]` carried.
    pub fn state(&self) -> [&[Rat]; 2] {
        [&self.state[0], &self.state[1]]
    }

    /// The rate and state remainders carried, never released mid-stream.
    pub fn remainders(&self) -> &ResonatorRemainders {
        &self.remainders
    }

    /// The resonator's operands the recording runs on.
    pub fn operands(&self) -> &ResonatorOperands {
        &self.operands
    }

    /// The port's state lattice (`None`: the exact law).
    pub fn lattice(&self) -> Option<Lattice> {
        self.lattice
    }

    /// [definition; agent-inferred, October 11; the LibriSpeech record §14; Codex's consumer 989b4a18]
    /// **The zero-drive prospect**: the state `F_L(s, r; 0)` the ring's next hop reaches under no pressure,
    /// by the carry's own operands, lattice, clock, state and remainders. Read-only: the carry, and every
    /// live state, stay as they are; no tick is recorded.
    pub fn free_prospect(&self) -> Result<[Vec<Rat>; 2], HnnError> {
        self.prospect(&Rat::zero())
    }

    /// The state the next hop reaches under the pressure `incident` on the driven coordinate: the recorded
    /// tick's own step ([`Word::tick`], the circulator: the pressure alone drives the ring, on the port's
    /// lattice, at the clock the hop meets), read-only, with each step's certificates enforced.
    pub(crate) fn prospect(&self, incident: &Rat) -> Result<[Vec<Rat>; 2], HnnError> {
        Ok(self.prospect_step(incident, self.lattice.as_ref())?.state)
    }

    /// The pressure `incident` on the driven coordinate as the drive vector.
    pub(crate) fn drive(&self, incident: &Rat) -> Vec<Rat> {
        let mut drive = vec![Rat::zero(); self.operands.width()];
        drive[self.coordinate] = incident.clone();
        drive
    }

    /// The next hop's executed step under `incident`, on `lattice` (the carry's own, or `None`: the exact unsplit
    /// law from the same state), read-only, with each step's certificates enforced.
    pub(crate) fn prospect_step(&self, incident: &Rat, lattice: Option<&Lattice>,) -> Result<ResonatorStep, HnnError> {
        let step = self.operands.step(
            self.ticks,
            &self.drive(incident),
            [&self.state[0], &self.state[1]],
            &self.remainders,
            lattice,
        )?;
        if !step.closes() {
            return Err(HnnError::Resonator {
                ring: self.ring,
                what: "a prospective tick exceeds its chart or split certificate",
            });
        }
        Ok(step)
    }

    /// [definition; agent-inferred, October 11; the LibriSpeech record §15] **The carry's split bound per state
    /// coordinate**: two executed carried steps from this carry under different pressures differ from their unsplit
    /// images' difference by `δ_u = −hΔρ′_ω − Δρ′_u` and `δ_w = −2Δρ′_ω − Δρ′_w`, each new remainder in `[−u/2, u/2)`, so
    /// `|δ_u| ≤ (|h| + 1)u` and `|δ_w| ≤ 3u` on every coordinate (zero under the exact law).
    pub(crate) fn split_bounds(&self) -> (Rat, Rat) {
        match &self.lattice {
            Some(lattice) => {
                let unit = lattice.unit();
                ((self.operands.hop().abs() + integer(1)) * &unit, integer(3) * unit,)
            }
            None => (Rat::zero(), Rat::zero()),
        }
    }
}

/// [definition; Codex's review, c2742a32, 5b5148ae] **Every recorded tick completed**, over a Word's parts
/// (shared by a live Word, [`Word::admit_completed_recording`], and a kept one): refused on a recording whose
/// tick failed after the Word began to change, and unless the circulation receipts, the full ticks' balances
/// and the crossings agree (one receipt per full tick, one crossing per full tick and one for an ended Word's
/// last junction). Nothing otherwise.
fn completed(recording: Option<&Recording>, passage: usize, balances: usize, ended: bool,) -> Result<(), HnnError> {
    let Some(recording) = recording else {
        return Ok(());
    };
    let count = recording.section.as_ref().map_or(recording.ticks.len(), |s| s.count);
    if recording.broken || count != balances || passage != balances + usize::from(ended)
        || recording.section.as_ref().is_some_and(|s| !recording.ticks.is_empty()
            || !s.closes() || s.kind != recording.kind || s.last.ring != recording.ring
            || s.last.coordinate != recording.coordinate)
        || match (&recording.section,&recording.section_input) {
            (None,None)=>false,
            (Some(section),Some(input))=>input.kind()!=section.kind || match input {
                super::realization::SectionDrive::Supplied(xs)=>xs.len()!=count
                    || xs.last()!=Some(&section.last.incident),
                super::realization::SectionDrive::FreeTermination=>!section.last.incident.is_zero(),
            },
            _=>true,
        }
    {
        return Err(HnnError::Unadmitted {
            reason: "a recorded Word whose tick failed partway publishes no carry, receipt or release",
        });
    }
    Ok(())
}

/// The recording ring's continuing point over a Word's parts ([`Word::recording_carry`]'s law, shared with a
/// kept Word's read): the clock its next hop meets, the ring's state and remainders as its last hop left them.
fn carry_of(
    recording: Option<&Recording>,
    opened_at: usize,
    passage: usize,
    balances: usize,
    ended: bool,
    operands: &Operands,
    resonators: &[Option<Resonance>],
) -> Result<RecordingCarry, HnnError> {
    let recording = recording.ok_or(HnnError::Unadmitted {
        reason: "a recording's carry is read from a recorded Word",
    })?;
    completed(Some(recording), passage, balances, ended)?;
    let resonance = resonators[recording.ring]
        .as_ref()
        .expect("a bound recording's ring has its resonance");
    Ok(RecordingCarry {
        ring: recording.ring,
        coordinate: recording.coordinate,
        ticks: opened_at + passage - usize::from(ended),
        lattice: recording.lattice,
        operands: operands.resonators()[recording.ring]
            .clone()
            .expect("a bound recording's ring has its resonator"),
        state: resonance.state.clone(),
        remainders: resonance.remainders.clone(),
    })
}

impl KeptWord {
    /// [definition; agent-inferred, October 11; Codex's consumer 989b4a18] **A kept Word's recording carry**,
    /// read-only: the continuing point the Word left, by [`Word::recording_carry`]'s own construction and
    /// admission, so a pending ratio's carrier and the recording's state are read from the same kept read.
    pub(crate) fn recording_carry(&self) -> Result<RecordingCarry, HnnError> {
        carry_of(
            self.recording.as_ref(),
            self.opened_at,
            self.passage.len(),
            self.balances.len(),
            self.ended,
            &self.operands,
            &self.resonators,
        )
    }
}

impl<'c> Word<'c> {
    /// [definition; agent-inferred] **Bind a recording to this Word** (module header) at source ring
    /// `ring`, driving its resonator's coordinate `coordinate`, the ring's state carried on the port's
    /// declared `lattice` (`None`: the exact law). The ring's resonator is re-cut on the port's exact
    /// solve, its state split at `lattice` by each step (`WavePort::on_lattice`'s law), so its trajectory
    /// is the standalone port's.
    ///
    /// [definition; agent-inferred, October 10] **Two carriers.** The ring's state is the recording
    /// port's own carrier, so its lattice is the port's declaration, independent of the field's receiver
    /// grain; the field's transients' lattice still splits the reflected wave where it enters the ring's
    /// storage (`loaded_split`). (The field's word-lattice rule reaches `2^(−32)` only at a receiver grain
    /// whose landmark widths exceed `u128`, measured on the LibriSpeech record's joined fixture.) Refused
    /// before any change unless the Word
    /// has not crossed, carries no other boundary or native source, `ring` is a source with a declared
    /// resonator that a matched wave may drive (unpumped, unscheduled, linear and passive:
    /// [`WavePort::at_rest`]'s admission), and the resonator's reference `Y` and hop `h` are the ring's
    /// and the Word's, the circulator's common reference.
    pub fn admit_recording(
        &mut self,
        ring: usize,
        coordinate: usize,
        lattice: Option<Lattice>,
    ) -> Result<(), HnnError> {
        let refused = |reason| HnnError::Unadmitted { reason };
        if !self.keeps_record() {
            return Err(refused("a recorded refine keeps its Word's record; a live Word keeps none",));
        }
        if self.recording.is_some()
            || self.ended
            || !self.passage.is_empty()
            || !self.source_returns.is_empty()
            || self.native_source.is_some()
        {
            return Err(refused(
                "a recording binds a Word before its first crossing, with no other boundary or native source",
            ));
        }
        if !self.field.sources().contains(&ring) {
            return Err(refused("a recording drives a source ring"));
        }
        let mut operands = self.operands.clone();
        let resonator = operands.exact_resonator(ring)?;
        WavePort::at_rest(resonator.clone(), coordinate)?;
        if resonator.admittance() != self.operands.rings()[ring].admittance()
            || resonator.hop() != self.operands.step()
            || resonator.width() != self.operands.rings()[ring].width()
        {
            return Err(refused(
                "the circulator's three ports share the ring's reference Y, the Word's hop h and one width",
            ));
        }
        self.operands = operands;
        self.recording = Some(Recording {
            ring,
            coordinate,
            lattice,
            kind: RecordingInputKind::SuppliedPressure,
            staged: None,
            ticks: Vec::new(),
            section: None,
            section_input: None,
            broken: false,
        });
        Ok(())
    }

    /// [definition] **Receive one pressure**: amplitude `sample` of `wave` drives one full tick of this
    /// Word (junction, elements, the replaced port, transits). Refused before any change unless a
    /// recording is bound, the Word has not ended, the wave is matched to the ring's port (its `Y` and
    /// `h`), and the amplitude exists. A tick of a recorded Word runs only through here: a pressure is
    /// never invented for a tick, and none is reused.
    pub fn receive_recorded(
        &mut self,
        wave: &MatchedWave,
        sample: usize,
    ) -> Result<TickBalance, HnnError> {
        self.receive_recorded_with(wave, sample, None)
    }

    /// Advance a differential beside the same actually staged pressure tick. The hook
    /// observes the native executed midpoint; it does not issue a second passage or
    /// replace the recording by an unforced homogeneous tick.
    pub(crate) fn receive_recorded_with(
        &mut self,
        wave: &MatchedWave,
        sample: usize,
        hook: Option<&mut super::TickHook<'_>>,
    ) -> Result<TickBalance, HnnError> {
        if self.recording.as_ref().is_some_and(|r|r.section.is_some()) {
            return Err(HnnError::Unadmitted {
                reason:"an imported complete resident section continues through its native carry, not an unavailable tick history",
            });
        }
        if self.recording_input_kind() != Some(RecordingInputKind::SuppliedPressure) {
            return Err(HnnError::Unadmitted {
                reason: "a supplied pressure cannot replace a declared free-termination Word",
            });
        }
        let ring = self
            .recording
            .as_ref()
            .ok_or(HnnError::Unadmitted {
                reason: "a recorded tick runs on a Word with a bound recording",
            })?
            .ring;
        let resonator = self.operands.resonators()[ring]
            .as_ref()
            .expect("a bound recording's ring has its resonator");
        if wave.admittance() != resonator.admittance() || wave.hop() != resonator.hop() {
            return Err(HnnError::Wave {
                what: "the wave is not matched to this port: its admittance or its step differs",
            });
        }
        let incident = wave.samples().get(sample).ok_or(HnnError::Wave {
            what: "an amplitude of the wave",
        })?;
        if self.ended {
            return Err(HnnError::WordEnded {
                ticks: self.passage.len(),
            });
        }
        self.admit_completed_recording()?;
        if let Some(recording) = self.recording.as_mut() {
            recording.staged = Some(StagedInput {
                kind: RecordingInputKind::SuppliedPressure, incident: incident.clone(),
            });
        }
        let balance = self.tick_with(hook);
        if let Some(recording) = self.recording.as_mut() {
            recording.staged = None;
            // A refusal inside the tick may follow its junction's publication: the Word is broken.
            recording.broken |= balance.is_err();
        }
        balance
    }

    /// Declare a complete future Word on the recording's matched termination before any
    /// station execution is issued. This does not move the medium or invent a pressure sample.
    pub(crate) fn declare_recorded_free_termination(&mut self) -> Result<(), HnnError> {
        if self.ticks() != 0 || self.ended || self.execution.is_some() {
            return Err(HnnError::Unadmitted {
                reason: "free termination is declared on an unrun recorded Word before its execution issuance",
            });
        }
        self.admit_completed_recording()?;
        let recording = self.recording.as_mut().ok_or(HnnError::Unadmitted {
            reason: "free termination keeps the existing recorded circulator connected",
        })?;
        if recording.staged.is_some() {
            return Err(HnnError::Unadmitted {
                reason: "a free termination cannot replace an already staged supplied pressure",
            });
        }
        recording.kind = RecordingInputKind::FreeTermination;
        Ok(())
    }

    pub fn recording_input_kind(&self) -> Option<RecordingInputKind> {
        self.recording.as_ref().map(|recording| recording.kind)
    }

    /// One actual full hop at the explicitly declared matched termination. The same ring,
    /// clock, port lattice and remainders run F_L(s,r;0), while the whole field freely evolves.
    pub(crate) fn receive_recorded_free_with(
        &mut self, hook: Option<&mut super::TickHook<'_>>,
    ) -> Result<TickBalance, HnnError> {
        if self.recording.as_ref().is_some_and(|r|r.section.is_some()) {
            return Err(HnnError::Unadmitted {
                reason:"an imported complete resident section continues through its native carry, not an unavailable tick history",
            });
        }
        if self.recording_input_kind() != Some(RecordingInputKind::FreeTermination) {
            return Err(HnnError::Unadmitted {
                reason: "an actual free hop requires the declared matched-termination relation",
            });
        }
        if self.ended {
            return Err(HnnError::WordEnded { ticks: self.passage.len(), });
        }
        self.admit_completed_recording()?;
        let recording = self.recording.as_mut().expect("the admitted matched termination");
        recording.staged = Some(StagedInput {
            kind: RecordingInputKind::FreeTermination, incident: Rat::zero(),
        });
        let balance = self.tick_with(hook);
        let recording = self.recording.as_mut().expect("the connected recording");
        recording.staged = None;
        recording.broken |= balance.is_err();
        balance
    }

    /// [definition; Codex's review, c2742a32, 5b5148ae] **Every recorded tick completed** (guarding every
    /// carry the Word publishes: [`Word::change`], [`Word::reception_end`], [`Word::recording_carry`] and
    /// the release): refused on a recording
    /// whose tick failed after the Word began to change, and unless the circulation receipts, the full
    /// ticks' balances and the crossings agree (one receipt per full tick, one crossing per full tick
    /// and one for an ended Word's last junction). Nothing otherwise.
    pub(crate) fn admit_completed_recording(&self) -> Result<(), HnnError> {
        completed(self.recording.as_ref(), self.passage.len(), self.balances.len(), self.ended,)
    }

    /// The circulation receipts of the ticks the recording drove, in order.
    pub fn recorded_ticks(&self) -> Result<&[RecordedTick], HnnError> {
        if self.recording.as_ref().is_some_and(|r| r.section.is_some()) {
            return Err(HnnError::Unadmitted {
                reason: "a resident section keeps circulation count and fold, not individual earlier ticks",
            });
        }
        Ok(self.recording.as_ref().map_or(&[], |r| r.ticks.as_slice()))
    }

    /// The actual resident circulation fold, when this Word was imported as a section.
    pub fn recorded_section(&self) -> Option<&super::realization::SectionCirculation> {
        self.recording.as_ref().and_then(|r| r.section.as_ref())
    }

    /// Whether a recording drives this Word.
    pub fn is_recorded(&self) -> bool {
        self.recording.is_some()
    }

    /// [definition] **Refuse a consumer the boundary does not support** (module header, "The
    /// conditional return is not built"): a typed refusal on a recorded Word, nothing otherwise.
    pub(crate) fn admit_unrecorded(&self, consumer: &'static str) -> Result<(), HnnError> {
        if self.recording.is_some() {
            return Err(HnnError::Unadmitted { reason: consumer });
        }
        Ok(())
    }

    /// The recording's ring, coordinate and port lattice with the pressure staged for this tick, taken
    /// once; refused for a recorded Word with nothing staged, before the tick changes anything.
    pub(crate) fn take_recorded(&mut self) -> Result<Option<Staged>, HnnError> {
        match self.recording.as_mut() {
            None => Ok(None),
            Some(recording) => {
                let staged = recording.staged.take().ok_or(HnnError::Unadmitted {
                    reason: "a recorded Word ticks only on an actual pressure (Word::receive_recorded)",
                })?;
                if staged.kind != recording.kind {
                    return Err(HnnError::Unadmitted {
                        reason: "the staged boundary input keeps its declared recording relation",
                    });
                }
                Ok(Some(Staged {
                    ring: recording.ring,
                    coordinate: recording.coordinate,
                    lattice: recording.lattice,
                    incident: staged.incident,
                    kind: staged.kind,
                }))
            }
        }
    }

    /// [definition; agent-inferred] **The recording ring's continuing point**: the clock its next hop
    /// meets, after the last full tick, or, for a Word ended at a last junction, at that crossing,
    /// whose hop has not run (the reception carry's clock, [`Word::reception_end`]); the ring's state
    /// is as its last hop left it either way. Refused unless a recording is bound.
    pub fn recording_carry(&self) -> Result<RecordingCarry, HnnError> {
        carry_of(
            self.recording.as_ref(),
            self.opened_at,
            self.passage.len(),
            self.balances.len(),
            self.ended,
            &self.operands,
            &self.resonators,
        )
    }

    /// [definition; agent-inferred] **Open the next recorded Word** on the change the previous one left
    /// ([`Word::continuing`]) at the carry's clock, with the recording bound again and its ring's state and
    /// remainders continued exactly. Refused before any Word exists unless the carry's ring, coordinate,
    /// resonator operands, lattice and clock are this opening's, and the change carries the ring's state.
    pub fn continuing_recorded(
        field: &'c Field,
        operands: Operands,
        change: &EndChange,
        injection: &[Vec<Rat>],
        carry: &RecordingCarry,
    ) -> Result<Self, HnnError> {
        let mut word = Self::continuing(field, operands, change, injection, carry.ticks)?;
        word.admit_recording(carry.ring, carry.coordinate, carry.lattice)?;
        let same = word.operands.resonators()[carry.ring].as_ref() == Some(&carry.operands)
            && change.resonators.get(carry.ring).and_then(Option::as_ref) == Some(&carry.state);
        if !same {
            return Err(HnnError::Unadmitted {
                reason: "a recording continues on its own ring's operands, lattice, clock and state",
            });
        }
        let resonance = word.resonators[carry.ring]
            .as_mut()
            .expect("an admitted recording's ring has its resonance");
        resonance.state = carry.state.clone();
        resonance.remainders = carry.remainders.clone();
        // The opening energy is the restored state's, at the phase the previous hop left: the
        // ring's aggregate balance opens where its first step reads (Codex's review, 14df71fe).
        let resonator = word.operands.resonators()[carry.ring]
            .as_ref()
            .expect("an admitted recording's ring has its resonator");
        resonance.open = resonator.energy_at(
            resonator.phase_at(carry.ticks.saturating_sub(1)),
            &carry.state[0],
            &carry.state[1],
        )?;
        Ok(word)
    }

    /// Continue an already source-admitted recorded point without projecting source storage
    /// or imposing a moment again. The canonical input regenerates its actual new opening
    /// splits; the recording restores its own uninterrupted remainders. This is a zero-tick
    /// opening, separate from the source-imposition entry below.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn continue_recorded_reception_prepared(
        field: &'c Field,
        constitution: &dyn crate::hnn::field::FieldMaterial,
        current: &Current,
        charts: &mut Charts,
        carry: &ReceptionCarry,
        recording: &RecordingCarry,
        prepared: &mut crate::hnn::propagation::PreparedOperands,
    ) -> Result<(Self, EndChange), HnnError> {
        if carry.ticks != recording.ticks() || !carry.fits(field) {
            return Err(HnnError::Unadmitted {
                reason: "a recorded pressure continuation keeps its actual full carried point and clock",
            });
        }
        let mut next_charts = charts.clone();
        let mut next_prepared = prepared.clone();
        let operands = next_prepared.prepare(field, constitution, current, &mut next_charts,
            Some(crate::hnn::propagation::PreparedRecording {
                ring: recording.ring(), coordinate: recording.coordinate(), lattice: recording.lattice(),
            }),)?.0;
        let conductances: Vec<_> = operands.contacts().iter().map(|c| c.conductance().clone()).collect();
        let capacities: Vec<_> = operands.contacts().iter().map(|c| c.forms().0).collect();
        let resonators: Vec<_> = operands.resonators().iter()
            .map(|r| r.as_ref().map(|r| r.material().forms().0)).collect();
        let admitted = carry.crossed(&conductances, &capacities, &resonators)?;
        if admitted != carry.change {
            return Err(HnnError::Unadmitted {
                reason: "recorded pressure continuation consumes the already admitted canonical material and references",
            });
        }
        let nothing: Vec<_> = field.rings().iter().map(|ring| vec![Rat::zero(); ring.width()]).collect();
        let mut word = Self::continuing_recorded(field, operands, &admitted, &nothing, recording)?;
        word.restore_contact_solve_feedback(carry)?;
        *charts = next_charts;
        *prepared = next_prepared;
        Ok((word, admitted))
    }
}

/// [definition; agent-inferred] **How a recorded reception opens** ([`Word::open_received_recorded`]):
/// binding the recording on this reception's Word, or continuing the one the previous recorded Word
/// carried.
#[derive(Clone, Copy, Debug)]
pub enum RecordingOpening<'r> {
    Bind {
        ring: usize,
        coordinate: usize,
        lattice: Option<Lattice>,
    },
    Continue(&'r RecordingCarry),
}

impl<'c> Word<'c> {
    /// [definition; agent-inferred, October 10; the LibriSpeech record §9] **A recorded reception's
    /// Word** on `opening`, the reception carry's law ([`Word::open_received`]) with the recording:
    /// - `Bind`: the reception's Word, the recording bound before its first crossing;
    /// - `Continue`: the carried change crossed into this cut's references under
    ///   [`Absorption::Nothing`], with `Π_int` on every source ring but the recorded one, whose storage
    ///   is the ring's own reflected wave, not an imposed moment port; then the recording continued
    ///   ([`Word::continuing_recorded`]).
    ///
    /// Refused before any change when the moment imposes on the recorded ring's port (the recording
    /// occupies it), and, continuing, unless the opening carries its motion (absorbing nothing) at the
    /// recording carry's own clock.
    #[allow(clippy::too_many_arguments)]
    pub fn open_received_recorded(
        field: &'c Field,
        constitution: &impl ConstitutionRead,
        current: &Current,
        moment: &SourceMoment,
        charts: &mut Charts,
        opening: &WordOpening,
        recording: RecordingOpening<'_>,
    ) -> Result<Self, HnnError> {
        Self::open_received_recorded_prepared(field, constitution, current, moment,
            charts, opening, recording, None,)
    }

    /// Recorded reception through one bounded prepared coefficient representation.
    /// Input, source moments, actual clocks and recording state are still read fresh.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn open_received_recorded_prepared(
        field: &'c Field,
        constitution: &impl ConstitutionRead,
        current: &Current,
        moment: &SourceMoment,
        charts: &mut Charts,
        opening: &WordOpening,
        recording: RecordingOpening<'_>,
        prepared: Option<&mut crate::hnn::propagation::PreparedOperands>,
    ) -> Result<Self, HnnError> {
        let ring = match recording {
            RecordingOpening::Bind { ring, .. } => ring,
            RecordingOpening::Continue(carry) => carry.ring,
        };
        let storage = moment.open_storage(field, constitution, current)?;
        if storage.get(ring).is_none_or(|wave| wave.iter().any(|x| !x.is_zero())) {
            return Err(HnnError::Unadmitted {
                reason: "the recording occupies its source port: no moment imposes there",
            });
        }
        if let RecordingOpening::Continue(recorded) = recording {
            let WordOpening::Received { carry, absorption: Absorption::Nothing, } = opening else {
                return Err(HnnError::Unadmitted {
                    reason: "a recording continues on its carried motion, absorbing nothing",
                });
            };
            if carry.ticks != recorded.ticks {
                return Err(HnnError::Unadmitted { reason: "a recording continues at its own clock", });
            }
        }
        let operands = match prepared {
            Some(prepared) => {
                let (coordinate, lattice) = match recording {
                    RecordingOpening::Bind { coordinate, lattice, .. } => (coordinate, lattice),
                    RecordingOpening::Continue(carry) => (carry.coordinate(), carry.lattice()),
                };
                prepared.prepare(field, constitution, current, charts,
                    Some(crate::hnn::propagation::PreparedRecording { ring, coordinate, lattice, }),)?.0
            }
            None => Operands::at_cut_charted(field, constitution, current, charts)?,
        };
        match recording {
            RecordingOpening::Bind {
                ring,
                coordinate,
                lattice,
            } => {
                let mut word =
                    Self::open_received_storage(field, storage, operands, opening)?;
                word.admit_recording(ring, coordinate, lattice)?;
                Ok(word)
            }
            RecordingOpening::Continue(recorded) => {
                let WordOpening::Received {
                    carry,
                    absorption: Absorption::Nothing,
                } = opening
                else {
                    return Err(HnnError::Unadmitted {
                        reason: "a recording continues on its carried motion, absorbing nothing",
                    });
                };
                if carry.ticks != recorded.ticks {
                    return Err(HnnError::Unadmitted {
                        reason: "a recording continues at its own clock",
                    });
                }
                let contacts = operands.contacts();
                let conductances: Vec<Rat> =
                    contacts.iter().map(|c| c.conductance().clone()).collect();
                let forms: Vec<&ExactRatMatrix> = contacts.iter().map(|c| c.forms().0).collect();
                let resonators: Vec<Option<&ExactRatMatrix>> = operands
                    .resonators()
                    .iter()
                    .map(|r| r.as_ref().map(|r| r.material().forms().0))
                    .collect();
                let crossed = carry.crossed(&conductances, &forms, &resonators)?;
                let mut change = interior_of(field, crossed.clone());
                change.storage[ring] = crossed.storage[ring].clone();
                let mut word = Self::continuing_recorded(field, operands, &change, &storage, recorded)?;
                word.restore_contact_solve_feedback(carry)?;
                Ok(word)
            }
        }
    }

    /// [definition] **The recorded forward word over one receiving epoch**: `e_max − 1` recorded ticks
    /// on the wave's amplitudes from `from` on, then the last junction, returning the receiving ring's
    /// anchors at its epochs ([`Word::forward`]'s read). Refused before any change unless a recording is
    /// bound, the Word has not crossed, and the wave holds every amplitude the ticks consume.
    pub fn forward_recorded(
        &mut self,
        phases: &ReceivingPhases,
        wave: &MatchedWave,
        from: usize,
    ) -> Result<Vec<Vec<Rat>>, HnnError> {
        if self.recording.is_none() || !self.passage.is_empty() {
            return Err(HnnError::Unadmitted {
                reason: "a recorded forward word runs once, from its open, on a bound recording",
            });
        }
        if self.carried.solves_continuing || self.contact_solve_feedback().is_some() {
            return Err(HnnError::Unadmitted {
                reason: "the phased recorded consumer does not reinterpret a complete native contact feedback future",
            });
        }
        let steps = phases.junction_steps();
        if from + steps.saturating_sub(1) > wave.len() {
            return Err(HnnError::Wave {
                what: "the amplitudes a recorded forward word consumes",
            });
        }
        for k in 0..steps.saturating_sub(1) {
            self.receive_recorded(wave, from + k)?;
        }
        self.last_junction()?;
        phases
            .epochs()
            .map(|epoch| {
                self.anchor(epoch, phases.ring())
                    .map(<[Rat]>::to_vec)
                    .ok_or(HnnError::WordEnded {
                        ticks: self.passage.len(),
                    })
            })
            .collect()
    }
}
