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
use crate::hnn::ring::ResonatorOperands;
use crate::hnn::wave::{MatchedWave, WavePort};

/// The recording bound to a Word: its ring and coordinate, the pressure staged for the next full tick,
/// and the receipts of the ticks it drove.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Recording {
    pub(crate) ring: usize,
    pub(crate) coordinate: usize,
    /// The port's own state lattice (`None`: the exact law), the recording's declaration.
    pub(crate) lattice: Option<Lattice>,
    pub(crate) staged: Option<Rat>,
    pub(crate) ticks: Vec<RecordedTick>,
}

/// The pressure staged for one tick, with its ring, coordinate and the port's lattice.
pub(crate) struct Staged {
    pub(crate) ring: usize,
    pub(crate) coordinate: usize,
    pub(crate) lattice: Option<Lattice>,
    pub(crate) incident: Rat,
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
        self.work == &self.incident_energy - &self.absorbed_energy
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
            staged: None,
            ticks: Vec::new(),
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
        if let Some(recording) = self.recording.as_mut() {
            recording.staged = Some(incident.clone());
        }
        let balance = self.tick();
        if let Some(recording) = self.recording.as_mut() {
            recording.staged = None;
        }
        balance
    }

    /// The circulation receipts of the ticks the recording drove, in order.
    pub fn recorded_ticks(&self) -> &[RecordedTick] {
        self.recording.as_ref().map_or(&[], |r| r.ticks.as_slice())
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
                let incident = recording.staged.take().ok_or(HnnError::Unadmitted {
                    reason: "a recorded Word ticks only on an actual pressure (Word::receive_recorded)",
                })?;
                Ok(Some(Staged {
                    ring: recording.ring,
                    coordinate: recording.coordinate,
                    lattice: recording.lattice,
                    incident,
                }))
            }
        }
    }

    /// [definition; agent-inferred] **The recording ring's continuing point** after the last full tick:
    /// refused unless a recording is bound and the Word has not ended at a last junction (its motion
    /// then stands at a crossing whose hop has not run, which the ring's clock does not split).
    pub fn recording_carry(&self) -> Result<RecordingCarry, HnnError> {
        let recording = self.recording.as_ref().ok_or(HnnError::Unadmitted {
            reason: "a recording's carry is read from a recorded Word",
        })?;
        if self.ended {
            return Err(HnnError::WordEnded {
                ticks: self.passage.len(),
            });
        }
        let resonance = self.resonators[recording.ring]
            .as_ref()
            .expect("a bound recording's ring has its resonance");
        Ok(RecordingCarry {
            ring: recording.ring,
            coordinate: recording.coordinate,
            ticks: self.opened_at + self.passage.len(),
            lattice: recording.lattice,
            operands: self.operands.resonators()[recording.ring]
                .clone()
                .expect("a bound recording's ring has its resonator"),
            state: resonance.state.clone(),
            remainders: resonance.remainders.clone(),
        })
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
        Ok(word)
    }
}
