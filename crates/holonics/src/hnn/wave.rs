//! **A matched wave at a loaded ring's port, and the ring that continues across its stream** (second
//! rung of the acoustic line; the
//! [record](../../../../research/records/2026-10-09_A_MATCHED_WAVE_ENTERS_A_LOADED_RING_AND_ITS_STATE_CROSSES_ITS_OWN_SECTION.md);
//! #148, #73, #386).
//!
//! [definition; agent-inferred, October 9] **A wave is not a code.** THE_MACHINE guard 9 keeps an
//! exterior *code* (a byte, a code point, a sample read as an alphabet's symbol, a joint angle)
//! out of the field: only an `Encoded` passage, whose classes the field's own key location
//! founded, enters it. A sampled sound read as a *pressure* is a different quantity: an exact
//! amplitude with a power pairing, the incident wave `a` of a source matched to a ring's storage
//! port, whose reflected wave `b = a − (2/Y) ω` returns to the source, and the power that
//! crosses is `(Y/4)(a² − b²)`. It is admitted at a port by passivity (the ring's certified
//! operator, [`crate::hnn::ring::ResonatorMaterial::certify`]), and by nothing else:
//!
//! ```text
//! MatchedWave { Y, h, a_0, a_1, … }            exact amplitudes, the port's admittance, the exact step
//! M ω = 2C w + h a − h K u ,  M = 2C + (h/Y) I + h D + (h²/2) K       (the owner's tick, hnn::ring)
//! u′ = u + h ω ,  w′ = 2ω − w ,  b = a − (2/Y) ω
//! E′ − E = (h Y/4)(a² − b²) − h ω D ω ,   E = ½ (K u² + C w²)         (ResonatorStep::closes)
//! ```
//!
//! [`MatchedWave`] is a separate type: it is built from exact amplitudes and a declared port and
//! step, never from an [`crate::hnn::encoding::Encoded`], and no conversion either way exists
//! (structural, `E0277` and `E0308` below). A sample as a symbol keeps having no path into the
//! field; a sample as a wave amplitude has a path to a *port*, where the ring's own dynamics make
//! the symbols (see [`crate::hnn::dynamic_section`]). The calibration of a recording to
//! amplitudes (a gain, an origin, an exact step) is the boundary chart's and declares nothing of
//! meaning; the type carries only the exact numbers and the port they were matched to.
//!
//! [definition] **The matched source is not the World.** `hnn::word::world_boundary` returns an
//! actual co-clock World's wave at an unloaded source port and books `hY(|b|² − |a|²)/4 = −W_World`
//! against that World's state (`admit_source_boundary` refuses a loaded ring). A recording is a
//! non-participating source: its incident wave comes from the chart, not from a state that the
//! reflection would change, and the reflected wave is absorbed by the matched source. The
//! power that crosses is the same pairing, booked at the boundary per tick
//! ([`ReceivedTick::boundary_work`]); the World's join is not changed.
//!
//! [definition] **The ring continues across the stream** ([`WavePort`]). The mode state `(u, w)` of
//! the ring is carried from tick to tick and from wave to wave: it is the quotient of the past
//! sufficient for the ring's response to its admitted future (a Kalman realization of its impulse
//! response), never a record of the samples. The port holds the operands, the driven coordinate,
//! that state and its clock, and nothing that grows. `hnn::word` drops a loaded ring's mode state
//! at the word's end; this owner is a continuing port outside any word. A Word joins the same law at
//! a loaded source ring by replacement (`hnn::word::recording`, the ideal three-port circulator): the
//! recording drives that ring alone, so its state, remainders and reflected wave are this port's,
//! across Words, while the field hears the reflected wave. The chunking of a stream changes nothing: `s_((j+1)g) = Tᵍ s_(jg) + Σ_a T^(g−1−a) B x_(jg+a)`.
//!
//! [definition; hypotheses] The ring is **passive**, unpumped and linear, on the exact law
//! ([`WavePort::at_rest`]) or with its state carried on a declared lattice ([`WavePort::on_lattice`]). Passive: `C ⪰ 0` and `D ⪰ 0` are the owner's (`ResonatorMaterial::new`), and
//! [`WavePort::at_rest`] requires `K ⪰ 0`, decided exactly by the inertia owner, so that the stored
//! energy `E = ½ (w C w + u K u)` is nonnegative and the net work the source gives from rest is
//! nonnegative (`Σ boundary_work ≥ E ≥ 0`). The loaded-solve certificate `2C + hD + (h²/2)K ⪰ 0`
//! alone does not give that: `C = I`, `K = −I`, `D = 0`, `h = Y = 1` is certified, its balances close,
//! and a wave of amplitudes `1, 0` is repaid with more than it brought (incident `1/4`, reflected
//! `13/20`, `E = −2/5`). A signed stiffness (a boost) has its own owner, the signature path; this port
//! is the passive one. The consumer equation above is the unpumped one, and the pump's subharmonic
//! locks and the sheet symbol are the owed pumped port.
//!
//! [definition] **The boundary work is over the whole port vector.** The ring's coordinates are coupled
//! by `K` (and `C`, `D`), so a wave on one coordinate is reflected on all of them:
//! `b = a − (2/Y) ω` is a vector, and the work booked is `(hY/4)(|a|² − |b|²)` with both norms over the
//! full vector ([`ReceivedTick::reflected`]), not over the driven coordinate. (`C = I`,
//! `K = [[2, 1], [1, 2]]`, `h = Y = 1`, input `(1, 0)` reflects `b = (31/63, 4/63)`: the work is
//! `748/3969`, where the driven coordinate alone would give `752/3969`.) The wave drives one real coordinate (a mono pressure drives the
//! real force of a node; the quadrature stays at rest for an isotropic node). Each tick's balance is
//! checked before the state is committed, and a refused tick leaves the port as it was.
//!
//! The computational object is the helical pair interaction. Of the winding guide's six general
//! objects this owner touches the **tube** (the port is the boundary of a longitudinal span: the
//! wave is consumed as a pairing, reflected at the boundary, on its clock `h`), **cell holonomy**
//! (the state carried across the cells of the stream) and **continuation** (the level the ring lifts
//! from is its state; the stream is a section of it). The helix and the placement are
//! `hnn::dynamic_section`'s reading of this state; the pair, a lock of one ring against another,
//! stays attached through that reading's arrival word and is not built here.
//!
//! | Law | Lean | Rust |
//! |---|---|---|
//! | the executed tick closes with every term, the port term the wave's `(hY/4)(a² − b²)` | `HNN/Ring.ring_tick_executed_energy_balance` | [`ReceivedTick::closes`], `ResonatorStep::closes` |
//! | the matched port, the wave booked as boundary work, the continuing state | owed (#62) | [`MatchedWave`], [`WavePort`] |
//! | a wave is not a code | structural (`compile_fail`) | [`MatchedWave`] |
//! | the port on a lattice: the state split by error feedback, its remainders carried, every tick closing with its chart and split terms within their bounds | `HNN/Ring.ring_tick_executed_energy_balance`, `feedback_tick`; the port's own statement owed (#62) | [`WavePort::on_lattice`] |
//!
//! [definition; agent-inferred, October 10; the
//! [bank record](../../../../research/records/2026-10-10_A_BANK_OF_RINGS_SOUNDS_ITS_EMISSION_ON_A_BOUNDED_LATTICE.md)]
//! **The port on a lattice** ([`WavePort::on_lattice`]). On the exact law the carried state's
//! denominators grow with every tick (the factor `145` per tick on the replica's bank), so its bits
//! grow linearly with the stream. The bounded realization is the ring owner's own lattice step:
//! the solve stays exact, and the rate, displacement and velocity images are each split at the
//! declared lattice `2^(−L)` by error feedback (`hnn::chart::carry`, `x + r′ = y + r`), with the
//! remainders carried by the port from tick to tick, never released mid-stream. Every carried state
//! entry then lies on the lattice. Each tick's balance gains the chart and split terms, each within
//! its certified bound (`ResonatorStep::closes`), and the port books them:
//! `E′ − E = W_port − hωDω + chart + split`.
//!
//! # Guard 9, the second half: a wave is not an `Encoded`
//!
//! A `MatchedWave` is never forged (structural, `E0451`), is never made from an `Encoded`, and
//! never becomes one (`E0277`); each type is refused where the other goes (`E0308`):
//!
//! ```compile_fail,E0451
//! use holonics::hnn::wave::MatchedWave;
//! use holonics::ratio::Rat;
//! fn forge(admittance: Rat, hop: Rat) -> MatchedWave {
//!     MatchedWave { admittance, hop, samples: Vec::new() }
//! }
//! ```
//!
//! ```compile_fail,E0277
//! use holonics::hnn::encoding::Encoded;
//! use holonics::hnn::wave::MatchedWave;
//! fn from_a_code(encoded: Encoded) -> MatchedWave {
//!     encoded.into()
//! }
//! ```
//!
//! ```compile_fail,E0277
//! use holonics::hnn::encoding::Encoded;
//! use holonics::hnn::wave::MatchedWave;
//! fn into_a_code(wave: MatchedWave) -> Encoded {
//!     wave.into()
//! }
//! ```
//!
//! ```compile_fail,E0308
//! use holonics::hnn::encoding::Encoded;
//! use holonics::hnn::wave::MatchedWave;
//! fn ingest(_: &Encoded) {}
//! fn a_wave_where_a_code_goes(wave: &MatchedWave) {
//!     ingest(wave)
//! }
//! ```
//!
//! ```compile_fail,E0308
//! use holonics::hnn::encoding::Encoded;
//! use holonics::hnn::wave::WavePort;
//! fn a_code_where_a_wave_goes(port: &mut WavePort, encoded: &Encoded) {
//!     let _ = port.receive(encoded);
//! }
//! ```
//!
//! The lawful form compiles and runs: a matched wave of exact amplitudes at a declared port, every
//! tick closing its balance, the state carried.
//!
//! ```
//! use holonics::hnn::ring::{ResonatorMaterial, ResonatorOperands};
//! use holonics::hnn::wave::{MatchedWave, WavePort};
//! use holonics::ratio::linear::ExactRatMatrix;
//! use holonics::ratio::{integer, rat};
//! fn main() -> Result<(), Box<dyn std::error::Error>> {
//!     let identity = ExactRatMatrix::identity(2)?;
//!     let material = ResonatorMaterial::new(
//!         identity.clone(),
//!         identity.scaled(&integer(2)),
//!         ExactRatMatrix::zero(2, 2)?,
//!         None,
//!     )?;
//!     let operands = ResonatorOperands::at_cut(0, &material, &integer(2), &integer(1), None)?;
//!     let mut port = WavePort::at_rest(operands, 0)?;
//!     let wave = MatchedWave::new(integer(2), integer(1), vec![integer(3), rat(-1, 2), integer(0)])?;
//!     for tick in port.receive(&wave)? {
//!         assert!(tick?.closes());
//!     }
//!     assert_eq!(port.ticks(), 3);
//!     Ok(())
//! }
//! ```

use num_traits::{One, Signed, Zero};

use crate::hnn::HnnError;
use crate::hnn::constitution::Lattice;
use crate::hnn::contact::symmetric;
use crate::hnn::ring::{ResonatorOperands, ResonatorRemainders, ResonatorStep};
use crate::ratio::linear::ExactRatMatrix;
use crate::ratio::linear::inertia::inertia;
use crate::ratio::linear::vector::dot;
use crate::ratio::{Rat, integer};
use crate::receiver::globe::CausalChord;

pub mod input;
mod target;
pub use target::{DeclaredMetric, ReadingMetric, TargetReceiving, TargetStep};

/// [definition; agent-inferred, October 9] **A matched wave**: the incident wave amplitudes of a
/// source matched to a port of admittance `Y`, on an exact step `h`, one amplitude per tick
/// (module header). The fields are private and nothing converts an
/// [`crate::hnn::encoding::Encoded`] into one or one into it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MatchedWave {
    admittance: Rat,
    hop: Rat,
    samples: Vec<Rat>,
}

impl MatchedWave {
    /// A matched wave at the port's admittance and the exact step; both are refused unless
    /// positive. The amplitudes are exact rationals (an integer PCM needs no quantization).
    pub fn new(admittance: Rat, hop: Rat, samples: Vec<Rat>) -> Result<Self, HnnError> {
        if !admittance.is_positive() || !hop.is_positive() {
            return Err(HnnError::NonpositiveDeclaration);
        }
        Ok(Self {
            admittance,
            hop,
            samples,
        })
    }

    /// The admittance `Y` of the port the source is matched to.
    pub fn admittance(&self) -> &Rat {
        &self.admittance
    }

    /// The exact step `h` between amplitudes: the wave's clock in the ring's time.
    pub fn hop(&self) -> &Rat {
        &self.hop
    }

    /// The incident amplitudes, in tick order.
    pub fn samples(&self) -> &[Rat] {
        &self.samples
    }

    pub fn len(&self) -> usize {
        self.samples.len()
    }

    pub fn is_empty(&self) -> bool {
        self.samples.is_empty()
    }
}

/// [definition] **One received tick**: the incident amplitude `a` on the driven coordinate, the
/// reflected wave `b` on **every** coordinate of the port, the energy the incident and the reflected
/// waves carry through the port (both over the full vector), the net work booked at the boundary, and
/// the owner's executed step.
#[derive(Clone, Debug, PartialEq)]
pub struct ReceivedTick {
    /// The port's clock before the tick: the index of the amplitude consumed.
    pub tick: usize,
    /// `a`, the incident amplitude on the driven coordinate.
    pub incident: Rat,
    /// The coordinate the wave drives.
    pub coordinate: usize,
    /// `b = a − (2/Y) ω`, the whole reflected wave: every coordinate of the port reflects, not only
    /// the driven one.
    pub reflected: Vec<Rat>,
    /// `(hY/4) Σ a²` over the ring's coordinates.
    pub incident_energy: Rat,
    /// `(hY/4) Σ b²` over the ring's coordinates.
    pub reflected_energy: Rat,
    /// The net energy the source gives the ring through the port: incident less reflected.
    pub boundary_work: Rat,
    /// The owner's executed tick (its state, rate, remainders and balance terms).
    pub step: ResonatorStep,
    /// The lattice exponent `L` the state was carried on, or `None` under the exact law.
    pub lattice: Option<u32>,
}

impl ReceivedTick {
    /// The reflected amplitude on the driven coordinate: one entry of [`ReceivedTick::reflected`].
    pub fn driven_reflected(&self) -> &Rat {
        &self.reflected[self.coordinate]
    }

    /// **The consumer equation, every tick**: the owner's step closes
    /// ([`ResonatorStep::closes`]) with no pump or integration term (the unpumped law), the booked
    /// work is the incident less the reflected energy, and the stored energy changes by that work
    /// less the ring's dissipation, `E′ − E = (hY/4)(a² − b²) − h ω D ω`, plus, on a lattice, the
    /// chart and split terms within their certified bounds; under the exact law both are zero.
    pub fn closes(&self) -> bool {
        let step = &self.step;
        step.closes()
            && self.reflected == step.output
            && step.pump.is_zero()
            && step.integration.is_zero()
            && (self.lattice.is_some() || (step.chart.is_zero() && step.split.is_zero()))
            && self.boundary_work == &self.incident_energy - &self.reflected_energy
            && &step.after - &step.before
                == &self.boundary_work - &step.dissipation + &step.chart + &step.split
    }

    /// The ring's emission `e = b − a`: the reflected wave less the direct reflection of the
    /// incident amplitude on the driven coordinate, `−(2/Y) ω`, what the ring itself sends back.
    pub fn emission(&self) -> Vec<Rat> {
        let mut out = self.reflected.clone();
        out[self.coordinate] = &out[self.coordinate] - &self.incident;
        out
    }
}

/// [definition; agent-inferred, October 9] **A ring continuing across a matched wave's stream**
/// (module header): the operands of one unpumped, linear, exact ring, the coordinate the wave
/// drives, the mode state `(u, w)` and the port's clock. Nothing that grows with the stream.
#[derive(Clone, Debug)]
pub struct WavePort {
    operands: ResonatorOperands,
    coordinate: usize,
    state: [Vec<Rat>; 2],
    tick: usize,
    lattice: Option<Lattice>,
    remainders: ResonatorRemainders,
}

impl WavePort {
    /// **A port at rest**: the ring's operands and the real coordinate the wave drives. Refused
    /// when the coordinate is outside the ring's width, the ring is pumped, scheduled, nonlinear
    /// or on a lattice (the consumer equation is the unpumped exact one), or its stiffness `K` is
    /// not positive semidefinite (the port is the passive one; module header).
    pub fn at_rest(operands: ResonatorOperands, coordinate: usize) -> Result<Self, HnnError> {
        let width = operands.width();
        if coordinate >= width {
            return Err(HnnError::Shape {
                what: "the driven coordinate (inside the ring's realified width)",
                expected: width,
                found: coordinate,
            });
        }
        let material = operands.material();
        if material.pump().is_some() || operands.schedule().is_some() {
            return Err(HnnError::Resonator {
                ring: operands.ring(),
                what: "a matched wave drives an unpumped ring; the pumped port is owed",
            });
        }
        if material.saturation().is_some() || !operands.charts().is_empty() {
            return Err(HnnError::Resonator {
                ring: operands.ring(),
                what: "a matched wave drives a linear ring on the exact law",
            });
        }
        // Passive: C and D are positive semidefinite by the owner; K must be too, or the stored
        // energy is not nonnegative and the port can be repaid more than it brought (module header).
        let (_, stiffness, _) = material.forms();
        if inertia(&symmetric(stiffness)?).negative != 0 {
            return Err(HnnError::Resonator {
                ring: operands.ring(),
                what: "a matched wave drives a passive ring: its stiffness K must be positive semidefinite (a signed stiffness has its own owner)",
            });
        }
        let rest = vec![Rat::zero(); width];
        Ok(Self {
            operands,
            coordinate,
            state: [rest.clone(), rest.clone()],
            tick: 0,
            lattice: None,
            remainders: ResonatorRemainders {
                rate: rest.clone(),
                state: [rest.clone(), rest],
            },
        })
    }

    /// **A port at rest whose state is carried on `lattice`** (module header): the same admission
    /// as [`Self::at_rest`] (an exact solve, no chart), with every tick's rate and state split at
    /// `2^(−L)` by error feedback and the remainders carried by the port.
    pub fn on_lattice(
        operands: ResonatorOperands,
        coordinate: usize,
        lattice: Lattice,
    ) -> Result<Self, HnnError> {
        let mut port = Self::at_rest(operands, coordinate)?;
        port.lattice = Some(lattice);
        Ok(port)
    }

    /// The lattice the state is carried on, `None` under the exact law.
    pub fn lattice(&self) -> Option<Lattice> {
        self.lattice
    }

    /// The remainders the next tick meets (all zero under the exact law).
    pub fn remainders(&self) -> &ResonatorRemainders {
        &self.remainders
    }

    /// [definition; agent-inferred, October 10; the bank record §7] **A key seated at the port**:
    /// the carried state replaced by `state`, as one action at the port that sets the ring's initial
    /// configuration for the epoch it opens, returning the work it books, `E(state) − E(before)`.
    /// On a lattice the key must lie on it, and the carried remainders are cleared: they were the
    /// rounding of the trajectory the key replaces. Refused for a state of another width.
    pub fn seat(&mut self, state: [Vec<Rat>; 2]) -> Result<Rat, HnnError> {
        let width = self.operands.width();
        if state[0].len() != width || state[1].len() != width {
            return Err(HnnError::Shape {
                what: "a seated key has the ring's realified width",
                expected: width,
                found: state[0].len().min(state[1].len()),
            });
        }
        if let Some(lattice) = self.lattice
            && !state.iter().flatten().all(|x| lattice.contains(x))
        {
            return Err(HnnError::Wave {
                what: "a key seated at a port on a lattice lies on that lattice",
            });
        }
        let before = self.stored_energy()?;
        self.state = state;
        if self.lattice.is_some() {
            let rest = vec![Rat::zero(); width];
            self.remainders = ResonatorRemainders {
                rate: rest.clone(),
                state: [rest.clone(), rest],
            };
        }
        Ok(self.stored_energy()? - before)
    }

    /// The ring's operands.
    pub fn operands(&self) -> &ResonatorOperands {
        &self.operands
    }

    /// The coordinate the wave drives.
    pub fn coordinate(&self) -> usize {
        self.coordinate
    }

    /// The port's clock: the amplitudes consumed so far.
    pub fn ticks(&self) -> usize {
        self.tick
    }

    /// The mode state `[u, w]` the next amplitude meets: the carried quotient.
    pub fn state(&self) -> [&[Rat]; 2] {
        [&self.state[0], &self.state[1]]
    }

    /// The driven coordinate's phase point `(w, u)`, the plane
    /// [`crate::hnn::dynamic_section::SectionReader`] reads.
    pub fn phase_point(&self) -> [Rat; 2] {
        [
            self.state[1][self.coordinate].clone(),
            self.state[0][self.coordinate].clone(),
        ]
    }

    /// The stored energy `E = ½ (w C w + u K u)` of the carried state.
    pub fn stored_energy(&self) -> Result<Rat, HnnError> {
        self.operands.energy_at(
            self.operands.phase_at(self.tick),
            &self.state[0],
            &self.state[1],
        )
    }

    /// **Receive a matched wave**: an iterator that consumes one amplitude per `next`, in order,
    /// carrying the state. Refused unless the wave is matched to this port (its admittance and
    /// step are the operands'). Ticks not drawn are not consumed; the port's clock says where it is.
    pub fn receive<'a>(&'a mut self, wave: &'a MatchedWave) -> Result<Receiving<'a>, HnnError> {
        if wave.admittance != *self.operands.admittance() || wave.hop != *self.operands.hop() {
            return Err(HnnError::Wave {
                what: "the wave is not matched to this port: its admittance or its step differs",
            });
        }
        Ok(Receiving {
            port: self,
            wave,
            next: 0,
        })
    }

    /// One amplitude: the owner's step, its balance checked, and only then the state committed.
    fn consume(&mut self, incident: &Rat) -> Result<ReceivedTick, HnnError> {
        let mut drive = vec![Rat::zero(); self.operands.width()];
        drive[self.coordinate] = incident.clone();
        let step = self.operands.step(
            self.tick,
            &drive,
            [&self.state[0], &self.state[1]],
            &self.remainders,
            self.lattice.as_ref(),
        )?;
        let quarter = self.operands.hop() * self.operands.admittance() / integer(4);
        let incident_energy = &quarter * dot(&drive, &drive);
        let reflected_energy = &quarter * dot(&step.output, &step.output);
        let received = ReceivedTick {
            tick: self.tick,
            incident: incident.clone(),
            coordinate: self.coordinate,
            reflected: step.output.clone(),
            boundary_work: &incident_energy - &reflected_energy,
            incident_energy,
            reflected_energy,
            step,
            lattice: self.lattice.map(|lattice| lattice.exponent()),
        };
        if !received.closes() {
            return Err(HnnError::Wave {
                what: "the executed tick's port balance does not close",
            });
        }
        self.state = received.step.state.clone();
        if self.lattice.is_some() {
            self.remainders = received.step.remainders().clone();
        }
        self.tick += 1;
        Ok(received)
    }
}

// -------------------------------------------------------------------------------------------
// the port's ring as a globe: its reflection read on its modes (the globe record)

/// [definition; agent-inferred, October 11; the
/// [globe record](../../../../research/records/2026-10-11_THE_GLOBE_RECEIVER_READS_AN_ARRIVAL_ON_ITS_INTERIOR_MODES_THROUGH_ITS_CAUSAL_CHORD.md)
/// §2; the endgame record §3d] **What the port's ring perceived of a matched wave: the news.** The
/// counterfactual is the port's own free continuation, its own tick run from the same state and clock
/// with nothing arriving; what the arrival changed is the executed reading less that continuation.
/// It carries the executed ticks and the free ticks, each closing its balance; the news of the
/// emission `n_t = e_t − e^free_t` (`e_t = b_t − a_t e_c = −(2/Y) ω_t` over every coordinate); its
/// split on the ring's modes, `n^(k)_t = C_e P_k (x̄_t − x̄^free_t)` with `x̄_t` the tick's midpoint
/// state; what the arrival left on each mode at the section after the last tick,
/// `P_k (x_L − x^free_L)`; and the modes it excited there.
#[derive(Clone, Debug, PartialEq)]
pub struct Perception {
    pub ticks: Vec<ReceivedTick>,
    /// The free continuation's ticks: the same port, state and clock under a silent wave.
    pub free: Vec<ReceivedTick>,
    /// `[tick]`: the emission's news `e_t − e^free_t`.
    pub news: Vec<Vec<Rat>>,
    /// `[mode][tick]`: the mode's share of the news, over every coordinate of the port.
    pub modal_news: Vec<Vec<Vec<Rat>>>,
    /// `[mode]`: `P_k (x_L − x^free_L)`, as `[u, w]`: what the arrival left on the mode.
    pub section: Vec<[Vec<Rat>; 2]>,
    /// The modes on which the arrival left a nonzero section state.
    pub excited: Vec<usize>,
}

impl WavePort {
    /// The port's continuous law `ẋ = Ax + Bβ`, `e = C_e x` on `x = (u, w)`: `u̇ = w`,
    /// `C ẇ = β − (I/Y + D) w − K u`, `e = −(2/Y) w`. Refused for a singular `C` (the descriptor
    /// chord is owed).
    fn globe_law(&self) -> Result<[ExactRatMatrix; 3], HnnError> {
        let n = self.operands.width();
        let (capacity, stiffness, dissipation) = self.operands.material().forms();
        let inverse = capacity.inverse().map_err(|_| HnnError::Resonator {
            ring: self.operands.ring(),
            what: "the port's globe reads an invertible capacity C; the descriptor chord is owed",
        })?;
        let admittance = self.operands.admittance();
        let damping = ExactRatMatrix::identity(n)?
            .scaled(&(Rat::one() / admittance))
            .add(dissipation)?;
        let stiff = inverse.multiply(stiffness)?;
        let damp = inverse.multiply(&damping)?;
        let interior = ExactRatMatrix::shaped(
            2 * n,
            2 * n,
            (0..2 * n)
                .map(|i| {
                    (0..2 * n)
                        .map(|j| match (i < n, j < n) {
                            (true, false) if j - n == i => Rat::one(),
                            (true, _) => Rat::zero(),
                            (false, true) => -stiff.get(i - n, j).expect("in range").clone(),
                            (false, false) => -damp.get(i - n, j - n).expect("in range").clone(),
                        })
                        .collect()
                })
                .collect(),
        )?;
        let source = ExactRatMatrix::shaped(
            2 * n,
            1,
            (0..2 * n)
                .map(|i| vec![if i < n { Rat::zero() } else { inverse.get(i - n, self.coordinate).expect("in range").clone() }])
                .collect(),
        )?;
        let gain = -integer(2) / admittance;
        let read = ExactRatMatrix::shaped(
            n,
            2 * n,
            (0..n)
                .map(|i| (0..2 * n).map(|j| if j == n + i { gain.clone() } else { Rat::zero() }).collect())
                .collect(),
        )?;
        Ok([interior, source, read])
    }

    /// [definition; agent-inferred, October 11] **The port's ring as a globe**: the causal chord
    /// `H(s) = C_e(sI − A)⁻¹B` of its continuous law (`receiver::globe`), from the incident amplitude
    /// on the driven coordinate to the emission on every coordinate. Its lines are the irreducible
    /// factors of `det(C s² + (I/Y + D) s + K)` over `ℚ`; no eigenvector is declared (where
    /// [`ModalReader`] reads the full state, this reads it on the ring's own modes).
    pub fn globe(&self) -> Result<CausalChord, HnnError> {
        let [interior, source, read] = self.globe_law()?;
        Ok(CausalChord::new(interior, source, read)?)
    }

    /// [definition; agent-inferred, October 11] **Receive a matched wave and read its news on the
    /// ring's modes** (the globe record §2). The ring executes its own tick (the owner's solve, each
    /// balance closing before the state commits); a copy of the port at the same state and clock runs
    /// the same tick under a silent wave (its free continuation, the counterfactual); and each tick's
    /// midpoint difference `x̄_t − x̄^free_t` is split by the globe's projectors. The tick is the
    /// implicit midpoint of `ẋ = Ax + Bβ` read at `x̄_t`, linear in `(x, β)`, so the news is the forced
    /// response from rest whatever the port carried, and the consumer equation is, for every mode `k`
    /// and tick `t`,
    ///
    /// ```text
    /// n_t = e_t − e^free_t = Σ_k n^(k)_t ,   n^(k)_t = C_e P_k (x̄_t − x̄^free_t) = Σ_(j ≤ t) M^(k)_j a_(t−j)
    /// Σ_j M^(k)_j z^(−j) = (N_k / p_k^(m_k))((2/h)(z − 1)/(z + 1))      (CausalChord::mode_series)
    /// ```
    ///
    /// because `P_k` commutes with `(I − hA/2)⁻¹(I + hA/2)` and `C(x_t + x_(t+1))/2` has the
    /// transfer `H((2/h)(z − 1)/(z + 1))` exactly. Refused for a globe that is not this port's
    /// (`globe` must be [`Self::globe`]'s return) and on a lattice, where the carried state is split
    /// by error feedback and the modal split of its remainders is owed. A refused tick leaves the
    /// port where that tick found it, as [`Self::receive`] does.
    pub fn perceive(&mut self, globe: &CausalChord, wave: &MatchedWave) -> Result<Perception, HnnError> {
        if self.lattice.is_some() {
            return Err(HnnError::Wave { what: "the modal split of a lattice-carried state is owed; perceive on the exact law" });
        }
        let [interior, source, read] = self.globe_law()?;
        if globe.interior() != &interior || globe.source() != &source || globe.read() != &read {
            return Err(HnnError::Wave { what: "the globe read here is the port's own chord" });
        }
        let mut continuation = self.clone();
        let silent = MatchedWave::new(wave.admittance.clone(), wave.hop.clone(), vec![Rat::zero(); wave.len()])?;
        let free = continuation.receive(&silent)?.collect::<Result<Vec<_>, _>>()?;
        let ticks = self.receive(wave)?.collect::<Result<Vec<_>, _>>()?;
        let midpoint = |tick: &ReceivedTick| -> Vec<Rat> {
            tick.step
                .input
                .iter()
                .zip(&tick.step.state)
                .flat_map(|(before, after)| before.iter().zip(after).map(|(a, b)| (a + b) / integer(2)))
                .collect()
        };
        let modes = globe.modes();
        let mut news = Vec::with_capacity(ticks.len());
        let mut modal_news = vec![Vec::with_capacity(ticks.len()); modes.len()];
        for (driven, quiet) in ticks.iter().zip(&free) {
            news.push(driven.emission().iter().zip(quiet.emission()).map(|(a, b)| a - b).collect());
            let difference: Vec<Rat> = midpoint(driven).iter().zip(midpoint(quiet)).map(|(a, b)| a - b).collect();
            for (k, mode) in modes.iter().enumerate() {
                modal_news[k].push(read.apply(&mode.projector().apply(&difference)?)?);
            }
        }
        let n = self.operands.width();
        let left: Vec<Rat> = self
            .state
            .iter()
            .flatten()
            .zip(continuation.state.iter().flatten())
            .map(|(a, b)| a - b)
            .collect();
        let mut section = Vec::with_capacity(modes.len());
        let mut excited = Vec::new();
        for (k, mode) in modes.iter().enumerate() {
            let part = mode.projector().apply(&left)?;
            if part.iter().any(|x| !x.is_zero()) {
                excited.push(k);
            }
            section.push([part[..n].to_vec(), part[n..].to_vec()]);
        }
        Ok(Perception { ticks, free, news, modal_news, section, excited })
    }
}

/// The ticks of one matched wave received by a port, drawn lazily ([`WavePort::receive`]).
#[derive(Debug)]
pub struct Receiving<'a> {
    port: &'a mut WavePort,
    wave: &'a MatchedWave,
    next: usize,
}

impl Iterator for Receiving<'_> {
    type Item = Result<ReceivedTick, HnnError>;

    fn next(&mut self) -> Option<Self::Item> {
        let sample = self.wave.samples.get(self.next)?;
        let received = self.port.consume(sample);
        // A refused tick ends the reception: the port stays where it was.
        self.next = if received.is_ok() {
            self.next + 1
        } else {
            self.wave.samples.len()
        };
        Some(received)
    }
}

// -------------------------------------------------------------------------------------------
// the port's learned physical receiving relation (the departure record §17)

/// [definition; agent-inferred, October 10; the departure record §17, Codex's source-bound derivation]
/// **The port's full-state identity reader in declared units**: the ring's full state in its own
/// coordinates (a modal reader only where `KV = λCV` is declared), a declared time `T₀`, displacement
/// `U₀` and energy `E₀ > 0`. It reads the actual state as the dimensionless `y = (T₀ w / U₀, u / U₀)` and
/// carries the ring's storage metric `M = blockdiag((U₀/T₀)² C, U₀² K)` as `G = M / E₀`, so that
/// `E = E₀ yᵀ G y / 2` is the stored energy `½(wᵀ C w + uᵀ K u)` exactly (K1). Every value is exact.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModalReader {
    capacity: crate::ratio::linear::ExactRatMatrix,
    stiffness: crate::ratio::linear::ExactRatMatrix,
    time: Rat,
    displacement: Rat,
    energy: Rat,
}

impl ModalReader {
    /// **The full-state identity reader of a port's ring.** It reads only a [`WavePort`]'s ring, whose
    /// admission refuses a pump, a schedule, a saturation, charts and a stiffness that is not positive
    /// semidefinite, so its quadratic form `½(wᵀCw + uᵀKu)` is the ring's stored energy. Refused unless `T₀`,
    /// `U₀` and `E₀` are positive.
    pub fn identity(port: &WavePort, time: Rat, displacement: Rat, energy: Rat) -> Result<Self, HnnError> {
        if !time.is_positive() || !displacement.is_positive() || !energy.is_positive() {
            return Err(HnnError::Unadmitted { reason: "a reader's declared time, displacement and energy are positive" });
        }
        let (capacity, stiffness, _) = port.operands().material().forms();
        Ok(Self { capacity: capacity.clone(), stiffness: stiffness.clone(), time, displacement, energy })
    }

    /// The width of a reading: `2n` for a ring of `n` coordinates.
    pub fn width(&self) -> usize {
        2 * self.capacity.rows()
    }

    /// **Read the actual state** `[u, w]` as `y = (T₀ w / U₀, u / U₀)`.
    pub fn read(&self, state: [&[Rat]; 2]) -> Result<Vec<Rat>, HnnError> {
        let n = self.capacity.rows();
        if state[0].len() != n || state[1].len() != n {
            return Err(HnnError::Shape { what: "a ring state read by its modes", expected: n, found: state[0].len() });
        }
        let rate = &self.time / &self.displacement;
        let mut y: Vec<Rat> = state[1].iter().map(|w| w * &rate).collect();
        y.extend(state[0].iter().map(|u| u / &self.displacement));
        Ok(y)
    }

    /// **`G v`**, the metric applied to a reading-shaped vector.
    pub fn metric(&self, v: &[Rat]) -> Result<Vec<Rat>, HnnError> {
        let n = self.capacity.rows();
        if v.len() != 2 * n {
            return Err(HnnError::Shape { what: "a reading-shaped vector", expected: 2 * n, found: v.len() });
        }
        let ratio = &self.displacement / &self.time;
        let shape = |_| HnnError::Shape { what: "the ring's storage forms", expected: n, found: 0 };
        let mut out: Vec<Rat> = self.capacity.apply(&v[..n]).map_err(shape)?.into_iter().map(|x| x * &ratio * &ratio / &self.energy).collect();
        let u0 = &self.displacement;
        out.extend(self.stiffness.apply(&v[n..]).map_err(shape)?.into_iter().map(|x| x * u0 * u0 / &self.energy));
        Ok(out)
    }

    /// **The stored energy of a reading**, `E₀ yᵀ G y / 2`.
    pub fn energy_of(&self, y: &[Rat]) -> Result<Rat, HnnError> {
        Ok(&self.energy * dot(y, &self.metric(y)?) / integer(2))
    }
}

/// [definition; agent-inferred, October 10; the departure record §17] **The comparison of a produced
/// reading with the observed one** in the reader's metric: the residual `r = ŷ − y`, `Φ = rᵀ G r / 2`
/// (the residual's energy in units of `E₀`) and `∂Φ/∂ŷ = G r`. Finite at every observation: it needs no
/// class.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PhysicalComparison {
    pub residual: Vec<Rat>,
    pub phi: Rat,
    pub gradient: Vec<Rat>,
}

/// [definition; agent-inferred, October 10] **One certified step of the learned relation**: the
/// comparison before, the certified step (`a`, `C`, `η`) and `Φ` after. On the exact map
/// `Φ_after ≤ Φ − η a / 2`. On a carried map that strict certificate holds for the ideal candidate
/// ([`CarriedStep::phi_ideal`]) only; the published `Φ_after` is the carried map's, promised only not to
/// exceed `Φ` (a candidate that would is refused, [`HnnError::CarriedStepRaises`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PhysicalStep {
    pub before: PhysicalComparison,
    pub step: Option<crate::holon::deposition::CertifiedStep>,
    pub phi_after: Rat,
    /// On a carried map ([`PhysicalReceiving::carried`]), the published step's own readings; `None` on
    /// the exact map or where nothing descends.
    pub carried: Option<CarriedStep>,
}

/// [definition; agent-inferred, October 10; the LibriSpeech record §9, the bounded map's acceptance
/// (Codex's law review f6b39430)] **A carried map's published step**: the ideal candidate's `Φ`, the
/// carried one's and their exact difference `⟨G r_ideal, d⟩ + dᵀ G d / 2` with `d = c f`,
/// `c = r_old − r_new − e` per entry; the deposit clock it advanced to and its precision `k_m`; the
/// entries whose applied coordinate moved; the released residuals `e` (receipts, not state); and the
/// exact update's bits.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CarriedStep {
    pub phi_ideal: Rat,
    pub defect: Rat,
    pub clock: u64,
    pub precision: u32,
    pub stepped: u64,
    pub released: Vec<(usize, Rat)>,
    pub update_bits: u64,
}

/// [definition; agent-inferred, October 10; the bounded map's acceptance, items 1, 4 and 5] **The
/// bounded carrier of a learned map**: the declared lattice `2^(−L)ℤ`, the carried remainders by flat
/// entry, the deposit clock `m` (advanced only by a published nonzero update), the declared output
/// coordinate grain `L_R` and the declared operand bound `X` with `2 L_R X ≤ 2^L` checked exactly. It is
/// the constitution's budgeted carry (`hnn::constitution`, `Carrier::Map`; Lean
/// `HNN/LatticeDeposit.{carry_accounting, release_bounded_since_founding, within_one_unit_since_founding}`)
/// applied to a physical relation's map.
///
/// [definition; Codex's source review, 1761b995] **A call-site obligation.** The carrier keeps the grain and
/// the operand bound, not the reader, metric, units or carrier chart: a consumer reads and steps one map
/// under one declared reader and chart (as `bank_kernel learn` does), and reusing a map under another
/// same-width reader or chart is not claimed until that declaration is bound here.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MapCarrier {
    lattice: Lattice,
    carry: crate::hnn::constitution::Carry,
    clock: u64,
    grain: u64,
    bound: u64,
}

impl MapCarrier {
    /// The declared lattice.
    pub fn lattice(&self) -> Lattice {
        self.lattice
    }

    /// The deposit clock `m`.
    pub fn clock(&self) -> u64 {
        self.clock
    }

    /// The declared output coordinate grain `L_R` and operand bound `X`.
    pub fn declaration(&self) -> (u64, u64) {
        (self.grain, self.bound)
    }

    /// The carried remainder at flat entry `index`.
    pub fn remainder(&self, index: usize) -> Rat {
        self.carry.remainder(index)
    }

    /// The remainders' exact bits (every nonzero remainder's numerator and denominator).
    pub fn remainder_bits(&self) -> u64 {
        self.carry.remainders().map(|(_, r)| r.numer().bits() + r.denom().bits()).sum()
    }

    /// `Σ_(k=1..m) 2^(−k_k)`, the budget the releases since founding spend in units of `u/2`
    /// (`1 − 2^(−p) + (m − 2^p + 1) 2^(−2p−1)`, `p = ⌊log₂ m⌋`; zero at `m = 0`).
    pub fn release_budget(&self) -> Rat {
        let m = self.clock;
        if m == 0 {
            return Rat::zero();
        }
        let p = m.ilog2() as usize;
        let two = |k: usize| Rat::new(num_bigint::BigInt::from(1), num_bigint::BigInt::from(1) << k);
        Rat::one() - two(p) + Rat::from_integer((m - (1u64 << p) + 1).into()) * two(2 * p + 1)
    }
}


/// [definition; agent-inferred, October 10; the departure record, K4's located cause] **The carrier chart a
/// physical receiving relation reads at its pending slot.** Both are read from the same live slot, under its
/// own phases, current and commit check.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PhysicalCarrier {
    /// The receiving ring's anchor at the epoch, rotated by that ring's own lift: the actual Word's carrier
    /// `f_j = P^τ v_j`, and the second join's route through the Word's transpose.
    Anchor,
    /// The slot's joint phase `φ = Σ_g φ_g Π_(h<g) P_h` as `e_φ`, the rational delta basis of the joint ring's
    /// group ring `ℚ[C_(Π P_g)]` (the regular cyclic representation): an exact rational carrier of the joint phase,
    /// equivalent to the complete character family after extending scalars to a cyclotomic splitting field (the
    /// individual characters are not rational).
    JointResidue,
}

/// [definition; agent-inferred, October 10; the departure record §17] **The port's learned physical
/// receiving relation** `W_phys`: the produced reading `ŷ = W f` of the actual producing Word's carrier
/// `f` (`Reference::receiving_carrier`), in the reader's declared units. It is learned only by its own
/// certified step at its actual curvature: with `Δ = (G r) fᵀ`, the alignment is `a = |G r|² |f|²` and
/// the curvature along the unit step `C = |f|⁴ (G r)ᵀ G (G r)`, so `Φ(W − ηΔ) = Φ − η a + η² C / 2`
/// exactly, and `η C ≤ a` (`CertifiedStep::certify`) decreases `Φ` on its sample. It moves no field
/// material: the anchor seed into the field is a separate join.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PhysicalReceiving {
    map: Vec<Vec<Rat>>,
    carrier: Option<MapCarrier>,
}

impl PhysicalReceiving {
    /// The relation at rest: `W = 0`, a reading of `rows` from a carrier of `columns`.
    pub fn at_rest(rows: usize, columns: usize) -> Self {
        Self { map: vec![vec![Rat::zero(); columns]; rows], carrier: None }
    }

    /// [definition; agent-inferred, October 10; the bounded map's acceptance, item 1] **The relation at
    /// rest on a bounded carrier**: `W = 0` on `2^(−L)ℤ`, every remainder zero and the clock `m = 0`,
    /// with `L` the lattice rule's at the declared output coordinate grain `L_R` and operand bound `X`
    /// (`hnn::field::lattice_exponent`), and `2 L_R X ≤ 2^L` checked in exact arithmetic (the rule's
    /// helper saturates, so its return alone is not the certificate). Refused at a zero grain or bound
    /// or where the check fails.
    pub fn carried(rows: usize, columns: usize, grain: u64, bound: u64) -> Result<Self, HnnError> {
        if grain == 0 || bound == 0 {
            return Err(HnnError::Unadmitted { reason: "a carried map declares a positive output grain and operand bound" });
        }
        let exponent = crate::hnn::field::lattice_exponent(u128::from(grain), u128::from(bound));
        let reach = num_bigint::BigInt::from(2) * grain * bound;
        if reach > (num_bigint::BigInt::from(1) << exponent as usize) {
            return Err(HnnError::Unadmitted { reason: "the rule's lattice certifies 2 L_R X ≤ 2^L" });
        }
        Ok(Self {
            map: vec![vec![Rat::zero(); columns]; rows],
            carrier: Some(MapCarrier {
                lattice: Lattice::new(exponent),
                carry: Default::default(),
                clock: 0,
                grain,
                bound,
            }),
        })
    }

    /// A carried map seeded at a declared state, for the law's own tests.
    #[cfg(test)]
    pub(crate) fn seeded(map: Vec<Vec<Rat>>, lattice: Lattice, remainders: &[(usize, Rat)], clock: u64) -> Self {
        let columns = map.first().map_or(0, Vec::len);
        let mut carry = crate::hnn::constitution::Carry::default();
        let mut at = crate::hnn::constitution::BudgetedCarry::new(lattice, clock.max(1));
        let mut flat = vec![Rat::zero(); map.len() * columns];
        for (index, remainder) in remainders {
            // A remainder alone on the coarse cell carries to itself (`quot_eq_zero_of_bounds`).
            let mut update = vec![Rat::zero(); flat.len()];
            update[*index] = remainder.clone();
            carry.deposit_all(&mut at, crate::hnn::constitution::Carrier::Map, &mut flat, &update);
        }
        Self { map, carrier: Some(MapCarrier { lattice, carry, clock, grain: 1, bound: 1 }) }
    }

    /// The bounded carrier, where the map is carried ([`Self::carried`]).
    pub fn carrier(&self) -> Option<&MapCarrier> {
        self.carrier.as_ref()
    }

    /// The map's exact bits (every entry's numerator and denominator).
    pub fn map_bits(&self) -> u64 {
        self.map.iter().flatten().map(|x| x.numer().bits() + x.denom().bits()).sum()
    }

    /// [definition; the bounded map's acceptance, item 4] **The prediction's enclosure against the
    /// accumulated updates** at carrier `f`, on a carried map: the formal sum `A_m` of the exact updates
    /// that reached the map differs from `W_L` per entry by `r_m + E_m` with `E_m ∈ [−u/2, u/2]`, so the
    /// prediction difference `(A_m − W_L) f` has centre `r f` per row and radius
    /// `(u/2) Σ_(k=1..m) 2^(−k_k) Σ_j |f_j|`, with exact endpoints. No released residual or shadow map is
    /// kept to make it exact. `None` on the exact map; refused for a carrier that is not the map's width
    /// (Codex's source review, 1761b995: the flat index is the map's own column count).
    pub fn enclosure(&self, carrier: &[Rat]) -> Result<Option<(Vec<Rat>, Rat)>, HnnError> {
        let Some(carried) = self.carrier.as_ref() else {
            return Ok(None);
        };
        let columns = self.map.first().map_or(0, Vec::len);
        if carrier.len() != columns {
            return Err(HnnError::Shape { what: "a carrier read by the carried map's enclosure", expected: columns, found: carrier.len() });
        }
        let released = carried.lattice.unit() / integer(2) * carried.release_budget();
        Self::enclose_carried_coefficients(self.map.len(), columns, carrier, &released,
            |index| carried.remainder(index)).map(Some)
    }

    /// The common numerical read of a map's retained remainder and a declared per-entry
    /// release bound. The caller binds the map, carrier, clock and units; this helper
    /// issues no source or publication authority. Shared by this physical relation and
    /// the native receiving Map's interval consumer.
    pub(crate) fn enclose_carried_coefficients(
        rows: usize,
        columns: usize,
        carrier: &[Rat],
        released: &Rat,
        remainder: impl Fn(usize) -> Rat,
    ) -> Result<(Vec<Rat>, Rat), HnnError> {
        rows.checked_mul(columns).ok_or(HnnError::CountOverflow)?;
        if carrier.len() != columns {
            return Err(HnnError::Shape {
                what: "a carrier read by a map's coefficient enclosure",
                expected: columns,
                found: carrier.len(),
            });
        }
        if released.is_negative() {
            return Err(HnnError::Unadmitted { reason: "a map's released coefficient radius is nonnegative" });
        }
        let centre = (0..rows)
            .map(|i| (0..columns).map(|j| remainder(i * columns + j) * &carrier[j]).sum())
            .collect();
        let norm: Rat = carrier.iter().map(Signed::abs).sum();
        Ok((centre, released * norm))
    }

    /// The learned map's rows.
    pub fn map(&self) -> &[Vec<Rat>] {
        &self.map
    }

    /// **The produced reading** `ŷ = W f`.
    pub fn predict(&self, carrier: &[Rat]) -> Result<Vec<Rat>, HnnError> {
        if self.map.first().is_some_and(|row| row.len() != carrier.len()) {
            return Err(HnnError::Shape { what: "a carrier read by the learned relation", expected: self.map[0].len(), found: carrier.len() });
        }
        Ok(self.map.iter().map(|row| dot(row, carrier)).collect())
    }

    /// **Compare** the produced reading of `carrier` with the observed reading `observed`.
    pub fn compare(&self, reader: &ModalReader, carrier: &[Rat], observed: &[Rat]) -> Result<PhysicalComparison, HnnError> {
        let produced = self.predict(carrier)?;
        if produced.len() != observed.len() || observed.len() != reader.width() {
            return Err(HnnError::Shape { what: "a produced and an observed reading of one reader", expected: reader.width(), found: observed.len() });
        }
        let residual: Vec<Rat> = produced.iter().zip(observed).map(|(p, o)| p - o).collect();
        let gradient = reader.metric(&residual)?;
        let phi = dot(&residual, &gradient) / integer(2);
        Ok(PhysicalComparison { residual, phi, gradient })
    }

    /// **One certified step on one sample**: atomic; `None` in the step when nothing descends (`a = 0`).
    /// Crate-private: the carrier must be the producing read held by its pending ratio, so a step is taken
    /// only through `Reference::step_physical_receiving`, never on a free vector.
    pub(crate) fn step(&mut self, reader: &ModalReader, carrier: &[Rat], observed: &[Rat]) -> Result<PhysicalStep, HnnError> {
        let before = self.compare(reader, carrier, observed)?;
        let f2 = dot(carrier, carrier);
        let g2 = dot(&before.gradient, &before.gradient);
        let alignment = &g2 * &f2;
        let curvature = &f2 * &f2 * dot(&before.gradient, &reader.metric(&before.gradient)?);
        let step = crate::holon::deposition::CertifiedStep::certify(&alignment, &curvature, &Rat::zero())?;
        let Some(certified) = step.clone() else {
            // Nothing descends: map, remainders and clock are unchanged.
            let phi_after = before.phi.clone();
            return Ok(PhysicalStep { before, step, phi_after, carried: None });
        };
        let columns = carrier.len();
        let update: Vec<Rat> = (0..self.map.len() * columns)
            .map(|k| -(&certified.step * &before.gradient[k / columns] * &carrier[k % columns]))
            .collect();
        let mut ideal = self.map.clone();
        for (k, delta) in update.iter().enumerate() {
            ideal[k / columns][k % columns] += delta;
        }
        let ideal = Self { map: ideal, carrier: None };
        let ideal_reading = ideal.compare(reader, carrier, observed)?;
        if ideal_reading.phi > &before.phi - &certified.step * &alignment / integer(2) {
            return Err(HnnError::Unadmitted { reason: "the ideal step's certificate Φ_ideal ≤ Φ − η a / 2" });
        }
        let Some(bounded) = self.carrier.as_ref() else {
            let phi_after = ideal_reading.phi;
            self.map = ideal.map;
            return Ok(PhysicalStep { before, step, phi_after, carried: None });
        };
        // [the bounded map's acceptance, items 2 and 3] One atomic candidate, staged on a clone.
        let clock = bounded.clock.checked_add(1).ok_or(HnnError::Unadmitted { reason: "a deposit clock within u64" })?;
        let mut carry = bounded.carry.clone();
        let mut at = crate::hnn::constitution::BudgetedCarry::new(bounded.lattice, clock);
        let old: Vec<Rat> = self.map.iter().flatten().cloned().collect();
        let mut new = old.clone();
        carry.deposit_all(&mut at, crate::hnn::constitution::Carrier::Map, &mut new, &update);
        let released: std::collections::BTreeMap<usize, Rat> = at
            .released()
            .into_iter()
            .filter(|(c, _, _)| *c == crate::hnn::constitution::Carrier::Map)
            .map(|(_, k, e)| (k, e))
            .collect();
        let half = bounded.lattice.unit() / integer(2);
        let mut shift = vec![Rat::zero(); self.map.len()];
        for k in 0..old.len() {
            let (r_old, r_new) = (bounded.carry.remainder(k), carry.remainder(k));
            let e = released.get(&k).cloned().unwrap_or_else(Rat::zero);
            let accounted = &new[k] - &old[k] + &r_new - &r_old + &e == update[k];
            let bounded_entry = bounded.lattice.contains(&new[k]) && -&half <= r_new && r_new < half;
            if !accounted || !bounded_entry {
                return Err(HnnError::Unadmitted { reason: "the carry's per-entry accounting W′ − W + r′ − r + e = Δ, on the lattice, r′ in [−u/2, u/2)" });
            }
            // c = r_old − r_new − e, and d = c f row by row.
            shift[k / columns] += (r_old - r_new - e) * &carrier[k % columns];
        }
        let mut candidate = self.map.clone();
        for (k, value) in new.iter().enumerate() {
            candidate[k / columns][k % columns] = value.clone();
        }
        let carried_map = Self { map: candidate, carrier: None };
        let phi_carried = carried_map.compare(reader, carrier, observed)?.phi;
        let defect = &phi_carried - &ideal_reading.phi;
        let expected = dot(&ideal_reading.gradient, &shift) + dot(&shift, &reader.metric(&shift)?) / integer(2);
        if defect != expected {
            return Err(HnnError::Unadmitted { reason: "the carried step's defect ⟨G r_ideal, d⟩ + dᵀ G d / 2" });
        }
        if phi_carried > before.phi {
            return Err(HnnError::CarriedStepRaises { before: before.phi.clone(), ideal: ideal_reading.phi, carried: phi_carried });
        }
        let reading = CarriedStep {
            phi_ideal: ideal_reading.phi,
            defect,
            clock: if at.moved() { clock } else { bounded.clock },
            precision: at.precision(),
            stepped: at.stepped(),
            released: released.into_iter().collect(),
            update_bits: update.iter().map(|x| x.numer().bits() + x.denom().bits()).sum(),
        };
        let bounded = self.carrier.as_mut().expect("checked above");
        bounded.carry = carry;
        bounded.clock = reading.clock;
        self.map = carried_map.map;
        Ok(PhysicalStep { before, step, phi_after: phi_carried, carried: Some(reading) })
    }

}
