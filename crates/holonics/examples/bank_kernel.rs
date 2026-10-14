//! Run with
//! `cargo run --release -p holonics --example bank_kernel -- identity <in.wav> [threads]` or
//! `cargo run --release -p holonics --example bank_kernel -- receive <in.s16le> <rate> <extent> [threads]`, or
//! `cargo run --release -p holonics --example bank_kernel -- cost <in.s16le> <slots>` (the ring columns record §5j).
//!
//! **The bank on the integer lattice kernel** (the
//! [LibriSpeech programme record](../../../research/records/2026-10-10_LIBRISPEECH_IS_THE_PAIRED_ACOUSTIC_PROGRAMME_AND_ITS_INGESTION_CONTRACT.md)
//! §3, M1). The bank record's 24 declared rings (`t_b = (1/50)(6/5)^b`, `a = t/32`, `C = I`, `D = 0`,
//! `K = 4(a² + t²)`, `Y = 1/(4a)`, `h = 1`) on the lattice `2^(−32)`, driven at every native sample by
//! the amplitude `s·2^(−15)`.
//! - `identity`: each ring runs the rational lattice port (`WavePort::on_lattice`) and the integer kernel
//!   (`ScalarLatticeKernel::step`) side by side; the two whole steps are equal field for field at every
//!   tick, on one clock, and the port's every balance closes.
//! - `receive`: the kernel's whole step at every native sample of raw signed 16-bit little-endian mono PCM
//!   (the exterior decode's output, checked against the manifest's extent), every balance closing; then the
//!   bare kernel over the same samples for its cost per tick.
//!
//! Both print one line per ring with its own span. Nothing is learned here.

use std::time::Instant;

#[path = "d1/mod.rs"]
mod d1;

use holonics::hnn::constitution::Lattice;
use holonics::hnn::ring::{RegionReceiver, ResonatorMaterial, ResonatorOperands, ScalarLatticeKernel};
use holonics::hnn::wave::{MatchedWave, WavePort};
use holonics::ratio::linear::ExactRatMatrix;
use holonics::ratio::{Rat, integer, rat};
use num_bigint::BigInt;

const RINGS: u32 = 24;
const QUALITY: i64 = 32;
const STATE_LATTICE: u32 = 32;
const PCM: u32 = 15;
const CHUNK: usize = 8000;
/// The receiving region of N1′: 160 native samples, ten milliseconds at 16000 per second.
const REGION: usize = 160;
/// The Horner identity `p(A) B = K_R a` is checked on the first region and every 64th after it; the endpoint
/// identity `x_end − A^R x_start − e_R = K_R a` on every region.
const HORNER_STRIDE: usize = 64;
/// N2's grain: the relative transport's turn octant.
const OCTANTS: usize = 8;
/// N2's declared frame family: the coprime pairs of periods up to 9 (the family the tone's location used), of which
/// the frames holding 8 classes are read.
const KEY_FRAME_BOUND: u64 = 9;
/// N2's held prefix: opening keys are inferred from a held span's first 16 transitions (160 ms), and the frozen
/// transport's regeneration is compared with the unseen rest.
const HELD_PREFIX: usize = 16;

fn declared_ring(t: &Rat) -> ResonatorOperands {
    let a = t / integer(QUALITY);
    let stiffness = integer(4) * (&a * &a + t * t);
    let identity = ExactRatMatrix::identity(2).unwrap();
    let material = ResonatorMaterial::new(identity.clone(), identity.scaled(&stiffness), ExactRatMatrix::zero(2, 2).unwrap(), None).unwrap();
    ResonatorOperands::at_cut(0, &material, &(integer(1) / (integer(4) * &a)), &integer(1), None).unwrap()
}

fn ladder(b: u32) -> Rat {
    rat(1, 50) * Rat::new(BigInt::from(6).pow(b), BigInt::from(5).pow(b))
}

/// The exterior codec: a RIFF/WAVE file of 16-bit mono PCM, its rate and its samples.
#[allow(clippy::disallowed_methods, reason = "the exterior boundary reads the recording here (crates/holonics/clippy.toml, guard 7)")]
fn read_wav(path: &str) -> (u32, Vec<i16>) {
    let bytes = std::fs::read(path).expect("the recording reads");
    assert!(&bytes[0..4] == b"RIFF" && &bytes[8..12] == b"WAVE", "a RIFF/WAVE file");
    let (mut rate, mut samples) = (None, None);
    let mut at = 12;
    while at + 8 <= bytes.len() {
        let id = &bytes[at..at + 4];
        let size = u32::from_le_bytes(bytes[at + 4..at + 8].try_into().unwrap()) as usize;
        let body = &bytes[at + 8..(at + 8 + size).min(bytes.len())];
        if id == b"fmt " {
            assert_eq!(u16::from_le_bytes([body[0], body[1]]), 1, "PCM");
            assert_eq!(u16::from_le_bytes([body[2], body[3]]), 1, "mono");
            assert_eq!(u16::from_le_bytes([body[14], body[15]]), 16, "16-bit");
            rate = Some(u32::from_le_bytes(body[4..8].try_into().unwrap()));
        } else if id == b"data" {
            samples = Some(body.chunks_exact(2).map(|c| i16::from_le_bytes([c[0], c[1]])).collect());
        }
        at += 8 + size + (size & 1);
    }
    (rate.expect("a fmt chunk"), samples.expect("a data chunk"))
}

/// The exterior codec: raw signed 16-bit little-endian mono PCM.
#[allow(clippy::disallowed_methods, reason = "the exterior boundary reads the decoded utterance here (crates/holonics/clippy.toml, guard 7)")]
fn read_raw(path: &str) -> Vec<i16> {
    let bytes = std::fs::read(path).expect("the decoded PCM reads");
    assert!(bytes.len() % 2 == 0, "whole 16-bit samples");
    bytes.chunks_exact(2).map(|c| i16::from_le_bytes([c[0], c[1]])).collect()
}

/// The identity pass of ring `b`: the rational lattice port and the kernel's whole step at every tick,
/// equal field for field, with the port's own balance closing. Returns the ring's line with its own span.
fn identity_pass(b: u32, samples: &[i16]) -> String {
    let started = Instant::now();
    let lattice = Lattice::new(STATE_LATTICE);
    let pcm = Rat::new(BigInt::from(1), BigInt::from(1) << PCM as usize);
    let operands = declared_ring(&ladder(b));
    let kernel = ScalarLatticeKernel::of(&operands, lattice).unwrap();
    let mut state = kernel.at_rest();
    let mut port = WavePort::on_lattice(operands.clone(), 0, lattice).unwrap();
    let shift = STATE_LATTICE - PCM;
    let mut at = 0;
    while at < samples.len() {
        let end = (at + CHUNK).min(samples.len());
        let wave = MatchedWave::new(
            operands.admittance().clone(),
            operands.hop().clone(),
            samples[at..end].iter().map(|&s| Rat::from_integer(BigInt::from(s)) * &pcm).collect(),
        )
        .unwrap();
        for received in port.receive(&wave).unwrap() {
            let tick = received.expect("every tick admitted");
            assert!(tick.closes(), "ring {b}: the port's balance closes at tick {}", tick.tick);
            assert_eq!(state.tick(), tick.tick, "ring {b}: one clock");
            let step = kernel.step(&mut state, &[i128::from(samples[tick.tick]) << shift, 0]).unwrap();
            assert_eq!(step, tick.step, "ring {b}: the kernel's whole step is the port's at tick {}", tick.tick);
        }
        at = end;
    }
    format!("§identity ring {b}: {} ticks, every step equal field for field; ring span {} ns", samples.len(), started.elapsed().as_nanos())
}

/// The receive pass of ring `b` over the whole utterance: the kernel's whole step at every native sample,
/// its balance closing, with the port's terms (output, emission, boundary work) from the same integers; then
/// the bare kernel over the same samples for its cost. Returns the ring's line.
fn receive_pass(b: u32, samples: &[i16]) -> String {
    let lattice = Lattice::new(STATE_LATTICE);
    let operands = declared_ring(&ladder(b));
    let kernel = ScalarLatticeKernel::of(&operands, lattice).unwrap();
    let shift = STATE_LATTICE - PCM;
    let quarter = operands.hop() * operands.admittance() / integer(4);
    let receipt_started = Instant::now();
    let mut state = kernel.at_rest();
    let mut emission_peak = Rat::from(BigInt::from(0));
    for &s in samples {
        let step = kernel.step(&mut state, &[i128::from(s) << shift, 0]).unwrap();
        let incident_energy = &quarter * (&step.drive[0] * &step.drive[0]);
        let reflected_energy = &quarter * step.output.iter().map(|x| x * x).fold(Rat::from(BigInt::from(0)), |a, x| a + x);
        let boundary = &incident_energy - &reflected_energy;
        assert!(
            step.closes() && step.pump == Rat::from(BigInt::from(0)) && step.integration == Rat::from(BigInt::from(0)),
            "ring {b}: the balance closes at tick {}",
            state.tick() - 1
        );
        assert_eq!(&step.after - &step.before, &boundary - &step.dissipation + &step.chart + &step.split, "ring {b}: the port's balance");
        let emission = &step.output[0] - &step.drive[0];
        if emission.clone() * emission.clone() > emission_peak.clone() * emission_peak.clone() {
            emission_peak = emission;
        }
    }
    let receipt_ns = receipt_started.elapsed().as_nanos();
    let bare_started = Instant::now();
    let mut bare = kernel.at_rest();
    for &s in samples {
        kernel.tick(&mut bare, &[i128::from(s) << shift, 0]).unwrap();
    }
    let bare_ns = bare_started.elapsed().as_nanos();
    assert_eq!(bare, state, "ring {b}: the bare kernel reaches the receipt's state");
    let ticks = samples.len() as u128;
    let ceiling = |ns: u128| ns.div_ceil(ticks);
    let widest = |v: &[i128]| 128 - v.iter().map(|x| x.unsigned_abs()).max().unwrap_or(0).leading_zeros();
    format!(
        "§receive ring {b}: {ticks} ticks, every balance closed; receipt {receipt_ns} ns ({} ns per tick, ceiling); bare kernel {bare_ns} ns ({} ns per tick, ceiling); emission peak {}; final |U| {} bits, |W| {} bits on 2^(−{STATE_LATTICE})",
        ceiling(receipt_ns),
        ceiling(bare_ns),
        emission_peak,
        widest(state.displacement()),
        widest(state.velocity())
    )
}

/// The regions pass of ring `b` (the LibriSpeech record §5, N1′): the utterance cut into receiving regions of
/// `REGION` native samples (the final partial region at its own extent), each read by the region receiver with its
/// three consumer equations, then the relative transport of each region against the previous one's free
/// evolution. The same is read on the sign-flipped utterance, whose corrected moments must be exactly negated
/// and whose transports must be identical. Returns the ring's line: the class histogram, the near-zero-turn count,
/// the extremes of the boost exponent, and the cost.
fn regions_pass(b: u32, samples: &[i16]) -> String {
    let started = Instant::now();
    let lattice = Lattice::new(STATE_LATTICE);
    let kernel = ScalarLatticeKernel::of(&declared_ring(&ladder(b)), lattice).unwrap();
    let shift = STATE_LATTICE - PCM;
    let read = |sign: i128| {
        let mut receiver = RegionReceiver::of(&kernel, 0).unwrap().with_horner_stride(HORNER_STRIDE).unwrap();
        let mut state = kernel.at_rest();
        let drive: Vec<i128> = samples.iter().map(|&s| sign * (i128::from(s) << shift)).collect();
        let readings: Vec<_> = drive.chunks(REGION).map(|region| receiver.read(&mut state, region).unwrap()).collect();
        let transports: Vec<_> = readings.windows(2).map(|w| receiver.relative(&w[0], &w[1]).unwrap()).collect();
        (readings, transports, receiver.costs())
    };
    let forward_started = Instant::now();
    let (readings, transports, costs) = read(1);
    let forward_ns = forward_started.elapsed().as_nanos();
    let (flipped, flipped_transports, _) = read(-1);
    let check_started = Instant::now();
    for (r, f) in readings.iter().zip(&flipped) {
        assert_eq!(r.moment.iter().map(|x| -x).collect::<Vec<_>>(), f.moment, "ring {b}: the corrected moment is linear in the drive at region {}", r.origin);
    }
    let raw_differ = readings.iter().zip(&flipped).filter(|(r, f)| r.raw.iter().map(|x| -x).collect::<Vec<_>>() != f.raw).count();
    let mut classes: std::collections::BTreeMap<String, u64> = std::collections::BTreeMap::new();
    let (mut near_zero, mut boosts) = (0u64, (i64::MAX, i64::MIN));
    for (t, f) in transports.iter().zip(&flipped_transports) {
        assert_eq!((t.kind, t.quadrant, t.nearer_axis, t.boost), (f.kind, f.quadrant, f.nearer_axis, f.boost), "ring {b}: the face is gain-invariant");
        let label = format!("{}/q{}/{}", t.kind.label(), t.quadrant.map_or("-".into(), |q| q.to_string()), t.nearer_axis.map_or("-", |x| if x { "a" } else { "d" }));
        *classes.entry(label).or_default() += 1;
        if matches!(t.quadrant, Some(0) | Some(3)) && t.nearer_axis == Some(true) {
            near_zero += 1;
        }
        if let Some(e) = t.boost {
            boosts = (boosts.0.min(e), boosts.1.max(e));
        }
    }
    let bits = readings.iter().flat_map(|r| r.moment.iter().chain(&r.residual)).map(|x| x.denom().bits()).max().unwrap_or(0);
    let check_ns = check_started.elapsed().as_nanos();
    format!(
        "§regions ring {b}: {} regions, {} transports; |turn| < quarter of a half-turn at {near_zero} of {}; boost exponent in [{}, {}]; classes {classes:?}; sign flip: moments exactly negated, transports identical, raw lattice differences at {raw_differ} regions; largest denominator {bits} bits; costs (forward read, ns) {costs:?}; forward read {forward_ns} ns, sign-flip comparison {check_ns} ns; ring span {} ns",
        readings.len(),
        transports.len(),
        transports.len(),
        boosts.0,
        boosts.1,
        started.elapsed().as_nanos()
    )
}

/// One utterance's octant passage on one ring (the LibriSpeech record, N2): each region transition read as its
/// relative transport's turn octant (8 classes, fixed across utterances: `2 × quadrant + [farther from the H axis]`),
/// or a typed break where no octant exists (rest, start, stop, or the diagonal). Breaks stay on the clock: every
/// transition is kept with its native sample origin.
#[derive(Clone, Debug)]
enum Octant {
    Class(usize),
    Break(&'static str),
}

fn octant_passage(b: u32, samples: &[i16]) -> (Vec<(usize, Octant)>, u128) {
    let started = Instant::now();
    let kernel = ScalarLatticeKernel::of(&declared_ring(&ladder(b)), Lattice::new(STATE_LATTICE)).unwrap();
    let shift = STATE_LATTICE - PCM;
    let mut receiver = RegionReceiver::of(&kernel, 0).unwrap().with_horner_stride(HORNER_STRIDE).unwrap();
    let mut state = kernel.at_rest();
    let drive: Vec<i128> = samples.iter().map(|&s| i128::from(s) << shift).collect();
    let readings: Vec<_> = drive.chunks(REGION).map(|region| receiver.read(&mut state, region).unwrap()).collect();
    let passage = readings
        .windows(2)
        .map(|w| {
            let t = receiver.relative(&w[0], &w[1]).unwrap();
            let octant = match (t.quadrant, t.nearer_axis) {
                (Some(q), Some(near)) => Octant::Class(2 * q as usize + usize::from(!near)),
                (Some(_), None) => Octant::Break("diagonal"),
                _ => Octant::Break(t.kind.label()),
            };
            (w[1].origin, octant)
        })
        .collect();
    (passage, started.elapsed().as_nanos())
}

/// The maximal runs of classes of a passage, with their first transition's sample origin.
fn spans(passage: &[(usize, Octant)]) -> Vec<(usize, Vec<usize>)> {
    let mut out = Vec::new();
    let mut current: Option<(usize, Vec<usize>)> = None;
    for (origin, octant) in passage {
        match octant {
            Octant::Class(c) => current.get_or_insert_with(|| (*origin, Vec::new())).1.push(*c),
            Octant::Break(_) => out.extend(current.take()),
        }
    }
    out.extend(current);
    out
}

/// The keys pass of ring `b` (the LibriSpeech record, N2; Codex's review): on every declared frame holding 8
/// classes, the training spans of all training utterances are located as ONE read set
/// (`TransportLocation::locate`: one set of advances and labels, each span opening its own key fibre). The located
/// transport, where its fibre is one gauge class, is frozen; the held utterances' spans are then read by its key
/// fibres alone, with no location on held material: whole-span compatibility (`keys`), and the stronger prefix read
/// (opening keys from the first `HELD_PREFIX` transitions, then `regenerate` compared with the unseen rest). Closure is
/// read as an observed return of the lift in an actual training span (`lifts` at the cycle's length), not from the model.
fn keys_pass(b: u32, training: &[(String, Vec<i16>)], held: &[(String, Vec<i16>)]) -> String {
    use holonics::compression::keys::frames::FrameFamily;
    use holonics::compression::keys::transport::{TransportFibre, TransportLocation};
    let started = Instant::now();
    let train: Vec<_> = training.iter().map(|(id, s)| (id, octant_passage(b, s))).collect();
    let hold: Vec<_> = held.iter().map(|(id, s)| (id, octant_passage(b, s))).collect();
    let breaks = |passages: &[(&String, (Vec<(usize, Octant)>, u128))]| {
        let mut counts: std::collections::BTreeMap<&'static str, u64> = std::collections::BTreeMap::new();
        for (_, (p, _)) in passages {
            for (_, o) in p {
                if let Octant::Break(kind) = o {
                    *counts.entry(kind).or_default() += 1;
                }
            }
        }
        counts
    };
    let train_spans: Vec<Vec<usize>> = train.iter().flat_map(|(_, (p, _))| spans(p).into_iter().map(|(_, s)| s)).collect();
    let held_spans: Vec<(String, usize, Vec<usize>)> =
        hold.iter().flat_map(|(id, (p, _))| spans(p).into_iter().map(move |(o, s)| ((*id).clone(), o, s))).collect();
    let transitions = |passages: &[(&String, (Vec<(usize, Octant)>, u128))]| passages.iter().map(|(_, (p, _))| p.len()).sum::<usize>();
    let face_ns: u128 = train.iter().chain(&hold).map(|(_, (_, ns))| ns).sum();
    let family = FrameFamily::pairs(KEY_FRAME_BOUND).unwrap();
    let mut frames_out = Vec::new();
    for helix in family.frames().iter().filter(|h| h.cells() >= OCTANTS as u64) {
        let located_started = Instant::now();
        let location = TransportLocation::locate(helix.clone(), OCTANTS, &train_spans).unwrap();
        let curve = location.curve();
        let carried = curve.iter().take_while(|c| c.survivors > 0).count();
        let observations: usize = train_spans.iter().map(Vec::len).sum();
        let located_ns = located_started.elapsed().as_nanos();
        let reading = match location.fibre() {
            TransportFibre::Empty => format!("empty (survivors until observation {carried} of {observations})"),
            TransportFibre::Plural { classes } => format!("plural ({classes} gauge classes)"),
            TransportFibre::One(transport) => {
                // Closure observed in an actual training span: a cycle of n moves needs n + 1 observed cells; the returning
                // observation is the span's own class at n, equal to its opening class; the absolute lift returns to the
                // same phase modulo D with its whole carry equal to the located cycle's winding (the located model's clock,
                // not an acoustic winding).
                let modulus = transport.helix().period();
                let mut observed = 0usize;
                for span in &train_spans {
                    for key in transport.keys(span) {
                        if let (Some(cycle), Ok(lifts)) = (transport.cycle(key), transport.lifts(key, span)) {
                            let n = cycle.length as usize;
                            if span.len() > n
                                && span[n] == span[0]
                                && lifts[n] % modulus == lifts[0] % modulus
                                && lifts[n].checked_sub(lifts[0]).map(|carry| carry / modulus) == Some(cycle.winding)
                            {
                                observed += 1;
                            }
                        }
                    }
                }
                let (mut empty, mut unique, mut plural, mut covered) = (0usize, 0usize, 0usize, 0usize);
                let (mut prefix_regenerated, mut prefix_unseen) = (0usize, 0usize);
                for (_, _, span) in &held_spans {
                    match transport.keys(span).len() {
                        0 => empty += 1,
                        1 => {
                            unique += 1;
                            covered += span.len();
                        }
                        _ => {
                            plural += 1;
                            covered += span.len();
                        }
                    }
                    if span.len() > HELD_PREFIX {
                        prefix_unseen += span.len() - HELD_PREFIX;
                        let keys = transport.keys(&span[..HELD_PREFIX]);
                        // The least regenerated run over the opening fibre: every opening key must agree to count.
                        let run = keys
                            .iter()
                            .map(|&key| {
                                transport.regenerate(key, span.len()).map_or(0, |r| {
                                    r[HELD_PREFIX..].iter().zip(&span[HELD_PREFIX..]).take_while(|(a, b)| a == b).count()
                                })
                            })
                            .min()
                            .unwrap_or(0);
                        prefix_regenerated += run;
                    }
                }
                format!(
                    "one: advances {:?}; training closures observed {observed}; held spans {} (whole-span keys: empty {empty}, unique {unique}, plural {plural}; covered {covered} of {} classed transitions); prefix-{HELD_PREFIX} read: {prefix_regenerated} of {prefix_unseen} unseen transitions regenerated before the first disagreement",
                    transport.advances(),
                    held_spans.len(),
                    held_spans.iter().map(|(_, _, s)| s.len()).sum::<usize>()
                )
            }
        };
        frames_out.push(format!("{:?} {reading}; location {located_ns} ns", helix.periods()));
    }
    format!(
        "§keys ring {b}: training {} transitions, {} spans (longest {}), breaks {:?}; held {} transitions, {} spans, breaks {:?}; face {face_ns} ns; frames: {}; ring span {} ns",
        transitions(&train),
        train_spans.len(),
        train_spans.iter().map(Vec::len).max().unwrap_or(0),
        breaks(&train),
        transitions(&hold),
        held_spans.len(),
        breaks(&hold),
        frames_out.join(" | "),
        started.elapsed().as_nanos()
    )
}

/// **The eventual-periodicity witness of a passage** within modulus `d`: the least `p` and, for it, the least
/// preperiod `s` with `s + p ≤ d` and `span[i] = span[i + p]` for every `s ≤ i < len − p`; `None` when no such pair
/// exists. A located transport on a frame of modulus `D` is a map of `Z/D`, so every passage it carries from a key
/// has such a witness within `D` (pigeonhole): its absence certifies the frame reads empty (the N2 obstruction).
fn periodicity_witness(span: &[usize], d: usize) -> Option<(usize, usize)> {
    for p in 1..=d.min(span.len()) {
        // The last disagreement at period p fixes the least preperiod.
        let last = (0..span.len().saturating_sub(p)).rev().find(|&i| span[i] != span[i + p]);
        let s = last.map_or(0, |i| i + 1);
        if s + p <= d {
            return Some((s, p));
        }
    }
    None
}

/// The periodicity pass of ring `b` (N2's structural certificate, no location): every span of every passage, its
/// witness within the family's largest modulus, and whether the certificate decides it empty on every frame.
fn periodicity_pass(b: u32, training: &[(String, Vec<i16>)], held: &[(String, Vec<i16>)]) -> String {
    use holonics::compression::keys::frames::FrameFamily;
    let started = Instant::now();
    let largest = FrameFamily::pairs(KEY_FRAME_BOUND)
        .unwrap()
        .frames()
        .iter()
        .filter(|h| h.cells() >= OCTANTS as u64)
        .map(|h| h.period() as usize)
        .max()
        .unwrap();
    let mut lines = Vec::new();
    for (role, set) in [("training", training), ("held", held)] {
        for (id, samples) in set {
            let (passage, _) = octant_passage(b, samples);
            for (origin, span) in spans(&passage) {
                let witness = periodicity_witness(&span, largest);
                let decided = span.len() > largest && witness.is_none();
                lines.push(format!(
                    "{role} {id} span at sample {origin}, {} transitions: witness {witness:?}{}",
                    span.len(),
                    if decided { " — empty on every frame (certified)" } else { "" }
                ));
            }
        }
    }
    format!("§periodicity ring {b} (largest modulus {largest}): {}; ring span {} ns", lines.join("; "), started.elapsed().as_nanos())
}

/// The calibration pass of ring `b` (N3's first step, Codex's contract): the training utterances' octant spans, as
/// one read set, located within a declared work ceiling (`TransportLocation::locate_bounded`) on each frame whose
/// receiving period is the 8 octants (the residual codec's supported shape), in the fixed order `[3, 8]`, `[5, 8]`,
/// `[7, 8]`, `[9, 8]`. A frame founds a chart only on a complete location whose fibre is one gauge class with all 8
/// labels and advances; every other outcome is reported as it is (empty, plural, open, or unresolved with its work).
fn calibration_pass(b: u32, training: &[(String, Vec<i16>)], ceiling: u64) -> String {
    use holonics::compression::keys::transport::{BoundedLocation, CarryHelix, TransportFibre, TransportLocation};
    let started = Instant::now();
    let spans: Vec<Vec<usize>> = training
        .iter()
        .flat_map(|(_, s)| spans(&octant_passage(b, s).0).into_iter().map(|(_, span)| span))
        .collect();
    let face_ns = started.elapsed().as_nanos();
    let mut out = Vec::new();
    for periods in [[3u64, 8], [5, 8], [7, 8], [9, 8]] {
        let helix = CarryHelix::new(periods.to_vec()).unwrap();
        let frame_started = Instant::now();
        let reading = match TransportLocation::locate_bounded(helix, OCTANTS, &spans, ceiling).unwrap() {
            BoundedLocation::Complete { location, work } => {
                let kind = match location.fibre() {
                    TransportFibre::Empty => {
                        let carried = location.curve().iter().take_while(|c| c.survivors > 0).count();
                        format!("complete empty (first empty observation {carried})")
                    }
                    TransportFibre::Plural { classes } => format!("complete plural ({classes} gauge classes)"),
                    TransportFibre::One(transport) => {
                        let labels = transport.labels().iter().filter(|l| l.is_some()).count();
                        format!("complete ONE: advances {:?}, {labels} of {OCTANTS} labels", transport.advances())
                    }
                };
                format!("{kind}; work charged {}, candidates {}, popped {}", work.charged, work.candidates, work.popped)
            }
            BoundedLocation::Unresolved { work, witnesses, .. } => format!(
                "UNRESOLVED at ceiling {}: charged {}, candidates {}, popped {}, frontier {} (peak {}), witnesses {}",
                work.ceiling, work.charged, work.candidates, work.popped, work.remaining_frontier, work.peak_frontier, witnesses.len()
            ),
        };
        out.push(format!("{periods:?} {reading}; {} ns", frame_started.elapsed().as_nanos()));
    }
    format!(
        "§calibration ring {b}: {} training spans ({} observations); face {face_ns} ns; {}; ring span {} ns",
        spans.len(),
        spans.iter().map(Vec::len).sum::<usize>(),
        out.join(" | "),
        started.elapsed().as_nanos()
    )
}

/// **N4's intermediate check on real speech** (the LibriSpeech record §9; Codex's contract, adopted): a
/// field of two rings of period 2 joined by one contact, its source ring carrying the declared ring `b` as
/// its resonator (`C = I`, `K = 4(a² + t²) I`, `D = 0` on the ring's realified width 4, so each coordinate
/// is the declared ring exactly), `Y = 1/(4a)` and `h = 1`; the recording port's state lattice is D1's
/// `2^(−32)`, and the field's own lattices are its rule's. The samples enter only as pressure (`MatchedWave`), at
/// rest and with no `Encoded` and no source moment, through recorded Words chunked at the declared
/// boundaries `chunks` (cycled). Per tick: the joined ring's state, remainders and reflected wave equal
/// the standalone `WavePort`'s on its operands and lattice, and every tick, field and circulation balance
/// closes (acceptance (a), (b)). Per region of `REGION` ticks: the integer kernel on the same operands and
/// lattice reads the region's driven sum, `x_end − A^R x_start = K_R a + e_R` (`RegionReceiver::read`
/// refuses otherwise), and its closing state and remainders equal the joined ring's (c). Then D1 encodes
/// and decodes the stream from the joined ring's operands and lattice alone, and the decoded PCM must be
/// the input's (c). One line per chunk with its elapsed time.
/// N4's joined fixture (the LibriSpeech record §9): two rings of period 2 joined by one contact, the
/// source ring 1 carrying the declared ring `b` as its resonator (`C = I`, `K = 4(a² + t²) I`, `D = 0` on
/// its realified width), `Y = 1/(4a)`, `h = 1`, the receiver on ring 0 at tolerance `1/16`. Returns the
/// field, its constitution and the source ring.
fn joined_field(b: u32) -> (holonics::hnn::Field, holonics::hnn::Constitution, usize) {
    joined_field_within(b, 1 << 24)
}

/// [`joined_field`] with its constitution founded at the declared budget `B_Θ`.
fn joined_field_within(b: u32, budget: u64) -> (holonics::hnn::Field, holonics::hnn::Constitution, usize) {
    use holonics::compression::landmark::context::{BaseMeasure, StopPrior};
    use holonics::geometry::{RatVec3, screw::ScrewGenerator};
    use holonics::hnn::field::{ContactDeclaration, CribDeclaration, ReceiverDeclaration};
    use holonics::hnn::{Constitution, Field, FieldDeclaration, RingDeclaration};
    let t = ladder(b);
    let a = &t / integer(QUALITY);
    let admittance = integer(1) / (integer(4) * &a);
    let stiffness = integer(4) * (&a * &a + &t * &t);
    let ring = |period: u64, lock: Vec<u64>, admittance: Rat| RingDeclaration {
        period,
        screw: ScrewGenerator::new(RatVec3::from_i64(0, 0, 1), RatVec3::zero()),
        placements: (0..period).map(|node| FieldDeclaration::quarter_turn(node, period)).collect(),
        lock,
        reflector: (0..period).map(|p| ((period - p) % period) as usize).collect(),
        admittance,
        initial: 0,
    };
    let field = Field::declare(
        FieldDeclaration {
            rings: vec![ring(2, vec![0], integer(2)), ring(2, vec![0, 1], admittance.clone())],
            contacts: vec![ContactDeclaration { from: 0, to: 1, channel: vec![(0, 0), (1, 1)], admittance: integer(2), exponent: integer(0) }],
            loops: Vec::new(),
            sources: vec![1],
            offsets: Vec::new(),
            alphabet: 2,
            step: integer(1),
            exponent_grain: 1,
            receivers: vec![ReceiverDeclaration {
                ring: 0,
                aperture: 1,
                tolerance: rat(1, 16),
                depth: 2,
                prior: StopPrior::half(),
                mass: 1,
                base: BaseMeasure::Even,
                receiving_prior: 0,
            }],
            crib: CribDeclaration { window: 16, offset: 1 },
            population: 1 << 24,
            lattice: Default::default(),
        }
        .by_lattice_rule(),
    )
    .unwrap();
    let source = 1;
    let width = field.ring(source).width();
    let identity = ExactRatMatrix::identity(width).unwrap();
    let material = ResonatorMaterial::new(identity.clone(), identity.scaled(&stiffness), ExactRatMatrix::zero(width, width).unwrap(), None).unwrap();
    let theta = Constitution::initial(&field, budget).unwrap().with_ring_resonator(&field, source, material).unwrap();
    (field, theta, source)
}

/// [agent-inferred, October 12; R6's joined field, the M2 brief's first loop, record §5n–§5p] **The joined-text field**:
/// the recorded audio ring of [`joined_field`] (period 2, lock `{0}`, its declared resonator `b`) and the transcript
/// ring (period 29, lock `{1, …, 28}`), each joined by one contact to the receiving ring (period 2), whose receiver
/// decodes the transcript's next character, the transcript codec's 28 labels entering classes `1..=28` (class 0 is the
/// audio ring's, so no transcript arrival moves the recorded ring). Both sources reach the receiver at one junction
/// step, so each region's window holds one tick of pressure (a receiver on the transcript ring read at distance 0,
/// with no tick of pressure in its window). The text strand's transport is founded off the lossless boundary by the existing law
/// (`Constitution::founding_transport`, its period and lattice), so the strand's recency is marked (record §5p). Returns
/// the field, its constitution, the audio ring and the text ring.
fn joined_text_field(b: u32, budget: u64) -> (holonics::hnn::Field, holonics::hnn::Constitution, usize, usize) {
    joined_text_field_with(b, budget, 29, 0, true, true)
}

/// [`joined_text_field`]'s declaration with its text ring's period, its contact's exponent, whether the audio ring
/// carries its resonator and whether the text transport is founded: the probe's variants.
fn joined_text_field_with(
    b: u32,
    budget: u64,
    period: u64,
    exponent: i64,
    resonator: bool,
    founded: bool,
) -> (holonics::hnn::Field, holonics::hnn::Constitution, usize, usize) {
    use holonics::compression::landmark::context::{BaseMeasure, StopPrior};
    use holonics::geometry::{RatVec3, screw::ScrewGenerator};
    use holonics::hnn::field::{ContactDeclaration, CribDeclaration, ReceiverDeclaration};
    use holonics::hnn::{Constitution, Field, FieldDeclaration, RingDeclaration};
    let t = ladder(b);
    let a = &t / integer(QUALITY);
    let admittance = integer(1) / (integer(4) * &a);
    let stiffness = integer(4) * (&a * &a + &t * &t);
    let ring = |period: u64, lock: Vec<u64>, admittance: Rat| RingDeclaration {
        period,
        screw: ScrewGenerator::new(RatVec3::from_i64(0, 0, 1), RatVec3::zero()),
        placements: (0..period).map(|node| FieldDeclaration::quarter_turn(node, period)).collect(),
        lock,
        reflector: (0..period).map(|p| ((period - p) % period) as usize).collect(),
        admittance,
        initial: 0,
    };
    // The receiver is its own ring, reached from both sources through one contact each (the first loop's joined
    // field, `hnn::tests::recording::joined_recording_field_with`): a receiver on a source ring reads at distance 0,
    // so its window holds no tick of the other source's pressure.
    let (audio, text, receiver) = (0, 1, 2);
    let field = Field::declare(
        FieldDeclaration {
            rings: vec![
                ring(2, vec![0], admittance.clone()),
                ring(period, (1..period.min(29)).collect(), integer(2)),
                ring(2, vec![0], integer(2)),
            ],
            contacts: vec![
                ContactDeclaration { from: audio, to: receiver, channel: vec![(0, 0), (1, 1)], admittance: integer(2), exponent: integer(exponent) },
                ContactDeclaration { from: text, to: receiver, channel: vec![(0, 0), (1, 1)], admittance: integer(2), exponent: integer(exponent) },
            ],
            loops: Vec::new(),
            sources: vec![audio, text],
            offsets: Vec::new(),
            alphabet: 29,
            step: integer(1),
            exponent_grain: 1,
            receivers: vec![ReceiverDeclaration {
                ring: receiver,
                aperture: 1,
                tolerance: rat(1, 16),
                depth: 2,
                prior: StopPrior::half(),
                mass: 1,
                base: BaseMeasure::Even,
                receiving_prior: 0,
            }],
            crib: CribDeclaration { window: 16, offset: 1 },
            population: 1 << 24,
            lattice: Default::default(),
        }
        .by_lattice_rule(),
    )
    .unwrap();
    let width = field.ring(audio).width();
    let identity = ExactRatMatrix::identity(width).unwrap();
    let material = ResonatorMaterial::new(identity.clone(), identity.scaled(&stiffness), ExactRatMatrix::zero(width, width).unwrap(), None).unwrap();
    let theta = Constitution::initial(&field, budget).unwrap();
    let theta = if resonator { theta.with_ring_resonator(&field, audio, material).unwrap() } else { theta };
    let theta = if founded {
        let modulus = theta.founding_transport(&field, text).unwrap();
        theta.with_transport(text, modulus).unwrap()
    } else {
        theta
    };
    (field, theta, audio, text)
}

/// [agent-inferred, October 12] **The joined-text loop on prepared pairs** (`athena <training.tsv> <held.tsv> <passes>
/// <B_Θ> [J|T|X:<seed>|I]`): on one continuing resident, each training utterance is heard (one recorded region per slot, its read
/// discarded: no target), then its transcript arrives one region per character (`α(k) = N + k`): the region's
/// pre-arrival face publishes its release, compares against the actual character, deposits, and the character enters
/// the strand. After the passes, each held utterance is heard and the field generates as many regions as its
/// transcript has characters, each release committed before the actual next character returns to its deciding
/// slot (`Reference::correct_release_return`). The returned character enters once and its correction is admitted
/// except in the explicit I arm. The emitted strand is read against the transcript by the
/// exterior edit fibre. Releases and emissions are printed whole; they derive from private data and stay out of the
/// repository. One line per utterance with its elapsed time.
/// `⌈log₂ |x|⌉` of a nonzero ratio, and 0 at zero: the magnitude part of a lattice entry's bits.
fn magnitude_bits(x: &Rat) -> u64 {
    if num_traits::Zero::is_zero(x) {
        return 0;
    }
    let (n, d) = (num_traits::Signed::abs(x.numer()), x.denom().clone());
    // The least e with |n| ≤ d·2^e, at least 0.
    let mut e: u64 = 0;
    while n > (&d << e as usize) {
        e += 1;
    }
    e
}

/// [agent-inferred, October 12; root's ruling (a), Epime 633cb8d5] **The constitution's capacity at the declared
/// field and workload**: per normal-law locus (a source port, a receiving map) its map `W` and Gram `H` on the
/// locus's lattice `2^(−k)ℤ` and its solved chart on `2^(−L_s)ℤ`, each entry bounded by the lattice entry bound
/// (Lean `HNN/LatticeDeposit.lattice_bits_bounded`: numerator `⌈log₂ M⌉ + k + 1`, denominator `k + 1`) at the
/// magnitude bound `M = 2^(⌈log₂ max|x|⌉ + headroom)` read from this constitution, the workload's end; every other
/// part (the fixed element material, the standing, the contacts' channels, the remainders, the pairs, tree and
/// population) at its measured exact bits. An endpoint-derived sizing forecast with declared headroom: a policy,
/// not a bound on every intermediate candidate, another matched arm, or the admitted continual future. Prints one line per locus and the total.
fn capacity_report(theta: &holonics::hnn::Constitution, headroom: u64) -> u64 {
    use holonics::hnn::constitution::Locus;
    let census = theta.carrier_bits_by_locus();
    let mut total = 0u64;
    for (locus, bits) in &census {
        let law = match locus {
            Locus::SourcePort(g) => theta.source_law(*g),
            Locus::ReceivingMap(g) => theta.receiving_law(*g),
            _ => None,
        };
        let measured = bits.total();
        let Some(law) = law else {
            println!("§capacity {locus:?}: measured {measured} bits (exact, as measured)");
            total += measured;
            continue;
        };
        let k = u64::from(theta.lattice(*locus).map(|l| l.exponent()).unwrap_or(0));
        let bound = |values: &mut dyn Iterator<Item = &Rat>, count: u64, k: u64| -> (u64, u64) {
            let m = values.map(magnitude_bits).max().unwrap_or(0);
            (m, count * (m + headroom + 2 * k + 2))
        };
        let map = law.map();
        let (map_m, map_bound) = bound(&mut map.entries().iter(), (map.rows() * map.columns()) as u64, k);
        let gram = law.gram();
        let (gram_m, gram_bound) = bound(&mut gram.entries().iter(), (gram.rows() * gram.columns()) as u64, k);
        let n = gram.rows();
        let chart = law.chart().dense(n);
        let ls = u64::from(law.chart().exponent());
        let (chart_m, chart_bound) = bound(&mut chart.iter().flatten(), (n * n) as u64, ls);
        // The rest of the locus (its law's phase, symmetry and located parts, the pairs, tree and population, the
        // carried remainders) at its measured bits: the census less the map's and Gram's entries (the census's own
        // numerator-plus-denominator bits) and the solved chart's.
        let exact = |x: &Rat| x.numer().bits() + x.denom().bits();
        let law_entries: u64 = map.entries().iter().chain(gram.entries().iter()).map(exact).sum();
        let rest = measured.checked_sub(law_entries + bits.solved).expect("the census includes the map, Gram, and solved chart");
        let locus_bound = map_bound + gram_bound + chart_bound + rest;
        println!(
            "§capacity {locus:?}: W {}x{} at 2^-{k} max 2^{map_m} -> {map_bound}; H {n}x{n} max 2^{gram_m} -> {gram_bound}; chart at 2^-{ls} max 2^{chart_m} -> {chart_bound}; rest measured {rest}; bound {locus_bound} (measured now {measured})",
            map.rows(),
            map.columns()
        );
        total += locus_bound;
    }
    println!("§capacity total {total} bits at headroom 2^{headroom} (measured now {})", theta.carrier_bits().total());
    total
}

/// Which part of the athena loop a process runs: the whole loop; the training prefix, with the resident's continuing
/// state saved after it (generation not begun, so the save is admitted); or the held phase from such a saved state on
/// the same inputs.
enum AthenaPhase {
    Whole(Option<String>),
    Train(String),
    Held(String),
}

/// Exterior matched arms change only the supplied pressure or whether teaching publishes.
/// They retain the same source arrivals, clocks, field, receiver and release law.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum AthenaArm {
    J,
    T,
    X(u64),
    I,
}

impl AthenaArm {
    fn read(s: Option<&String>) -> Self {
        match s.map(String::as_str).unwrap_or("J") {
            "J" => Self::J,
            "T" => Self::T,
            "I" => Self::I,
            x if x.starts_with("X:") => Self::X(x[2..].parse().expect("X:<declared seed>")),
            _ => panic!("the matched arm is J, T, X:<seed>, or I"),
        }
    }

    fn name(self) -> String {
        match self { Self::J => "J".into(), Self::T => "T".into(), Self::I => "I".into(), Self::X(seed) => format!("X:{seed}") }
    }

    fn pressure(self, samples: &[i16]) -> Vec<i16> {
        if self == Self::T { return vec![0; samples.len()]; }
        let mut out = samples.to_vec();
        if let Self::X(seed) = self {
            // Exterior 160-sample blocks, Fisher–Yates under the existing exact Draw.
            // The incomplete final block stays at its original section. Reset the declared
            // seed per utterance; the waveform's length and all teacher sections are preserved.
            const BLOCK: usize = 160;
            let mut draw = holonics::holarchy::terrain::Draw::new(seed);
            for i in (1..samples.len() / BLOCK).rev() {
                let j = draw.below(i + 1);
                for k in 0..BLOCK { out.swap(i * BLOCK + k, j * BLOCK + k); }
            }
        }
        out
    }
}

/// A deterministic exterior content fingerprint of the loaded inputs and declarations.
/// This is replay consistency within this executable, not authentication or an HNN retention law.
/// IDs alone and equal lengths do not bind the actual samples and teacher classes.
fn athena_binding(
    training: &[(String, String, Vec<i16>, Vec<usize>)],
    held: &[(String, String, Vec<i16>, Vec<usize>)],
    passes: usize,
    budget: u64,
    arm: AthenaArm,
) -> String {
    use std::hash::{Hash, Hasher};
    let mut h = std::collections::hash_map::DefaultHasher::new();
    (training, held, passes, budget, arm).hash(&mut h);
    // Bind the actual transformed pressure too, so a revised exterior transform
    // cannot read an earlier transformed checkpoint under the same arm name.
    for (_, _, samples, _) in training.iter().chain(held) { arm.pressure(samples).hash(&mut h); }
    format!("{:016x}", h.finish())
}

/// The headroom of the capacity read: one bit of magnitude above the workload endpoint's measured largest entry.
const CAPACITY_HEADROOM: u64 = 1;

fn athena_pass(
    training: &[(String, String, Vec<i16>, Vec<usize>)],
    held: &[(String, String, Vec<i16>, Vec<usize>)],
    passes: usize,
    budget: u64,
    phase: &AthenaPhase,
    arm: AthenaArm,
) {
    use holonics::hnn::encoding::{BoundaryIncidence, DrivenEntrance, Encoded};
    use holonics::hnn::field::Current;
    use holonics::hnn::port::{ExecutionPort, Handle, MomentId};
    use holonics::hnn::prediction::ClassRelease;
    use holonics::hnn::propagation::Operands;
    use holonics::hnn::receiving::ReceivingPhases;
    use holonics::hnn::reference::{CommittedArrival, Reception, RecordingDeclaration, Reference, Resident};
    use holonics::hnn::word::Absorption;
    use holonics::receiver::correspondence::edit_fibre;
    let opened = Instant::now();
    let (field, theta, audio, text) = joined_text_field(12, budget);
    let current = Current::at_rest(&field);
    let phases = ReceivingPhases::declare(&field, &theta, &current, &field.receivers()[0]).unwrap();
    let per_slot = phases.junction_steps() - 1;
    let binding = athena_binding(training, held, passes, budget, arm);
    let prefix = passes * training.iter().map(|(_, _, samples, labels)| (samples.len() / per_slot + labels.len()) * per_slot).sum::<usize>();
    let strand = passes > 0 && training.iter().any(|(_, _, _, labels)| !labels.is_empty());
    let state_header = format!("§athena state from={prefix} moment={} passes={passes} arm={} binding={binding}", u8::from(strand), arm.name());
    let reference = Reference::new(64, budget).with_reception(Reception::Carry(Absorption::Nothing));
    let entrance = DrivenEntrance::found(&field, text, BoundaryIncidence::declared((1..29).collect()).unwrap()).unwrap();
    let label = |l: usize| -> Encoded { entrance.admit(&field, &[vec![l]]).unwrap().remove(0) };
    let mut resident = reference.mount_with(&field, &current, theta.clone()).unwrap();
    let operands = Operands::at_cut(&field, resident.constitution(), resident.current()).unwrap();
    let port = operands.resonators()[audio].clone().unwrap();
    // One continuing pressure schedule: every utterance's samples, then silence over its transcript's regions.
    let mut pressure: Vec<Rat> = Vec::new();
    let mut add = |samples: &[i16], silent: usize| {
        pressure.extend(arm.pressure(samples).iter().map(|&s| Rat::new(BigInt::from(s), BigInt::from(1i64 << PCM))));
        pressure.extend(std::iter::repeat_n(integer(0), silent * per_slot));
    };
    for _ in 0..passes {
        for (_, _, samples, labels) in training {
            add(samples, labels.len());
        }
    }
    for (_, _, samples, labels) in held {
        add(samples, labels.len() + 1);
    }
    let wave = MatchedWave::new(port.admittance().clone(), port.hop().clone(), pressure).unwrap();
    let bind = RecordingDeclaration { ring: audio, coordinate: 0, lattice: Some(Lattice::new(STATE_LATTICE)) };
    println!(
        "§athena setup {} ms; field: audio ring {audio} (period 2), text ring {text} (period 29, transport {}); {} training and {} held utterances; {passes} passes; ticks per slot {per_slot}; B_Θ {budget}",
        opened.elapsed().as_millis(),
        holonics::hnn::field::ConstitutionRead::transport(&theta, text),
        training.len(),
        held.len()
    );
    let mut from = 0usize;
    let mut bound = false;
    let mut moment: Option<MomentId> = None;
    let close = |resident: &mut Resident, carry_out: bool| {
        if carry_out {
            let admitted = resident.admitted().to_vec();
            reference.close_aeon(resident, &admitted).unwrap();
        }
    };
    let refine = |resident: &mut Resident, moment: &Option<MomentId>, from: &mut usize, bound: &mut bool| {
        let at = *from;
        *from += per_slot;
        let declared = (!*bound).then_some(bind);
        *bound = true;
        match moment {
            None => reference.refine_recorded(resident, &phases, &wave, at, declared).unwrap(),
            Some(m) => reference.refine_recorded_with(resident, m, &phases, &wave, at, declared).unwrap(),
        }
    };
    let decode = |c: usize| -> char {
        match c {
            1..=26 => (b'A' + (c - 1) as u8) as char,
            27 => '\'',
            28 => ' ',
            _ => '·',
        }
    };
    println!("§athena arm {}; replay binding {binding}", arm.name());
    // The held phase from a saved state: the same field, constitution and wave, the resident mounted continued, and the
    // wave cursor, binding and strand where the training prefix left them.
    if let AthenaPhase::Held(path) = phase {
        #[allow(clippy::disallowed_methods, reason = "the exterior boundary reads the saved state here (crates/holonics/clippy.toml, guard 7)")]
        let saved = std::fs::read_to_string(path).expect("the saved state reads");
        let (header, text) = saved.split_once('\n').expect("a state header line");
        assert_eq!(header, state_header, "checkpoint input/pass/arm/cursor/strand mismatch; required header {state_header}");
        let state = holonics::hnn::constitution::ContinuingState::from_text(text).unwrap();
        resident = reference.mount_continued(&field, &current, theta.clone(), &state).unwrap();
        from = prefix;
        bound = prefix > 0;
        moment = resident.moments().next();
        assert_eq!(moment.is_some(), strand, "the saved strand agrees with the actual resident");
        println!(
            "§athena restored: commit {}, state bits {}, from {from}, strand {}",
            resident.constitution().commit(),
            resident.state_bits(),
            moment.is_some()
        );
    }
    let passes = if matches!(phase, AthenaPhase::Held(_)) { 0 } else { passes };
    for pass in 0..passes {
        for (id, _, samples, labels) in training {
            let started = Instant::now();
            for region in 0..samples.len() / per_slot {
                let (slot, _) = refine(&mut resident, &moment, &mut from, &mut bound);
                reference.discard(&mut resident, Handle::Pending(slot)).unwrap();
                if (region + 1).is_power_of_two() || region % 256 == 255 {
                    {
                    let wall = resident.wall();
                    println!(
                        "§athena progress {id}: {} regions heard in {} ms (resident: refine read {} ms, release {} ms, ingest {} ms)",
                        region + 1,
                        started.elapsed().as_millis(),
                        wall.refine_read.as_millis(),
                        wall.release.as_millis(),
                        wall.ingest.as_millis()
                    );
                }
                }
            }
            from = from.next_multiple_of(per_slot);
            let heard = started.elapsed();
            let mut releases = String::new();
            // A deposit refused past every forgetting is consumed and the predecessor stays published (`hnn::port`,
            // `Constitution::within_budget`): the loop continues, each refusal reported with its named loci.
            let mut refused: Vec<String> = Vec::new();
            for &l in labels {
                let (slot, _) = refine(&mut resident, &moment, &mut from, &mut bound);
                let face = reference.release_faces(&resident, &slot).unwrap().faces[0].clone();
                releases.push(ClassRelease::of_face(&face).unwrap().emitted.map_or('_', decode));
                if arm == AthenaArm::I {
                    reference.discard(&mut resident, Handle::Pending(slot)).unwrap();
                } else {
                    let (staged, _) = reference.compare(&mut resident, slot, &label(l)).unwrap();
                    match reference.deposit(&mut resident, staged) {
                        Ok(_) => {}
                        Err(holonics::hnn::HnnError::ConstitutionBudget { bits, budget, commit, loci }) => {
                            refused.push(format!("commit {commit}: {bits} bits over {budget}, loci {loci:?}"));
                        }
                        Err(error) => panic!("a deposit refused: {error:?}"),
                    }
                }
                // The published constitution's carrier census by locus: where the retained bits live.
                let census: Vec<String> = resident
                    .constitution()
                    .carrier_bits_by_locus()
                    .iter()
                    .filter(|(_, bits)| bits.total() > 0)
                    .map(|(locus, bits)| format!("{locus:?} {}+{}+{}", bits.entries, bits.remainders, bits.solved))
                    .collect();
                println!(
                    "§athena census commit {}: {} bits [{}]",
                    resident.constitution().commit(),
                    resident.constitution().carrier_bits().total(),
                    census.join("; ")
                );
                let (m, ingested) = reference.ingest(&mut resident, moment.as_ref(), &label(l)).unwrap();
                close(&mut resident, ingested.forward.carry_out);
                moment = Some(m);
                if arm == AthenaArm::I { assert_eq!(resident.constitution(), &theta, "I preserves the initial constitution through every source/teacher arrival"); }
            }
            let transcript: String = labels.iter().map(|&l| decode(l + 1)).collect();
            println!(
                "§athena pass {pass} training {id}: heard {} ms ({} regions), taught {} ms; releases before each character \"{releases}\" against \"{transcript}\"; state bits {}; deposits refused by B_Θ {} of {}{}",
                heard.as_millis(),
                samples.len() / per_slot,
                (started.elapsed() - heard).as_millis(),
                resident.state_bits(),
                refused.len(),
                if arm == AthenaArm::I { 0 } else { labels.len() },
                refused.iter().map(|r| format!("; {r}")).collect::<String>()
            );
        }
    }
    // The training prefix's continuing state, saved before any release is committed (the save refuses a generating
    // resident), with the wave cursor and whether the strand is open.
    let checkpoint_path = match phase {
        AthenaPhase::Train(path) | AthenaPhase::Whole(Some(path)) => Some(path),
        AthenaPhase::Whole(None) | AthenaPhase::Held(_) => None,
    };
    if let Some(path) = checkpoint_path {
        let text = resident.continuing_state(audio).unwrap().to_text();
        assert_eq!(from, prefix, "the saved cursor is the declared training prefix");
        assert_eq!(moment.is_some(), strand, "the saved strand is the declared teacher arrival");
        let header = state_header + "\n";
        #[allow(clippy::disallowed_methods, reason = "the exterior boundary writes the saved state here (crates/holonics/clippy.toml, guard 7)")]
        std::fs::write(path, header + &text).expect("the state writes");
        println!(
            "§athena saved: {} bytes of state, commit {}, state bits {}, from {from}",
            text.len(),
            resident.constitution().commit(),
            resident.state_bits()
        );
        capacity_report(resident.constitution(), CAPACITY_HEADROOM);
        if matches!(phase, AthenaPhase::Train(_)) {
            println!("§athena run {} ms; {}", opened.elapsed().as_millis(), peak_resident());
            return;
        }
    }
    for (id, _, samples, labels) in held {
        let started = Instant::now();
        for region in 0..samples.len() / per_slot {
            let (slot, _) = refine(&mut resident, &moment, &mut from, &mut bound);
            reference.discard(&mut resident, Handle::Pending(slot)).unwrap();
            if (region + 1).is_power_of_two() || region % 256 == 255 {
                {
                    let wall = resident.wall();
                    println!(
                        "§athena progress {id}: {} regions heard in {} ms (resident: refine read {} ms, release {} ms, ingest {} ms)",
                        region + 1,
                        started.elapsed().as_millis(),
                        wall.refine_read.as_millis(),
                        wall.release.as_millis(),
                        wall.ingest.as_millis()
                    );
                }
            }
        }
        from = from.next_multiple_of(per_slot);
        let mut emitted: Vec<usize> = Vec::new();
        let mut shown = String::new();
        let mut corrections = 0usize;
        let mut refused = Vec::new();
        for &actual in labels {
            let (slot, _) = refine(&mut resident, &moment, &mut from, &mut bound);
            let committed = reference.commit_release(&mut resident, slot, &entrance, moment.as_ref()).unwrap();
            match &committed.arrival {
                CommittedArrival::Entered { label: l, moment: m, ingested } => {
                    emitted.push(*l);
                    shown.push(decode(l + 1));
                    moment = Some(*m);
                    close(&mut resident, ingested.forward.carry_out);
                }
                CommittedArrival::Undeclared => shown.push('·'),
                CommittedArrival::Held => shown.push('_'),
            }
            // The actual next character is admitted only after this slot's blind release.
            // Keep that deciding slot: a caller label or the emission itself cannot replace
            // the native returned-consequence operand. The library owns the closing/comparison.
            let returned = reference.correct_release_return(
                &mut resident, slot, &label(actual), arm != AthenaArm::I,
            ).unwrap();
            moment = Some(returned.moment);
            match returned.publication {
                Ok(Some(_)) => corrections += 1,
                Ok(None) => {},
                Err(holonics::hnn::HnnError::ConstitutionBudget { bits, budget, commit, loci }) =>
                    refused.push(format!("commit {commit}: {bits} bits over {budget}, loci {loci:?}")),
                Err(error) => panic!("the actual consequence's correction refused: {error:?}"),
            }
            if arm == AthenaArm::I {
                assert_eq!(resident.constitution(), &theta,
                    "I receives every actual consequence without admitting a correction");
            }
        }
        // The declared silent section is an actual recorded Word, not a cursor jump.
        // It advances the carried pressure state and field clock before the next utterance.
        let (gap, _) = refine(&mut resident, &moment, &mut from, &mut bound);
        reference.discard(&mut resident, Handle::Pending(gap)).unwrap();
        let fibre = edit_fibre(&emitted, labels);
        let transcript: String = labels.iter().map(|&l| decode(l + 1)).collect();
        println!(
            "§athena held {id}: generated \"{shown}\" against \"{transcript}\"; actual-return corrections {corrections}, refused {}; edit fibre least {} over {} emitted and {} observed, splits {:?}; {} ms",
            refused.len(),
            fibre.least,
            fibre.emitted,
            fibre.observed,
            fibre.splits,
            started.elapsed().as_millis()
        );
    }
    println!("§athena run {} ms; {}", opened.elapsed().as_millis(), peak_resident());
}

fn joined_pass(b: u32, samples: &[i16], chunks: &[usize]) -> String {
    use holonics::hnn::field::Current;
    use holonics::hnn::propagation::Operands;
    use holonics::hnn::word::{EndChange, Word};
    use num_traits::Zero;
    let started = Instant::now();
    let (field, theta, source) = joined_field(b);
    let width = field.ring(source).width();
    let current = Current::at_rest(&field);
    let cut = || Operands::at_cut(&field, &theta, &current).unwrap();
    let rest = EndChange::rest(&field, &cut());
    let quiet: Vec<Vec<Rat>> = rest.storage.iter().map(|wave| vec![Rat::zero(); wave.len()]).collect();
    let mut word =
        Word::open_declared(&field, cut(), &holonics::hnn::DeclaredChange::declared(rest), &quiet, 0).unwrap();
    let lattice = Lattice::new(STATE_LATTICE);
    word.admit_recording(source, 0, Some(lattice)).unwrap();
    let joined = word.operands().resonators()[source].clone().unwrap();
    let field_lattice = word.operands().lattice().map(|w| w.transient().exponent());
    let exponent = lattice.exponent();
    let mut port = WavePort::on_lattice(joined.clone(), 0, lattice).unwrap();
    let kernel = ScalarLatticeKernel::of(&joined, lattice).unwrap();
    let mut receiver = RegionReceiver::of(&kernel, 0).unwrap().with_horner_stride(HORNER_STRIDE).unwrap();
    let mut kernel_state = kernel.at_rest();
    let pcm = Rat::new(BigInt::from(1), BigInt::from(1) << PCM as usize);
    let stream: Vec<Rat> = samples.iter().map(|&s| Rat::from_integer(s.into()) * &pcm).collect();
    let shift = exponent - PCM;
    let drive: Vec<i128> = samples.iter().map(|&s| i128::from(s) << shift).collect();
    let wave = MatchedWave::new(joined.admittance().clone(), joined.hop().clone(), stream.clone()).unwrap();
    println!(
        "§joined ring {b}: the port's state lattice 2^(-{exponent}), the field's transients' lattice exponent {field_lattice:?}, source ring {source} of width {width}, {} ticks, chunks {chunks:?} cycled",
        samples.len()
    );
    let (mut at, mut words, mut absorbed, mut regions) = (0usize, 0usize, 0usize, 0usize);
    let mut receiving = port.receive(&wave).unwrap();
    for &chunk in chunks.iter().cycle() {
        if at == samples.len() {
            break;
        }
        let chunk_started = Instant::now();
        if at > 0 {
            let carry = word.recording_carry().unwrap();
            let change = word.change().unwrap();
            word = Word::continuing_recorded(&field, cut(), &change, &quiet, &carry).unwrap();
        }
        words += 1;
        let end = (at + chunk).min(samples.len());
        for n in at..end {
            let balance = word.receive_recorded(&wave, n).unwrap();
            let tick = receiving.next().unwrap().unwrap();
            let circulated = word.recorded_ticks().unwrap().last().unwrap();
            let resonance = word.resonances()[source].as_ref().unwrap();
            assert!(balance.closes() && word.field_balances().unwrap().last().unwrap().closes(), "ring {b}: tick {n}'s balances close");
            assert!(circulated.closes() && circulated.tick == n && balance.boundary == circulated.work, "ring {b}: tick {n}'s circulation closes on the actual clock");
            assert!(tick.closes() && circulated.reflected == tick.reflected && circulated.port == tick.boundary_work, "ring {b}: tick {n}'s reflected wave and port work are the port's");
            assert!(resonance.state == tick.step.state && &resonance.remainders == tick.step.remainders(), "ring {b}: tick {n}'s ring is the standalone port");
            absorbed += usize::from(circulated.absorbed.iter().any(|x| !x.is_zero()));
            if (n + 1) % REGION == 0 {
                receiver.read(&mut kernel_state, &drive[n + 1 - REGION..=n]).unwrap();
                let (state, remainders) = kernel.rational(&kernel_state).unwrap();
                assert!(state == resonance.state && remainders == resonance.remainders, "ring {b}: region ending at tick {n}: the kernel's driven sum closes on the joined ring");
                regions += 1;
            }
        }
        println!("§joined ring {b} word {words}: ticks [{at}, {end}) in {} ms, total {} ms", chunk_started.elapsed().as_millis(), started.elapsed().as_millis());
        at = end;
    }
    let codec_started = Instant::now();
    let bytes = d1::encode(&joined, lattice, 0, b as usize, &stream, 16_000, false);
    let (_, decoded) = d1::decode(&bytes, |_| Some(joined.clone()), lattice, 0).expect("D1 decodes from the joined ring's operands");
    assert_eq!(decoded, samples, "ring {b}: D1 returns the whole PCM from the joined ring's operands");
    format!(
        "§joined ring {b}: {} ticks through {words} recorded Words; every tick equal to the standalone port and closing; {regions} regions' driven sums closing on the joined ring; the field's element output absorbed nonzero at {absorbed} ticks; D1 from the joined operands: {} bytes, whole PCM equal ({} ms); total {} ms",
        samples.len(),
        bytes.len(),
        codec_started.elapsed().as_millis(),
        started.elapsed().as_millis()
    )
}

/// The exact dot product.
fn dot(a: &[Rat], b: &[Rat]) -> Rat {
    a.iter().zip(b).map(|(x, y)| x * y).sum()
}

/// `½ xᵀ G x` through a reader's metric.
fn half_quadratic(reader: &holonics::hnn::wave::ModalReader, x: &[Rat]) -> Rat {
    dot(x, &reader.metric(x).unwrap()) / integer(2)
}

/// `½ tr(G (W Z Wᵀ − W Hᵀ − H Wᵀ + Q))`, the objective `Σ ½ (W f − y)ᵀ G (W f − y)` over the training pairs
/// read through their exact sums `Z = Σ f fᵀ`, `H = Σ y fᵀ`, `Q = Σ y yᵀ` (a reading, never deposited).
fn objective(reader: &holonics::hnn::wave::ModalReader, w: &[Vec<Rat>], z: &[Vec<Rat>], h: &[Vec<Rat>], q: &[Vec<Rat>]) -> Rat {
    let rows = q.len();
    let cols = z.len();
    // M = W Z Wᵀ − W Hᵀ − H Wᵀ + Q, then ½ tr(G M) = ½ Σ_j (G M)_jj with G applied column by column.
    let mut m = q.to_vec();
    for a in 0..rows {
        for b in 0..rows {
            let mut x = Rat::from_integer(BigInt::from(0));
            for i in 0..cols {
                let wz: Rat = (0..cols).map(|k| &w[a][k] * &z[k][i]).sum();
                x += wz * &w[b][i] - &w[a][i] * &h[b][i] - &h[a][i] * &w[b][i];
            }
            m[a][b] += x;
        }
    }
    let mut trace = Rat::from_integer(BigInt::from(0));
    for j in 0..rows {
        let column: Vec<Rat> = (0..rows).map(|a| m[a][j].clone()).collect();
        trace += reader.metric(&column).unwrap()[j].clone();
    }
    trace / integer(2)
}

/// **N4's learning read on real speech, with the discriminating diagnostic** (the LibriSpeech record §9–§11;
/// the bounded map's acceptance f6b39430; the diagnostic's acceptance 4d477a48, items A to G). The joined fixture
/// on ring 12, the recording bound at the first recorded refine and continued after it, pressure only; `W_phys`
/// on the bounded map (`L_R = 2^15`, `X` the receiver's width); one recorded tick per slot; the carrier the
/// anchor at epoch 1. Before each refine the earlier slot's carrier `f_k` and the actual prior
/// `RecordingCarry` `(s_k, r_k)` are frozen: two loci on two clocks (the receiver anchor reaches the pressures
/// only through `a_(k−1)`, Codex 93228b3b; the carry holds `a_k`). On the target `y_(k+1)`, five readings:
/// - the online bounded map `W f_k` (before its step, in training; frozen, after);
/// - zero;
/// - the hindsight `W* f_k`, `W* Z = H` on the same training pairs (later ticks only; a reading, never deposited);
/// - persistence `R(s_k)` and the zero-pressure continuation `y_free = R(F_L(s_k, r_k; 0))` (the port's own step,
///   not committed), both with the richer prior source observation, so reference diagnostics only.
///
/// The receiving contact responds to what has reached it, ordinary causal propagation (Brandon's
/// clarification): the anchor's delay is a modelled physical condition, not a defect or an impossibility. The
/// read asks a predictor, from what has reached the contact, to predict a later reading at the source; it
/// separates the available history, the lead to the target, the receiving representation and the update rule.
/// Only the predictor measured is judged.
///
/// - the target face `W_T f_k` (record §12): the causal, damped, carried exogenous target law on the same
///   delayed pairs, its own map stepped in training, frozen after.
///
/// Each reading's `Φ(p, y) = ½ eᵀGe + ½ vᵀGv − eᵀGv` (`e = p − y_free`, `v = y − y_free`) is certified exactly per
/// tick, with the signed cross term. Training sums `Z`, `H`, `Q` are exact; at the boundary `W*` is solved
/// (a singular Gram is reported with its rank and `W*` omitted), `W* Z = H` is checked, and the objectives of
/// `W*`, the final online map and zero are read on the training population. The map, its remainders and clock
/// are frozen across the later ticks (equality checked at the end). Per slot: elapsed time and the refine,
/// step and diagnostic nanoseconds, the bits of the map, remainders, `Z`, `H`, `Q`.
fn learn_pass(b: u32, samples: &[i16], train: usize, held: usize) -> String {
    use holonics::hnn::HnnError;
    use holonics::hnn::field::Current;
    use holonics::hnn::port::{ExecutionPort, Handle};
    use holonics::hnn::receiving::ReceivingPhases;
    use holonics::hnn::wave::{ModalReader, PhysicalCarrier, PhysicalReceiving, TargetReceiving};
    use holonics::hnn::{RecordingDeclaration, Reference};
    use num_traits::{Signed, Zero};
    let started = Instant::now();
    let (field, theta, source) = joined_field(b);
    let current = Current::at_rest(&field);
    let phases = ReceivingPhases::declare(&field, &theta, &current, &field.receivers()[0]).unwrap();
    let reference = Reference::new(64, u64::MAX);
    let mut resident = reference.mount_with(&field, &current, theta).unwrap();
    let commit = resident.constitution().commit();
    let per_slot = phases.junction_steps() - 1;
    assert_eq!(per_slot, 1, "ring {b}: one recorded tick per slot, the diagnostic's one-step reference");
    let last = phases.last_epoch();
    let lattice = Lattice::new(STATE_LATTICE);
    let t = ladder(b);
    let a = &t / integer(QUALITY);
    let width = field.ring(source).width();
    let identity = ExactRatMatrix::identity(width).unwrap();
    let material = ResonatorMaterial::new(identity.clone(), identity.scaled(&(integer(4) * (&a * &a + &t * &t))), ExactRatMatrix::zero(width, width).unwrap(), None).unwrap();
    let port_operands = ResonatorOperands::at_cut(source, &material, &(integer(1) / (integer(4) * &a)), &integer(1), None).unwrap();
    let reader = ModalReader::identity(&WavePort::at_rest(port_operands.clone(), 0).unwrap(), integer(1), integer(1), integer(1)).unwrap();
    let rows = reader.width();
    let pcm = Rat::new(BigInt::from(1), BigInt::from(1) << PCM as usize);
    let stream: Vec<Rat> = samples[..train + held].iter().map(|&s| Rat::from_integer(s.into()) * &pcm).collect();
    let wave = MatchedWave::new(port_operands.admittance().clone(), port_operands.hop().clone(), stream).unwrap();
    let bind = RecordingDeclaration { ring: source, coordinate: 0, lattice: Some(lattice) };
    let grain: u64 = 1 << PCM;
    let bound = field.ring(field.receivers()[0].ring).width() as u64;
    let zero_drive = vec![Rat::zero(); width];
    let names = ["online", "zero", "hindsight", "persistence", "free", "target"];
    // The target face (record §12): its carrier lattice is the Word's transients' (the junctions split the anchor
    // on it, `Ring::rotate` permutes it), its reading lattice the recording port's; the prior H₀ = I declared.
    let features = field.word_lattice().map(|w| w.transient()).expect("the field's word lattice");
    let mut face: Option<TargetReceiving> = None;
    let mut face_frozen: Option<TargetReceiving> = None;
    let (mut face_moved, mut face_held, mut face_refused) = (0usize, 0usize, 0usize);
    let mut relation: Option<PhysicalReceiving> = None;
    let mut frozen: Option<PhysicalReceiving> = None;
    let mut hindsight: Option<Vec<Vec<Rat>>> = None;
    let mut boundary = String::new();
    let mut z: Vec<Vec<Rat>> = Vec::new();
    let mut h: Vec<Vec<Rat>> = Vec::new();
    let mut q: Vec<Vec<Rat>> = vec![vec![Rat::zero(); rows]; rows];
    let mut previous: Option<(holonics::hnn::port::PendingId, holonics::hnn::BoundCarrier, holonics::hnn::word::RecordingCarry)> = None;
    let (mut from, mut slots) = (0usize, 0usize);
    let (mut published, mut refused, mut flat, mut strict) = (0usize, 0usize, 0usize, 0usize);
    let mut sums: [[Rat; 6]; 2] = std::array::from_fn(|_| std::array::from_fn(|_| Rat::zero()));
    let mut below_zero: [[usize; 6]; 2] = [[0; 6]; 2];
    // Each reading's count of targets it was available on (hindsight only after a nonsingular boundary).
    let mut available: [[usize; 6]; 2] = [[0; 6]; 2];
    let mut over_bound = 0usize;
    let mut quiet = [0usize; 2];
    let mut counted = [0usize; 2];
    let mut segments: Vec<(usize, [Rat; 6], [usize; 6], usize, [usize; 6])> = Vec::new();
    while from + per_slot <= train + held {
        let slot_started = Instant::now();
        let (id, _) = reference.refine_recorded(&mut resident, &phases, &wave, from, (from == 0).then_some(bind)).unwrap();
        let refine_ns = slot_started.elapsed().as_nanos();
        from += per_slot;
        slots += 1;
        let mut note = String::new();
        let (mut step_ns, mut diag_ns) = (0u128, 0u128);
        let y = reader.read(resident.recording().unwrap().state()).unwrap();
        if let Some((held_id, carrier, carry)) = previous.take() {
            let (epoch, f) = (*carrier.epochs.last().unwrap(), carrier.carriers.last().unwrap().clone());
            assert_eq!(epoch, last, "ring {b}: the slot's last epoch is the phases' last");
            let training = from <= train;
            let w = relation.get_or_insert_with(|| PhysicalReceiving::carried(rows, f.len(), grain, bound).unwrap());
            let target = face.get_or_insert_with(|| TargetReceiving::founded(&reader, (phases.ring(), last), f.len(), 0, grain, bound, features, lattice).unwrap());
            if z.is_empty() {
                z = vec![vec![Rat::zero(); f.len()]; f.len()];
                h = vec![vec![Rat::zero(); f.len()]; rows];
            }
            // [the diagnostic, A] The boundary: solve W* on the training sums, then freeze the map.
            if !training && frozen.is_none() {
                let solve_started = Instant::now();
                let zm = ExactRatMatrix::shaped(f.len(), f.len(), z.clone()).unwrap();
                let rank = zm.rank().unwrap();
                let objective_zero = objective(&reader, &vec![vec![Rat::zero(); f.len()]; rows], &z, &h, &q);
                let objective_online = objective(&reader, w.map(), &z, &h, &q);
                boundary = match zm.inverse() {
                    Ok(inverse) => {
                        let hm = ExactRatMatrix::shaped(rows, f.len(), h.clone()).unwrap();
                        let star = hm.multiply(&inverse).unwrap();
                        let star: Vec<Vec<Rat>> = (0..rows).map(|i| star.row(i).unwrap().to_vec()).collect();
                        let check = ExactRatMatrix::shaped(rows, f.len(), star.clone()).unwrap().multiply(&zm).unwrap();
                        assert!((0..rows).all(|i| check.row(i).unwrap() == h[i].as_slice()), "ring {b}: W* Z = H");
                        let objective_star = objective(&reader, &star, &z, &h, &q);
                        assert!(objective_star <= objective_zero, "ring {b}: the training optimum is no worse than zero on its own population");
                        let bits: u64 = star.iter().flatten().map(|x| x.numer().bits() + x.denom().bits()).sum();
                        hindsight = Some(star);
                        format!("W* solved: Gram rank {rank} of {}; W* Z = H checked; training objectives: W* {objective_star}, final online map {objective_online}, zero {objective_zero}; W* bits {bits}; solve {} ns", f.len(), solve_started.elapsed().as_nanos())
                    }
                    Err(_) => {
                        let kernel: Vec<String> = zm.kernel_basis().unwrap().iter().map(|v| format!("{v:?}")).collect();
                        format!("Gram SINGULAR, rank {rank} of {}, kernel basis [{}]: W* omitted, no extension chosen, the hindsight comparison incomplete; training objectives: final online map {objective_online}, zero {objective_zero}; solve {} ns", f.len(), kernel.join(", "), solve_started.elapsed().as_nanos())
                    }
                };
                let (face_total, face_data) = target.objectives(&reader).unwrap();
                let face_population = objective(&reader, target.map(), &z, &h, &q);
                // The consumer join (Codex 971fafca): with no refusal the face's statistics are the exterior sums
                // over the same pairs and its absorbed-data J is the population objective's difference from zero's.
                let join = if face_refused == 0 {
                    let (gram, cross) = target.statistics();
                    let gram_join = (0..f.len()).all(|i| (0..f.len()).all(|k| gram[i][k] == &z[i][k] + if i == k { Rat::from_integer(BigInt::from(1)) } else { Rat::zero() }));
                    let cross_join = (0..rows).all(|i| (0..f.len()).all(|k| cross[i][k] == h[i][k]));
                    let objective_join = &face_population - &objective_zero == face_data;
                    assert!(gram_join && cross_join && objective_join, "ring {b}: the target face's statistics and objective join the exterior sums");
                    "checked: H = I + Z, B = the exterior cross, population − zero's = absorbed-data J".to_string()
                } else {
                    format!("not asserted: {face_refused} refused arrivals are absent from the face's statistics")
                };
                boundary = format!(
                    "{boundary}; target face: published {face_moved}, held {face_held}, refused {face_refused}, absorbed {} of {} arrived, absorbed-data J with prior {face_total}, on data {face_data}, the prior's contribution {} (zero's 0); its training-population objective over all arrived pairs {face_population} {} zero's; consumer join {join}",
                    target.prior_and_absorbed().1,
                    face_moved + face_held + face_refused,
                    &face_total - &face_data,
                    if face_population < objective_zero { "<" } else if face_population == objective_zero { "=" } else { ">" }
                );
                println!("§learn ring {b}: boundary at tick {from}: {boundary}");
                frozen = Some(w.clone());
                face_frozen = Some(target.clone());
            }
            let diag_started = Instant::now();
            // [B] The five readings on the same target.
            let online = w.predict(&f).unwrap();
            let persistence = reader.read(carry.state()).unwrap();
            let free_step = port_operands.step(carry.ticks(), &zero_drive, carry.state(), carry.remainders(), Some(&lattice)).unwrap();
            let free = reader.read([&free_step.state[0], &free_step.state[1]]).unwrap();
            let star = hindsight.as_ref().map(|star| -> Vec<Rat> { star.iter().map(|row| dot(row, &f)).collect() });
            let predictions: [Option<Vec<Rat>>; 6] = [Some(online), Some(vec![Rat::zero(); rows]), star, Some(persistence), Some(free.clone()), Some(target.predict(&reader, &f).unwrap())];
            // [C] Φ(p, y) = ½ eᵀGe + ½ vᵀGv − eᵀGv, e = p − y_free, v = y − y_free, exactly.
            let v: Vec<Rat> = y.iter().zip(&free).map(|(a, c)| a - c).collect();
            let vv = half_quadratic(&reader, &v);
            let gv = reader.metric(&v).unwrap();
            let phase = usize::from(!training);
            let mut readings = Vec::new();
            let mut phis: [Option<Rat>; 6] = std::array::from_fn(|_| None);
            for (n, prediction) in predictions.iter().enumerate() {
                let Some(p) = prediction else { continue };
                let r: Vec<Rat> = p.iter().zip(&y).map(|(a, c)| a - c).collect();
                let phi = half_quadratic(&reader, &r);
                let e: Vec<Rat> = p.iter().zip(&free).map(|(a, c)| a - c).collect();
                let cross = -dot(&e, &gv);
                assert_eq!(phi, half_quadratic(&reader, &e) + &vv + &cross, "ring {b}: tick {from}: the {} reading's three-term identity", names[n]);
                // [B] The whole residual vector p − y, with its quadratic and the three-term series.
                let residual: Vec<String> = r.iter().map(|x| x.to_string()).collect();
                readings.push(format!("{} Φ {phi} (½eGe {}, cross {cross}; residual [{}])", names[n], half_quadratic(&reader, &e), residual.join(", ")));
                phis[n] = Some(phi);
            }
            let zero_phi = phis[1].clone().unwrap();
            quiet[phase] += usize::from(zero_phi.is_zero());
            counted[phase] += 1;
            for n in 0..6 {
                if let Some(phi) = &phis[n] {
                    sums[phase][n] += phi;
                    below_zero[phase][n] += usize::from(*phi < zero_phi);
                    available[phase][n] += 1;
                }
            }
            if !training {
                let index = (from - train - 1) / 2000;
                if segments.len() <= index {
                    segments.push((from, std::array::from_fn(|_| Rat::zero()), [0; 6], 0, [0; 6]));
                }
                let segment = &mut segments[index];
                segment.3 += 1;
                for n in 0..6 {
                    if let Some(phi) = &phis[n] {
                        segment.1[n] += phi;
                        segment.2[n] += usize::from(*phi < zero_phi);
                        segment.4[n] += 1;
                    }
                }
            }
            diag_ns = diag_started.elapsed().as_nanos();
            let step_started = Instant::now();
            if training {
                // [D] The exact training sums, read only.
                for i in 0..f.len() {
                    for k in 0..f.len() {
                        z[i][k] += &f[i] * &f[k];
                    }
                }
                for i in 0..rows {
                    for k in 0..f.len() {
                        h[i][k] += &y[i] * &f[k];
                    }
                    for k in 0..rows {
                        q[i][k] += &y[i] * &y[k];
                    }
                }
                let outcome = match reference.step_physical_receiving(&resident, &held_id, epoch, PhysicalCarrier::Anchor, w, &reader, &y) {
                    Ok(step) => match step.carried {
                        Some(carried) => {
                            published += 1;
                            strict += usize::from(step.phi_after < step.before.phi);
                            format!("published, carried Φ {} from {}, ideal {}, defect {}, clock {} at k {}, update bits {}", step.phi_after, step.before.phi, carried.phi_ideal, carried.defect, carried.clock, carried.precision, carried.update_bits)
                        }
                        None => {
                            flat += 1;
                            "nothing to descend".to_string()
                        }
                    },
                    Err(HnnError::CarriedStepRaises { before, ideal, carried }) => {
                        refused += 1;
                        format!("refused, would raise: Φ before {before}, ideal {ideal}, carried {carried}")
                    }
                    Err(other) => panic!("ring {b}: {other:?}"),
                };
                readings.push(outcome);
                // The target face on the same frozen carrier and the same reading.
                let face_outcome = match reference.step_target_receiving(&resident, &held_id, epoch, target, &reader, &y) {
                    Ok(step) if step.moved => {
                        face_moved += 1;
                        format!("target face published: absorbed-data J {} → ideal {} → {}, defect {}, coordinates stepped {}, clock {} at k {:?}, map bits {}, its remainder bits {}, statistics bits {}, chart bits {}", step.before, step.ideal, step.after, step.defect, step.stepped, step.clock, step.precision, step.map_bits, step.remainder_bits, step.statistic_bits, step.chart_bits)
                    }
                    Ok(step) => {
                        face_held += 1;
                        format!("target face held, statistics absorbed ({}), statistics bits {}", step.absorbed, step.statistic_bits)
                    }
                    Err(HnnError::CarriedStepRaises { before, ideal, carried }) => {
                        face_refused += 1;
                        format!("target face refused, would raise J: before {before}, ideal {ideal}, carried {carried}")
                    }
                    Err(other) => panic!("ring {b}: the target face: {other:?}"),
                };
                readings.push(face_outcome);
            } else {
                let (centre, radius) = w.enclosure(&f).unwrap().unwrap();
                let centre: Vec<String> = centre.iter().map(|c| c.to_string()).collect();
                readings.push(format!("enclosure centre [{}] ± {radius}", centre.join(", ")));
            }
            step_ns = step_started.elapsed().as_nanos();
            reference.discard(&mut resident, Handle::Pending(held_id)).unwrap();
            let bits = |m: &[Vec<Rat>]| -> u64 { m.iter().flatten().map(|x| x.numer().bits() + x.denom().bits()).sum() };
            let (phase_anchor, cells) = carrier.joint_phase().unwrap_or((0, 0));
            let norm: Rat = f.iter().map(Signed::abs).sum();
            let within = norm <= Rat::from_integer(bound.into());
            over_bound += usize::from(!within);
            note = format!(
                "anchor: pending slot epoch {epoch}, joint phase {phase_anchor} of {cells}; carry: next tick {}; ‖f‖₁ {norm} within X {within}; map bits {}, remainder bits {}, clock {}; Z bits {}, H bits {}, Q bits {}; {}",
                carry.ticks(),
                w.map_bits(),
                w.carrier().unwrap().remainder_bits(),
                w.carrier().unwrap().clock(),
                bits(&z),
                bits(&h),
                bits(&q),
                readings.join("; ")
            );
        }
        let carry_now = resident.recording().cloned().unwrap();
        previous = Some((id, reference.receiving_carrier(&resident, &id).unwrap(), carry_now));
        assert_eq!(resident.constitution().commit(), commit, "ring {b}: no field or ring material moves");
        println!(
            "§learn ring {b}: slot {slots}, tick {from}: refine {refine_ns} ns, step and read {step_ns} ns, diagnostic {diag_ns} ns, {} ms; {note}",
            started.elapsed().as_millis()
        );
    }
    if let (Some(frozen), Some(w)) = (&frozen, &relation) {
        assert_eq!(frozen, w, "ring {b}: the map, remainders and clock are unchanged across the later ticks");
    }
    if let (Some(frozen), Some(target)) = (&face_frozen, &face) {
        assert_eq!(frozen, target, "ring {b}: the target face is unchanged across the later ticks");
    }
    // A reading is summarized only where it was available on every target of the phase; an unavailable one
    // (hindsight in training, or after a singular Gram) is marked so, never scored.
    let order = |phase: usize| -> String {
        let mut parts = vec![format!("zero Σ {}", sums[phase][1])];
        for n in [0usize, 2, 3, 4, 5] {
            if available[phase][n] != counted[phase] {
                parts.push(format!("{} unavailable ({} of {} targets)", names[n], available[phase][n], counted[phase]));
                continue;
            }
            let relation = if sums[phase][n] < sums[phase][1] { "<" } else if sums[phase][n] == sums[phase][1] { "=" } else { ">" };
            parts.push(format!("{} Σ {} {relation} zero's", names[n], sums[phase][n]));
        }
        parts.join("; ")
    };
    let segment_lines: Vec<String> = segments
        .iter()
        .map(|(start, sum, below, count, present)| {
            let marks: Vec<String> = (0..6)
                .filter(|&n| n != 1)
                .map(|n| {
                    if present[n] != *count {
                        format!("{} unavailable", names[n])
                    } else {
                        format!("{} below zero {}/{count}, Σ {} zero's", names[n], below[n], if sum[n] < sum[1] { "<" } else if sum[n] == sum[1] { "=" } else { ">" })
                    }
                })
                .collect();
            format!("from tick {start}: {}", marks.join(", "))
        })
        .collect();
    format!(
        "§learn ring {b}: {slots} slots; boundary: {boundary}; carriers over X: {over_bound}; training: {published} published ({strict} strict own-sample decreases), {refused} refused, {flat} nothing to descend; training targets {}: quiet (y = 0) {}; {}; below zero per reading {:?} of available {:?} ({names:?}); later targets {}: quiet {}; {}; below zero per reading {:?} of available {:?}; segments: {}; map frozen and checked; commit unchanged; total {} ms",
        counted[0],
        quiet[0],
        order(0),
        below_zero[0],
        available[0],
        counted[1],
        quiet[1],
        order(1),
        below_zero[1],
        available[1],
        segment_lines.join(" | "),
        started.elapsed().as_millis()
    )
}

/// Exact `W* = H Z⁻¹` with `W* Z = H` checked, or the Gram's rank and kernel where `Z` is singular (an exterior
/// diagnostic; never a predictor of the field).
fn hindsight_solve(z: &[Vec<Rat>], h: &[Vec<Rat>]) -> Result<Vec<Vec<Rat>>, String> {
    let n = z.len();
    let zm = ExactRatMatrix::shaped(n, n, z.to_vec()).unwrap();
    let rank = zm.rank().unwrap();
    match zm.inverse() {
        Ok(inverse) => {
            let hm = ExactRatMatrix::shaped(h.len(), n, h.to_vec()).unwrap();
            let star = hm.multiply(&inverse).unwrap();
            let star: Vec<Vec<Rat>> = (0..h.len()).map(|i| star.row(i).unwrap().to_vec()).collect();
            let check = ExactRatMatrix::shaped(h.len(), n, star.clone()).unwrap().multiply(&zm).unwrap();
            assert!((0..h.len()).all(|i| check.row(i).unwrap() == h[i].as_slice()), "W* Z = H");
            Ok(star)
        }
        Err(_) => {
            let kernel: Vec<String> = zm.kernel_basis().unwrap().iter().map(|v| format!("{v:?}")).collect();
            Err(format!("Gram SINGULAR, rank {rank} of {n}, kernel basis [{}]", kernel.join(", ")))
        }
    }
}

/// **The prequential test of the target face** (the LibriSpeech record §13; the source reviewer's acceptance
/// 059a1da8, items 1 to 6; Codex's fixed claim f3a5727b). The joined fixture on ring 12, pressure only, the
/// target face `TargetReceiving` (`H₀ = I`, the reader and the anchor chart at the last epoch bound) trained on
/// the first `train` arrivals. At the last training arrival's close the COMPLETE face is cloned: the frozen
/// branch holds that state; the continuing branch keeps receiving under the same law. On every arrival, in this
/// order:
/// 1. every prediction is staged from the held previous slot's carrier `f_k` and the pre-arrival states, BEFORE
///    the next pressure is consumed: the continuing face, the frozen face (later only), the online bounded map,
///    zero, the training hindsight `W*` (later only), persistence `R(s_k)` and the zero-pressure continuation
///    `R(F_L(s_k, r_k; 0))` (richer source observation; references only);
/// 2. the recorded refine consumes the pressure and the target `y_(k+1)` is read;
/// 3. every staged prediction is scored, `Φ = ½ eᵀGe + ½ vᵀGv − eᵀGv` checked exactly;
/// 4. only then do the learners take the arrival: in training the online map and the face; later, the
///    continuing face alone.
///
/// Every arrival is scored, including those refused or absorbed as statistics only; the continuing face's
/// publications, statistics-only absorptions and refusals are counted apart in training and later. The claim:
/// `Σ_later Φ_continuing < Σ_later Φ_frozen` (H1); the separate usefulness gate:
/// `Σ_later Φ_continuing < Σ_later Φ_zero`. The later passage is sequentially taught after each prediction, a
/// continuing prequential passage, not an untouched held-out evaluation. After the passage, an exterior in-sample
/// fixed linear optimum on the later pairs is solved and its objective read: a finite linear-fit comparison,
/// not a predictor and not a bound on the changing learner. The frozen branch is checked equal to its boundary
/// clone at the end. Per slot: elapsed time and the stage nanoseconds (staging, refine, scoring, learning).
fn prequential_pass(b: u32, samples: &[i16], train: usize, held: usize) -> String {
    use holonics::hnn::HnnError;
    use holonics::hnn::field::Current;
    use holonics::hnn::port::{ExecutionPort, Handle};
    use holonics::hnn::receiving::ReceivingPhases;
    use holonics::hnn::wave::{ModalReader, PhysicalCarrier, PhysicalReceiving, TargetReceiving};
    use holonics::hnn::{RecordingDeclaration, Reference};
    use num_traits::{Signed, Zero};
    const NAMES: [&str; 7] = ["continuing", "frozen", "online", "zero", "hindsight", "persistence", "free"];
    let started = Instant::now();
    let (field, theta, source) = joined_field(b);
    let current = Current::at_rest(&field);
    let phases = ReceivingPhases::declare(&field, &theta, &current, &field.receivers()[0]).unwrap();
    let reference = Reference::new(64, u64::MAX);
    let mut resident = reference.mount_with(&field, &current, theta).unwrap();
    let commit = resident.constitution().commit();
    assert_eq!(phases.junction_steps() - 1, 1, "ring {b}: one recorded tick per slot");
    let last = phases.last_epoch();
    let lattice = Lattice::new(STATE_LATTICE);
    let features = field.word_lattice().map(|w| w.transient()).expect("the field's word lattice");
    let t = ladder(b);
    let a = &t / integer(QUALITY);
    let width = field.ring(source).width();
    let identity = ExactRatMatrix::identity(width).unwrap();
    let material = ResonatorMaterial::new(identity.clone(), identity.scaled(&(integer(4) * (&a * &a + &t * &t))), ExactRatMatrix::zero(width, width).unwrap(), None).unwrap();
    let port_operands = ResonatorOperands::at_cut(source, &material, &(integer(1) / (integer(4) * &a)), &integer(1), None).unwrap();
    let reader = ModalReader::identity(&WavePort::at_rest(port_operands.clone(), 0).unwrap(), integer(1), integer(1), integer(1)).unwrap();
    let rows = reader.width();
    let pcm = Rat::new(BigInt::from(1), BigInt::from(1) << PCM as usize);
    let stream: Vec<Rat> = samples[..train + held].iter().map(|&s| Rat::from_integer(s.into()) * &pcm).collect();
    let wave = MatchedWave::new(port_operands.admittance().clone(), port_operands.hop().clone(), stream).unwrap();
    let bind = RecordingDeclaration { ring: source, coordinate: 0, lattice: Some(lattice) };
    let grain: u64 = 1 << PCM;
    let bound = field.ring(field.receivers()[0].ring).width() as u64;
    let zero_drive = vec![Rat::zero(); width];
    let mut online: Option<PhysicalReceiving> = None;
    let mut online_frozen: Option<PhysicalReceiving> = None;
    let mut continuing: Option<TargetReceiving> = None;
    let mut frozen: Option<TargetReceiving> = None;
    let mut frozen_check: Option<TargetReceiving> = None;
    let mut hindsight: Option<Vec<Vec<Rat>>> = None;
    let mut boundary = String::new();
    // Exterior moments: training (Z, H, Q) for the training W*, later (Zl, Hl, Ql) for the post-passage optimum.
    let mut moments: [(Vec<Vec<Rat>>, Vec<Vec<Rat>>, Vec<Vec<Rat>>); 2] = std::array::from_fn(|_| (Vec::new(), Vec::new(), vec![vec![Rat::zero(); rows]; rows]));
    // Per phase: the continuing face's publications, statistics-only absorptions, refusals.
    let mut face_counts = [[0usize; 3]; 2];
    let mut sums: [[Rat; 7]; 2] = std::array::from_fn(|_| std::array::from_fn(|_| Rat::zero()));
    let mut below_zero = [[0usize; 7]; 2];
    let mut available = [[0usize; 7]; 2];
    let mut counted = [0usize; 2];
    let mut quiet = [0usize; 2];
    let mut over_bound = 0usize;
    let mut first_later_equal: Option<bool> = None;
    let mut segments: Vec<(usize, [Rat; 7], [usize; 7], usize, [usize; 7])> = Vec::new();
    let mut previous: Option<(holonics::hnn::port::PendingId, holonics::hnn::BoundCarrier, holonics::hnn::word::RecordingCarry)> = None;
    let (mut from, mut slots) = (0usize, 0usize);
    while from + 1 <= train + held {
        let slot_started = Instant::now();
        // The arrival this slot's refine consumes is index `from`; its target is a training target iff from < train.
        let training = from < train;
        // [item 2] Stage every prediction BEFORE the pressure is consumed.
        let mut staged: Option<([Option<Vec<Rat>>; 7], Vec<Rat>, usize)> = None;
        if let Some((_, carrier, carry)) = &previous {
            let (epoch, f) = (*carrier.epochs.last().unwrap(), carrier.carriers.last().unwrap().clone());
            assert_eq!(epoch, last, "ring {b}: the slot's last epoch is the phases' last");
            let w = online.get_or_insert_with(|| PhysicalReceiving::carried(rows, f.len(), grain, bound).unwrap());
            let face = continuing.get_or_insert_with(|| TargetReceiving::founded(&reader, (phases.ring(), last), f.len(), 0, grain, bound, features, lattice).unwrap());
            for phase in 0..2 {
                if moments[phase].0.is_empty() {
                    moments[phase].0 = vec![vec![Rat::zero(); f.len()]; f.len()];
                    moments[phase].1 = vec![vec![Rat::zero(); f.len()]; rows];
                }
            }
            if !training && frozen.is_none() {
                // [item 1] The boundary: the complete face cloned; the online map frozen; the training W* solved.
                frozen = Some(face.clone());
                frozen_check = Some(face.clone());
                online_frozen = Some(w.clone());
                let (z, h, q) = &moments[0];
                let objective_zero = objective(&reader, &vec![vec![Rat::zero(); f.len()]; rows], z, h, q);
                let (total, data) = face.objectives(&reader).unwrap();
                let face_population = objective(&reader, face.map(), z, h, q);
                let solve_started = Instant::now();
                boundary = match hindsight_solve(z, h) {
                    Ok(star) => {
                        let objective_star = objective(&reader, &star, z, h, q);
                        hindsight = Some(star);
                        format!("training W* solved ({} ns), its training objective {objective_star}", solve_started.elapsed().as_nanos())
                    }
                    Err(singular) => format!("{singular}: training W* omitted"),
                };
                boundary = format!(
                    "{boundary}; zero's {objective_zero}; the face at the boundary: published {}, held {}, refused {}, absorbed {}, absorbed-data J {total} (on data {data}, the prior's contribution {}), its training-population objective over all arrived pairs {face_population}",
                    face_counts[0][0], face_counts[0][1], face_counts[0][2], face.prior_and_absorbed().1, &total - &data
                );
                // The first later target is `from + 1` (one-based, as the slot lines print it); `from` is the
                // pressure index the next refine consumes (Codex's source acceptance 78a32dec, item 2).
                println!("§prequential ring {b}: boundary before target {} (pressure index {from}): {boundary}", from + 1);
            }
            let persistence = reader.read(carry.state()).unwrap();
            let free_step = port_operands.step(carry.ticks(), &zero_drive, carry.state(), carry.remainders(), Some(&lattice)).unwrap();
            let free = reader.read([&free_step.state[0], &free_step.state[1]]).unwrap();
            let predictions: [Option<Vec<Rat>>; 7] = [
                Some(face.predict(&reader, &f).unwrap()),
                frozen.as_ref().map(|frozen| frozen.predict(&reader, &f).unwrap()),
                Some(w.predict(&f).unwrap()),
                Some(vec![Rat::zero(); rows]),
                hindsight.as_ref().map(|star| star.iter().map(|row| dot(row, &f)).collect()),
                Some(persistence),
                Some(free),
            ];
            if !training && first_later_equal.is_none() {
                first_later_equal = Some(predictions[0] == predictions[1]);
            }
            let norm: Rat = f.iter().map(Signed::abs).sum();
            over_bound += usize::from(norm > Rat::from_integer(bound.into()));
            staged = Some((predictions, f, epoch));
        }
        let stage_ns = slot_started.elapsed().as_nanos();
        // The pressure is consumed; the target becomes readable.
        let refine_started = Instant::now();
        let (id, _) = reference.refine_recorded(&mut resident, &phases, &wave, from, (from == 0).then_some(bind)).unwrap();
        let refine_ns = refine_started.elapsed().as_nanos();
        from += 1;
        slots += 1;
        let y = reader.read(resident.recording().unwrap().state()).unwrap();
        let (mut score_ns, mut learn_ns) = (0u128, 0u128);
        let mut note = String::new();
        if let (Some((predictions, f, epoch)), Some((held_id, _, _))) = (staged, previous.take()) {
            let score_started = Instant::now();
            let phase = usize::from(!training);
            // [item 3] Score every staged prediction on this arrival, the three-term identity exact.
            let free = predictions[6].clone().unwrap();
            let v: Vec<Rat> = y.iter().zip(&free).map(|(p, c)| p - c).collect();
            let vv = half_quadratic(&reader, &v);
            let gv = reader.metric(&v).unwrap();
            let mut phis: [Option<Rat>; 7] = std::array::from_fn(|_| None);
            let mut readings = Vec::new();
            for (n, prediction) in predictions.iter().enumerate() {
                let Some(p) = prediction else { continue };
                let r: Vec<Rat> = p.iter().zip(&y).map(|(a, c)| a - c).collect();
                let phi = half_quadratic(&reader, &r);
                let e: Vec<Rat> = p.iter().zip(&free).map(|(a, c)| a - c).collect();
                let cross = -dot(&e, &gv);
                let ee = half_quadratic(&reader, &e);
                assert_eq!(phi, &ee + &vv + &cross, "ring {b}: target {from}: the {} reading's three-term identity", NAMES[n]);
                readings.push(format!("{} Φ {phi} (½eGe {ee}, cross {cross})", NAMES[n]));
                phis[n] = Some(phi);
            }
            // The shared forced term ½vᵀGv of this target, printed once (78a32dec, item 3).
            readings.insert(0, format!("½vGv {vv}"));
            let zero_phi = phis[3].clone().unwrap();
            counted[phase] += 1;
            quiet[phase] += usize::from(zero_phi.is_zero());
            for n in 0..7 {
                if let Some(phi) = &phis[n] {
                    sums[phase][n] += phi;
                    below_zero[phase][n] += usize::from(*phi < zero_phi);
                    available[phase][n] += 1;
                }
            }
            if !training {
                let index = (from - train - 1) / 2000;
                if segments.len() <= index {
                    segments.push((from, std::array::from_fn(|_| Rat::zero()), [0; 7], 0, [0; 7]));
                }
                let segment = &mut segments[index];
                segment.3 += 1;
                for n in 0..7 {
                    if let Some(phi) = &phis[n] {
                        segment.1[n] += phi;
                        segment.2[n] += usize::from(*phi < zero_phi);
                        segment.4[n] += 1;
                    }
                }
            }
            // Exterior moments of this pair, by phase.
            let (z, h, q) = &mut moments[phase];
            for i in 0..f.len() {
                for k in 0..f.len() {
                    z[i][k] += &f[i] * &f[k];
                }
            }
            for i in 0..rows {
                for k in 0..f.len() {
                    h[i][k] += &y[i] * &f[k];
                }
                for k in 0..rows {
                    q[i][k] += &y[i] * &y[k];
                }
            }
            score_ns = score_started.elapsed().as_nanos();
            // [item 4] Only now do the learners take the arrival.
            let learn_started = Instant::now();
            if training {
                let w = online.as_mut().unwrap();
                match reference.step_physical_receiving(&resident, &held_id, epoch, PhysicalCarrier::Anchor, w, &reader, &y) {
                    Ok(_) | Err(HnnError::CarriedStepRaises { .. }) => {}
                    Err(other) => panic!("ring {b}: the online map: {other:?}"),
                }
            }
            let face = continuing.as_mut().unwrap();
            let outcome = match reference.step_target_receiving(&resident, &held_id, epoch, face, &reader, &y) {
                Ok(step) if step.moved => {
                    face_counts[phase][0] += 1;
                    format!("continuing face published: absorbed-data J {} → {}, stepped {}, clock {}, statistics bits {}, chart bits {}", step.before, step.after, step.stepped, step.clock, step.statistic_bits, step.chart_bits)
                }
                Ok(step) => {
                    face_counts[phase][1] += 1;
                    format!("continuing face statistics-only ({})", step.absorbed)
                }
                Err(HnnError::CarriedStepRaises { before, carried, .. }) => {
                    face_counts[phase][2] += 1;
                    format!("continuing face refused whole: {before} → {carried}")
                }
                Err(other) => panic!("ring {b}: the continuing face: {other:?}"),
            };
            readings.push(outcome);
            learn_ns = learn_started.elapsed().as_nanos();
            reference.discard(&mut resident, Handle::Pending(held_id)).unwrap();
            note = readings.join("; ");
        }
        let carry_now = resident.recording().cloned().unwrap();
        previous = Some((id, reference.receiving_carrier(&resident, &id).unwrap(), carry_now));
        assert_eq!(resident.constitution().commit(), commit, "ring {b}: no field or ring material moves");
        println!(
            "§prequential ring {b}: slot {slots}, target {from}: stage {stage_ns} ns, refine {refine_ns} ns, score {score_ns} ns, learn {learn_ns} ns, {} ms; {note}",
            started.elapsed().as_millis()
        );
    }
    // [item 4] The frozen branch is its boundary clone; the online map stayed frozen too.
    assert_eq!(frozen, frozen_check, "ring {b}: the frozen face is unchanged across the later passage");
    if let (Some(at_boundary), Some(w)) = (&online_frozen, &online) {
        assert_eq!(at_boundary, w, "ring {b}: the online map is unchanged across the later passage");
    }
    // [item 5] The exterior post-passage in-sample optimum on the later pairs.
    let (zl, hl, ql) = &moments[1];
    let later_zero = objective(&reader, &vec![vec![Rat::zero(); zl.len()]; rows], zl, hl, ql);
    let later_fit = match hindsight_solve(zl, hl) {
        Ok(star) => format!("in-sample W*_later objective {} against zero's {later_zero} (a finite linear-fit comparison, not a predictor)", objective(&reader, &star, zl, hl, ql)),
        Err(singular) => format!("{singular}: W*_later unavailable"),
    };
    let gate = |a: &Rat, b: &Rat| if a < b { "<" } else if a == b { "=" } else { ">" };
    let segment_lines: Vec<String> = segments
        .iter()
        .map(|(start, sum, below, count, present)| {
            let marks: Vec<String> = (0..7)
                .filter(|&n| n != 3)
                .map(|n| if present[n] != *count { format!("{} unavailable", NAMES[n]) } else { format!("{} below zero {}/{count}, Σ {} zero's", NAMES[n], below[n], gate(&sum[n], &sum[3])) })
                .collect();
            format!("from target {start}: continuing Σ {} frozen's; {}", gate(&sum[0], &sum[1]), marks.join(", "))
        })
        .collect();
    let totals = |phase: usize| -> String {
        (0..7)
            .map(|n| if available[phase][n] != counted[phase] { format!("{} unavailable ({} of {})", NAMES[n], available[phase][n], counted[phase]) } else { format!("{} Σ {}", NAMES[n], sums[phase][n]) })
            .collect::<Vec<_>>()
            .join("; ")
    };
    format!(
        "§prequential ring {b}: {slots} slots; boundary: {boundary}; first later predictions of the two branches equal: {first_later_equal:?}; carriers over X: {over_bound}; continuing face per phase [published, statistics-only, refused]: training {:?}, later {:?}; training targets {} (quiet {}): {}; below zero {:?}; later targets {} (quiet {}): {}; below zero {:?}; H1 Σ_later continuing {} Σ_later frozen; usefulness Σ_later continuing {} Σ_later zero; segments: {}; {later_fit}; frozen branch and online map checked unchanged; commit unchanged; total {} ms",
        face_counts[0],
        face_counts[1],
        counted[0],
        quiet[0],
        totals(0),
        below_zero[0],
        counted[1],
        quiet[1],
        totals(1),
        below_zero[1],
        gate(&sums[1][0], &sums[1][1]),
        gate(&sums[1][0], &sums[1][3]),
        segment_lines.join(" | "),
        started.elapsed().as_millis()
    )
}

/// **The recorded news face** (the LibriSpeech record §14; Codex's consumer 989b4a18, fixed by the parent). The
/// joined fixture on ring 12, pressure only, the same opening, carrier, reader, prior, lattices and carry schedule
/// as the prequential test. A target face `TargetReceiving` receives the news `v = y − y_free` under its unchanged
/// law, where `y_free` is the recording ring's own zero-drive prospect, staged natively from the pending's kept
/// read ([`Reference::recorded_prospect`]); its prediction is `y_free + W f`, a face of the declared richer family
/// `{s, r} ∪ {f}`. At the last training arrival's close the complete face is cloned: the frozen branch holds; the
/// continuing branch keeps receiving. On every arrival, in this order:
/// 1. the prospect is staged and both faces' predictions are read from it BEFORE the next pressure is consumed;
/// 2. the recorded refine consumes the pressure; the arrival (clock `+1`, same origin) gives `y` and `v`;
/// 3. every staged prediction is scored against `y`, including arrivals the face refuses or absorbs as statistics
///    only: `Φ = ½(v − n)ᵀG(v − n) = ½nᵀGn − nᵀGv + ½vᵀGv`, free's `Φ = ½vᵀGv`;
/// 4. only then does the continuing face take the arrival.
///
/// The gates, separate: benefit over the matched FREE baseline, `Σ_later Φ_continuing < Σ_later Φ_free`, i.e.
/// `Σ_later (½nᵀGn − nᵀGv) < 0`; and continuation learning, `Σ_later Φ_continuing < Σ_later Φ_frozen`. Nothing is
/// credited against zero. After the passage, an exterior in-sample fixed linear fit of `v` from `f` on the later
/// pairs is solved and read beside free: a finite linear-fit comparison, never a predictor. Per slot: the stage
/// nanoseconds, the series terms, the residual vectors `v − n`, the arrival's outcome, and the continuing face's
/// remainder centre `r f` and release radius `(u/2)·Σ2^(−k)·‖f‖₁` at the staged map, with its clock, apart (an upper
/// enclosure relative to the executed updates, not a floor). The published step certifies the cumulative `J` over
/// the absorbed arrivals; the scored own-arrival `Φ` may rise.
fn news_pass(b: u32, samples: &[i16], train: usize, held: usize, heldout: Option<&[i16]>) -> String {
    use holonics::hnn::HnnError;
    use holonics::hnn::field::Current;
    use holonics::hnn::port::{ExecutionPort, Handle};
    use holonics::hnn::receiving::ReceivingPhases;
    use holonics::hnn::wave::{ModalReader, TargetReceiving};
    use holonics::hnn::{RecordingDeclaration, Reference};
    use num_traits::{Signed, Zero};
    const NAMES: [&str; 3] = ["continuing", "frozen", "free"];
    let started = Instant::now();
    let (field, theta, source) = joined_field(b);
    let current = Current::at_rest(&field);
    let phases = ReceivingPhases::declare(&field, &theta, &current, &field.receivers()[0]).unwrap();
    let reference = Reference::new(64, u64::MAX);
    let mut resident = reference.mount_with(&field, &current, theta).unwrap();
    let commit = resident.constitution().commit();
    assert_eq!(phases.junction_steps() - 1, 1, "ring {b}: one recorded tick per slot");
    let last = phases.last_epoch();
    let lattice = Lattice::new(STATE_LATTICE);
    let features = field.word_lattice().map(|w| w.transient()).expect("the field's word lattice");
    let t = ladder(b);
    let a = &t / integer(QUALITY);
    let width = field.ring(source).width();
    let identity = ExactRatMatrix::identity(width).unwrap();
    let material = ResonatorMaterial::new(identity.clone(), identity.scaled(&(integer(4) * (&a * &a + &t * &t))), ExactRatMatrix::zero(width, width).unwrap(), None).unwrap();
    let port_operands = ResonatorOperands::at_cut(source, &material, &(integer(1) / (integer(4) * &a)), &integer(1), None).unwrap();
    let reader = ModalReader::identity(&WavePort::at_rest(port_operands.clone(), 0).unwrap(), integer(1), integer(1), integer(1)).unwrap();
    let rows = reader.width();
    let pcm = Rat::new(BigInt::from(1), BigInt::from(1) << PCM as usize);
    let stream: Vec<Rat> = samples[..train + held].iter().map(|&s| Rat::from_integer(s.into()) * &pcm).collect();
    let wave = MatchedWave::new(port_operands.admittance().clone(), port_operands.hop().clone(), stream).unwrap();
    let bind = RecordingDeclaration { ring: source, coordinate: 0, lattice: Some(lattice) };
    let grain: u64 = 1 << PCM;
    let bound = field.ring(field.receivers()[0].ring).width() as u64;
    let mut continuing: Option<TargetReceiving> = None;
    let mut frozen: Option<TargetReceiving> = None;
    let mut frozen_check: Option<TargetReceiving> = None;
    // Exterior later moments (Σ f fᵀ, Σ v fᵀ, Σ v vᵀ) for the post-passage fit; never an input.
    let (mut zl, mut hl, mut ql): (Vec<Vec<Rat>>, Vec<Vec<Rat>>, Vec<Vec<Rat>>) = (Vec::new(), Vec::new(), vec![vec![Rat::zero(); rows]; rows]);
    let mut face_counts = [[0usize; 3]; 2];
    // Per phase, per reading: ΣΦ; per face: Σ ½nᵀGn and Σ nᵀGv.
    let mut sums: [[Rat; 3]; 2] = std::array::from_fn(|_| std::array::from_fn(|_| Rat::zero()));
    let mut energy: [[Rat; 2]; 2] = std::array::from_fn(|_| std::array::from_fn(|_| Rat::zero()));
    let mut pairing: [[Rat; 2]; 2] = std::array::from_fn(|_| std::array::from_fn(|_| Rat::zero()));
    let mut below_free = [[0usize; 2]; 2];
    let mut available = [[0usize; 3]; 2];
    let mut counted = [0usize; 2];
    let (mut quiet, mut over_bound, mut off_lattice) = ([0usize; 2], 0usize, 0usize);
    let mut first_later_equal: Option<bool> = None;
    let mut segments: Vec<(usize, [Rat; 3], [usize; 2], usize)> = Vec::new();
    // The releases in PCM units: Σ(ŝ − s)² per face, Σ s² (silence, free's release), Σ(s − s_prev)² (an exterior foil).
    let (mut pcm_error, mut pcm_silence, mut pcm_previous) = ([[0i64; 2]; 2], [0i64; 2], [0i64; 2]);
    let mut pcm_unreachable: [[Rat; 2]; 2] = std::array::from_fn(|_| std::array::from_fn(|_| Rat::zero()));
    let mut widest = 0i64;
    let mut previous: Option<holonics::hnn::port::PendingId> = None;
    let (mut from, mut slots) = (0usize, 0usize);
    while from + 1 <= train + held {
        let slot_started = Instant::now();
        let training = from < train;
        let mut project_ns = 0u128;
        // [1] Stage the prospect and both predictions BEFORE the pressure is consumed.
        let mut staged = None;
        if let Some(held_id) = &previous {
            let prospect = reference.recorded_prospect(&resident, held_id, last, &reader).unwrap();
            let face = continuing.get_or_insert_with(|| TargetReceiving::founded(&reader, (phases.ring(), last), prospect.carrier().len(), 0, grain, bound, features, lattice).unwrap());
            if !training && frozen.is_none() {
                frozen = Some(face.clone());
                frozen_check = Some(face.clone());
                zl = vec![vec![Rat::zero(); prospect.carrier().len()]; prospect.carrier().len()];
                hl = vec![vec![Rat::zero(); prospect.carrier().len()]; rows];
                println!("§news ring {b}: boundary before target {} (pressure index {from}): the face cloned whole; published {}, statistics-only {}, refused {}", from + 1, face_counts[0][0], face_counts[0][1], face_counts[0][2]);
            }
            let corrections: [Option<Vec<Rat>>; 2] = [Some(prospect.correction(face).unwrap()), frozen.as_ref().map(|frozen| prospect.correction(frozen).unwrap())];
            if !training && first_later_equal.is_none() {
                first_later_equal = Some(corrections[0] == corrections[1]);
            }
            let norm: Rat = prospect.carrier().iter().map(Signed::abs).sum();
            over_bound += usize::from(norm > Rat::from_integer(bound.into()));
            // The continuing face's remainder centre r f and release radius (u/2)·Σ2^(−k)·‖f‖₁ at the staged map,
            // apart: an upper enclosure relative to the executed updates, never a floor (Codex's review d55288f2).
            let carrier = face.carrier();
            let f = prospect.carrier();
            let centre: Vec<String> = (0..rows).map(|i| (0..f.len()).map(|j| carrier.remainder(i * f.len() + j) * &f[j]).sum::<Rat>().to_string()).collect();
            let radius = carrier.lattice().unit() / integer(2) * carrier.release_budget() * &norm;
            let enclosure = format!("staged remainder centre [{}], release radius {radius} (map clock {})", centre.join(", "), carrier.clock());
            // The certified projections of both corrections, staged before the pressure is consumed (record §15),
            // timed apart from the rest of the staging.
            let project_started = Instant::now();
            let releases: [Option<holonics::hnn::PressureProjection>; 2] = [
                Some(prospect.project_pressure(face, Lattice::new(PCM), (-(1i64 << PCM), (1i64 << PCM) - 1), 1u64 << (PCM + 1)).unwrap()),
                frozen.as_ref().map(|frozen| prospect.project_pressure(frozen, Lattice::new(PCM), (-(1i64 << PCM), (1i64 << PCM) - 1), 1u64 << (PCM + 1)).unwrap()),
            ];
            project_ns = project_started.elapsed().as_nanos();
            staged = Some((prospect, corrections, norm, enclosure, releases));
        }
        let stage_ns = slot_started.elapsed().as_nanos();
        let refine_started = Instant::now();
        let (id, _) = reference.refine_recorded(&mut resident, &phases, &wave, from, (from == 0).then_some(bind)).unwrap();
        let refine_ns = refine_started.elapsed().as_nanos();
        from += 1;
        slots += 1;
        let (mut score_ns, mut learn_ns) = (0u128, 0u128);
        let mut note = String::new();
        if let (Some((prospect, corrections, norm, enclosure, releases)), Some(held_id)) = (&staged, previous.take()) {
            let score_started = Instant::now();
            let phase = usize::from(!training);
            // [2] The arrival: one recorded hop of the prospect's own origin.
            let arrival = reference.recorded_arrival(&resident, prospect).unwrap();
            let v = arrival.news().to_vec();
            let on_lattice = v.iter().all(|x| lattice.contains(x));
            off_lattice += usize::from(!on_lattice);
            // [3] Score every staged prediction on this arrival.
            let vv = half_quadratic(&reader, &v);
            let gv = reader.metric(&v).unwrap();
            let mut readings = vec![format!("½vGv {vv}"), format!("‖f‖₁ {norm}, v on 2^(−{STATE_LATTICE}) {on_lattice}"), enclosure.clone()];
            let mut phis: [Option<Rat>; 3] = [None, None, Some(vv.clone())];
            for (n, correction) in corrections.iter().enumerate() {
                let Some(c) = correction else { continue };
                let nn = half_quadratic(&reader, c);
                let ng = dot(c, &gv);
                let residual: Vec<Rat> = v.iter().zip(c).map(|(x, y)| x - y).collect();
                let phi = half_quadratic(&reader, &residual);
                assert_eq!(phi, &nn - &ng + &vv, "ring {b}: target {from}: the {} news series", NAMES[n]);
                let residual: Vec<String> = residual.iter().map(ToString::to_string).collect();
                readings.push(format!("{} Φ {phi} (½nGn {nn}, nGv {ng}; residual [{}])", NAMES[n], residual.join(", ")));
                energy[phase][n] += &nn;
                pairing[phase][n] += &ng;
                below_free[phase][n] += usize::from(phi < vv);
                phis[n] = Some(phi);
            }
            // The releases scored against the actual sample in PCM units, exact integers.
            let actual = i64::from(samples[from - 1]);
            let previous_sample = i64::from(samples[from - 2]);
            pcm_silence[phase] += actual * actual;
            pcm_previous[phase] += (actual - previous_sample) * (actual - previous_sample);
            for (n, release) in releases.iter().enumerate() {
                let Some(release) = release else { continue };
                let error = release.index - actual;
                pcm_error[phase][n] += error * error;
                pcm_unreachable[phase][n] += half_quadratic(&reader, &release.unreachable);
                widest = widest.max(release.window.1 - release.window.0 + 1);
                readings.push(format!("{} release {} (actual {actual}; window [{}, {}], Φ_c {})", NAMES[n], release.index, release.window.0, release.window.1, release.phi));
            }
            counted[phase] += 1;
            quiet[phase] += usize::from(vv.is_zero());
            for n in 0..3 {
                if let Some(phi) = &phis[n] {
                    sums[phase][n] += phi;
                    available[phase][n] += 1;
                }
            }
            if !training {
                let index = (from - train - 1) / 2000;
                if segments.len() <= index {
                    segments.push((from, std::array::from_fn(|_| Rat::zero()), [0; 2], 0));
                }
                let segment = &mut segments[index];
                segment.3 += 1;
                for n in 0..3 {
                    if let Some(phi) = &phis[n] {
                        segment.1[n] += phi;
                    }
                }
                for n in 0..2 {
                    if let Some(phi) = &phis[n] {
                        segment.2[n] += usize::from(*phi < vv);
                    }
                }
                let f = prospect.carrier();
                for i in 0..f.len() {
                    for k in 0..f.len() {
                        zl[i][k] += &f[i] * &f[k];
                    }
                }
                for i in 0..rows {
                    for k in 0..f.len() {
                        hl[i][k] += &v[i] * &f[k];
                    }
                    for k in 0..rows {
                        ql[i][k] += &v[i] * &v[k];
                    }
                }
            }
            score_ns = score_started.elapsed().as_nanos();
            // [4] Only now does the continuing face take the arrival.
            let learn_started = Instant::now();
            let face = continuing.as_mut().unwrap();
            let outcome = match arrival.deposit(face) {
                Ok(step) if step.moved => {
                    face_counts[phase][0] += 1;
                    format!("continuing face published: absorbed-data J {} → {}, stepped {}, clock {}, statistics bits {}, chart bits {}", step.before, step.after, step.stepped, step.clock, step.statistic_bits, step.chart_bits)
                }
                Ok(step) => {
                    face_counts[phase][1] += 1;
                    format!("continuing face statistics-only ({})", step.absorbed)
                }
                Err(HnnError::CarriedStepRaises { before, carried, .. }) => {
                    face_counts[phase][2] += 1;
                    format!("continuing face refused whole: {before} → {carried}")
                }
                Err(other) => panic!("ring {b}: the continuing face: {other:?}"),
            };
            readings.push(outcome);
            learn_ns = learn_started.elapsed().as_nanos();
            reference.discard(&mut resident, Handle::Pending(held_id)).unwrap();
            note = readings.join("; ");
        }
        previous = Some(id);
        assert_eq!(resident.constitution().commit(), commit, "ring {b}: no field or ring material moves");
        println!(
            "§news ring {b}: slot {slots}, target {from}: stage {stage_ns} ns (projection {project_ns} ns), refine {refine_ns} ns, score {score_ns} ns, learn {learn_ns} ns, {} ms; {note}",
            started.elapsed().as_millis()
        );
    }
    assert_eq!(frozen, frozen_check, "ring {b}: the frozen face is unchanged across the later passage");
    let later_fit = match hindsight_solve(&zl, &hl) {
        Ok(star) => format!("in-sample W*_later news objective {} against free's {} (a finite linear-fit comparison, not a predictor)", objective(&reader, &star, &zl, &hl, &ql), sums[1][2]),
        Err(singular) => format!("{singular}: W*_later unavailable (incomplete; not evidence that no better fit exists)"),
    };
    let gate = |a: &Rat, b: &Rat| if a < b { "<" } else if a == b { "=" } else { ">" };
    let difference = |phase: usize, n: usize| &sums[phase][n] - &sums[phase][2];
    let rate = |phase: usize, n: usize| if sums[phase][2].is_zero() { "free's sum is zero: difference only".to_string() } else { (&sums[phase][n] / &sums[phase][2]).to_string() };
    let phase_line = |phase: usize, label: &str| -> String {
        let mut parts = vec![format!("{label} targets {} (quiet {})", counted[phase], quiet[phase]), format!("free Σ {}", sums[phase][2])];
        for n in 0..2 {
            if available[phase][n] == counted[phase] {
                parts.push(format!(
                    "{} Σ {} (Σ½nGn {}, ΣnGv {}; minus free's {}, over free's {}; below free {}/{})",
                    NAMES[n], sums[phase][n], energy[phase][n], pairing[phase][n], difference(phase, n), rate(phase, n), below_free[phase][n], counted[phase]
                ));
            } else {
                parts.push(format!("{} unavailable ({} of {})", NAMES[n], available[phase][n], counted[phase]));
            }
        }
        parts.join("; ")
    };
    let segment_lines: Vec<String> = segments
        .iter()
        .map(|(start, sum, below, count)| format!("from target {start}: continuing Σ {} free's, Σ {} frozen's; below free continuing {}/{count}, frozen {}/{count}", gate(&sum[0], &sum[2]), gate(&sum[0], &sum[1]), below[0], below[1]))
        .collect();
    let pcm_line = |phase: usize, label: &str| -> String {
        format!(
            "{label} releases in PCM units: Σ(ŝ − s)² continuing {}, frozen {}; Σ s² (silence, free's release) {}; Σ(s − s_prev)² (exterior foil) {}; Σ½|n − v_c(ŝ)|²_G continuing {}, frozen {}",
            pcm_error[phase][0], if available[phase][1] == counted[phase] { pcm_error[phase][1].to_string() } else { "unavailable".to_string() }, pcm_silence[phase], pcm_previous[phase], pcm_unreachable[phase][0], pcm_unreachable[phase][1]
        )
    };
    let igate = |a: i64, b: i64| if a < b { "<" } else if a == b { "=" } else { ">" };
    // The held speaker, read separately: a fresh resident at rest (source and listener), both faces frozen.
    if let (Some(utterance), Some(early), Some(last)) = (heldout, frozen.as_ref(), continuing.as_ref()) {
        println!("{}", held_pass(b, utterance, [last, early]));
    }
    format!(
        "§news ring {b}: {slots} slots; first later predictions of the two branches equal: {first_later_equal:?}; carriers over X: {over_bound}; news off the target lattice: {off_lattice}; continuing face per phase [published, statistics-only, refused]: training {:?}, later {:?}; {}; {}; BENEFIT Σ_later continuing {} Σ_later free; CONTINUATION Σ_later continuing {} Σ_later frozen; {}; {}; RELEASE-BENEFIT Σ_later(ŝ_c − s)² {} Σ_later s²; RELEASE-CONTINUATION Σ_later(ŝ_c − s)² {} Σ_later(ŝ_f − s)²; widest release window {widest}; segments: {}; {later_fit}; frozen branch checked unchanged; commit unchanged; total {} ms",
        face_counts[0],
        face_counts[1],
        phase_line(0, "training"),
        phase_line(1, "later"),
        gate(&sums[1][0], &sums[1][2]),
        gate(&sums[1][0], &sums[1][1]),
        pcm_line(0, "training"),
        pcm_line(1, "later"),
        igate(pcm_error[1][0], pcm_silence[1]),
        igate(pcm_error[1][0], pcm_error[1][1]),
        segment_lines.join(" | "),
        started.elapsed().as_millis()
    )
}

/// **The held speaker, read without deposition** (the LibriSpeech record §15; Codex's corrections 3d6ef44f, dfe6d219:
/// no deposit on dev-clean). An AT-REST TRANSFER PROBE: a fresh resident of the same field and constitution receives
/// the held utterance from rest (the source ring and the listener both at rest; no current, moment or carry crosses
/// utterances). It is not the programme's continuing listener (§2 item 5) and no retention quotient of a discarded
/// current; agent-inferred reason: the local close/reopen/new-recording source join that would keep the listener is
/// not built, and this is the lawful finite comparison available now. The complete frozen faces cross, admitted by
/// their own chart and reader checks at every correction and release. Two faces trained on
/// the development recording are read FROZEN on every arrival: the final face after all of its passage, and its clone
/// at the end of training; the matched free continuation beside them. Each prospect is staged and both releases are
/// chosen before the pressure is consumed; nothing is deposited, and both faces are checked unchanged at the close.
/// The gates, separate and fixed before the read: HELD-BENEFIT `Σ Φ_final < Σ Φ_free`; HELD-RELEASE
/// `Σ(ŝ_final − s)² < Σ s²`; the final against the earlier face is reported as an ordering, not a gate.
fn held_pass(b: u32, samples: &[i16], faces: [&holonics::hnn::wave::TargetReceiving; 2]) -> String {
    use holonics::hnn::field::Current;
    use holonics::hnn::port::{ExecutionPort, Handle};
    use holonics::hnn::receiving::ReceivingPhases;
    use holonics::hnn::wave::ModalReader;
    use holonics::hnn::{RecordingDeclaration, Reference};
    use num_traits::Zero;
    const NAMES: [&str; 3] = ["final", "early", "free"];
    let started = Instant::now();
    let kept = [faces[0].clone(), faces[1].clone()];
    let (field, theta, source) = joined_field(b);
    let current = Current::at_rest(&field);
    let phases = ReceivingPhases::declare(&field, &theta, &current, &field.receivers()[0]).unwrap();
    let reference = Reference::new(64, u64::MAX);
    let mut resident = reference.mount_with(&field, &current, theta).unwrap();
    let commit = resident.constitution().commit();
    let last = phases.last_epoch();
    let t = ladder(b);
    let a = &t / integer(QUALITY);
    let width = field.ring(source).width();
    let identity = ExactRatMatrix::identity(width).unwrap();
    let material = ResonatorMaterial::new(identity.clone(), identity.scaled(&(integer(4) * (&a * &a + &t * &t))), ExactRatMatrix::zero(width, width).unwrap(), None).unwrap();
    let port_operands = ResonatorOperands::at_cut(source, &material, &(integer(1) / (integer(4) * &a)), &integer(1), None).unwrap();
    let reader = ModalReader::identity(&WavePort::at_rest(port_operands.clone(), 0).unwrap(), integer(1), integer(1), integer(1)).unwrap();
    let pcm = Rat::new(BigInt::from(1), BigInt::from(1) << PCM as usize);
    let stream: Vec<Rat> = samples.iter().map(|&s| Rat::from_integer(s.into()) * &pcm).collect();
    let wave = MatchedWave::new(port_operands.admittance().clone(), port_operands.hop().clone(), stream).unwrap();
    let bind = RecordingDeclaration { ring: source, coordinate: 0, lattice: Some(Lattice::new(STATE_LATTICE)) };
    let admitted = (-(1i64 << PCM), (1i64 << PCM) - 1);
    let mut sums: [Rat; 3] = std::array::from_fn(|_| Rat::zero());
    let mut energy: [Rat; 2] = std::array::from_fn(|_| Rat::zero());
    let mut pairing: [Rat; 2] = std::array::from_fn(|_| Rat::zero());
    let mut below_free = [0usize; 2];
    let (mut pcm_error, mut pcm_silence, mut pcm_previous) = ([0i64; 2], 0i64, 0i64);
    let mut widest = 0i64;
    let mut counted = 0usize;
    let mut previous: Option<holonics::hnn::port::PendingId> = None;
    for from in 0..samples.len() {
        let slot_started = Instant::now();
        let mut staged = None;
        let mut project_ns = 0u128;
        if let Some(held_id) = &previous {
            let prospect = reference.recorded_prospect(&resident, held_id, last, &reader).unwrap();
            let corrections = [prospect.correction(faces[0]).unwrap(), prospect.correction(faces[1]).unwrap()];
            let project_started = Instant::now();
            let releases = [
                prospect.project_pressure(faces[0], Lattice::new(PCM), admitted, 1u64 << (PCM + 1)).unwrap(),
                prospect.project_pressure(faces[1], Lattice::new(PCM), admitted, 1u64 << (PCM + 1)).unwrap(),
            ];
            project_ns = project_started.elapsed().as_nanos();
            staged = Some((prospect, corrections, releases));
        }
        let stage_ns = slot_started.elapsed().as_nanos();
        let refine_started = Instant::now();
        let (id, _) = reference.refine_recorded(&mut resident, &phases, &wave, from, (from == 0).then_some(bind)).unwrap();
        let refine_ns = refine_started.elapsed().as_nanos();
        let score_started = Instant::now();
        let mut note = String::new();
        if let (Some((prospect, corrections, releases)), Some(held_id)) = (&staged, previous.take()) {
            let arrival = reference.recorded_arrival(&resident, prospect).unwrap();
            let v = arrival.news().to_vec();
            let vv = half_quadratic(&reader, &v);
            let gv = reader.metric(&v).unwrap();
            let mut readings = vec![format!("½vGv {vv}")];
            for (n, c) in corrections.iter().enumerate() {
                let nn = half_quadratic(&reader, c);
                let ng = dot(c, &gv);
                let residual: Vec<Rat> = v.iter().zip(c).map(|(x, y)| x - y).collect();
                let phi = half_quadratic(&reader, &residual);
                assert_eq!(phi, &nn - &ng + &vv, "ring {b}: held target {from}: the {} news series", NAMES[n]);
                energy[n] += &nn;
                pairing[n] += &ng;
                below_free[n] += usize::from(phi < vv);
                sums[n] += &phi;
                let residual: Vec<String> = residual.iter().map(ToString::to_string).collect();
                readings.push(format!("{} Φ {phi} (½nGn {nn}, nGv {ng}; residual [{}])", NAMES[n], residual.join(", ")));
            }
            sums[2] += &vv;
            let actual = i64::from(samples[from]);
            let previous_sample = i64::from(samples[from - 1]);
            pcm_silence += actual * actual;
            pcm_previous += (actual - previous_sample) * (actual - previous_sample);
            for (n, release) in releases.iter().enumerate() {
                let error = release.index - actual;
                pcm_error[n] += error * error;
                widest = widest.max(release.window.1 - release.window.0 + 1);
                readings.push(format!("{} release {} (actual {actual}; window [{}, {}], Φ_c {})", NAMES[n], release.index, release.window.0, release.window.1, release.phi));
            }
            counted += 1;
            reference.discard(&mut resident, Handle::Pending(held_id)).unwrap();
            note = readings.join("; ");
        }
        previous = Some(id);
        assert_eq!(resident.constitution().commit(), commit, "ring {b}: no field or ring material moves");
        println!(
            "§held ring {b}: slot {}, target {}: stage {stage_ns} ns (projection {project_ns} ns), refine {refine_ns} ns, score {} ns, {} ns; {note}",
            from + 1,
            from + 1,
            score_started.elapsed().as_nanos(),
            slot_started.elapsed().as_nanos()
        );
    }
    assert!(kept[0] == *faces[0] && kept[1] == *faces[1], "ring {b}: both held faces are unchanged");
    let gate = |a: &Rat, b: &Rat| if a < b { "<" } else if a == b { "=" } else { ">" };
    let igate = |a: i64, b: i64| if a < b { "<" } else if a == b { "=" } else { ">" };
    format!(
        "§held ring {b}: {} slots, {counted} scored, no deposit; free Σ {}; final Σ {} (Σ½nGn {}, ΣnGv {}; below free {}/{counted}); early Σ {} (Σ½nGn {}, ΣnGv {}; below free {}/{counted}); HELD-BENEFIT Σ final {} Σ free; final Σ {} early Σ (an ordering); releases in PCM units: Σ(ŝ − s)² final {}, early {}; Σ s² (silence) {pcm_silence}; Σ(s − s_prev)² (exterior foil) {pcm_previous}; HELD-RELEASE Σ(ŝ_final − s)² {} Σ s²; widest release window {widest}; both faces checked unchanged; commit unchanged; total {} ms",
        samples.len(),
        sums[2], sums[0], energy[0], pairing[0], below_free[0], sums[1], energy[1], pairing[1], below_free[1],
        gate(&sums[0], &sums[2]), gate(&sums[0], &sums[1]),
        pcm_error[0], pcm_error[1],
        igate(pcm_error[0], pcm_silence),
        started.elapsed().as_millis()
    )
}

/// **The closed loop** (the LibriSpeech record §16, R2; Codex's R2 contract 427645916). One resident receives the
/// development recording's declared prefix `[0, P)` with the news face taught prequentially (§14's order); the face
/// is then FROZEN. For the next `H` ticks the port is driven only by committed projections of that frozen face:
/// each tick stages its prospect from the last pending read, authorizes the certified projection, and commits it
/// through [`Reference::refine_released`] under `receiver::release`'s one decision law (a declared rule: release at
/// the tolerance, otherwise hold; a hold meets no pressure). The recording's samples past `P` are never put on the
/// wave. A matched second resident receives the same prefix and is then held every tick (the free closed loop: no
/// pressure). After both loops, and only then, the actual continuation `s_[P, P+H)` is read exterior to score the
/// emitted streams in PCM units: R2-CONTINUATION `Σ_H(ŝ − s)² < Σ_H s²` (the free loop emits silence). Per tick: the
/// decision arm, the emitted index, the fibre's width and size, `Φ_c` and the unresolved energy.
fn closed_pass(b: u32, samples: &[i16], prefix: usize, horizon: usize, tolerance: Rat) -> String {
    use holonics::hnn::field::Current;
    use holonics::hnn::port::{ExecutionPort, Handle};
    use holonics::hnn::receiving::ReceivingPhases;
    use holonics::hnn::wave::{ModalReader, TargetReceiving};
    use holonics::hnn::{RecordingDeclaration, Reference};
    use holonics::receiver::release::{BeyondTolerance, DecisionRule, ReleaseReturn, WithinTolerance};
    let started = Instant::now();
    let pcm = Rat::new(BigInt::from(1), BigInt::from(1) << PCM as usize);
    let admitted = (-(1i64 << PCM), (1i64 << PCM) - 1);
    let ceiling = 1u64 << (PCM + 1);
    let rule = DecisionRule::new("release at the declared tolerance, else hold", WithinTolerance::Release, BeyondTolerance::Hold);
    let silent = DecisionRule::new("hold: emit nothing", WithinTolerance::Hold, BeyondTolerance::Hold);
    // Both residents: the same field, reader, port and prefix wave (the prefix only).
    let mount = || {
        let (field, theta, source) = joined_field(b);
        let current = Current::at_rest(&field);
        let phases = ReceivingPhases::declare(&field, &theta, &current, &field.receivers()[0]).unwrap();
        (field, theta, source, current, phases)
    };
    let t = ladder(b);
    let a = &t / integer(QUALITY);
    let (field, theta, source, current, phases) = mount();
    let width = field.ring(source).width();
    let identity = ExactRatMatrix::identity(width).unwrap();
    let material = ResonatorMaterial::new(identity.clone(), identity.scaled(&(integer(4) * (&a * &a + &t * &t))), ExactRatMatrix::zero(width, width).unwrap(), None).unwrap();
    let port_operands = ResonatorOperands::at_cut(source, &material, &(integer(1) / (integer(4) * &a)), &integer(1), None).unwrap();
    let reader = ModalReader::identity(&WavePort::at_rest(port_operands.clone(), 0).unwrap(), integer(1), integer(1), integer(1)).unwrap();
    let stream: Vec<Rat> = samples[..prefix].iter().map(|&s| Rat::from_integer(s.into()) * &pcm).collect();
    let wave = MatchedWave::new(port_operands.admittance().clone(), port_operands.hop().clone(), stream).unwrap();
    let bind = RecordingDeclaration { ring: source, coordinate: 0, lattice: Some(Lattice::new(STATE_LATTICE)) };
    let features = field.word_lattice().map(|w| w.transient()).expect("the field's word lattice");
    let bound = field.ring(field.receivers()[0].ring).width() as u64;
    let last = phases.last_epoch();
    let reference = Reference::new(64, u64::MAX);
    // The prefix, taught prequentially.
    let mut resident = reference.mount_with(&field, &current, theta).unwrap();
    let mut face: Option<TargetReceiving> = None;
    let mut previous: Option<holonics::hnn::port::PendingId> = None;
    let mut taught = [0usize; 3];
    for from in 0..prefix {
        let prospect = previous.as_ref().map(|held| reference.recorded_prospect(&resident, held, last, &reader).unwrap());
        let (id, _) = reference.refine_recorded(&mut resident, &phases, &wave, from, (from == 0).then_some(bind)).unwrap();
        if let (Some(prospect), Some(held)) = (&prospect, previous.take()) {
            let face = face.get_or_insert_with(|| TargetReceiving::founded(&reader, (phases.ring(), last), prospect.carrier().len(), 0, 1 << PCM, bound, features, Lattice::new(STATE_LATTICE)).unwrap());
            let arrival = reference.recorded_arrival(&resident, prospect).unwrap();
            match arrival.deposit(face) {
                Ok(step) if step.moved => taught[0] += 1,
                Ok(_) => taught[1] += 1,
                Err(holonics::hnn::HnnError::CarriedStepRaises { .. }) => taught[2] += 1,
                Err(other) => panic!("ring {b}: the prefix face: {other:?}"),
            }
            reference.discard(&mut resident, Handle::Pending(held)).unwrap();
        }
        previous = Some(id);
    }
    let frozen = face.expect("a prefix of at least two ticks teaches the face");
    let kept = frozen.clone();
    println!("§closed ring {b}: prefix {prefix} received; the face taught [published, statistics-only, refused] {taught:?}, then frozen; {} ms", started.elapsed().as_millis());
    // The closed loop of the frozen face, and the free closed loop on a matched resident.
    let mut emitted = Vec::with_capacity(horizon);
    let mut arms = [0usize; 3];
    let mut held = previous.take().expect("the prefix's last pending read");
    for k in 0..horizon {
        let tick_started = Instant::now();
        let prospect = reference.recorded_prospect(&resident, &held, last, &reader).unwrap();
        let project_started = Instant::now();
        let (projection, authority) = prospect.authorize(&frozen, Lattice::new(PCM), admitted, ceiling).unwrap();
        let project_ns = project_started.elapsed().as_nanos();
        let fibre_width = authority.width().unwrap().diameter().clone();
        let commit_started = Instant::now();
        let commit = reference.refine_released(&mut resident, &phases, &authority, &rule, tolerance.clone(), true).unwrap();
        let commit_ns = commit_started.elapsed().as_nanos();
        // The emitted sample is the ACTUAL incident: the selected index under a release, silence under a hold (whose
        // canonical index is not emitted), and the actual residual is the face's correction less what the actual tick
        // reached.
        let (arm, index, residual) = match &commit.decision {
            ReleaseReturn::Released { .. } => (0, projection.index, half_quadratic(&reader, &projection.unreachable)),
            ReleaseReturn::Hold => (1, 0, half_quadratic(&reader, &prospect.correction(&frozen).unwrap())),
            other => {
                println!("§closed ring {b}: tick {}: decision {other:?} commits nothing; the loop stops", prefix + k);
                arms[2] += 1;
                break;
            }
        };
        // The emitted sample is the ACTUAL committed incident over the declared grain, checked against the arm's index.
        let incident = commit.incident.clone().expect("a committed arm carries its actual incident");
        assert_eq!(incident, Rat::from_integer(index.into()) * &pcm, "ring {b}: tick {}: the emitted index is the actual incident", prefix + k);
        arms[arm] += 1;
        emitted.push(index);
        println!(
            "§closed ring {b}: tick {}: project {project_ns} ns, commit {commit_ns} ns, {} ns; {} {index} (canonical {}; fibre {} wide {fibre_width}; selected Φ_c {}; actual residual ½|n − v_c(incident)|²_G {residual})",
            prefix + k,
            tick_started.elapsed().as_nanos(),
            if arm == 0 { "released" } else { "held, emitted" },
            projection.index,
            projection.fibre.len(),
            projection.phi
        );
        reference.discard(&mut resident, Handle::Pending(held)).unwrap();
        held = commit.pending.expect("a committed tick returns its pending read");
    }
    assert_eq!(frozen, kept, "ring {b}: the closed loop's face stays frozen");
    // The free closed loop: the same prefix (received only), then held every tick.
    let (field_b, theta_b, _, current_b, phases_b) = mount();
    let mut free_resident = reference.mount_with(&field_b, &current_b, theta_b).unwrap();
    let mut free_previous = None;
    for from in 0..prefix {
        let (id, _) = reference.refine_recorded(&mut free_resident, &phases_b, &wave, from, (from == 0).then_some(bind)).unwrap();
        if let Some(old) = free_previous.replace(id) {
            reference.discard(&mut free_resident, Handle::Pending(old)).unwrap();
        }
    }
    let mut free_held = free_previous.expect("the prefix's last pending read");
    let zero_face = TargetReceiving::founded(&reader, (phases_b.ring(), last), frozen.statistics().0.len(), 0, 1 << PCM, bound, features, Lattice::new(STATE_LATTICE)).unwrap();
    for _ in 0..emitted.len() {
        let prospect = reference.recorded_prospect(&free_resident, &free_held, last, &reader).unwrap();
        let (_, authority) = prospect.authorize(&zero_face, Lattice::new(PCM), admitted, ceiling).unwrap();
        let commit = reference.refine_released(&mut free_resident, &phases_b, &authority, &silent, tolerance.clone(), true).unwrap();
        assert_eq!(commit.decision, ReleaseReturn::Hold);
        reference.discard(&mut free_resident, Handle::Pending(free_held)).unwrap();
        free_held = commit.pending.expect("a held tick returns its pending read");
    }
    // Only now: the actual continuation, read exterior to score the emitted streams.
    let actual: Vec<i64> = samples[prefix..prefix + emitted.len()].iter().map(|&s| i64::from(s)).collect();
    let error: i64 = emitted.iter().zip(&actual).map(|(e, s)| (e - s) * (e - s)).sum();
    let silence: i64 = actual.iter().map(|s| s * s).sum();
    let nonzero = emitted.iter().filter(|e| **e != 0).count();
    let gate = |a: i64, b: i64| if a < b { "<" } else if a == b { "=" } else { ">" };
    let closing = free_resident.recording().unwrap().ticks();
    // The fixed horizon is graded only when it was reached whole; a stopped loop is an INCOMPLETE read.
    let graded = if emitted.len() == horizon {
        format!("R2-CONTINUATION Σ_H(ŝ − s)² {} Σ_H s²", gate(error, silence))
    } else {
        format!("INCOMPLETE: the fixed horizon {horizon} was not reached ({} committed ticks); R2-CONTINUATION not graded", emitted.len())
    };
    format!(
        "§closed ring {b}: prefix {prefix}, horizon {} of {horizon} ticks driven by the frozen face's committed projections; decisions [released, held, other] {arms:?}; nonzero emitted {nonzero}; Σ(ŝ − s)² {error}; Σ s² (the free loop's silence) {silence} over the committed ticks; {graded}; the free closed loop held every tick to clock {closing}; the face checked frozen; total {} ms",
        emitted.len(),
        started.elapsed().as_millis()
    )
}

/// The exterior transcript codec: one transcript per line, each character coded for equality only (`A`–`Z` → 0–25,
/// the apostrophe → 26, the space → 27); a line with any other character is refused by name.
#[allow(clippy::disallowed_methods, reason = "the exterior boundary reads the prepared transcripts here (crates/holonics/clippy.toml, guard 7)")]
fn read_transcripts(path: &str) -> Vec<Vec<usize>> {
    let text = std::fs::read_to_string(path).expect("the prepared transcripts read");
    text.lines()
        .map(|line| {
            line.chars()
                .map(|c| match c {
                    'A'..='Z' => c as usize - 'A' as usize,
                    '\'' => 26,
                    ' ' => 27,
                    other => panic!("a transcript character outside the declared codec: {other:?}"),
                })
                .collect()
        })
        .collect()
}

/// **R3.0: does the field's own key location found a transcript chart?** (the LibriSpeech record §17; Codex's
/// R3 scope 9de34a4e, 9df68d35; no deposit). The capacity scope is declared before any data (agent-inferred): every
/// two-ring carry helix the helix law admits whose receiving ring can inject the 28 declared classes, the receiving
/// period 28 (the alphabet's size) or 29 (the least prime above it), with a hidden ring of period 2 to 9 (the existing
/// frame family's ring bound). On each, the first `count` prepared transcripts are located by the bounded loop-closure
/// owner (`TransportLocation::locate_bounded`) within the declared work `ceiling`: a complete search reads its fibre
/// (empty, one gauge class, or plural) with its exact work; an unresolved one reports its lower-bound work and its
/// witnesses, none unique, never an empty or a refusal. A one-class fibre is then taken through `PassageChart::located`
/// and `Encoding::found`. The classes the passages never show are reported: such a class keeps the fibre plural.
fn transcript_chart_pass(transcripts: &[Vec<usize>], count: usize, ceiling: u64) -> String {
    use holonics::compression::keys::transport::{BoundedLocation, CarryHelix, TransportFibre, TransportLocation};
    use holonics::hnn::{Encoding, PassageChart};
    let started = Instant::now();
    let passages: Vec<Vec<usize>> = transcripts.iter().take(count).cloned().collect();
    let cells: usize = passages.iter().map(Vec::len).sum();
    let mut seen = [false; 28];
    for &c in passages.iter().flatten() {
        seen[c] = true;
    }
    let unobserved: Vec<usize> = (0..28).filter(|&c| !seen[c]).collect();
    let mut frames = Vec::new();
    for receiving in [28u64, 29] {
        for hidden in 2..=9u64 {
            if let Ok(helix) = CarryHelix::new(vec![hidden, receiving]) {
                frames.push(helix);
            }
        }
    }
    let mut tally = [0usize; 4]; // [empty, one, plural, unresolved]
    let mut charts = Vec::new();
    for helix in &frames {
        let frame_started = Instant::now();
        let periods = helix.periods().to_vec();
        let reading = match TransportLocation::locate_bounded(helix.clone(), 28, &passages, ceiling) {
            Ok(BoundedLocation::Complete { location, work }) => match location.fibre() {
                TransportFibre::Empty => {
                    tally[0] += 1;
                    format!("complete, EMPTY (work {} of {ceiling})", work.charged)
                }
                TransportFibre::Plural { classes } => {
                    tally[2] += 1;
                    format!("complete, PLURAL ({classes} gauge classes; work {} of {ceiling})", work.charged)
                }
                TransportFibre::One(_) => {
                    tally[1] += 1;
                    let chart = PassageChart::located(&location, &passages);
                    let founded = chart.as_ref().ok().map(|chart| Encoding::found(chart).is_ok());
                    charts.push(format!("{periods:?}: located {}, founded {founded:?}", chart.is_ok()));
                    format!("complete, ONE gauge class (work {} of {ceiling}); chart located {}, founded {founded:?}", work.charged, chart.is_ok())
                }
            },
            Ok(BoundedLocation::Unresolved { work, witnesses, .. }) => {
                tally[3] += 1;
                format!("UNRESOLVED at the ceiling (work {} of {ceiling}, {} witnesses so far, none unique)", work.charged, witnesses.len())
            }
            Err(refusal) => format!("refused: {refusal}"),
        };
        println!("§transcript-chart frame {periods:?}: {reading}; {} ns", frame_started.elapsed().as_nanos());
    }
    format!(
        "§transcript-chart: {} transcripts, {cells} characters, 28 classes ({} never observed: {unobserved:?}); {} frames (receiving 28 or 29, hidden 2..=9); readings [empty, one, plural, unresolved] {tally:?}; one-class charts [{}]; work ceiling {ceiling} per frame; total {} ms",
        passages.len(),
        unobserved.len(),
        frames.len(),
        charts.join("; "),
        started.elapsed().as_millis()
    )
}

/// [agent-inferred, October 11; the LibriSpeech record §17, R3.2, S3] **The transcript field** at a declared class count
/// `a`: the receiving test's text field scaled to the transcript codec's classes, a period-7 ring feeding a source and
/// receiving ring of period `a` whose lock fits every port, alphabet `a`.
fn transcript_field(a: u64) -> holonics::hnn::Field {
    use holonics::compression::landmark::context::{BaseMeasure, StopPrior};
    use holonics::geometry::{RatVec3, screw::ScrewGenerator};
    use holonics::hnn::field::{ContactDeclaration, CribDeclaration, ReceiverDeclaration};
    use holonics::hnn::{Field, FieldDeclaration, RingDeclaration};
    let ring = |period: u64, lock: Vec<u64>| RingDeclaration {
        period,
        screw: ScrewGenerator::new(RatVec3::from_i64(0, 0, 1), RatVec3::zero()),
        placements: (0..period).map(|node| FieldDeclaration::quarter_turn(node, period)).collect(),
        lock,
        reflector: (0..period).map(|p| ((period - p) % period) as usize).collect(),
        admittance: integer(2),
        initial: 0,
    };
    Field::declare(
        FieldDeclaration {
            rings: vec![ring(7, vec![0]), ring(a, (0..a).collect())],
            contacts: vec![ContactDeclaration { from: 0, to: 1, channel: vec![(0, 0), (1, 1)], admittance: integer(2), exponent: integer(2) }],
            loops: Vec::new(),
            sources: vec![1],
            offsets: Vec::new(),
            alphabet: a as usize,
            step: integer(1),
            exponent_grain: 1,
            receivers: vec![ReceiverDeclaration {
                ring: 1,
                aperture: 1,
                tolerance: rat(1, 16),
                depth: 2,
                prior: StopPrior::half(),
                mass: 1,
                base: BaseMeasure::Even,
                receiving_prior: 0,
            }],
            crib: CribDeclaration { window: 16, offset: 1 },
            population: 1 << 24,
            lattice: Default::default(),
        }
        .by_lattice_rule(),
    )
    .unwrap()
}

/// **S3's first unit cost: founding the driven entrance** on the transcript field at each declared class count (its
/// moment chart has `a·a` dimensions), one line per size with its elapsed nanoseconds, so the 28-class founding is
/// projected from measured sizes before it is attempted.
fn entrance_cost_pass(sizes: &[u64]) -> String {
    use holonics::hnn::{BoundaryIncidence, DrivenEntrance};
    let mut lines = Vec::new();
    for &a in sizes {
        let field = transcript_field(a);
        let started = Instant::now();
        let entrance = DrivenEntrance::found(&field, field.sources()[0], BoundaryIncidence::declared((0..a as usize).collect()).unwrap());
        let ns = started.elapsed().as_nanos();
        let line = format!("§entrance-cost a {a}: chart {} dimensions, founded {}, {ns} ns", a * a, entrance.is_ok());
        println!("{line}");
        lines.push(line);
    }
    format!("§entrance-cost: {} sizes", lines.len())
}

/// Ingest `part` on `resident`'s moment, closing each aeon the moment carries out of; returns the moment.
fn feed(
    reference: &holonics::hnn::Reference,
    resident: &mut holonics::hnn::Resident,
    moment: Option<holonics::hnn::MomentId>,
    part: &holonics::hnn::Encoded,
) -> holonics::hnn::MomentId {
    use holonics::hnn::port::ExecutionPort;
    let mut moment = moment;
    let mut rest = part.part(0..part.len()).unwrap();
    loop {
        let (id, ingest) = reference.ingest(resident, moment.as_ref(), &rest).unwrap();
        moment = Some(id);
        let ingested = ingest.forward;
        if ingested.carry_out {
            let admitted = resident.admitted().to_vec();
            reference.close_aeon(resident, &admitted).unwrap();
        }
        if ingested.cells == rest.len() {
            return moment.unwrap();
        }
        rest = rest.part(ingested.cells..rest.len()).unwrap();
    }
}

/// The transcript participant's frozen base: the 28-class transcript field, its structurally founded driven entrance
/// under the codec's declared boundary incidence, and `R_T` acquired by the native receiving law on the acquisition
/// labels (training transcripts only); one line per unit.
struct TranscriptBase {
    field: holonics::hnn::Field,
    entrance: holonics::hnn::DrivenEntrance,
    reference: holonics::hnn::Reference,
    resident: holonics::hnn::Resident,
    moment: holonics::hnn::MomentId,
    declared: holonics::hnn::receiving::ReceivingPhases,
}

fn transcript_base(acquisition: &[usize]) -> TranscriptBase {
    use holonics::hnn::field::Current;
    use holonics::hnn::port::ExecutionPort;
    use holonics::hnn::{BoundaryIncidence, DrivenEntrance, Reference};
    let unit = Instant::now();
    let field_t = transcript_field(28);
    println!("§pairs unit field: the transcript field declared, {} ns", unit.elapsed().as_nanos());
    let unit = Instant::now();
    let entrance = DrivenEntrance::found(&field_t, field_t.sources()[0], BoundaryIncidence::declared((0..28).collect()).unwrap()).unwrap();
    println!("§pairs unit founding: the moment chart materialized and certified on {} coordinates, {} ns", 28 * 28, unit.elapsed().as_nanos());
    let unit = Instant::now();
    let reference_t = Reference::new(64, u64::MAX);
    let mut transcript = reference_t.mount(&field_t, &Current::at_rest(&field_t)).unwrap();
    let acquired = entrance.admit(&field_t, &[acquisition.to_vec()]).unwrap().remove(0);
    let moment_t = feed(&reference_t, &mut transcript, None, &acquired.part(0..7).unwrap());
    let declared_t = transcript.admitted()[0].clone();
    println!("§pairs unit opening: mount, admission and the initial 7-label feed, {} ns", unit.elapsed().as_nanos());
    for n in 7..acquired.len() {
        let unit = Instant::now();
        let (pending, _) = reference_t.refine(&mut transcript, &moment_t, &declared_t).unwrap();
        let (staged, _) = reference_t.compare(&mut transcript, pending, &acquired.part(n..n + 1).unwrap()).unwrap();
        reference_t.deposit(&mut transcript, staged).unwrap();
        feed(&reference_t, &mut transcript, Some(moment_t), &acquired.part(n..n + 1).unwrap());
        println!("§pairs acquisition cell {n}: {} ns", unit.elapsed().as_nanos());
    }
    TranscriptBase { field: field_t, entrance, reference: reference_t, resident: transcript, moment: moment_t, declared: declared_t }
}

/// One acoustic utterance recorded whole on a fresh resident at rest: the field, its phases, the reference, the resident
/// and the last slot's pending read (each earlier slot's discarded), with one line per block of at most `2^12` samples.
struct RecordedUtterance {
    field: holonics::hnn::Field,
    phases: holonics::hnn::receiving::ReceivingPhases,
    reference: holonics::hnn::Reference,
    resident: holonics::hnn::Resident,
    pending: holonics::hnn::port::PendingId,
}

fn record_utterance(b: u32, id: &str, samples: &[i16]) -> RecordedUtterance {
    use holonics::hnn::field::Current;
    use holonics::hnn::port::{ExecutionPort, Handle};
    use holonics::hnn::receiving::ReceivingPhases;
    use holonics::hnn::{RecordingDeclaration, Reference};
    let unit = Instant::now();
    let (field_a, theta_a, source) = joined_field(b);
    let current_a = Current::at_rest(&field_a);
    let phases_a = ReceivingPhases::declare(&field_a, &theta_a, &current_a, &field_a.receivers()[0]).unwrap();
    let reference_a = Reference::new(64, u64::MAX);
    let mut acoustic_resident = reference_a.mount_with(&field_a, &current_a, theta_a).unwrap();
    let t = ladder(b);
    let a = &t / integer(QUALITY);
    let width = field_a.ring(source).width();
    let identity = ExactRatMatrix::identity(width).unwrap();
    let material = ResonatorMaterial::new(identity.clone(), identity.scaled(&(integer(4) * (&a * &a + &t * &t))), ExactRatMatrix::zero(width, width).unwrap(), None).unwrap();
    let port_operands = ResonatorOperands::at_cut(source, &material, &(integer(1) / (integer(4) * &a)), &integer(1), None).unwrap();
    let pcm = Rat::new(BigInt::from(1), BigInt::from(1) << PCM as usize);
    let stream: Vec<Rat> = samples.iter().map(|&s| Rat::from_integer(s.into()) * &pcm).collect();
    let wave = MatchedWave::new(port_operands.admittance().clone(), port_operands.hop().clone(), stream).unwrap();
    let bind = RecordingDeclaration { ring: source, coordinate: 0, lattice: Some(Lattice::new(STATE_LATTICE)) };
    println!("§pairs {id} unit acoustic setup: field, resident, phases, operands and wave, {} ns", unit.elapsed().as_nanos());
    let mut last = None;
    let mut block = Instant::now();
    for from in 0..samples.len() {
        let (pending, _) = reference_a.refine_recorded(&mut acoustic_resident, &phases_a, &wave, from, (from == 0).then_some(bind)).unwrap();
        if let Some(previous) = last.replace(pending) {
            reference_a.discard(&mut acoustic_resident, Handle::Pending(previous)).unwrap();
        }
        if (from + 1) % 4096 == 0 || from + 1 == samples.len() {
            println!("§pairs {id} acoustic {}/{}: {} ns", from + 1, samples.len(), block.elapsed().as_nanos());
            block = Instant::now();
        }
    }
    RecordedUtterance {
        field: field_a,
        phases: phases_a,
        reference: reference_a,
        resident: acoustic_resident,
        pending: last.expect("an utterance has a sample"),
    }
}

/// [agent-inferred, October 11; the LibriSpeech record §17, R3.2, S3] **The paired endpoint on LibriSpeech**: the
/// transcript participant is `transcript_field(28)` entered through its structurally founded `DrivenEntrance` under
/// the codec's declared boundary incidence (label `ℓ` enters class `ℓ`: primitive boundary coordinates); its `R_T` is
/// acquired by the native receiving law (refine, compare with the next cell, deposit, ingest) on the first
/// `acquisition.len()` labels of the training transcripts only, then frozen. Each manifest-joined pair records its
/// utterance's whole extent on a fresh acoustic resident at rest (one tick per original sample), stages the endpoint
/// prediction before its transcript's ingress, ingests the transcript whole, refines the terminal read and receives
/// it: a training pair deposits the contact `W` once, a held pair (`deposit = false`) leaves it. One line per unit
/// (each acquisition cell, each `2^12` acoustic samples, each pair) with its elapsed nanoseconds. A real endpoint
/// comparison: no decoded sentence, learned symbol or benefit is claimed.
fn pairs_pass(b: u32, pairs: &[(String, String, Vec<i16>, Vec<usize>)], acquisition: &[usize]) -> String {
    use holonics::hnn::port::ExecutionPort;
    use holonics::hnn::wave::{DeclaredMetric, TargetReceiving};
    let started = Instant::now();
    let TranscriptBase { field: field_t, entrance, reference: reference_t, resident: mut transcript, moment: moment_t, declared: declared_t } =
        transcript_base(acquisition);
    let frozen = transcript.constitution().commit();
    let width_t = field_t.ring(1).width();
    let metric = DeclaredMetric::certified(ExactRatMatrix::identity(width_t).unwrap()).unwrap();
    let mut contact: Option<TargetReceiving<DeclaredMetric>> = None;
    let mut lines = Vec::new();
    for (id, role, samples, labels) in pairs {
        let pair_started = Instant::now();
        let recorded = record_utterance(b, id, samples);
        let (field_a, phases_a, reference_a, acoustic_resident, acoustic) =
            (&recorded.field, &recorded.phases, &recorded.reference, &recorded.resident, recorded.pending);
        let unit = Instant::now();
        let chart = (phases_a.ring(), phases_a.last_epoch());
        let carrier = reference_a.receiving_carrier(acoustic_resident, &acoustic).unwrap();
        let features = field_a.word_lattice().map(|w| w.transient()).unwrap();
        let targets = field_t.word_lattice().map(|w| w.transient()).unwrap();
        let contact = contact.get_or_insert_with(|| {
            TargetReceiving::founded(&metric, chart, carrier.carriers.last().unwrap().len(), 0, 1 << 15, 4, features, targets).unwrap()
        });
        // Staged before the transcript's ingress.
        let stage = reference_a.stage_endpoint(acoustic_resident, &acoustic, chart.1, &transcript, &declared_t, id, contact, &metric).unwrap();
        println!("§pairs {id} unit stage: carrier, contact and the staged prediction, {} ns", unit.elapsed().as_nanos());
        let unit = Instant::now();
        let encoded = entrance.admit(&field_t, std::slice::from_ref(labels)).unwrap().remove(0);
        feed(&reference_t, &mut transcript, Some(moment_t), &encoded);
        println!("§pairs {id} unit ingress: {} transcript labels admitted and ingested, {} ns", labels.len(), unit.elapsed().as_nanos());
        let unit = Instant::now();
        let pending = reference_t.refine(&mut transcript, &moment_t, &declared_t).unwrap().0;
        println!("§pairs {id} unit refine: the terminal read, {} ns", unit.elapsed().as_nanos());
        let unit = Instant::now();
        let deposit = role == "training";
        let before = contact.clone();
        let receipt = reference_t.receive_endpoint(acoustic_resident, &transcript, &pending, stage, id, contact, &metric, deposit).unwrap();
        println!("§pairs {id} unit receive: the endpoint receipt, {} ns", unit.elapsed().as_nanos());
        assert_eq!(transcript.constitution().commit(), frozen, "{id}: the transcript's producer stays frozen");
        if !deposit {
            assert_eq!(*contact, before, "{id}: a held pair leaves the contact");
        }
        let outcome = match &receipt.deposit {
            None => "held (no deposit)".to_string(),
            Some(Ok(step)) => format!("accepted (moved {}), absorbed {:?}", step.moved, contact.prior_and_absorbed()),
            Some(Err(refusal)) => format!("REFUSED by the contact's law: {refusal}"),
        };
        let line = format!(
            "§pairs {id} ({role}): {} samples, {} transcript labels; Φ {}, leaders {:?}, release {:?}, emitted {:?}, deposit {outcome}; {} ns",
            samples.len(),
            labels.len(),
            receipt.phi,
            receipt.leaders,
            receipt.release,
            receipt.emitted,
            pair_started.elapsed().as_nanos()
        );
        println!("{line}");
        lines.push(line);
    }
    format!("§pairs: {} pairs, acquisition {} labels, transcript producer frozen at commit {frozen}; total {} ms", lines.len(), acquisition.len(), started.elapsed().as_millis())
}

/// [agent-inferred, October 11; the LibriSpeech record §17, S5] **The balanced 2×2 swap on two held utterances.** The
/// transcript base is acquired (training transcripts only); the training pairs then deposit the contact `W` once each
/// (an accepted arrival required, else the read is reported incomplete), and the base is frozen. Each held audio `i` is
/// recorded once from rest, its kept Word shared immutably, and staged on the base before any fork, under the learned
/// `W` and under the contact's initial state `W₀`. For each arm `(i, j)` the transcript resident is forked from the
/// base, transcript `j` is ingested and refined on the fork, and both stages are received with `deposit = false`. The
/// four `Φ_ij`, the swap interaction `Δ = Φ_12 + Φ_21 − Φ_11 − Φ_22 = (p_1 − p_2)ᵀ G (y_1 − y_2)` (checked exactly, `G = I`)
/// with its per-coordinate contributions, the columns, the rows and the `W₀` baseline (`Δ = 0` exactly) are reported;
/// the decoded grain face (leaders, release) is reported separately from the carrier comparison. One line per hard unit:
/// the acquisition passage, each acoustic block, each endpoint passage.
fn swap_pass(
    b: u32,
    training: &[(String, String, Vec<i16>, Vec<usize>)],
    held: &[(String, String, Vec<i16>, Vec<usize>)],
    acquisition: &[usize],
) -> String {
    use holonics::hnn::port::{ExecutionPort, Handle};
    use holonics::hnn::wave::{DeclaredMetric, TargetReceiving};
    use num_traits::Zero;
    assert_eq!(held.len(), 2, "the balanced 2x2 reads two held utterances");
    let started = Instant::now();
    let acquisition_started = Instant::now();
    let TranscriptBase { field: field_t, entrance, reference: reference_t, resident: mut transcript, moment: moment_t, declared: declared_t } =
        transcript_base(acquisition);
    println!("§swap hard unit acquisition passage: {} ns", acquisition_started.elapsed().as_nanos());
    let width_t = field_t.ring(1).width();
    let metric = DeclaredMetric::certified(ExactRatMatrix::identity(width_t).unwrap()).unwrap();
    let mut contact: Option<TargetReceiving<DeclaredMetric>> = None;
    let mut initial: Option<TargetReceiving<DeclaredMetric>> = None;
    for (id, role, samples, labels) in training {
        let targets = field_t.word_lattice().map(|w| w.transient()).unwrap();
        assert_eq!(role, "training", "{id}: a training pair");
        let recorded = record_utterance(b, id, samples);
        let passage = Instant::now();
        let chart = (recorded.phases.ring(), recorded.phases.last_epoch());
        let carrier = recorded.reference.receiving_carrier(&recorded.resident, &recorded.pending).unwrap();
        let features = recorded.field.word_lattice().map(|w| w.transient()).unwrap();
        let contact = contact.get_or_insert_with(|| {
            TargetReceiving::founded(&metric, chart, carrier.carriers.last().unwrap().len(), 0, 1 << 15, 4, features, targets).unwrap()
        });
        initial.get_or_insert_with(|| contact.clone());
        let stage = recorded.reference.stage_endpoint(&recorded.resident, &recorded.pending, chart.1, &transcript, &declared_t, id, contact, &metric).unwrap();
        let encoded = entrance.admit(&field_t, std::slice::from_ref(labels)).unwrap().remove(0);
        feed(&reference_t, &mut transcript, Some(moment_t), &encoded);
        let pending = reference_t.refine(&mut transcript, &moment_t, &declared_t).unwrap().0;
        let absorbed = contact.prior_and_absorbed().1;
        let receipt = reference_t.receive_endpoint(&recorded.resident, &transcript, &pending, stage, id, contact, &metric, true).unwrap();
        match &receipt.deposit {
            Some(Ok(step)) if contact.prior_and_absorbed().1 == absorbed + 1 => {
                // The completed target read leaves the base, so a fork of the base is the complete base.
                reference_t.discard(&mut transcript, Handle::Pending(pending)).unwrap();
                println!("§swap hard unit endpoint passage {id} (training): Φ {}, deposit accepted (moved {}), absorbed {:?}; {} ns", receipt.phi, step.moved, contact.prior_and_absorbed(), passage.elapsed().as_nanos());
            }
            other => {
                let line = format!("§swap INCOMPLETE: the training deposit at {id} was not accepted: {other:?}");
                println!("{line}");
                return line;
            }
        }
    }
    let contact = contact.expect("a training pair founds the contact");
    let initial = initial.expect("the contact's initial state");
    let frozen = transcript.constitution().commit();
    // At the fork boundary the base holds no pending or staged read: `Resident::fork` drops a pending slot's kept Word,
    // so a base with one would not fork whole (the reviewer's f6844934).
    let (_, _, handles) = reference_t.read(&transcript).unwrap();
    assert!(
        handles.iter().all(|(handle, _)| !matches!(handle, Handle::Pending(_) | Handle::Staged(_))),
        "the frozen base holds no pending or staged read at the fork boundary: {handles:?}"
    );
    let recorded: Vec<RecordedUtterance> = held.iter().map(|(id, _, samples, _)| record_utterance(b, id, samples)).collect();
    // Each held audio is staged on the frozen base before any fork, under W and under W₀: its own hard unit.
    let staging = Instant::now();
    let mut stages = Vec::new();
    let mut zero_stages = Vec::new();
    for ((id, ..), r) in held.iter().zip(&recorded) {
        let chart = (r.phases.ring(), r.phases.last_epoch());
        stages.push(r.reference.stage_endpoint(&r.resident, &r.pending, chart.1, &transcript, &declared_t, id, &contact, &metric).unwrap());
        zero_stages.push(r.reference.stage_endpoint(&r.resident, &r.pending, chart.1, &transcript, &declared_t, id, &initial, &metric).unwrap());
    }
    println!("§swap hard unit held staging passage: both audios under W and W₀, {} ns", staging.elapsed().as_nanos());
    let mut phi: [[Rat; 2]; 2] = std::array::from_fn(|_| std::array::from_fn(|_| Rat::zero()));
    let mut phi_zero: [[Rat; 2]; 2] = std::array::from_fn(|_| std::array::from_fn(|_| Rat::zero()));
    let mut y: [Option<Vec<Rat>>; 2] = [None, None];
    for i in 0..2 {
        for j in 0..2 {
            let passage = Instant::now();
            let id_i = &held[i].0;
            // A fork of the frozen base after the stages (G14: a new occurrence continuing the staged count).
            let mut fork = transcript.fork().unwrap();
            let fork_moment = fork.reissued(moment_t).unwrap();
            let encoded = entrance.admit(&field_t, std::slice::from_ref(&held[j].3)).unwrap().remove(0);
            feed(&reference_t, &mut fork, Some(fork_moment), &encoded);
            let pending = reference_t.refine(&mut fork, &fork_moment, &declared_t).unwrap().0;
            let mut held_contact = contact.clone();
            let receipt = reference_t.receive_endpoint(&recorded[i].resident, &fork, &pending, stages[i].clone(), id_i, &mut held_contact, &metric, false).unwrap();
            assert_eq!(held_contact, contact, "a held arm leaves the contact");
            let mut zero_contact = initial.clone();
            let zero = reference_t.receive_endpoint(&recorded[i].resident, &fork, &pending, zero_stages[i].clone(), id_i, &mut zero_contact, &metric, false).unwrap();
            assert_eq!(zero_contact, initial, "a held arm leaves W₀");
            assert_eq!(fork.constitution().commit(), frozen, "the transcript's producer stays frozen on every fork");
            assert_eq!(zero.reading, receipt.reading, "one target read per arm");
            match &y[j] {
                Some(previous) => assert_eq!(previous, &receipt.reading, "transcript {j}'s read is the same on both audio arms"),
                None => y[j] = Some(receipt.reading.clone()),
            }
            println!(
                "§swap hard unit endpoint passage arm (audio {}, transcript {}): Φ {} (W₀: {}); decoded face: leaders {:?}, release {:?}, emitted {:?}; {} ns",
                held[i].0, held[j].0, receipt.phi, zero.phi, receipt.leaders, receipt.release, receipt.emitted, passage.elapsed().as_nanos()
            );
            phi[i][j] = receipt.phi.clone();
            phi_zero[i][j] = zero.phi.clone();
        }
    }
    let delta = &phi[0][1] + &phi[1][0] - &phi[0][0] - &phi[1][1];
    let delta_zero = &phi_zero[0][1] + &phi_zero[1][0] - &phi_zero[0][0] - &phi_zero[1][1];
    let (p1, p2) = (stages[0].prediction(), stages[1].prediction());
    let (y1, y2) = (y[0].as_ref().unwrap(), y[1].as_ref().unwrap());
    let contributions: Vec<Rat> = p1.iter().zip(p2).zip(y1.iter().zip(y2)).map(|((a, b), (c, d))| (a - b) * (c - d)).collect();
    let sum: Rat = contributions.iter().cloned().sum();
    assert_eq!(sum, delta, "Δ = (p_1 − p_2)ᵀ G (y_1 − y_2) with G = I");
    // The fixed baseline guard: at the contact's initial state the interaction is exactly zero.
    assert!(delta_zero.is_zero(), "W₀ reads Δ = 0");
    let (f1, f2) = (stages[0].carrier(), stages[1].carrier());
    let columns = [phi[0][0] < phi[1][0], phi[1][1] < phi[0][1]];
    let rows = [phi[0][0] < phi[0][1], phi[1][1] < phi[1][0]];
    let blockers: Vec<&str> = [
        (f1 == f2, "f_1 = f_2: the two acoustic terminal carriers coincide"),
        (p1 == p2, "p_1 = p_2: the two audio predictions coincide under W"),
        (y1 == y2, "y_1 = y_2: the two transcript reads coincide"),
    ]
        .into_iter()
        .filter_map(|(hit, why)| hit.then_some(why))
        .collect();
    let accepted = delta > Rat::zero() && columns[0] && columns[1];
    let contributions: Vec<String> = contributions.iter().map(ToString::to_string).collect();
    format!(
        "§swap: Φ_11 {} Φ_12 {} Φ_21 {} Φ_22 {}; columns (Φ_11 − Φ_21, Φ_22 − Φ_12) ({}, {}) matched-better {:?}; rows (Φ_11 − Φ_12, Φ_22 − Φ_21) ({}, {}) {:?}; Δ {} = Σ [{}]; W₀ baseline Δ {} (zero {}); blockers {:?}; acceptance (Δ > 0 and both columns) {}; transcript frozen at commit {frozen}; total {} ms",
        phi[0][0], phi[0][1], phi[1][0], phi[1][1],
        &phi[0][0] - &phi[1][0], &phi[1][1] - &phi[0][1], columns,
        &phi[0][0] - &phi[0][1], &phi[1][1] - &phi[1][0], rows,
        delta, contributions.join(", "), delta_zero, delta_zero.is_zero(), blockers, accepted,
        started.elapsed().as_millis()
    )
}

/// One balanced 2×2 read (the record §17, S5's law), from a frozen transcript base under a given contact: each audio
/// staged on the base before any fork, each arm `(i, j)` a fork ingesting and refining transcript `j` and received with
/// `deposit = false`, the contact asserted unchanged. Returns the four `Φ_ij` and the line of exact read-only
/// diagnostics: `‖p_i‖²`, `p_iᵀ y_j`, `‖y_j‖²`, the interaction `Δ = (p_1 − p_2)ᵀ(y_1 − y_2)` (asserted equal to its
/// cells), the common preference `b = (d_1 + d_2)/2` with `d_j = Φ_1j − Φ_2j`, and the columns.
#[allow(clippy::too_many_arguments)]
fn square_read(
    label: &str,
    base: &holonics::hnn::Resident,
    reference_t: &holonics::hnn::Reference,
    entrance: &holonics::hnn::DrivenEntrance,
    field_t: &holonics::hnn::Field,
    moment_t: holonics::hnn::MomentId,
    declared_t: &holonics::hnn::receiving::ReceivingPhases,
    contact: &holonics::hnn::wave::TargetReceiving<holonics::hnn::wave::DeclaredMetric>,
    metric: &holonics::hnn::wave::DeclaredMetric,
    audios: [&RecordedUtterance; 2],
    transcripts: [&[usize]; 2],
    news: bool,
) -> (Rat, String, [Vec<Rat>; 2], [Vec<Rat>; 2], [bool; 2], Option<Vec<Rat>>) {
    use holonics::hnn::port::ExecutionPort;
    use num_traits::Zero;
    // Each reading is kept as its series over the receiver chart's realified node axes (node k: axes 2k and 2k + 1),
    // with its sum asserted, never collapsed alone.
    let series = |a: &[Rat], b: &[Rat]| -> (Vec<Rat>, Rat) {
        let terms: Vec<Rat> = a.iter().zip(b).map(|(x, y)| x * y).collect();
        let sum = terms.iter().cloned().sum();
        (terms, sum)
    };
    let shown = |(terms, sum): &(Vec<Rat>, Rat)| -> String {
        format!("{sum} = Σ [{}]", terms.iter().map(ToString::to_string).collect::<Vec<_>>().join(", "))
    };
    let staging = Instant::now();
    // R4: with `news`, every stage binds the common base's executed free read with it (on the same base borrow), the
    // stages' free reads are asserted one, and each cell's target is its news.
    let stages: Vec<_> = audios
        .iter()
        .enumerate()
        .map(|(i, r)| {
            let chart = (r.phases.ring(), r.phases.last_epoch());
            let pair = format!("{label} audio {i}");
            if news {
                r.reference.stage_endpoint_news(&r.resident, &r.pending, chart.1, base, reference_t, &moment_t, declared_t, &pair, contact, metric).unwrap()
            } else {
                r.reference.stage_endpoint(&r.resident, &r.pending, chart.1, base, declared_t, &pair, contact, metric).unwrap()
            }
        })
        .collect();
    println!("§assign {label} staging: {} ns", staging.elapsed().as_nanos());
    let free: Option<Vec<Rat>> = stages[0].free().map(<[Rat]>::to_vec);
    assert_eq!(stages[1].free().map(<[Rat]>::to_vec), free, "{label}: one free read of the common base");
    let mut phi: [[Rat; 2]; 2] = std::array::from_fn(|_| std::array::from_fn(|_| Rat::zero()));
    let mut y: [Option<Vec<Rat>>; 2] = [None, None];
    let mut free_leaders = None;
    for i in 0..2 {
        for j in 0..2 {
            let passage = Instant::now();
            let mut fork = base.fork().unwrap();
            let fork_moment = fork.reissued(moment_t).unwrap();
            let encoded = entrance.admit(field_t, &[transcripts[j].to_vec()]).unwrap().remove(0);
            feed(reference_t, &mut fork, Some(fork_moment), &encoded);
            let pending = reference_t.refine(&mut fork, &fork_moment, declared_t).unwrap().0;
            let mut held = contact.clone();
            let receipt = reference_t
                .receive_endpoint(&audios[i].resident, &fork, &pending, stages[i].clone(), &format!("{label} audio {i}"), &mut held, metric, false)
                .unwrap();
            assert_eq!(&held, contact, "{label}: a read arm leaves the contact");
            if free_leaders.is_none() {
                free_leaders = receipt.free_leaders.clone();
            }
            // The cell's target: the news `v_j = y_j − y°` under R4, the read `y_j` under R3.
            let target = receipt.news.clone().unwrap_or_else(|| receipt.reading.clone());
            match &y[j] {
                Some(previous) => assert_eq!(previous, &target, "{label}: transcript {j}'s target is the same on both audio arms"),
                None => y[j] = Some(target),
            }
            if news {
                println!(
                    "§assign {label} arm (audio {i}, transcript {j}): Φ {}; decoded face of p = y° + W f: leaders {:?}, release {:?}, emitted {:?}; aeon closed since the free read {:?}; lift advance λ_a − λ_s per ring {:?}; {} ns",
                    receipt.phi, receipt.leaders, receipt.release, receipt.emitted, receipt.aeon_closed, receipt.lift_advance, passage.elapsed().as_nanos()
                );
            } else {
                println!(
                    "§assign {label} arm (audio {i}, transcript {j}): Φ {}; decoded face: leaders {:?}, release {:?}, emitted {:?}; {} ns",
                    receipt.phi, receipt.leaders, receipt.release, receipt.emitted, passage.elapsed().as_nanos()
                );
            }
            phi[i][j] = receipt.phi.clone();
        }
    }
    let (p1, p2) = (stages[0].prediction(), stages[1].prediction());
    let (y1, y2) = (y[0].as_ref().unwrap(), y[1].as_ref().unwrap());
    let delta = &phi[0][1] + &phi[1][0] - &phi[0][0] - &phi[1][1];
    let dp: Vec<Rat> = p1.iter().zip(p2).map(|(a, b)| a - b).collect();
    let dy: Vec<Rat> = y1.iter().zip(y2).map(|(a, b)| a - b).collect();
    let interaction = series(&dp, &dy);
    assert_eq!(interaction.1, delta, "{label}: Δ = (p_1 − p_2)ᵀ(y_1 − y_2) with G = I");
    let d = [&phi[0][0] - &phi[1][0], &phi[0][1] - &phi[1][1]];
    let b = (&d[0] + &d[1]) / integer(2);
    let columns = [phi[0][0] < phi[1][0], phi[1][1] < phi[0][1]];
    let line = format!(
        "§assign {label}: Φ_11 {} Φ_12 {} Φ_21 {} Φ_22 {}; Δ {}; b {}; columns {:?}\n  |p_1|² {}\n  |p_2|² {}\n  p_1·y_1 {}\n  p_1·y_2 {}\n  p_2·y_1 {}\n  p_2·y_2 {}\n  |y_1|² {}\n  |y_2|² {}",
        phi[0][0], phi[0][1], phi[1][0], phi[1][1],
        shown(&interaction), b, columns,
        shown(&series(p1, p1)), shown(&series(p2, p2)),
        shown(&series(p1, y1)), shown(&series(p1, y2)), shown(&series(p2, y1)), shown(&series(p2, y2)),
        shown(&series(y1, y1)), shown(&series(y2, y2))
    );
    println!("{line}");
    if let Some(free) = &free {
        println!("§assign {label} free read y°: |y°|² {}; its own face: leaders {:?}", shown(&series(free, free)), free_leaders);
    }
    (delta, line, [p1.to_vec(), p2.to_vec()], [y1.clone(), y2.clone()], columns, free)
}

/// [agent-inferred, October 11; the LibriSpeech record §17, S7] **Correct against swapped training assignment from one
/// complete base.** The transcript base is acquired (training transcripts only). The two training audios and the two
/// held audios are each recorded once from rest, their kept Words shared immutably. One transcript continuation serves
/// both arms: in transcript order `k = 1, 2`, arm C's audio `k` and arm S's audio `σ(k)` (the transposition) are both
/// staged before transcript `k`'s single ingress, and the one terminal read is received twice, depositing `W_C` and
/// `W_S` from copies of one initial contact (an accepted arrival required, else INCOMPLETE). Only the deposit
/// assignment differs, and both contacts are read on the one post-training base. The actual deposited comparisons are
/// read through each contact's objectives (cumulative and absorbed-data). Fresh reception of the seen inputs on the
/// common base ([`square_read`] over the training pair) gives `Δ(W_C)` and `Δ(W_S)`, with the fixed acceptance
/// `Δ(W_C) > 0 > Δ(W_S)`: causal sensitivity of that receiver to the deposit assignment, not fit to the original
/// deposited reads. The held pair's `Δ_held(W_C) > Δ_held(W_S)` is a comparative transfer reading only, its signs and
/// columns reported, never substituted for S5's gate.
fn assign_pass(
    b: u32,
    training: &[(String, String, Vec<i16>, Vec<usize>)],
    held: &[(String, String, Vec<i16>, Vec<usize>)],
    acquisition: &[usize],
) -> String {
    use holonics::hnn::port::{ExecutionPort, Handle};
    use holonics::hnn::wave::{DeclaredMetric, TargetReceiving};
    assert!(training.len() == 2 && held.len() == 2, "two training and two held utterances");
    let started = Instant::now();
    let TranscriptBase { field: field_t, entrance, reference: reference_t, resident: base, moment: moment_t, declared: declared_t } =
        transcript_base(acquisition);
    let (_, _, handles) = reference_t.read(&base).unwrap();
    assert!(handles.iter().all(|(h, _)| !matches!(h, Handle::Pending(_) | Handle::Staged(_))), "the acquired base forks whole");
    let width_t = field_t.ring(1).width();
    let metric = DeclaredMetric::certified(ExactRatMatrix::identity(width_t).unwrap()).unwrap();
    let train_audio: Vec<RecordedUtterance> = training.iter().map(|(id, _, samples, _)| record_utterance(b, id, samples)).collect();
    let held_audio: Vec<RecordedUtterance> = held.iter().map(|(id, _, samples, _)| record_utterance(b, id, samples)).collect();
    let first = &train_audio[0];
    let chart = (first.phases.ring(), first.phases.last_epoch());
    let carrier = first.reference.receiving_carrier(&first.resident, &first.pending).unwrap();
    let features = first.field.word_lattice().map(|w| w.transient()).unwrap();
    let targets = field_t.word_lattice().map(|w| w.transient()).unwrap();
    let initial: TargetReceiving<DeclaredMetric> =
        TargetReceiving::founded(&metric, chart, carrier.carriers.last().unwrap().len(), 0, 1 << 15, 4, features, targets).unwrap();
    // One transcript continuation for both arms: at each training step both arms' audios are staged before the single
    // ingress, and the one terminal read is received twice, depositing W_C and W_S. Only the contact differs.
    let mut transcript = base.fork().unwrap();
    let moment_t = transcript.reissued(moment_t).unwrap();
    let mut contacts = [initial.clone(), initial.clone()];
    let training_started = Instant::now();
    for k in 0..2 {
        let assigned = [k, 1 - k];
        let stages: Vec<_> = (0..2)
            .map(|arm| {
                let r = &train_audio[assigned[arm]];
                let id = format!("arm {} deposit {k}", ["C", "S"][arm]);
                (id.clone(), r.reference.stage_endpoint(&r.resident, &r.pending, chart.1, &transcript, &declared_t, &id, &contacts[arm], &metric).unwrap())
            })
            .collect();
        let encoded = entrance.admit(&field_t, std::slice::from_ref(&training[k].3)).unwrap().remove(0);
        feed(&reference_t, &mut transcript, Some(moment_t), &encoded);
        let pending = reference_t.refine(&mut transcript, &moment_t, &declared_t).unwrap().0;
        for (arm, (id, stage)) in stages.into_iter().enumerate() {
            let r = &train_audio[assigned[arm]];
            let absorbed = contacts[arm].prior_and_absorbed().1;
            let receipt = reference_t.receive_endpoint(&r.resident, &transcript, &pending, stage, &id, &mut contacts[arm], &metric, true).unwrap();
            match &receipt.deposit {
                Some(Ok(step)) if contacts[arm].prior_and_absorbed().1 == absorbed + 1 => {
                    println!("§assign {id} (audio {} with transcript {k}): Φ {}, accepted (moved {}), absorbed {:?}", assigned[arm], receipt.phi, step.moved, contacts[arm].prior_and_absorbed());
                }
                other => {
                    let line = format!("§assign INCOMPLETE: {id} was not accepted: {other:?}");
                    println!("{line}");
                    return line;
                }
            }
        }
        reference_t.discard(&mut transcript, Handle::Pending(pending)).unwrap();
    }
    let (_, _, handles) = reference_t.read(&transcript).unwrap();
    assert!(handles.iter().all(|(h, _)| !matches!(h, Handle::Pending(_) | Handle::Staged(_))), "the common post-training base forks whole");
    println!("§assign training passage (both arms, one continuation): {} ns", training_started.elapsed().as_nanos());
    let mut deltas = Vec::new();
    let mut lines = Vec::new();
    for (arm, contact) in ["C", "S"].iter().zip(&contacts) {
        let (total, absorbed_part) = contact.objectives(&metric).unwrap();
        println!("§assign arm {arm} contact objectives on its own retained statistics (the actual deposited comparisons; relative to the zero map, the target-energy constant omitted): cumulative {total}, absorbed-data {absorbed_part}");
        let train_t: [&[usize]; 2] = [&training[0].3, &training[1].3];
        let held_t: [&[usize]; 2] = [&held[0].3, &held[1].3];
        let (dt, lt, _, _, _, _) = square_read(&format!("arm {arm} seen-inputs fresh reception"), &transcript, &reference_t, &entrance, &field_t, moment_t, &declared_t, contact, &metric, [&train_audio[0], &train_audio[1]], train_t, false);
        let (dh, lh, _, _, _, _) = square_read(&format!("arm {arm} held transfer"), &transcript, &reference_t, &entrance, &field_t, moment_t, &declared_t, contact, &metric, [&held_audio[0], &held_audio[1]], held_t, false);
        deltas.push((dt, dh));
        lines.push(lt);
        lines.push(lh);
    }
    let zero = Rat::from_integer(0.into());
    let in_sample = deltas[0].0 > zero && deltas[1].0 < zero;
    let transfer = deltas[0].1 > deltas[1].1;
    format!(
        "§assign: seen inputs, fresh reception on the common base: Δ(W_C) {} Δ(W_S) {}; acceptance (Δ(W_C) > 0 > Δ(W_S)) {in_sample}; held transfer, comparative only: Δ_held(W_C) {} Δ_held(W_S) {}, difference {}; reading (Δ_held(W_C) > Δ_held(W_S)) {transfer}; total {} ms",
        deltas[0].0, deltas[1].0, deltas[0].1, deltas[1].1, &deltas[0].1 - &deltas[1].1, started.elapsed().as_millis()
    )
}

/// [agent-inferred, October 11; the LibriSpeech record §17, R4 (revised) and S8] **The endpoint news face beside S7's
/// raw law, from one continuation.** S7's base, recordings and transcript continuation, with four contacts received
/// from each training read: C and S under R3 (the raw target `y_T`, printed in S7's own lines, which they must
/// reproduce: A0) and C and S under R4 (each stage binds the participant's executed matched free read `y°`, the target
/// is the news `v = y_T − y°`). Each news stage executes its own free read with it (`Reference::stage_endpoint_news`, a transient
/// copy): two per training step (one per news arm), two per news 2×2 read (one per audio stage; four reads), and one
/// more on the post-training base for D2, 13 executions in all; equality asserts establish one value per base, not
/// one execution. Fixed acceptance: A1 `Δ_news(W_C) > 0 > Δ_news(W_S)` and A2 both of `C_news`'s columns
/// on the fresh reception of the seen inputs; the held pair is comparative only. Readings: D1 the deposit-time news
/// against the fresh news of the same transcript (no predicted value), D2 `M_raw = M_news + M_free` on the raw contacts
/// (exact, `y°` common to the four cells), D3 every decoded face of `p = y° + W f` and `y°`'s own.
fn assign_news_pass(
    b: u32,
    training: &[(String, String, Vec<i16>, Vec<usize>)],
    held: &[(String, String, Vec<i16>, Vec<usize>)],
    acquisition: &[usize],
) -> String {
    use holonics::hnn::port::{ExecutionPort, Handle};
    use holonics::hnn::wave::{DeclaredMetric, TargetReceiving};
    use num_traits::Zero;
    assert!(training.len() == 2 && held.len() == 2, "two training and two held utterances");
    let started = Instant::now();
    let TranscriptBase { field: field_t, entrance, reference: reference_t, resident: base, moment: moment_t, declared: declared_t } =
        transcript_base(acquisition);
    let (_, _, handles) = reference_t.read(&base).unwrap();
    assert!(handles.iter().all(|(h, _)| !matches!(h, Handle::Pending(_) | Handle::Staged(_))), "the acquired base forks whole");
    let width_t = field_t.ring(1).width();
    let metric = DeclaredMetric::certified(ExactRatMatrix::identity(width_t).unwrap()).unwrap();
    let train_audio: Vec<RecordedUtterance> = training.iter().map(|(id, _, samples, _)| record_utterance(b, id, samples)).collect();
    let held_audio: Vec<RecordedUtterance> = held.iter().map(|(id, _, samples, _)| record_utterance(b, id, samples)).collect();
    let first = &train_audio[0];
    let chart = (first.phases.ring(), first.phases.last_epoch());
    let carrier = first.reference.receiving_carrier(&first.resident, &first.pending).unwrap();
    let features = first.field.word_lattice().map(|w| w.transient()).unwrap();
    let targets = field_t.word_lattice().map(|w| w.transient()).unwrap();
    let initial: TargetReceiving<DeclaredMetric> =
        TargetReceiving::founded(&metric, chart, carrier.carriers.last().unwrap().len(), 0, 1 << 15, 4, features, targets).unwrap();
    // Arms: C raw, S raw (S7's law and lines), C news, S news (R4).
    let names = ["C", "S", "C", "S"];
    // Every reading built from contributions is printed as its coordinate series with its sum, never alone.
    let shown = |a: &[Rat], b: &[Rat], scale: &Rat| -> (Rat, String) {
        let terms: Vec<Rat> = a.iter().zip(b).map(|(x, y)| x * y * scale).collect();
        let sum: Rat = terms.iter().cloned().sum();
        let line = format!("{sum} = Σ [{}]", terms.iter().map(ToString::to_string).collect::<Vec<_>>().join(", "));
        (sum, line)
    };
    let one = Rat::from_integer(1.into());
    let mut transcript = base.fork().unwrap();
    let moment_t = transcript.reissued(moment_t).unwrap();
    let mut contacts = [initial.clone(), initial.clone(), initial.clone(), initial.clone()];
    let mut deposited_news: Vec<Vec<Rat>> = Vec::new();
    let training_started = Instant::now();
    for k in 0..2 {
        let assigned = [k, 1 - k, k, 1 - k];
        let stages: Vec<_> = (0..4)
            .map(|arm| {
                let r = &train_audio[assigned[arm]];
                let id = if arm < 2 { format!("arm {} deposit {k}", names[arm]) } else { format!("news arm {} deposit {k}", names[arm]) };
                let stage = if arm < 2 {
                    r.reference.stage_endpoint(&r.resident, &r.pending, chart.1, &transcript, &declared_t, &id, &contacts[arm], &metric).unwrap()
                } else {
                    r.reference.stage_endpoint_news(&r.resident, &r.pending, chart.1, &transcript, &reference_t, &moment_t, &declared_t, &id, &contacts[arm], &metric).unwrap()
                };
                (id, stage)
            })
            .collect();
        let free: Vec<Rat> = stages[2].1.free().expect("a news stage binds its free read").to_vec();
        assert_eq!(stages[3].1.free(), Some(free.as_slice()), "both news arms bind one free read of transcript {k}'s base");
        let encoded = entrance.admit(&field_t, std::slice::from_ref(&training[k].3)).unwrap().remove(0);
        feed(&reference_t, &mut transcript, Some(moment_t), &encoded);
        let pending = reference_t.refine(&mut transcript, &moment_t, &declared_t).unwrap().0;
        let mut news_k: Option<(Vec<Rat>, Option<bool>, Option<Vec<num_bigint::BigInt>>)> = None;
        for (arm, (id, stage)) in stages.into_iter().enumerate() {
            let r = &train_audio[assigned[arm]];
            let absorbed = contacts[arm].prior_and_absorbed().1;
            let receipt = reference_t.receive_endpoint(&r.resident, &transcript, &pending, stage, &id, &mut contacts[arm], &metric, true).unwrap();
            match &receipt.deposit {
                Some(Ok(step)) if contacts[arm].prior_and_absorbed().1 == absorbed + 1 => {
                    println!("§assign {id} (audio {} with transcript {k}): Φ {}, accepted (moved {}), absorbed {:?}", assigned[arm], receipt.phi, step.moved, contacts[arm].prior_and_absorbed());
                }
                other => {
                    let line = format!("§assign INCOMPLETE: {id} was not accepted: {other:?}");
                    println!("{line}");
                    return line;
                }
            }
            if arm >= 2 {
                let v = receipt.news.clone().expect("a news stage's receipt carries its news");
                match &news_k {
                    Some((previous, _, _)) => assert_eq!(previous, &v, "both news arms read one news of transcript {k}"),
                    None => news_k = Some((v, receipt.aeon_closed, receipt.lift_advance.clone())),
                }
            }
        }
        let (v, closed, advance) = news_k.expect("two news arms");
        println!(
            "§news deposit {k}: transcript {k}'s news |v|² {}; free read |y°|² {}; aeon closed since the free read {closed:?}; lift advance λ_a − λ_s per ring {advance:?}",
            shown(&v, &v, &one).1,
            shown(&free, &free, &one).1
        );
        deposited_news.push(v);
        reference_t.discard(&mut transcript, Handle::Pending(pending)).unwrap();
    }
    let (_, _, handles) = reference_t.read(&transcript).unwrap();
    assert!(handles.iter().all(|(h, _)| !matches!(h, Handle::Pending(_) | Handle::Staged(_))), "the common post-training base forks whole");
    println!("§assign training passage (four contacts, one continuation): {} ns", training_started.elapsed().as_nanos());
    // The executed free read of the common post-training base for D2; every news read's stages bind the same one.
    let free = reference_t.endpoint_free(&transcript, &moment_t, &declared_t).unwrap();
    let train_t: [&[usize]; 2] = [&training[0].3, &training[1].3];
    let held_t: [&[usize]; 2] = [&held[0].3, &held[1].3];
    let dot = |a: &[Rat], b: &[Rat]| -> Rat { a.iter().zip(b).map(|(x, y)| x * y).sum() };
    let mut deltas = Vec::new();
    let mut seen_columns = Vec::new();
    let mut seen_targets = Vec::new();
    for (arm, contact) in contacts.iter().enumerate() {
        let tag = if arm < 2 { format!("arm {}", names[arm]) } else { format!("news arm {}", names[arm]) };
        let news = arm >= 2;
        let (total, absorbed_part) = contact.objectives(&metric).unwrap();
        println!("§assign {tag} contact objectives on its own retained statistics (the actual deposited comparisons; relative to the zero map, the target-energy constant omitted): cumulative {total}, absorbed-data {absorbed_part}");
        let (dt, _, pt, yt, ct, ft) = square_read(&format!("{tag} seen-inputs fresh reception"), &transcript, &reference_t, &entrance, &field_t, moment_t, &declared_t, contact, &metric, [&train_audio[0], &train_audio[1]], train_t, news);
        let (dh, _, ph, yh, _, fh) = square_read(&format!("{tag} held transfer"), &transcript, &reference_t, &entrance, &field_t, moment_t, &declared_t, contact, &metric, [&held_audio[0], &held_audio[1]], held_t, news);
        if news {
            assert_eq!(ft.as_deref(), Some(free.reading()), "{tag}: the seen read's stages bind the common base's free read");
            assert_eq!(fh.as_deref(), Some(free.reading()), "{tag}: the held read's stages bind the common base's free read");
        }
        if !news {
            // D2 on the raw contacts: with `v_j = y_j − y°`, `M_raw = M_news + M_free` exactly.
            for (read, p, y) in [("seen-inputs fresh reception", &pt, &yt), ("held transfer", &ph, &yh)] {
                let dp: Vec<Rat> = p[0].iter().zip(&p[1]).map(|(a, b)| a - b).collect();
                let sum: Vec<Rat> = y[0].iter().zip(&y[1]).map(|(a, b)| a + b).collect();
                let v_sum: Vec<Rat> = sum.iter().zip(free.reading()).map(|(s, z)| s - z - z).collect();
                let half = -(Rat::from_integer(1.into()) / integer(2));
                let minus = -Rat::from_integer(1.into());
                let (m_raw, m_raw_series) = shown(&dp, &sum, &half);
                let (m_free, m_free_series) = shown(&dp, free.reading(), &minus);
                let (m_news, m_news_series) = shown(&dp, &v_sum, &half);
                assert_eq!(&m_news + &m_free, m_raw, "{tag} {read}: M_raw = M_news + M_free");
                // For one W and a common y°, Δ is unchanged: (a₁ − a₂)ᵀ(v₁ − v₂) = (a₁ − a₂)ᵀ(y₁ − y₂).
                let dy: Vec<Rat> = y[0].iter().zip(&y[1]).map(|(a, b)| a - b).collect();
                let v: [Vec<Rat>; 2] = std::array::from_fn(|j| y[j].iter().zip(free.reading()).map(|(a, z)| a - z).collect());
                let dv: Vec<Rat> = v[0].iter().zip(&v[1]).map(|(a, b)| a - b).collect();
                assert_eq!(dot(&dp, &dv), dot(&dp, &dy), "{tag} {read}: Δ_news^W = Δ_raw^W");
                println!("§d2 {tag} {read}: M_raw {m_raw_series}\n  M_news {m_news_series}\n  M_free {m_free_series}\n  Δ^W {} unchanged", shown(&dp, &dy, &one).1);
            }
        } else {
            seen_targets.push(yt.clone());
        }
        deltas.push((dt, dh));
        seen_columns.push(ct);
    }
    // D1: the deposit-time news against the fresh news of the same transcript (a reading; no predicted value).
    for k in 0..2 {
        let difference: Vec<Rat> = deposited_news[k].iter().zip(&seen_targets[0][k]).map(|(a, b)| a - b).collect();
        let terms: Vec<String> = difference.iter().map(|d| (d * d).to_string()).collect();
        let norm: Rat = difference.iter().map(|d| d * d).sum();
        println!("§d1 transcript {k}: |v(dep) − v′(fresh)|² {norm} = Σ [{}]", terms.join(", "));
    }
    let zero = Rat::zero();
    let a0_note = "A0 is read by comparing the raw arms' lines with S7's log";
    let a1 = deltas[2].0 > zero && deltas[3].0 < zero;
    let a2 = seen_columns[2] == [true, true];
    format!(
        "§assign-news: raw Δ(W_C) {} Δ(W_S) {} ({a0_note}); news, seen inputs, fresh reception: Δ_news(W_C) {} Δ_news(W_S) {}; A1 (Δ_news(W_C) > 0 > Δ_news(W_S)) {a1}; A2 (C_news's seen columns both true) {a2}, columns {:?}; S_news's seen columns {:?}; held, comparative only: Δ_news,held(W_C) {} Δ_news,held(W_S) {}; total {} ms",
        deltas[0].0, deltas[1].0, deltas[2].0, deltas[3].0, seen_columns[2], seen_columns[3], deltas[2].1, deltas[3].1, started.elapsed().as_millis()
    )
}

/// The prepared pairs (exterior, private): `id \t role \t s16le path \t transcript`, each transcript coded by the
/// exterior codec ([`read_transcripts`]'s).
fn read_pairs(path: &str) -> Vec<(String, String, Vec<i16>, Vec<usize>)> {
    #[allow(clippy::disallowed_methods, reason = "the exterior boundary reads the prepared pairs here (crates/holonics/clippy.toml, guard 7)")]
    let text = std::fs::read_to_string(path).expect("the prepared pairs read");
    text.lines()
        .map(|line| {
            let fields: Vec<&str> = line.split('\t').collect();
            assert_eq!(fields.len(), 4, "a pair line is id, role, path and transcript");
            let labels = fields[3]
                .chars()
                .map(|c| match c {
                    'A'..='Z' => c as usize - 'A' as usize,
                    '\'' => 26,
                    ' ' => 27,
                    other => panic!("a transcript character outside the declared codec: {other:?}"),
                })
                .collect();
            (fields[0].to_string(), fields[1].to_string(), read_raw(fields[2]), labels)
        })
        .collect()
}

/// The process's peak resident set as the kernel reports it (`VmHWM`), or empty where it is not read.
#[allow(clippy::disallowed_methods, reason = "the exterior boundary reads the process's own peak resident set here (crates/holonics/clippy.toml, guard 7)")]
fn peak_resident() -> String {
    std::fs::read_to_string("/proc/self/status")
        .ok()
        .and_then(|status| status.lines().find(|line| line.starts_with("VmHWM")).map(str::to_string))
        .unwrap_or_default()
}

/// **The cost of one actual utterance on the joined bank** (the ring columns record §5j; Codex 68a9f449): N4's
/// joined field at band 12 ([`joined_field`]), one recorded tick per slot, the resident's ring population riding
/// every recorded Word. Slot `k` is refined; slot `k − 1` is compared against the receiver's own perception of slot
/// `k` (the class of least code length in its face, the lowest at a tie: the stream's next perception, a cost
/// diagnostic, not transcript supervision), entered through a declared boundary incidence, and deposited. One line
/// per slot with its elapsed time, split into the refine, the compare and the deposit and the resident's phase
/// times; then the stream closed (its last slot discarded), a save and cold restore, and the peak resident set. Nothing is learned here beyond what the resident's own deposits do; the classes read are not printed.
fn cost_pass(samples: &[i16], declared: usize, budget: u64) {
    use holonics::hnn::constitution::ContinuingState;
    use holonics::hnn::field::Current;
    use holonics::hnn::port::ExecutionPort;
    use holonics::hnn::propagation::Operands;
    use holonics::hnn::receiving::ReceivingPhases;
    use holonics::hnn::reference::{RecordingDeclaration, Reference};
    use holonics::hnn::{BoundaryIncidence, DrivenEntrance};
    let opened = Instant::now();
    let (field, theta, source) = joined_field_within(12, budget);
    let current = Current::at_rest(&field);
    let phases = ReceivingPhases::declare(&field, &theta, &current, &field.receivers()[0]).unwrap();
    let per_slot = phases.junction_steps() - 1;
    let reference = Reference::new(64, budget);
    let mut resident = reference.mount_with(&field, &current, theta.clone()).unwrap();
    let operands = Operands::at_cut(&field, resident.constitution(), resident.current()).unwrap();
    let port = operands.resonators()[source].clone().unwrap();
    let pressure: Vec<Rat> = samples.iter().map(|&s| Rat::new(BigInt::from(s), BigInt::from(1i64 << PCM))).collect();
    let wave = MatchedWave::new(port.admittance().clone(), port.hop().clone(), pressure).unwrap();
    let bind = RecordingDeclaration { ring: source, coordinate: 0, lattice: Some(Lattice::new(STATE_LATTICE)) };
    let alphabet = field.alphabet();
    let entrance = DrivenEntrance::found(&field, source, BoundaryIncidence::declared((0..alphabet).collect()).unwrap()).unwrap();
    let target = |class: usize| entrance.admit(&field, &[vec![class]]).unwrap().remove(0);
    let slots = declared.min(samples.len() / per_slot - 1);
    println!(
        "§cost setup {} ms; samples {}; slots {slots} of {declared} declared; ticks per slot {per_slot}; alphabet {alphabet}",
        opened.elapsed().as_millis(),
        samples.len()
    );
    let started = Instant::now();
    let mut previous = None;
    let mut landed_total = 0usize;
    // The budget's answers over the run, by kind and locus: precision forgettings and confidence forgettings.
    let mut forgettings: std::collections::BTreeMap<String, usize> = std::collections::BTreeMap::new();
    for k in 0..slots {
        let before = resident.wall().phases();
        let t0 = Instant::now();
        let (id, read) =
            reference.refine_recorded(&mut resident, &phases, &wave, k * per_slot, (k == 0).then_some(bind)).unwrap();
        let refine = t0.elapsed();
        let face = &read.forward.present().expect("a refine publishes its faces").faces[0];
        let lengths: Vec<Rat> = (0..alphabet).map(|class| face.code_length(class).unwrap().upper).collect();
        let perceived = (0..alphabet).min_by(|a, b| lengths[*a].cmp(&lengths[*b]).then(a.cmp(b))).unwrap();
        let (mut compare, mut deposit, mut landed) = (Default::default(), Default::default(), 0usize);
        if let Some(earlier) = previous {
            let t1 = Instant::now();
            let (staged, _) = reference.compare(&mut resident, earlier, &target(perceived)).unwrap();
            compare = t1.elapsed();
            let t2 = Instant::now();
            let deposited = reference.deposit(&mut resident, staged).unwrap();
            deposit = t2.elapsed();
            landed = deposited
                .deposit
                .steps
                .iter()
                .filter(|(locus, step)| !deposited.deposit.vanished.contains(&(*locus, step.family)))
                .count();
            landed_total += landed;
            for forgetting in &deposited.deposit.forgotten {
                let kind = match forgetting.kind {
                    holonics::hnn::constitution::Forgotten::Precision => "precision",
                    holonics::hnn::constitution::Forgotten::Confidence { .. } => "confidence",
                };
                *forgettings.entry(format!("{:?}/{kind}", forgetting.locus)).or_default() += 1;
            }
            // The deposit's own readings at every 512th slot: what its successor computation carries.
            if k % 512 == 0 {
                let reading = &deposited.deposit;
                let charts: Vec<String> = reading
                    .charts
                    .iter()
                    .map(|(locus, chart)| {
                        format!(
                            "{locus:?} exponent {} refinements {} cold {} residual bits {}",
                            chart.exponent, chart.refinements, chart.cold, chart.residual_bits
                        )
                    })
                    .collect();
                let steps: Vec<String> = reading
                    .steps
                    .iter()
                    .map(|(locus, step)| {
                        format!(
                            "{locus:?}/{:?} 2^{} curvature bits {} alignment bits {}",
                            step.family,
                            step.step.exponent,
                            step.step.curvature.numer().bits() + step.step.curvature.denom().bits(),
                            step.step.alignment.numer().bits() + step.step.alignment.denom().bits()
                        )
                    })
                    .collect();
                println!("§cost deposit steps {k}: [{}]", steps.join("; "));
                // The carrier census by locus: where the retained bits live.
                let census: Vec<String> = resident
                    .constitution()
                    .carrier_bits_by_locus()
                    .iter()
                    .filter(|(_, bits)| bits.total() > 0)
                    .map(|(locus, bits)| {
                        format!("{locus:?} entries {} remainders {} solved {}", bits.entries, bits.remainders, bits.solved)
                    })
                    .collect();
                println!("§cost census {k}: [{}]", census.join("; "));
                println!(
                    "§cost deposit {k}: steps {}; vanished {}; released {}; forgotten {}; backtracks {}; refined {}; bits {}; charts [{}]",
                    reading.steps.len(),
                    reading.vanished.len(),
                    reading.released.len(),
                    reading.forgotten.len(),
                    reading.backtracks.len(),
                    reading.refined.len(),
                    reading.bits,
                    charts.join("; ")
                );
            }
        }
        previous = Some(id);
        let after = resident.wall().phases();
        let split: Vec<String> = before
            .iter()
            .zip(&after)
            .filter(|((_, a), (_, b))| b > a)
            .map(|((name, a), (_, b))| format!("{name} {}", (*b - *a).as_micros()))
            .collect();
        println!(
            "§cost slot {k}: {} ms (refine {} µs, compare {} µs, deposit {} µs); landed {landed}; phases µs [{}]; state bits {}",
            t0.elapsed().as_millis(),
            refine.as_micros(),
            compare.as_micros(),
            deposit.as_micros(),
            split.join(", "),
            resident.state_bits()
        );
    }
    // The last slot has no next perception: it is discarded, so the state saves with no pending slot.
    if let Some(last) = previous {
        reference.discard(&mut resident, holonics::hnn::port::Handle::Pending(last)).unwrap();
    }
    let run = started.elapsed();
    let t3 = Instant::now();
    let saved = resident.continuing_state(source);
    let serialized = t3.elapsed();
    let restored = saved.as_ref().ok().map(|state| {
        let text = state.to_text();
        let t4 = Instant::now();
        let state = ContinuingState::from_text(&text).unwrap();
        let mounted = reference.mount_continued(&field, &current, theta.clone(), &state).is_ok();
        (text.len(), t4.elapsed(), mounted)
    });
    let peak = peak_resident();
    println!("§cost forgettings (budget {budget}): {forgettings:?}");
    println!(
        "§cost run {} ms over {slots} slots; landed steps {landed_total}; save {} µs ({}); restore {:?}; {peak}",
        run.as_millis(),
        serialized.as_micros(),
        saved.as_ref().map_or_else(|e| format!("refused: {e:?}"), |_| "ok".to_string()),
        restored.map(|(bytes, time, ok)| format!("{bytes} bytes in {} µs, mounted {ok}", time.as_micros()))
    );
    println!(
        "§cost cumulative phases µs: {:?}",
        resident.wall().phases().iter().map(|(name, time)| (name, time.as_micros())).collect::<Vec<_>>()
    );
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let started = Instant::now();
    match args.get(1).map(String::as_str) {
        Some("athena-probe") => {
            use holonics::hnn::field::Current;
            use holonics::hnn::propagation::Operands;
            for (period, exponent, resonator, founded) in
                [(29, 0, true, true), (29, 0, true, false), (29, 0, false, false), (29, 2, true, true), (5, 0, true, true), (8, 0, true, true), (16, 0, true, true)]
            {
                let (field, theta, _, _) = joined_text_field_with(12, 1 << 16, period, exponent, resonator, founded);
                let current = Current::at_rest(&field);
                let read = Operands::at_cut(&field, &theta, &current).map(|_| "ok".to_string()).unwrap_or_else(|e| format!("{e:?}"));
                let lattice = field.word_lattice().map(|w| format!("chart 2^-{} target 2^-{} transient 2^-{}", w.chart_exponent(), w.target_exponent(), w.transient_exponent()));
                println!("§probe text period {period}, contact exponent {exponent}, resonator {resonator}, founded {founded}: {read}; word lattice {lattice:?}");
            }
        }
        Some("athena") => {
            // athena <training.tsv> <held.tsv> <passes> <budget bits B_Θ> [J|T|X:<seed>|I] [post-training-cut-out]
            let training = read_pairs(&args[2]);
            let held = read_pairs(&args[3]);
            let passes: usize = args[4].parse().unwrap();
            let budget: u64 = args.get(5).expect("declare the finite-workload constitution policy in bits").parse().unwrap();
            athena_pass(&training, &held, passes, budget, &AthenaPhase::Whole(args.get(7).cloned()), AthenaArm::read(args.get(6)));
        }
        Some("athena-train") => {
            // athena-train <training.tsv> <held.tsv> <passes> <state-out> <budget bits B_Θ> [J|T|X:<seed>|I]
            let training = read_pairs(&args[2]);
            let held = read_pairs(&args[3]);
            let passes: usize = args[4].parse().unwrap();
            let budget: u64 = args.get(6).expect("declare the finite-workload constitution policy in bits").parse().unwrap();
            athena_pass(&training, &held, passes, budget, &AthenaPhase::Train(args[5].clone()), AthenaArm::read(args.get(7)));
        }
        Some("athena-held") => {
            // athena-held <state-in> <training.tsv> <held.tsv> <passes> <budget bits B_Θ> [J|T|X:<seed>|I]
            let training = read_pairs(&args[3]);
            let held = read_pairs(&args[4]);
            let passes: usize = args[5].parse().unwrap();
            let budget: u64 = args.get(6).expect("declare the finite-workload constitution policy in bits").parse().unwrap();
            athena_pass(&training, &held, passes, budget, &AthenaPhase::Held(args[2].clone()), AthenaArm::read(args.get(7)));
        }
        Some("cost") => {
            // cost <in.s16le> <slots> [budget bits B_Θ; the joined field's 2^24 when absent]
            let samples = read_raw(&args[2]);
            let slots: usize = args[3].parse().unwrap();
            let budget: u64 = args.get(4).map_or(1 << 24, |b| b.parse().unwrap());
            assert!(!samples.is_empty(), "a nonempty utterance");
            cost_pass(&samples, slots, budget);
        }
        Some("identity") => {
            let (rate, samples) = read_wav(&args[2]);
            let threads: u32 = args.get(3).map_or(12, |x| x.parse().unwrap());
            assert!(!samples.is_empty() && threads > 0, "a nonempty recording and at least one thread");
            println!("§identity {} ticks at {rate} per second, {RINGS} rings on {threads} threads", samples.len());
            run(threads, |b| identity_pass(b, &samples));
        }
        Some("receive") => {
            let samples = read_raw(&args[2]);
            let rate: u32 = args[3].parse().unwrap();
            let extent: usize = args[4].parse().unwrap();
            let threads: u32 = args.get(5).map_or(12, |x| x.parse().unwrap());
            assert!(threads > 0, "at least one thread");
            assert!(!samples.is_empty() && samples.len() == extent, "the decoded PCM has the manifest's native extent");
            println!("§receive {} ticks at the manifest's {rate} per second, {RINGS} rings on {threads} threads", samples.len());
            run(threads, |b| receive_pass(b, &samples));
        }
        Some("regions") => {
            let samples = read_raw(&args[2]);
            let rate: u32 = args[3].parse().unwrap();
            let extent: usize = args[4].parse().unwrap();
            let threads: u32 = args.get(5).map_or(12, |x| x.parse().unwrap());
            let rings: Vec<u32> = args.get(6).map_or((0..RINGS).collect(), |x| x.split(',').map(|r| r.parse().unwrap()).collect());
            assert!(threads > 0, "at least one thread");
            assert!(!samples.is_empty() && samples.len() == extent, "the decoded PCM has the manifest's native extent");
            println!("§regions {} ticks at the manifest's {rate} per second, regions of {REGION}, rings {rings:?} on {threads} threads", samples.len());
            run_rings(threads, &rings, |b| regions_pass(b, &samples));
        }
        Some("keys") => {
            // keys <train path:extent,...> <held path:extent,...> [threads] [rings]
            let list = |arg: &str| -> Vec<(String, Vec<i16>)> {
                arg.split(',')
                    .map(|item| {
                        let (path, extent) = item.rsplit_once(':').expect("path:extent");
                        let samples = read_raw(path);
                        assert!(!samples.is_empty() && samples.len() == extent.parse::<usize>().unwrap(), "the manifest's native extent of {path}");
                        (path.rsplit('/').next().unwrap().trim_end_matches(".s16le").to_string(), samples)
                    })
                    .collect()
            };
            let training = list(&args[2]);
            let held = list(&args[3]);
            let threads: u32 = args.get(4).map_or(12, |x| x.parse().unwrap());
            let rings: Vec<u32> = args.get(5).map_or((0..RINGS).collect(), |x| x.split(',').map(|r| r.parse().unwrap()).collect());
            assert!(threads > 0, "at least one thread");
            println!(
                "§keys training {:?}, held {:?}; regions of {REGION}, octants, frames up to {KEY_FRAME_BOUND} holding {OCTANTS} cells, held prefix {HELD_PREFIX}; rings {rings:?} on {threads} threads",
                training.iter().map(|(id, s)| (id.clone(), s.len())).collect::<Vec<_>>(),
                held.iter().map(|(id, s)| (id.clone(), s.len())).collect::<Vec<_>>()
            );
            run_rings(threads, &rings, |b| keys_pass(b, &training, &held));
        }
        Some("periodicity") => {
            // periodicity <train path:extent,...> <held path:extent,...> [threads] [rings]
            let list = |arg: &str| -> Vec<(String, Vec<i16>)> {
                arg.split(',')
                    .map(|item| {
                        let (path, extent) = item.rsplit_once(':').expect("path:extent");
                        let samples = read_raw(path);
                        assert!(!samples.is_empty() && samples.len() == extent.parse::<usize>().unwrap(), "the manifest's native extent of {path}");
                        (path.rsplit('/').next().unwrap().trim_end_matches(".s16le").to_string(), samples)
                    })
                    .collect()
            };
            let training = list(&args[2]);
            let held = list(&args[3]);
            let threads: u32 = args.get(4).map_or(12, |x| x.parse().unwrap());
            let rings: Vec<u32> = args.get(5).map_or((0..RINGS).collect(), |x| x.split(',').map(|r| r.parse().unwrap()).collect());
            assert!(threads > 0, "at least one thread");
            println!("§periodicity: regions of {REGION}, octants, frames up to {KEY_FRAME_BOUND}; rings {rings:?} on {threads} threads");
            run_rings(threads, &rings, |b| periodicity_pass(b, &training, &held));
        }
        Some("joined") => {
            // joined <in.s16le> <extent> <ring> <prefix> <chunk,chunk,...>
            let samples = read_raw(&args[2]);
            let extent: usize = args[3].parse().unwrap();
            let b: u32 = args[4].parse().unwrap();
            let prefix: usize = args[5].parse().unwrap();
            let chunks: Vec<usize> = args[6].split(',').map(|c| c.parse().unwrap()).collect();
            assert!(!samples.is_empty() && samples.len() == extent, "the decoded PCM has the manifest's native extent");
            assert!(prefix > 0 && prefix <= extent && chunks.iter().all(|&c| c > 0), "a declared prefix and positive chunks");
            println!("{}", joined_pass(b, &samples[..prefix], &chunks));
        }
        Some("learn") => {
            // learn <in.s16le> <extent> <ring> <train ticks> <held ticks>
            let samples = read_raw(&args[2]);
            let extent: usize = args[3].parse().unwrap();
            let b: u32 = args[4].parse().unwrap();
            let train: usize = args[5].parse().unwrap();
            let held: usize = args[6].parse().unwrap();
            assert!(!samples.is_empty() && samples.len() == extent, "the decoded PCM has the manifest's native extent");
            assert!(train > 0 && train + held <= extent, "a declared training span and held span within the utterance");
            println!("{}", learn_pass(b, &samples, train, held));
        }
        Some("prequential") => {
            // prequential <in.s16le> <extent> <ring> <train ticks> <later ticks>
            let samples = read_raw(&args[2]);
            let extent: usize = args[3].parse().unwrap();
            let b: u32 = args[4].parse().unwrap();
            let train: usize = args[5].parse().unwrap();
            let held: usize = args[6].parse().unwrap();
            assert!(!samples.is_empty() && samples.len() == extent, "the decoded PCM has the manifest's native extent");
            assert!(train > 1 && held > 0 && train + held <= extent, "a declared training span and a later span within the utterance");
            println!("{}", prequential_pass(b, &samples, train, held));
        }
        Some("news") => {
            // news <in.s16le> <extent> <ring> <train ticks> <later ticks> [<held.s16le> <held extent>]
            let samples = read_raw(&args[2]);
            let extent: usize = args[3].parse().unwrap();
            let b: u32 = args[4].parse().unwrap();
            let train: usize = args[5].parse().unwrap();
            let held: usize = args[6].parse().unwrap();
            assert!(!samples.is_empty() && samples.len() == extent, "the decoded PCM has the manifest's native extent");
            assert!(train > 1 && held > 0 && train + held <= extent, "a declared training span and a later span within the utterance");
            let heldout = args.get(7).map(|path| {
                let utterance = read_raw(path);
                let extent: usize = args[8].parse().unwrap();
                assert!(!utterance.is_empty() && utterance.len() == extent, "the held utterance's decoded PCM has its manifest's native extent");
                utterance
            });
            println!("{}", news_pass(b, &samples, train, held, heldout.as_deref()));
        }
        Some("closed") => {
            // closed <in.s16le> <extent> <ring> <prefix ticks> <horizon ticks> <tolerance numerator/denominator>
            let samples = read_raw(&args[2]);
            let extent: usize = args[3].parse().unwrap();
            let b: u32 = args[4].parse().unwrap();
            let prefix: usize = args[5].parse().unwrap();
            let horizon: usize = args[6].parse().unwrap();
            let (numerator, denominator) = args[7].split_once('/').expect("a tolerance n/d");
            let tolerance = Rat::new(numerator.parse::<BigInt>().unwrap(), denominator.parse::<BigInt>().unwrap());
            assert!(!samples.is_empty() && samples.len() == extent, "the decoded PCM has the manifest's native extent");
            assert!(prefix > 2 && horizon > 0 && prefix + horizon <= extent, "a declared prefix and horizon within the utterance");
            println!("{}", closed_pass(b, &samples, prefix, horizon, tolerance));
        }
        Some("transcript-chart") => {
            // transcript-chart <prepared transcripts, one per line> <count> <work ceiling per frame>
            let transcripts = read_transcripts(&args[2]);
            let count: usize = args[3].parse().unwrap();
            let ceiling: u64 = args[4].parse().unwrap();
            assert!(count > 0 && count <= transcripts.len(), "a declared count within the prepared transcripts");
            println!("{}", transcript_chart_pass(&transcripts, count, ceiling));
        }
        Some("pairs") => {
            // pairs <prepared pairs> <prepared training transcripts> <acquisition labels> [ring]
            let pairs = read_pairs(&args[2]);
            let count: usize = args[4].parse().unwrap();
            let acquisition: Vec<usize> = read_transcripts(&args[3])
                .iter()
                .flat_map(|t| t.iter().copied().chain(std::iter::once(27)))
                .take(count)
                .collect();
            let b: u32 = args.get(5).map_or(12, |b| b.parse().unwrap());
            println!("{}", pairs_pass(b, &pairs, &acquisition));
        }
        Some("swap") => {
            // swap <prepared training pairs> <prepared held pairs (two)> <prepared training transcripts> <acquisition labels> [ring]
            let training = read_pairs(&args[2]);
            let held = read_pairs(&args[3]);
            let count: usize = args[5].parse().unwrap();
            let acquisition: Vec<usize> = read_transcripts(&args[4])
                .iter()
                .flat_map(|t| t.iter().copied().chain(std::iter::once(27)))
                .take(count)
                .collect();
            let b: u32 = args.get(6).map_or(12, |b| b.parse().unwrap());
            println!("{}", swap_pass(b, &training, &held, &acquisition));
        }
        Some("assign") => {
            // assign <prepared training pairs (two)> <prepared held pairs (two)> <prepared training transcripts> <acquisition labels> [ring]
            let training = read_pairs(&args[2]);
            let held = read_pairs(&args[3]);
            let count: usize = args[5].parse().unwrap();
            let acquisition: Vec<usize> = read_transcripts(&args[4])
                .iter()
                .flat_map(|t| t.iter().copied().chain(std::iter::once(27)))
                .take(count)
                .collect();
            let b: u32 = args.get(6).map_or(12, |b| b.parse().unwrap());
            println!("{}", assign_pass(b, &training, &held, &acquisition));
        }
        Some("assign-news") => {
            // assign-news <prepared training pairs (two)> <prepared held pairs (two)> <prepared training transcripts> <acquisition labels> [ring]
            let training = read_pairs(&args[2]);
            let held = read_pairs(&args[3]);
            let count: usize = args[5].parse().unwrap();
            let acquisition: Vec<usize> = read_transcripts(&args[4])
                .iter()
                .flat_map(|t| t.iter().copied().chain(std::iter::once(27)))
                .take(count)
                .collect();
            let b: u32 = args.get(6).map_or(12, |b| b.parse().unwrap());
            println!("{}", assign_news_pass(b, &training, &held, &acquisition));
        }
        Some("entrance-cost") => {
            // entrance-cost <class counts, comma-separated>
            let sizes: Vec<u64> = args[2].split(',').map(|a| a.parse().unwrap()).collect();
            println!("{}", entrance_cost_pass(&sizes));
        }
        Some("calibrate") => {
            // calibrate <train path:extent,...> <ceiling> [threads] [rings]
            let training: Vec<(String, Vec<i16>)> = args[2]
                .split(',')
                .map(|item| {
                    let (path, extent) = item.rsplit_once(':').expect("path:extent");
                    let samples = read_raw(path);
                    assert!(!samples.is_empty() && samples.len() == extent.parse::<usize>().unwrap(), "the manifest's native extent of {path}");
                    (path.rsplit('/').next().unwrap().trim_end_matches(".s16le").to_string(), samples)
                })
                .collect();
            let ceiling: u64 = args[3].parse().unwrap();
            let threads: u32 = args.get(4).map_or(12, |x| x.parse().unwrap());
            let rings: Vec<u32> = args.get(5).map_or((0..RINGS).collect(), |x| x.split(',').map(|r| r.parse().unwrap()).collect());
            assert!(threads > 0, "at least one thread");
            println!(
                "§calibration training {:?}; octants; frames [3, 8], [5, 8], [7, 8], [9, 8]; work ceiling {ceiling} per frame; rings {rings:?} on {threads} threads",
                training.iter().map(|(id, s)| (id.clone(), s.len())).collect::<Vec<_>>()
            );
            run_rings(threads, &rings, |b| calibration_pass(b, &training, ceiling));
        }
        _ => panic!("usage: bank_kernel identity <in.wav> [threads] | receive <in.s16le> <rate> <extent> [threads] | regions <in.s16le> <rate> <extent> [threads] [rings] | keys <train path:extent,...> <held path:extent,...> [threads] [rings]"),
    }
    println!("§done {} ns since launch", started.elapsed().as_nanos());
}

/// The rings are disjoint: `threads` workers take them in turn, each printing its ring's line.
fn run(threads: u32, pass: impl Fn(u32) -> String + Sync) {
    let next = std::sync::atomic::AtomicU32::new(0);
    std::thread::scope(|scope| {
        for _ in 0..threads {
            scope.spawn(|| {
                loop {
                    let b = next.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
                    if b >= RINGS {
                        break;
                    }
                    println!("{}", pass(b));
                }
            });
        }
    });
}

/// The declared rings, taken in turn by `threads` workers, each printing its ring's line.
fn run_rings(threads: u32, rings: &[u32], pass: impl Fn(u32) -> String + Sync) {
    let next = std::sync::atomic::AtomicUsize::new(0);
    std::thread::scope(|scope| {
        for _ in 0..threads {
            scope.spawn(|| {
                loop {
                    let i = next.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
                    let Some(&b) = rings.get(i) else { break };
                    println!("{}", pass(b));
                }
            });
        }
    });
}
