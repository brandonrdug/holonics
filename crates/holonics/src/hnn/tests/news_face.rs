//! The recorded news face (`hnn::reference::{RecordedProspect, RecordedArrival}`; the LibriSpeech record §14;
//! Codex's consumer 989b4a18): the zero-drive prospect is the executed step's own law and moves nothing; a staged
//! prospect is blind to the next pressure; every mismatch is refused whole; the translated comparison is the news
//! comparison and the deposit is the target face's unchanged law on the news; the continuing and frozen faces
//! keep their complete states.

use num_bigint::BigInt;
use num_traits::{One, Zero};

use crate::compression::landmark::context::{BaseMeasure, StopPrior};
use crate::geometry::{RatVec3, screw::ScrewGenerator};
use crate::hnn::constitution::{Constitution, Lattice};
use crate::hnn::field::{ConstitutionRead, ContactDeclaration, CribDeclaration, Current, Field, ReceiverDeclaration};
use crate::hnn::port::{ExecutionPort, Handle, PendingId};
use crate::hnn::propagation::Operands;
use crate::hnn::receiving::ReceivingPhases;
use crate::hnn::reference::{RecordedProspect, RecordingDeclaration, Reference, Resident};
use crate::hnn::ring::ResonatorMaterial;
use crate::hnn::wave::{MatchedWave, ModalReader, TargetReceiving, WavePort};
use crate::hnn::{FieldDeclaration, HnnError, RingDeclaration};
use crate::ratio::linear::ExactRatMatrix;
use crate::ratio::{Rat, integer, rat};

const SOURCE: usize = 1;

/// The bank's joined fixture at band 12 (`examples/bank_kernel.rs`, `joined_field`): a receiving ring and the
/// recorded source ring joined by one contact, one recorded tick per slot.
fn bank_field() -> (Field, Constitution) {
    let t = rat(1, 50) * Rat::new(BigInt::from(6).pow(12), BigInt::from(5).pow(12));
    let a = &t / integer(32);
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
            rings: vec![ring(2, vec![0], integer(2)), ring(2, vec![0, 1], integer(1) / (integer(4) * &a))],
            contacts: vec![ContactDeclaration { from: 0, to: 1, channel: vec![(0, 0), (1, 1)], admittance: integer(2), exponent: integer(0) }],
            loops: Vec::new(),
            sources: vec![SOURCE],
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
    let width = field.ring(SOURCE).width();
    let identity = ExactRatMatrix::identity(width).unwrap();
    let stiffness = integer(4) * (&a * &a + &t * &t);
    let material = ResonatorMaterial::new(identity.clone(), identity.scaled(&stiffness), ExactRatMatrix::zero(width, width).unwrap(), None).unwrap();
    let theta = Constitution::initial(&field, 1 << 24).unwrap().with_ring_resonator(&field, SOURCE, material).unwrap();
    (field, theta)
}

/// Exact amplitudes on the 16-bit PCM grain `2^(−15)`: a mechanical drive, not a sound.
fn pressures(ticks: usize, salt: i64) -> Vec<Rat> {
    (0..ticks as i64).map(|n| rat(((n + salt) * 7919 % 4001) - 2000, 1 << 15)).collect()
}

struct Bench {
    reference: Reference,
    resident: Resident,
    phases: ReceivingPhases,
    reader: ModalReader,
    features: Lattice,
    bind: RecordingDeclaration,
}

fn bench_on(field: &Field, theta: Constitution, lattice: u32) -> Bench {
    let current = Current::at_rest(field);
    let phases = ReceivingPhases::declare(field, &theta, &current, &field.receivers()[0]).unwrap();
    assert_eq!(phases.junction_steps() - 1, 1, "one recorded tick per slot");
    let reference = Reference::new(64, u64::MAX);
    let resident = reference.mount_with(field, &current, theta).unwrap();
    let mut operands = Operands::at_cut(field, resident.constitution(), resident.current()).unwrap();
    let port = WavePort::on_lattice(operands.exact_resonator(SOURCE).unwrap().clone(), 0, Lattice::new(lattice)).unwrap();
    let reader = ModalReader::identity(&port, integer(1), integer(1), integer(1)).unwrap();
    let features = field.word_lattice().map(|w| w.transient()).expect("the field's word lattice");
    let bind = RecordingDeclaration { ring: SOURCE, coordinate: 0, lattice: Some(Lattice::new(lattice)) };
    Bench { reference, resident, phases, reader, features, bind }
}

fn wave_of(bench: &Bench, samples: Vec<Rat>) -> MatchedWave {
    let operands = Operands::at_cut(bench.resident.field(), bench.resident.constitution(), bench.resident.current()).unwrap();
    let resonator = operands.resonators()[SOURCE].clone().unwrap();
    MatchedWave::new(resonator.admittance().clone(), resonator.hop().clone(), samples).unwrap()
}

impl Bench {
    fn refine(&mut self, wave: &MatchedWave, from: usize) -> PendingId {
        let bind = (from == 0).then_some(self.bind);
        self.reference.refine_recorded(&mut self.resident, &self.phases, wave, from, bind).unwrap().0
    }

    fn face(&self, pending: &PendingId) -> TargetReceiving {
        let carrier = self.reference.receiving_carrier(&self.resident, pending).unwrap();
        let columns = carrier.carriers.last().unwrap().len();
        let bound = self.resident.field().ring(0).width() as u64;
        TargetReceiving::founded(&self.reader, (self.phases.ring(), self.phases.last_epoch()), columns, 0, 1 << 15, bound, self.features, self.bind.lattice.unwrap()).unwrap()
    }

    fn stage(&self, pending: &PendingId) -> Result<RecordedProspect, HnnError> {
        self.reference.recorded_prospect(&self.resident, pending, self.phases.last_epoch(), &self.reader)
    }
}

/// `½ xᵀ G x` under the reader's metric.
fn half_quadratic(reader: &ModalReader, x: &[Rat]) -> Rat {
    let g = reader.metric(x).unwrap();
    x.iter().zip(&g).map(|(a, b)| a * b).sum::<Rat>() / integer(2)
}

/// **The zero-drive prospect is the executed step's own law, and moves nothing**: staging reads the kept word's
/// carry, which is the resident's held recording; nothing changes; the base is the reader's reading of the free
/// prospect; and the same law under the actual next pressure is the executed successor, state and remainders.
#[test]
fn the_free_prospect_is_the_executed_steps_law_and_moves_nothing() {
    let (field, theta) = bank_field();
    let mut bench = bench_on(&field, theta, 32);
    let wave = wave_of(&bench, pressures(8, 0));
    let first = bench.refine(&wave, 0);
    let held = bench.resident.recording().unwrap().clone();
    let prospect = bench.stage(&first).unwrap();
    assert_eq!(bench.resident.recording(), Some(&held), "staging changes no live state");
    assert_eq!(bench.stage(&first).unwrap(), prospect, "staging is read-only and repeatable");
    let free = held.free_prospect().unwrap();
    assert_eq!(prospect.base(), bench.reader.read([&free[0], &free[1]]).unwrap().as_slice());
    assert_eq!(prospect.clock(), held.ticks());
    let executed = held.prospect(&wave.samples()[1]).unwrap();
    bench.refine(&wave, 1);
    let next = bench.resident.recording().unwrap();
    assert_eq!(next.ticks(), held.ticks() + 1);
    assert_eq!(next.state(), [executed[0].as_slice(), executed[1].as_slice()]);
    let arrival = bench.reference.recorded_arrival(&bench.resident, &prospect).unwrap();
    let news: Vec<Rat> = arrival.reading().iter().zip(prospect.base()).map(|(y, b)| y - b).collect();
    assert_eq!(arrival.news(), news.as_slice());
    assert!(arrival.news().iter().all(|x| Lattice::new(32).contains(x)), "the news lies on the declared target lattice");
}

/// **A staged prospect is blind to the next pressure**: two residents with the same past and different next
/// pressures stage equal prospects and equal predictions; only their arrivals differ.
#[test]
fn a_staged_prospect_is_blind_to_the_next_pressure() {
    let (field, theta) = bank_field();
    let mut one = bench_on(&field, theta.clone(), 32);
    let mut other = bench_on(&field, theta, 32);
    let mut changed = pressures(8, 0);
    changed[2] = -changed[2].clone() + rat(1, 1 << 15);
    let (wave, wave_changed) = (wave_of(&one, pressures(8, 0)), wave_of(&other, changed));
    one.refine(&wave, 0);
    other.refine(&wave_changed, 0);
    let (held_one, held_other) = (one.refine(&wave, 1), other.refine(&wave_changed, 1));
    let face = one.face(&held_one);
    let (p_one, p_other) = (one.stage(&held_one).unwrap(), other.stage(&held_other).unwrap());
    // Each prospect binds its own resident's pending read (G14: two occurrences, never one), and every
    // represented value it stages is equal.
    assert_ne!(p_one, p_other);
    assert_eq!(
        (p_one.base(), p_one.carrier(), p_one.chart(), p_one.clock()),
        (p_other.base(), p_other.carrier(), p_other.chart(), p_other.clock())
    );
    assert_eq!(p_one.predict(&face).unwrap(), p_other.predict(&face).unwrap());
    one.refine(&wave, 2);
    other.refine(&wave_changed, 2);
    let (a_one, a_other) = (
        one.reference.recorded_arrival(&one.resident, &p_one).unwrap(),
        other.reference.recorded_arrival(&other.resident, &p_other).unwrap(),
    );
    assert_ne!(a_one.news(), a_other.news());
}

/// **Every mismatch is refused whole**: a stale prospect (staged after the next refine), an arrival before its hop
/// or two hops on, after its pending read is discarded, on another resident whose recording runs another lattice
/// (a declaration mismatch; the binding is local to one resident, and a foreign resident with matching identifiers,
/// declarations and clock is not a certified lineage);
/// a deposit into a face of another chart, another reader, or whose target lattice the news does not lie on. The
/// face is unchanged by every refusal.
#[test]
fn every_mismatch_is_refused_whole() {
    let (field, theta) = bank_field();
    let mut bench = bench_on(&field, theta.clone(), 32);
    let wave = wave_of(&bench, pressures(8, 0));
    // A pending read of another resident on the same declaration (G14: no handle is built from a
    // number): this resident holds no slot under it.
    let mut other = bench_on(&field, theta.clone(), 32);
    let foreign = other.refine(&wave, 0);
    assert!(matches!(bench.stage(&foreign), Err(HnnError::UnknownHandle { .. })));
    let first = bench.refine(&wave, 0);
    let prospect = bench.stage(&first).unwrap();
    assert!(bench.reference.recorded_arrival(&bench.resident, &prospect).is_err(), "no hop yet");
    let second = bench.refine(&wave, 1);
    assert!(bench.stage(&first).is_err(), "a stale prospect");
    let later = bench.stage(&second).unwrap();
    bench.refine(&wave, 2);
    assert!(bench.reference.recorded_arrival(&bench.resident, &prospect).is_err(), "two hops on");
    // Another resident, its recording on another lattice, at the same clock and pending numbering.
    let mut coarse = bench_on(&field, theta, 30);
    let coarse_wave = wave_of(&coarse, pressures(8, 0));
    coarse.refine(&coarse_wave, 0);
    coarse.refine(&coarse_wave, 1);
    coarse.refine(&coarse_wave, 2);
    assert!(coarse.reference.recorded_arrival(&coarse.resident, &later).is_err(), "another recording");
    // The face's refusals leave it whole.
    let arrival = bench.reference.recorded_arrival(&bench.resident, &later).unwrap();
    let face = bench.face(&second);
    let mut other_chart = TargetReceiving::founded(&bench.reader, (bench.phases.ring(), bench.phases.last_epoch() + 1), later.carrier().len(), 0, 1 << 15, 2, bench.features, Lattice::new(32)).unwrap();
    let before = other_chart.clone();
    assert!(later.correction(&other_chart).is_err());
    assert!(bench.reference.recorded_arrival(&bench.resident, &later).unwrap().deposit(&mut other_chart).is_err());
    assert_eq!(other_chart, before);
    let doubled = {
        let mut operands = Operands::at_cut(&field, bench.resident.constitution(), bench.resident.current()).unwrap();
        let port = WavePort::at_rest(operands.exact_resonator(SOURCE).unwrap().clone(), 0).unwrap();
        ModalReader::identity(&port, integer(2), integer(1), integer(1)).unwrap()
    };
    assert_ne!(doubled, bench.reader);
    let mut other_reader = TargetReceiving::founded(&doubled, face.chart(), later.carrier().len(), 0, 1 << 15, 2, bench.features, Lattice::new(32)).unwrap();
    let before = other_reader.clone();
    assert!(later.predict(&other_reader).is_err());
    assert!(bench.reference.recorded_arrival(&bench.resident, &later).unwrap().deposit(&mut other_reader).is_err());
    assert_eq!(other_reader, before);
    if arrival.news().iter().any(|x| !Lattice::new(4).contains(x)) {
        let mut coarse_targets = TargetReceiving::founded(&bench.reader, face.chart(), later.carrier().len(), 0, 1 << 15, 2, bench.features, Lattice::new(4)).unwrap();
        let before = coarse_targets.clone();
        assert!(arrival.deposit(&mut coarse_targets).is_err());
        assert_eq!(coarse_targets, before);
    }
    bench.reference.discard(&mut bench.resident, Handle::Pending(second)).unwrap();
    assert!(bench.reference.recorded_arrival(&bench.resident, &later).is_err(), "its pending read discarded");
}

/// **The translated comparison is the news comparison, and the deposit is the face's law on the news**:
/// `Φ(y_free + W f, y) = ½(v − W f)ᵀ G (v − W f) = ½nᵀGn − nᵀGv + ½vᵀGv`, and depositing the arrival is
/// `TargetReceiving::receive(reader, f, v)` exactly, its statistics taking `f fᵀ` and `v fᵀ`.
#[test]
fn the_translated_comparison_is_the_news_comparison() {
    let (field, theta) = bank_field();
    let mut bench = bench_on(&field, theta, 32);
    let wave = wave_of(&bench, pressures(16, 3));
    let mut held = bench.refine(&wave, 0);
    let mut face = bench.face(&held);
    let mut checked = 0;
    for from in 1..12 {
        let prospect = bench.stage(&held).unwrap();
        let (n, p) = (prospect.correction(&face).unwrap(), prospect.predict(&face).unwrap());
        let next = bench.refine(&wave, from);
        let arrival = bench.reference.recorded_arrival(&bench.resident, &prospect).unwrap();
        let (y, v) = (arrival.reading().to_vec(), arrival.news().to_vec());
        let e: Vec<Rat> = p.iter().zip(&y).map(|(a, b)| a - b).collect();
        let r: Vec<Rat> = v.iter().zip(&n).map(|(a, b)| a - b).collect();
        let gv = bench.reader.metric(&v).unwrap();
        let pairing: Rat = n.iter().zip(&gv).map(|(a, b)| a * b).sum();
        assert_eq!(half_quadratic(&bench.reader, &e), half_quadratic(&bench.reader, &r));
        assert_eq!(half_quadratic(&bench.reader, &e), half_quadratic(&bench.reader, &n) - &pairing + half_quadratic(&bench.reader, &v));
        let f = prospect.carrier().to_vec();
        let mut law = face.clone();
        let expected = law.receive(&bench.reader, &f, &v);
        let (gram, cross) = {
            let (g, c) = face.statistics();
            (g.to_vec(), c.to_vec())
        };
        let got = arrival.deposit(&mut face);
        assert_eq!(got, expected);
        assert_eq!(face, law);
        if got.is_ok() {
            let (g, c) = face.statistics();
            for i in 0..f.len() {
                for j in 0..f.len() {
                    assert_eq!(g[i][j], &gram[i][j] + &f[i] * &f[j]);
                }
            }
            for i in 0..v.len() {
                for j in 0..f.len() {
                    assert_eq!(c[i][j], &cross[i][j] + &v[i] * &f[j]);
                }
            }
            checked += 1;
        }
        bench.reference.discard(&mut bench.resident, Handle::Pending(held)).unwrap();
        held = next;
    }
    assert!(checked > 0);
    assert!(face.map().iter().flatten().any(|x| !x.is_zero()), "the face moved on the news");
}

/// **The continuing and frozen news faces keep their complete states**: cloned whole at the boundary, both stage
/// their predictions on the same prospect before the refine; the first later predictions are equal; the frozen
/// face is its boundary clone at the end while the continuing face receives every later arrival.
#[test]
fn continuing_and_frozen_news_faces_keep_their_complete_states() {
    let (field, theta) = bank_field();
    let mut bench = bench_on(&field, theta, 32);
    let wave = wave_of(&bench, pressures(24, 5));
    let train = 10;
    let mut held = bench.refine(&wave, 0);
    let mut continuing = bench.face(&held);
    let mut frozen: Option<TargetReceiving> = None;
    let mut boundary: Option<TargetReceiving> = None;
    let mut first_equal = None;
    for from in 1..20 {
        let prospect = bench.stage(&held).unwrap();
        if from > train && frozen.is_none() {
            frozen = Some(continuing.clone());
            boundary = Some(continuing.clone());
        }
        let staged_frozen = frozen.as_ref().map(|face| prospect.predict(face).unwrap());
        let staged = prospect.predict(&continuing).unwrap();
        if let (Some(p), None) = (&staged_frozen, first_equal) {
            first_equal = Some(*p == staged);
        }
        let next = bench.refine(&wave, from);
        let arrival = bench.reference.recorded_arrival(&bench.resident, &prospect).unwrap();
        assert_eq!(arrival.reading().len(), staged.len());
        let _ = arrival.deposit(&mut continuing);
        bench.reference.discard(&mut bench.resident, Handle::Pending(held)).unwrap();
        held = next;
    }
    assert_eq!(first_equal, Some(true));
    let frozen = frozen.unwrap();
    assert_eq!(frozen, boundary.unwrap(), "the frozen face is its boundary clone");
    assert_ne!(frozen, continuing, "the continuing face received the later arrivals");
    assert!(frozen.prior_and_absorbed().1 < continuing.prior_and_absorbed().1);
}

/// **A projection is the certified minimum; on this fixture's tested cells the actual news recovers the actual sample**:
/// projecting an arrival's own news `v` reaches zero, and on these cells its zero-cost fibre is the recorded pressure's
/// index alone, with the selected executed step equal to the recorded tick (state, remainders, clock); projecting
/// nothing reaches zero with silence in its fibre; for other corrections the certified choice equals the brute-force minimum of the
/// executed carried objective over a window wider than the certified one; releasing reads only.
#[test]
fn a_projection_is_the_certified_minimum_and_recovers_the_actual_news() {
    let (field, theta) = bank_field();
    let mut bench = bench_on(&field, theta, 32);
    let samples = pressures(12, 7);
    let wave = wave_of(&bench, samples.clone());
    let mut held = bench.refine(&wave, 0);
    let unit = rat(1, 1 << 15);
    let admitted = (-(1i64 << 15), (1i64 << 15) - 1);
    for from in 1..8 {
        let prospect = bench.stage(&held).unwrap();
        let carried = bench.resident.recording().unwrap().clone();
        let zero = vec![Rat::zero(); prospect.base().len()];
        let silence = prospect.project_of(&zero, Lattice::new(15), admitted, 1 << 16).unwrap();
        assert_eq!((silence.index, silence.phi.clone()), (0, Rat::zero()));
        let next = bench.refine(&wave, from);
        let arrival = bench.reference.recorded_arrival(&bench.resident, &prospect).unwrap();
        let v = arrival.news().to_vec();
        let decoded = prospect.project_of(&v, Lattice::new(15), admitted, 1 << 16).unwrap();
        let actual = (&samples[from] / &unit).to_integer();
        assert_eq!(BigInt::from(decoded.index), actual, "the actual news decodes the actual sample");
        assert!(decoded.phi.is_zero());
        // The receipt carries the selected executed step whole: the recorded tick's state, remainders and clock.
        let executed = bench.resident.recording().unwrap();
        assert_eq!([decoded.step.state[0].as_slice(), decoded.step.state[1].as_slice()], executed.state());
        assert_eq!(decoded.step.remainders(), executed.remainders());
        assert_eq!(decoded.clock, executed.ticks());
        assert_eq!(decoded.fibre, vec![decoded.index]);
        assert!(decoded.window.0 <= decoded.index && decoded.index <= decoded.window.1);
        // Other corrections: the certified choice is the brute-force minimum over a wider window.
        for scale in [rat(3, 2), rat(-1, 3), rat(7, 5)] {
            let n: Vec<Rat> = v.iter().map(|x| x * &scale).collect();
            let release = prospect.project_of(&n, Lattice::new(15), admitted, 1 << 16).unwrap();
            let centre = release.index;
            let mut best: Option<(i64, Rat)> = None;
            for s in (centre - 48)..=(centre + 48) {
                let state = carried.prospect(&(Rat::from_integer(s.into()) * &unit)).unwrap();
                let reached: Vec<Rat> = bench.reader.read([&state[0], &state[1]]).unwrap().iter().zip(prospect.base()).map(|(y, b)| y - b).collect();
                let r: Vec<Rat> = reached.iter().zip(&n).map(|(a, b)| a - b).collect();
                let phi = half_quadratic(&bench.reader, &r);
                let better = match &best {
                    None => true,
                    Some((t, least)) => phi < *least || (phi == *least && (s.unsigned_abs(), s) < (t.unsigned_abs(), *t)),
                };
                if better {
                    best = Some((s, phi));
                }
            }
            assert_eq!(best.unwrap(), (release.index, release.phi.clone()));
        }
        assert_eq!(bench.resident.recording().unwrap().ticks(), carried.ticks() + 1);
        bench.reference.discard(&mut bench.resident, Handle::Pending(held)).unwrap();
        held = next;
    }
}

/// **A finer control grain inside the port's rounding cell aliases** (the reviewer, 983f574d): pressures of `2^(−60)`
/// leave the carried step on the zero-drive step's state, so every admitted index reaches the same news, the argmin
/// fibre is the whole family and the tie rule chooses silence: a projection is not the port's unique inverse. And on a
/// small complete family the certified choice equals the brute-force minimum over every admitted index; a ceiling
/// below one is refused before any evaluation.
#[test]
fn a_projection_keeps_its_aliasing_fibre_and_meets_the_complete_family() {
    let (field, theta) = bank_field();
    let mut bench = bench_on(&field, theta, 32);
    let wave = wave_of(&bench, pressures(8, 11));
    bench.refine(&wave, 0);
    let second = bench.refine(&wave, 1);
    let prospect = bench.stage(&second).unwrap();
    let zero = vec![Rat::zero(); prospect.base().len()];
    let fine = prospect.project_of(&zero, Lattice::new(60), (-4, 4), 9).unwrap();
    assert!(fine.phi.is_zero());
    assert_eq!(fine.fibre, (-4..=4).collect::<Vec<i64>>());
    assert_eq!(fine.index, 0);
    assert!(prospect.project_of(&zero, Lattice::new(15), (0, 0), 0).is_err());
    // A small complete family: every admitted index, brute force.
    let carried = bench.resident.recording().unwrap().clone();
    let unit = rat(1, 1 << 15);
    let n: Vec<Rat> = {
        let state = carried.prospect(&(integer(5) * &unit)).unwrap();
        bench.reader.read([&state[0], &state[1]]).unwrap().iter().zip(prospect.base()).map(|(y, b)| (y - b) * rat(7, 3)).collect()
    };
    let projection = prospect.project_of(&n, Lattice::new(15), (-8, 8), 17).unwrap();
    let mut best: Option<(i64, Rat)> = None;
    for s in -8i64..=8 {
        let state = carried.prospect(&(Rat::from_integer(s.into()) * &unit)).unwrap();
        let reached: Vec<Rat> = bench.reader.read([&state[0], &state[1]]).unwrap().iter().zip(prospect.base()).map(|(y, b)| y - b).collect();
        let r: Vec<Rat> = reached.iter().zip(&n).map(|(a, b)| a - b).collect();
        let phi = half_quadratic(&bench.reader, &r);
        if best.as_ref().is_none_or(|(t, least)| phi < *least || (phi == *least && (s.unsigned_abs(), s) < (t.unsigned_abs(), *t))) {
            best = Some((s, phi));
        }
    }
    assert_eq!(best.unwrap(), (projection.index, projection.phi.clone()));
}

/// A forging law: it claims a release whatever the width ([`crate::receiver::release::release`] must refuse it).
struct Forger;

impl crate::receiver::release::DecisionLaw for Forger {
    fn name(&self) -> &str {
        "forger"
    }

    fn decide(&self, _: &crate::receiver::release::LawfulOptions) -> crate::receiver::release::ReleaseReturn {
        crate::receiver::release::ReleaseReturn::Released { width: Rat::zero(), tolerance: Rat::zero() }
    }
}

/// **A committed projection is its selected native tick** (the LibriSpeech record §16, R2; the reviewer's 4b2c7b59):
/// under the one decision law, a singleton fibre is released at tolerance zero and the committed tick's state,
/// remainders and clock equal the projection's selected executed step; the next carrier is read from the new pending's
/// own kept Word. A plural (aliasing) fibre is held beyond tolerance zero: the port meets no pressure and the receipt's
/// actual step is the full zero-drive step, distinct from the selected one. A law forging a release outside its
/// tolerance, a spent authority and an authority whose producer differs (another resident's recording on another
/// lattice) are refused, each leaving the resident whole (its complete state unchanged).
#[test]
fn a_committed_projection_is_its_selected_native_tick() {
    use crate::receiver::release::{BeyondTolerance, DecisionRule, ReleaseReturn, WithinTolerance};
    let (field, theta) = bank_field();
    let mut bench = bench_on(&field, theta.clone(), 32);
    let wave = wave_of(&bench, pressures(16, 3));
    let rule = DecisionRule::new("release at its tolerance, else hold", WithinTolerance::Release, BeyondTolerance::Hold);
    let whole = |bench: &Bench| format!("{:?}", bench.resident);
    // Train a face on a few arrivals so its correction is nonzero.
    let mut held = bench.refine(&wave, 0);
    let mut face = bench.face(&held);
    for from in 1..8 {
        let prospect = bench.stage(&held).unwrap();
        let next = bench.refine(&wave, from);
        let arrival = bench.reference.recorded_arrival(&bench.resident, &prospect).unwrap();
        let _ = arrival.deposit(&mut face);
        bench.reference.discard(&mut bench.resident, Handle::Pending(held)).unwrap();
        held = next;
    }
    // Released: the committed tick is the selected executed step.
    let prospect = bench.stage(&held).unwrap();
    let (projection, authority) = prospect.authorize(&face, Lattice::new(15), (-(1i64 << 15), (1i64 << 15) - 1), 1 << 16).unwrap();
    let before = bench.resident.recording().unwrap().clone();
    let commit = bench.reference.refine_released(&mut bench.resident, &bench.phases, &authority, &rule, Rat::zero(), true).unwrap();
    assert!(matches!(commit.decision, ReleaseReturn::Released { .. }), "{:?}", commit.decision);
    assert_eq!(commit.incident.as_ref(), Some(&projection.pressure));
    assert_eq!(commit.step.as_ref(), Some(&projection.step));
    let after = bench.resident.recording().unwrap().clone();
    assert_eq!(after.ticks(), before.ticks() + 1);
    assert_eq!(after.state(), [projection.step.state[0].as_slice(), projection.step.state[1].as_slice()]);
    assert_eq!(after.remainders(), projection.step.remainders());
    let pending = commit.pending.unwrap();
    // The authority is spent: one hop on, it is refused, the resident whole.
    let snapshot = whole(&bench);
    assert!(bench.reference.refine_released(&mut bench.resident, &bench.phases, &authority, &rule, Rat::zero(), true).is_err());
    assert_eq!(whole(&bench), snapshot);
    // The next carrier comes from the new pending's own kept Word.
    let next = bench.stage(&pending).unwrap();
    assert_eq!(next.clock(), after.ticks());
    // A plural (aliasing) fibre: a forged release is refused whole; the rule holds and the port meets no pressure.
    let silent = bench.face(&pending);
    let (fine, plural) = next.authorize(&silent, Lattice::new(60), (-4, 4), 9).unwrap();
    assert_eq!(fine.fibre.len(), 9);
    let snapshot = whole(&bench);
    assert!(bench.reference.refine_released(&mut bench.resident, &bench.phases, &plural, &Forger, Rat::zero(), true).is_err(), "a forged release");
    assert_eq!(whole(&bench), snapshot);
    let free = after.prospect_step(&Rat::zero(), after.lattice().as_ref()).unwrap();
    let commit = bench.reference.refine_released(&mut bench.resident, &bench.phases, &plural, &rule, Rat::zero(), true).unwrap();
    assert_eq!(commit.decision, ReleaseReturn::Hold);
    assert_eq!(commit.incident, Some(Rat::zero()));
    assert_eq!(commit.step.as_ref(), Some(&free));
    let held_tick = bench.resident.recording().unwrap();
    assert_eq!(held_tick.state(), [free.state[0].as_slice(), free.state[1].as_slice()]);
    assert_eq!(held_tick.remainders(), free.remainders());
    assert_eq!(held_tick.ticks(), after.ticks() + 1);
    // An authority whose producer differs (another resident, its recording on another lattice) is refused whole.
    let mut other = bench_on(&field, theta, 30);
    let other_wave = wave_of(&other, pressures(4, 0));
    let first = other.refine(&other_wave, 0);
    let foreign = other.stage(&first).unwrap();
    let (_, foreign) = foreign.authorize(&other.face(&first), Lattice::new(15), (-8, 8), 17).unwrap();
    let snapshot = whole(&bench);
    assert!(bench.reference.refine_released(&mut bench.resident, &bench.phases, &foreign, &rule, Rat::zero(), true).is_err());
    assert_eq!(whole(&bench), snapshot);
}

/// **The commit transaction refuses whole after its staged tick** (the reviewer, 6dfc6965): an expected tick wrong in
/// its clock, its rate or its state reaches the parity check after the staged Word has run and its charts were read on
/// a copy; each is refused, and the complete resident (its whole state) is unchanged. An authority read at another
/// chart is refused before any work.
#[test]
fn a_commit_refuses_whole_after_its_staged_tick() {
    use crate::hnn::reference::ExpectedTick;
    use crate::receiver::release::{BeyondTolerance, DecisionRule, WithinTolerance};
    let (field, theta) = bank_field();
    let mut bench = bench_on(&field, theta, 32);
    let wave = wave_of(&bench, pressures(8, 9));
    let held = bench.refine(&wave, 0);
    let whole = |bench: &Bench| format!("{:?}", bench.resident);
    let carry = bench.resident.recording().unwrap().clone();
    let free = carry.prospect_step(&Rat::zero(), carry.lattice().as_ref()).unwrap();
    let operands = carry.operands();
    let silence = MatchedWave::new(operands.admittance().clone(), operands.hop().clone(), vec![Rat::zero()]).unwrap();
    let mut wrong_rate = free.rate.clone();
    wrong_rate[0] += rat(1, 1 << 20);
    let mut wrong_state = free.state[0].clone();
    wrong_state[0] += rat(1, 1 << 20);
    let cases: [(usize, &[Rat], &[Rat]); 3] = [
        (carry.ticks() + 5, &free.rate, &free.state[0]),
        (carry.ticks() + 1, &wrong_rate, &free.state[0]),
        (carry.ticks() + 1, &free.rate, &wrong_state),
    ];
    for (clock, rate, displacement) in cases {
        let snapshot = whole(&bench);
        let expected = ExpectedTick {
            state: [displacement, &free.state[1]],
            remainders: free.remainders(),
            rate,
            clock,
            prior_velocity: carry.state()[1],
            prior_velocity_remainder: &carry.remainders().state[1],
        };
        assert!(bench.reference.refine_expected(&mut bench.resident, &bench.phases, &silence, expected).is_err());
        assert_eq!(whole(&bench), snapshot, "the resident is whole after a refused staged tick");
    }
    // The right expectation commits.
    let expected = ExpectedTick {
        state: [&free.state[0], &free.state[1]],
        remainders: free.remainders(),
        rate: &free.rate,
        clock: carry.ticks() + 1,
        prior_velocity: carry.state()[1],
        prior_velocity_remainder: &carry.remainders().state[1],
    };
    let pending = bench.reference.refine_expected(&mut bench.resident, &bench.phases, &silence, expected).unwrap();
    assert_eq!(bench.resident.recording().unwrap().ticks(), carry.ticks() + 1);
    // An authority read at another chart is refused before any work.
    let prospect = bench.stage(&pending).unwrap();
    let (_, authority) = prospect.authorize(&bench.face(&pending), Lattice::new(15), (-8, 8), 17).unwrap();
    let (ring, epoch) = prospect.chart();
    let rule = DecisionRule::new("release at its tolerance, else hold", WithinTolerance::Release, BeyondTolerance::Hold);
    for chart in [(ring + 1, epoch), (ring, epoch + 1)] {
        let snapshot = whole(&bench);
        assert!(bench.reference.refine_released(&mut bench.resident, &bench.phases, &authority.at_chart(chart), &rule, Rat::zero(), true).is_err());
        assert_eq!(whole(&bench), snapshot);
    }
    let _ = held;
}

/// The receiving test's binary text field (`receiving.rs`, the receiving map's descent): a period-7 ring feeding a
/// receiving period-2 ring, alphabet 2, its one source ring the receiving ring.
fn text_field() -> Field {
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
            rings: vec![ring(7, vec![0]), ring(2, vec![0, 1])],
            contacts: vec![ContactDeclaration { from: 0, to: 1, channel: vec![(0, 0), (1, 1)], admittance: integer(2), exponent: integer(2) }],
            loops: Vec::new(),
            sources: vec![1],
            offsets: Vec::new(),
            alphabet: 2,
            step: Rat::from_integer(1.into()),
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

/// [`text_field`] and a located passage `n % 7 == 5` of length 120 through its own key location.
fn text_field_and_passage() -> (Field, crate::hnn::Encoded) {
    use crate::compression::keys::frames::FrameFamily;
    use crate::hnn::{Encoded, Encoding, PassageChart};
    let field = text_field();
    let (tau, length) = (7usize, 120usize);
    let word: Vec<usize> = (0..length).map(|n| usize::from(n % tau == 5)).collect();
    let location = FrameFamily::pairs(9).unwrap().locate(2, &[word.clone()]).unwrap();
    let (_, carrying) = location.carrying().find(|(helix, _)| helix.periods() == [7, 2]).unwrap();
    let located = PassageChart::located(carrying.location(), &[word.clone()]).unwrap();
    let encoding = Encoding::found(&located).unwrap();
    let encoded = Encoded::through(&encoding, &located, &field, &[word]).unwrap().remove(0);
    (field, encoded)
}

/// Ingest `part` on `resident`'s moment (closing each aeon the moment carries out of); returns the moment.
fn feed(reference: &Reference, resident: &mut Resident, moment: Option<crate::hnn::MomentId>, part: &crate::hnn::Encoded) -> crate::hnn::MomentId {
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

/// **A transcript participant with an acquired receiving map**: the first 7 cells fed, then the native receiving law
/// (refine, compare with the next cell, deposit, feed it) over cells `7..until`, so `R_T` is learned from reached
/// observations, never authored. Returns the resident and its moment.
fn trained_transcript(reference: &Reference, field: &Field, encoded: &crate::hnn::Encoded, until: usize) -> (Resident, crate::hnn::MomentId) {
    let mut resident = reference.mount(field, &Current::at_rest(field)).unwrap();
    let moment = feed(reference, &mut resident, None, &encoded.part(0..7).unwrap());
    let phases = resident.admitted()[0].clone();
    for n in 7..until {
        let (pending, _) = reference.refine(&mut resident, &moment, &phases).unwrap();
        let (staged, _) = reference.compare(&mut resident, pending, &encoded.part(n..n + 1).unwrap()).unwrap();
        reference.deposit(&mut resident, staged).unwrap();
        feed(reference, &mut resident, Some(moment), &encoded.part(n..n + 1).unwrap());
    }
    (resident, moment)
}

/// **An endpoint contact binds two producing reads, stages before the transcript's reception, decodes through the
/// transcript's own receiving map and deposits once at the contact** (the LibriSpeech record §17, R3): the acoustic
/// terminal carrier is read from its pending read, the prediction is staged before the transcript passage is ingested,
/// and the transcript's terminal carrier is read after; `R_T y_T` reproduces the read's returned logits exactly and the
/// prediction is read by the same map; `Φ = ½ rᵀG r` with the reached covectors reported; the deposit is the contact's
/// cumulative law, and both source constitutions are unchanged. A different pair, a transcript read produced before
/// the stage, and a metric outside the inertia owner's admission are refused.
#[test]
fn an_endpoint_contact_binds_stages_decodes_and_deposits_once() {
    use crate::hnn::wave::DeclaredMetric;
    // The acoustic participant: a short recording on the bank's joined field.
    let (field_a, theta_a) = bank_field();
    let mut bench = bench_on(&field_a, theta_a, 32);
    let wave = wave_of(&bench, pressures(12, 1));
    let mut acoustic = bench.refine(&wave, 0);
    for from in 1..12 {
        let next = bench.refine(&wave, from);
        bench.reference.discard(&mut bench.resident, Handle::Pending(acoustic)).unwrap();
        acoustic = next;
    }
    // The transcript participant, its receiving map acquired by the native receiving law over cells 7..40.
    let (field_t, encoded) = text_field_and_passage();
    let reference_t = Reference::new(64, u64::MAX);
    let (mut transcript, moment_t) = trained_transcript(&reference_t, &field_t, &encoded, 40);
    assert!(transcript.constitution().receiving_map(1).unwrap().to_rows().iter().flatten().any(|x| !x.is_zero()), "an acquired, nonzero R_T");
    let width_t = field_t.ring(1).width();
    // The contact's metric: the text receiving ring's stored wave energy, hY/2 = 1 here; certified by inertia.
    let metric = DeclaredMetric::certified(ExactRatMatrix::identity(width_t).unwrap()).unwrap();
    assert!(DeclaredMetric::certified(ExactRatMatrix::shaped(2, 2, vec![vec![Rat::zero(), Rat::one()], vec![Rat::one(), Rat::zero()]]).unwrap()).is_err());
    assert!(DeclaredMetric::certified(ExactRatMatrix::shaped(2, 2, vec![vec![Rat::one(), rat(1, 2)], vec![Rat::zero(), Rat::one()]]).unwrap()).is_err());
    let carrier = bench.reference.receiving_carrier(&bench.resident, &acoustic).unwrap();
    let chart = (bench.phases.ring(), bench.phases.last_epoch());
    let features = field_a.word_lattice().map(|w| w.transient()).unwrap();
    let targets = field_t.word_lattice().map(|w| w.transient()).unwrap();
    let mut contact = crate::hnn::wave::TargetReceiving::founded(&metric, chart, carrier.carriers.last().unwrap().len(), 0, 1 << 15, 4, features, targets).unwrap();
    let commits = (bench.resident.constitution().commit(), transcript.constitution().commit());
    // Stage before the transcript's reception.
    let declared_t = transcript.admitted()[0].clone();
    let stage = bench.reference.stage_endpoint(&bench.resident, &acoustic, chart.1, &transcript, &declared_t, "pair 1", &contact, &metric).unwrap();
    // The transcript's reception after the stage: its next cells, then its terminal read.
    feed(&reference_t, &mut transcript, Some(moment_t), &encoded.part(40..60).unwrap());
    let pending = reference_t.refine(&mut transcript, &moment_t, &declared_t).unwrap().0;
    let epoch_t = declared_t.last_epoch();
    assert!(reference_t.receive_endpoint(&bench.resident, &transcript, &pending, stage.clone(), "pair 2", &mut contact, &metric, true).is_err(), "another pair");
    let before = contact.clone();
    let receipt = reference_t.receive_endpoint(&bench.resident, &transcript, &pending, stage.clone(), "pair 1", &mut contact, &metric, true).unwrap();
    let y = reference_t.receiving_carrier(&transcript, &pending).unwrap();
    let at = y.epochs.iter().position(|&e| e == epoch_t).unwrap();
    assert_eq!(receipt.reading, y.carriers[at]);
    let map = transcript.constitution().receiving_map(1).unwrap().clone();
    // The decoder guard is not vacuous: the actual terminal logits are nonzero. A second rotation by the read's own
    // terminal phase of the receiving ring would read otherwise; where that phase is zero, or the carrier lies in the
    // rotation-invariant fibre, the double-rotation guard is not established at this fixture and is reported, not
    // claimed.
    assert!(receipt.actual_logits.iter().any(|x| !x.is_zero()), "nonzero actual terminal logits");
    let (phase, _) = y.phase[1];
    let doubled = field_t.ring(1).rotate(&receipt.reading, &BigInt::from(phase));
    let double_rotation_caught = phase != 0 && map.apply(&doubled).unwrap() != receipt.actual_logits;
    println!("the terminal phase of the receiving ring is {phase}: a second rotation is caught here: {double_rotation_caught}");
    assert_eq!(receipt.predicted_logits, map.apply(stage.prediction()).unwrap());
    let r: Vec<Rat> = stage.prediction().iter().zip(&receipt.reading).map(|(p, y)| p - y).collect();
    assert_eq!(receipt.residual, r);
    assert_eq!(receipt.phi, r.iter().map(|x| x * x).sum::<Rat>() / integer(2));
    for kernel in &receipt.kernel {
        assert!(map.apply(kernel).unwrap().iter().all(Zero::is_zero));
    }
    let mut law = before.clone();
    assert_eq!(receipt.deposit, Some(law.receive(&metric, stage.carrier(), &receipt.reading)));
    assert_eq!(contact, law, "the deposit is the contact's cumulative law, once");
    assert_eq!((bench.resident.constitution().commit(), transcript.constitution().commit()), commits, "both sources stay frozen");
    // The release over the staged read's action family: one leader releases it, a tie holds and emits nothing.
    use crate::receiver::release::ReleaseReturn;
    assert_eq!(receipt.leaders, crate::hnn::prediction::grain_leaders(&receipt.predicted));
    match receipt.leaders.as_slice() {
        [only] => {
            assert!(matches!(receipt.release, ReleaseReturn::Released { .. }));
            assert_eq!(receipt.emitted, Some(*only));
        }
        _ => {
            assert_eq!(receipt.release, ReleaseReturn::Hold);
            assert_eq!(receipt.emitted, None);
        }
    }
    // The successor, consumed: a later stage reads the deposited contact, and a new terminal read produced after it
    // decodes the updated map's prediction `R_T W′ f_A` through the native receipt. The effect is required only from a
    // moving deposit, and through `R_T`; an update invisible there is reported with its decoder kernel.
    let moved = matches!(&receipt.deposit, Some(Ok(step)) if step.moved);
    let successor = bench.reference.stage_endpoint(&bench.resident, &acoustic, chart.1, &transcript, &declared_t, "pair 1", &contact, &metric).unwrap();
    assert_eq!(successor.prediction(), contact.predict(&metric, successor.carrier()).unwrap().as_slice());
    assert_eq!(successor.carrier(), stage.carrier());
    let again = reference_t.refine(&mut transcript, &moment_t, &declared_t).unwrap().0;
    let frozen = contact.clone();
    let next = reference_t.receive_endpoint(&bench.resident, &transcript, &again, successor.clone(), "pair 1", &mut contact, &metric, false).unwrap();
    assert_eq!(contact, frozen, "a receipt without deposit leaves the contact frozen");
    assert_eq!(next.deposit, None);
    assert_eq!(next.predicted_logits, map.apply(successor.prediction()).unwrap());
    assert_eq!(next.residual, successor.prediction().iter().zip(&next.reading).map(|(p, y)| p - y).collect::<Vec<_>>());
    if moved {
        let delta: Vec<Rat> = successor.prediction().iter().zip(stage.prediction()).map(|(a, b)| a - b).collect();
        let through = map.apply(&delta).unwrap();
        if through.iter().any(|x| !x.is_zero()) {
            assert_ne!(next.predicted_logits, receipt.predicted_logits, "the moving deposit changes the receiving face");
        } else {
            println!("the moving deposit's change of prediction lies in ker R_T (dimension {}): invisible to the endpoint decoder", next.kernel.len());
        }
    } else {
        println!("the first deposit did not move the contact's map: the successor's effect is not established here");
    }
    // The retained producing data is bound under the retention quotient, not by its commit: the same constitution with a
    // changed source transport (no commit) is refused, while its own collapse is admitted.
    let theta = transcript.constitution().clone();
    // A counterfactual: learned material with its transport replaced and no commit (G14: no public
    // declaration mints it; the retention binding must still refuse it).
    let changed = theta.clone().counterfactual_transport(1, rat(1, 2)).unwrap();
    assert_eq!(changed.commit(), theta.commit());
    let admitted = transcript.admitted().to_vec();
    let opens = transcript.opens();
    assert!(!crate::hnn::reference::retained_equal(&field_t, &admitted, opens, &theta, &changed).unwrap());
    let mut collapsed = theta.clone();
    crate::hnn::retention::collapse(&field_t, &mut collapsed, &admitted, opens).unwrap();
    assert!(crate::hnn::reference::retained_equal(&field_t, &admitted, opens, &theta, &collapsed).unwrap());
    // A copy of the spent stage is refused: the contact has moved on.
    assert!(reference_t.receive_endpoint(&bench.resident, &transcript, &pending, stage, "pair 1", &mut contact, &metric, true).is_err(), "deposited once");
    // A transcript read produced before the stage is refused.
    let late = bench.reference.stage_endpoint(&bench.resident, &acoustic, chart.1, &transcript, &declared_t, "pair 1", &contact, &metric).unwrap();
    assert!(reference_t.receive_endpoint(&bench.resident, &transcript, &pending, late, "pair 1", &mut contact, &metric, true).is_err());
}

/// [implemented-exact; the LibriSpeech record §17, R3.2, S2] **A driven transcript pairs with the acoustic participant
/// at the endpoint, its producer frozen.** The transcript enters through the field's own driven entrance under a
/// declared boundary incidence (`DrivenEntrance`; its labels are primitive boundary coordinates). Its `R_T` is
/// acquired by the native receiving law on its training cells, and from then on its constitution, clocks and `R_T`
/// stay frozen: only the endpoint contact deposits. For each pair the prediction is staged before the target's
/// ingress, the target's next cells are ingested whole (`SourceMoment`, `Current`, address), its terminal read is
/// refined, and `receive_endpoint` checks `R_T y_T` against the read's returned logits. A training pair deposits
/// the contact's cumulative law once; a held pair (`deposit = false`) leaves the contact as it was. The passage is
/// one no autonomous source of the transcript field's states emits. Representation only: no learned symbol,
/// capability or benefit is claimed.
#[test]
fn a_driven_transcript_pairs_at_the_endpoint_with_its_producer_frozen() {
    use crate::hnn::wave::DeclaredMetric;
    use crate::hnn::{BoundaryIncidence, DrivenEntrance};
    let (field_a, theta_a) = bank_field();
    let mut bench = bench_on(&field_a, theta_a, 32);
    let wave = wave_of(&bench, pressures(12, 1));
    let mut acoustic = bench.refine(&wave, 0);
    for from in 1..12 {
        let next = bench.refine(&wave, from);
        bench.reference.discard(&mut bench.resident, Handle::Pending(acoustic)).unwrap();
        acoustic = next;
    }
    let field_t = text_field();
    let entrance = DrivenEntrance::found(&field_t, field_t.sources()[0], BoundaryIncidence::declared(vec![1, 0]).unwrap()).unwrap();
    let mut draw = super::support::Draw::new(2_026_101_141);
    let labels: Vec<usize> = (0..90).map(|_| draw.below(2)).collect();
    let states = 14;
    let emitted = (1..=states).any(|p| (0..=states - p).any(|s| (s + p..labels.len()).all(|k| labels[k] == labels[k - p])));
    assert!(!emitted, "no autonomous source of the transcript field's states emits the passage");
    let encoded = entrance.admit(&field_t, std::slice::from_ref(&labels)).unwrap().remove(0);
    let reference_t = Reference::new(64, u64::MAX);
    let (mut transcript, moment_t) = trained_transcript(&reference_t, &field_t, &encoded, 40);
    assert!(transcript.constitution().receiving_map(1).unwrap().to_rows().iter().flatten().any(|x| !x.is_zero()), "an acquired, nonzero R_T");
    let frozen = transcript.constitution().commit();
    let frozen_theta = transcript.constitution().clone();
    let frozen_map = transcript.constitution().receiving_map(1).unwrap().clone();
    let width_t = field_t.ring(1).width();
    let metric = DeclaredMetric::certified(ExactRatMatrix::identity(width_t).unwrap()).unwrap();
    let carrier = bench.reference.receiving_carrier(&bench.resident, &acoustic).unwrap();
    let chart = (bench.phases.ring(), bench.phases.last_epoch());
    let features = field_a.word_lattice().map(|w| w.transient()).unwrap();
    let targets = field_t.word_lattice().map(|w| w.transient()).unwrap();
    let mut contact = crate::hnn::wave::TargetReceiving::founded(&metric, chart, carrier.carriers.last().unwrap().len(), 0, 1 << 15, 4, features, targets).unwrap();
    let declared_t = transcript.admitted()[0].clone();
    let segments = [(40usize, 55usize, true), (55, 70, true), (70, 90, false)];
    for (index, &(from, to, deposit)) in segments.iter().enumerate() {
        let pair = format!("pair {index}");
        // Staged before the target's ingress.
        let stage = bench.reference.stage_endpoint(&bench.resident, &acoustic, chart.1, &transcript, &declared_t, &pair, &contact, &metric).unwrap();
        feed(&reference_t, &mut transcript, Some(moment_t), &encoded.part(from..to).unwrap());
        let pending = reference_t.refine(&mut transcript, &moment_t, &declared_t).unwrap().0;
        let before = contact.clone();
        let receipt = reference_t.receive_endpoint(&bench.resident, &transcript, &pending, stage.clone(), &pair, &mut contact, &metric, deposit).unwrap();
        let map = transcript.constitution().receiving_map(1).unwrap().clone();
        assert_eq!(receipt.actual_logits, map.apply(&receipt.reading).unwrap(), "{pair}: R_T y_T is the returned logits");
        assert_eq!(receipt.predicted_logits, map.apply(stage.prediction()).unwrap());
        if deposit {
            let mut law = before.clone();
            assert_eq!(receipt.deposit, Some(law.receive(&metric, stage.carrier(), &receipt.reading)));
            assert_eq!(contact, law, "{pair}: the contact's cumulative law, once");
            // The law's outcome is an accepted arrival, not a refusal: one absorbed arrival more.
            assert!(matches!(receipt.deposit, Some(Ok(_))), "{pair}: the training deposit is accepted");
            assert_eq!(contact.prior_and_absorbed().1, before.prior_and_absorbed().1 + 1, "{pair}: one absorbed arrival");
        } else {
            assert_eq!(receipt.deposit, None);
            assert_eq!(contact, before, "{pair}: a held pair leaves the contact as it was");
        }
        assert_eq!(transcript.constitution().commit(), frozen, "{pair}: the transcript's producer stays frozen");
        assert_eq!(transcript.constitution().receiving_map(1).unwrap(), &frozen_map, "{pair}: R_T unchanged");
        assert!(
            crate::hnn::reference::retained_equal(&field_t, transcript.admitted(), transcript.opens(), &frozen_theta, transcript.constitution()).unwrap(),
            "{pair}: the transcript's whole constitution is retention-equal to the frozen one (source ports, pair maps, R_T)"
        );
    }
}

/// [definition; agent-inferred, October 11; the LibriSpeech record §17 (R4, revised on the reviewer's e3171a35,
/// 85374641)] **The endpoint's news against the executed matched free read**: on the same transcript producer as
/// above, each stage binds the participant's own no-arrival refine `y°` (a transient copy, read at the declared
/// epoch, its consumer equation `R_T y°` = its logits checked), and the receipt reads the news `v = y_T − y°`, predicts
/// `p = y° + W f_A`, compares `r = p − y_T = W f_A − v`, and a training pair deposits `(f_A, v)` under the contact's
/// unchanged cumulative law. The free read leaves the participant's read state (field, current, handles) and
/// constitution unchanged and is bound only with its stage, on the same transcript borrow. Refused at receipt: an arrival
/// after another refine (not the first handle, another carried change), on another source moment, and under another
/// reception policy than the free read's (Rest against Carry; a Rest-against-Carry case with no carried change, where
/// only the policy separates them, needs a receiving-mapped resident with an absent carry, which this bench does not
/// reach). At least one arrival crosses an aeon close and is admitted on the released opening.
/// Representation only: no base-independence of `v`, no learned symbol and no benefit is claimed.
#[test]
fn a_driven_transcript_endpoint_reads_its_news_against_the_executed_free_read() {
    use crate::hnn::wave::DeclaredMetric;
    use crate::hnn::{BoundaryIncidence, DrivenEntrance};
    let (field_a, theta_a) = bank_field();
    let mut bench = bench_on(&field_a, theta_a, 32);
    let wave = wave_of(&bench, pressures(12, 1));
    let mut acoustic = bench.refine(&wave, 0);
    for from in 1..12 {
        let next = bench.refine(&wave, from);
        bench.reference.discard(&mut bench.resident, Handle::Pending(acoustic)).unwrap();
        acoustic = next;
    }
    let field_t = text_field();
    let entrance = DrivenEntrance::found(&field_t, field_t.sources()[0], BoundaryIncidence::declared(vec![1, 0]).unwrap()).unwrap();
    let mut draw = super::support::Draw::new(2_026_101_142);
    let labels: Vec<usize> = (0..90).map(|_| draw.below(2)).collect();
    let encoded = entrance.admit(&field_t, std::slice::from_ref(&labels)).unwrap().remove(0);
    let reference_t = Reference::new(64, u64::MAX);
    let (mut transcript, moment_t) = trained_transcript(&reference_t, &field_t, &encoded, 40);
    let frozen = transcript.constitution().commit();
    let width_t = field_t.ring(1).width();
    let metric = DeclaredMetric::certified(ExactRatMatrix::identity(width_t).unwrap()).unwrap();
    let carrier = bench.reference.receiving_carrier(&bench.resident, &acoustic).unwrap();
    let chart = (bench.phases.ring(), bench.phases.last_epoch());
    let features = field_a.word_lattice().map(|w| w.transient()).unwrap();
    let targets = field_t.word_lattice().map(|w| w.transient()).unwrap();
    let mut contact = crate::hnn::wave::TargetReceiving::founded(&metric, chart, carrier.carriers.last().unwrap().len(), 0, 1 << 15, 4, features, targets).unwrap();
    let declared_t = transcript.admitted()[0].clone();
    let map = transcript.constitution().receiving_map(1).unwrap().clone();
    let segments = [(40usize, 55usize, true), (55, 70, true), (70, 90, false)];
    let mut closes = 0usize;
    for (index, &(from, to, deposit)) in segments.iter().enumerate() {
        let pair = format!("pair {index}");
        let before = (reference_t.read(&transcript).unwrap(), transcript.constitution().clone());
        let free = reference_t.endpoint_free(&transcript, &moment_t, &declared_t).unwrap();
        let after = (reference_t.read(&transcript).unwrap(), transcript.constitution().clone());
        assert_eq!(before, after, "{pair}: the free read leaves the participant's field, current, handles and constitution");
        assert_eq!(map.apply(free.reading()).unwrap(), free.logits(), "{pair}: R_T y° is the free read's returned logits");
        let stage = bench
            .reference
            .stage_endpoint_news(&bench.resident, &acoustic, chart.1, &transcript, &reference_t, &moment_t, &declared_t, &pair, &contact, &metric)
            .unwrap();
        assert_eq!(stage.free(), Some(free.reading()), "{pair}: the stage binds the executed free read of its own producer");
        if index == 0 {
            // Each mismatch is staged and arrives on one fork of the transcript, a new occurrence (G14): the stage binds
            // its own occurrence's handle count, so each refusal below is the named one, within one occurrence.
            let stage_on = |fork: &Resident, moment: &crate::hnn::MomentId, reference: &Reference| {
                bench
                    .reference
                    .stage_endpoint_news(&bench.resident, &acoustic, chart.1, fork, reference, moment, &declared_t, &pair, &contact, &metric)
                    .unwrap()
            };
            let mut held = contact.clone();
            // The transcript's stage is refused on another occurrence of the same declaration: its count belongs to the
            // staging occurrence's lineage (G14).
            let mut other_occurrence = reference_t.mount(&field_t, transcript.current()).unwrap();
            let other_moment = feed(&reference_t, &mut other_occurrence, None, &encoded.part(0..from).unwrap());
            let on_other = reference_t.refine(&mut other_occurrence, &other_moment, &declared_t).unwrap().0;
            assert!(
                matches!(
                    reference_t.receive_endpoint(&bench.resident, &other_occurrence, &on_other, stage.clone(), &pair, &mut held, &metric, false),
                    Err(HnnError::ForeignHandle { .. })
                ),
                "a stage is received only along the occurrence that staged it"
            );
            // An arrival that opens on another carried change than the free read's (a refine in between, within the
            // same aeon: nothing ingested) is refused.
            let mut detour = transcript.fork().unwrap();
            let moment_d = detour.reissued(moment_t).unwrap();
            let stage_d = stage_on(&detour, &moment_d, &reference_t);
            let (extra, _) = reference_t.refine(&mut detour, &moment_d, &declared_t).unwrap();
            reference_t.discard(&mut detour, Handle::Pending(extra)).unwrap();
            let off = reference_t.refine(&mut detour, &moment_d, &declared_t).unwrap().0;
            assert!(
                matches!(
                    reference_t.receive_endpoint(&bench.resident, &detour, &off, stage_d, &pair, &mut held, &metric, false),
                    Err(HnnError::Unadmitted { .. })
                ),
                "a news arrival is the first handle after its stage and opens on its free read's opening"
            );
            // An arrival on another source moment of the same resident is refused.
            let mut other = transcript.fork().unwrap();
            let moment_o = other.reissued(moment_t).unwrap();
            let stage_o = stage_on(&other, &moment_o, &reference_t);
            let second = feed(&reference_t, &mut other, None, &encoded.part(from..to).unwrap());
            let elsewhere = reference_t.refine(&mut other, &second, &declared_t).unwrap().0;
            assert!(
                matches!(
                    reference_t.receive_endpoint(&bench.resident, &other, &elsewhere, stage_o, &pair, &mut held, &metric, false),
                    Err(HnnError::Unadmitted { .. })
                ),
                "a news arrival runs on its free read's source moment"
            );
            // A free read under Rest and an arrival under the carry: refused (by the producing policy, and here also by
            // the opening, since a carried change exists).
            let rest = Reference::new(64, u64::MAX).with_reception(crate::hnn::reference::Reception::Rest);
            let mut carried = transcript.fork().unwrap();
            let moment_c = carried.reissued(moment_t).unwrap();
            let at_rest = stage_on(&carried, &moment_c, &rest);
            feed(&reference_t, &mut carried, Some(moment_c), &encoded.part(from..to).unwrap());
            let arrival = reference_t.refine(&mut carried, &moment_c, &declared_t).unwrap().0;
            assert!(
                matches!(
                    reference_t.receive_endpoint(&bench.resident, &carried, &arrival, at_rest, &pair, &mut held, &metric, false),
                    Err(HnnError::Unadmitted { .. })
                ),
                "a news arrival runs under its free read's reception policy"
            );
            assert_eq!(held, contact, "refused arrivals leave the contact");
        }
        feed(&reference_t, &mut transcript, Some(moment_t), &encoded.part(from..to).unwrap());
        let pending = reference_t.refine(&mut transcript, &moment_t, &declared_t).unwrap().0;
        let before = contact.clone();
        let receipt = reference_t.receive_endpoint(&bench.resident, &transcript, &pending, stage.clone(), &pair, &mut contact, &metric, deposit).unwrap();
        let y = &receipt.reading;
        let z = free.reading();
        let v: Vec<Rat> = y.iter().zip(z).map(|(a, b)| a - b).collect();
        assert_eq!(receipt.free.as_deref(), Some(z), "{pair}: the bound free read");
        assert_eq!(receipt.news.as_ref(), Some(&v), "{pair}: v = y_T − y°");
        let p: Vec<Rat> = z.iter().zip(stage.prediction()).map(|(a, b)| a + b).collect();
        let r: Vec<Rat> = stage.prediction().iter().zip(&v).map(|(a, b)| a - b).collect();
        assert_eq!(receipt.residual, r, "{pair}: r = p − y_T = W f_A − v");
        assert_eq!(receipt.predicted_logits, map.apply(&p).unwrap(), "{pair}: the decoder reads p = y° + W f_A");
        assert_eq!(receipt.actual_logits, map.apply(y).unwrap(), "{pair}: R_T y_T is the returned logits");
        if deposit {
            let mut law = before.clone();
            assert_eq!(receipt.deposit, Some(law.receive(&metric, stage.carrier(), &v)), "{pair}: the deposit is (f_A, v)");
            assert_eq!(contact, law, "{pair}: the contact's cumulative law, once");
            assert!(matches!(receipt.deposit, Some(Ok(_))), "{pair}: the training deposit is accepted");
        } else {
            assert_eq!(receipt.deposit, None);
            assert_eq!(contact, before, "{pair}: a held pair leaves the contact as it was");
        }
        closes += usize::from(receipt.aeon_closed == Some(true));
        assert!(receipt.aeon_closed.is_some(), "{pair}: a news receipt reports whether an aeon closed");
        assert_eq!(receipt.reached_free.as_deref(), Some(receipt.residual.as_slice()), "{pair}: the free read's partial covector +G r (G = I)");
        assert!(receipt.lift_advance.as_ref().is_some_and(|advance| advance.iter().any(|d| *d != BigInt::from(0))), "{pair}: the lifts advanced");
        assert_eq!(transcript.constitution().commit(), frozen, "{pair}: the transcript's producer stays frozen");
        reference_t.discard(&mut transcript, Handle::Pending(pending)).unwrap();
    }
    assert!(closes >= 1, "an arrival crossed an aeon close and was admitted on the released opening");
}

/// **The cost of one actual utterance on the joined bank** (the ring columns record §5j; Codex 68a9f449): the N4
/// joined field at band 12 (`bank_field`, `examples/bank_kernel.rs::joined_field`), one recorded tick per slot, the
/// ring population riding every recorded Word. Slot `k` is refined; slot `k − 1` is compared against the
/// receiver's own perception of slot `k` (the class of least code length in its face, the lowest at a tie: the
/// stream's next perception, no authored target) and deposited. One line per slot with its elapsed time, split
/// into the refine (propagation and receipt), the compare (read, holon, return, composition) and the deposit
/// (successor and its recorded re-read), with the ring population's work; then a save and cold restore
/// (serialization) and the process's peak resident set. A cost reading, not usefulness. The utterance is
/// private (`HOLONICS_UTTERANCE`, raw s16le), the slot count declared (`HOLONICS_SLOTS`).
#[test]
#[ignore = "a declared cost read of a private utterance (HOLONICS_UTTERANCE, HOLONICS_SLOTS)"]
fn one_utterance_on_the_joined_bank_costs() {
    use crate::hnn::reference::ring_parity;
    use std::time::Instant;
    let path = std::env::var("HOLONICS_UTTERANCE").expect("HOLONICS_UTTERANCE names a raw s16le utterance");
    let declared: usize = std::env::var("HOLONICS_SLOTS").ok().and_then(|n| n.parse().ok()).expect("HOLONICS_SLOTS");
    let bytes = std::fs::read(&path).unwrap();
    let samples: Vec<Rat> =
        bytes.chunks_exact(2).map(|b| rat(i64::from(i16::from_le_bytes([b[0], b[1]])), 1 << 15)).collect();
    let opened = Instant::now();
    let (field, theta) = bank_field();
    let mut bench = bench_on(&field, theta.clone(), 32);
    let wave = wave_of(&bench, samples.clone());
    let per_slot = bench.phases.junction_steps() - 1;
    let slots = declared.min(samples.len() / per_slot - 1);
    let alphabet = field.alphabet();
    println!(
        "setup {} ms; samples {}; slots {slots} of {} declared; ticks per slot {per_slot}; alphabet {alphabet}",
        opened.elapsed().as_millis(),
        samples.len(),
        declared
    );
    let started = Instant::now();
    let mut previous: Option<PendingId> = None;
    let mut landed_total = 0usize;
    for k in 0..slots {
        let before = bench.resident.wall().phases();
        let t0 = Instant::now();
        let bind = (k == 0).then_some(bench.bind);
        let (id, read) =
            bench.reference.refine_recorded(&mut bench.resident, &bench.phases, &wave, k * per_slot, bind).unwrap();
        let refine = t0.elapsed();
        let face = &read.forward.present().expect("a refine publishes its faces").faces[0];
        let lengths: Vec<_> = (0..alphabet).map(|class| face.code_length(class).unwrap().upper).collect();
        let perceived = (0..alphabet).min_by(|a, b| lengths[*a].cmp(&lengths[*b]).then(a.cmp(b))).unwrap();
        let (mut compare, mut deposit, mut work, mut landed) = (Default::default(), Default::default(), None, 0usize);
        if let Some(earlier) = previous {
            ring_parity::work();
            let t1 = Instant::now();
            let (staged, _) = bench
                .reference
                .compare(&mut bench.resident, earlier, &crate::hnn::tests::support::encoded(&field, &[perceived]))
                .unwrap();
            compare = t1.elapsed();
            work = ring_parity::work().pop();
            let t2 = Instant::now();
            let deposited = bench.reference.deposit(&mut bench.resident, staged).unwrap();
            deposit = t2.elapsed();
            landed = deposited
                .deposit
                .steps
                .iter()
                .filter(|(locus, step)| !deposited.deposit.vanished.contains(&(*locus, step.family)))
                .count();
            landed_total += landed;
        }
        previous = Some(id);
        let after = bench.resident.wall().phases();
        let split: Vec<String> = before
            .iter()
            .zip(&after)
            .filter(|((_, a), (_, b))| b > a)
            .map(|((name, a), (_, b))| format!("{name} {}", (*b - *a).as_micros()))
            .collect();
        let work = work.map_or_else(String::new, |w| {
            format!(
                "; population P {} swept {} column-ticks {} peak bits {} station bits {}",
                w.parameters, w.swept_ticks, w.column_ticks, w.peak_column_bits, w.station_bits
            )
        });
        println!(
            "slot {k}: {} ms (refine {} µs, compare {} µs, deposit {} µs); perceived {perceived}; landed {landed}; phases µs [{}]; state bits {}{work}",
            t0.elapsed().as_millis(),
            refine.as_micros(),
            compare.as_micros(),
            deposit.as_micros(),
            split.join(", "),
            bench.resident.state_bits()
        );
    }
    // The last slot has no next perception: it closes the stream against its own, so the state saves with no
    // pending slot (stated; one comparison of the whole read).
    if let Some(last) = previous {
        let face = bench.reference.compare(
            &mut bench.resident,
            last,
            &crate::hnn::tests::support::encoded(&field, &[0]),
        );
        if let Ok((staged, _)) = face {
            bench.reference.deposit(&mut bench.resident, staged).unwrap();
        }
    }
    let run = started.elapsed();
    let t3 = Instant::now();
    let saved = bench.resident.continuing_state(SOURCE);
    let serialized = t3.elapsed();
    let restored = saved.as_ref().ok().map(|state| {
        let text = state.to_text();
        let t4 = Instant::now();
        let state = crate::hnn::constitution::ContinuingState::from_text(&text).unwrap();
        let mounted = bench.reference.mount_continued(&field, &Current::at_rest(&field), theta.clone(), &state);
        (text.len(), t4.elapsed(), mounted.is_ok())
    });
    let peak = std::fs::read_to_string("/proc/self/status")
        .ok()
        .and_then(|status| status.lines().find(|line| line.starts_with("VmHWM")).map(str::to_string))
        .unwrap_or_default();
    println!(
        "run {} ms over {slots} slots; landed steps {landed_total}; save {} µs ({}); restore {:?}; {peak}",
        run.as_millis(),
        serialized.as_micros(),
        saved.as_ref().map_or_else(|e| format!("refused: {e:?}"), |_| "ok".to_string()),
        restored.map(|(bytes, time, ok)| format!("{bytes} bytes in {} µs, mounted {ok}", time.as_micros()))
    );
    println!("cumulative phases µs: {:?}", bench.resident.wall().phases().iter().map(|(n, d)| (n, d.as_micros())).collect::<Vec<_>>());
}
