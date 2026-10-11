//! The recorded news face (`hnn::reference::{RecordedProspect, RecordedArrival}`; the LibriSpeech record §14;
//! Codex's consumer 989b4a18): the zero-drive prospect is the executed step's own law and moves nothing; a staged
//! prospect is blind to the next pressure; every mismatch is refused whole; the translated comparison is the news
//! comparison and the deposit is the target face's unchanged law on the news; the continuing and frozen faces
//! keep their complete states.

use num_bigint::BigInt;
use num_traits::Zero;

use crate::compression::landmark::context::{BaseMeasure, StopPrior};
use crate::geometry::{RatVec3, screw::ScrewGenerator};
use crate::hnn::constitution::{Constitution, Lattice};
use crate::hnn::field::{ContactDeclaration, CribDeclaration, Current, Field, ReceiverDeclaration};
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
    assert_eq!(p_one, p_other);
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
    assert!(matches!(bench.stage(&PendingId(7)), Err(HnnError::UnknownHandle { .. })));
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
