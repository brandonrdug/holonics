//! Native whole-family observations under equal finite station marginals.
//! Source placements are a declared finite control future, not a symbolic input-stream or useful prose claim.

use holonics::compression::landmark::context::{BaseMeasure, StopPrior};
use holonics::geometry::{RatVec3, screw::ScrewGenerator};
use holonics::hnn::encoding::{BoundaryIncidence, DrivenEntrance};
use holonics::hnn::field::{ContactDeclaration, CribDeclaration, ReceiverDeclaration};
use holonics::hnn::port::{ExecutionPort, MomentId, PendingId};
use holonics::hnn::receiving::ReceivingPhases;
use holonics::hnn::reference::{Reference, Resident};
use holonics::hnn::{Constitution, Current, Encoded, Field, FieldDeclaration, RingDeclaration};
use holonics::ratio::{integer, rat};

fn fixture() -> (Field, Constitution, DrivenEntrance, ReceivingPhases) {
    fixture_budget(1 << 40)
}

fn fixture_budget(budget: u64) -> (Field, Constitution, DrivenEntrance, ReceivingPhases) {
    fixture_population(budget, 1 << 16)
}

fn fixture_population(
    budget: u64,
    population: u64,
) -> (Field, Constitution, DrivenEntrance, ReceivingPhases) {
    fixture_aperture(budget, population, 4)
}

fn fixture_aperture(
    budget: u64,
    population: u64,
    aperture: usize,
) -> (Field, Constitution, DrivenEntrance, ReceivingPhases) {
    let ring = |lock| RingDeclaration {
        period: 2,
        screw: ScrewGenerator::new(RatVec3::from_i64(0, 0, 1), RatVec3::zero()),
        placements: (0..2)
            .map(|node| FieldDeclaration::quarter_turn(node, 2))
            .collect(),
        lock,
        reflector: vec![0, 1],
        admittance: integer(2),
        initial: 0,
    };
    let field = Field::declare(
        FieldDeclaration {
            rings: vec![ring(vec![0, 1]), ring(vec![])],
            contacts: vec![ContactDeclaration {
                from: 0,
                to: 1,
                channel: vec![(0, 0), (1, 1)],
                admittance: integer(2),
                exponent: integer(0),
            }],
            loops: vec![],
            sources: vec![0],
            offsets: vec![1],
            alphabet: 2,
            step: integer(1),
            exponent_grain: 1,
            receivers: vec![ReceiverDeclaration {
                ring: 1,
                aperture,
                tolerance: rat(1, 16),
                depth: 2,
                prior: StopPrior::half(),
                mass: 1,
                base: BaseMeasure::Even,
                receiving_prior: 0,
            }],
            crib: CribDeclaration {
                window: 16,
                offset: 1,
            },
            population,
            lattice: Default::default(),
        }
        .by_lattice_rule(),
    )
    .unwrap();
    let theta = Constitution::initial(&field, budget).unwrap();
    let entrance =
        DrivenEntrance::found(&field, 0, BoundaryIncidence::declared(vec![0, 1]).unwrap()).unwrap();
    let phases = ReceivingPhases::declare(
        &field,
        &theta,
        &Current::at_rest(&field),
        &field.receivers()[0],
    )
    .unwrap();
    (field, theta, entrance, phases)
}

fn packet(field: &Field, entrance: &DrivenEntrance, labels: &[usize]) -> Encoded {
    entrance.admit(field, &[labels.to_vec()]).unwrap().remove(0)
}

fn opened(
    reference: &Reference,
    field: &Field,
    theta: &Constitution,
    entrance: &DrivenEntrance,
    phases: &ReceivingPhases,
) -> (Resident, MomentId, PendingId) {
    let mut resident = reference
        .mount_with(field, &Current::at_rest(field), theta.clone())
        .unwrap();
    let source = packet(field, entrance, &[0, 1, 0, 0, 1, 0, 0, 0]); // actual UTF8 byte H
    let mut at = 0;
    let mut strand = None;
    while at < source.len() {
        let (id, received) = reference
            .ingest(
                &mut resident,
                strand.as_ref(),
                &source.part(at..source.len()).unwrap(),
            )
            .unwrap();
        at += received.forward.cells;
        strand = Some(id);
        if received.forward.carry_out {
            let family = resident.admitted().to_vec();
            reference.close_aeon(&mut resident, &family).unwrap();
        }
    }
    let moment = strand.unwrap();
    let pending = reference.refine(&mut resident, &moment, phases).unwrap().0;
    (resident, moment, pending)
}

fn enter(
    reference: &Reference,
    resident: &mut Resident,
    mut moment: Option<MomentId>,
    packet: &Encoded,
) -> MomentId {
    let mut at = 0;
    while at < packet.len() {
        let (id, received) = reference
            .ingest(
                resident,
                moment.as_ref(),
                &packet.part(at..packet.len()).unwrap(),
            )
            .unwrap();
        at += received.forward.cells;
        moment = Some(id);
        if received.forward.carry_out {
            let family = resident.admitted().to_vec();
            reference.close_aeon(resident, &family).unwrap();
        }
    }
    moment.unwrap()
}

fn actual_return(
    reference: &Reference,
    resident: &mut Resident,
    pending: PendingId,
    actual: &Encoded,
) {
    loop {
        let receipt = reference.return_section(resident, pending, actual).unwrap();
        if receipt
            .arrival
            .as_ref()
            .is_some_and(|a| a.forward.carry_out)
        {
            let family = resident.admitted().to_vec();
            reference.close_aeon(resident, &family).unwrap();
        }
        assert!(receipt.refusal.is_none());
        if receipt.complete() {
            break;
        }
    }
}

use std::collections::BTreeSet;

fn word(index: usize) -> Vec<usize> {
    (0..4).rev().map(|bit| (index >> bit) & 1).collect()
}
fn support(response: &holonics::hnn::reference::JointWordResponse) -> BTreeSet<Vec<usize>> {
    (0..16)
        .map(word)
        .filter(|word| {
            response.faces.faces.iter().zip(word).all(|(face, class)| {
                let top = face
                    .cells()
                    .iter()
                    .map(|cell| (&cell.carry, cell.phase))
                    .max()
                    .unwrap();
                let own = &face.cells()[*class];
                (&own.carry, own.phase) == top
            })
        })
        .collect()
}
fn marginals(words: &BTreeSet<Vec<usize>>) -> Vec<[usize; 2]> {
    (0..4)
        .map(|j| {
            [
                words.iter().filter(|w| w[j] == 0).count(),
                words.iter().filter(|w| w[j] == 1).count(),
            ]
        })
        .collect()
}

fn bits(bytes: &[u8]) -> Vec<usize> {
    bytes
        .iter()
        .flat_map(|b| (0..8).rev().map(move |j| usize::from((b >> j) & 1)))
        .collect()
}
fn enter_span(
    reference: &Reference,
    resident: &mut Resident,
    field: &Field,
    entrance: &DrivenEntrance,
    moment: Option<MomentId>,
    classes: &[usize],
) -> MomentId {
    let input = packet(field, entrance, classes);
    let mut at = 0;
    let mut strand = moment;
    while at < input.len() {
        let (id, r) = reference
            .ingest(
                resident,
                strand.as_ref(),
                &input.part(at..input.len()).unwrap(),
            )
            .unwrap();
        at += r.forward.cells;
        strand = Some(id);
        if r.forward.carry_out {
            let family = resident.admitted().to_vec();
            reference.close_aeon(resident, &family).unwrap();
        }
    }
    strand.unwrap()
}
fn learned_from_actual_public_bytes(
    reference: &Reference,
    field: &Field,
    theta: &Constitution,
    entrance: &DrivenEntrance,
    phases: &ReceivingPhases,
) -> (Resident, MomentId) {
    let bytes = include_bytes!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../docs/THE_MACHINE.md"
    ));
    let raw = bits(&bytes[..2]);
    let mut resident = reference
        .mount_with(field, &Current::at_rest(field), theta.clone())
        .unwrap();
    let moment = enter_span(reference, &mut resident, field, entrance, None, &raw[..8]);
    for actual_values in raw[8..].chunks(phases.aperture()) {
        let pending = reference.refine(&mut resident, &moment, phases).unwrap().0;
        let actual = packet(field, entrance, actual_values);
        actual_return(reference, &mut resident, pending, &actual);
        let (staged, comparison) = reference.compare(&mut resident, pending, &actual).unwrap();
        let nonzero_pairs = comparison
            .deposit
            .factors()
            .iter()
            .filter(|step| {
                matches!(&step.gradient,
            holonics::hnn::constitution::FactorGradient::PairPort {outputs,current,earlier,..}
            if outputs.iter().chain(current).chain(earlier).flatten().any(|x|*x!=integer(0)))
            })
            .count();
        println!(
            "actual public source bytes {:?}, comparison bits {:?}, nonzero_pair_covectors={}",
            bytes[..2].to_vec(),
            actual_values,
            nonzero_pairs
        );
        reference.deposit(&mut resident, staged).unwrap();
    }
    (resident, moment)
}
fn future_counts(
    field: &Field,
    entrance: &DrivenEntrance,
    source: &holonics::hnn::SourceMoment,
    current: &Current,
    classes: &[usize],
) -> (holonics::hnn::SourceMoment, Current) {
    let mut moment = source.clone();
    let mut at = current.clone();
    let cells = packet(field, entrance, classes);
    let mut n = 0;
    while n < cells.len() {
        let r = moment
            .ingest(field, &mut at, &cells.part(n..cells.len()).unwrap())
            .unwrap();
        n += r.cells;
        holonics::hnn::moment::SourceCapacity::checked_of(&moment, field, &at).unwrap();
    }
    (moment, at)
}

#[test]
fn equal_source_marginals_keep_their_actual_future_pair_counts_in_the_native_carrier() {
    let (field, theta, entrance, phases) = fixture();
    let reference = Reference::new(8, u64::MAX);
    let (mut resident, moment) =
        learned_from_actual_public_bytes(&reference, &field, &theta, &entrance, &phases);
    let source = resident.moment(&moment).unwrap().clone();
    let current = resident.current().clone();
    let left = word(3);
    let right = word(6);
    let (a, ca) = future_counts(&field, &entrance, &source, &current, &left);
    let (b, cb) = future_counts(&field, &entrance, &source, &current, &right);
    assert_eq!(ca, cb);
    for phase in 0..2 {
        assert_eq!(
            a.phase_counts(0, phase).unwrap(),
            b.phase_counts(0, phase).unwrap()
        );
    }
    assert!((0..2).any(
        |phase| a.offset_counts(0, 1, phase).unwrap() != b.offset_counts(0, 1, phase).unwrap()
    ));
    let placed_a = source
        .continued(
            &field,
            &current,
            0,
            &left.iter().copied().map(Some).collect::<Vec<_>>(),
        )
        .unwrap();
    let placed_b = source
        .continued(
            &field,
            &current,
            0,
            &right.iter().copied().map(Some).collect::<Vec<_>>(),
        )
        .unwrap();
    assert_eq!(
        placed_a, placed_b,
        "old declared placement law intentionally has no new pairs"
    );
    let pending = reference.refine(&mut resident, &moment, &phases).unwrap().0;
    let old = reference
        .prepare_joint_section(&resident, pending, &entrance)
        .unwrap();
    let native = reference
        .prepare_joint_stream_section(&resident, pending, &entrance)
        .unwrap();
    let member = |family: &holonics::hnn::reference::JointWordFamily, w: &Vec<usize>| {
        family
            .responses()
            .iter()
            .find(|r| r.placement.as_ref() == Some(w))
            .unwrap()
            .faces
            .clone()
    };
    assert_eq!(member(old.family(), &left), member(old.family(), &right));
    let left_faces = member(native.family(), &left);
    let right_faces = member(native.family(), &right);
    println!(
        "equal first counts, different native pair tables; left whole {:?}; right whole {:?}",
        left_faces.logits, right_faces.logits
    );
    assert_ne!(
        left_faces, right_faces,
        "actual reached pair material must discriminate the matched marginal future configurations"
    );
    assert_eq!(resident.moment(&moment), Some(&source));
    assert_eq!(resident.current(), &current);
}

#[test]
fn native_complement_families_have_identical_source_station_marginals_but_distinct_whole_reads() {
    let (field, theta, entrance, phases) = fixture();
    let reference = Reference::new(8, u64::MAX);
    let (mut resident, moment) =
        learned_from_actual_public_bytes(&reference, &field, &theta, &entrance, &phases);
    let pending = reference.refine(&mut resident, &moment, &phases).unwrap().0;
    let prepared = reference
        .prepare_joint_stream_section(&resident, pending, &entrance)
        .unwrap();
    let a = [word(0), word(15)];
    let b = [word(3), word(12)];
    let aset = a.iter().cloned().collect();
    let bset = b.iter().cloned().collect();
    assert_eq!(marginals(&aset), marginals(&bset));
    let readings = |family: &[Vec<usize>; 2]| {
        family
            .iter()
            .map(|w| {
                prepared
                    .family()
                    .responses()
                    .iter()
                    .find(|r| r.placement.as_ref() == Some(w))
                    .unwrap()
                    .faces
                    .clone()
            })
            .collect::<Vec<_>>()
    };
    let left = readings(&a);
    let right = readings(&b);
    assert_ne!(left, right);
    let left_support: BTreeSet<_> = a
        .iter()
        .flat_map(|w| {
            support(
                prepared
                    .family()
                    .responses()
                    .iter()
                    .find(|r| r.placement.as_ref() == Some(w))
                    .unwrap(),
            )
        })
        .collect();
    let right_support: BTreeSet<_> = b
        .iter()
        .flat_map(|w| {
            support(
                prepared
                    .family()
                    .responses()
                    .iter()
                    .find(|r| r.placement.as_ref() == Some(w))
                    .unwrap(),
            )
        })
        .collect();
    println!(
        "native matched SOURCE marginals {:?}, left whole source {:?}, right whole source {:?}, left full support {:?}, right full support {:?}",
        marginals(&aset),
        a,
        b,
        left_support,
        right_support
    );
    // These are native field observations. No restricted diagnostic family can issue a commit.
    println!(
        "output marginal equality {:?}; output whole support differs {:?}",
        marginals(&left_support) == marginals(&right_support),
        left_support != right_support
    );
}

#[test]
fn actual_public_spans_with_equal_phase_marginals_are_distinguished_after_reached_learning() {
    let (field, theta, entrance, phases) = fixture();
    let reference = Reference::new(8, u64::MAX);
    let (trained, _) =
        learned_from_actual_public_bytes(&reference, &field, &theta, &entrance, &phases);
    let learned = trained.constitution().clone();
    let mut readings = Vec::new();
    let mut sources = Vec::new();
    let bytes = include_bytes!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../docs/THE_MACHINE.md"
    ));
    assert_eq!(&bytes[12..14], &[101, 58]);
    assert_eq!(&bytes[16..18], &[78, 78]);
    for span in [&bytes[12..14], &bytes[16..18]] {
        let mut resident = reference
            .mount_with(&field, &Current::at_rest(&field), learned.clone())
            .unwrap();
        let moment = enter_span(
            &reference,
            &mut resident,
            &field,
            &entrance,
            None,
            &bits(span),
        );
        let source = resident.moment(&moment).unwrap().clone();
        let pending = reference.refine(&mut resident, &moment, &phases).unwrap().0;
        let prepared = reference
            .prepare_joint_stream_section(&resident, pending, &entrance)
            .unwrap();
        sources.push((
            source,
            resident.current().clone(),
            resident.address().clone(),
        ));
        readings.push(prepared.family().clone());
    }
    assert_eq!(sources[0].1, sources[1].1);
    assert_eq!(sources[0].2, sources[1].2);
    assert_eq!(sources[0].0.window(), sources[1].0.window());
    for phase in 0..2 {
        assert_eq!(
            sources[0].0.phase_counts(0, phase).unwrap(),
            sources[1].0.phase_counts(0, phase).unwrap()
        );
    }
    assert!(
        (0..2).any(|phase| sources[0].0.offset_counts(0, 1, phase).unwrap()
            != sources[1].0.offset_counts(0, 1, phase).unwrap())
    );
    assert_ne!(readings[0].responses(), readings[1].responses());
    println!(
        "actual public matched marginal span bytes {:?} vs {:?}, native whole supports {:?} vs {:?}",
        &bytes[12..14],
        &bytes[16..18],
        readings[0].support(),
        readings[1].support()
    );
}
