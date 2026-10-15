//! Candidate OUTPUT conditionals and actual scored returns share one read.
//! All hypotheses are read before the independently actual next packet is built.
//! No hypothesis enters source, material, the live tree or its likelihood population.

use holonics::compression::landmark::context::{BaseMeasure, StopPrior};
use holonics::geometry::{RatVec3, screw::ScrewGenerator};
use holonics::hnn::encoding::{BoundaryIncidence, DrivenEntrance};
use holonics::hnn::field::{ContactDeclaration, CribDeclaration, ReceiverDeclaration};
use holonics::hnn::port::{ExecutionPort, Handle, MomentId, PendingId, ReceiptDetail};
use holonics::hnn::receiving::{self, ReceivingPhases};
use holonics::hnn::reference::{Reference, Resident};
use holonics::hnn::{
    Constitution, ConstitutionRead, Current, Encoded, Field, FieldDeclaration, RingDeclaration,
};
use holonics::ratio::{integer, rat};

fn fixture() -> (Field, Constitution, DrivenEntrance, ReceivingPhases) {
    // The native-v7 public binary boundary, including its real clocks/contact.
    let ring = |lock| RingDeclaration {
        period: 2,
        lock,
        initial: 0,
        admittance: integer(2),
        screw: ScrewGenerator::new(RatVec3::from_i64(0, 0, 1), RatVec3::zero()),
        placements: (0..2)
            .map(|node| FieldDeclaration::quarter_turn(node, 2))
            .collect(),
        reflector: vec![0, 1],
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
                aperture: 4,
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
            population: 1 << 16,
            lattice: Default::default(),
        }
        .by_lattice_rule(),
    )
    .unwrap();
    let theta = Constitution::initial(&field, 1 << 40).unwrap();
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

fn bits(byte: u8) -> Vec<usize> {
    (0..8)
        .rev()
        .map(|bit| usize::from((byte >> bit) & 1))
        .collect()
}

fn packet(field: &Field, entrance: &DrivenEntrance, values: &[usize]) -> Encoded {
    entrance.admit(field, &[values.to_vec()]).unwrap().remove(0)
}

fn enter(reference: &Reference, resident: &mut Resident, input: &Encoded) -> MomentId {
    let mut at = 0;
    let mut moment = None;
    while at < input.len() {
        let (id, received) = reference
            .ingest(
                resident,
                moment.as_ref(),
                &input.part(at..input.len()).unwrap(),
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
        let received = reference.return_section(resident, pending, actual).unwrap();
        assert!(received.refusal.is_none());
        if received
            .arrival
            .as_ref()
            .is_some_and(|a| a.forward.carry_out)
        {
            let family = resident.admitted().to_vec();
            reference.close_aeon(resident, &family).unwrap();
        }
        if received.complete() {
            break;
        }
    }
}

fn decide(
    reference: &Reference,
    field: &Field,
    theta: Constitution,
    entrance: &DrivenEntrance,
    phases: &ReceivingPhases,
    learn: bool,
) -> (Resident, MomentId, PendingId) {
    let public = include_bytes!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../docs/THE_MACHINE.md"
    ));
    let mut resident = reference
        .mount_with(field, &Current::at_rest(field), theta)
        .unwrap();
    let seed = packet(field, entrance, &bits(public[0]));
    let moment = enter(reference, &mut resident, &seed);
    if learn {
        for classes in bits(public[1]).chunks(phases.aperture()) {
            let pending = reference.refine(&mut resident, &moment, phases).unwrap().0;
            let actual = packet(field, entrance, classes);
            actual_return(reference, &mut resident, pending, &actual);
            let (staged, _) = reference.compare(&mut resident, pending, &actual).unwrap();
            reference.deposit(&mut resident, staged).unwrap();
            // Completed comparison publication owns its Pending consumption.
        }
    }
    let pending = reference.refine(&mut resident, &moment, phases).unwrap().0;
    (resident, moment, pending)
}

fn words(alphabet: usize, stations: usize) -> Vec<Vec<usize>> {
    let count = alphabet.checked_pow(stations.try_into().unwrap()).unwrap();
    (0..count)
        .map(|mut value| {
            let mut word = vec![0; stations];
            for class in word.iter_mut().rev() {
                *class = value % alphabet;
                value /= alphabet;
            }
            word
        })
        .collect()
}

#[test]
fn every_detached_output_trace_and_actual_return_use_the_scored_read() {
    let (field, theta, entrance, phases) = fixture();
    let reference = Reference::new(8, u64::MAX);
    let (mut resident, _moment, pending) =
        decide(&reference, &field, theta, &entrance, &phases, true);
    let original = format!("{resident:?}");
    let observation = reference
        .observe_pending_contribution(&resident, pending)
        .unwrap();
    let address = resident.address().clone();
    let population = resident.constitution().population(phases.ring()).unwrap();
    assert!(population.cells() > 0);
    assert_ne!(
        population.weight(receiving::TREE).unwrap(),
        population.weight(receiving::COMBINED).unwrap(),
        "the actual prior passage must exercise retained, non-half likelihood weights"
    );

    // Source placements are not output prefixes. This is the COMPLETE output
    // partition at ONE actually kept source Word, without another forward.
    let hypotheses = words(field.alphabet(), phases.aperture());
    let traces = hypotheses
        .iter()
        .map(|word| {
            reference
                .conditional_pending_read(&resident, pending, word)
                .unwrap()
        })
        .collect::<Vec<_>>();
    let mut nontrivial_overlay = false;
    for (word, trace) in hypotheses.iter().zip(&traces) {
        let trees = phases
            .tree_faces(resident.constitution(), &address, word)
            .unwrap();
        let combined = phases.combine(&observation.native, &trees).unwrap();
        let scored = receiving::score(population, phases.ring(), &combined, &trees, word).unwrap();
        assert_eq!(&trace.word, word);
        for (j, &class) in word.iter().enumerate() {
            let read = &trace.readings[j];
            assert_eq!(read.station, j);
            assert_eq!(read.tree, trees[j]);
            assert_eq!(read.combined_face, combined.faces[j]);
            assert_eq!(read.classes[class].model_code, scored.model[j]);
            assert_eq!(read.classes[class].tree_code, scored.tree[j]);
            assert_eq!(read.classes[class].step, scored.steps[j]);
            assert_eq!(
                read.combined_face.phases(),
                observation.native.faces[j].phases()
            );
            assert_eq!(
                read.combined_face.fibres(),
                observation.native.faces[j].fibres()
            );
            assert_eq!(read.work.population_receives, j);
            assert_eq!(read.work.class_reads, j + field.alphabet());
            nontrivial_overlay |= read.tree != observation.trees[j];
        }
    }
    assert!(
        nontrivial_overlay,
        "this actual passage must exercise a within-word tree overlay"
    );
    for (word, expected) in hypotheses.iter().zip(&traces).rev() {
        assert_eq!(
            reference
                .conditional_pending_read(&resident, pending, word)
                .unwrap(),
            *expected,
            "a sibling's hypothetical observations must not reach another branch"
        );
    }
    // Same earlier output, DIFFERENT current class/suffix: the current all-class
    // receiving read is identical, not conditioned by the selected current class.
    let mut nonempty_prefix_pairs = 0;
    for left in &traces {
        for right in &traces {
            for j in 0..phases.aperture() {
                if left.word[..j] == right.word[..j] {
                    assert_eq!(left.readings[j], right.readings[j]);
                    if j > 0 && left.word[j..] != right.word[j..] {
                        nonempty_prefix_pairs += 1;
                    }
                }
            }
        }
    }
    assert!(nonempty_prefix_pairs > 0);
    assert_eq!(original, format!("{resident:?}"));

    // Only NOW is the independent actual next section read from the exterior.
    // It selects an already computed hypothesis; it never taught preparation.
    let public = include_bytes!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../docs/THE_MACHINE.md"
    ));
    let actual_classes = bits(public[2])[..phases.aperture()].to_vec();
    let expected = &traces[hypotheses.binary_search(&actual_classes).unwrap()];
    let actual = packet(&field, &entrance, &actual_classes);
    actual_return(&reference, &mut resident, pending, &actual);
    let (_, comparison) = reference.compare(&mut resident, pending, &actual).unwrap();
    let ReceiptDetail::Compare { model, tree, .. } = &comparison.receipt.detail else {
        panic!("the actual comparison must return its own station code series");
    };
    for (j, &class) in actual_classes.iter().enumerate() {
        let read = &expected.readings[j];
        assert_eq!(read.classes[class].model_code, model[j]);
        assert_eq!(read.classes[class].tree_code, tree[j]);
        assert_eq!(read.classes[class].step, comparison.deposit.receiving()[j]);
        assert_eq!(read.combined_face, comparison.forward.faces().faces[j]);
    }
}

#[test]
fn a_conditional_tie_stays_plural_and_foreign_malformed_or_stale_reads_are_atomic() {
    let (field, theta, entrance, phases) = fixture();
    let reference = Reference::new(8, u64::MAX);
    let (mut resident, _moment, pending) =
        decide(&reference, &field, theta, &entrance, &phases, false);
    let word = vec![0; phases.aperture()];
    let trace = reference
        .conditional_pending_read(&resident, pending, &word)
        .unwrap();
    assert_eq!(
        trace.readings[0].leaders,
        (0..field.alphabet()).collect::<Vec<_>>(),
        "the exact initial receiving tie must preserve every class"
    );
    let before = format!("{resident:?}");
    assert!(
        reference
            .conditional_pending_read(&resident, pending, &word[..word.len() - 1])
            .is_err()
    );
    let mut outside = word.clone();
    outside[0] = field.alphabet();
    assert!(
        reference
            .conditional_pending_read(&resident, pending, &outside)
            .is_err()
    );
    assert_eq!(before, format!("{resident:?}"));

    let foreign = resident.fork_unstaged().unwrap();
    let foreign_before = format!("{foreign:?}");
    assert!(
        reference
            .conditional_pending_read(&foreign, pending, &word)
            .is_err()
    );
    assert_eq!(foreign_before, format!("{foreign:?}"));
    let actual = packet(&field, &entrance, &word);
    actual_return(&reference, &mut resident, pending, &actual);
    let (staged, _) = reference.compare(&mut resident, pending, &actual).unwrap();
    reference.deposit(&mut resident, staged).unwrap();
    let after = format!("{resident:?}");
    assert!(
        reference
            .conditional_pending_read(&resident, pending, &word)
            .is_err()
    );
    assert_eq!(after, format!("{resident:?}"));
    // No unread comparison is manufactured to repair the refused stale view.
    assert!(
        reference
            .read(&resident)
            .unwrap()
            .2
            .iter()
            .all(|(handle, _)| { !matches!(handle, Handle::Staged(_)) })
    );
}
