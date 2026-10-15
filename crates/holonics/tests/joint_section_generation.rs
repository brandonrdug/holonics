//! Whole same-Word response families and actual joint source emission (Refs #73, #148).
//! Source placements are a declared finite control future, not a symbolic input-stream or useful prose claim.

use holonics::compression::landmark::context::{BaseMeasure, StopPrior};
use holonics::geometry::{RatVec3, screw::ScrewGenerator};
use holonics::hnn::constitution::ContinuingState;
use holonics::hnn::encoding::{BoundaryIncidence, DrivenEntrance};
use holonics::hnn::field::{ContactDeclaration, CribDeclaration, ReceiverDeclaration};
use holonics::hnn::port::{ExecutionPort, Handle, MomentId, PendingId};
use holonics::hnn::receiving::ReceivingPhases;
use holonics::hnn::reference::{Reference, Resident};
use holonics::hnn::{
    Constitution, Current, Encoded, Field, FieldDeclaration, HnnError, RingDeclaration,
};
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
            offsets: vec![],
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
    let (moment, input) = reference
        .ingest(&mut resident, None, &packet(field, entrance, &[0]))
        .unwrap();
    assert!(!input.forward.carry_out);
    let pending = reference.refine(&mut resident, &moment, phases).unwrap().0;
    (resident, moment, pending)
}

fn bits(text: &str) -> Vec<usize> {
    text.as_bytes()
        .iter()
        .flat_map(|byte| (0..8).rev().map(move |bit| usize::from((byte >> bit) & 1)))
        .collect()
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

#[test]
fn the_native_complete_family_reproduces_its_kept_word_and_retains_whole_support() {
    let (field, theta, entrance, phases) = fixture();
    let reference = Reference::new(8, u64::MAX);
    let (resident, _, pending) = opened(&reference, &field, &theta, &entrance, &phases);
    let before = format!("{resident:?}");
    let prepared = reference
        .prepare_joint_section(&resident, pending, &entrance)
        .unwrap();
    assert_eq!(before, format!("{resident:?}"));
    let partition = field
        .alphabet()
        .checked_pow(u32::try_from(phases.aperture()).unwrap())
        .unwrap();
    assert_eq!(prepared.family().responses().len(), partition + 1);
    assert_eq!(
        prepared.family().responses()[0].faces,
        reference.release_faces(&resident, &pending).unwrap()
    );
    // A flat native wave leaves the first conditional population read tied.
    // Later prefix reception can change its conditional support, so the old
    // blind Cartesian support count is no longer the generation contract.
    assert!(prepared.family().support().len() > 1);
    assert!(prepared.family().support().len() <= partition);
    assert!(
        prepared.family().emitted().is_none(),
        "the unresolved conditional fibre holds"
    );
    let mut union = std::collections::BTreeSet::new();
    for response in prepared.family().responses() {
        assert!(!response.conditional.is_empty());
        for trace in &response.conditional {
            assert_eq!(trace.word.len(), phases.aperture());
            assert_eq!(trace.readings.len(), phases.aperture());
            assert_eq!(trace.full_aperture_tree_faces, phases.aperture());
            for (j, read) in trace.readings.iter().enumerate() {
                assert_eq!(read.station, j);
                assert!(read.leaders.contains(&trace.word[j]));
            }
            union.insert(trace.word.clone());
        }
    }
    assert_eq!(
        union.into_iter().collect::<Vec<_>>(),
        prepared.family().support()
    );
    let work = prepared.family().conditional_work();
    assert_eq!(work.partition_words, partition);
    assert_eq!(work.source_responses, prepared.family().responses().len());
    assert!(work.prefix_reads <= work.prefix_read_bound);
    assert!(work.terminal_words <= work.terminal_word_bound);
    assert_eq!(
        work.terminal_words,
        prepared
            .family()
            .responses()
            .iter()
            .map(|r| r.conditional.len())
            .sum::<usize>()
    );
    assert_eq!(work.full_aperture_preflights, work.terminal_words);
    for trace in &prepared.family().responses()[0].conditional {
        assert_eq!(
            *trace,
            reference
                .conditional_pending_read(&resident, pending, &trace.word)
                .unwrap()
        );
    }
    assert_eq!(before, format!("{resident:?}"));
    println!("conditional finite-partition work {work:?}");
    println!(
        "complete native family: {} whole source responses; whole class support {:?}",
        prepared.family().responses().len(),
        prepared.family().support()
    );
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

fn finish_emission(
    reference: &Reference,
    resident: &mut Resident,
    entrance: &DrivenEntrance,
    pending: PendingId,
    mut receipt: holonics::hnn::reference::JointEmissionAcknowledgement,
) {
    loop {
        println!(
            "actual generated prefix {:?}, total {}",
            receipt.entered, receipt.total
        );
        assert!(receipt.refusal.is_none());
        if receipt
            .arrival
            .as_ref()
            .is_some_and(|a| a.forward.carry_out)
        {
            let family = resident.admitted().to_vec();
            reference.close_aeon(resident, &family).unwrap();
        }
        if receipt.complete() {
            break;
        }
        receipt = reference
            .resume_joint_emission(resident, pending, entrance)
            .unwrap();
    }
}

#[test]
fn actual_public_passage_and_return_produce_a_native_joint_action() {
    let (field, theta, entrance, phases) = fixture();
    let reference = Reference::new(8, u64::MAX);
    let mut resident = reference
        .mount_with(&field, &Current::at_rest(&field), theta)
        .unwrap();
    let source = packet(
        &field,
        &entrance,
        &bits("A continuing field of complex parametrons."),
    );
    let moment = enter(&reference, &mut resident, None, &source);
    let returned = bits("Θ");
    let mut emitted = Vec::new();
    // This is the declared actual public two-byte passage, partitioned at the native aperture.
    // No correction is repeated until release and no target enters the prepare inputs.
    for (section, classes) in returned.chunks(phases.aperture()).enumerate() {
        let pending = reference.refine(&mut resident, &moment, &phases).unwrap().0;
        let prepared = reference
            .prepare_joint_section(&resident, pending, &entrance)
            .unwrap();
        assert_eq!(
            prepared.family().responses()[0].faces,
            reference.release_faces(&resident, &pending).unwrap()
        );
        println!(
            "public source {} bits, actual section {}, whole native support {:?}",
            source.len(),
            section,
            prepared.family().support()
        );
        let generated = prepared.family().emitted().map(<[usize]>::to_vec);
        let committed = reference
            .commit_joint_section(&mut resident, prepared, &entrance)
            .unwrap();
        if let Some(receipt) = committed.emission {
            emitted.push(generated.unwrap());
            finish_emission(&reference, &mut resident, &entrance, pending, receipt);
        }
        let actual = packet(&field, &entrance, classes);
        actual_return(&reference, &mut resident, pending, &actual);
        assert!(
            resident.continuing_state(0).is_ok(),
            "the complete pending current is capturable"
        );
        let (staged, _) = reference.compare(&mut resident, pending, &actual).unwrap();
        assert!(
            resident.continuing_state(0).is_ok(),
            "the contemporary staged request is capturable"
        );
        reference.deposit(&mut resident, staged).unwrap();
    }
    println!("whole actual generated native class sections {:?}", emitted);
    assert!(
        !emitted.is_empty(),
        "declared full actual passage must produce an observed robust joint release"
    );
    // The admitted passage format now retains the generated-arrival guard at
    // completed boundaries. It still refuses the live authorities above.
    let saved = resident
        .continuing_state(0)
        .expect("completed generated boundary is admitted");
    assert_eq!(ContinuingState::from_text(&saved.to_text()).unwrap(), saved);
    let generated: u64 = saved
        .passage()
        .unwrap()
        .lines()
        .find_map(|line| line.strip_prefix("generated-arrivals "))
        .expect("the generated guard is retained")
        .parse()
        .unwrap();
    assert!(
        generated > 0,
        "the observed native emissions cannot restore as a non-generating passage"
    );
}

fn formed(
    reference: &Reference,
    field: &Field,
    theta: &Constitution,
    entrance: &DrivenEntrance,
    phases: &ReceivingPhases,
) -> (Resident, MomentId) {
    let mut resident = reference
        .mount_with(field, &Current::at_rest(field), theta.clone())
        .unwrap();
    let source = packet(
        field,
        entrance,
        &bits("A continuing field of complex parametrons."),
    );
    let moment = enter(reference, &mut resident, None, &source);
    for classes in bits("Θ")[..8].chunks(phases.aperture()) {
        let pending = reference.refine(&mut resident, &moment, phases).unwrap().0;
        actual_return(
            reference,
            &mut resident,
            pending,
            &packet(field, entrance, classes),
        );
        let (staged, _) = reference
            .compare(&mut resident, pending, &packet(field, entrance, classes))
            .unwrap();
        reference.deposit(&mut resident, staged).unwrap();
    }
    (resident, moment)
}

#[test]
fn the_same_emission_and_actual_return_with_withheld_publication_change_later_whole_reads() {
    let (field, theta, entrance, phases) = fixture();
    let reference = Reference::new(8, u64::MAX);
    let mut outcomes = Vec::new();
    for publish in [true, false] {
        let (mut resident, moment) = formed(&reference, &field, &theta, &entrance, &phases);
        let pending = reference.refine(&mut resident, &moment, &phases).unwrap().0;
        let prepared = reference
            .prepare_joint_section(&resident, pending, &entrance)
            .unwrap();
        let emitted = prepared
            .family()
            .emitted()
            .expect("same formed native action")
            .to_vec();
        // No future target has entered: both branches decide on the same actual point.
        let committed = reference
            .commit_joint_section(&mut resident, prepared, &entrance)
            .unwrap();
        assert!(
            reference
                .compare(
                    &mut resident,
                    pending,
                    &packet(&field, &entrance, &[1, 0, 0, 1])
                )
                .is_err()
        );
        finish_emission(
            &reference,
            &mut resident,
            &entrance,
            pending,
            committed.emission.unwrap(),
        );
        let actual = packet(&field, &entrance, &bits("Θ")[8..12]);
        actual_return(&reference, &mut resident, pending, &actual);
        if publish {
            let (staged, _) = reference.compare(&mut resident, pending, &actual).unwrap();
            reference.deposit(&mut resident, staged).unwrap();
        } else {
            reference
                .discard(&mut resident, Handle::Pending(pending))
                .unwrap();
        }
        let next = reference.refine(&mut resident, &moment, &phases).unwrap().0;
        let later = reference
            .prepare_joint_section(&resident, next, &entrance)
            .unwrap();
        outcomes.push((
            emitted,
            resident.current().clone(),
            resident.moment(&moment).unwrap().clone(),
            later.family().clone(),
        ));
    }
    assert_eq!(outcomes[0].0, outcomes[1].0);
    assert_eq!(outcomes[0].1, outcomes[1].1);
    assert_eq!(outcomes[0].2, outcomes[1].2);
    assert_ne!(
        outcomes[0].3.responses(),
        outcomes[1].3.responses(),
        "actual correction changes the later same-law whole native response family"
    );
    println!(
        "matched emitted {:?}; publication later point {:?}; withheld later point {:?}",
        outcomes[0].0,
        outcomes[0].3.responses()[0].faces.logits,
        outcomes[1].3.responses()[0].faces.logits
    );
}

#[test]
fn a_committed_joint_action_acknowledges_only_its_suffix_before_actual_return() {
    let (field, theta, entrance, phases) = fixture();
    let reference = Reference::new(8, u64::MAX);
    let (mut resident, moment) = formed(&reference, &field, &theta, &entrance, &phases);
    // An actual next source bit moves to the nonclosing source residue. It is never a teacher.
    enter(
        &reference,
        &mut resident,
        Some(moment),
        &packet(&field, &entrance, &[bits("Θ")[8]]),
    );
    let pending = reference.refine(&mut resident, &moment, &phases).unwrap().0;
    let prepared = reference
        .prepare_joint_section(&resident, pending, &entrance)
        .unwrap();
    let committed = reference
        .commit_joint_section(&mut resident, prepared, &entrance)
        .unwrap();
    let first = committed
        .emission
        .expect("the formed whole family releases at the reached residue");
    assert_eq!(first.entered, 0..3);
    assert!(!first.complete());
    let after = resident.moment(&moment).unwrap().clone();
    let actual = packet(&field, &entrance, &bits("Θ")[8..12]);
    assert!(
        reference
            .return_section(&mut resident, pending, &actual)
            .is_err()
    );
    assert!(reference.compare(&mut resident, pending, &actual).is_err());
    assert_eq!(resident.moment(&moment), Some(&after));
    let family = resident.admitted().to_vec();
    reference.close_aeon(&mut resident, &family).unwrap();
    let mut fork = resident.fork().unwrap();
    let fork_pending = fork.reissued(pending).unwrap();
    let fork_moment = fork.reissued(moment).unwrap();
    let fork_suffix = reference
        .resume_joint_emission(&mut fork, fork_pending, &entrance)
        .unwrap();
    assert_eq!(fork_suffix.entered, 3..4);
    let mut interposed = resident.fork().unwrap();
    let other_pending = interposed.reissued(pending).unwrap();
    let other_moment = interposed.reissued(moment).unwrap();
    enter(
        &reference,
        &mut interposed,
        Some(other_moment),
        &packet(&field, &entrance, &[0]),
    );
    let before = interposed.moment(&other_moment).unwrap().clone();
    assert!(
        reference
            .resume_joint_emission(&mut interposed, other_pending, &entrance)
            .is_err(),
        "an unrelated source entry invalidates the acknowledged full clock witness"
    );
    assert_eq!(interposed.moment(&other_moment), Some(&before));
    let suffix = reference
        .resume_joint_emission(&mut resident, pending, &entrance)
        .unwrap();
    assert_eq!(suffix.entered, 3..4);
    assert!(suffix.complete());
    assert_eq!(fork.current(), resident.current());
    assert_eq!(fork.moment(&fork_moment), resident.moment(&moment));

    assert!(
        reference
            .resume_joint_emission(&mut resident, pending, &entrance)
            .is_err()
    );
    actual_return(&reference, &mut resident, pending, &actual);
    let (staged, _) = reference.compare(&mut resident, pending, &actual).unwrap();
    reference.deposit(&mut resident, staged).unwrap();
    println!(
        "actual joint emission acknowledgement 0..3 then3..4; independent complete return then deposit"
    );
}

#[test]
fn foreign_and_stale_whole_capabilities_refuse_without_an_action() {
    let (field, theta, entrance, phases) = fixture();
    let reference = Reference::new(8, u64::MAX);
    let (mut owner, moment, pending) = opened(&reference, &field, &theta, &entrance, &phases);
    let (mut foreign, foreign_moment, _) = opened(&reference, &field, &theta, &entrance, &phases);
    let prepared = reference
        .prepare_joint_section(&owner, pending, &entrance)
        .unwrap();
    let before = foreign.moment(&foreign_moment).unwrap().clone();
    assert!(matches!(
        reference.commit_joint_section(&mut foreign, prepared, &entrance),
        Err(HnnError::ForeignHandle { .. })
    ));
    assert_eq!(foreign.moment(&foreign_moment), Some(&before));
    let prepared = reference
        .prepare_joint_section(&owner, pending, &entrance)
        .unwrap();
    enter(
        &reference,
        &mut owner,
        Some(moment),
        &packet(&field, &entrance, &[1]),
    );
    let before = owner.moment(&moment).unwrap().clone();
    assert!(
        reference
            .commit_joint_section(&mut owner, prepared, &entrance)
            .is_err()
    );
    assert!(
        reference
            .prepare_joint_section(&owner, pending, &entrance)
            .is_err()
    );
    assert_eq!(owner.moment(&moment), Some(&before));
}

#[test]
fn a_supported_complete_cold_restore_preserves_the_whole_family_before_generation() {
    let (field, theta, entrance, phases) = fixture();
    let reference = Reference::new(8, u64::MAX);
    let (mut live, moment) = formed(&reference, &field, &theta, &entrance, &phases);
    let saved = ContinuingState::from_text(&live.continuing_state(0).unwrap().to_text()).unwrap();
    let mut cold = reference
        .mount_continued(&field, &Current::at_rest(&field), theta, &saved)
        .unwrap();
    let cold_moment = cold.moments().next().unwrap();
    assert_eq!(cold.current(), live.current());
    assert_eq!(cold.constitution(), live.constitution());
    assert_eq!(cold.moment(&cold_moment), live.moment(&moment));
    let live_pending = reference.refine(&mut live, &moment, &phases).unwrap().0;
    let cold_pending = reference
        .refine(&mut cold, &cold_moment, &phases)
        .unwrap()
        .0;
    let live_prepared = reference
        .prepare_joint_section(&live, live_pending, &entrance)
        .unwrap();
    let cold_prepared = reference
        .prepare_joint_section(&cold, cold_pending, &entrance)
        .unwrap();
    assert_eq!(live_prepared.family(), cold_prepared.family());
    let live_commit = reference
        .commit_joint_section(&mut live, live_prepared, &entrance)
        .unwrap();
    let cold_commit = reference
        .commit_joint_section(&mut cold, cold_prepared, &entrance)
        .unwrap();
    finish_emission(
        &reference,
        &mut live,
        &entrance,
        live_pending,
        live_commit.emission.unwrap(),
    );
    finish_emission(
        &reference,
        &mut cold,
        &entrance,
        cold_pending,
        cold_commit.emission.unwrap(),
    );
    assert_eq!(cold.current(), live.current());
    assert_eq!(cold.moment(&cold_moment), live.moment(&moment));
    assert!(
        cold.continuing_state(0).is_ok(),
        "the committed action and its acknowledged extent are capturable"
    );
}
