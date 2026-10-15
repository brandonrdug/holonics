//! Actual section ingress, including a carry-out within its aperture. This tests passive native
//! deciding slots, not a joint generation certificate or useful semantic output.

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

#[test]
fn an_actual_section_acknowledges_its_prefix_and_cannot_compare_or_replay_it() {
    let (field, theta, entrance, phases) = fixture();
    let reference = Reference::new(8, u64::MAX);
    let (mut resident, moment, pending) = opened(&reference, &field, &theta, &entrance, &phases);
    let actual = packet(&field, &entrance, &[0, 1, 1, 0]);
    let first = reference
        .return_section(&mut resident, pending, &actual)
        .unwrap();
    assert_eq!(first.entered, 0..3);
    assert!(!first.complete());
    assert!(first.arrival.as_ref().unwrap().forward.carry_out);
    assert_eq!(resident.moment(&moment).unwrap().cells(), 4);
    let saved=resident.continuing_state(0).unwrap();
    let mut cold=reference.mount_continued(&field,&Current::at_rest(&field),theta.clone(),&saved).unwrap();
    assert!(reference.return_section(&mut cold,pending,&actual).is_err(),"old authority is not restored");
    let cold_pending=reference.read(&cold).unwrap().2.into_iter().find_map(|(handle,_)|match handle {Handle::Pending(id)=>Some(id),_=>None}).unwrap();
    assert!(
        matches!(reference.compare(&mut resident,pending,&actual),Err(HnnError::Unadmitted {reason})
        if reason.contains("completely"))
    );
    assert!(matches!(
        reference.return_section(&mut resident, pending, &actual),
        Err(HnnError::AeonAwaitingClose)
    ));
    let family = resident.admitted().to_vec();
    reference.close_aeon(&mut resident, &family).unwrap();
    let wrong = packet(&field, &entrance, &[0, 1, 0, 0]);
    let before = resident.state_bits();
    assert!(
        matches!(reference.return_section(&mut resident,pending,&wrong),Err(HnnError::Unadmitted {reason})
        if reason.contains("resumes"))
    );
    assert_eq!(before, resident.state_bits());
    let last = reference
        .return_section(&mut resident, pending, &actual)
        .unwrap();
    assert_eq!(last.entered, 3..4);
    assert!(last.complete());
    assert_eq!(
        resident.moment(&moment).unwrap().cells(),
        5,
        "only the unentered suffix entered"
    );
    assert!(
        matches!(reference.compare(&mut resident,pending,&wrong),Err(HnnError::Unadmitted {reason})
        if reason.contains("exterior consequence")),
        "complete actual input cannot be replaced by another teacher"
    );
    assert!(
        matches!(reference.return_section(&mut resident,pending,&actual),Err(HnnError::Unadmitted {reason})
        if reason.contains("once"))
    );
    let cold_family=cold.admitted().to_vec();
    reference.close_aeon(&mut cold,&cold_family).unwrap();
    let cold_last=reference.return_section(&mut cold,cold_pending,&actual).unwrap();
    assert_eq!(cold_last.entered,3..4,"cold continuation enters only the unacknowledged suffix");
    let (cold_staged,cold_comparison)=reference.compare(&mut cold,cold_pending,&actual).unwrap();
    let (staged, comparison) = reference.compare(&mut resident, pending, &actual).unwrap();
    assert_eq!(comparison.forward.faces().faces.len(), 4);
    assert_eq!(cold_comparison.forward,comparison.forward);
    reference.deposit(&mut resident, staged).unwrap();
    reference.deposit(&mut cold,cold_staged).unwrap();
    assert_eq!(cold.current(),resident.current());
    assert_eq!(cold.constitution(),resident.constitution());
    println!(
        "actual returned classes {:?}; acknowledged ranges {:?}, {:?}; comparison coordinates {}",
        actual.classes_read().collect::<Vec<_>>(),
        first.entered,
        last.entered,
        comparison.forward.faces().faces.len()
    );
}

#[test]
fn the_same_complete_arrival_with_and_without_publication_changes_a_later_native_section() {
    let (field, theta, entrance, phases) = fixture();
    let reference = Reference::new(8, u64::MAX);
    let actual = packet(&field, &entrance, &[0, 1, 1, 0]);
    let mut later = Vec::new();
    let mut later_cold = Vec::new();
    for publish in [true, false] {
        let (mut resident, moment, pending) =
            opened(&reference, &field, &theta, &entrance, &phases);
        let first = reference
            .return_section(&mut resident, pending, &actual)
            .unwrap();
        let family = resident.admitted().to_vec();
        reference.close_aeon(&mut resident, &family).unwrap();
        let last = reference
            .return_section(&mut resident, pending, &actual)
            .unwrap();
        assert_eq!((first.extent, last.extent), (3, 4));
        if publish {
            let (staged, _) = reference.compare(&mut resident, pending, &actual).unwrap();
            reference.deposit(&mut resident, staged).unwrap();
        } else {
            reference
                .discard(&mut resident, Handle::Pending(pending))
                .unwrap();
        }
        let saved =
            ContinuingState::from_text(&resident.continuing_state(0).unwrap().to_text()).unwrap();
        let mut cold = reference
            .mount_continued(&field, &Current::at_rest(&field), theta.clone(), &saved)
            .unwrap();
        assert_eq!(cold.current(), resident.current());
        assert_eq!(cold.constitution(), resident.constitution());
        let cold_moment = cold.moments().next().unwrap();
        assert_eq!(cold.moment(&cold_moment), resident.moment(&moment));
        let cold_next = reference
            .refine(&mut cold, &cold_moment, &phases)
            .unwrap()
            .0;
        later_cold.push(reference.release_faces(&cold, &cold_next).unwrap());
        let next = reference.refine(&mut resident, &moment, &phases).unwrap().0;
        let faces = reference.release_faces(&resident, &next).unwrap();
        println!(
            "later passive native section publication {publish}: {:?}",
            faces.logits
        );
        later.push(faces);
    }
    assert_ne!(
        later[0], later[1],
        "matched ingress and clock; only admitted publication differs"
    );
    assert_eq!(
        later, later_cold,
        "complete admitted cold continuation keeps the same later section"
    );
}

#[test]
fn foreign_scope_chart_and_short_section_refuse_before_any_arrival() {
    let (field, theta, entrance, phases) = fixture();
    let reference = Reference::new(8, u64::MAX);
    let (mut resident, moment, pending) = opened(&reference, &field, &theta, &entrance, &phases);
    let (mut other, _, _) = opened(&reference, &field, &theta, &entrance, &phases);
    let actual = packet(&field, &entrance, &[0, 1, 1, 0]);
    let before = other.state_bits();
    assert!(
        reference
            .return_section(&mut other, pending, &actual)
            .is_err()
    );
    assert_eq!(before, other.state_bits());
    let before = resident.state_bits();
    assert!(
        reference
            .return_section(&mut resident, pending, &actual.part(0..3).unwrap())
            .is_err()
    );
    let foreign = fixture_population(1 << 40, 1 << 15).0;
    let foreign_entrance = DrivenEntrance::found(
        &foreign,
        0,
        BoundaryIncidence::declared(vec![0, 1]).unwrap(),
    )
    .unwrap();
    let foreign_packet = packet(&foreign, &foreign_entrance, &[0, 1, 1, 0]);
    assert!(
        reference
            .return_section(&mut resident, pending, &foreign_packet)
            .is_err()
    );
    assert_eq!(before, resident.state_bits());
    assert_eq!(resident.moment(&moment).unwrap().cells(), 1);
    assert!(
        reference
            .commit_release(&mut resident, pending, &entrance, Some(&moment))
            .is_err(),
        "multi-coordinate point faces do not bypass the existing scalar release guard"
    );
}

#[test]
fn a_refused_publication_keeps_the_actual_complete_section_in_its_source() {
    let (field, theta, entrance, phases) = fixture_budget(0);
    let reference = Reference::new(8, u64::MAX);
    let (mut resident, moment, pending) = opened(&reference, &field, &theta, &entrance, &phases);
    let actual = packet(&field, &entrance, &[0, 1, 1, 0]);
    let first = reference
        .return_section(&mut resident, pending, &actual)
        .unwrap();
    let family = resident.admitted().to_vec();
    reference.close_aeon(&mut resident, &family).unwrap();
    let last = reference
        .return_section(&mut resident, pending, &actual)
        .unwrap();
    assert!(last.complete() && first.refusal.is_none() && last.refusal.is_none());
    let entered = resident.moment(&moment).unwrap().clone();
    let before = resident.constitution().clone();
    let current = resident.current().clone();
    let (staged, _) = reference.compare(&mut resident, pending, &actual).unwrap();
    assert!(matches!(
        reference.deposit(&mut resident, staged),
        Err(HnnError::ConstitutionBudget { .. })
    ));
    assert_eq!(resident.moment(&moment), Some(&entered));
    assert_eq!(resident.constitution(), &before);
    assert_eq!(resident.current(), &current);
    let next = reference.refine(&mut resident, &moment, &phases).unwrap().0;
    assert_eq!(
        reference
            .release_faces(&resident, &next)
            .unwrap()
            .faces
            .len(),
        4
    );
    println!(
        "refused publication still keeps actual acknowledged ranges {:?}, {:?} and {} source cells",
        first.entered,
        last.entered,
        entered.cells()
    );
}

#[test]
fn a_reversible_utf8_boundary_span_enters_whole_across_its_actual_carry_outs() {
    // This is a public primitive boundary chart: two native classes per bit. The native law
    // sees neither a character label nor an authored semantic target; the exterior codec alone
    // reads bytes. Theta names the constitution in the public elementary objects guide.
    let text = "Θ";
    let bits: Vec<_> = text
        .as_bytes()
        .iter()
        .flat_map(|byte| (0..8).rev().map(move |bit| usize::from((byte >> bit) & 1)))
        .collect();
    // The measured receiver admits aperture four (rank four). A sixteen-coordinate declaration
    // refused observability; preserve that guard and partition at the actual admitted aperture.
    let (field, theta, entrance, phases) = fixture();
    let reference = Reference::new(8, u64::MAX);
    let (mut resident, moment, mut pending) =
        opened(&reference, &field, &theta, &entrance, &phases);
    let actual = packet(&field, &entrance, &bits);
    let mut ranges = Vec::new();
    for start in (0..actual.len()).step_by(phases.aperture()) {
        if start != 0 {
            pending = reference.refine(&mut resident, &moment, &phases).unwrap().0;
        }
        let section = actual.part(start..start + phases.aperture()).unwrap();
        loop {
            let entered = reference
                .return_section(&mut resident, pending, &section)
                .unwrap();
            assert!(entered.refusal.is_none());
            ranges.push(start + entered.entered.start..start + entered.entered.end);
            if entered.arrival.as_ref().unwrap().forward.carry_out {
                let family = resident.admitted().to_vec();
                reference.close_aeon(&mut resident, &family).unwrap();
            }
            if entered.complete() {
                break;
            }
        }
        let (staged, compared) = reference.compare(&mut resident, pending, &section).unwrap();
        assert_eq!(compared.forward.faces().faces.len(), phases.aperture());
        reference.deposit(&mut resident, staged).unwrap();
    }
    assert_eq!(
        ranges,
        vec![0..3, 3..4, 4..7, 7..8, 8..11, 11..12, 12..15, 15..16]
    );
    assert_eq!(resident.moment(&moment).unwrap().cells(), 17);
    let decoded: Vec<u8> = actual
        .classes_read()
        .collect::<Vec<_>>()
        .chunks_exact(8)
        .map(|bits| bits.iter().fold(0u8, |byte, &bit| (byte << 1) | bit as u8))
        .collect();
    assert_eq!(std::str::from_utf8(&decoded).unwrap(), text);
    println!(
        "actual UTF8 bytes {:?}; entered {:?}; native comparison coordinates per section {}",
        decoded,
        ranges,
        phases.aperture()
    );
}

#[test]
fn the_unentered_suffix_does_not_teach_or_change_another_native_read() {
    let (field, theta, entrance, phases) = fixture();
    let reference = Reference::new(8, u64::MAX);
    let mut reads = Vec::new();
    let mut sources = Vec::new();
    let mut materials = Vec::new();
    let mut currents = Vec::new();
    // Only the final coordinate differs; neither final coordinate has entered at the carry-out.
    for suffix in [0, 1] {
        let (mut resident, moment, deciding) =
            opened(&reference, &field, &theta, &entrance, &phases);
        let actual = packet(&field, &entrance, &[0, 1, 1, suffix]);
        let acknowledged = reference
            .return_section(&mut resident, deciding, &actual)
            .unwrap();
        assert_eq!(acknowledged.entered, 0..3);
        let family = resident.admitted().to_vec();
        reference.close_aeon(&mut resident, &family).unwrap();
        sources.push(resident.moment(&moment).unwrap().clone());
        materials.push(resident.constitution().clone());
        currents.push(resident.current().clone());
        let next = reference.refine(&mut resident, &moment, &phases).unwrap().0;
        reads.push(reference.release_faces(&resident, &next).unwrap());
    }
    assert_eq!(sources[0], sources[1]);
    assert_eq!(materials[0], materials[1]);
    assert_eq!(currents[0], currents[1]);
    assert_eq!(
        reads[0], reads[1],
        "stored comparison operands cannot supply unentered input"
    );
}
