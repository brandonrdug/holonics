//! The reusable situated lifecycle against the existing manual native path.
//! Same declared consumer geometry, tolerance 1/16, original actual comparisons.

#[path = "../examples/athena_precision_stream/field.rs"]
mod consumer;

use holonics::hnn::constitution::LinearLocus;
use holonics::hnn::constitution::response::LocalResponseLaw;
use holonics::hnn::constitution::response::realization::{
    HostLocalResponseArithmetic, LocalResponseArithmetic,
};
use holonics::hnn::encoding::{BoundaryIncidence, DrivenEntrance};
use holonics::hnn::port::{ExecutionPort, MomentId, PendingId};
use holonics::hnn::receiving::ReceivingPhases;
use holonics::hnn::reference::{LocalResponseAuditRequest, Reference, Resident};
use holonics::hnn::{Constitution, Current, Encoded, Field, HnnError};
use holonics::ratio::{Rat, integer};

fn packet(field: &Field, entrance: &DrivenEntrance, values: &[usize]) -> Encoded {
    entrance.admit(field, &[values.to_vec()]).unwrap().remove(0)
}

fn close(reference: &Reference, resident: &mut Resident) {
    let phases = resident.admitted().to_vec();
    if resident.ledger().complete_balance().is_some() {
        reference.close_aeon(resident, &phases).unwrap();
    } else {
        reference.close_aeon_observed(resident, &phases).unwrap();
    }
}

fn seed(reference: &Reference, resident: &mut Resident, input: &Encoded) -> MomentId {
    let mut at = 0;
    let mut moment = None;
    while at < input.len() {
        let (id, r) = reference
            .ingest(
                resident,
                moment.as_ref(),
                &input.part(at..input.len()).unwrap(),
            )
            .unwrap();
        at += r.forward.cells;
        moment = Some(id);
        if r.forward.carry_out {
            close(reference, resident);
        }
    }
    moment.unwrap()
}

fn return_manual(
    reference: &Reference,
    resident: &mut Resident,
    pending: PendingId,
    actual: &Encoded,
) {
    loop {
        let r = reference.return_section(resident, pending, actual).unwrap();
        assert!(r.refusal.is_none());
        if r.arrival.as_ref().is_some_and(|a| a.forward.carry_out) {
            close(reference, resident);
        }
        if r.complete() {
            break;
        }
    }
}

fn setup() -> (
    Field,
    Reference,
    Resident,
    DrivenEntrance,
    MomentId,
    ReceivingPhases,
) {
    let field = consumer::field(1 << 16);
    let theta = Constitution::initial(&field, 1 << 40).unwrap();
    let entrance =
        DrivenEntrance::found(&field, 0, BoundaryIncidence::declared(vec![0, 1]).unwrap()).unwrap();
    let reference = Reference::new(8, u64::MAX)
        .with_material_continuation()
        .with_confidence_transport(
            &field,
            0,
            LinearLocus::SourcePort(0),
            LinearLocus::Receiving(1),
        )
        .unwrap();
    let mut resident = reference
        .mount_with(&field, &Current::at_rest(&field), theta)
        .unwrap();
    // Actual public prose's first byte, encoded at the exterior only.
    let byte = include_bytes!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../docs/THE_MACHINE.md"
    ))[0];
    let values = (0..8)
        .rev()
        .map(|n| usize::from((byte >> n) & 1))
        .collect::<Vec<_>>();
    let moment = seed(
        &reference,
        &mut resident,
        &packet(&field, &entrance, &values),
    );
    let phases = resident.admitted()[0].clone();
    (field, reference, resident, entrance, moment, phases)
}

#[test]
fn situated_release_return_and_consolidating_publication_equal_the_existing_native_path() {
    let (field, reference, mut resident, entrance, moment, phases) = setup();
    let mut manual = resident.fork_unstaged().unwrap();
    let manual_moment = manual.reissued(moment).unwrap();
    let law = LocalResponseLaw::new(integer(1), integer(1)).unwrap();
    // Real public prose / Lean / Rust exterior bytes. No semantic mapping enters the field.
    let bytes = [
        include_bytes!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../docs/THE_MACHINE.md"
        ))[1],
        include_bytes!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../lean/Holonics.lean"
        ))[0],
        include_bytes!(concat!(env!("CARGO_MANIFEST_DIR"), "/src/lib.rs"))[0],
    ];
    for byte in bytes {
        for half in [byte >> 4, byte & 15] {
            let mut section = reference
                .situated_section(&mut resident, &moment, &phases)
                .unwrap();
            let mp = reference
                .refine(&mut manual, &manual_moment, &phases)
                .unwrap()
                .0;
            let prepared = reference
                .prepare_joint_stream_section(&manual, mp, &entrance)
                .unwrap();
            let family = prepared.family().clone();
            let source_before = resident.moment(&moment).unwrap().clone();
            let current_before = resident.current().clone();
            assert_eq!(
                section
                    .release(&reference, &mut resident, &entrance)
                    .unwrap(),
                &family
            );
            // The manual native prediction boundary also spends its original
            // prepared family WITHOUT ingesting its own prediction as data.
            assert_eq!(
                reference
                    .commit_joint_prediction(&mut manual, prepared, &entrance)
                    .unwrap(),
                family
            );
            assert_eq!(resident.moment(&moment), Some(&source_before));
            assert_eq!(resident.current(), &current_before);
            // Target is supplied only AFTER the equal immutable releases.
            let values = (0..4)
                .rev()
                .map(|n| usize::from((half >> n) & 1))
                .collect::<Vec<_>>();
            let actual = packet(&field, &entrance, &values);
            let compared = section
                .receive_and_compare(&reference, &mut resident, &actual)
                .unwrap();
            assert_eq!(
                resident.moment(&moment).unwrap().cells(),
                source_before.cells() + 4
            );
            assert_eq!(resident.native_source_releases(), 0);
            return_manual(&reference, &mut manual, mp, &actual);
            let (ms, mc) = reference.compare(&mut manual, mp, &actual).unwrap();
            assert_eq!(compared.forward, mc.forward);
            let source = resident.moment(&moment).unwrap().clone();
            let current = resident.current().clone();
            let carry = resident.carried().cloned();
            let result = section
                .respond_locally_realized(
                    &reference,
                    &mut resident,
                    &law,
                    LocalResponseAuditRequest::NotRequested,
                    true,
                    &mut HostLocalResponseArithmetic,
                )
                .unwrap();
            let old = reference
                .respond_locally_consolidating(
                    &mut manual,
                    ms,
                    &law,
                    LocalResponseAuditRequest::NotRequested,
                )
                .unwrap();
            assert_eq!(result.response, old.response);
            assert!(section.progress().learned);
            assert_eq!(section.progress().actual_entered, 4);
            assert_eq!(resident.constitution(), manual.constitution());
            assert_eq!(resident.current(), &current);
            assert_eq!(resident.carried(), carry.as_ref());
            assert_eq!(resident.moment(&moment), Some(&source));
            assert_eq!(resident.current(), manual.current());
            assert_eq!(resident.carried(), manual.carried());
            assert_eq!(resident.moment(&moment), manual.moment(&manual_moment));
        }
    }
}

struct RefuseArithmetic;
impl LocalResponseArithmetic for RefuseArithmetic {
    fn gram(&mut self, _: &[Vec<Rat>], _: &[Vec<Rat>]) -> Result<Rat, HnnError> {
        Err(HnnError::Unadmitted {
            reason: "matched arithmetic refusal",
        })
    }
}

#[test]
fn target_cannot_precede_release_and_publication_refusal_keeps_actual_ingress_and_issued_comparison()
 {
    let (field, reference, mut resident, entrance, moment, phases) = setup();
    let mut foreign = resident.fork_unstaged().unwrap();
    let mut section = reference
        .situated_section(&mut resident, &moment, &phases)
        .unwrap();
    let actual = packet(&field, &entrance, &[0, 1, 1, 0]);
    let before = format!("{resident:?}");
    assert!(section.receive(&reference, &mut resident, &actual).is_err());
    assert_eq!(format!("{resident:?}"), before);
    assert!(
        section
            .release(&reference, &mut foreign, &entrance)
            .is_err()
    );
    section
        .release(&reference, &mut resident, &entrance)
        .unwrap();
    section
        .receive_and_compare(&reference, &mut resident, &actual)
        .unwrap();
    let before = format!("{resident:?}");
    let law = LocalResponseLaw::new(integer(1), integer(1)).unwrap();
    assert!(
        section
            .respond_locally_realized(
                &reference,
                &mut resident,
                &law,
                LocalResponseAuditRequest::NotRequested,
                true,
                &mut RefuseArithmetic
            )
            .is_err()
    );
    assert_eq!(format!("{resident:?}"), before);
    assert_eq!(section.progress().actual_entered, 4);
    assert!(!section.progress().learned);
    // Correct the arithmetic owner, consuming the SAME comparison; no teacher replay.
    section
        .respond_locally_realized(
            &reference,
            &mut resident,
            &law,
            LocalResponseAuditRequest::NotRequested,
            true,
            &mut HostLocalResponseArithmetic,
        )
        .unwrap();
    assert!(section.progress().learned);
    let once = format!("{resident:?}");
    assert!(section.receive(&reference, &mut resident, &actual).is_err());
    assert!(
        section
            .respond_locally_realized(
                &reference,
                &mut resident,
                &law,
                LocalResponseAuditRequest::NotRequested,
                true,
                &mut HostLocalResponseArithmetic
            )
            .is_err()
    );
    assert_eq!(format!("{resident:?}"), once);
}

#[test]
fn matched_actual_alternatives_share_the_blind_release_then_change_the_later_native_response() {
    let (field, reference, mut left, entrance, lm, phases) = setup();
    let mut right = left.fork_unstaged().unwrap();
    let rm = right.reissued(lm).unwrap();
    let law = LocalResponseLaw::new(integer(1), integer(1)).unwrap();
    let mut ls = reference.situated_section(&mut left, &lm, &phases).unwrap();
    let mut rs = reference
        .situated_section(&mut right, &rm, &phases)
        .unwrap();
    let blind = ls
        .release(&reference, &mut left, &entrance)
        .unwrap()
        .clone();
    assert_eq!(
        rs.release(&reference, &mut right, &entrance).unwrap(),
        &blind
    );
    assert!(
        blind.emitted().is_none(),
        "uniform untrained receiver holds its plural family"
    );
    // Matched real boundary alternatives, neither available to the blind read.
    let la = packet(&field, &entrance, &[0, 0, 1, 1]);
    let ra = packet(&field, &entrance, &[0, 1, 1, 0]);
    ls.receive_and_compare(&reference, &mut left, &la).unwrap();
    rs.receive_and_compare(&reference, &mut right, &ra).unwrap();
    ls.respond_locally_realized(
        &reference,
        &mut left,
        &law,
        LocalResponseAuditRequest::NotRequested,
        true,
        &mut HostLocalResponseArithmetic,
    )
    .unwrap();
    rs.respond_locally_realized(
        &reference,
        &mut right,
        &law,
        LocalResponseAuditRequest::NotRequested,
        true,
        &mut HostLocalResponseArithmetic,
    )
    .unwrap();
    assert!(ls.progress().learned && rs.progress().learned);
    assert_eq!(left.current(), right.current());
    assert_ne!(left.constitution(), right.constitution());
    let mut later_left = reference.situated_section(&mut left, &lm, &phases).unwrap();
    let mut later_right = reference
        .situated_section(&mut right, &rm, &phases)
        .unwrap();
    assert_ne!(
        later_left
            .decide(&reference, &left, &entrance)
            .unwrap()
            .responses(),
        later_right
            .decide(&reference, &right, &entrance)
            .unwrap()
            .responses()
    );
}

#[test]
fn capture_and_continuation_ack_failures_retry_the_same_publication_without_teacher_replay() {
    let (field, reference, mut resident, entrance, moment, phases) = setup();
    let opening = Constitution::initial(&field, 1 << 40).unwrap();
    let mut section = reference
        .situated_section(&mut resident, &moment, &phases)
        .unwrap();
    section
        .release(&reference, &mut resident, &entrance)
        .unwrap();
    let actual = packet(&field, &entrance, &[0, 1, 1, 0]);
    section
        .receive_and_compare(&reference, &mut resident, &actual)
        .unwrap();
    let old_commit = resident.constitution().commit();
    let source = resident.moment(&moment).unwrap().clone();
    let law = LocalResponseLaw::new(integer(1), integer(1)).unwrap();
    let context = holonics::hnn::reference::CaptureContext::declare(
        "situated-test-current".into(),
        b"ingress=1 learned=1".to_vec(),
    )
    .unwrap();
    let awaiting = section
        .respond_locally_capturable(
            &reference,
            resident,
            0,
            context,
            &law,
            LocalResponseAuditRequest::NotRequested,
            true,
            &mut HostLocalResponseArithmetic,
        )
        .unwrap();
    assert_eq!(awaiting.commit(), old_commit + 1);
    assert!(!section.progress().learned);
    let failed = awaiting
        .try_capture(|_| Err("matched capture refusal"))
        .unwrap_err();
    let awaiting = failed.retry();
    assert_eq!(awaiting.commit(), old_commit + 1);
    let image = awaiting.image().unwrap();
    let captured = awaiting.try_capture(|_| Ok::<(), &str>(())).unwrap();
    let failed = captured
        .acknowledge(|_| Err("matched continuation ACK refusal"))
        .unwrap_err();
    assert!(!section.progress().learned);
    let (mut resident, _, ack) = failed.retry().acknowledge(|_| Ok::<(), &str>(())).unwrap();
    section.acknowledge_capture(&ack).unwrap();
    assert!(section.progress().learned);
    assert_eq!(resident.constitution().commit(), old_commit + 1);
    assert_eq!(resident.moment(&moment), Some(&source));
    assert!(section.acknowledge_capture(&ack).is_err());
    // A saved complete current admits a new issuer, never this future token.
    let mut stale = reference
        .situated_section(&mut resident, &moment, &phases)
        .unwrap();
    let restored: holonics::hnn::reference::PublicationImage = image.to_string().parse().unwrap();
    let cold = restored
        .restore(&reference, &field, &Current::at_rest(&field), opening)
        .unwrap();
    assert!(stale.decide(&reference, &cold, &entrance).is_err());
}
