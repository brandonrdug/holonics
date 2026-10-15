use super::*;
use crate::hnn::constitution::response::realization::HostLocalResponseArithmetic;
use crate::hnn::tests::{learning::chain, support::encoded};

fn context() -> CaptureContext {
    CaptureContext::declare(
        "capture-control-1".into(),
        b"ingress=3 learned=1 output=whole\0\xff".to_vec(),
    )
    .unwrap()
}
fn seeded() -> (Reference, Resident, MomentId, ReceivingPhases) {
    let field = chain();
    let reference = Reference::new(16, 1 << 40);
    let mut resident = reference.mount(&field, &Current::at_rest(&field)).unwrap();
    let (moment, _) = reference
        .ingest(&mut resident, None, &encoded(&field, &[0, 2, 0]))
        .unwrap();
    let phases = ReceivingPhases::declare(
        &field,
        resident.constitution(),
        resident.current(),
        &field.receivers()[0],
    )
    .unwrap();
    (reference, resident, moment, phases)
}
fn staged() -> (Reference, Resident, MomentId, ReceivingPhases, StagedId) {
    let (reference, mut resident, moment, phases) = seeded();
    let field = resident.field.clone();
    let (pending, _) = reference.refine(&mut resident, &moment, &phases).unwrap();
    let (staged, _) = reference
        .compare(&mut resident, pending, &encoded(&field, &[2, 3]))
        .unwrap();
    (reference, resident, moment, phases, staged)
}
fn law() -> LocalResponseLaw {
    LocalResponseLaw::new(Rat::one(), Rat::one()).unwrap()
}

#[test]
fn capture_and_ack_failures_retain_the_same_once_published_current() {
    let (reference, resident, old_moment, phases, staged) = staged();
    let field = resident.field.clone();
    let before = resident.constitution.commit();
    let opening = Constitution::initial(&field, 1 << 40).unwrap();
    let awaiting = reference
        .respond_locally_capturable_realized(
            resident,
            staged,
            field.sources()[0],
            context(),
            &law(),
            LocalResponseAuditRequest::NotRequested,
            false,
            &mut HostLocalResponseArithmetic,
        )
        .unwrap();
    assert_eq!(awaiting.commit(), before + 1);
    let image = awaiting.image().unwrap();
    assert_eq!(image.stage(), PublicationStage::Learned);
    let failed = awaiting.try_capture(|_| Err("disk refusal")).unwrap_err();
    assert!(matches!(
        failed.error(),
        CaptureError::Persistence("disk refusal")
    ));
    let awaiting = failed.retry();
    assert_eq!(awaiting.image().unwrap(), image);
    let captured = awaiting
        .try_capture(|candidate| {
            assert_eq!(candidate, &image);
            Ok::<_, ()>(())
        })
        .unwrap();
    let failed = captured
        .acknowledge(|_| Err("stale device generation"))
        .unwrap_err();
    assert_eq!(failed.error(), &"stale device generation");
    let (mut resident, _, ack) = failed
        .retry()
        .acknowledge(|candidate| {
            assert_eq!(candidate, &image);
            Ok::<_, ()>(())
        })
        .unwrap();
    assert_eq!(ack.staged(), staged);
    assert_eq!(ack.commit(), before + 1);
    assert_eq!(resident.constitution.commit(), before + 1);
    let text = image.to_string();
    let parsed: PublicationImage = text.parse().unwrap();
    assert_eq!(parsed, image);
    assert!(
        format!("{text}trailing")
            .parse::<PublicationImage>()
            .is_err()
    );
    assert!(
        text.replace("stage learned", "stage made-up")
            .parse::<PublicationImage>()
            .is_err()
    );
    let mut cold = image
        .restore(&reference, &field, &Current::at_rest(&field), opening)
        .unwrap();
    assert_eq!(cold.constitution, resident.constitution);
    assert_eq!(cold.current, resident.current);
    assert_eq!(cold.carried, resident.carried);
    assert_eq!(cold.address, resident.address);
    assert!(reference.refine(&mut cold, &old_moment, &phases).is_err());
    assert!(cold.reissued(old_moment).is_err());
    let cold_moment = *cold.moments.keys().next().unwrap();
    let (warm, _) = reference
        .refine(&mut resident, &old_moment, &phases)
        .unwrap();
    let (restored, _) = reference.refine(&mut cold, &cold_moment, &phases).unwrap();
    assert_eq!(
        resident.pending[&warm].emitted,
        cold.pending[&restored].emitted
    );
}

#[test]
fn ingress_capture_has_its_own_ack_and_does_not_publish_learning() {
    let field = chain();
    let reference = Reference::new(16, 1 << 40);
    let resident = reference.mount(&field, &Current::at_rest(&field)).unwrap();
    let commit = resident.constitution.commit();
    let awaiting = reference
        .ingest_capturable(
            resident,
            None,
            &encoded(&field, &[0, 2, 0]),
            field.sources()[0],
            context(),
        )
        .unwrap();
    let image = awaiting.image().unwrap();
    assert_eq!(image.stage(), PublicationStage::Ingress);
    assert_eq!(image.commit(), commit);
    let failed = awaiting
        .try_capture(|_| Err("capture refused"))
        .unwrap_err();
    let captured = failed
        .retry()
        .try_capture(|candidate| {
            assert_eq!(candidate, &image);
            Ok::<_, ()>(())
        })
        .unwrap();
    let (resident, returned, ack) = captured.acknowledge(|_| Ok::<_, ()>(())).unwrap();
    assert_eq!(ack.commit(), commit);
    assert_eq!(returned.forward.cells, 3);
    assert!(resident.moments.contains_key(&ack.moment()));
    let cold = image
        .restore(
            &reference,
            &field,
            &Current::at_rest(&field),
            Constitution::initial(&field, 1 << 40).unwrap(),
        )
        .unwrap();
    assert_eq!(cold.current, resident.current);
    assert_eq!(cold.constitution, resident.constitution);
}

#[test]
fn pending_current_roundtrips_and_compares_with_fresh_authority() {
    let (reference, mut resident, moment, phases) = seeded();
    let field = resident.field.clone();
    let (pending, _) = reference.refine(&mut resident, &moment, &phases).unwrap();
    let saved = reference
        .continuing_construction(&resident, field.sources()[0])
        .unwrap();
    let text = saved.to_text();
    let saved = ContinuingConstruction::from_text(&text).unwrap();
    let mut cold = reference
        .mount_construction(
            &field,
            &Current::at_rest(&field),
            Constitution::initial(&field, 1 << 40).unwrap(),
            &saved,
        )
        .unwrap();
    assert!(
        reference
            .compare(&mut cold, pending, &encoded(&field, &[2, 3]))
            .is_err()
    );
    let fresh = *cold.pending.keys().next().unwrap();
    let (_, a) = reference
        .compare(&mut resident, pending, &encoded(&field, &[2, 3]))
        .unwrap();
    let (_, b) = reference
        .compare(&mut cold, fresh, &encoded(&field, &[2, 3]))
        .unwrap();
    assert_eq!(a.deposit.linear(), b.deposit.linear());
    assert_eq!(a.deposit.factors(), b.deposit.factors());
    assert_eq!(a.forward, b.forward);
    assert_eq!(cold.current, resident.current);
}

#[test]
fn staged_capture_rederives_its_native_comparison_and_keeps_one_material_publication() {
    let (reference, mut resident, _, _, staged) = staged();
    let field = resident.field.clone();
    let saved = reference
        .continuing_construction(&resident, field.sources()[0])
        .unwrap();
    let mut cold = reference
        .mount_construction(
            &field,
            &Current::at_rest(&field),
            Constitution::initial(&field, 1 << 40).unwrap(),
            &saved,
        )
        .unwrap();
    assert!(
        reference
            .respond_locally(
                &mut cold,
                staged,
                &law(),
                LocalResponseAuditRequest::NotRequested
            )
            .is_err()
    );
    let fresh = *cold.staged.keys().next().unwrap();
    assert_ne!(fresh, staged);
    let a = reference
        .respond_locally(
            &mut resident,
            staged,
            &law(),
            LocalResponseAuditRequest::NotRequested,
        )
        .unwrap();
    let b = reference
        .respond_locally(
            &mut cold,
            fresh,
            &law(),
            LocalResponseAuditRequest::NotRequested,
        )
        .unwrap();
    assert_eq!(a.response, b.response);
    assert_eq!(cold.constitution, resident.constitution);
    assert_eq!(cold.carried, resident.carried);
    assert_eq!(cold.current, resident.current);
    assert_eq!(cold.address, resident.address);
}

#[test]
fn common_published_translation_chart_and_multiple_moments_are_not_dropped() {
    let (reference, mut resident, moment, phases) = seeded();
    let field = resident.field.clone();
    let empty = encoded(&field, &[]);
    reference.refine(&mut resident, &moment, &phases).unwrap();
    let carry = resident.carried.clone().unwrap();
    let commit = resident.constitution.commit();
    resident
        .publish_reception(
            None,
            crate::holon::HolonState::at(carry, commit),
            None,
            None,
            &empty,
        )
        .unwrap();
    reference.ingest(&mut resident, None, &empty).unwrap();
    assert_eq!(resident.moments.len(), 2);
    let saved = reference
        .continuing_construction(&resident, field.sources()[0])
        .unwrap();
    let cold = reference
        .mount_construction(
            &field,
            &Current::at_rest(&field),
            Constitution::initial(&field, 1 << 40).unwrap(),
            &saved,
        )
        .unwrap();
    assert_eq!(cold.receiving_chart, resident.receiving_chart);
    assert_eq!(cold.current, resident.current);
    assert_eq!(
        cold.moments.values().collect::<Vec<_>>(),
        resident.moments.values().collect::<Vec<_>>()
    );
    assert_eq!(cold.carried, resident.carried);
}
