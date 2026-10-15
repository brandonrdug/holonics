use super::*;
use crate::hnn::constitution::response::LocalResponseLaw;
use crate::hnn::tests::{learning::chain, support::encoded};
use crate::ratio::integer;

#[test]
fn actual_native_declaration_feeds_its_bound_to_the_kept_station_reader_and_later_return() {
    let field = chain();
    let reference = Reference::new(16, 1 << 40);
    let mut resident = reference.mount(&field, &Current::at_rest(&field)).unwrap();
    let input = encoded(&field, &[0, 1]);
    let moment = reference.ingest(&mut resident, None, &input).unwrap().0;
    let phases = ReceivingPhases::declare(
        &field,
        resident.constitution(),
        resident.current(),
        &field.receivers()[0],
    )
    .unwrap();
    let target = encoded(&field, &[1, 0]);
    let law = LocalResponseLaw::new(integer(1), integer(1)).unwrap();
    let p = reference.refine(&mut resident, &moment, &phases).unwrap().0;
    let staged = reference.compare(&mut resident, p, &target).unwrap().0;
    reference
        .respond_locally(
            &mut resident,
            staged,
            &law,
            LocalResponseAuditRequest::NotRequested,
        )
        .unwrap();
    let point = (
        resident.current.clone(),
        resident.carried.clone(),
        resident.address.clone(),
        resident.moments.clone(),
    );
    let declaration = reference
        .declare_receiving_map_release(&mut resident, phases.ring())
        .unwrap();
    assert_eq!(
        (
            resident.current.clone(),
            resident.carried.clone(),
            resident.address.clone(),
            resident.moments.clone()
        ),
        point
    );
    assert_eq!(declaration.commit, declaration.before_commit + 1);
    let original = resident.constitution.clone();
    let saved = resident.continuing_state(field.sources()[0]).unwrap();
    let cold = reference
        .mount_continued(
            &field,
            &Current::at_rest(&field),
            Constitution::initial(&field, resident.constitution.budget()).unwrap(),
            &saved,
        )
        .unwrap();
    assert_eq!(cold.constitution, original);
    let state = resident
        .constitution
        .receiving_law(phases.ring())
        .unwrap()
        .receiving_release()
        .unwrap();
    let needle = format!(
        "receiving-release {} {} ",
        state.origin_clock(),
        state.clock()
    );
    let malformed = saved.to_text().replacen(
        &needle,
        &format!(
            "receiving-release {} {} ",
            state.origin_clock(),
            state.clock() + 1
        ),
        1,
    );
    assert_ne!(
        malformed,
        saved.to_text(),
        "the malformed-clock control changes its actual saved native declaration"
    );
    // Raw damage first refuses at the complete state's existing checksum.
    assert!(crate::hnn::constitution::ContinuingState::from_text(&malformed).is_err());
    // The native clock control uses that same owner's legitimate complete
    // stamp, so the next refusal exercises the native clock relation.
    let opening = Constitution::initial(&field, resident.constitution.budget()).unwrap();
    let malformed =
        crate::hnn::constitution::ContinuingState::stamped(&malformed, &opening).unwrap();
    let malformed = crate::hnn::constitution::ContinuingState::from_text(&malformed).unwrap();
    assert!(
        reference
            .mount_continued(
                &field,
                &Current::at_rest(&field),
                Constitution::initial(&field, resident.constitution.budget()).unwrap(),
                &malformed
            )
            .is_err()
    );
    let p = reference.refine(&mut resident, &moment, &phases).unwrap().0;
    let read = reference
        .conditional_receiving_read(&resident, p, &[])
        .unwrap();
    assert!(read.enclosure.is_some());
    let output = vec![0; phases.aperture()];
    let whole = reference
        .conditional_pending_read(&resident, p, &output)
        .unwrap();
    assert!(whole.readings.iter().all(|read| read.enclosure.is_some()));
    // Ordinary pending capture already promises a complete roundtrip with
    // fresh authority. Exercise that actual codec, not just cache eviction.
    let saved_pending = reference
        .continuing_construction(&resident, field.sources()[0])
        .unwrap();
    let saved_pending = ContinuingConstruction::from_text(&saved_pending.to_text()).unwrap();
    let mut cold_pending = reference
        .mount_construction(
            &field,
            &Current::at_rest(&field),
            Constitution::initial(&field, resident.constitution.budget()).unwrap(),
            &saved_pending,
        )
        .unwrap();
    assert_eq!(cold_pending.constitution, resident.constitution);
    assert_eq!(cold_pending.current, resident.current);
    assert_eq!(cold_pending.carried, resident.carried);
    assert!(
        reference
            .conditional_receiving_read(&cold_pending, p, &[])
            .is_err()
    );
    let fresh = *cold_pending.pending.keys().next().unwrap();
    assert_ne!(fresh, p);
    assert!(cold_pending.pending[&fresh].kept.is_none());
    assert_eq!(
        reference
            .conditional_receiving_read(&cold_pending, fresh, &[])
            .unwrap(),
        read
    );
    assert_eq!(
        reference
            .conditional_pending_read(&cold_pending, fresh, &output)
            .unwrap(),
        whole
    );
    let (_, cold_comparison) = reference
        .compare(&mut cold_pending, fresh, &target)
        .unwrap();
    let cloned = resident.pending.get(&p).unwrap().clone();
    assert!(cloned.kept.is_none());
    resident.pending.insert(p, cloned);
    // Separately check cache eviction on a warm pending with its original ID.
    assert_eq!(
        reference
            .conditional_receiving_read(&resident, p, &[])
            .unwrap(),
        read
    );
    assert_eq!(
        reference
            .conditional_pending_read(&resident, p, &output)
            .unwrap(),
        whole
    );
    let bounds = reference
        .receiving_map_enclosures(&resident, &p)
        .unwrap()
        .unwrap();
    assert_eq!(bounds.len(), phases.aperture());
    assert!(bounds.iter().all(|b| {
        b.release().clock()
            == resident
                .constitution
                .clock(Locus::ReceivingMap(phases.ring()))
    }));
    let (staged, warm_comparison) = reference.compare(&mut resident, p, &target).unwrap();
    assert_eq!(
        cold_comparison.deposit.linear(),
        warm_comparison.deposit.linear()
    );
    assert_eq!(
        cold_comparison.deposit.factors(),
        warm_comparison.deposit.factors()
    );
    assert_eq!(cold_comparison.forward, warm_comparison.forward);
    reference
        .respond_locally(
            &mut resident,
            staged,
            &law,
            LocalResponseAuditRequest::NotRequested,
        )
        .unwrap();
    assert!(
        resident
            .constitution
            .receiving_map_release(phases.ring())
            .unwrap()
            .is_some()
    );
}

#[test]
fn outstanding_pending_and_reinstallation_refuse_before_any_native_write() {
    let field = chain();
    let reference = Reference::new(16, 1 << 40);
    let mut resident = reference.mount(&field, &Current::at_rest(&field)).unwrap();
    let moment = reference
        .ingest(&mut resident, None, &encoded(&field, &[0, 1]))
        .unwrap()
        .0;
    let phases = ReceivingPhases::declare(
        &field,
        resident.constitution(),
        resident.current(),
        &field.receivers()[0],
    )
    .unwrap();
    let p = reference.refine(&mut resident, &moment, &phases).unwrap().0;
    let before = format!("{resident:?}");
    assert!(
        reference
            .declare_receiving_map_release(&mut resident, phases.ring())
            .is_err()
    );
    assert_eq!(format!("{resident:?}"), before);
    reference
        .discard(&mut resident, Handle::Pending(p))
        .unwrap();
    reference
        .declare_receiving_map_release(&mut resident, phases.ring())
        .unwrap();
    let before = format!("{resident:?}");
    assert!(
        reference
            .declare_receiving_map_release(&mut resident, phases.ring())
            .is_err()
    );
    assert_eq!(format!("{resident:?}"), before);
}
