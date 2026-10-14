use super::*;
use crate::compression::landmark::context::{BaseMeasure, StopPrior};
use crate::geometry::{RatVec3, screw::ScrewGenerator};
use crate::hnn::constitution::ContinuingState;
use crate::hnn::field::{CribDeclaration, FieldDeclaration, ReceiverDeclaration, RingDeclaration};
use crate::holarchy::terrain::{CyclicLaw, KnownTruth};
use crate::ratio::{integer, rat};

// Two native source rings and two actual receiving ports. Their independent
// physical laws are retained when the quiet receiver hears only the first.
// This is a boundary-representation control, not an authored task predictor.
fn fixture() -> (Field, Constitution, Reference, Resident, MomentId) {
    let ring = || RingDeclaration {
        period: 2,
        screw: ScrewGenerator::new(RatVec3::from_i64(0, 0, 1), RatVec3::zero()),
        placements: (0..2)
            .map(|node| FieldDeclaration::quarter_turn(node, 2))
            .collect(),
        lock: vec![0],
        reflector: vec![0, 1],
        admittance: integer(2),
        initial: 0,
    };
    let declaration = FieldDeclaration {
        rings: vec![ring(), ring()],
        contacts: Vec::new(),
        loops: Vec::new(),
        sources: vec![0, 1],
        offsets: vec![1],
        alphabet: 2,
        step: integer(1),
        exponent_grain: 1,
        receivers: (0..2)
            .map(|ring| ReceiverDeclaration {
                ring,
                aperture: 1,
                tolerance: rat(1, 16),
                depth: 2,
                prior: StopPrior::half(),
                mass: 1,
                base: BaseMeasure::Even,
                receiving_prior: 0,
            })
            .collect(),
        crib: CribDeclaration {
            window: 16,
            offset: 1,
        },
        population: 1 << 16,
        lattice: Default::default(),
    }
    .by_lattice_rule();
    let field = Field::declare(declaration).unwrap();
    assert!(
        field.word_lattice().is_some(),
        "the consumer uses a declared production lattice"
    );
    let mut opening = Constitution::initial(&field, u64::MAX).unwrap();
    for ring in 0..2 {
        let n = field.ring(ring).width();
        let zero = ExactRatMatrix::zero(n, n).unwrap();
        // H H^T = 2 I, hence the passive Cayley image is zero on
        // ring 1; ring 0 is the identity. Both solves are exact dyadic
        // points of the ordinary declared Word chart, with no test override.
        let passive = if ring == 0 {
            zero.clone()
        } else {
            ExactRatMatrix::shaped(
                n,
                n,
                (0..n)
                    .map(|i| {
                        (0..n)
                            .map(|j| {
                                if i / 2 != j / 2 {
                                    Rat::zero()
                                } else if i % 2 == 1 && j % 2 == 1 {
                                    -Rat::one()
                                } else {
                                    Rat::one()
                                }
                            })
                            .collect()
                    })
                    .collect(),
            )
            .unwrap()
        };
        opening = opening
            .with_element(
                ring,
                passive,
                zero,
                vec![(vec![Rat::zero(); n], vec![Rat::zero(); n]); n],
            )
            .unwrap();
    }
    let reference = Reference::new(16, u64::MAX).with_boundary_memory();
    let mut resident = reference
        .mount_with(&field, &Current::at_rest(&field), opening.clone())
        .unwrap();
    let truth = KnownTruth::cyclic(CyclicLaw::Line, 1, 0, 1, field.population() as usize).unwrap();
    let encoded = Encoded::identity(&truth, &field).unwrap().remove(0);
    let (moment, _) = reference
        .ingest(&mut resident, None, &encoded.part(0..1).unwrap())
        .unwrap();
    let phases = resident.admitted[0].clone();
    let (pending, _) = reference.refine(&mut resident, &moment, &phases).unwrap();
    reference
        .discard(&mut resident, Handle::Pending(pending))
        .unwrap();
    assert!(
        resident.carried.as_ref().unwrap().change.storage[1]
            .iter()
            .any(|x| !x.is_zero()),
        "the unopened interior is actually nonzero, supplied by the same actual source intake"
    );
    let (_, arrival) = reference
        .ingest(
            &mut resident,
            Some(&moment),
            &encoded.part(1..encoded.len()).unwrap(),
        )
        .unwrap();
    assert!(arrival.forward.carry_out);
    (field, opening, reference, resident, moment)
}

#[test]
fn actual_aeon_fold_cold_quiet_span_and_single_new_arrival_match_native_word() {
    let started = Instant::now();
    let (field, opening, reference, mut folded, moment) = fixture();
    let family = vec![folded.admitted[0].clone()];
    let close = reference.close_aeon(&mut folded, &family).unwrap();
    assert!(
        close
            .forward
            .present()
            .unwrap()
            .collapse
            .released
            .is_empty()
    );
    assert!(folded.has_boundary_memory());
    let memory = folded.folded.as_ref().unwrap();
    assert!(memory.point.latent_at_origin().iter().any(|x| !x.is_zero()));
    assert!(memory.law.restriction().target_extent() < memory.law.restriction().source_extent());
    let origin = memory.law.reopen(&memory.point).unwrap().0;
    let source_lift = folded.current.clone();
    let original_count = folded.moments[&moment].cells();
    let mut fine = folded.fork().unwrap();
    let fine_moment = fine.reissued(moment).unwrap();
    reference.reopen_boundary_current(&mut fine).unwrap();
    eprintln!(
        "fold-unit construction elapsed_ns={} native_basis_ticks={} state_bits={}",
        started.elapsed().as_nanos(),
        origin.len(),
        folded.state_bits()
    );
    for ticks in [1, 2, 5] {
        let span = Instant::now();
        let before_native = crate::hnn::word::work::read();
        let whole = reference
            .advance_boundary_current(&mut fine, ticks)
            .unwrap();
        let native_work = crate::hnn::word::work::read().since(before_native).unwrap();
        assert_eq!(native_work.full_ticks, ticks);
        let fine_ns = span.elapsed().as_nanos();
        let span = Instant::now();
        let before_boundary = crate::hnn::word::work::read();
        let boundary = reference
            .advance_boundary_current(&mut folded, ticks)
            .unwrap();
        let folded_work = crate::hnn::word::work::read()
            .since(before_boundary)
            .unwrap();
        assert_eq!(
            folded_work.full_ticks, 0,
            "the folded branch must not hide full native ticks in validation"
        );
        let folded_ns = span.elapsed().as_nanos();
        assert_eq!(boundary.faces, whole.faces);
        assert_eq!(boundary.physical_ticks, whole.physical_ticks);
        assert_eq!(boundary.source_lift, whole.source_lift);
        assert_eq!(boundary.native_ticks, 0);
        assert_eq!(whole.native_ticks, ticks);
        assert_eq!(folded.current, source_lift);
        assert_eq!(folded.moments[&moment].cells(), original_count);
        let saved = folded.continuing_state(0).unwrap();
        let save = Instant::now();
        let text = saved.to_text();
        let restored = ContinuingState::from_text(&text).unwrap();
        let save_ns = save.elapsed().as_nanos();
        let cold = Instant::now();
        let resumed = reference
            .mount_continued(
                &field,
                &Current::at_rest(&field),
                opening.clone(),
                &restored,
            )
            .unwrap();
        let cold_ns = cold.elapsed().as_nanos();
        assert_eq!(resumed.continuing_state(0).unwrap(), saved);
        assert_eq!(
            resumed.folded.as_ref().unwrap().carry(&resumed).unwrap().0,
            *fine.carried.as_ref().unwrap()
        );
        eprintln!(
            "fold-unit quiet ticks={ticks} native_ns={fine_ns} folded_ns={folded_ns} save_ns={save_ns} cold_ns={cold_ns} saved_bytes={} native_bits={} folded_bits={} work={:?}",
            text.len(),
            fine.state_bits(),
            folded.state_bits(),
            boundary.work
        );
        eprintln!("fold-unit owners ticks={ticks} native={native_work:?} folded={folded_work:?}");
    }
    let current = folded
        .folded
        .as_ref()
        .unwrap()
        .law
        .reopen(&folded.folded.as_ref().unwrap().point)
        .unwrap()
        .0;
    assert_ne!(
        origin, current,
        "reopening an unevolved residual would fail this actual native passage"
    );
    // Actual intake, not a replayed teacher. It advances the source clock once
    // and atomically reopens the physical current at the same physical clock.
    let truth = KnownTruth::cyclic(CyclicLaw::Line, 2, 17, 1, 1).unwrap();
    let next = Encoded::identity(&truth, &field).unwrap().remove(0);
    let saved = folded.continuing_state(0).unwrap();
    let mut cold = reference
        .mount_continued(&field, &Current::at_rest(&field), opening, &saved)
        .unwrap();
    let cold_moment = cold.moments().next().unwrap();
    let ingest = Instant::now();
    let (_, a) = reference.ingest(&mut folded, Some(&moment), &next).unwrap();
    let reopen_ns = ingest.elapsed().as_nanos();
    let (_, b) = reference
        .ingest(&mut fine, Some(&fine_moment), &next)
        .unwrap();
    let (_, c) = reference
        .ingest(&mut cold, Some(&cold_moment), &next)
        .unwrap();
    assert_eq!(a.forward, b.forward);
    assert_eq!(a.order, b.order);
    assert_eq!(a.receipt.detail, b.receipt.detail);
    assert_eq!(a, c);
    assert!(!folded.has_boundary_memory());
    assert_eq!(folded.carried, fine.carried);
    assert_eq!(cold.carried, fine.carried);
    assert_eq!(folded.current, fine.current);
    assert_eq!(folded.address, fine.address);
    assert_eq!(folded.moments[&moment], fine.moments[&fine_moment]);
    assert_eq!(folded.moments[&moment].cells(), original_count + 1);
    eprintln!(
        "fold-unit actual-arrival reopen_and_ingest_ns={reopen_ns} total_ns={}",
        started.elapsed().as_nanos()
    );
}

#[test]
fn same_commit_material_substitution_refuses_before_any_tick_or_publication() {
    let (field, _, reference, mut resident, _) = fixture();
    let family = vec![resident.admitted[0].clone()];
    reference.close_aeon(&mut resident, &family).unwrap();
    let held = resident.folded.clone();
    let n = field.ring(0).width();
    let commit = resident.constitution.commit();
    resident.constitution = resident
        .constitution
        .clone()
        .with_element(
            0,
            ExactRatMatrix::identity(n).unwrap(),
            ExactRatMatrix::zero(n, n).unwrap(),
            vec![(vec![Rat::zero(); n], vec![Rat::zero(); n]); n],
        )
        .unwrap();
    assert_eq!(
        resident.constitution.commit(),
        commit,
        "a matching commit number alone is no native material certificate"
    );
    let before = crate::hnn::word::work::read();
    assert!(
        reference
            .advance_boundary_current(&mut resident, 1)
            .is_err()
    );
    assert_eq!(
        crate::hnn::word::work::read()
            .since(before)
            .unwrap()
            .full_ticks,
        0
    );
    assert_eq!(resident.folded, held);
    assert!(resident.carried.is_none());
}

#[test]
fn refused_close_and_malformed_cold_publish_no_partial_boundary_state() {
    let (field, opening, reference, mut resident, _) = fixture();
    let before = resident.continuing_state(0).unwrap();
    assert!(reference.close_aeon(&mut resident, &[]).is_err());
    assert_eq!(resident.continuing_state(0).unwrap(), before);
    let family = vec![resident.admitted[0].clone()];
    reference.close_aeon(&mut resident, &family).unwrap();
    let saved = resident.continuing_state(0).unwrap();
    let text = saved.passage().unwrap();
    for (old, new) in [
        ("boundary-ports 0", "boundary-ports 1"),
        ("boundary-widths 4 4", "boundary-widths 4 5"),
        ("boundary-commit 0", "boundary-commit 1"),
    ] {
        assert!(text.contains(old));
        // Recompute the ordinary outer checksum: this tests semantic admission,
        // beyond the envelope's damage check.
        let damaged = saved.clone().with_passage(Some(text.replace(old, new)));
        assert!(
            reference
                .mount_continued(&field, &Current::at_rest(&field), opening.clone(), &damaged)
                .is_err()
        );
    }
    assert_eq!(resident.continuing_state(0).unwrap(), saved);
}

#[test]
fn unsupported_future_refuses_until_contemporary_reopen() {
    let (_, _, reference, mut resident, moment) = fixture();
    let family = vec![resident.admitted[0].clone()];
    reference.close_aeon(&mut resident, &family).unwrap();
    let before = resident.continuing_state(0).unwrap();
    assert!(
        reference
            .refine(&mut resident, &moment, &family[0])
            .is_err()
    );
    assert_eq!(resident.continuing_state(0).unwrap(), before);
    let other = resident.fork().unwrap();
    let foreign = other.reissued(moment).unwrap();
    let arrival = crate::hnn::tests::support::encoded(&resident.field, &[1]);
    assert!(
        reference
            .ingest(&mut resident, Some(&foreign), &arrival)
            .is_err()
    );
    assert_eq!(
        resident.continuing_state(0).unwrap(),
        before,
        "a refused actual source handle publishes neither reopen nor intake"
    );
    reference.reopen_boundary_current(&mut resident).unwrap();
    assert!(reference.refine(&mut resident, &moment, &family[0]).is_ok());
}
