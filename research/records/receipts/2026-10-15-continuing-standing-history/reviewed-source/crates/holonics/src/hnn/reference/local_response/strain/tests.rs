use super::*;
use crate::hnn::constitution::response::realization::HostLocalResponseArithmetic;
use crate::hnn::constitution::{ContinuingState, response::LocalResponseLaw};
use crate::hnn::field::ConstitutionRead;
use crate::hnn::tests::{
    learning::{chain, generic},
    support::encoded,
};
use crate::ratio::{Rat, rat};

fn fixture(target: &[usize]) -> (Reference, Resident, MomentId, StagedId) {
    let field = chain();
    let founding = Constitution::initial(&field, 1 << 40).unwrap();
    let mut theta = generic(&field, 9);
    // A numerical chart fixture: useful nonzero native element/source/readout,
    // with the field's own canonical standing lobes, independent of the target.
    for g in 0..field.rings().len() {
        theta = theta
            .with_ports(g, Some(founding.standing(g).to_vec()), None, None)
            .unwrap();
    }
    let reference = Reference::new(32, 1 << 40);
    let mut resident = reference
        .mount_with(&field, &Current::at_rest(&field), theta)
        .unwrap();
    let moment = reference
        .ingest(&mut resident, None, &encoded(&field, &[0, 2, 0]))
        .unwrap()
        .0;
    let phases = ReceivingPhases::declare(
        &field,
        resident.constitution(),
        resident.current(),
        &field.receivers()[0],
    )
    .unwrap();
    // Match the existing native held-momentum control: the first physical
    // carried passage opens from rest. Continue it once before this comparison;
    // no target/teacher has entered and no material has been deposited.
    let opening = reference.refine(&mut resident, &moment, &phases).unwrap().0;
    reference
        .discard(&mut resident, Handle::Pending(opening))
        .unwrap();
    let pending = reference.refine(&mut resident, &moment, &phases).unwrap().0;
    let staged = reference
        .compare(&mut resident, pending, &encoded(&field, target))
        .unwrap()
        .0;
    (reference, resident, moment, staged)
}

fn lock_fixture(target: &[usize]) -> (Reference, Resident, MomentId, StagedId) {
    use crate::compression::landmark::context::{BaseMeasure, StopPrior};
    use crate::geometry::{RatVec3, screw::ScrewGenerator};
    use crate::hnn::field::RingDeclaration;
    use crate::hnn::field::{CribDeclaration, FieldDeclaration, ReceiverDeclaration};
    let ring = RingDeclaration {
        period: 2,
        screw: ScrewGenerator::new(RatVec3::from_i64(0, 0, 1), RatVec3::zero()),
        placements: (0..2)
            .map(|node| FieldDeclaration::quarter_turn(node, 2))
            .collect(),
        lock: vec![0],
        reflector: vec![0, 1],
        admittance: rat(2, 1),
        initial: 0,
    };
    use crate::ratio::linear::ExactRatMatrix;
    let field = Field::declare(
        FieldDeclaration {
            rings: vec![ring],
            contacts: vec![],
            loops: vec![],
            sources: vec![0],
            offsets: vec![],
            alphabet: 2,
            step: rat(1, 1),
            exponent_grain: 1,
            receivers: vec![ReceiverDeclaration {
                ring: 0,
                aperture: 2,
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
    let n = field.ring(0).width();
    let mut u = vec![Rat::zero(); n];
    u[0] = Rat::one();
    let mut v = vec![Rat::zero(); n];
    v[1] = Rat::one();
    let mut slices = vec![(vec![Rat::zero(); n], vec![Rat::zero(); n]); n];
    slices[0] = (u, v);
    let source = ExactRatMatrix::new(vec![
        vec![rat(1, 1), rat(-1, 1)],
        vec![Rat::zero(); 2],
        vec![Rat::zero(); 2],
        vec![Rat::zero(); 2],
    ])
    .unwrap();
    let receiving = ExactRatMatrix::new(vec![
        vec![rat(0, 1), rat(1, 1), rat(0, 1), rat(0, 1)],
        vec![rat(0, 1), rat(-1, 1), rat(0, 1), rat(0, 1)],
        vec![Rat::zero(); n],
        vec![Rat::zero(); n],
    ])
    .unwrap();
    let theta = Constitution::initial(&field, 1 << 40)
        .unwrap()
        .with_element(
            0,
            ExactRatMatrix::zero(n, n).unwrap(),
            ExactRatMatrix::zero(n, n).unwrap(),
            slices,
        )
        .unwrap()
        .with_ports(0, None, Some(source), Some(receiving))
        .unwrap();
    let reference = Reference::new(32, 1 << 40);
    let mut resident = reference
        .mount_with(&field, &Current::at_rest(&field), theta)
        .unwrap();
    let moment = reference
        .ingest(&mut resident, None, &encoded(&field, &[0, 0, 0]))
        .unwrap()
        .0;
    let phases = ReceivingPhases::declare(
        &field,
        resident.constitution(),
        resident.current(),
        &field.receivers()[0],
    )
    .unwrap();
    let opening = reference.refine(&mut resident, &moment, &phases).unwrap().0;
    reference
        .discard(&mut resident, Handle::Pending(opening))
        .unwrap();
    let pending = reference.refine(&mut resident, &moment, &phases).unwrap().0;
    let staged = reference
        .compare(&mut resident, pending, &encoded(&field, target))
        .unwrap()
        .0;
    (reference, resident, moment, staged)
}

fn ordinary<'a>(
    resident: &'a mut Resident,
    staged: StagedId,
    law: &LocalResponseLaw,
) -> PreparedLocalResponsePublication<'a, ConstitutiveResponseReading> {
    PreparedLocalResponsePublication::prepare_with(
        resident,
        staged,
        |theta, deposit, retained, _issuer, held| {
            let (next, read) = theta.respond_locally_realized(
                deposit,
                retained,
                held,
                law,
                None,
                &mut HostLocalResponseArithmetic,
            )?;
            receiving_mesh_admission::admit(held.field(), theta, &next, deposit, retained, &read)?;
            Ok((next, read))
        },
    )
    .unwrap()
}

#[test]
fn actual_window_reports_first_clock_gamma_release_without_false_lock_grade() {
    let law = LocalResponseLaw::new(rat(1, 8), Rat::one()).unwrap();
    let mut admitted = 0;
    let mut later_changed = 0;
    let mut offered = 0;
    // Complete declared two-station target partition. Each arm receives its own
    // genuine actual comparison; no expected answer or candidate score is inserted.
    for a in 0..4 {
        for b in 0..4 {
            let (reference, mut live, moment, staged) = fixture(&[a, b]);
            let (_, mut withheld, withheld_moment, withheld_staged) = fixture(&[a, b]);
            let before = live.constitution.commit();
            let mut control = ordinary(&mut withheld, withheld_staged, &law);
            control.response.standing_proposal = None;
            let control = control.commit(LocalResponseAuditRequest::NotRequested);
            let out = reference
                .respond_locally(
                    &mut live,
                    staged,
                    &law,
                    LocalResponseAuditRequest::NotRequested,
                )
                .unwrap();
            for family in out
                .response
                .families
                .iter()
                .filter(|f| f.family == crate::hnn::constitution::Family::Standing)
            {
                println!(
                    "standing_drive target={a},{b} locus={:?} q={} requested={} applied={} requested_delta={:?} actual_delta={:?}",
                    family.locus,
                    family.quadrance,
                    family.requested_step,
                    family.applied_step,
                    family.requested_delta,
                    family.actual_delta
                );
            }
            for family in out
                .response
                .families
                .iter()
                .filter(|f| f.family == crate::hnn::constitution::Family::Standing)
            {
                let fine = live
                    .constitution
                    .lattice(family.locus)
                    .unwrap()
                    .finer(crate::hnn::constitution::gamma_length(1))
                    .unwrap()
                    .unit();
                assert!(
                    family
                        .requested_delta
                        .iter()
                        .all(|d| !d.is_zero() && d.abs() < &fine / rat(2, 1))
                );
                assert_eq!(family.applied_step, family.requested_step);
                assert!(family.actual_delta.iter().all(Rat::is_zero));
                assert_eq!(live.constitution.clock(family.locus), 1);
                assert!(
                    out.response
                        .carries
                        .iter()
                        .all(|(l, c, ..)| *l != family.locus
                            || *c != crate::hnn::constitution::Carrier::Standing)
                );
                for (i, d) in family.requested_delta.iter().enumerate() {
                    assert!(
                        out.response
                            .released
                            .iter()
                            .any(|(l, c, j, e)| *l == family.locus
                                && *c == crate::hnn::constitution::Carrier::Standing
                                && *j == i
                                && e == d)
                    );
                }
            }
            assert_eq!(live.constitution.commit(), before + 1);
            assert_eq!(live.current, withheld.current);
            assert_eq!(live.carried, withheld.carried);
            assert!(!live.staged.contains_key(&staged));
            if let Some(gate) = &out.response.standing {
                if !gate.crossings.is_empty() {
                    offered += 1;
                }
                if gate.decision == LocalStandingDecision::Turned {
                    admitted += 1;
                    assert_eq!(gate.same_target_rereads, 2);
                    assert!(crate::holon::deposition::strictly_better(
                        gate.held_code.as_ref().unwrap(),
                        gate.turned_code.as_ref().unwrap()
                    ));
                    assert_ne!(live.constitution, withheld.constitution);
                    assert_eq!(
                        control.response.standing.as_ref().unwrap().decision,
                        LocalStandingDecision::Held
                    );
                    let phases = ReceivingPhases::declare(
                        &live.field,
                        &live.constitution,
                        &live.current,
                        &live.field.receivers()[0],
                    )
                    .unwrap();
                    let held_phases = ReceivingPhases::declare(
                        &withheld.field,
                        &withheld.constitution,
                        &withheld.current,
                        &withheld.field.receivers()[0],
                    )
                    .unwrap();
                    let p = reference.refine(&mut live, &moment, &phases).unwrap().0;
                    let q = reference
                        .refine(&mut withheld, &withheld_moment, &held_phases)
                        .unwrap()
                        .0;
                    if reference.release_faces(&live, &p).unwrap()
                        != reference.release_faces(&withheld, &q).unwrap()
                    {
                        later_changed += 1;
                    }
                }
            }
            assert!(matches!(
                reference.respond_locally(
                    &mut live,
                    staged,
                    &law,
                    LocalResponseAuditRequest::NotRequested
                ),
                Err(HnnError::UnknownHandle { .. })
            ));
        }
    }
    println!(
        "standing_partition offered={offered} admitted={admitted} later_faces_changed={later_changed}"
    );
    assert_eq!(
        offered, 0,
        "the attained first-clock window is a no-offer control"
    );
    assert_eq!(admitted, 0);
    assert_eq!(later_changed, 0);
}

#[test]
fn one_unit_native_lock_consumes_strict_original_code_and_changes_later_flow() {
    let law = LocalResponseLaw::new(rat(1, 8), Rat::one()).unwrap();
    let mut admitted = 0;
    let mut later_changed = 0;
    let mut offered = 0;
    // Complete declared two-station target partition. Each arm receives its own
    // genuine actual comparison; no expected answer or candidate score is inserted.
    for a in 0..2 {
        for b in 0..2 {
            let (reference, mut live, moment, staged) = lock_fixture(&[a, b]);
            let (_, mut withheld, withheld_moment, withheld_staged) = lock_fixture(&[a, b]);
            let before = live.constitution.commit();
            let mut control = ordinary(&mut withheld, withheld_staged, &law);
            control.response.standing_proposal = None;
            let control = control.commit(LocalResponseAuditRequest::NotRequested);
            let out = reference
                .respond_locally(
                    &mut live,
                    staged,
                    &law,
                    LocalResponseAuditRequest::NotRequested,
                )
                .unwrap();
            for family in out
                .response
                .families
                .iter()
                .filter(|f| f.family == crate::hnn::constitution::Family::Standing)
            {
                println!(
                    "standing_drive target={a},{b} locus={:?} q={} requested={} applied={} requested_delta={:?} actual_delta={:?}",
                    family.locus,
                    family.quadrance,
                    family.requested_step,
                    family.applied_step,
                    family.requested_delta,
                    family.actual_delta
                );
            }
            assert_eq!(live.constitution.commit(), before + 1);
            assert_eq!(live.current, withheld.current);
            assert_eq!(live.carried, withheld.carried);
            assert!(!live.staged.contains_key(&staged));
            if let Some(gate) = &out.response.standing {
                if !gate.crossings.is_empty() {
                    offered += 1;
                }
                if gate.decision == LocalStandingDecision::Turned {
                    admitted += 1;
                    assert_eq!(gate.same_target_rereads, 2);
                    assert!(crate::holon::deposition::strictly_better(
                        gate.held_code.as_ref().unwrap(),
                        gate.turned_code.as_ref().unwrap()
                    ));
                    assert_ne!(live.constitution, withheld.constitution);
                    assert_eq!(
                        control.response.standing.as_ref().unwrap().decision,
                        LocalStandingDecision::Held
                    );
                    let phases = ReceivingPhases::declare(
                        &live.field,
                        &live.constitution,
                        &live.current,
                        &live.field.receivers()[0],
                    )
                    .unwrap();
                    let held_phases = ReceivingPhases::declare(
                        &withheld.field,
                        &withheld.constitution,
                        &withheld.current,
                        &withheld.field.receivers()[0],
                    )
                    .unwrap();
                    let p = reference.refine(&mut live, &moment, &phases).unwrap().0;
                    let q = reference
                        .refine(&mut withheld, &withheld_moment, &held_phases)
                        .unwrap()
                        .0;
                    if reference.release_faces(&live, &p).unwrap()
                        != reference.release_faces(&withheld, &q).unwrap()
                    {
                        later_changed += 1;
                    }
                }
            }
            assert!(matches!(
                reference.respond_locally(
                    &mut live,
                    staged,
                    &law,
                    LocalResponseAuditRequest::NotRequested
                ),
                Err(HnnError::UnknownHandle { .. })
            ));
        }
    }
    println!(
        "standing_partition offered={offered} admitted={admitted} later_faces_changed={later_changed}"
    );
    assert!(
        offered > 0,
        "the declared partition must exercise the real native lock proposal"
    );
    assert!(
        admitted > 0,
        "no strict native turn observed; do not grade the admission join"
    );
    assert!(
        later_changed > 0,
        "admitted turns did not change a later native response"
    );
}

#[test]
fn refused_finite_lock_keeps_held_strain_and_cold_continuation_without_teacher_reuse() {
    let law = LocalResponseLaw::new(rat(1, 8), Rat::one()).unwrap();
    let mut exercised = false;
    for a in 0..2 {
        let (reference, mut resident, _, staged) = lock_fixture(&[a, 0]);
        let prepared = ordinary(&mut resident, staged, &law);
        if prepared.response.standing_proposal.is_none() {
            continue;
        }
        let held = prepared.next.clone();
        // Deliberately unavailable endpoint description capacity: a resource
        // refusal, independent of which target or turned face would win.
        let tight = Reference::new(32, 0);
        let prepared = prepared.admit_standing(&tight).unwrap();
        assert_eq!(prepared.next, held);
        assert_eq!(
            prepared.response.standing.as_ref().unwrap().decision,
            LocalStandingDecision::Held
        );
        let out = prepared.commit(LocalResponseAuditRequest::NotRequested);
        assert!(out.response.standing.unwrap().refusal.is_some());
        assert_eq!(resident.constitution, held);
        let field = resident.field.clone();
        let saved = resident.continuing_state(0).unwrap();
        let decoded = ContinuingState::from_text(&saved.to_text()).unwrap();
        let cold = reference
            .mount_continued(
                &field,
                &Current::at_rest(&field),
                Constitution::initial(&field, 1 << 40).unwrap(),
                &decoded,
            )
            .unwrap();
        assert_eq!(cold.constitution, resident.constitution);
        assert_eq!(cold.current, resident.current);
        assert_eq!(cold.carried, resident.carried);
        assert_eq!(cold.continuing_state(0).unwrap(), decoded);
        assert!(!cold.staged.contains_key(&staged));
        assert!(matches!(
            reference.respond_locally(
                &mut resident,
                staged,
                &law,
                LocalResponseAuditRequest::NotRequested
            ),
            Err(HnnError::UnknownHandle { .. })
        ));
        exercised = true;
        break;
    }
    assert!(
        exercised,
        "the real native partition must offer a finite endpoint"
    );
}

mod history;
