//! One actual connected passage keeps learning across contact policy and aeon closes.
//! This uses the stream consumer's default storing contact unchanged. It tests
//! continuation; contact-boundary quotient compression remains outside this field.

use holonics::compression::landmark::context::{BaseMeasure, StopPrior};
use holonics::geometry::{RatVec3, screw::ScrewGenerator};
use holonics::hnn::constitution::consolidation::ConsolidationHold;
use holonics::hnn::constitution::response::{LocalConsolidationReading, LocalResponseLaw};
use holonics::hnn::constitution::{ContinuingState, LinearLocus};
use holonics::hnn::encoding::{BoundaryIncidence, DrivenEntrance};
use holonics::hnn::field::{ContactDeclaration, CribDeclaration, ReceiverDeclaration};
use holonics::hnn::port::{ExecutionPort, Handle, MomentId, PendingId};
use holonics::hnn::receiving::ReceivingPhases;
use holonics::hnn::reference::{LocalResponseAuditRequest, Reference, Resident};
use holonics::hnn::{
    Constitution, ConstitutionRead, Current, Encoded, Field, FieldDeclaration, RingDeclaration,
};
use holonics::ratio::{integer, rat};
use holonics::receiver::reception::Component;

fn fixture() -> (Field, Constitution, DrivenEntrance) {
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
    // Preserve the actual default C=I, K=I/2, D=I/2 contact. No material is
    // replaced to make the narrower confidence policy artificially eligible.
    let theta = Constitution::initial(&field, 1 << 40).unwrap();
    let entrance =
        DrivenEntrance::found(&field, 0, BoundaryIncidence::declared(vec![0, 1]).unwrap()).unwrap();
    (field, theta, entrance)
}

fn packet(field: &Field, entrance: &DrivenEntrance, values: &[usize]) -> Encoded {
    entrance.admit(field, &[values.to_vec()]).unwrap().remove(0)
}

fn close(reference: &Reference, resident: &mut Resident) {
    let material = resident.constitution().clone();
    let current = resident.current().clone();
    let carry = resident.carried().cloned();
    let address = resident.address().clone();
    let moments: Vec<_> = resident
        .moments()
        .map(|id| (id, resident.moment(&id).unwrap().clone()))
        .collect();
    let family = resident.admitted().to_vec();
    // A requested optional fold fails atomically on this genuine contact field.
    // The already completed source passage is then closed by its full-material
    // continuation; refusal neither loses nor repeats its acknowledged prefix.
    let before = format!("{resident:?}");
    assert!(
        reference
            .clone()
            .with_boundary_memory()
            .close_aeon_observed(resident, &family)
            .is_err()
    );
    assert_eq!(format!("{resident:?}"), before);
    let closed = reference.close_aeon_observed(resident, &family).unwrap();
    let Component::Present(boundary) = &closed.forward else {
        panic!("an actual close returns its boundary");
    };
    assert!(boundary.collapse.released.is_empty());
    assert!(boundary.collapse.released_remainders.is_empty());
    assert!(boundary.refused.is_empty());
    assert!(boundary.refused_staged.is_empty());
    assert_eq!(resident.constitution(), &material);
    assert_eq!(resident.current(), &current);
    assert_eq!(resident.carried(), carry.as_ref());
    assert_eq!(resident.address(), &address);
    for (id, moment) in moments {
        assert_eq!(resident.moment(&id), Some(&moment));
    }
    assert!(!resident.has_boundary_memory());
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
        assert!(received.forward.cells > 0);
        at += received.forward.cells;
        moment = Some(id);
        if received.forward.carry_out {
            close(reference, resident);
        }
    }
    moment.unwrap()
}

fn actual_return(
    reference: &Reference,
    resident: &mut Resident,
    pending: PendingId,
    moment: MomentId,
    actual: &Encoded,
) {
    let before = resident.moment(&moment).unwrap().cells();
    let mut acknowledged = 0;
    loop {
        let received = reference.return_section(resident, pending, actual).unwrap();
        assert!(received.refusal.is_none());
        assert_eq!(received.entered.start, acknowledged);
        assert!(received.entered.end > acknowledged);
        assert_eq!(received.moment, moment);
        acknowledged = received.extent;
        assert_eq!(
            resident.moment(&moment).unwrap().cells(),
            before + acknowledged as u64
        );
        if received
            .arrival
            .as_ref()
            .is_some_and(|r| r.forward.carry_out)
        {
            close(reference, resident);
        }
        if received.complete() {
            break;
        }
    }
    assert_eq!(acknowledged, actual.len());
    let once = format!("{resident:?}");
    assert!(reference.return_section(resident, pending, actual).is_err());
    assert_eq!(format!("{resident:?}"), once);
}

#[test]
fn actual_connected_learning_keeps_source_ack_material_and_cold_future_across_policy_hold() {
    let (field, theta, entrance) = fixture();
    let reference = Reference::new(8, u64::MAX)
        .with_material_continuation()
        .with_confidence_transport(
            &field,
            0,
            LinearLocus::SourcePort(0),
            LinearLocus::Receiving(1),
        )
        .unwrap();
    let mut joined = reference
        .mount_with(&field, &Current::at_rest(&field), theta.clone())
        .unwrap();
    // A false boundary remains a refusal, including under identity retention.
    let initial = format!("{joined:?}");
    let family = joined.admitted().to_vec();
    assert!(reference.close_aeon_observed(&mut joined, &family).is_err());
    assert_eq!(format!("{joined:?}"), initial);

    let public = include_bytes!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../docs/THE_MACHINE.md"
    ));
    let bits = |byte: u8| {
        (0..8)
            .rev()
            .map(|n| usize::from((byte >> n) & 1))
            .collect::<Vec<_>>()
    };
    let seed = packet(&field, &entrance, &bits(public[0]));
    let moment = enter(&reference, &mut joined, &seed);
    let law = LocalResponseLaw::new(integer(1), integer(1)).unwrap();
    for classes in bits(public[1]).chunks(field.receivers()[0].aperture) {
        let mut ordinary = joined.fork_unstaged().unwrap();
        let ordinary_moment = ordinary.reissued(moment).unwrap();
        let phases = joined.admitted()[0].clone();
        let jp = reference.refine(&mut joined, &moment, &phases).unwrap().0;
        let op = reference
            .refine(&mut ordinary, &ordinary_moment, &phases)
            .unwrap()
            .0;
        assert_eq!(
            reference.release_faces(&joined, &jp).unwrap(),
            reference.release_faces(&ordinary, &op).unwrap()
        );
        let actual = packet(&field, &entrance, classes);
        actual_return(&reference, &mut joined, jp, moment, &actual);
        actual_return(&reference, &mut ordinary, op, ordinary_moment, &actual);
        let (js, compared) = reference.compare(&mut joined, jp, &actual).unwrap();
        let (os, _) = reference.compare(&mut ordinary, op, &actual).unwrap();
        let before = joined.constitution().clone();
        let source = joined.moment(&moment).unwrap().clone();
        let current = joined.current().clone();
        let carry = joined.carried().cloned();
        let tree_steps = compared
            .deposit
            .landmarks()
            .iter()
            .filter(|s| s.ring == phases.ring())
            .count() as u64;
        let population_steps = compared.deposit.receiving().len() as u64;
        let returned = reference
            .respond_locally_consolidating(
                &mut joined,
                js,
                &law,
                LocalResponseAuditRequest::NotRequested,
            )
            .unwrap();
        reference
            .respond_locally(
                &mut ordinary,
                os,
                &law,
                LocalResponseAuditRequest::NotRequested,
            )
            .unwrap();
        match &returned.response.consolidation {
            Some(LocalConsolidationReading::Held { reason, .. }) => {
                assert_ne!(*reason, ConsolidationHold::MissingContact);
                assert_eq!(joined.constitution(), ordinary.constitution());
            }
            Some(LocalConsolidationReading::Prepared(policy)) => {
                assert!(policy.contact.interval.charging_work[0] > integer(0));
                assert!(policy.transferred > integer(0));
            }
            None => panic!("the registered actual contact returns its policy reading"),
        }
        assert_eq!(joined.constitution().commit(), before.commit() + 1);
        assert_eq!(
            joined
                .constitution()
                .landmarks(phases.ring())
                .unwrap()
                .passed(),
            before.landmarks(phases.ring()).unwrap().passed() + tree_steps
        );
        assert_eq!(
            joined
                .constitution()
                .population(phases.ring())
                .unwrap()
                .cells(),
            before.population(phases.ring()).unwrap().cells() + population_steps
        );
        assert_eq!(joined.moment(&moment).unwrap(), &source);
        assert_eq!(joined.current(), &current);
        assert_eq!(joined.carried(), carry.as_ref());
        assert_eq!(joined.current(), ordinary.current());
        assert_eq!(joined.carried(), ordinary.carried());
        let once = format!("{joined:?}");
        assert!(
            reference
                .respond_locally_consolidating(
                    &mut joined,
                    js,
                    &law,
                    LocalResponseAuditRequest::NotRequested
                )
                .is_err()
        );
        assert_eq!(format!("{joined:?}"), once);
        assert!(reference.discard(&mut joined, Handle::Pending(jp)).is_err());
    }
    assert_eq!(
        joined.moment(&moment).unwrap().cells(),
        seed.len() as u64 + 8
    );
    assert!(joined.constitution().commit() > theta.commit());
    assert_ne!(joined.constitution(), &theta);

    // No staged object or Word is retained for replay. Restore the complete
    // contemporary learned material/source/carry, then make a genuinely later
    // blind read and actual comparison through each native continuation.
    let state = joined.continuing_state(0).unwrap();
    let saved = ContinuingState::from_text(&state.to_text()).unwrap();
    let mut cold = reference
        .mount_continued(&field, &Current::at_rest(&field), theta, &saved)
        .unwrap();
    let cold_moment = cold.moments().next().unwrap();
    assert_eq!(joined.constitution(), cold.constitution());
    assert_eq!(joined.current(), cold.current());
    assert_eq!(joined.carried(), cold.carried());
    assert_eq!(joined.moment(&moment), cold.moment(&cold_moment));
    let phases = ReceivingPhases::declare(
        &field,
        joined.constitution(),
        joined.current(),
        &field.receivers()[0],
    )
    .unwrap();
    let wp = reference.refine(&mut joined, &moment, &phases).unwrap().0;
    let cp = reference
        .refine(&mut cold, &cold_moment, &phases)
        .unwrap()
        .0;
    assert_eq!(
        reference.release_faces(&joined, &wp).unwrap(),
        reference.release_faces(&cold, &cp).unwrap()
    );
    let actual = packet(&field, &entrance, &bits(public[2])[..phases.aperture()]);
    actual_return(&reference, &mut joined, wp, moment, &actual);
    actual_return(&reference, &mut cold, cp, cold_moment, &actual);
    let (ws, warm_comparison) = reference.compare(&mut joined, wp, &actual).unwrap();
    let (cs, cold_comparison) = reference.compare(&mut cold, cp, &actual).unwrap();
    assert_eq!(warm_comparison.forward, cold_comparison.forward);
    reference
        .respond_locally_consolidating(
            &mut joined,
            ws,
            &law,
            LocalResponseAuditRequest::NotRequested,
        )
        .unwrap();
    reference
        .respond_locally_consolidating(&mut cold, cs, &law, LocalResponseAuditRequest::NotRequested)
        .unwrap();
    assert_eq!(joined.constitution(), cold.constitution());
    assert_eq!(joined.current(), cold.current());
    assert_eq!(joined.carried(), cold.carried());
    assert_eq!(joined.moment(&moment), cold.moment(&cold_moment));
}
