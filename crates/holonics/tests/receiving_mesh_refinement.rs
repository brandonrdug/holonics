//! Actual issued local response admits its receiving mesh and contemporary cold future.
//! The coarse codec is an explicit ZERO-map opening declaration through the existing
//! typed state decoder. No map, covector or target is fitted to force a class contrast.

use holonics::compression::landmark::context::{BaseMeasure, StopPrior};
use holonics::geometry::{RatVec3, screw::ScrewGenerator};
use holonics::hnn::constitution::response::LocalResponseLaw;
use holonics::hnn::constitution::{Carrier, ContinuingState, Family, Locus};
use holonics::hnn::encoding::{BoundaryIncidence, DrivenEntrance};
use holonics::hnn::field::{ContactDeclaration, CribDeclaration, ReceiverDeclaration};
use holonics::hnn::port::{ExecutionPort, Handle, MomentId, PendingId, StagedId};
use holonics::hnn::receiving::ReceivingPhases;
use holonics::hnn::reference::{LocalResponseAuditRequest, Reference, Resident};
use holonics::hnn::{Constitution, Current, Encoded, Field, FieldDeclaration, RingDeclaration};
use holonics::ratio::{Rat, integer, rat};
use num_traits::Zero;

fn fixture(codec_grain: u64) -> (Field, Constitution, DrivenEntrance, ReceivingPhases) {
    // Same public binary boundary as the native stream controls. These are its
    // declared clocks/ports, not a task's hand-written prediction relation.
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
    let opening = Constitution::initial(&field, 1 << 40).unwrap();
    let phases = ReceivingPhases::declare(
        &field,
        &opening,
        &Current::at_rest(&field),
        &field.receivers()[0],
    )
    .unwrap();

    // Declare only the codec, at an exactly zero prior-only receiving map.
    // The decoder checks the complete material identity, shape and signed carry.
    let law = opening.receiving_law(phases.ring()).unwrap();
    assert!(law.map().entries().iter().all(Zero::is_zero));
    assert!(law.map_remainder().entries().iter().all(Zero::is_zero));
    let mut text = opening.continuing_state(0).unwrap().to_text();
    let receiving = format!("receiving {} {}\n", law.map().rows(), law.map().columns());
    let at = text.find(&receiving).unwrap();
    let descriptor = "map-codec none\n";
    let codec_at = at + text[at..].find(descriptor).unwrap();
    let codec = format!(
        "map-codec {} {} {} 0 1\n",
        codec_grain,
        law.map().rows(),
        law.map().columns()
    );
    text.replace_range(codec_at..codec_at + descriptor.len(), &codec);
    let stamped = ContinuingState::stamped(&text, &opening).unwrap();
    let state = ContinuingState::from_text(&stamped).unwrap();
    let coarse = opening.continued(&state).unwrap();
    assert_eq!(
        coarse
            .receiving_precision_mesh(phases.ring())
            .unwrap()
            .0
            .unit(),
        integer(1)
    );
    let entrance =
        DrivenEntrance::found(&field, 0, BoundaryIncidence::declared(vec![0, 1]).unwrap()).unwrap();
    (field, coarse, entrance, phases)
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
    target: &Encoded,
) {
    loop {
        let received = reference.return_section(resident, pending, target).unwrap();
        assert!(received.refusal.is_none());
        if received
            .arrival
            .as_ref()
            .is_some_and(|arrival| arrival.forward.carry_out)
        {
            let family = resident.admitted().to_vec();
            reference.close_aeon(resident, &family).unwrap();
        }
        if received.complete() {
            break;
        }
    }
}

fn staged(
    reference: &Reference,
    resident: &mut Resident,
    field: &Field,
    entrance: &DrivenEntrance,
    phases: &ReceivingPhases,
) -> (MomentId, PendingId, StagedId, Encoded) {
    let public = include_bytes!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../docs/THE_MACHINE.md"
    ));
    let bits = |byte: u8| {
        (0..8)
            .rev()
            .map(move |bit| usize::from((byte >> bit) & 1))
            .collect::<Vec<_>>()
    };
    let seed = packet(field, entrance, &bits(public[0]));
    let target = packet(field, entrance, &bits(public[1])[..phases.aperture()]);
    let moment = enter(reference, resident, &seed);
    let pending = reference.refine(resident, &moment, phases).unwrap().0;
    actual_return(reference, resident, pending, &target);
    let (stage, _) = reference.compare(resident, pending, &target).unwrap();
    (moment, pending, stage, target)
}

#[test]
fn actual_receiving_mesh_lands_once_and_cold_continues_its_new_readout() {
    let (field, opening, entrance, phases) = fixture(16);
    let reference = Reference::new(8, u64::MAX);
    let mut resident = reference
        .mount_with(&field, &Current::at_rest(&field), opening.clone())
        .unwrap();
    let (moment, pending, stage, target) =
        staged(&reference, &mut resident, &field, &entrance, &phases);
    let before = resident.constitution().clone();
    let source = resident.moment(&moment).unwrap().clone();
    let current = resident.current().clone();
    let carry = resident.carried().cloned();
    let locus = Locus::ReceivingMap(phases.ring());
    let old_mesh = before.receiving_precision_mesh(phases.ring()).unwrap();
    let returned = reference
        .respond_locally(
            &mut resident,
            stage,
            &LocalResponseLaw::new(integer(1), integer(1)).unwrap(),
            LocalResponseAuditRequest::NotRequested,
        )
        .unwrap();
    let after = resident.constitution();
    let mesh = after.receiving_precision_mesh(phases.ring()).unwrap();
    assert!(mesh.0.exponent() > old_mesh.0.exponent());
    assert_eq!(mesh.1, old_mesh.1);
    assert_eq!(after.commit(), before.commit() + 1);
    assert_eq!(after.clock(locus), before.clock(locus) + 1);
    assert_eq!(resident.moment(&moment).unwrap(), &source);
    assert_eq!(resident.current(), &current);
    assert_eq!(resident.carried(), carry.as_ref());
    let family = returned
        .response
        .families
        .iter()
        .find(|f| f.locus == locus && f.family == Family::Map)
        .unwrap();
    assert!(family.actual_delta.iter().any(|x| !x.is_zero()));
    let old = before.receiving_law(phases.ring()).unwrap();
    let new = after.receiving_law(phases.ring()).unwrap();
    let old_carry = old.map_remainder();
    let new_carry = new.map_remainder();
    for i in 0..old.map().entries().len() {
        assert_eq!(
            family.actual_delta[i],
            &new.map().entries()[i] - &old.map().entries()[i]
        );
        let released: Rat = returned
            .response
            .released
            .iter()
            .filter(|(at, carrier, entry, _)| {
                *at == locus && *carrier == Carrier::Map && *entry == i
            })
            .map(|(_, _, _, value)| value.clone())
            .sum();
        assert_eq!(
            &old_carry.entries()[i] + &family.requested_delta[i],
            &family.actual_delta[i] + &new_carry.entries()[i] + released
        );
    }
    let once = format!("{resident:?}");
    assert!(
        reference
            .respond_locally(
                &mut resident,
                stage,
                &LocalResponseLaw::new(integer(1), integer(1)).unwrap(),
                LocalResponseAuditRequest::NotRequested,
            )
            .is_err()
    );
    assert_eq!(once, format!("{resident:?}"));
    // Comparison already consumed this producing Pending; there is nothing
    // left to discard before the complete native cold checkpoint.
    assert!(matches!(
        reference.discard(&mut resident, Handle::Pending(pending)),
        Err(holonics::hnn::HnnError::UnknownHandle { handle: Handle::Pending(id) }) if id == pending
    ));

    let state = resident.continuing_state(0).unwrap();
    let text = state.to_text();
    let saved = ContinuingState::from_text(&text).unwrap();
    let mut cold = reference
        .mount_continued(
            &field,
            &Current::at_rest(&field),
            Constitution::initial(&field, 1 << 40).unwrap(),
            &saved,
        )
        .unwrap();
    assert_eq!(cold.constitution(), resident.constitution());
    assert_eq!(cold.current(), resident.current());
    assert_eq!(cold.carried(), resident.carried());
    let cold_moment = cold.moments().next().unwrap();
    let warm_phases = ReceivingPhases::declare(
        &field,
        resident.constitution(),
        resident.current(),
        &field.receivers()[0],
    )
    .unwrap();
    let cold_phases = ReceivingPhases::declare(
        &field,
        cold.constitution(),
        cold.current(),
        &field.receivers()[0],
    )
    .unwrap();
    let warm_pending = reference
        .refine(&mut resident, &moment, &warm_phases)
        .unwrap()
        .0;
    let cold_pending = reference
        .refine(&mut cold, &cold_moment, &cold_phases)
        .unwrap()
        .0;
    let (_, warm) = reference
        .compare(&mut resident, warm_pending, &target)
        .unwrap();
    let (_, read) = reference.compare(&mut cold, cold_pending, &target).unwrap();
    assert_eq!(
        warm.forward, read.forward,
        "the new raw map/mesh has the same contemporary cold future"
    );
}

#[test]
fn foreign_stage_cannot_land_carry_or_consume_the_original_comparison() {
    let (field, opening, entrance, phases) = fixture(16);
    let reference = Reference::new(8, u64::MAX);
    let mut resident = reference
        .mount_with(&field, &Current::at_rest(&field), opening)
        .unwrap();
    let (_, _, stage, _) = staged(&reference, &mut resident, &field, &entrance, &phases);
    let mut foreign = resident.fork_unstaged().unwrap();
    let before = format!("{foreign:?}");
    assert!(
        reference
            .respond_locally(
                &mut foreign,
                stage,
                &LocalResponseLaw::new(integer(1), integer(1)).unwrap(),
                LocalResponseAuditRequest::NotRequested,
            )
            .is_err()
    );
    assert_eq!(before, format!("{foreign:?}"));
    let commit = resident.constitution().commit();
    reference
        .respond_locally(
            &mut resident,
            stage,
            &LocalResponseLaw::new(integer(1), integer(1)).unwrap(),
            LocalResponseAuditRequest::NotRequested,
        )
        .unwrap();
    assert_eq!(resident.constitution().commit(), commit + 1);
}

#[test]
fn a_codec_from_another_receiving_grain_refuses_before_publication() {
    let (field, opening, entrance, phases) = fixture(8);
    let reference = Reference::new(8, u64::MAX);
    let mut resident = reference
        .mount_with(&field, &Current::at_rest(&field), opening)
        .unwrap();
    let (_, _, stage, _) = staged(&reference, &mut resident, &field, &entrance, &phases);
    let before = format!("{resident:?}");
    let error = reference
        .respond_locally(
            &mut resident,
            stage,
            &LocalResponseLaw::new(integer(1), integer(1)).unwrap(),
            LocalResponseAuditRequest::NotRequested,
        )
        .unwrap_err();
    assert!(matches!(
        error,
        holonics::hnn::HnnError::Unadmitted {
            reason: "the receiving codec keeps its actual comparison ring and grain",
        }
    ));
    assert_eq!(before, format!("{resident:?}"));
    // The genuine original staged comparison has not been consumed by refusal.
    reference
        .discard(&mut resident, Handle::Staged(stage))
        .unwrap();
}
