//! Reached-port and full construction continuation on the EXISTING Athena consumer Field.
//! No new ring count or task predictor; declared mechanics test the native join,
//! not an automatic founding policy or proof of insufficient predecessor capacity.

#[allow(dead_code)]
#[path = "../examples/athena_precision_stream/field.rs"]
mod consumer;

use holonics::hnn::constitution::ContinuingState;
use holonics::hnn::encoding::{BoundaryIncidence, DrivenEntrance};
use holonics::hnn::field::ConstitutionRead;
use holonics::hnn::port::{ExecutionPort, MomentId, PendingId, StagedId};
use holonics::hnn::receiving::ReceivingPhases;
use holonics::hnn::reference::{ContinuingConstruction, Reference, Resident};
use holonics::hnn::ring::{ResonatorMaterial, ResonatorOperands, ResonatorRemainders};
use holonics::hnn::word::PowerForm;
use holonics::hnn::{Constitution, Current, Encoded, Field};
use holonics::ratio::Rat;
use num_traits::{One, Zero};

const BUDGET: u64 = 1 << 40;
const POPULATION: u64 = 1 << 16; // existing consumer's historical default intake bound, not modal dimension

fn packet(field: &Field, entrance: &DrivenEntrance, values: &[usize]) -> Encoded {
    entrance.admit(field, &[values.to_vec()]).unwrap().remove(0)
}

fn actual_return(
    reference: &Reference,
    resident: &mut Resident,
    pending: PendingId,
    actual: &Encoded,
) {
    loop {
        let r = reference.return_section(resident, pending, actual).unwrap();
        if r.arrival.as_ref().is_some_and(|r| r.forward.carry_out) {
            let family = resident.admitted().to_vec();
            if resident.ledger().complete_balance().is_some() {
                reference.close_aeon(resident, &family).unwrap();
            } else {
                reference.close_aeon_observed(resident, &family).unwrap();
            }
        }
        assert!(r.refusal.is_none());
        if r.complete() {
            break;
        }
    }
}

fn enter(reference: &Reference, resident: &mut Resident, source: &Encoded) -> MomentId {
    let mut at = 0;
    let mut moment = None;
    while at < source.len() {
        let (id, r) = reference
            .ingest(
                resident,
                moment.as_ref(),
                &source.part(at..source.len()).unwrap(),
            )
            .unwrap();
        at += r.forward.cells;
        moment = Some(id);
        if r.forward.carry_out {
            let family = resident.admitted().to_vec();
            if resident.ledger().complete_balance().is_some() {
                reference.close_aeon(resident, &family).unwrap();
            } else {
                reference.close_aeon_observed(resident, &family).unwrap();
            }
        }
    }
    moment.unwrap()
}

fn public_bits() -> Vec<usize> {
    let bytes = include_bytes!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../docs/THE_MACHINE.md"
    ));
    bytes[..4]
        .iter()
        .flat_map(|b| (0..8).rev().map(move |k| usize::from((b >> k) & 1)))
        .collect()
}

// Explicitly DECLARED mechanics, fixed before the actual target is consumed.
// Capacity uses the existing port's metric; stiffness is the existing native
// ring parametron's. This is not a rule that infers candidate C/K/D from a target.
fn known_material(field: &Field, ring: usize) -> ResonatorMaterial {
    consumer::passive_candidate(field, ring).unwrap()
}

fn setup(
    with_resonator: bool,
) -> (
    Reference,
    Field,
    Constitution,
    Resident,
    DrivenEntrance,
    ReceivingPhases,
    MomentId,
) {
    let field = consumer::field(POPULATION);
    let reference = Reference::new(8, BUDGET);
    let mut opening = Constitution::initial(&field, BUDGET).unwrap();
    if with_resonator {
        opening = opening
            .with_ring_resonator(&field, 1, known_material(&field, 1))
            .unwrap();
    }
    let phases = ReceivingPhases::declare(
        &field,
        &opening,
        &Current::at_rest(&field),
        &field.receivers()[0],
    )
    .unwrap();
    let entrance =
        DrivenEntrance::found(&field, 0, BoundaryIncidence::declared(vec![0, 1]).unwrap()).unwrap();
    let mut resident = reference
        .mount_with(&field, &Current::at_rest(&field), opening.clone())
        .unwrap();
    let moment = enter(
        &reference,
        &mut resident,
        &packet(&field, &entrance, &public_bits()[..8]),
    );
    (
        reference, field, opening, resident, entrance, phases, moment,
    )
}

fn stage(
    reference: &Reference,
    resident: &mut Resident,
    field: &Field,
    entrance: &DrivenEntrance,
    phases: &ReceivingPhases,
    moment: MomentId,
    actual: &[usize],
) -> (StagedId, holonics::hnn::port::CompareReturn) {
    let pending = reference.refine(resident, &moment, phases).unwrap().0;
    let actual = packet(field, entrance, actual);
    actual_return(reference, resident, pending, &actual);
    reference.compare(resident, pending, &actual).unwrap()
}

#[test]
fn zero_reached_port_refuses_candidate_but_original_failure_still_deposits() {
    let (reference, field, _, mut resident, entrance, phases, moment) = setup(false);
    let (staged, comparison) = stage(
        &reference,
        &mut resident,
        &field,
        &entrance,
        &phases,
        moment,
        &public_bits()[8..12],
    );
    assert!(
        comparison
            .deposit
            .reached_opening()
            .unwrap()
            .iter()
            .flatten()
            .all(Zero::is_zero)
    );
    let before = format!("{resident:?}");
    assert!(reference.reached_mode_port(&resident, staged, 0).is_err());
    assert_eq!(format!("{resident:?}"), before);
    reference.deposit(&mut resident, staged).unwrap();
    assert!(resident.constitution().commit() > 0);
    assert!(
        resident
            .constitution()
            .receiving_map(1)
            .unwrap()
            .entries()
            .iter()
            .any(|x| !x.is_zero())
    );
}

#[test]
fn a_genuinely_absent_mode_adds_zero_point_energy_but_changes_its_next_driven_tick() {
    let (reference, field, _, mut resident, entrance, phases, moment) = setup(false);
    let (staged, _) = stage(
        &reference, &mut resident, &field, &entrance, &phases, moment,
        &public_bits()[8..12],
    );
    reference.deposit(&mut resident, staged).unwrap();
    let carry = resident.carried().unwrap();
    assert!(carry.change.resonators[0].is_none());
    assert!(carry.change.resonator_phases[0].is_none());
    assert!(carry.resonator_momenta[0].is_none());
    let declared = known_material(&field, 0);
    let next = resident.constitution().clone()
        .with_ring_resonator(&field, 0, declared.clone()).unwrap();
    let before = PowerForm::read(&field, resident.constitution(), resident.current()).unwrap();
    let after = PowerForm::read(&field, &next, resident.current()).unwrap();
    assert_eq!(before.deposition_work(&after, &carry.change).unwrap(), Rat::zero());

    // The existing exact native law, not a forecast/teacher: rest energy is
    // not transport equality. Use one state axis to expose the port law's
    // general difference, without selecting a candidate to force an output.
    let n = declared.width();
    let zero = vec![Rat::zero(); n];
    let mut drive = zero.clone();
    drive[0] = Rat::one();
    let operands = ResonatorOperands::at_cut(
        0, &declared, field.ring(0).admittance(), field.step(), None,
    ).unwrap();
    let tick = operands.step(carry.ticks, &drive, [&zero, &zero],
        &ResonatorRemainders::default(), None).unwrap();
    assert_ne!(tick.output, drive);
    assert!(tick.state.iter().flatten().any(|x| !x.is_zero()));
}

#[test]
fn actual_original_port_binds_native_candidate_transpose_and_existing_closure() {
    let (reference, field, _, mut resident, entrance, phases, moment) = setup(false);
    let raw = public_bits();
    for actual in raw[8..20].chunks(4) {
        let (staged, _) = stage(
            &reference,
            &mut resident,
            &field,
            &entrance,
            &phases,
            moment,
            actual,
        );
        reference.deposit(&mut resident, staged).unwrap();
    }
    let candidate = known_material(&field, 0);
    let (staged, comparison) = stage(
        &reference,
        &mut resident,
        &field,
        &entrance,
        &phases,
        moment,
        &raw[20..24],
    );
    let before = format!("{resident:?}");
    let port = reference.reached_mode_port(&resident, staged, 0).unwrap();
    assert_eq!(
        port.covector(),
        comparison.deposit.reached_opening().unwrap()[0]
    );
    let prepared = reference
        .prepare_reached_mode(&resident, &port, candidate.clone())
        .unwrap();
    assert!(prepared.closure().dimension() > 0);
    assert_eq!(format!("{resident:?}"), before);
    // Discriminate the actual native port transpose from a parameter-gradient
    // substitute, using every independent new-state direction under the SAME
    // declared native law. This runs no prediction or hypothetical source Word.
    let n = field.ring(0).width();
    let zero = vec![Rat::zero(); n];
    let operands = ResonatorOperands::at_cut(
        0,
        &candidate,
        field.ring(0).admittance(),
        field.step(),
        None,
    )
    .unwrap();
    for j in 0..2 * n {
        let mut state = [zero.clone(), zero.clone()];
        state[j / n][j % n] = Rat::one();
        let step = operands
            .step(
                port.opened_at(),
                &zero,
                [&state[0], &state[1]],
                &ResonatorRemainders::default(),
                None,
            )
            .unwrap();
        let actual: Rat = port
            .covector()
            .iter()
            .zip(&step.output)
            .map(|(p, x)| p * x)
            .sum();
        assert_eq!(prepared.separator()[j], actual);
    }
    let foreign = resident.fork_unstaged().unwrap();
    assert!(
        reference
            .prepare_reached_mode(&foreign, &port, candidate.clone())
            .is_err()
    );
    reference.deposit(&mut resident, staged).unwrap();
    let published = format!("{resident:?}");
    assert!(
        reference
            .prepare_reached_mode(&resident, &port, candidate)
            .is_err()
    );
    assert_eq!(format!("{resident:?}"), published);
}

#[test]
fn immutable_construction_restores_the_learned_whole_passage_and_later_actual_read() {
    let (reference, field, opening, mut live, entrance, phases, moment) = setup(true);
    let raw = public_bits();
    for actual in raw[8..20].chunks(4) {
        let (staged, _) = stage(
            &reference, &mut live, &field, &entrance, &phases, moment, actual,
        );
        reference.deposit(&mut live, staged).unwrap();
    }
    assert!(live.constitution().commit() > 0);
    let construction = reference.continuing_construction(&live, 0).unwrap();
    assert_eq!(construction.declared_resonators().len(), 1);
    assert!(construction.state().carry().is_some());
    let text = construction.to_text();
    let decoded = ContinuingConstruction::from_text(&text).unwrap();
    assert_eq!(decoded, construction);
    // The old narrower restore cannot reconstruct the missing immutable mode.
    let bare = Constitution::initial(&field, BUDGET).unwrap();
    assert!(
        reference
            .mount_continued(
                &field,
                &Current::at_rest(&field),
                bare.clone(),
                construction.state()
            )
            .is_err()
    );
    let mut cold = reference
        .mount_construction(&field, &Current::at_rest(&field), bare, &decoded)
        .unwrap();
    assert_eq!(cold.constitution(), live.constitution());
    assert_eq!(cold.current(), live.current());
    assert_eq!(
        reference.continuing_construction(&cold, 0).unwrap(),
        construction
    );
    let cold_moment = cold.moments().next().unwrap();
    let (a, ar) = reference.refine(&mut live, &moment, &phases).unwrap();
    let (b, br) = reference.refine(&mut cold, &cold_moment, &phases).unwrap();
    assert_eq!(ar.forward, br.forward);
    let actual = packet(&field, &entrance, &raw[20..24]);
    actual_return(&reference, &mut live, a, &actual);
    actual_return(&reference, &mut cold, b, &actual);
    let (a, ac) = reference.compare(&mut live, a, &actual).unwrap();
    let (b, bc) = reference.compare(&mut cold, b, &actual).unwrap();
    assert_eq!(ac.forward, bc.forward);
    assert_eq!(ac.deposit, bc.deposit);
    reference.deposit(&mut live, a).unwrap();
    reference.deposit(&mut cold, b).unwrap();
    assert_eq!(
        reference.continuing_construction(&cold, 0).unwrap(),
        reference.continuing_construction(&live, 0).unwrap()
    );
    // A pristine matching explicit opening remains accepted too.
    reference
        .mount_construction(&field, &Current::at_rest(&field), opening, &decoded)
        .unwrap();
}

#[test]
fn construction_captures_current_requests_and_refuses_corruption_or_conflicting_bases() {
    let (reference, field, _, mut resident, entrance, phases, moment) = setup(true);
    let pending = reference.refine(&mut resident, &moment, &phases).unwrap().0;
    assert!(reference.continuing_construction(&resident, 0).is_ok());
    let actual = packet(&field, &entrance, &public_bits()[8..12]);
    actual_return(&reference, &mut resident, pending, &actual);
    let (staged, _) = reference.compare(&mut resident, pending, &actual).unwrap();
    assert!(reference.continuing_construction(&resident, 0).is_ok());
    reference.deposit(&mut resident, staged).unwrap();
    let saved = reference.continuing_construction(&resident, 0).unwrap();
    let text = saved.to_text();
    let mut broken = text.clone().into_bytes();
    broken[0] = b'X';
    assert!(ContinuingConstruction::from_text(std::str::from_utf8(&broken).unwrap()).is_err());
    assert!(ContinuingConstruction::from_text(&(text + "trailing\n")).is_err());
    let base = known_material(&field, 1);
    let (c, k, d) = base.forms();
    let wrong = ResonatorMaterial::new(
        c.scaled(&holonics::ratio::integer(2)),
        k.clone(),
        d.clone(),
        None,
    )
    .unwrap();
    let opening = Constitution::initial(&field, BUDGET)
        .unwrap()
        .with_ring_resonator(&field, 1, wrong)
        .unwrap();
    assert!(
        reference
            .mount_construction(&field, &Current::at_rest(&field), opening, &saved)
            .is_err()
    );
    let other = consumer::field(POPULATION / 2);
    assert!(
        reference
            .mount_construction(
                &other,
                &Current::at_rest(&other),
                Constitution::initial(&other, BUDGET).unwrap(),
                &saved
            )
            .is_err()
    );
    // The existing native representation remains intact inside its envelope.
    assert_eq!(
        ContinuingState::from_text(&saved.state().to_text()).unwrap(),
        *saved.state()
    );
}

fn train_three() -> (Reference, Field, Resident, DrivenEntrance, ReceivingPhases, MomentId) {
    let (reference, field, _, mut resident, entrance, phases, moment) = setup(false);
    for actual in public_bits()[8..20].chunks(4) {
        let (staged, _) = stage(&reference, &mut resident, &field, &entrance, &phases, moment, actual);
        reference.deposit(&mut resident, staged).unwrap();
    }
    (reference, field, resident, entrance, phases, moment)
}

#[test]
fn refused_declaration_allocation_publishes_exactly_the_original_response() {
    use holonics::hnn::reference::{DeclarationReserve, LocalResponseAuditRequest, ModeBirthOutcome};
    use holonics::hnn::constitution::response::{LocalResponseLaw, realization::HostLocalResponseArithmetic};
    let (reference, field, mut a, entrance, phases, am) = train_three();
    let (_, _, mut b, _, _, bm) = train_three();
    let actual = &public_bits()[20..24];
    let (sa, _) = stage(&reference, &mut a, &field, &entrance, &phases, am, actual);
    let (sb, _) = stage(&reference, &mut b, &field, &entrance, &phases, bm, actual);
    let port = reference.reached_mode_port(&a, sa, 0).unwrap();
    let candidate = reference.prepare_reached_mode(&a, &port, known_material(&field, 0)).unwrap();
    let law = LocalResponseLaw::new(Rat::one(), Rat::one()).unwrap();
    let mut reserve = DeclarationReserve::allocate(0).unwrap();
    let a_return = reference.respond_locally_with_reached_mode_realized(
        &mut a, &candidate, &law, false, LocalResponseAuditRequest::NotRequested,
        &mut reserve, &mut HostLocalResponseArithmetic,
    ).unwrap();
    let b_return = reference.respond_locally(&mut b, sb, &law, LocalResponseAuditRequest::NotRequested).unwrap();
    assert!(matches!(a_return.birth, ModeBirthOutcome::Held { .. }));
    assert_eq!(a_return.ordinary.response, b_return.response);
    assert_eq!(a.constitution(), b.constitution());
    assert_eq!(a.current(), b.current());
    assert_eq!(a.carried(), b.carried());
    assert_eq!(reserve.used_bits(), 0);
    assert!(a.constitution().ring_resonator(0).is_none());
}

#[test]
#[ignore = "bounded physical publication and later native/cold dynamics measurement; execute explicitly"]
fn actual_passive_growth_excites_new_motion_and_keeps_the_complete_cold_future() {
    use holonics::hnn::reference::{DeclarationReserve, LocalResponseAuditRequest, ModeBirthOutcome};
    use holonics::hnn::constitution::response::{LocalResponseLaw, realization::HostLocalResponseArithmetic};
    let (reference, field, mut live, entrance, phases, moment) = train_three();
    // This one candidate and its exact declaration allocation are fixed BEFORE
    // any of the prospective actual targets below. No mode/parameter search.
    let material = known_material(&field, 0);
    let declared = live.constitution().clone().with_ring_resonator(&field, 0, material.clone()).unwrap();
    let allocated = u64::try_from(declared.describe_physics().len()).unwrap();
    let mut reserve = DeclarationReserve::allocate(allocated).unwrap();
    let law = LocalResponseLaw::new(Rat::one(), Rat::one()).unwrap();
    let bytes = include_bytes!(concat!(env!("CARGO_MANIFEST_DIR"), "/../../docs/THE_MACHINE.md"));
    let raw: Vec<usize> = bytes[..8].iter().flat_map(|b|(0..8).rev().map(move |k|usize::from((b>>k)&1))).collect();
    let mut born_at = None;
    for at in (20..raw.len()-4).step_by(4) {
        let (staged, _) = stage(&reference, &mut live, &field, &entrance, &phases, moment, &raw[at..at+4]);
        let Ok(port) = reference.reached_mode_port(&live, staged, 0) else {
            reference.respond_locally(&mut live, staged, &law, LocalResponseAuditRequest::NotRequested).unwrap();
            println!("actual_mode_ineligible offset={at} ordinary_learning=true");
            continue;
        };
        let candidate = reference.prepare_reached_mode(&live, &port, material.clone()).unwrap();
        let source = live.moment(&moment).unwrap().clone();
        let current = live.current().clone();
        let carry = live.carried().cloned();
        let result = reference.respond_locally_with_reached_mode_realized(
            &mut live, &candidate, &law, false, LocalResponseAuditRequest::NotRequested,
            &mut reserve, &mut HostLocalResponseArithmetic,
        ).unwrap();
        assert_eq!(live.moment(&moment).unwrap(), &source);
        assert_eq!(live.current(), &current);
        assert_eq!(live.carried(), carry.as_ref());
        match result.birth {
            ModeBirthOutcome::Admitted(receipt) => {
                assert!(receipt.gate.code_certified && receipt.gate.phase_certified);
                assert!(receipt.onset_work.is_zero());
                assert_eq!(receipt.declaration_after_bits, reserve.used_bits());
                assert!(receipt.retained_mutable_bits <= receipt.mutable_budget);
                assert!(receipt.complete_resident_bits <= receipt.controller_budget);
                born_at = Some(at);
                println!("actual_mode_birth offset={at} dimensions={} declaration_bits={} code_admitted=true phase_admitted=true onset_work=0", receipt.added_state_coordinates, receipt.declaration_after_bits);
                break;
            }
            ModeBirthOutcome::Held { gate, reason, .. } => {
                println!("actual_mode_held offset={at} finite_gate_read={} reason={reason:?} gate={gate:?}", gate.is_some());
                assert!(live.constitution().ring_resonator(0).is_none());
            }
        }
    }
    let born_at = born_at.expect("this bounded measurement must report an actual birth, not a pending construction");
    let saved = reference.continuing_construction(&live, 0).unwrap();
    let decoded = ContinuingConstruction::from_text(&saved.to_text()).unwrap();
    let mut cold = reference.mount_construction(
        &field, &Current::at_rest(&field), Constitution::initial(&field, BUDGET).unwrap(), &decoded,
    ).unwrap();
    assert_eq!(reference.continuing_construction(&cold, 0).unwrap(), saved);
    let cm = cold.moments().next().unwrap();
    let actual = packet(&field, &entrance, &raw[born_at+4..born_at+8]);
    let (pa, ar) = reference.refine(&mut live, &moment, &phases).unwrap();
    let (pb, br) = reference.refine(&mut cold, &cm, &phases).unwrap();
    assert_eq!(ar.forward, br.forward);
    let moving = live.carried().unwrap();
    assert!(moving.change.resonators[0].as_ref().unwrap().iter().flatten().any(|x|!x.is_zero()));
    let power = PowerForm::read(&field, live.constitution(), live.current()).unwrap()
        .resonator_power(&moving.change).unwrap();
    assert!(power > Rat::zero());
    actual_return(&reference, &mut live, pa, &actual);
    actual_return(&reference, &mut cold, pb, &actual);
    let (sa, ac) = reference.compare(&mut live, pa, &actual).unwrap();
    let (sb, bc) = reference.compare(&mut cold, pb, &actual).unwrap();
    assert_eq!(ac.forward, bc.forward);
    assert_eq!(ac.deposit, bc.deposit);
    reference.respond_locally(&mut live, sa, &law, LocalResponseAuditRequest::NotRequested).unwrap();
    reference.respond_locally(&mut cold, sb, &law, LocalResponseAuditRequest::NotRequested).unwrap();
    assert_eq!(reference.continuing_construction(&live, 0).unwrap(), reference.continuing_construction(&cold, 0).unwrap());
    println!("actual_mode_excited nonzero_state=true positive_energy=true complete_later_cold_equal=true");
}


#[test]
fn situated_passive_mode_api_remains_callable_and_held_extension_captures_the_same_ordinary_successor() {
    use holonics::hnn::constitution::response::{LocalResponseLaw, realization::HostLocalResponseArithmetic};
    use holonics::hnn::reference::{CaptureContext, DeclarationReserve, LocalResponseAuditRequest, ModeBirthGate, ModeBirthOutcome, ModeBirthReceipt, ModeBirthReturn};
    // These public types are part of the already committed ModeBirth surface.
    let _: Option<ModeBirthGate> = None;
    let _: Option<ModeBirthReceipt> = None;
    let _: Option<ModeBirthReturn<()>> = None;
    let (reference, field, mut joined, entrance, phases, moment) = train_three();
    let reference = reference.with_material_continuation();
    let mut ordinary = joined.fork_unstaged().unwrap();
    let ordinary_moment = ordinary.reissued(moment).unwrap();
    let material = consumer::passive_candidate(&field, 0).unwrap();
    // Matched finite refusal, not a larger budget or weakened admission gate.
    let mut reserve = DeclarationReserve::allocate(0).unwrap();
    let law = LocalResponseLaw::new(Rat::one(), Rat::one()).unwrap();
    let mut section = reference.situated_section(&mut joined, &moment, &phases).unwrap();
    section.release(&reference, &mut joined, &entrance).unwrap();
    let p = reference.refine(&mut ordinary, &ordinary_moment, &phases).unwrap().0;
    let prepared = reference.prepare_joint_stream_section(&ordinary, p, &entrance).unwrap();
    reference.commit_joint_prediction(&mut ordinary, prepared, &entrance).unwrap();
    let actual = packet(&field, &entrance, &public_bits()[20..24]);
    section.receive_and_compare(&reference, &mut joined, &actual).unwrap();
    actual_return(&reference, &mut ordinary, p, &actual);
    let (staged, _) = reference.compare(&mut ordinary, p, &actual).unwrap();
    let port = reference.reached_mode_port(&joined, section.staged().unwrap(), 0).unwrap();
    let candidate = reference.prepare_reached_mode(&joined, &port, material).unwrap();
    let source = joined.moment(&moment).unwrap().clone();
    let commit = joined.constitution().commit();
    let context = CaptureContext::declare("situated-passive-regression".into(), b"ingress=1 learned=1".to_vec()).unwrap();
    let (awaiting, birth) = section.respond_locally_with_reached_mode_capturable(
        &reference, joined, &candidate, 0, context, &law,
        LocalResponseAuditRequest::NotRequested, false, &mut reserve, &mut HostLocalResponseArithmetic,
    ).unwrap();
    assert!(matches!(birth, ModeBirthOutcome::Held { .. }));
    assert!(!section.progress().learned);
    assert_eq!(awaiting.commit(), commit + 1);
    let image = awaiting.image().unwrap();
    let captured = awaiting.try_capture(|_| Ok::<(), &str>(())).unwrap();
    let (joined, result, ack) = captured.acknowledge(|_| Ok::<(), &str>(())).unwrap();
    section.acknowledge_capture(&ack).unwrap();
    assert!(section.progress().learned);
    let baseline = reference.respond_locally(&mut ordinary, staged, &law, LocalResponseAuditRequest::NotRequested).unwrap();
    assert_eq!(result.response, baseline.response);
    assert_eq!(joined.constitution(), ordinary.constitution());
    assert_eq!(joined.moment(&moment), Some(&source));
    assert!(joined.constitution().ring_resonator(0).is_none());
    assert_eq!(reserve.used_bits(), 0);
    let cold = image.restore(&reference, &field, &Current::at_rest(&field), Constitution::initial(&field, BUDGET).unwrap()).unwrap();
    assert_eq!(reference.continuing_construction(&cold, 0).unwrap(), reference.continuing_construction(&joined, 0).unwrap());
    println!("situated_passive_api retained=true held_extension=ordinary_equal one_commit=true complete_capture=true cold_equal=true");
}
