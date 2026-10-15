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
use holonics::hnn::{Constitution, Current, Encoded, Field};
use holonics::ratio::Rat;
use holonics::ratio::linear::ExactRatMatrix;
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
            reference.close_aeon(resident, &family).unwrap();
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
            reference.close_aeon(resident, &family).unwrap();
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
    let native =
        ResonatorMaterial::of_parametron(field.ring(ring).parametron(), &Rat::zero(), None)
            .unwrap();
    ResonatorMaterial::new(
        ExactRatMatrix::identity(field.ring(ring).width())
            .unwrap()
            .scaled(field.ring(ring).admittance()),
        native.forms().1.clone(),
        native.forms().2.clone(),
        None,
    )
    .unwrap()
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
fn construction_keeps_native_open_handle_guards_and_refuses_corruption_or_conflicting_bases() {
    let (reference, field, _, mut resident, entrance, phases, moment) = setup(true);
    let pending = reference.refine(&mut resident, &moment, &phases).unwrap().0;
    assert!(reference.continuing_construction(&resident, 0).is_err());
    let actual = packet(&field, &entrance, &public_bits()[8..12]);
    actual_return(&reference, &mut resident, pending, &actual);
    let (staged, _) = reference.compare(&mut resident, pending, &actual).unwrap();
    assert!(reference.continuing_construction(&resident, 0).is_err());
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
