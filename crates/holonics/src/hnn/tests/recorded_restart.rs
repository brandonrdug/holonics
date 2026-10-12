//! Ordinary cold continuation after explicitly forgetting a receiving response. The saved
//! primal/recording passage is preserved; historical material columns are deliberately ended.
//! Both controls begin the same new prospective domain on the next actual full-tick Word.

use num_traits::Zero;

use super::{learning, support};
use crate::hnn::chart::Charts;
use crate::hnn::constitution::{CAMPAIGN_ONE_BUDGET, ContinuingState, Lattice};
use crate::hnn::field::{ConstitutionRead, Current, Field};
use crate::hnn::physical::PhysicalReceiver;
use crate::hnn::propagation::Operands;
use crate::hnn::reference::{Reception, RecordingDeclaration, Reference};
use crate::hnn::ring::ResonatorMaterial;
use crate::hnn::wave::MatchedWave;
use crate::hnn::word::variation::VariationBudget;
use crate::hnn::word::{Absorption, EndChange, WordOpening};
use crate::ratio::linear::ExactRatMatrix;
use crate::ratio::{integer, rat};

fn fixture() -> (Field, crate::hnn::Constitution, Current) {
    let field = support::small_field(&[2, 2], vec![support::contact(0, 1, 1, 0)], 1);
    let width = field.ring(0).width();
    let identity = ExactRatMatrix::identity(width).unwrap();
    let channel = ExactRatMatrix::identity(field.contacts()[0].width()).unwrap();
    let theta = learning::generic(&field, 81)
        .with_channel(0, channel.clone(), channel.clone(), channel).unwrap()
        .with_ring_resonator(&field, 0, ResonatorMaterial::new(
            identity.clone(), identity,
            ExactRatMatrix::zero(width, width).unwrap(), None,
        ).unwrap()).unwrap();
    let current = Current::at_rest(&field);
    (field, theta, current)
}

/// The finite fixture's actual retained extent and two sections of work, on its standard
/// declared constitution bit carrier. This is a synthetic law test, not a corpus resource policy.
fn budget(field: &Field, theta: &crate::hnn::Constitution, current: &Current) -> VariationBudget {
    let operands = Operands::at_cut_charted(field, theta, current, &mut Charts::new()).unwrap();
    let shape = EndChange::rest(field, &operands);
    let states = shape.storage.iter().flatten().count()
        + shape.arrivals.iter().flatten().flatten().count()
        + shape.states.iter().flatten().flatten().count()
        + shape.resonators.iter().flatten().flatten().flatten().count();
    let parameters: usize = (0..field.contacts().len()).map(|contact| {
        [theta.contact_storage(contact), theta.contact_stiffness(contact), theta.contact_dissipation(contact)]
            .iter().map(|factor| factor.rows() * factor.columns()).sum::<usize>()
    }).sum();
    let ticks = learning::phases(field, theta, current).junction_steps();
    VariationBudget {
        ratios: states * parameters,
        bits: CAMPAIGN_ONE_BUDGET,
        column_ticks: 2 * ticks * (states + parameters),
    }
}

fn numeric_nonzero(change: &EndChange) -> bool {
    change.storage.iter()
        .chain(change.arrivals.iter().flatten())
        .chain(change.states.iter().flatten())
        .chain(change.resonators.iter().flatten().flatten())
        .flatten().any(|value| !value.is_zero())
}

#[test]
fn explicit_receiving_forgetting_allows_a_primal_recording_restart_with_new_prospective_columns() {
    let (field, theta, current) = fixture();
    let receiver = field.receivers()[0].clone();
    let saved_source = field.sources()[0];
    let steps = learning::phases(&field, &theta, &current).junction_steps();
    let empty = support::encoded(&field, &[]);
    let allowance = budget(&field, &theta, &current);
    let wave = MatchedWave::new(integer(2), field.step().clone(),
        (0..2 * steps).map(|tick| rat(tick as i64 + 1, 7)).collect()).unwrap();
    let mut original = PhysicalReceiver::new(
        &field, theta.clone(), current.clone(), WordOpening::Rest,
    ).unwrap();
    let first = original.communicate_recorded_contact(
        &empty, &receiver, &wave, 0,
        Some(RecordingDeclaration { ring: 0, coordinate: 0, lattice: Some(Lattice::new(32)) }),
        Some(allowance), |_| None,
    ).unwrap();
    assert!(first.closes());
    assert_eq!(first.recording.as_ref().unwrap().ticks(), steps);
    let held = original.resident().held_contact_variation().unwrap();
    let old_reading = held.reading().clone();
    let old_action = held.action();
    let old_linearization = held.linearization();
    assert!(held.columns().iter().any(numeric_nonzero),
        "the discarded response must include an actual historical sensitivity");
    assert!(original.resident().continuing_state(saved_source).is_err(),
        "active J cannot be silently omitted by the ordinary passage save");

    // Ending just the columns is not permission to omit their receiving chart.
    let mut ended_only = original.resident().fork().unwrap();
    assert_eq!(ended_only.end_held_contact_variation(), Some(old_reading.clone()));
    assert!(ended_only.continuing_state(saved_source).is_err());

    let mut live = original.into_resident();
    let material = live.constitution().clone();
    let lift = live.current().clone();
    let carry = live.carried().cloned();
    let recording = live.recording().cloned();
    let error = live.carry_error().cloned();
    let forgotten = live.forget_receiving_response().unwrap();
    assert_eq!(forgotten.chart.as_ref(), Some(&empty));
    assert_eq!(forgotten.variation, Some(old_reading));
    assert_eq!(forgotten.action, Some(old_action));
    assert_eq!(forgotten.linearization, Some(old_linearization));
    assert!(live.held_contact_variation().is_none());
    assert_eq!(live.constitution(), &material);
    assert_eq!(live.current(), &lift);
    assert_eq!(live.carried(), carry.as_ref());
    assert_eq!(live.recording(), recording.as_ref());
    assert_eq!(live.carry_error(), error.as_ref());

    let state = live.continuing_state(saved_source).unwrap();
    let state = ContinuingState::from_text(&state.to_text()).unwrap();
    let reference = Reference::campaign_one().with_reception(Reception::Carry(Absorption::Nothing));
    let cold = reference.mount_continued(&field, &current, theta, &state).unwrap();
    assert_eq!(cold.constitution(), live.constitution());
    assert_eq!(cold.current(), live.current());
    assert_eq!(cold.carried(), live.carried());
    assert_eq!(cold.recording(), live.recording());
    assert!(cold.held_contact_variation().is_none());

    let mut live = PhysicalReceiver::from_resident(&field, live).unwrap();
    let mut cold = PhysicalReceiver::from_resident(&field, cold).unwrap();
    // The first unrun Word initializes zero prospective columns on each current. The earlier
    // response was explicitly discarded; equality here makes no full-J historical claim.
    let next_live = live.communicate_recorded_contact(
        &empty, &receiver, &wave, steps, None, Some(allowance), |_| None,
    ).unwrap();
    let next_cold = cold.communicate_recorded_contact(
        &empty, &receiver, &wave, steps, None, Some(allowance), |_| None,
    ).unwrap();
    assert!(next_live.closes() && next_cold.closes());
    assert_eq!(next_cold.boundary, next_live.boundary);
    assert_eq!(next_cold.opening, next_live.opening);
    assert_eq!(next_cold.word, next_live.word);
    assert_eq!(next_cold.carry, next_live.carry);
    assert_eq!(next_cold.recording, next_live.recording);
    assert_eq!(cold.constitution(), live.constitution());
    let live_j = live.resident().held_contact_variation().unwrap();
    let cold_j = cold.resident().held_contact_variation().unwrap();
    assert_eq!(cold_j.reading(), live_j.reading());
    assert_eq!(live_j.reading().words, 1, "a new domain starts on the next actual Word");
    assert_eq!(live_j.reading().next_tick, 2 * steps);
    assert_eq!(cold_j.coordinates(), live_j.coordinates());
    assert_eq!(cold_j.columns(), live_j.columns());
    assert!(live.resident().continuing_state(saved_source).is_err());
    assert!(cold.resident().continuing_state(saved_source).is_err(),
        "the new prospective future must still be explicitly ended before ordinary saving");
}
