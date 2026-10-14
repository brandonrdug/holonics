use super::super::*;
use super::*;
use crate::hnn::chart::Charts;
use crate::hnn::constitution::{
    CAMPAIGN_ONE_BUDGET, Carrier, ContactCandidateScope, Family, JointDeltaUncertainty, Lattice,
    Locus,
};
use crate::hnn::encoding::{BoundaryIncidence, DrivenEntrance};
use crate::hnn::field::{ContactDeclaration, CribDeclaration, FieldDeclaration, RingDeclaration};
use crate::hnn::ring::ResonatorMaterial;
use crate::hnn::physical::PhysicalReceiver;
use crate::hnn::physical::contact::ContactObservation;
use crate::hnn::reference::RecordingDeclaration;
use crate::hnn::wave::MatchedWave;
use crate::hnn::word::variation::{
    ContactCoordinate, ContactVariationAction, EndChange, HeldContactVariation, Operands,
    VariationBudget, Word, coordinate_forms, gain,
};
use crate::ratio::{Rat, integer, rat};
use num_traits::{Signed, Zero};
use std::sync::Arc;

// Reuse the accepted recorded-medium fixture and its native source/recording opening.
// The pressure warm Word below is exactly the first Word of
// recorded_lattice_tests::two_recorded_lattice_words_pair_total_and_carried_columns_with_independent_transposes.
fn fixture() -> (Field, Constitution, Current) {
    super::super::recorded_lattice_tests::fixture()
}

#[test]
fn finite_center_mesh_uses_signed_native_ties_up_rounding() {
    // Exercise the same dyadic carrier law used by a declared native lattice, including the
    // negative half-boundaries where truncation toward zero would silently violate the error
    // bound.  The exact acceptance is |v - Q(v)| <= unit/2, with ties resolved upward.
    let lattice = Lattice::new(3);
    let unit = lattice.unit();
    let epsilon = rat(1, 1 << 20);
    let cases = [
        (-&unit, -&unit),
        (-integer(2) * &unit, -integer(2) * &unit),
        (-&unit / integer(2), Rat::zero()),
        (-&unit / integer(2) - &epsilon, -&unit),
        (-&unit / integer(2) + &epsilon, Rat::zero()),
        (-integer(3) * &unit / integer(2), -&unit),
        (-integer(3) * &unit / integer(2) - &epsilon, -integer(2) * &unit),
        (-integer(3) * &unit / integer(2) + &epsilon, -&unit),
        (&unit / integer(2), unit.clone()),
        (&unit / integer(2) - &epsilon, Rat::zero()),
        (&unit / integer(2) + &epsilon, unit.clone()),
        (integer(3) * &unit / integer(2), integer(2) * &unit),
    ];
    for (value, expected) in cases {
        let center = nearest_to_mesh(&value, &unit);
        assert_eq!(center, expected, "native ties-up quantization of {value}");
        assert!(lattice.contains(&center));
        assert!((&value - center).abs() <= &unit / integer(2));
    }
}

#[test]
fn finite_radius_mesh_rounds_nonnegative_error_outward() {
    let lattice = Lattice::new(3);
    let unit = lattice.unit();
    let epsilon = rat(1, 1 << 20);
    for value in [
        Rat::zero(),
        &unit - &epsilon,
        unit.clone(),
        &unit + &epsilon,
        integer(2) * &unit + &epsilon,
    ] {
        let radius = ceil_to_mesh(&value, &unit);
        assert!(lattice.contains(&radius));
        assert!(radius >= value);
        assert!(radius - value < unit);
    }
}

fn recorded_word<'a>(field: &'a Field, theta: &Constitution, current: &Current) -> Word<'a> {
    super::super::recorded_lattice_tests::word(field, theta, current)
}

fn fresh_sparse_native_comparison(
    field: &Field,
    theta: &Constitution,
    current: &Current,
    source: Arc<crate::hnn::moment::SourceMoment>,
) -> (crate::hnn::word::continuation::ContactCut, crate::hnn::port::Deposit) {
    let mut word = recorded_word(field, theta, current);
    let support = word.change().unwrap().support(field);
    word.native_source = Some((theta.clone(), current.clone(), source, support));
    let ops = word.operands().clone().unsplit().unwrap();
    let receiver = field.receivers()[0].clone();
    let phases = ReceivingPhases::declare(field, theta, current, &receiver).unwrap();
    let ticks = phases.junction_steps();
    let mut declared = finite_budget(&word, &phases, ticks * 2, true);
    let parameters = parameter_coordinates(&word);
    let state_coordinates = values(&word.change().unwrap()).count();
    declared.column_ticks = (2 * parameters + state_coordinates) * ticks * 2;
    let exact = HeldContactVariation::begin_on_word(
        &word,
        declared,
        ContactVariationAction::RealizedFactorTranslation,
    )
    .unwrap();
    let opening = exact.opened(&word).unwrap();
    let state_unit = word.operands().lattice().unwrap().transient().unit();
    let state_quantum = super::super::dual_scales(&ops, &opening[0])
        .into_iter()
        .map(|scale| &state_unit * scale)
        .collect::<Vec<_>>();
    let raw_basis_units = exact
        .coordinates()
        .iter()
        .map(|coordinate| theta.lattice(Locus::Channel(coordinate.contact)).unwrap().unit())
        .collect::<Vec<_>>();
    let envelopes = finite_future_envelopes(
        &ops,
        &opening,
        &state_quantum,
        &raw_basis_units,
        &rat(1, 1),
        ticks * 2,
        Some(0),
    );
    let held = exact
        .with_finite_error_future(
            &word,
            state_quantum,
            raw_basis_units,
            rat(1, 1),
            envelopes,
            Some(0),
        )
        .unwrap();
    let port = word.operands().resonators()[0].as_ref().unwrap();
    let wave = MatchedWave::new(
        port.admittance().clone(),
        port.hop().clone(),
        (0..ticks).map(|tick| rat((3 * tick as i64) % 7 - 3, 8)).collect(),
    )
    .unwrap();
    let (next, run) = held
        .run_recorded_with_station_response(
            &mut word,
            &opening,
            &phases,
            held.station_response_budget(),
            &wave,
            0,
        )
        .unwrap();
    let carry = word.reception_end().unwrap();
    let recording = word.recording_carry().unwrap();
    let nothing = carry
        .change
        .storage
        .iter()
        .map(|storage| vec![Rat::zero(); storage.len()])
        .collect::<Vec<_>>();
    let mut later = Word::continuing_recorded(
        field,
        word.operands().clone(),
        &carry.change,
        &nothing,
        &recording,
    )
    .unwrap();
    later.native_source = word.native_source.clone();
    let opened = next.opened(&later).unwrap();
    let completed = next
        .run_recorded_free_with_station_response_preserving(
            &mut later,
            &opened,
            &phases,
            next.station_response_budget(),
        )
        .unwrap();
    let run = completed.response.unwrap();
    let targets = crate::hnn::tests::support::encoded(field, &[0, 1]);
    let comparison = later
        .compare_contacts_held(
            0,
            &targets,
            &[true, true],
            &completed.next,
            &opened,
            run,
            completed.next.reading().clone(),
        )
        .unwrap();
    comparison.reaction.unwrap()
}

fn raw_contact_family_moves(field: &Field, before: &Constitution, after: &Constitution) -> usize {
    (0..field.contacts().len())
        .map(|contact| {
            super::super::factors(before, contact)
                .into_iter()
                .zip(super::super::factors(after, contact))
                .filter(|(old, new)| old.subtract(new).unwrap().entries().iter().any(|entry| !entry.is_zero()))
                .count()
        })
        .sum()
}

fn raw_receiver_moves(before: &Constitution, after: &Constitution, receiver: usize) -> bool {
    before
        .receiving_map(receiver)
        .unwrap()
        .subtract(after.receiving_map(receiver).unwrap())
        .unwrap()
        .entries()
        .iter().any(|entry| !entry.is_zero())
}

fn native_recorded_word<'a>(
    field: &'a Field,
    theta: &Constitution,
    current: &Current,
) -> (Word<'a>, Charts, crate::hnn::propagation::PreparedOperands) {
    let mut charts = Charts::new();
    let mut prepared = crate::hnn::propagation::PreparedOperands::default();
    let source = Arc::new(
        crate::hnn::moment::SourceMoment::open_with(field, current, theta).unwrap(),
    );
    let (word, _) = Word::open_source_received_recorded_point_prepared(
        field,
        theta,
        current,
        source,
        &mut charts,
        &crate::hnn::word::WordOpening::Rest,
        crate::hnn::word::RecordingOpening::Bind {
            ring: 0,
            coordinate: 0,
            lattice: Some(Lattice::new(32)),
        },
        &mut prepared,
    )
    .unwrap();
    (word, charts, prepared)
}

fn continue_native_recorded_word<'a>(
    field: &'a Field,
    theta: &Constitution,
    current: &Current,
    previous: &Word<'a>,
    charts: &mut Charts,
    prepared: &mut crate::hnn::propagation::PreparedOperands,
) -> Word<'a> {
    let carry = previous.reception_end().unwrap();
    let recording = previous.recording_carry().unwrap();
    let source = previous.native_source.as_ref().unwrap().2.clone();
    Word::continue_source_received_recorded_prepared(
        field, theta, current, source, charts, &carry, &recording, prepared,
    )
    .unwrap()
    .0
}

fn parameter_coordinates(word: &Word<'_>) -> usize {
    let theta = &word.native_source.as_ref().unwrap().0;
    (0..word.field.contacts().len())
        .map(|contact| {
            factors(theta, contact)
                .iter()
                .map(|factor| factor.rows() * factor.columns())
                .sum::<usize>()
        })
        .sum()
}

fn budget(
    word: &Word<'_>,
    phases: &crate::hnn::receiving::ReceivingPhases,
    ticks: usize,
) -> VariationBudget {
    let state_coordinates = values(&word.change().unwrap()).count();
    let parameters = parameter_coordinates(word);
    VariationBudget {
        ratios: (parameters * state_coordinates)
            .max((parameters + state_coordinates) * phases.aperture() * 4),
        bits: CAMPAIGN_ONE_BUDGET * (ticks.max(1) as u64),
        column_ticks: parameters * ticks,
    }
}

fn finite_budget(
    word: &Word<'_>,
    phases: &crate::hnn::receiving::ReceivingPhases,
    ticks: usize,
    with_station_response: bool,
) -> VariationBudget {
    let mut declared = budget(word, phases, ticks);
    let parameters = parameter_coordinates(word);
    let state_coordinates = values(&word.change().unwrap()).count();
    let finite_policy_extent = 6 * (parameters * state_coordinates)
        + state_coordinates
        + parameters
        + 1;
    let station_extent = if with_station_response {
        let receiving_rows = word.native_source.as_ref().unwrap().0
            .receiving_map(phases.ring()).unwrap().rows();
        phases.aperture() * receiving_rows * (2 * parameters + state_coordinates)
    } else {
        0
    };
    declared.ratios = declared
        .ratios
        .max(finite_policy_extent)
        .max(station_extent);
    declared
}

fn advance_exact_oracle(
    field: &Field,
    theta: &Constitution,
    tick: &ExecutedTick<'_>,
    oracle: &mut [EndChange],
    coordinates: &[ContactCoordinate],
) -> Result<(), HnnError> {
    let operands = tick.operands.clone().unsplit()?;
    for (coordinate, column) in coordinates.iter().zip(oracle) {
        let forms = coordinate_forms(field, theta, coordinate)?;
        *column = tick.contact_variation_on(&operands, column, coordinate.contact, &forms)?;
    }
    Ok(())
}

fn absolute_conditional_map(
    ops: &Operands,
    shape: &EndChange,
    clock: usize,
    recorded: Option<usize>,
) -> Vec<Vec<Rat>> {
    let dimension = values(shape).count();
    let phases = ops
        .resonators()
        .iter()
        .map(|resonator| {
            resonator
                .as_ref()
                .map(|resonator| resonator.phase_at(clock.saturating_sub(1)))
        })
        .collect::<Vec<_>>();
    let mut rows = vec![vec![Rat::zero(); dimension]; dimension];
    for column in 0..dimension {
        let mut basis = shape.clone();
        basis.resonator_phases = phases.clone();
        for value in rebase::values_mut(&mut basis) {
            *value = Rat::zero();
        }
        *rebase::values_mut(&mut basis).nth(column).unwrap() = integer(1);
        let image = crate::hnn::prediction::physical_signed_tick_driven(
            ops, &basis, clock, None, recorded,
        )
        .unwrap();
        assert_eq!(values(&image).count(), dimension);
        for (row, value) in rows.iter_mut().zip(values(&image)) {
            row[column] = value.abs();
        }
    }
    rows
}

fn finite_future_envelopes(
    ops: &Operands,
    opening: &[EndChange],
    state_quantum: &[Rat],
    raw_basis_units: &[Rat],
    differential_grain: &Rat,
    clocks: usize,
    recording_ring: Option<usize>,
) -> Vec<EndChange> {
    let dimension = values(&opening[0]).count();
    assert_eq!(state_quantum.len(), dimension);
    let mut envelopes = Vec::with_capacity(opening.len());
    for (column, initial) in opening.iter().enumerate() {
        let recording_mask = recording_ring.map(|ring| recording_fiber_mask(initial, ring));
        let mesh = state_quantum
            .iter()
            .map(|quantum| differential_grain * quantum / &raw_basis_units[column])
            .collect::<Vec<_>>();
        let exact = values(initial).cloned().collect::<Vec<_>>();
        let center = exact
            .iter()
            .zip(&mesh)
            .map(|(value, unit)| nearest_to_mesh(value, unit))
            .collect::<Vec<_>>();
        let mut radius = exact
            .iter()
            .zip(&center)
            .zip(&mesh)
            .map(|((value, rounded), unit)| ceil_to_mesh(&(value - rounded).abs(), unit))
            .collect::<Vec<_>>();
        let mut maximum = radius.clone();
        for clock in 1..=clocks {
            let template = initial.clone();
            let map = absolute_conditional_map(ops, &template, clock, recording_ring);
            // A center rounding contributes at most half a cell; outward radius rounding costs
            // less than one cell.  The actual recorded resonator coordinates are an immutable
            // zero material/error fibre: the autonomous block is retained, but there is no
            // propagated error inflow or quantization defect on this admitted subspace.
            radius = (0..dimension)
                .map(|row| {
                    if recording_mask
                        .as_ref()
                        .is_some_and(|mask| !mask[row].is_zero())
                    {
                        let mapped: Rat = map[row]
                            .iter()
                            .zip(&radius)
                            .map(|(coefficient, error)| coefficient * error)
                            .sum();
                        assert!(radius[row].is_zero());
                        assert!(mapped.is_zero(), "the actual recorded invariant subspace has no radius inflow");
                        return Rat::zero();
                    }
                    let mapped: Rat = map[row]
                        .iter()
                        .zip(&radius)
                        .map(|(coefficient, error)| coefficient * error)
                        .sum();
                    ceil_to_mesh(&(mapped + &mesh[row] / integer(2) + &mesh[row]), &mesh[row])
                })
                .collect();
            for (maximum, error) in maximum.iter_mut().zip(&radius) {
                if error > maximum {
                    *maximum = error.clone();
                }
            }
        }
        let mut envelope = super::super::zeroed(initial);
        for (slot, bound) in rebase::values_mut(&mut envelope).zip(maximum) {
            *slot = bound;
        }
        // The immutable recording fibre carries no contact-material uncertainty.
        if let Some(ring) = recording_ring {
            if let Some(Some([u, w])) = envelope.resonators.get(ring) {
                assert!(u.iter().chain(w).all(Rat::is_zero));
            }
        }
        envelopes.push(envelope);
    }
    envelopes
}

fn recording_fiber_mask(shape: &EndChange, ring: usize) -> Vec<Rat> {
    let mut mask = super::super::zeroed(shape);
    if let Some(Some([u, w])) = mask.resonators.get_mut(ring) {
        u.fill(integer(1));
        w.fill(integer(1));
    }
    values(&mask).cloned().collect()
}

fn run_recorded_and_compare(theta: Constitution, free: bool) -> HeldContactVariation {
    let (field, _, current) = fixture();
    let mut word = recorded_word(&field, &theta, &current);
    let ops = word.operands().clone();
    let phases = ReceivingPhases::declare(&field, &theta, &current, &field.receivers()[0]).unwrap();
    let ticks = phases.junction_steps();
    let warm_ticks = if free { phases.junction_steps() } else { 0 };
    let held = HeldContactVariation::begin_on_word(
        &word,
        budget(&word, &phases, ticks + warm_ticks),
        ContactVariationAction::RealizedFactorTranslation,
    )
    .unwrap();
    let opened = held.opened(&word).unwrap();
    let mut oracle = opened.clone();
    let coordinates = held.coordinates().to_vec();
    let prior_operator_key = std::cell::RefCell::new(None);
    let operator_key_transitions = std::cell::Cell::new(0usize);
    let mut observe = |tick: &ExecutedTick<'_>, decoded: &[EndChange]| {
        assert_eq!(
            decoded,
            oracle.as_slice(),
            "decoded N/D column at each actual conditional tick"
        );
        let input_phases = ops
            .resonators()
            .iter()
            .map(|resonator| {
                resonator
                    .as_ref()
                    .map(|r| r.phase_at(tick.clock.saturating_sub(1)))
            })
            .collect::<Vec<_>>();
        let output_phases = tick
            .resonators
            .iter()
            .map(|point| point.as_ref().map(|point| point.phase))
            .collect::<Vec<_>>();
        let key = (input_phases, output_phases, tick.recorded);
        let mut prior = prior_operator_key.borrow_mut();
        if prior.as_ref() != Some(&key) {
            operator_key_transitions.set(operator_key_transitions.get() + 1);
        }
        *prior = Some(key);
        drop(prior);
        advance_exact_oracle(&field, &theta, tick, &mut oracle, &coordinates)
    };

    let mut warm_operator_key_transitions = 0;
    let next = if free {
        // A cold free continuation carries zero J and no incident motion. First execute one
        // declared complete supplied-pressure Word, then continue its canonical primal/recording/J carry
        // under free termination so the free-tick oracle exercises the nonzero carried column.
        let port = word.operands().resonators()[0].as_ref().unwrap();
        let warm_wave = MatchedWave::new(
            port.admittance().clone(),
            port.hop().clone(),
            (0..warm_ticks).map(|t| rat((3 * t as i64) % 7 - 3, 8)).collect(),
        )
        .unwrap();
        let warm = held
            .run_recorded_live(&mut word, &warm_wave, 0, warm_ticks, &opened, &mut observe)
            .unwrap();
        assert!(
            warm.columns()
                .iter()
                .flat_map(values)
                .any(|value| !value.is_zero())
        );
        warm_operator_key_transitions = operator_key_transitions.get();

        let carry = word.reception_end().unwrap();
        let recording = word.recording_carry().unwrap();
        let nothing = carry
            .change
            .storage
            .iter()
            .map(|wave| vec![Rat::zero(); wave.len()])
            .collect::<Vec<_>>();
        let mut later = Word::continuing_recorded(
            &field,
            word.operands().clone(),
            &carry.change,
            &nothing,
            &recording,
        )
        .unwrap();
        later.native_source = word.native_source.clone();
        let later_opened = warm.opened(&later).unwrap();
        prior_operator_key.replace(None);
        operator_key_transitions.set(0);
        let continued = warm
            .run_recorded_free_live(&mut later, ticks, &later_opened, &mut observe)
            .unwrap();
        assert_eq!(
            later.recording_carry().unwrap().ticks(),
            warm_ticks + ticks,
            "free continuation carries the supplied-pressure clock"
        );
        assert!(
            later
                .recording
                .as_ref()
                .unwrap()
                .ticks
                .iter()
                .all(|tick| tick.incident.is_zero())
        );
        assert!(
            later
                .field_balances()
                .unwrap()
                .iter()
                .all(|balance| balance.closes())
        );
        continued
    } else {
        let port = word.operands().resonators()[0].as_ref().unwrap();
        let wave = MatchedWave::new(
            port.admittance().clone(),
            port.hop().clone(),
            (0..ticks).map(|t| rat((3 * t as i64) % 7 - 3, 8)).collect(),
        )
        .unwrap();
        let pressured = held
            .run_recorded_live(&mut word, &wave, 0, ticks, &opened, &mut observe)
            .unwrap();
        assert_eq!(word.recording_carry().unwrap().ticks(), ticks);
        assert!(
            word.recording
                .as_ref()
                .unwrap()
                .ticks
                .iter()
                .any(|tick| !tick.incident.is_zero())
        );
        assert!(
            word.field_balances()
                .unwrap()
                .iter()
                .all(|balance| balance.closes())
        );
        pressured
    };

    drop(observe);
    assert_eq!(
        next.columns(),
        oracle,
        "the full decoded column equals the exact Rat tick oracle"
    );
    assert!(
        next.columns()
            .iter()
            .flat_map(values)
            .any(|value| !value.is_zero())
    );
    assert!(next.reading().operator_basis_evaluations > 0);
    assert!(next.reading().operator_cache_bits_peak > 0);
    assert_eq!(
        next.reading().operator_basis_evaluations,
        (warm_operator_key_transitions + operator_key_transitions.get())
            * next.reading().state_coordinates,
        "the one-point cache compiles each actual adjacent key transition exactly once"
    );
    next
}

#[test]
fn decoded_columns_equal_the_exact_oracle_through_pressure_and_free_conditional_ticks() {
    let (_, theta, _) = fixture();
    run_recorded_and_compare(theta.clone(), false);
    run_recorded_and_compare(theta, true);
}

#[test]
fn finite_recorded_columns_enclose_the_exact_oracle_at_every_actual_tick() {
    let (field, theta, current) = fixture();
    let mut word = recorded_word(&field, &theta, &current);
    let ops = word.operands().clone().unsplit().unwrap();
    let phases = ReceivingPhases::declare(&field, &theta, &current, &field.receivers()[0]).unwrap();
    let ticks = phases.junction_steps();
    let budget = finite_budget(&word, &phases, ticks * 2, false);
    let exact = HeldContactVariation::begin_on_word(
        &word,
        budget,
        ContactVariationAction::RealizedFactorTranslation,
    )
    .unwrap();
    let opening = exact.opened(&word).unwrap();
    let state_unit = word.operands().lattice().unwrap().transient().unit();
    let state_quantum = super::super::dual_scales(&ops, &opening[0])
        .into_iter()
        .map(|scale| &state_unit * scale)
        .collect::<Vec<_>>();
    // Each ContactCoordinate uses the declared native lattice unit of its contact factor.
    let raw_basis_units = exact
        .coordinates()
        .iter()
        .map(|coordinate| theta.lattice(Locus::Channel(coordinate.contact)).unwrap().unit())
        .collect::<Vec<_>>();
    let envelopes = finite_future_envelopes(
        &ops,
        &opening,
        &state_quantum,
        &raw_basis_units,
        &rat(1, 1),
        ticks * 2,
        Some(0),
    );
    let held = exact
        .with_finite_error_future(
            &word,
            state_quantum.clone(),
            raw_basis_units.clone(),
            rat(1, 1),
            envelopes.clone(),
            Some(0),
        )
        .unwrap();
    let coordinates = held.coordinates().to_vec();
    let recorded_fiber = recording_fiber_mask(&opening[0], 0);
    assert!(recorded_fiber.iter().any(|coordinate| !coordinate.is_zero()));
    let mesh = coordinates
        .iter()
        .enumerate()
        .map(|(index, _)| state_quantum.iter().map(|unit| unit / &raw_basis_units[index]).collect::<Vec<_>>())
        .collect::<Vec<_>>();
    let expected_centers = std::cell::RefCell::new(held.columns());
    let radii = std::cell::RefCell::new(held.column_radii());
    let oracle_state = std::cell::RefCell::new(opening);
    let initial_centers = expected_centers.borrow();
    let initial_oracle = oracle_state.borrow();
    let initial_radii = radii.borrow();
    for (index, (actual, expected)) in initial_centers.iter().zip(initial_oracle.iter()).enumerate() {
        for ((center, exact), radius) in values(actual).zip(values(expected)).zip(&initial_radii[index]) {
            assert!((center - exact).abs() <= radius.clone());
        }
    }
    drop(initial_radii);
    drop(initial_oracle);
    drop(initial_centers);
    let port = word.operands().resonators()[0].as_ref().unwrap();
    let wave = MatchedWave::new(
        port.admittance().clone(),
        port.hop().clone(),
        (0..ticks).map(|t| rat((3 * t as i64) % 7 - 3, 8)).collect(),
    )
    .unwrap();
    let mut observe = |tick: &ExecutedTick<'_>, decoded: &[EndChange]| {
        let expected_view = expected_centers.borrow();
        let radii_view = radii.borrow();
        let oracle_view = oracle_state.borrow();
        assert_eq!(decoded, expected_view.as_slice(), "the packed center is the predicted current tick state");
        let map = absolute_conditional_map(&ops, &decoded[0], tick.clock, tick.recorded);
        let mut next_centers = decoded.to_vec();
        let mut next_radii = Vec::with_capacity(coordinates.len());
        for (index, (coordinate, current)) in coordinates
            .iter()
            .zip(decoded)
            .enumerate()
        {
            let current_radius = &radii_view[index];
            for ((center, exact_value), radius) in values(current)
                .zip(values(&oracle_view[index]))
                .zip(current_radius)
            {
                assert!(
                    (center - exact_value).abs() <= radius.clone(),
                    "the current state at conditional tick {} lies in its exact-oracle enclosure",
                    tick.clock
                );
            }
            let forms = coordinate_forms(&field, &theta, coordinate)?;
            let exact_step = tick.contact_variation_on(
                &ops,
                current,
                coordinate.contact,
                &forms,
            )?;
            let unit = &mesh[index];
            let rounded_next = super::super::rebase::values_mut(&mut next_centers[index])
                .zip(values(&exact_step))
                .zip(unit)
                .map(|((center, exact_value), mesh)| {
                    *center = nearest_to_mesh(exact_value, mesh);
                    (exact_value - &*center).abs()
                })
                .collect::<Vec<_>>();
            next_centers[index].resonator_phases = super::executed_phases(tick);
            let radius = (0..values(current).count())
                .map(|row| {
                    let mapped: Rat = map[row]
                        .iter()
                        .zip(current_radius)
                        .map(|(coefficient, error)| coefficient * error)
                        .sum();
                    ceil_to_mesh(&(mapped + &rounded_next[row]), &unit[row])
                })
                .collect::<Vec<_>>();
            for ((mask, radius), center) in recorded_fiber
                .iter()
                .zip(&radius)
                .zip(values(&next_centers[index]))
            {
                if !mask.is_zero() {
                    assert!(radius.is_zero(), "recording fibre radius remains zero");
                    assert!(center.is_zero(), "recording fibre has no material tangent");
                }
            }
            for (bound, error) in values(&envelopes[index]).zip(&radius) {
                assert!(error <= bound, "the actual Word stays inside its derived finite future");
            }
            next_radii.push(radius);
        }
        drop(oracle_view);
        drop(radii_view);
        drop(expected_view);
        let mut oracle = oracle_state.borrow_mut();
        advance_exact_oracle(&field, &theta, tick, &mut oracle, &coordinates)?;
        drop(oracle);
        *expected_centers.borrow_mut() = next_centers;
        *radii.borrow_mut() = next_radii;
        Ok(())
    };
    let finite_opening = held.opened(&word).unwrap();
    let warm = held
        .run_recorded_live(&mut word, &wave, 0, ticks, &finite_opening, &mut observe)
        .unwrap();
    assert!(word.recording.as_ref().unwrap().ticks.iter().any(|tick| !tick.incident.is_zero()));
    assert_eq!(warm.columns(), *expected_centers.borrow());
    assert_eq!(warm.column_radii(), *radii.borrow());

    let carry = word.reception_end().unwrap();
    let recording = word.recording_carry().unwrap();
    let nothing = carry
        .change
        .storage
        .iter()
        .map(|wave| vec![Rat::zero(); wave.len()])
        .collect::<Vec<_>>();
    let mut later = Word::continuing_recorded(
        &field,
        word.operands().clone(),
        &carry.change,
        &nothing,
        &recording,
    )
    .unwrap();
    later.native_source = word.native_source.clone();
    let later_opened = warm.opened(&later).unwrap();
    let continued = warm
        .run_recorded_free_live(&mut later, ticks, &later_opened, &mut observe)
        .unwrap();
    drop(observe);
    assert!(later.recording.as_ref().unwrap().ticks.iter().all(|tick| tick.incident.is_zero()));
    assert_eq!(later.recording_carry().unwrap().ticks(), ticks * 2);
    assert!(later.field_balances().unwrap().iter().all(|balance| balance.closes()));
    assert_eq!(continued.columns(), *expected_centers.borrow());
    assert_eq!(continued.column_radii(), *radii.borrow());
    assert!(continued.column_radii().iter().flatten().any(|radius| !radius.is_zero()));
    assert_eq!(continued.columns().len(), coordinates.len());
}

#[test]
fn joint_delta_uncertainty_refuses_empty_or_mismatched_native_shapes() {
    let locus = Locus::Channel(0);
    let family = Family::Factor(0);
    assert!(JointDeltaUncertainty::new(locus, family, [0, 1], vec![]).is_err());
    assert!(JointDeltaUncertainty::new(locus, family, [1, 1], vec![]).is_err());
    assert!(JointDeltaUncertainty::new(locus, family, [1, 1], vec![rat(-1, 7)]).is_err());
    assert!(JointDeltaUncertainty::new(locus, family, [1, 1], vec![rat(0, 1)]).is_ok());
}

#[test]
fn finite_future_shape_refusal_leaves_the_actual_word_and_columns_unchanged() {
    let (field, theta, current) = fixture();
    let word = recorded_word(&field, &theta, &current);
    let phases = ReceivingPhases::declare(&field, &theta, &current, &field.receivers()[0]).unwrap();
    let held = HeldContactVariation::begin_on_word(
        &word,
        budget(&word, &phases, phases.junction_steps()),
        ContactVariationAction::RealizedFactorTranslation,
    )
    .unwrap();
    let before_columns = held.columns();
    let before_reading = held.reading().clone();
    let before_word = word.change().unwrap();
    let before_recording = word.recording_carry().unwrap();
    let opening = held.opened(&word).unwrap();
    let ops = word.operands().clone().unsplit().unwrap();
    let base_unit = word.operands().lattice().unwrap().transient().unit();
    let state_quantum = super::super::dual_scales(&ops, &opening[0])
        .into_iter()
        .map(|scale| &base_unit * scale)
        .collect::<Vec<_>>();
    let raw_basis_units = held
        .coordinates()
        .iter()
        .map(|coordinate| theta.lattice(Locus::Channel(coordinate.contact)).unwrap().unit())
        .collect::<Vec<_>>();
    let envelopes = opening
        .iter()
        .map(super::super::zeroed)
        .collect::<Vec<_>>();
    let mut wrong_shape = raw_basis_units.clone();
    wrong_shape.pop();
    assert!(
        held.clone()
            .with_finite_error_future(
                &word,
                state_quantum,
                wrong_shape,
                rat(1, 1),
                envelopes,
                Some(0),
            )
            .is_err()
    );
    assert_eq!(held.columns(), before_columns);
    assert_eq!(held.reading(), &before_reading);
    assert_eq!(word.change().unwrap(), before_word);
    assert_eq!(word.recording_carry().unwrap(), before_recording);
    assert_eq!(word.ticks(), 0);
}

#[test]
fn two_matrix_observer_budget_keeps_the_finite_j_for_a_later_full_station_read() {
    let (field, theta, current) = fixture();
    let mut word = recorded_word(&field, &theta, &current);
    let ops = word.operands().clone().unsplit().unwrap();
    let phases = ReceivingPhases::declare(&field, &theta, &current, &field.receivers()[0]).unwrap();
    let ticks = phases.junction_steps();
    let parameters = parameter_coordinates(&word);
    let state_coordinates = values(&word.change().unwrap()).count();
    let apertures = phases.aperture();
    let mut declared = finite_budget(&word, &phases, ticks * 2, true);
    // The same declaration covers the initial J-only passage and the later full observer path:
    // P J columns + (2P + S) columns at the later station return.  No limit is raised after work.
    declared.column_ticks = (3 * parameters + state_coordinates) * ticks;
    let exact = HeldContactVariation::begin_on_word(
        &word,
        declared,
        ContactVariationAction::RealizedFactorTranslation,
    )
    .unwrap();
    let opening = exact.opened(&word).unwrap();
    let state_unit = word.operands().lattice().unwrap().transient().unit();
    let state_quantum = super::super::dual_scales(&ops, &opening[0])
        .into_iter()
        .map(|scale| &state_unit * scale)
        .collect::<Vec<_>>();
    let raw_basis_units = exact
        .coordinates()
        .iter()
        .map(|coordinate| theta.lattice(Locus::Channel(coordinate.contact)).unwrap().unit())
        .collect::<Vec<_>>();
    let envelopes = finite_future_envelopes(
        &ops,
        &opening,
        &state_quantum,
        &raw_basis_units,
        &rat(1, 1),
        ticks * 2,
        Some(0),
    );
    let held = exact
        .with_finite_error_future(
            &word,
            state_quantum,
            raw_basis_units,
            rat(1, 1),
            envelopes,
            Some(0),
        )
        .unwrap();
    let port = word.operands().resonators()[0].as_ref().unwrap();
    let wave = MatchedWave::new(
        port.admittance().clone(),
        port.hop().clone(),
        (0..ticks).map(|t| rat((3 * t as i64) % 7 - 3, 8)).collect(),
    )
    .unwrap();
    let finite_opened = held.opened(&word).unwrap();
    let mut blind_word = recorded_word(&field, &theta, &current);
    let mut refused_word = recorded_word(&field, &theta, &current);
    let blind = held
        .run_recorded_live(&mut blind_word, &wave, 0, ticks, &finite_opened, |_, _| Ok(()))
        .unwrap();
    let old_two_matrix_extent = (parameters + state_coordinates) * apertures;
    let required_three_matrix_extent = (2 * parameters + state_coordinates) * apertures;
    assert!(old_two_matrix_extent < required_three_matrix_extent);
    let budget_limited = held
        .run_recorded_with_station_response_preserving(
            &mut refused_word,
            &finite_opened,
            &phases,
            gain::StationResponseBudget {
                ratios: old_two_matrix_extent,
                bits: held.station_response_budget().bits,
            },
            &wave,
            0,
        )
        .unwrap();
    assert!(matches!(
        budget_limited.response,
        Err(HnnError::Unadmitted {
            reason: "the realized response exceeds its predeclared transient matrix extent",
        })
    ));
    assert!(refused_word.station_execution_issuance().is_none());
    assert_eq!(refused_word.reception_end().unwrap(), blind_word.reception_end().unwrap());
    assert_eq!(refused_word.recording_carry().unwrap(), blind_word.recording_carry().unwrap());
    assert_eq!(refused_word.field_balances().unwrap(), blind_word.field_balances().unwrap());
    assert_eq!(refused_word.ticks(), ticks);
    assert_eq!(budget_limited.next.columns(), blind.columns());
    assert_eq!(budget_limited.next.column_radii(), blind.column_radii());
    assert_eq!(budget_limited.next.reading(), blind.reading());
    assert!(budget_limited.next.column_radii().iter().flatten().any(|radius| !radius.is_zero()));
    assert!(budget_limited.next.columns().iter().flat_map(values).any(|value| !value.is_zero()));

    let carry = refused_word.reception_end().unwrap();
    let recording = refused_word.recording_carry().unwrap();
    let nothing = carry
        .change
        .storage
        .iter()
        .map(|wave| vec![Rat::zero(); wave.len()])
        .collect::<Vec<_>>();
    let mut later = Word::continuing_recorded(
        &field,
        refused_word.operands().clone(),
        &carry.change,
        &nothing,
        &recording,
    )
    .unwrap();
    later.native_source = refused_word.native_source.clone();
    let later_opening = budget_limited.next.opened(&later).unwrap();
    let completed = budget_limited
        .next
        .run_recorded_free_with_station_response_preserving(
            &mut later,
            &later_opening,
            &phases,
            budget_limited.next.station_response_budget(),
        )
        .unwrap();
    let run = completed.response.expect("the declared three-matrix budget admits the later observer");
    assert_eq!(later.recording_carry().unwrap().ticks(), ticks * 2);
    assert!(later.recording.as_ref().unwrap().ticks.iter().all(|tick| tick.incident.is_zero()));
    assert!(later.field_balances().unwrap().iter().all(|balance| balance.closes()));
    let targets = crate::hnn::tests::support::encoded(&field, &[0, 1]);
    let comparison = later
        .compare_contacts_held(
            0,
            &targets,
            &[true, true],
            &completed.next,
            &later_opening,
            run,
            completed.next.reading().clone(),
        )
        .unwrap();
    assert!(comparison.total_radius.iter().any(|radius| !radius.is_zero()));
    assert!(comparison.reaction.is_some(), "the actual later station can issue its finite material return");
}

#[test]
fn no_score_keeps_the_finite_future_for_a_later_nonzero_station_return() {
    let (field, theta, current) = fixture();
    let mut word = recorded_word(&field, &theta, &current);
    let ops = word.operands().clone().unsplit().unwrap();
    let phases = ReceivingPhases::declare(&field, &theta, &current, &field.receivers()[0]).unwrap();
    let ticks = phases.junction_steps();
    let mut held_budget = finite_budget(&word, &phases, ticks * 3, true);
    let exact_parameters = parameter_coordinates(&word);
    let exact_state_coordinates = values(&word.change().unwrap()).count();
    held_budget.column_ticks = (2 * exact_parameters + exact_state_coordinates) * ticks * 3;
    let exact = HeldContactVariation::begin_on_word(
        &word,
        held_budget,
        ContactVariationAction::RealizedFactorTranslation,
    )
    .unwrap();
    assert_eq!(exact.coordinates().len(), exact_parameters);
    let opening = exact.opened(&word).unwrap();
    let state_unit = word.operands().lattice().unwrap().transient().unit();
    let state_quantum = super::super::dual_scales(&ops, &opening[0])
        .into_iter()
        .map(|scale| &state_unit * scale)
        .collect::<Vec<_>>();
    let raw_basis_units = exact
        .coordinates()
        .iter()
        .map(|coordinate| theta.lattice(Locus::Channel(coordinate.contact)).unwrap().unit())
        .collect::<Vec<_>>();
    let envelopes = finite_future_envelopes(
        &ops,
        &opening,
        &state_quantum,
        &raw_basis_units,
        &rat(1, 1),
        ticks * 3,
        Some(0),
    );
    let held = exact
        .with_finite_error_future(
            &word,
            state_quantum,
            raw_basis_units,
            rat(1, 1),
            envelopes,
            Some(0),
        )
        .unwrap();
    let opened = held.opened(&word).unwrap();
    let port = word.operands().resonators()[0].as_ref().unwrap();
    let wave = MatchedWave::new(
        port.admittance().clone(),
        port.hop().clone(),
        (0..ticks).map(|t| rat((3 * t as i64) % 7 - 3, 8)).collect(),
    )
    .unwrap();
    let (next, run) = held
        .run_recorded_with_station_response(
            &mut word,
            &opened,
            &phases,
            held.station_response_budget(),
            &wave,
            0,
        )
        .unwrap();
    let carry = word.reception_end().unwrap();
    let identity = ExactRatMatrix::identity(next.coordinates().len()).unwrap();
    let identity_rebased = next
        .rebased(&field, &current, &theta, &carry, &carry, &identity)
        .unwrap();
    assert_eq!(identity_rebased.columns(), next.columns());
    assert_eq!(identity_rebased.column_radii(), next.column_radii());
    let changed_chart = identity.scaled(&integer(2));
    assert!(next
        .rebased(&field, &current, &theta, &carry, &carry, &changed_chart)
        .is_err());
    assert_eq!(next.columns(), identity_rebased.columns());
    assert_eq!(next.column_radii(), identity_rebased.column_radii());
    let recording = word.recording_carry().unwrap();
    let nothing = carry.change.storage.iter().map(|wave| vec![Rat::zero(); wave.len()]).collect::<Vec<_>>();
    let mut later = Word::continuing_recorded(&field, word.operands().clone(), &carry.change, &nothing, &recording).unwrap();
    later.native_source = word.native_source.clone();
    let targets = crate::hnn::tests::support::encoded(&field, &[0, 1]);
    let no_score = word
        .compare_contacts_held(0, &targets, &[false, false], &next, &opened, run, next.reading().clone())
        .unwrap();
    assert!(no_score.total.iter().all(Rat::is_zero));
    assert!(no_score.total_radius.iter().all(Rat::is_zero));

    let mut exact_word = recorded_word(&field, &theta, &current);
    let exact_phases = ReceivingPhases::declare(
        &field,
        &theta,
        &current,
        &field.receivers()[0],
    )
    .unwrap();
    assert_eq!(exact_phases, phases);
    let mut exact_budget = budget(&exact_word, &exact_phases, ticks * 3);
    let exact_parameters = parameter_coordinates(&exact_word);
    let exact_state_coordinates = values(&exact_word.change().unwrap()).count();
    exact_budget.column_ticks = (2 * exact_parameters + exact_state_coordinates) * ticks * 3;
    let exact_held = HeldContactVariation::begin_on_word(
        &exact_word,
        exact_budget,
        ContactVariationAction::RealizedFactorTranslation,
    )
    .unwrap();
    assert_eq!(exact_held.coordinates().len(), exact_parameters);
    let exact_opened = exact_held.opened(&exact_word).unwrap();
    let exact_port = exact_word.operands().resonators()[0].as_ref().unwrap();
    let exact_wave = MatchedWave::new(
        exact_port.admittance().clone(),
        exact_port.hop().clone(),
        (0..ticks).map(|t| rat((3 * t as i64) % 7 - 3, 8)).collect(),
    )
    .unwrap();
    let (exact_next, exact_run) = exact_held
        .run_recorded_with_station_response(
            &mut exact_word,
            &exact_opened,
            &exact_phases,
            exact_held.station_response_budget(),
            &exact_wave,
            0,
        )
        .unwrap();
    let exact_carry = exact_word.reception_end().unwrap();
    let exact_recording = exact_word.recording_carry().unwrap();
    let exact_nothing = exact_carry.change.storage.iter().map(|wave| vec![Rat::zero(); wave.len()]).collect::<Vec<_>>();
    let mut exact_later = Word::continuing_recorded(&field, exact_word.operands().clone(), &exact_carry.change, &exact_nothing, &exact_recording).unwrap();
    exact_later.native_source = exact_word.native_source.clone();
    let exact_later_opened = exact_next.opened(&exact_later).unwrap();
    let exact_completed = exact_next
        .run_recorded_free_with_station_response_preserving(
            &mut exact_later,
            &exact_later_opened,
            &exact_phases,
            exact_next.station_response_budget(),
        )
        .unwrap();
    assert_eq!(exact_later.recording_carry().unwrap().ticks(), ticks * 2);
    assert!(exact_later.recording.as_ref().unwrap().ticks.iter().all(|tick| tick.incident.is_zero()));
    assert!(exact_later.field_balances().unwrap().iter().all(|balance| balance.closes()));
    let exact_later_run = exact_completed.response.unwrap();
    let exact_later_carry = exact_later.reception_end().unwrap();
    let exact_source = exact_later.native_source.as_ref().unwrap().2.clone();
    let exact_comparison = exact_later
        .compare_contacts_held(
            0,
            &targets,
            &[true, true],
            &exact_completed.next,
            &exact_later_opened,
            exact_later_run,
            exact_completed.next.reading().clone(),
        )
        .unwrap();
    let later_opened = next.opened(&later).unwrap();
    let completed = next
        .run_recorded_free_with_station_response_preserving(
            &mut later,
            &later_opened,
            &phases,
            next.station_response_budget(),
        )
        .unwrap();
    let later_run = completed.response.unwrap();
    assert_eq!(later.recording_carry().unwrap().ticks(), ticks * 2);
    assert!(later.recording.as_ref().unwrap().ticks.iter().all(|tick| tick.incident.is_zero()));
    assert!(later.field_balances().unwrap().iter().all(|balance| balance.closes()));
    let later_carry = later.reception_end().unwrap();
    let finite_source = later.native_source.as_ref().unwrap().2.clone();
    let mut later_comparison = later
        .compare_contacts_held(
            0,
            &targets,
            &[true, true],
            &completed.next,
            &later_opened,
            later_run,
            completed.next.reading().clone(),
        )
        .unwrap();
    assert!(later_comparison.total_radius.iter().all(|radius| !radius.is_negative()));
    assert!(later_comparison.total_radius.iter().any(|radius| !radius.is_zero()));
    let (_, deposit) = later_comparison
        .reaction
        .as_ref()
        .expect("the later live station return binds its finite comparison radius to publication");
    assert!(deposit.joint_uncertainties().values().any(|bound| {
        bound.epsilon().iter().any(|radius| !radius.is_zero())
    }));
    assert!(completed.next.reading().operator_basis_evaluations > 0);
    assert!(completed.next.reading().operator_cache_bits_peak > 0);

    // The exact arm uses the same theta, Current, complete pressure Word, canonical carry,
    // recording, target and later free station.  Its contemporary contact return is the oracle
    // for the finite center; the finite component radius must contain the full decoded difference.
    let finite_center = later_comparison.total.clone();
    let finite_radius = later_comparison.total_radius.clone();
    let exact_gradients = exact_comparison
        .reaction
        .as_ref()
        .expect("the exact oracle provides its contemporary material covector")
        .1
        .factors()
        .iter()
        .map(|step| {
            (
                step.gradient.locus(),
                step.gradient.family(),
                step.gradient.entries().cloned().collect::<Vec<_>>(),
            )
        })
        .collect::<Vec<_>>();
    let (finite_cut, finite_deposit) = later_comparison.reaction.take().unwrap();
    crate::hnn::constitution::reset_last_robust_contact_candidate();
    let finite_attempt = finite_cut.continue_deposited(
            &field,
            &current,
            &finite_source,
            &finite_deposit,
            &mut Charts::new(),
        );
    let finite_probe_reading = crate::hnn::constitution::take_last_robust_contact_candidate()
        .expect("the actual finite attempt exposes its final candidate without retaining a history");
    eprintln!("finite_final_receiver_preview expected={:?} actual={:?} candidates={:?}",
        finite_probe_reading.final_receiver_expected, finite_probe_reading.final_receiver_actual,
        finite_probe_reading.candidates);
    let finite_probe = finite_probe_reading.candidates.iter()
        .filter(|term| matches!(term.locus, Locus::Channel(_)))
        .find(|term| term.actual_raw_delta.iter().any(|value| !value.is_zero()))
        .or_else(|| finite_probe_reading.candidates.iter().find(|term| matches!(term.locus, Locus::Channel(_))))
        .expect("the actual candidate includes its reached contact factors");
    let exact_gradient = exact_gradients
        .iter()
        .find(|(locus, family, _)| *locus == finite_probe.locus && *family == finite_probe.family)
        .map(|(_, _, gradient)| gradient)
        .expect("the exact baseline has the same material coordinate as the finite candidate");
    assert_eq!(exact_gradient.len(), finite_probe.actual_raw_delta.len());
    let exact_same_candidate_pairing: Rat = exact_gradient
        .iter()
        .zip(&finite_probe.actual_raw_delta)
        .map(|(gradient, actual)| gradient * actual)
        .sum();
    eprintln!(
        "finite_same_candidate_oracle locus={:?} family={:?} eta={} actual_raw_delta={:?} center_pairing={} exact_pairing={} epsilon_dot_abs_delta={} robust_lower_unit={}",
        finite_probe.locus, finite_probe.family, finite_probe.eta, finite_probe.actual_raw_delta,
        finite_probe.center_pairing, exact_same_candidate_pairing, finite_probe.error_defect,
        finite_probe.robust_lower_unit,
    );
    assert!(
        (&finite_probe.center_pairing - &exact_same_candidate_pairing).abs()
            <= finite_probe.error_defect.clone(),
        "the declared component error covers the exact baseline paired with this same actual candidate"
    );
    let (finite_successor, finite_return) = finite_attempt
        .expect("a positive componentwise robust alignment admits the actual joint CKD/R candidate");
    let finite_publication = finite_return.deposit.present().unwrap();
    assert_eq!(finite_probe_reading.joint_holds, Some(true));
    assert!(finite_probe_reading.aggregate_nonzero_receiver_delta);
    assert!(matches!(
        finite_publication.contact_candidate_scope,
        Some(ContactCandidateScope::RecordedConditional { .. })
    ));
    assert!(finite_publication
        .joint_receiver_deltas
        .iter()
        .any(|(_, delta)| delta.entries().iter().any(|entry| !entry.is_zero())));
    assert_eq!(
        finite_probe_reading.aggregate_nonzero_contact_delta,
        finite_publication
            .joint_contact_deltas
            .iter()
            .any(|(_, _, delta)| delta.iter().any(|entry| !entry.is_zero())),
        "C/K/D movement is graded from the actual producer-to-publication delta"
    );
    let null_contact = finite_probe_reading
        .candidates
        .iter()
        .find(|candidate| {
            matches!(candidate.locus, Locus::Channel(_))
                && matches!(candidate.family, Family::Factor(_))
                && candidate.actual_raw_delta.iter().all(Rat::is_zero)
        })
        .expect("the joint pass retains a genuinely null landed contact family");
    assert!(null_contact.eta.is_positive(), "a null landed family keeps its selected eta");
    assert_eq!(null_contact.robust_lower_unit, Rat::zero());
    let (null_channel, null_family) = match (null_contact.locus, null_contact.family) {
        (Locus::Channel(channel), Family::Factor(family)) => (channel, family),
        _ => unreachable!(),
    };
    let null_factor_locus = Locus::Channel(null_channel);
    assert!(
        finite_publication.unresolved_contact_material.iter().any(
            |(locus, carrier, _, carry)| {
                *locus == null_factor_locus
                    && *carrier == Carrier::Factor(null_family)
                    && !carry.is_zero()
            }
        ),
        "the null family's nonzero coarse carry remains in the published successor"
    );
    let moving_contacts = finite_probe_reading
        .candidates
        .iter()
        .filter(|candidate| {
            matches!(candidate.locus, Locus::Channel(_))
                && matches!(candidate.family, Family::Factor(_))
                && candidate.actual_raw_delta.iter().any(|entry| !entry.is_zero())
        })
        .collect::<Vec<_>>();
    assert_eq!(
        !moving_contacts.is_empty(),
        finite_probe_reading.aggregate_nonzero_contact_delta,
        "only an actually moved C/K/D family receives a positive material-movement grade"
    );
    if !finite_probe_reading.aggregate_nonzero_contact_delta {
        eprintln!(
            "finite_first_publication_grade receiver-only; reached_factor_families={} unresolved_contact_carries={}",
            finite_deposit.factors().len(),
            finite_publication.unresolved_contact_material.iter().filter(|(_, carrier, _, value)| matches!(carrier, Carrier::Factor(_)) && !value.is_zero()).count(),
        );
        assert!(finite_deposit.factors().iter().any(|step|
            step.gradient.entries().any(|entry| !entry.is_zero())
        ), "the finite receiver-only action retains the reached contact covector while its actual C/K/D delta is zero");
    }
    for candidate in moving_contacts {
        assert!(candidate.robust_lower_unit.is_positive());
        let exact_gradient = exact_gradients
            .iter()
            .find(|(locus, family, _)| {
                *locus == candidate.locus && *family == candidate.family
            })
            .map(|(_, _, gradient)| gradient)
            .expect("every moved family has its exact same-input oracle");
        let exact_pairing: Rat = exact_gradient
            .iter()
            .zip(&candidate.actual_raw_delta)
            .map(|(gradient, delta)| gradient * delta)
            .sum();
        assert!(
            (candidate.center_pairing.clone() - exact_pairing).abs()
                <= candidate.error_defect.clone(),
            "the component radius encloses the exact gradient paired with this same displacement"
        );
    }
    assert_eq!(finite_successor.commit(), finite_publication.commit);

    let mut enclosure_slack = Rat::zero();
    for ((finite, exact), radius) in finite_center.iter().zip(&exact_comparison.total).zip(&finite_radius) {
        let exact_error = (finite - exact).abs();
        assert!(exact_error <= radius.clone(), "finite material covector encloses exact oracle");
        enclosure_slack += radius - exact_error;
    }
    assert!(enclosure_slack >= Rat::zero(), "the returned finite enclosure's aggregate conservatism is nonnegative");
    let (exact_cut, exact_deposit) = exact_comparison.reaction.unwrap();
    let (exact_successor, exact_return) = exact_cut
        .continue_deposited(
            &field,
            &current,
            &exact_source,
            &exact_deposit,
            &mut Charts::new(),
        )
        .expect("the matched zero-radius exact oracle candidate remains admissible");
    let exact_publication = exact_return.deposit.present().unwrap();
    for finite_factor in finite_deposit.factors() {
        let key = (finite_factor.gradient.locus(), finite_factor.gradient.family());
        let Some(uncertainty) = finite_deposit.joint_uncertainties().get(&key) else {
            continue;
        };
        let exact_factor = exact_deposit
            .factors()
            .iter()
            .find(|step| (step.gradient.locus(), step.gradient.family()) == key)
            .expect("the exact oracle retains the matched raw factor covector");
        assert_eq!(finite_factor.gradient.entries().count(), exact_factor.gradient.entries().count());
        assert_eq!(finite_factor.gradient.entries().count(), uncertainty.epsilon().len());
        for ((finite_gradient, exact_gradient), radius) in finite_factor
            .gradient
            .entries()
            .zip(exact_factor.gradient.entries())
            .zip(uncertainty.epsilon())
        {
            assert!((finite_gradient - exact_gradient).abs() <= radius.clone(),
                "the component error encloses the exact same-input C/K/D gradient");
        }
    }
    for (locus, reading) in &finite_publication.steps {
        let exact_step = exact_publication
            .steps
            .iter()
            .find(|(exact_locus, exact_reading)| exact_locus == locus && exact_reading.family == reading.family)
            .map(|(_, reading)| reading)
            .expect("the exact oracle reaches the same certified family");
        assert!(exact_step.step.step.is_positive());
        // No global eta ordering is claimed: the finite path re-previews its actual rounded
        // displacement and norms. Its own positive robust lower alignment above is the gate.
    }
    assert!(exact_successor.commit() > theta.commit());

    // Continue each published material state on its actual successor Word.  The finite owner is
    // rebound across the complete affine held-state rebase, including the center reopening
    // defect, and then its already-declared envelope must admit the next actual free passage.
    let finite_held = finite_return.receipt.held.clone();
    let finite_actual_opening = finite_return.receipt.opened.clone();
    let finite_rate_residual = finite_return.receipt.opening_contact_remainders.clone();
    let finite_after_carry = finite_held.clone();
    let finite_post_word = finite_return.forward.into_present().unwrap();
    assert_eq!(finite_post_word.change().unwrap(), finite_actual_opening.change);
    for (contact, [_, rate_remainder]) in finite_rate_residual.iter().enumerate() {
        for (opened, (held, remainder)) in finite_post_word
            .change()
            .unwrap()
            .states[contact][1]
            .iter()
            .zip(finite_held.change.states[contact][1].iter().zip(rate_remainder))
        {
            assert_eq!(opened + remainder, *held, "the actual successor rate plus its opening residual is the held rate");
        }
    }
    let finite_rebased = completed
        .next
        .rebased_with_receiving_translation(
            &field,
            &current,
            &finite_successor,
            &later_carry,
            &finite_after_carry,
            &ExactRatMatrix::identity(completed.next.coordinates().len()).unwrap(),
            field.receivers()[0].ring,
        )
        .expect("the actual identity parameter transport preserves the finite held rebase");
    let finite_rebased = finite_rebased
        .rebound_opening(&finite_post_word, &finite_held.change)
        .expect("the finite rebase binds to the actual canonical successor opening");
    assert_eq!(finite_rebased.columns().len(), exact_parameters);
    assert_eq!(finite_rebased.column_radii().len(), exact_parameters);
    assert!(finite_rebased.column_radii().iter().flatten().any(|radius| !radius.is_zero()));

    let finite_post_phases = ReceivingPhases::declare(
        &field,
        &finite_successor,
        &current,
        &field.receivers()[0],
    )
    .unwrap();
    // Recreate the same native successor passage for the exact differential oracle. Both arms
    // use the finite arm's actual accepted material, held carry, recording and source owner; the
    // exact selector's independently chosen successor remains only the selection comparator above.
    let successor_recording = finite_post_word.recording_carry().unwrap();
    let successor_source = finite_post_word.native_source.clone();
    let successor_operands = Operands::at_cut(&field, &finite_successor, &current).unwrap();
    let successor_nothing = finite_held
        .change
        .storage
        .iter()
        .map(|storage| vec![Rat::zero(); storage.len()])
        .collect::<Vec<_>>();
    let mut exact_post_word = Word::continuing_recorded(
        &field,
        successor_operands,
        &finite_held.change,
        &successor_nothing,
        &successor_recording,
    )
    .unwrap();
    exact_post_word.native_source = successor_source;
    assert_eq!(exact_post_word.change().unwrap(), finite_actual_opening.change);
    assert_eq!(exact_post_word.recording_carry().unwrap(), successor_recording);

    let mut finite_post_opening = finite_post_word;
    let finite_post_opened = finite_rebased.opened(&finite_post_opening).unwrap();
    let finite_post = finite_rebased
        .run_recorded_free_with_station_response_preserving(
            &mut finite_post_opening,
            &finite_post_opened,
            &finite_post_phases,
            finite_rebased.station_response_budget(),
        )
        .expect("the original finite future admits the actual successor free passage");
    assert_eq!(finite_post_opening.recording_carry().unwrap().ticks(), ticks * 3);
    assert!(finite_post_opening.recording.as_ref().unwrap().ticks.iter().all(|tick| tick.incident.is_zero()));
    assert!(finite_post_opening.field_balances().unwrap().iter().all(|balance| balance.closes()));
    assert!(finite_post.next.column_radii().iter().flatten().any(|radius| !radius.is_zero()));
    let finite_post_run = finite_post.response.unwrap();
    let finite_post_source = finite_post_opening
        .native_source
        .as_ref()
        .expect("the actual third recorded continuation retains its source")
        .2
        .clone();
    let mut finite_post_comparison = finite_post_opening
        .compare_contacts_held(
            0,
            &targets,
            &[true, true],
            &finite_post.next,
            &finite_post_opened,
            finite_post_run,
            finite_post.next.reading().clone(),
        )
        .unwrap();

    let exact_rebased = exact_completed
        .next
        .rebased_with_receiving_translation(
            &field,
            &current,
            &finite_successor,
            &exact_later_carry,
            &finite_after_carry,
            &ExactRatMatrix::identity(exact_completed.next.coordinates().len()).unwrap(),
            field.receivers()[0].ring,
        )
        .unwrap();
    let exact_rebased = exact_rebased
        .rebound_opening(&exact_post_word, &finite_held.change)
        .unwrap();
    assert_eq!(exact_rebased.columns().len(), exact_parameters);
    let exact_post_phases = ReceivingPhases::declare(
        &field,
        &finite_successor,
        &current,
        &field.receivers()[0],
    )
    .unwrap();
    let mut exact_post_opening = exact_post_word;
    let exact_post_opened = exact_rebased.opened(&exact_post_opening).unwrap();
    let exact_post = exact_rebased
        .run_recorded_free_with_station_response_preserving(
            &mut exact_post_opening,
            &exact_post_opened,
            &exact_post_phases,
            exact_rebased.station_response_budget(),
        )
        .unwrap();
    assert_eq!(exact_post_opening.recording_carry().unwrap().ticks(), ticks * 3);
    assert!(exact_post_opening.recording.as_ref().unwrap().ticks.iter().all(|tick| tick.incident.is_zero()));
    assert!(exact_post_opening.field_balances().unwrap().iter().all(|balance| balance.closes()));
    let exact_post_run = exact_post.response.unwrap();
    let exact_post_comparison = exact_post_opening
        .compare_contacts_held(
            0,
            &targets,
            &[true, true],
            &exact_post.next,
            &exact_post_opened,
            exact_post_run,
            exact_post.next.reading().clone(),
        )
        .unwrap();
    assert_eq!(finite_post_comparison.total.len(), exact_post_comparison.total.len());
    assert!(finite_post_comparison.total_radius.iter().any(|radius| !radius.is_zero()));
    for ((finite, exact), radius) in finite_post_comparison
        .total
        .iter()
        .zip(&exact_post_comparison.total)
        .zip(&finite_post_comparison.total_radius)
    {
        assert!((finite - exact).abs() <= radius.clone(),
            "the post-publication successor comparison remains inside its transported finite radius");
    }

    let exact_post_gradients = exact_post_comparison
        .reaction
        .as_ref()
        .expect("the matched exact third-Word oracle carries its own live comparison")
        .1
        .factors()
        .iter()
        .map(|step| {
            (
                step.gradient.locus(),
                step.gradient.family(),
                step.gradient.entries().cloned().collect::<Vec<_>>(),
            )
        })
        .collect::<Vec<_>>();
    let (later_cut, later_deposit) = finite_post_comparison
        .reaction
        .take()
        .expect("the third Word's contemporary returned covector offers the next bounded publication attempt");
    let coarse_gradient = later_deposit
        .factors()
        .iter()
        .find(|step| {
            step.gradient.locus() == null_factor_locus
                && step.gradient.family() == Family::Factor(null_family)
        })
        .map(|step| step.gradient.entries().cloned().collect::<Vec<_>>())
        .expect("the later exact deposit issues the selected coarse factor gradient");
    crate::hnn::constitution::reset_last_robust_contact_candidate();
    let later_attempt = later_cut
        .continue_deposited(
            &field,
            &current,
            &finite_post_source,
            &later_deposit,
            &mut Charts::new(),
        );
    let later_probe = crate::hnn::constitution::take_last_robust_contact_candidate();
    eprintln!(
        "finite_later_publication accepted={} exact_covector_families={} candidate_terms={}",
        later_attempt.is_ok(),
        exact_post_gradients.len(),
        later_probe.as_ref().map_or(0, |reading| reading.candidates.len()),
    );
    if let Some(probe) = later_probe {
        for candidate in probe.candidates.iter().filter(|term| {
            matches!(term.locus, Locus::Channel(_))
                && matches!(term.family, Family::Factor(_))
                && term.actual_raw_delta.iter().any(|entry| !entry.is_zero())
        }) {
            let exact_gradient = exact_post_gradients
                .iter()
                .find(|(locus, family, _)| *locus == candidate.locus && *family == candidate.family)
                .map(|(_, _, gradient)| gradient)
                .expect("the exact third-Word oracle pairs the same actual carried factor displacement");
            let exact_same_candidate_pairing: Rat = exact_gradient
                .iter()
                .zip(&candidate.actual_raw_delta)
                .map(|(gradient, delta)| gradient * delta)
                .sum();
            assert!((candidate.center_pairing.clone() - exact_same_candidate_pairing).abs() <= candidate.error_defect.clone());
        }
    }
    let (later_successor, later_return) = later_attempt
        .expect("the actual same-action successor can release a retained coarse family remainder");
    let later_publication = later_return.deposit.present().unwrap();
    let (carry_key, old_remainder) = finite_publication.unresolved_contact_material.iter()
        .find(|(locus, carrier, _, remainder)| {
            *locus == null_factor_locus && *carrier == Carrier::Factor(null_family) && !remainder.is_zero()
        })
        .map(|(locus, carrier, index, remainder)| ((*locus, *carrier, *index), remainder.clone()))
        .expect("the first publication retains the selected null family's coarse remainder");
    let new_remainder = later_publication.unresolved_contact_material.iter()
        .find(|(locus, carrier, index, _)| (*locus, *carrier, *index) == carry_key)
        .map(|(_, _, _, remainder)| remainder.clone())
        .expect("the bounded later publication retains the identical native carry cell");
    let (_, _, carry_index) = carry_key;
    let selected_eta = later_publication.steps.iter()
        .find(|(locus, reading)| *locus == null_factor_locus
            && reading.family == Family::Factor(null_family))
        .map(|(_, reading)| reading.step.step.clone())
        .expect("the native reading exposes the actual selected eta for this family");
    let final_scale = later_successor.contact_scales(null_channel)[null_family].clone();
    let native_update = &selected_eta * &coarse_gradient[carry_index] / &final_scale;
    let native_moving = &native_update + &old_remainder;
    let before_factor = super::super::factors(&finite_successor, null_channel)[null_family];
    let after_factor = super::super::factors(&later_successor, null_channel)[null_family];
    let actual_factor_delta = after_factor.subtract(before_factor).unwrap();
    let factor_lattice = later_successor.lattice(null_factor_locus).unwrap();
    let (old_q, old_r) = factor_lattice.div_rem(&old_remainder);
    let (new_q, new_r) = factor_lattice.div_rem(&new_remainder);
    let (native_q, native_r) = factor_lattice.div_rem(&native_moving);
    let raw_delta = &actual_factor_delta.entries()[carry_index];
    eprintln!("finite_coarse_carry_subthreshold key={carry_key:?} unit={} eta={selected_eta} h_prime={final_scale} exact_gradient={} native_update={native_update} old_r={old_remainder} new_r={new_remainder} split_old_q={old_q} split_moving_q={native_q} split_new_q={new_q} actual_delta={raw_delta}", factor_lattice.unit(), coarse_gradient[carry_index]);
    assert!(old_q.is_zero() && old_r == old_remainder,
        "the retained coarse remainder alone has no native lattice quotient");
    assert!(native_q.is_zero() && native_r == new_remainder,
        "the selected native update plus the prior remainder stays below this coarse lattice cell");
    assert_eq!(&native_update + &old_remainder, &actual_factor_delta.entries()[carry_index] + &new_remainder,
        "actual material movement plus the new remainder equals the selected native update plus old remainder");
    assert_eq!(&actual_factor_delta.entries()[carry_index], &(Rat::from_integer(native_q) * factor_lattice.unit()),
        "the native quotient reconstructs the actual raw matrix movement");
    assert!(new_q.is_zero() && new_r == new_remainder,
        "the measured later continuation retains its unresolved native coarse cell");
    assert!(actual_factor_delta.entries().iter().all(|entry| entry.is_zero()),
        "this bounded three-Word continuation has subthreshold motion and no raw factor-matrix landing");
    assert!(actual_factor_delta.entries().iter().all(|entry| factor_lattice.contains(entry)),
        "the raw factor change is on the family's declared lattice");
    assert!(!old_remainder.is_zero(), "the carried coarse remainder is nonzero before the measured continuation");
    assert!(later_publication.unresolved_contact_material.iter().any(
        |(locus, carrier, index, remainder)| (*locus, *carrier, *index) == carry_key && !remainder.is_zero()
    ), "the successor retains this exact native coarse remainder cell");
}

#[test]
fn strict_recorded_contact_baseline_precedes_positive_finite_joint_publication() {
    strict_recorded_contact_control(rat(1, 1), false);
}

#[test]
fn finer_predeclared_differential_mesh_exposes_the_strict_contact_direction() {
    strict_recorded_contact_control(rat(1, 65_536), true);
}

fn strict_recorded_contact_control(grain: Rat, require_actual_ckd: bool) {
    let (field, theta, current) =
        crate::hnn::physical::contact::recorded_contact_tests::fixture();
    let receiver = field.receivers()[0].clone();
    let phases = ReceivingPhases::declare(&field, &theta, &current, &receiver).unwrap();
    let ticks = phases.junction_steps();
    let wave = MatchedWave::new(
        integer(2),
        field.step().clone(),
        (0..3 * ticks)
            .map(|k| rat((k as i64 % 3) + 1, 7))
            .collect(),
    )
    .unwrap();
    let targets = crate::hnn::tests::support::encoded(&field, &[0]);

    // Establish the strict native exact baseline first: one actual recording pressure Word,
    // followed by a second actual supplied-pressure Word that returns through the receiver.
    let (mut exact_first, mut exact_charts, mut exact_prepared) =
        native_recorded_word(&field, &theta, &current);
    let exact_parameters = parameter_coordinates(&exact_first);
    let exact_state_coordinates = values(&exact_first.change().unwrap()).count();
    let mut exact_budget = budget(&exact_first, &phases, ticks * 3);
    exact_budget.column_ticks = (2 * exact_parameters + exact_state_coordinates) * ticks * 3;
    let exact = HeldContactVariation::begin_on_word(
        &exact_first,
        exact_budget,
        ContactVariationAction::RealizedFactorTranslation,
    )
    .unwrap();
    let exact_initial_change = exact_first.change().unwrap().clone();
    let exact_first_opening = exact.opened(&exact_first).unwrap();
    let exact_after_first = exact
        .run_recorded_tick_only(
            &mut exact_first,
            &wave,
            0,
            ticks,
            &exact_first_opening,
            |_| Ok(()),
        )
        .unwrap();
    let mut exact_second = continue_native_recorded_word(
        &field,
        &theta,
        &current,
        &exact_first,
        &mut exact_charts,
        &mut exact_prepared,
    );
    let exact_second_opening = exact_after_first.opened(&exact_second).unwrap();
    let (exact_after_second, exact_second_run) = exact_after_first
        .run_recorded_with_station_response(
            &mut exact_second,
            &exact_second_opening,
            &phases,
            exact_after_first.station_response_budget(),
            &wave,
            ticks,
        )
        .unwrap();
    assert_eq!(exact_second.recording_carry().unwrap().ticks(), ticks * 2);
    assert!(exact_second.recording.as_ref().unwrap().ticks.iter().any(|tick| !tick.incident.is_zero()));
    assert!(exact_second.field_balances().unwrap().iter().all(|balance| balance.closes()));
    let exact_second_carry = exact_second.reception_end().unwrap();
    let exact_source = exact_second.native_source.as_ref().unwrap().2.clone();
    let mut exact_comparison = exact_second
        .compare_contacts_held(
            0,
            &targets,
            &[true],
            &exact_after_second,
            &exact_second_opening,
            exact_second_run,
            exact_after_second.reading().clone(),
        )
        .unwrap();
    let exact_center = exact_comparison.total.clone();
    let (exact_cut, exact_deposit) = exact_comparison.reaction.take().unwrap();
    let exact_gradients = exact_deposit
        .factors()
        .iter()
        .map(|step| {
            (
                step.gradient.locus(),
                step.gradient.family(),
                step.gradient.entries().cloned().collect::<Vec<_>>(),
            )
        })
        .collect::<Vec<_>>();
    let (exact_successor, exact_return) = exact_cut
        .continue_deposited(
            &field,
            &current,
            &exact_source,
            &exact_deposit,
            &mut Charts::new(),
        )
        .expect("the known strict exact baseline admits its actual material passage");
    let exact_publication = exact_return.deposit.present().unwrap();
    assert!(factors(&exact_successor, 0)
        .iter()
        .zip(factors(&theta, 0))
        .any(|(after, before)| after.entries() != before.entries()));
    assert_ne!(
        exact_successor.receiving_map(receiver.ring).unwrap(),
        theta.receiving_map(receiver.ring).unwrap(),
        "the strict baseline changes the receiver's actual R map"
    );
    assert!(!exact_publication.steps.is_empty());

    // The finite arm starts from the identical native source opener and actual operands. Its
    // declared component radii include the complete three-word executed horizon.
    let (mut first, mut charts, mut prepared) = native_recorded_word(&field, &theta, &current);
    let finite_support = first.change().unwrap().support(&field);
    first.native_source = Some((theta.clone(), current.clone(), exact_source.clone(), finite_support));
    assert_eq!(first.change().unwrap(), exact_initial_change,
        "the finite mesh starts at the same native primal opening as the exact baseline");
    let ops = first.operands().clone().unsplit().unwrap();
    let parameters = parameter_coordinates(&first);
    assert_eq!(parameters, exact_parameters);
    let state_coordinates = values(&first.change().unwrap()).count();
    let mut finite_budget = finite_budget(&first, &phases, ticks * 3, true);
    finite_budget.column_ticks = (2 * parameters + state_coordinates) * ticks * 3;
    let seed = HeldContactVariation::begin_on_word(
        &first,
        finite_budget,
        ContactVariationAction::RealizedFactorTranslation,
    )
    .unwrap();
    let opening = seed.opened(&first).unwrap();
    let state_unit = first.operands().lattice().unwrap().transient().unit();
    let state_quantum = super::super::dual_scales(&ops, &opening[0])
        .into_iter()
        .map(|scale| &state_unit * scale)
        .collect::<Vec<_>>();
    let raw_basis_units = seed
        .coordinates()
        .iter()
        .map(|coordinate| theta.lattice(Locus::Channel(coordinate.contact)).unwrap().unit())
        .collect::<Vec<_>>();
    let envelopes = finite_future_envelopes(
        &ops,
        &opening,
        &state_quantum,
        &raw_basis_units,
        &grain,
        ticks * 3,
        Some(0),
    );
    let held = seed
        .with_finite_error_future(
            &first,
            state_quantum,
            raw_basis_units,
            grain.clone(),
            envelopes,
            Some(0),
        )
        .unwrap();
    let first_opening = held.opened(&first).unwrap();
    let next = held
        .run_recorded_tick_only(
            &mut first,
            &wave,
            0,
            ticks,
            &first_opening,
            |_| Ok(()),
        )
        .unwrap();
    let mut second = continue_native_recorded_word(
        &field,
        &theta,
        &current,
        &first,
        &mut charts,
        &mut prepared,
    );
    let second_opening = next.opened(&second).unwrap();
    let (finite_after_second, finite_second_run) = next
        .run_recorded_with_station_response(
            &mut second,
            &second_opening,
            &phases,
            next.station_response_budget(),
            &wave,
            ticks,
        )
        .unwrap();
    assert_eq!(second.recording_carry().unwrap().ticks(), ticks * 2);
    assert!(second.recording.as_ref().unwrap().ticks.iter().any(|tick| !tick.incident.is_zero()));
    assert!(second.field_balances().unwrap().iter().all(|balance| balance.closes()));
    assert!(finite_after_second.column_radii().iter().flatten().any(|radius| !radius.is_zero()),
        "the finite arm carries nonzero component error into the actual station comparison");
    let second_carry = second.reception_end().unwrap();
    let finite_source = second.native_source.as_ref().unwrap().2.clone();
    let mut comparison = second
        .compare_contacts_held(
            0,
            &targets,
            &[true],
            &finite_after_second,
            &second_opening,
            finite_second_run,
            finite_after_second.reading().clone(),
        )
        .unwrap();
    assert!(comparison.total_radius.iter().any(|radius| !radius.is_zero()));
    assert!(comparison.total_radius.iter().zip(&comparison.total)
        .all(|(radius, _center)| !radius.is_negative()));
    for ((finite, exact), radius) in comparison.total.iter().zip(&exact_center).zip(&comparison.total_radius) {
        assert!((finite - exact).abs() <= radius.clone(), "the exact receiving return is inside the finite enclosure");
    }
    let (finite_cut, finite_deposit) = comparison.reaction.take().unwrap();
    crate::hnn::constitution::reset_last_robust_contact_candidate();
    let finite_attempt = finite_cut.continue_deposited(
        &field,
        &current,
        &finite_source,
        &finite_deposit,
        &mut Charts::new(),
    );
    let probe = crate::hnn::constitution::take_last_robust_contact_candidate();
    eprintln!(
        "strict_finite_before_publication grain={} accepted={} center={:?} radius={:?} factor_families={} candidate_terms={}",
        grain, finite_attempt.is_ok(), comparison.total, comparison.total_radius,
        finite_deposit.factors().len(), probe.as_ref().map_or(0, |reading| reading.candidates.len()),
    );
    if require_actual_ckd {
        let candidate = probe.as_ref().and_then(|reading| reading.candidates.iter().find(|term| {
            matches!(term.locus, Locus::Channel(_))
                && matches!(term.family, Family::Factor(_))
                && term.actual_raw_delta.iter().any(|delta| !delta.is_zero())
        })).expect("the predeclared finer finite mesh exposes a nonzero CKD candidate before publication");
        let exact_gradient = exact_gradients
            .iter()
            .find(|(locus, family, _)| *locus == candidate.locus && *family == candidate.family)
            .map(|(_, _, gradient)| gradient)
            .expect("the same source/input exact baseline has this factor covector");
        let exact_same_delta_pairing: Rat = exact_gradient
            .iter()
            .zip(&candidate.actual_raw_delta)
            .map(|(gradient, delta)| gradient * delta)
            .sum();
        eprintln!(
            "strict_finer_same_delta_exact_pairing grain={} locus={:?} family={:?} eta={} delta={:?} exact_pairing={} center_pairing={} error_defect={}",
            grain, candidate.locus, candidate.family, candidate.eta, candidate.actual_raw_delta,
            exact_same_delta_pairing, candidate.center_pairing, candidate.error_defect,
        );
        assert!((candidate.center_pairing.clone() - exact_same_delta_pairing).abs()
            <= candidate.error_defect.clone(),
            "the finite component error encloses the exact gradient paired with this same attempted delta");
        assert!(candidate.robust_lower_unit.is_positive(),
            "the finer-mesh actual CKD candidate has positive robust alignment");
    }
    let (successor, published) = finite_attempt
        .expect("positive finite error admits its actually previewed joint successor");
    let publication = published.deposit.present().unwrap();
    assert!(matches!(publication.contact_candidate_scope, Some(ContactCandidateScope::RecordedConditional { .. })));
    let mut actual_contact_moves = 0usize;
    for contact in 0..field.contacts().len() {
        for (family, (before, after)) in super::super::factors(&theta, contact)
            .into_iter()
            .zip(super::super::factors(&successor, contact))
            .enumerate()
        {
            if before.subtract(after).unwrap().entries().iter().any(|entry| !entry.is_zero()) {
                actual_contact_moves += 1;
            }
            let previewed = publication.joint_contact_deltas.iter().find(|(locus, f, _)| {
                *locus == Locus::Channel(contact) && *f == Family::Factor(family)
            });
            if let Some((_, _, delta)) = previewed {
                assert_eq!(delta.iter().any(|entry| !entry.is_zero()),
                    before.subtract(after).unwrap().entries().iter().any(|entry| !entry.is_zero()),
                    "preview metadata agrees with the authoritative raw producer-to-successor factor delta");
            }
        }
    }
    let receiver = &field.receivers()[0];
    let actual_receiver_moves = usize::from(theta.receiving_map(receiver.ring).unwrap()
        .subtract(successor.receiving_map(receiver.ring).unwrap()).unwrap()
        .entries().iter().any(|entry| !entry.is_zero()));
    let previewed_receiver_count = publication.joint_receiver_deltas.iter()
        .filter(|(_, delta)| delta.entries().iter().any(|entry| !entry.is_zero())).count();
    eprintln!("strict_finite_published raw_CKD_families={actual_contact_moves} raw_R_maps={actual_receiver_moves} previewed_CKD_families={} previewed_R_maps={previewed_receiver_count}", publication.joint_contact_deltas.len());
    if require_actual_ckd {
        assert!(actual_contact_moves > 0, "the finer predeclared mesh lands actual C/K/D material");
        assert!(actual_receiver_moves > 0, "the finer predeclared mesh also lands actual R material");
    } else {
        assert_eq!(actual_contact_moves, 0, "the grain-one finite center erases this C/K/D move");
        assert!(actual_receiver_moves > 0, "the grain-one selector still moves actual R material");
    }
    if let Some(probe) = probe.as_ref() {
        for candidate in probe.candidates.iter().filter(|term| {
            matches!(term.locus, Locus::Channel(_))
                && matches!(term.family, Family::Factor(_))
                && term.actual_raw_delta.iter().any(|delta| !delta.is_zero())
        }) {
            let (contact, family) = match (candidate.locus, candidate.family) {
                (Locus::Channel(contact), Family::Factor(family)) => (contact, family),
                _ => unreachable!(),
            };
            let raw_delta = super::super::factors(&successor, contact)[family]
                .subtract(super::super::factors(&theta, contact)[family])
                .unwrap();
            assert_eq!(candidate.actual_raw_delta, raw_delta.entries().to_vec(),
                "the selector's same candidate delta is the actual published raw factor change");
            let exact_gradient = exact_gradients
                .iter()
                .find(|(locus, family, _)| *locus == candidate.locus && *family == candidate.family)
                .map(|(_, _, gradient)| gradient)
                .expect("each actual CKD displacement has its matched exact comparison gradient");
            let exact_same_candidate_pairing: Rat = exact_gradient
                .iter()
                .zip(&candidate.actual_raw_delta)
                .map(|(gradient, delta)| gradient * delta)
                .sum();
            assert!((candidate.center_pairing.clone() - exact_same_candidate_pairing).abs() <= candidate.error_defect.clone());
            assert!(candidate.robust_lower_unit.is_positive());
        }
    } else {
        eprintln!("strict_finite_preview_grade=unpreviewed; raw producer-to-successor matrices are authoritative");
    }
    assert_eq!(successor.commit(), publication.commit);

    // Keep the actual carried state for the later same-action comparison in the separate
    // existing continuation control. These receipts also pin the two pressure words' carries.
    assert_eq!(second_carry.ticks, ticks * 2);
    assert_eq!(exact_second_carry.ticks, ticks * 2);

    if require_actual_ckd {
        // Continue the same accepted finite action through its canonical held carry and actual
        // returned opening. The exact differential is transported to this same successor and
        // then run on the returned Word's actual operands, not an ideal inverse chart.
        let canonical_held = published.receipt.held.clone();
        let actual_opening = published.receipt.opened.clone();
        let opening_residuals = published.receipt.opening_contact_remainders.clone();
        let finite_post_word = published.forward.into_present().unwrap();
        assert_eq!(finite_post_word.change().unwrap(), actual_opening.change);
        assert_eq!(finite_post_word.recording_carry().unwrap().ticks(), ticks * 2);
        for (contact, [_, rate_residual]) in opening_residuals.iter().enumerate() {
            for (opened_rate, (held_rate, residual)) in finite_post_word
                .change().unwrap().states[contact][1]
                .iter()
                .zip(canonical_held.change.states[contact][1].iter().zip(rate_residual))
            {
                assert_eq!(opened_rate + residual, *held_rate,
                    "the actual successor's opened rate plus its recorded residual is the canonical held rate");
            }
        }
        let identity = ExactRatMatrix::identity(finite_after_second.coordinates().len()).unwrap();
        let receiver_ring = receiver.ring;
        let finite_rebased = finite_after_second
            .rebased_with_receiving_translation(
                &field, &current, &successor, &second_carry, &canonical_held, &identity, receiver_ring,
            )
            .expect("the finite J and actual applied R transport through the complete canonical rebase")
            .rebound_opening(&finite_post_word, &canonical_held.change)
            .expect("the finite J binds to the actual opened representative and residual");
        let exact_identity = ExactRatMatrix::identity(exact_after_second.coordinates().len()).unwrap();
        let exact_rebased = exact_after_second
            .rebased_with_receiving_translation(
                &field, &current, &successor, &exact_second_carry, &canonical_held, &exact_identity, receiver_ring,
            )
            .expect("the independent exact J transports to the same finite-published successor/canonical carry")
            .rebound_opening(&finite_post_word, &canonical_held.change)
            .expect("the exact J binds to that same actual finite-opened representative");
        assert_eq!(finite_rebased.coordinates(), exact_rebased.coordinates());
        assert!(finite_rebased.column_radii().iter().flatten().any(|radius| !radius.is_zero()));

        let recording = finite_post_word.recording_carry().unwrap();
        let actual_ops = finite_post_word.operands().clone();
        let storage_zero = canonical_held.change.storage.iter()
            .map(|storage| vec![Rat::zero(); storage.len()]).collect::<Vec<_>>();
        let source_binding = finite_post_word.native_source.clone();
        let mut exact_post_word = Word::continuing_recorded(
            &field, actual_ops, &canonical_held.change, &storage_zero, &recording,
        ).unwrap();
        exact_post_word.native_source = source_binding.clone();
        exact_post_word.restore_contact_solve_feedback(&canonical_held).unwrap();
        assert_eq!(exact_post_word.reception_end().unwrap().contact_feedback,
            finite_post_word.reception_end().unwrap().contact_feedback,
            "the exact oracle carries the actual same solved-output future before ticks");
        assert_eq!(exact_post_word.operands(), finite_post_word.operands(),
            "the exact oracle executes the actual post-publication Word operators");
        assert_eq!(exact_post_word.change(), finite_post_word.change());
        assert_eq!(exact_post_word.recording_carry().unwrap(), recording);
        assert_eq!(exact_post_word.native_source, source_binding);
        let finite_opened = finite_rebased.opened(&finite_post_word).unwrap();
        let exact_opened = exact_rebased.opened(&exact_post_word).unwrap();
        let post_phases = ReceivingPhases::declare(&field, &successor, &current, &receiver).unwrap();
        let mut finite_post_word = finite_post_word;
        let (finite_after_third, finite_third_run) = finite_rebased
            .run_recorded_with_station_response(
                &mut finite_post_word, &finite_opened, &post_phases,
                finite_rebased.station_response_budget(), &wave, ticks * 2,
            )
            .unwrap();
        let (exact_after_third, exact_third_run) = exact_rebased
            .run_recorded_with_station_response(
                &mut exact_post_word, &exact_opened, &post_phases,
                exact_rebased.station_response_budget(), &wave, ticks * 2,
            )
            .unwrap();
        assert_eq!(finite_post_word.change(), exact_post_word.change(),
            "both differential owners advance the same actual third supplied-pressure primal Word");
        assert_eq!(finite_post_word.recording_carry().unwrap(), exact_post_word.recording_carry().unwrap());
        assert_eq!(finite_post_word.reception_end().unwrap().contact_feedback,
            exact_post_word.reception_end().unwrap().contact_feedback,
            "both differential owners preserve the same actual third-Word solved-output future");
        assert_eq!(finite_post_word.recording_carry().unwrap().ticks(), ticks * 3);
        assert!(finite_post_word.recording.as_ref().unwrap().ticks.iter().any(|tick| !tick.incident.is_zero()));
        assert!(finite_post_word.field_balances().unwrap().iter().all(|balance| balance.closes()));
        assert!(exact_post_word.field_balances().unwrap().iter().all(|balance| balance.closes()));
        let third_recording_ticks = finite_post_word.recording_carry().unwrap().ticks();
        let finite_third_source = finite_post_word.native_source.as_ref().unwrap().2.clone();
        assert!(finite_after_third.column_radii().iter().flatten().any(|radius| !radius.is_zero()));
        for ((finite_column, exact_column), radii) in finite_after_third
            .columns().iter().zip(exact_after_third.columns()).zip(finite_after_third.column_radii())
        {
            assert_eq!(values(finite_column).count(), values(&exact_column).count());
            for ((finite, exact), radius) in values(finite_column).zip(values(&exact_column)).zip(radii) {
                assert!((finite - exact).abs() <= radius.clone(),
                    "the finite component enclosure contains every coordinate of the exact third-Word J");
            }
        }
        let targets = crate::hnn::tests::support::encoded(&field, &[0]);
        let mut finite_comparison = finite_post_word.compare_contacts_held(
            0, &targets, &[true], &finite_after_third, &finite_opened,
            finite_third_run, finite_after_third.reading().clone(),
        ).unwrap();
        let exact_comparison = exact_post_word.compare_contacts_held(
            0, &targets, &[true], &exact_after_third, &exact_opened,
            exact_third_run, exact_after_third.reading().clone(),
        ).unwrap();
        for (label, finite, exact, radii) in [
            ("total", &finite_comparison.total, &exact_comparison.total, &finite_comparison.total_radius),
            ("current", &finite_comparison.within_word, &exact_comparison.within_word, &finite_comparison.within_word_radius),
            ("carried", &finite_comparison.carried, &exact_comparison.carried, &finite_comparison.carried_radius),
        ] {
            assert_eq!(finite.len(), exact.len(), "the {label} third-Word comparison shape agrees");
            assert_eq!(finite.len(), radii.len(), "the {label} comparison has component radii");
            for ((center, oracle), radius) in finite.iter().zip(exact).zip(radii) {
                assert!((center - oracle).abs() <= radius.clone(),
                    "the third-Word {label} comparison encloses the same-action exact oracle");
            }
        }
        eprintln!("strict_finer_third_word ticks={} finite_E_nonzero=true full_J_and_total_current_carried_enclosed=true",
            third_recording_ticks);

        let exact_later_gradients = exact_comparison.reaction.as_ref().unwrap().1.factors().iter()
            .map(|step| (step.gradient.locus(), step.gradient.family(),
                step.gradient.entries().cloned().collect::<Vec<_>>()))
            .collect::<Vec<_>>();
        if let Some((later_cut, later_deposit)) = finite_comparison.reaction.take() {
            crate::hnn::constitution::reset_last_robust_contact_candidate();
            let later_attempt = later_cut.continue_deposited(
                &field, &current,
                &finite_third_source,
                &later_deposit, &mut Charts::new(),
            );
            let later_probe = crate::hnn::constitution::take_last_robust_contact_candidate();
            if let Some(candidate) = later_probe.as_ref().and_then(|reading| reading.candidates.iter().find(|term| {
                matches!(term.locus, Locus::Channel(_))
                    && matches!(term.family, Family::Factor(_))
                    && term.actual_raw_delta.iter().any(|delta| !delta.is_zero())
            })) {
                let exact_gradient = exact_later_gradients.iter()
                    .find(|(locus, family, _)| *locus == candidate.locus && *family == candidate.family)
                    .map(|(_, _, gradient)| gradient)
                    .expect("the same third-Word exact comparison supplies the candidate's factor gradient");
                let exact_pairing: Rat = exact_gradient.iter().zip(&candidate.actual_raw_delta)
                    .map(|(gradient, delta)| gradient * delta).sum();
                assert!((candidate.center_pairing.clone() - exact_pairing).abs()
                    <= candidate.error_defect.clone(),
                    "the later finite candidate is paired with the exact gradient on this same actual delta");
            }
            match later_attempt {
                Ok((later_successor, later_return)) => {
                    let later_publication = later_return.deposit.present().unwrap();
                    let actual_ckd = raw_contact_family_moves(&field, &successor, &later_successor);
                    let actual_r = raw_receiver_moves(&successor, &later_successor, receiver_ring);
                    eprintln!("strict_finer_later_publication raw_CKD_families={actual_ckd} raw_R_moved={actual_r} candidate_terms={}",
                        later_probe.as_ref().map_or(0, |reading| reading.candidates.len()));
                    if let Some((contact, family)) = later_probe.as_ref().and_then(|reading| reading.candidates.iter()
                        .find(|term| matches!(term.locus, Locus::Channel(_))
                            && matches!(term.family, Family::Factor(_))
                            && term.actual_raw_delta.iter().any(|delta| !delta.is_zero()))
                        .and_then(|term| match (term.locus, term.family) {
                            (Locus::Channel(contact), Family::Factor(family)) => Some((contact, family)),
                            _ => None,
                        }))
                    {
                        let raw_delta = super::super::factors(&later_successor, contact)[family]
                            .subtract(super::super::factors(&successor, contact)[family]).unwrap();
                        let probe_delta = later_probe.as_ref().unwrap().candidates.iter()
                            .find(|term| term.locus == Locus::Channel(contact) && term.family == Family::Factor(family))
                            .unwrap().actual_raw_delta.clone();
                        assert_eq!(probe_delta, raw_delta.entries().to_vec(),
                            "later preview movement equals the actual same-family published matrix delta");
                    }
                    let _ = later_publication;
                }
                Err(error) => eprintln!("strict_finer_later_publication refused={error:?}; no later matrix movement is claimed"),
            }
        }
    }
}

#[test]
fn unchanged_unpumped_conditional_operator_is_reused_across_actual_ticks() {
    let (field, mut theta, _current) = gain::tests::fixture();
    for ring in 0..field.rings().len() {
        let width = field.ring(ring).width();
        let identity = ExactRatMatrix::identity(width).unwrap();
        theta = theta
            .with_ring_resonator(
                &field,
                ring,
                ResonatorMaterial::new(
                    identity.clone(),
                    identity.scaled(&rat(1, 8)),
                    identity.scaled(&rat(1, 16)),
                    None,
                )
                .unwrap(),
            )
            .unwrap();
    }
    let reading = run_recorded_and_compare(theta, false);
    assert!(reading.reading().next_tick > 1);
    assert_eq!(
        reading.reading().operator_basis_evaluations,
        reading.reading().state_coordinates,
        "one unchanged exact operator compiles its basis once and reuses it"
    );
}

fn cached_homogeneous_image(
    word: &mut Word<'_>,
    input: &EndChange,
    cache: &TickOperatorCache,
) -> EndChange {
    let shape = word.change().unwrap();
    let mut decoded = None;
    word.run_live(1, &mut |tick| {
        let packed = IntegralEndChange::encode(input);
        let forcing = vec![Rat::zero(); values(&shape).count()];
        let actual = cache.apply(tick.operands, tick, &shape, &packed, &forcing)?;
        let oracle = crate::hnn::prediction::physical_signed_tick_driven(
            tick.operands,
            input,
            tick.clock,
            None,
            tick.recorded,
        )?;
        assert_eq!(
            actual.decode(),
            oracle,
            "compiled exact map decodes to its native tick image"
        );
        decoded = Some(actual.decode());
        Ok(())
    })
    .unwrap();
    decoded.unwrap()
}

#[test]
fn cache_rebuilds_for_equal_shape_and_clock_when_actual_native_operators_differ() {
    let (field, theta, current) = fixture();
    let identity = ExactRatMatrix::identity(field.ring(0).width()).unwrap();
    let changed = theta
        .clone()
        .with_ring_resonator(
            &field,
            0,
            ResonatorMaterial::new(
                identity.clone(),
                identity.scaled(&rat(1, 2)),
                identity.scaled(&rat(1, 16)),
                None,
            )
            .unwrap(),
        )
        .unwrap();
    let operands_a = Operands::at_cut(&field, &theta, &current).unwrap();
    let operands_b = Operands::at_cut(&field, &changed, &current).unwrap();
    assert_ne!(operands_a, operands_b);
    let shape_a = EndChange::rest(&field, &operands_a);
    let mut probe = shape_a.clone();
    probe.storage[0][0] = rat(1, 3);
    probe.states[0][1][0] = rat(2, 5);
    probe.resonators[0].as_mut().unwrap()[0][0] = rat(3, 7);
    let mut word_a = Word::on_operands(&field, operands_a, shape_a.storage.clone()).unwrap();
    let shape_b = EndChange::rest(&field, &operands_b);
    let mut word_b = Word::on_operands(&field, operands_b, shape_b.storage.clone()).unwrap();
    let cache = TickOperatorCache::new();

    let first = cached_homogeneous_image(&mut word_a, &probe, &cache);
    let second = cached_homogeneous_image(&mut word_b, &probe, &cache);
    assert_ne!(
        first, second,
        "the resident operator follows actual resonator material"
    );
}

#[test]
fn cache_rebuilds_when_actual_material_changes_at_the_same_operand_address() {
    let (field, theta_a, current) = fixture();
    let identity = ExactRatMatrix::identity(field.ring(0).width()).unwrap();
    let theta_b = theta_a
        .clone()
        .with_ring_resonator(
            &field,
            0,
            ResonatorMaterial::new(
                identity.clone(),
                identity.scaled(&rat(1, 2)),
                identity.scaled(&rat(1, 16)),
                None,
            )
            .unwrap(),
        )
        .unwrap();
    let operands_a = Operands::at_cut(&field, &theta_a, &current).unwrap();
    let operands_b = Operands::at_cut(&field, &theta_b, &current).unwrap();
    let shape = EndChange::rest(&field, &operands_a);
    let mut probe = shape.clone();
    probe.storage[0][0] = rat(1, 3);
    probe.states[0][1][0] = rat(2, 5);
    probe.resonators[0].as_mut().unwrap()[0][0] = rat(3, 7);
    let mut word = Word::on_operands(&field, operands_a.clone(), shape.storage.clone()).unwrap();
    word.run_live(1, &mut |_| Ok(())).unwrap();
    let tick = word.last_executed().unwrap();
    let mut same_address = Box::new(operands_a);
    let address = &*same_address as *const Operands;
    let cache = TickOperatorCache::new();
    let packed = IntegralEndChange::encode(&probe);
    let zero = vec![Rat::zero(); values(&shape).count()];
    let first = cache
        .apply(&same_address, &tick, &shape, &packed, &zero)
        .unwrap()
        .decode();

    *same_address = operands_b;
    assert_eq!(address, &*same_address as *const Operands);
    let second = cache
        .apply(&same_address, &tick, &shape, &packed, &zero)
        .unwrap()
        .decode();
    let oracle = crate::hnn::prediction::physical_signed_tick_driven(
        &same_address,
        &probe,
        tick.clock,
        None,
        tick.recorded,
    )
    .unwrap();
    assert_eq!(second, oracle);
    assert_ne!(
        first, second,
        "the stamp reads actual material values, not address"
    );
}

#[test]
fn cache_recompiles_when_the_same_conditional_map_switches_between_exact_and_finite_columns() {
    let (field, theta, current) = fixture();
    let operands = Operands::at_cut(&field, &theta, &current).unwrap();
    let shape = EndChange::rest(&field, &operands);
    let mut probe = shape.clone();
    probe.storage[0][0] = rat(1, 3);
    probe.states[0][1][0] = rat(2, 5);
    probe.resonators[0].as_mut().unwrap()[0][0] = rat(3, 7);
    let mut word = Word::on_operands(&field, operands.clone(), shape.storage.clone()).unwrap();
    word.run_live(1, &mut |_| Ok(())).unwrap();
    let tick = word.last_executed().unwrap();
    let dimension = values(&shape).count();
    let forcing = vec![Rat::zero(); dimension];
    let cache = TickOperatorCache::new();
    let unit = integer(1);

    let exact = IntegralEndChange::encode(&probe);
    let exact_image = cache.apply(&operands, &tick, &shape, &exact, &forcing).unwrap();
    assert_eq!(
        exact_image.decode(),
        crate::hnn::prediction::physical_signed_tick_driven(
            &operands, &probe, tick.clock, None, tick.recorded,
        )
        .unwrap()
    );
    assert_eq!(cache.basis_evaluations(), dimension);

    let mesh = vec![integer(1); dimension];
    let one_tick_absolute_map =
        absolute_conditional_map(&operands, &probe, tick.clock, tick.recorded);
    let opening_radius = values(&probe)
        .map(|value| {
            let rounded = nearest_to_mesh(value, &unit);
            ceil_to_mesh(&(value - rounded).abs(), &unit)
        })
        .collect::<Vec<_>>();
    let envelope = (0..dimension)
        .map(|row| {
            let propagated: Rat = one_tick_absolute_map[row]
                .iter()
                .zip(&opening_radius)
                .map(|(coefficient, radius)| coefficient * radius)
                .sum();
            ceil_to_mesh(&(propagated + rat(3, 2)), &unit)
        })
        .collect::<Vec<_>>();
    let finite = IntegralEndChange::encode(&probe)
        .with_finite_policy(&mesh, &mesh, &envelope)
        .unwrap();
    assert!(finite.has_radius());
    let finite_image = cache.apply(&operands, &tick, &shape, &finite, &forcing).unwrap();
    assert!(finite_image.has_radius());
    let oracle = crate::hnn::prediction::physical_signed_tick_driven(
        &operands,
        &finite.decode(),
        tick.clock,
        None,
        tick.recorded,
    )
    .unwrap();
    let expected_center = values(&oracle)
        .map(|value| nearest_to_mesh(value, &unit))
        .collect::<Vec<_>>();
    let finite_decoded = finite_image.decode();
    assert_eq!(values(&finite_decoded).cloned().collect::<Vec<_>>(), expected_center);
    for ((center, exact), radius) in values(&finite_decoded)
        .zip(values(&oracle))
        .zip(finite_image.decoded_radius())
    {
        assert!((center - exact).abs() <= radius);
    }
    assert_eq!(
        cache.basis_evaluations(),
        2 * dimension,
        "a cache entry compiled for an exact column cannot be reused for a finite-radius column"
    );
}

#[test]
fn foreign_flat_shape_and_phase_refuse_before_the_column_or_word_changes() {
    let (field, theta, current) = fixture();
    let word = recorded_word(&field, &theta, &current);
    let phases = ReceivingPhases::declare(&field, &theta, &current, &field.receivers()[0]).unwrap();
    let held = HeldContactVariation::begin_on_word(
        &word,
        budget(&word, &phases, phases.junction_steps()),
        ContactVariationAction::RealizedFactorTranslation,
    )
    .unwrap();
    let before_columns = held.columns();
    let before_reading = held.reading().clone();
    let before_recording = word.recording_carry().unwrap();
    let cache_operands = Operands::at_cut(&field, &theta, &current).unwrap();
    let cache_shape = EndChange::rest(&field, &cache_operands);
    let mut cache_word =
        Word::on_operands(&field, cache_operands, cache_shape.storage.clone()).unwrap();
    let shape = cache_word.change().unwrap();
    let packed = IntegralEndChange::encode(&shape);
    let cache = TickOperatorCache::new();
    let mut tick_result = None;
    cache_word
        .run_live(1, &mut |tick| {
            tick_result = Some((tick.clock, tick.recorded));
            Ok(())
        })
        .unwrap();
    let tick = cache_word.last_executed().unwrap();
    let ops = tick.operands.clone().unsplit().unwrap();
    let zero = vec![Rat::zero(); values(&shape).count()];

    let mut other_partition = shape.clone();
    let moved = other_partition.storage[0].pop().unwrap();
    other_partition.storage[1].push(moved);
    assert_eq!(values(&other_partition).count(), values(&shape).count());
    assert!(
        cache
            .apply(&ops, &tick, &other_partition, &packed, &zero)
            .is_err()
    );

    let mut other_phase = shape.clone();
    other_phase.resonator_phases[0] =
        Some(other_phase.resonator_phases[0].unwrap().wrapping_add(1));
    assert_eq!(values(&other_phase).count(), values(&shape).count());
    assert!(
        cache
            .apply(&ops, &tick, &other_phase, &packed, &zero)
            .is_err()
    );

    let mut poisoned = held.clone();
    let mut wrong = before_columns.clone();
    wrong[0].resonator_phases[0] = Some(wrong[0].resonator_phases[0].unwrap().wrapping_add(1));
    poisoned
        .columns
        .set(wrong.iter().map(IntegralEndChange::encode).collect())
        .unwrap();
    assert!(poisoned.opened(&word).is_err());
    assert_eq!(poisoned.reading(), &before_reading);
    assert_eq!(poisoned.columns(), wrong);
    assert_eq!(word.recording_carry().unwrap(), before_recording);
    assert_eq!(
        word.ticks(),
        0,
        "shape refusal leaves the native Word at its opening"
    );
    assert_eq!(tick_result, Some((0, None)));
}

#[test]
fn signed_factor_representatives_keep_their_distinct_conditional_forcing() {
    let (_, theta, _) = fixture();
    let original = theta.contact_storage(0).clone();
    let negated = original.scaled(&(-integer(1)));
    let theta_negated = theta
        .clone()
        .with_channel(
            0,
            negated,
            theta.contact_stiffness(0).clone(),
            theta.contact_dissipation(0).clone(),
        )
        .unwrap();
    let left = run_recorded_and_compare(theta, false);
    let right = run_recorded_and_compare(theta_negated, false);
    assert_ne!(
        left.columns(),
        right.columns(),
        "equal C=FFᵀ does not erase factor provenance from b"
    );
}

#[test]
fn full_decoded_columns_survive_the_native_held_rebase() {
    let (field, theta, current) = fixture();
    let operands = Operands::exact_at_cut(&field, &theta, &current).unwrap();
    let mut seed = EndChange::rest(&field, &operands);
    seed.states[0][1][0] = rat(2, 3);
    seed.storage[1][0] = rat(5, 7);
    let nothing = seed
        .storage
        .iter()
        .map(|wave| vec![Rat::zero(); wave.len()])
        .collect::<Vec<_>>();
    let carry = Word::continuing(&field, operands.clone(), &seed, &nothing, 0)
        .unwrap()
        .reception_end()
        .unwrap();
    let mut word =
        Word::continuing(&field, operands, &carry.change, &nothing, carry.ticks).unwrap();
    word.native_source = Some((
        theta.clone(),
        current.clone(),
        Arc::new(crate::hnn::moment::SourceMoment::open(&field, &current)),
        carry.change.support(&field),
    ));
    let parameters = 12;
    let state_coordinates = values(&carry.change).count();
    let mut variation = HeldContactVariation::begin_on_word(
        &word,
        VariationBudget {
            ratios: parameters * state_coordinates,
            bits: CAMPAIGN_ONE_BUDGET,
            column_ticks: 0,
        },
        ContactVariationAction::FixedMaterial,
    )
    .unwrap();
    let mut before = variation.columns();
    before[0].storage[1][0] = rat(1, 11);
    before[0].states[0][1][0] = rat(3, 13);
    before[0].resonators[0].as_mut().unwrap()[1][0] = rat(2, 17);
    variation
        .columns
        .set(before.iter().map(IntegralEndChange::encode).collect())
        .unwrap();
    variation.read_bits().unwrap();
    let identity = ExactRatMatrix::identity(parameters).unwrap();

    let rebased = variation
        .rebased(&field, &current, &theta, &carry, &carry, &identity)
        .unwrap();

    assert_eq!(
        rebased.columns(),
        before,
        "rebase preserves every decoded state coordinate"
    );
    assert_eq!(rebased.reading(), variation.reading());
    assert!(rebased.columns()[0].storage[1][0] == rat(1, 11));
    assert!(rebased.columns()[0].states[0][1][0] == rat(3, 13));
    assert!(rebased.columns()[0].resonators[0].as_ref().unwrap()[1][0] == rat(2, 17));
}

#[test]
fn resident_installs_finite_future_atomically_then_uses_it_on_the_next_common_passage() {
    let (field, theta, current) =
        crate::hnn::physical::contact::recorded_contact_tests::fixture();
    let receiver = field.receivers()[0].clone();
    let phases = crate::hnn::tests::learning::phases(&field, &theta, &current);
    let ticks = phases.junction_steps();
    let empty = crate::hnn::tests::support::encoded(&field, &[]);
    let wave = MatchedWave::new(
        integer(2),
        field.step().clone(),
        (0..3 * ticks)
            .map(|k| rat((k as i64 % 3) + 1, 7))
            .collect(),
    )
    .unwrap();
    let mut resident_view = PhysicalReceiver::new(
        &field,
        theta.clone(),
        current.clone(),
        crate::hnn::word::WordOpening::Rest,
    )
    .unwrap();

    let budget_ops = Operands::at_cut_charted(
        &field,
        resident_view.constitution(),
        resident_view.current(),
        &mut Charts::new(),
    )
    .unwrap();
    let shape = EndChange::rest(&field, &budget_ops);
    let state_coordinates = values(&shape).count();
    let parameters: usize = (0..field.contacts().len())
        .map(|contact| {
            [
                theta.contact_storage(contact),
                theta.contact_stiffness(contact),
                theta.contact_dissipation(contact),
            ]
            .iter()
            .map(|factor| factor.rows() * factor.columns())
            .sum::<usize>()
        })
        .sum();
    let finite_extent = 6 * (parameters * state_coordinates) + state_coordinates + parameters + 1;
    let receiving_rows = theta.receiving_map(receiver.ring).unwrap().rows();
    let station_extent = phases.aperture() * receiving_rows * (2 * parameters + state_coordinates);
    let budget = VariationBudget {
        ratios: (parameters * state_coordinates)
            .max((parameters + state_coordinates) * phases.aperture() * 4)
            .max(finite_extent)
            .max(station_extent),
        bits: CAMPAIGN_ONE_BUDGET,
        column_ticks: 3 * ticks * (parameters + state_coordinates),
    };

    let first = resident_view
        .receive_recorded_contact_blind(
            &empty,
            &receiver,
            &wave,
            0,
            Some(RecordingDeclaration {
                ring: 0,
                coordinate: 0,
                lattice: Some(Lattice::new(32)),
            }),
            Some(budget),
        )
        .unwrap();
    assert!(first.closes());
    let before_primal = resident_view.resident().carried().unwrap().clone();
    let before_recording = resident_view.resident().recording().unwrap().clone();
    let before_held = resident_view
        .resident()
        .held_contact_variation()
        .unwrap()
        .clone();
    let before_reading = before_held.reading().clone();

    assert!(resident_view
        .declare_finite_contact_error_future(rat(1, 2), Vec::new())
        .is_err());
    assert_eq!(resident_view.resident().carried(), Some(&before_primal));
    assert_eq!(resident_view.resident().recording(), Some(&before_recording));
    let after_refusal = resident_view.resident().held_contact_variation().unwrap();
    assert_eq!(after_refusal.reading(), &before_reading);
    assert_eq!(after_refusal.columns(), before_held.columns());
    assert_eq!(after_refusal.column_radii(), before_held.column_radii());

    let mut current_charts = resident_view.resident().reception_charts();
    let actual_ops = Operands::at_cut_charted(
        &field,
        resident_view.constitution(),
        resident_view.current(),
        &mut current_charts,
    )
    .unwrap();
    let current_columns = before_held.columns();
    let state_unit = actual_ops.lattice().unwrap().transient().unit();
    let state_quantum = super::super::dual_scales(&actual_ops, &current_columns[0])
        .into_iter()
        .map(|scale| &state_unit * scale)
        .collect::<Vec<_>>();
    let raw_basis_units = before_held
        .coordinates()
        .iter()
        .map(|coordinate| theta.lattice(Locus::Channel(coordinate.contact)).unwrap().unit())
        .collect::<Vec<_>>();
    let envelopes = finite_future_envelopes(
        &actual_ops,
        &current_columns,
        &state_quantum,
        &raw_basis_units,
        &rat(1, 2),
        ticks * 2,
        Some(0),
    );
    resident_view
        .declare_finite_contact_error_future(rat(1, 2), envelopes)
        .expect("the public Resident installer admits the actual finite future at its recorded point");
    assert_eq!(resident_view.resident().carried(), Some(&before_primal));
    assert_eq!(resident_view.resident().recording(), Some(&before_recording));
    assert!(resident_view
        .resident()
        .held_contact_variation()
        .unwrap()
        .column_radii()
        .iter()
        .flatten()
        .any(|radius| !radius.is_zero()));

    let observed = crate::hnn::tests::support::encoded(&field, &[0]);
    let next = resident_view
        .communicate_recorded_contact(
            &empty,
            &receiver,
            &wave,
            ticks,
            None,
            None,
            |_| {
                Some(ContactObservation {
                    observed: observed.clone(),
                    compared: vec![true],
                })
            },
        )
        .unwrap();
    assert!(next.closes());
    assert_eq!(next.recording.as_ref().unwrap().ticks(), 2 * ticks);
    assert!(next.closes());
    assert!(next
        .held_publication
        .as_ref()
        .unwrap()
        .as_ref()
        .is_some_and(|publication| publication.publication.joint.is_some()));
    assert!(resident_view
        .resident()
        .held_contact_variation()
        .unwrap()
        .column_radii()
        .iter()
        .flatten()
        .any(|radius| !radius.is_zero()));
}

struct MatchedPanelReference {
    calls: usize,
    invalidated: bool,
    malformed: bool,
}

impl ConditionalColumnRealization for MatchedPanelReference {
    fn advance(&mut self, tick: &ConditionalColumnTick<'_>) -> Result<ConditionalColumnImage, HnnError> {
        self.calls += 1;
        assert!(!self.invalidated);
        assert_eq!(tick.operator().recorded_ring(), Some(0));
        assert_eq!(tick.centers().len(), tick.directions().len());
        assert!(tick.center_meshes().iter().flatten().all(Rat::is_positive));
        assert_eq!(tick.center_meshes(), tick.radius_meshes());
        let mut image = tick.reference_image()?;
        if self.malformed { image.centers.pop(); }
        Ok(image)
    }
    fn additional_bits(&self) -> Result<u64, HnnError> { Ok(0) }
    fn invalidate(&mut self) { self.invalidated = true; }
}

/// The public common-machine seam, not a coefficient-only export. An explicit host
/// control realization returns the SAME old native finite image; the actual native
/// importer, current/carried ratio, cut, joint publication and later free Word consume it.
#[test]
fn realized_panel_is_consumed_by_the_native_comparison_publication_and_next_free_word() {
    let (field, theta, current) = crate::hnn::physical::contact::recorded_contact_tests::fixture();
    let receiver = field.receivers()[0].clone();
    let phases = ReceivingPhases::declare(&field, &theta, &current, &receiver).unwrap();
    let ticks = phases.junction_steps();
    let empty = crate::hnn::tests::support::encoded(&field, &[]);
    let wave = MatchedWave::new(integer(2), field.step().clone(),
        (0..3*ticks).map(|k| rat((k as i64 % 3)+1,7)).collect()).unwrap();
    let mut host = PhysicalReceiver::new(&field, theta.clone(), current.clone(), WordOpening::Rest).unwrap();
    let (probe, _, _) = native_recorded_word(&field, &theta, &current);
    let p = parameter_coordinates(&probe);
    let s = values(&probe.change().unwrap()).count();
    let rows = phases.aperture() * theta.receiving_map(receiver.ring).unwrap().rows();
    let budget = VariationBudget {
        ratios: (6*p*s+s+p+1).max(rows*(2*p+s)), bits: CAMPAIGN_ONE_BUDGET,
        column_ticks: 3*ticks*(p+s),
    };
    host.receive_recorded_contact_blind(&empty, &receiver, &wave, 0,
        Some(RecordingDeclaration { ring:0, coordinate:0, lattice:Some(Lattice::new(32)) }),
        Some(budget)).unwrap();
    let held = host.resident().held_contact_variation().unwrap();
    let columns = held.columns();
    let ops = Operands::at_cut_charted(&field, host.constitution(), host.current(), &mut Charts::new()).unwrap();
    let quantum = dual_scales(&ops, &columns[0]).into_iter()
        .map(|scale| ops.lattice().unwrap().transient().unit()*scale).collect::<Vec<_>>();
    let raw = held.coordinates().iter().map(|d|
        host.constitution().lattice(Locus::Channel(d.contact)).unwrap().unit()).collect::<Vec<_>>();
    let grain = rat(1,65536);
    let envelopes = finite_future_envelopes(&ops.clone().unsplit().unwrap(), &columns,
        &quantum, &raw, &grain, 2*ticks, Some(0));
    host.declare_finite_contact_error_future(grain, envelopes).unwrap();
    let seed = host.resident().fork().unwrap();
    let mut realized = PhysicalReceiver::from_resident(&field, seed.fork().unwrap()).unwrap();
    let mut bad = PhysicalReceiver::from_resident(&field, seed).unwrap();
    let mut reference = MatchedPanelReference { calls:0, invalidated:false, malformed:false };
    let mut malformed = MatchedPanelReference { calls:0, invalidated:false, malformed:true };
    let before_carry = bad.resident().carried().cloned();
    let before_recording = bad.resident().recording().cloned();
    let before_columns = bad.resident().held_contact_variation().unwrap().columns();
    let before_radii = bad.resident().held_contact_variation().unwrap().column_radii();
    let before_theta = bad.constitution().clone();
    assert!(bad.receive_recorded_contact_continuing_blind_with_realization(&empty, &receiver,
        &wave, ticks, &mut malformed).is_err());
    assert_eq!(malformed.calls,1);
    assert!(malformed.invalidated);
    assert_eq!(bad.resident().carried(),before_carry.as_ref());
    assert_eq!(bad.resident().recording(),before_recording.as_ref());
    assert_eq!(bad.constitution(),&before_theta);
    assert_eq!(bad.resident().held_contact_variation().unwrap().columns(),before_columns);
    assert_eq!(bad.resident().held_contact_variation().unwrap().column_radii(),before_radii);
    // These return fully valid images for every tick. The actual native publisher
    // then refuses a wrong recording clock; executor-only invalidation cannot see it.
    for observed in [false, true] {
        let mut late = PhysicalReceiver::from_resident(&field, bad.resident().fork().unwrap()).unwrap();
        let before = format!("{:?}", late.resident());
        let mut advanced = MatchedPanelReference { calls:0, invalidated:false, malformed:false };
        let outcome = crate::hnn::physical::contact::with_realized_publication_clock_mismatch(|| {
            if observed {
                late.communicate_recorded_contact_region_continuing_with_realization(
                    &empty, &receiver, &wave, ticks, &mut advanced,
                    |_| Err(HnnError::Unadmitted { reason:"test comparison refusal before blind acknowledgement" }))
                    .map(|_| ())
            } else {
                late.receive_recorded_contact_continuing_blind_with_realization(
                    &empty, &receiver, &wave, ticks, &mut advanced).map(|_| ())
            }
        });
        assert!(matches!(outcome, Err(HnnError::Unadmitted {
            reason:"recorded publication keeps its actual crossing and immutable recording law",
        })));
        assert_eq!(advanced.calls,ticks, "every actual native image was completed");
        assert!(advanced.invalidated, "an unacknowledged native point cannot reuse its panel");
        assert_eq!(format!("{:?}", late.resident()),before, "late native refusal publishes no Resident field");
    }
    // An observer refusal that DOES publish its completed blind future is acknowledged.
    let mut no_score = PhysicalReceiver::from_resident(&field, bad.resident().fork().unwrap()).unwrap();
    let mut acknowledged = MatchedPanelReference { calls:0, invalidated:false, malformed:false };
    let completed = no_score.communicate_recorded_contact_region_continuing_with_realization(
        &empty, &receiver, &wave, ticks, &mut acknowledged,
        |_| Err(HnnError::Unadmitted { reason:"test comparison refusal with successful blind acknowledgement" })).unwrap();
    assert!(completed.closes());
    assert!(completed.held_comparison.is_err());
    assert!(completed.held_publication.as_ref().unwrap().is_none());
    assert_eq!(acknowledged.calls,ticks);
    assert!(!acknowledged.invalidated);
    assert_eq!(no_score.resident().recording().unwrap().ticks(),2*ticks);
    let target = crate::hnn::tests::support::encoded(&field, &[0]);
    let ordinary = host.communicate_recorded_contact_continuing(&empty,&receiver,&wave,ticks,
        |_| Some(ContactObservation { observed:target.clone(), compared:vec![true] })).unwrap();
    let returned = realized.communicate_recorded_contact_continuing_with_realization(
        &empty,&receiver,&wave,ticks,&mut reference,
        |_| Some(ContactObservation { observed:target.clone(), compared:vec![true] })).unwrap();
    assert!(ordinary.closes() && returned.closes());
    assert_eq!(returned.carry,ordinary.carry);
    assert_eq!(returned.recording,ordinary.recording);
    assert_eq!(returned.station_response,ordinary.station_response);
    let a=ordinary.held_comparison.as_ref().unwrap().as_ref().unwrap();
    let b=returned.held_comparison.as_ref().unwrap().as_ref().unwrap();
    assert_eq!(b.total,a.total);
    assert_eq!(b.carried,a.carried);
    assert_eq!(b.within_word,a.within_word);
    assert_eq!(b.total_radius,a.total_radius);
    assert!(returned.held_publication.as_ref().unwrap().is_some());
    assert_eq!(realized.constitution(),host.constitution());
    assert_eq!(raw_contact_family_moves(&field, &theta, host.constitution()),3);
    assert!(raw_receiver_moves(&theta,host.constitution(),receiver.ring));
    assert_eq!(realized.resident().held_contact_variation().unwrap().columns(),
        host.resident().held_contact_variation().unwrap().columns());
    assert_eq!(realized.resident().held_contact_variation().unwrap().column_radii(),
        host.resident().held_contact_variation().unwrap().column_radii());
    let ordinary=host.receive_recorded_contact_free(&empty,&receiver).unwrap();
    let returned=realized.receive_recorded_contact_free_with_realization(&empty,&receiver,&mut reference).unwrap();
    assert!(ordinary.closes() && returned.closes());
    assert_eq!(returned.carry,ordinary.carry);
    assert_eq!(returned.recording,ordinary.recording);
    assert_eq!(reference.calls,2*ticks);
    assert!(!reference.invalidated);
    assert_eq!(realized.resident().held_contact_variation().unwrap().columns(),
        host.resident().held_contact_variation().unwrap().columns());
    assert_eq!(realized.resident().held_contact_variation().unwrap().column_radii(),
        host.resident().held_contact_variation().unwrap().column_radii());
}

#[test]
fn midgrain_native_overlap_refusal_preserves_the_blind_future_and_later_reads_it() {
    let (field, theta, current) =
        crate::hnn::physical::contact::recorded_contact_tests::fixture();
    let receiver = field.receivers()[0].clone();
    let phases = crate::hnn::tests::learning::phases(&field, &theta, &current);
    let ticks = phases.junction_steps();
    let empty = crate::hnn::tests::support::encoded(&field, &[]);
    let observed = crate::hnn::tests::support::encoded(&field, &[0]);
    let wave = MatchedWave::new(
        integer(2),
        field.step().clone(),
        (0..3 * ticks)
            .map(|k| rat((k as i64 % 3) + 1, 7))
            .collect(),
    )
    .unwrap();
    let mut installer = PhysicalReceiver::new(
        &field,
        theta.clone(),
        current.clone(),
        crate::hnn::word::WordOpening::Rest,
    )
    .unwrap();

    let budget_ops = Operands::at_cut_charted(
        &field,
        installer.constitution(),
        installer.current(),
        &mut Charts::new(),
    )
    .unwrap();
    let shape = EndChange::rest(&field, &budget_ops);
    let states = values(&shape).count();
    let parameters: usize = (0..field.contacts().len())
        .map(|contact| {
            [theta.contact_storage(contact), theta.contact_stiffness(contact), theta.contact_dissipation(contact)]
                .iter()
                .map(|factor| factor.rows() * factor.columns())
                .sum::<usize>()
        })
        .sum();
    let finite_extent = 6 * parameters * states + states + parameters + 1;
    let receiving_rows = theta.receiving_map(receiver.ring).unwrap().rows();
    let station_extent = phases.aperture() * receiving_rows * (2 * parameters + states);
    let declared = VariationBudget {
        ratios: (parameters * states)
            .max((parameters + states) * phases.aperture() * 4)
            .max(finite_extent)
            .max(station_extent),
        bits: CAMPAIGN_ONE_BUDGET,
        column_ticks: 3 * ticks * (parameters + states),
    };
    let first = installer
        .receive_recorded_contact_blind(
            &empty,
            &receiver,
            &wave,
            0,
            Some(RecordingDeclaration { ring: 0, coordinate: 0, lattice: Some(Lattice::new(32)) }),
            Some(declared),
        )
        .unwrap();
    assert!(first.closes());
    let canonical_before = installer.resident().carried().unwrap().clone();
    let recording_before = installer.resident().recording().unwrap().clone();
    let variation_before = installer.resident().held_contact_variation().unwrap().clone();
    // Fork the exact control before the finite policy is installed. Its next comparison is
    // therefore the independent exact gradient at the same native blind point.
    let mut exact_control = PhysicalReceiver::from_resident(
        &field,
        installer.resident().fork().unwrap(),
    )
    .unwrap();
    assert_eq!(exact_control.resident().carried(), Some(&canonical_before));
    assert_eq!(exact_control.resident().recording(), Some(&recording_before));
    assert_eq!(
        exact_control.resident().held_contact_variation().unwrap().columns(),
        variation_before.columns(),
    );
    let exact_pass = exact_control
        .communicate_recorded_contact(
            &empty,
            &receiver,
            &wave,
            ticks,
            None,
            None,
            |_| Some(ContactObservation { observed: observed.clone(), compared: vec![true] }),
        )
        .unwrap();
    assert!(exact_pass.closes());
    let exact_credit = exact_pass.held_comparison.as_ref().unwrap().as_ref().unwrap();
    assert_eq!(exact_credit.coordinates, variation_before.coordinates());
    let exact_gradient = exact_credit
        .coordinates
        .iter()
        .enumerate()
        .filter(|(_, coordinate)| coordinate.contact == 0)
        .map(|(index, coordinate)| (coordinate.family, -exact_credit.total[index].clone()))
        .collect::<Vec<_>>();
    let exact_family_gradients = [0usize, 1, 2].map(|family| {
        exact_gradient
            .iter()
            .filter(|(coordinate_family, _)| *coordinate_family == family)
            .map(|(_, value)| value.clone())
            .collect::<Vec<_>>()
    });
    let mut charts = installer.resident().reception_charts();
    let actual_ops = Operands::at_cut_charted(
        &field,
        installer.constitution(),
        installer.current(),
        &mut charts,
    )
    .unwrap();
    let exact_columns = variation_before.columns();
    let state_unit = actual_ops.lattice().unwrap().transient().unit();
    let state_quantum = super::super::dual_scales(&actual_ops, &exact_columns[0])
        .into_iter()
        .map(|scale| &state_unit * scale)
        .collect::<Vec<_>>();
    let raw_basis_units = variation_before
        .coordinates()
        .iter()
        .map(|coordinate| theta.lattice(Locus::Channel(coordinate.contact)).unwrap().unit())
        .collect::<Vec<_>>();
    let grain = rat(1, 256);
    let envelopes = finite_future_envelopes(
        &actual_ops,
        &exact_columns,
        &state_quantum,
        &raw_basis_units,
        &grain,
        2 * ticks,
        Some(0),
    );
    installer
        .declare_finite_contact_error_future(grain.clone(), envelopes)
        .expect("the actual canonical J admits the full remaining two-Word continuation envelope");
    let admitted_reading = installer.resident().held_contact_variation().unwrap().reading().clone();
    let admitted_centers = installer.resident().held_contact_variation().unwrap().columns();
    let admitted_radii = installer.resident().held_contact_variation().unwrap().column_radii();
    assert!(admitted_radii.iter().flatten().any(|radius| !radius.is_zero()));
    assert_eq!(installer.resident().carried(), Some(&canonical_before));
    assert_eq!(installer.resident().recording(), Some(&recording_before));

    // Both arms fork the same resident after the finite future is admitted.
    let mut observer = PhysicalReceiver::from_resident(&field, installer.resident().fork().unwrap()).unwrap();
    let mut blind = PhysicalReceiver::from_resident(&field, installer.resident().fork().unwrap()).unwrap();
    crate::hnn::constitution::reset_last_robust_contact_candidate();
    let observed_pass = observer
        .communicate_recorded_contact(
            &empty,
            &receiver,
            &wave,
            ticks,
            None,
            None,
            |_| Some(ContactObservation { observed: observed.clone(), compared: vec![true] }),
        )
        .unwrap();
    let blind_pass = blind
        .receive_recorded_contact_blind(&empty, &receiver, &wave, ticks, None, None)
        .unwrap();
    assert!(observed_pass.closes() && blind_pass.closes());
    assert_eq!(observed_pass.blind_carry, blind_pass.carry);
    assert_eq!(observed_pass.recording.as_ref(), Some(&blind_pass.recording));
    let observed_comparison = observed_pass.held_comparison.as_ref().unwrap().as_ref().unwrap();
    let probe = crate::hnn::constitution::take_last_robust_contact_candidate();
    let overlap = probe.as_ref().and_then(|reading| reading.candidates.iter().find(|candidate| {
        candidate.center_pairing.is_positive()
            && candidate.error_defect >= candidate.center_pairing
            && !candidate.actual_raw_delta.iter().all(|delta| delta.is_zero())
    }));
    eprintln!(
        "midgrain_contact_attempt grain={grain} center={:?} radius={:?} overlap={:?} publication={:?}",
        observed_comparison.total,
        observed_comparison.total_radius,
        overlap.map(|candidate| (candidate.locus, candidate.family, candidate.eta.clone(),
            candidate.center_pairing.clone(), candidate.error_defect.clone(), candidate.robust_lower_unit.clone())),
        observed_pass.held_publication.as_ref().map(|result| result.as_ref().map(|_| "published")),
    );
    let candidate = overlap.expect("the declared MID-grain fixture exposes its positive-center, error-overlapping actual candidate");
    let exact_same_family = &exact_family_gradients[match candidate.family {
        Family::Factor(family) => family,
        _ => panic!("the recorded native overlap witness is a contact factor candidate"),
    }];
    assert_eq!(exact_same_family.len(), candidate.actual_raw_delta.len());
    let exact_pairing: Rat = exact_same_family
        .iter()
        .zip(&candidate.actual_raw_delta)
        .map(|(gradient, delta)| gradient * delta)
        .sum();
    assert!(candidate.center_pairing.clone() - candidate.error_defect.clone() <= exact_pairing
        && exact_pairing <= candidate.center_pairing.clone() + candidate.error_defect.clone(),
        "the independent exact gradient pairs with this same rejected finite delta inside its declared defect");
    assert!(!candidate.robust_lower_unit.is_positive(),
        "the actual finite error overlaps this same positive center pairing");
    assert!(matches!(
        &observed_pass.held_publication,
        Err(crate::hnn::HnnError::Unadmitted { reason })
            if *reason == "the actual joint contact candidate has positive robust alignment"
    ), "overlap produces the specific robust-gradient typed refusal");
    assert_eq!(observer.constitution(), blind.constitution());
    assert_eq!(observer.resident().carried(), blind.resident().carried());
    assert_eq!(observer.resident().recording(), blind.resident().recording());
    let observer_j = observer.resident().held_contact_variation().unwrap();
    let blind_j = blind.resident().held_contact_variation().unwrap();
    assert_eq!(observer_j.columns(), blind_j.columns());
    assert_eq!(observer_j.column_radii(), blind_j.column_radii());
    assert!(observer_j.column_radii().iter().flatten().any(|radius| !radius.is_zero()));

    // The fixed third supplied-pressure Word makes the retained finite J observable later.
    let later_observed = observer
        .communicate_recorded_contact(
            &empty,
            &receiver,
            &wave,
            2 * ticks,
            None,
            None,
            |_| Some(ContactObservation { observed: observed.clone(), compared: vec![true] }),
        )
        .unwrap();
    let later_blind = blind
        .receive_recorded_contact_blind(&empty, &receiver, &wave, 2 * ticks, None, None)
        .unwrap();
    assert!(later_observed.closes() && later_blind.closes());
    assert!(later_observed.held_comparison.as_ref().unwrap().as_ref().is_some());
    assert_eq!(observer.resident().recording().unwrap().ticks(), 3 * ticks);
    let later_j = observer.resident().held_contact_variation().unwrap();
    assert!(later_j.column_radii().iter().flatten().any(|radius| !radius.is_zero()),
        "the later actual comparison consumes, rather than resets, the admitted finite error");
    assert_eq!(admitted_reading.words, 1);
    assert!(admitted_centers.iter().any(|column| values(column).any(|value| !value.is_zero())));
}

#[test]
fn decoded_columns_follow_the_actual_all_source_projection_at_recorded_ingress() {
    let ring = || RingDeclaration {
        period: 2,
        screw: crate::geometry::screw::ScrewGenerator::new(
            crate::geometry::RatVec3::from_i64(0, 0, 1),
            crate::geometry::RatVec3::zero(),
        ),
        placements: (0..2)
            .map(|node| FieldDeclaration::quarter_turn(node, 2))
            .collect(),
        lock: vec![0, 1],
        reflector: vec![0, 1],
        admittance: integer(2),
        initial: 0,
    };
    let field = Field::declare(
        FieldDeclaration {
            rings: vec![ring(), ring(), ring(), ring()],
            contacts: (0..3)
                .map(|from| ContactDeclaration {
                    from,
                    to: 3,
                    channel: vec![(0, 0)],
                    admittance: integer(2),
                    exponent: integer(0),
                })
                .collect(),
            loops: vec![],
            sources: vec![0, 1, 2],
            offsets: vec![],
            alphabet: 2,
            step: integer(1),
            exponent_grain: 1,
            receivers: vec![],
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
    let factor = ExactRatMatrix::identity(2).unwrap();
    let loaded = ExactRatMatrix::identity(field.ring(0).width()).unwrap();
    let mut theta = Constitution::initial(&field, CAMPAIGN_ONE_BUDGET)
        .unwrap()
        .with_ring_resonator(
            &field,
            0,
            ResonatorMaterial::new(
                loaded.clone(),
                loaded.scaled(&rat(1, 8)),
                loaded.scaled(&rat(1, 16)),
                None,
            )
            .unwrap(),
        )
        .unwrap();
    for contact in 0..3 {
        theta = theta
            .with_channel(contact, factor.clone(), factor.clone(), factor.clone())
            .unwrap();
    }
    let source_map = theta.source_port(1).unwrap().scaled(&rat(2, 3));
    theta = theta.with_ports(1, None, Some(source_map), None).unwrap();
    let mut current = Current::at_rest(&field);
    let mut source =
        crate::hnn::moment::SourceMoment::open_with_on(&field, &current, &theta, &[1]).unwrap();
    let mut charts = Charts::new();
    let mut prepared = crate::hnn::propagation::PreparedOperands::default();
    let (mut first, _) = Word::open_source_received_recorded_point_prepared(
        &field,
        &theta,
        &current,
        Arc::new(source.clone()),
        &mut charts,
        &WordOpening::Rest,
        RecordingOpening::Bind {
            ring: 0,
            coordinate: 0,
            lattice: Some(Lattice::new(12)),
        },
        &mut prepared,
    )
    .unwrap();
    let shape = first.change().unwrap();
    let parameters = 36;
    let state_coordinates = values(&shape).count();
    // This star's longest actual source-to-erased-source route passes through the center ring.
    // Admit one source injection tick plus one contact transit for each declared contact.
    let warm_ticks = field.contacts().len() + 1;
    let mut held = HeldContactVariation::begin_on_word(
        &first,
        VariationBudget {
            ratios: 6 * (parameters * state_coordinates) + state_coordinates + parameters + 1,
            bits: CAMPAIGN_ONE_BUDGET * 12,
            column_ticks: parameters * (warm_ticks + 4),
        },
        ContactVariationAction::RealizedFactorTranslation,
    )
    .unwrap();

    let port = first.operands().resonators()[0].as_ref().unwrap();
    let warm_wave = MatchedWave::new(
        port.admittance().clone(),
        port.hop().clone(),
        (0..warm_ticks)
            .map(|tick| rat((3 * tick as i64) % 7 - 3, 8))
            .collect(),
    )
    .unwrap();
    let initial_opening = held.opened(&first).unwrap();
    held = held
        .run_recorded_tick_only(
            &mut first,
            &warm_wave,
            0,
            warm_ticks,
            &initial_opening,
            |_: &ExecutedTick<'_>| Ok(()),
        )
        .unwrap();
    assert_eq!(first.recording_carry().unwrap().ticks(), warm_ticks);
    assert!(first.recording.as_ref().unwrap().ticks.iter().any(|tick| !tick.incident.is_zero()));
    assert!(first.field_balances().unwrap().iter().all(|balance| balance.closes()));

    let before = first.reception_end().unwrap();
    let recording = first.recording_carry().unwrap();
    let before_ops = first.operands().clone();
    let nothing = before
        .change
        .storage
        .iter()
        .map(|storage| vec![Rat::zero(); storage.len()])
        .collect::<Vec<_>>();
    let mut continuation = Word::continuing_recorded(
        &field,
        before_ops.clone(),
        &before.change,
        &nothing,
        &recording,
    )
    .unwrap();
    continuation.native_source = first.native_source.clone();
    let before_columns = held.columns();

    // Install at the actual unrun continuing opening after the complete source/contact reach.
    // The canonical point already carries J through its pressure history; its finite envelope
    // starts at this real reached point and source-Pi ingress has no intervening ticks.
    let opening = held.opened(&continuation).unwrap();
    let ops = continuation.operands().clone().unsplit().unwrap();
    let state_unit = continuation.operands().lattice().unwrap().transient().unit();
    let state_quantum = super::super::dual_scales(&ops, &opening[0])
        .into_iter()
        .map(|scale| &state_unit * scale)
        .collect::<Vec<_>>();
    let raw_basis_units = held
        .coordinates()
        .iter()
        .map(|coordinate| theta.lattice(Locus::Channel(coordinate.contact)).unwrap().unit())
        .collect::<Vec<_>>();
    let envelopes = finite_future_envelopes(
        &ops,
        &before_columns,
        &state_quantum,
        &raw_basis_units,
        &rat(1, 1),
        0,
        Some(0),
    );
    held = held
        .with_finite_error_future(
            &continuation,
            state_quantum,
            raw_basis_units,
            rat(1, 1),
            envelopes,
            Some(0),
        )
        .unwrap();
    let quantized_opening = held.columns();
    let opening_radii = held.column_radii();
    let mut source_modes = super::super::zeroed(&before_columns[0]);
    source_modes.storage[1].fill(integer(1));
    source_modes.storage[2].fill(integer(1));
    assert!(before_columns.iter().any(|column| {
        values(&source_modes)
            .zip(values(column))
            .any(|(mode, value)| !mode.is_zero() && !value.is_zero())
    }), "the full source/contact passage actually reaches a direction that later source Pi erases");
    assert!(opening_radii.iter().enumerate().any(|(column, radii)| {
        values(&source_modes)
            .zip(radii)
            .any(|(mode, radius)| !mode.is_zero() && !radius.is_zero())
    }), "the canonical pre-Pi opening carries uncertainty on a mode the source projection erases");

    let entrance =
        DrivenEntrance::found(&field, 1, BoundaryIncidence::declared(vec![0, 1]).unwrap()).unwrap();
    let packet = entrance.admit(&field, &[vec![1]]).unwrap().remove(0);
    source.ingest(&field, &mut current, &packet).unwrap();
    let (direct, receipt) = Word::open_source_received_recorded_point_prepared(
        &field,
        &theta,
        &current,
        Arc::new(source),
        &mut charts,
        &WordOpening::Received {
            carry: before.clone(),
            absorption: Absorption::Nothing,
        },
        RecordingOpening::Continue(&recording),
        &mut prepared,
    )
    .unwrap();
    assert_ne!(
        receipt.admitted.storage[1], receipt.opened.change.storage[1],
        "the admitted source input has a nonzero exact opening residual"
    );
    assert_eq!(direct.recording_carry().unwrap(), recording);
    let entered = held
        .entered_source_opening(
            &before,
            &before_ops,
            &direct,
            &receipt.admitted,
            &receipt.canonical,
            &recording,
        )
        .unwrap();
    let mut projected = quantized_opening;
    for column in &mut projected {
        column.storage[1].fill(Rat::zero());
        column.storage[2].fill(Rat::zero());
    }
    assert_eq!(
        entered.columns(),
        projected,
        "the decoded columns equal Π_source J componentwise"
    );
    let projected_radii = entered.column_radii();
    let entered_columns = entered.columns();
    for (column_index, (original, center)) in before_columns.iter().zip(&entered_columns).enumerate() {
        let mut exact_projection = original.clone();
        exact_projection.storage[1].fill(Rat::zero());
        exact_projection.storage[2].fill(Rat::zero());
        for ((value, exact), radius) in values(center)
            .zip(values(&exact_projection))
            .zip(&projected_radii[column_index])
        {
            assert!((value - exact).abs() <= radius.clone());
        }
        let mut killed = super::super::zeroed(original);
        killed.storage[1].fill(integer(1));
        killed.storage[2].fill(integer(1));
        for (killed_component, radius) in values(&killed).zip(&projected_radii[column_index]) {
            if !killed_component.is_zero() {
                assert!(radius.is_zero(), "source Pi projects radius with center");
            }
        }
    }
    assert!(projected_radii.iter().flatten().any(|radius| !radius.is_zero()));
    assert_eq!(entered.reading().next_tick, held.reading().next_tick);
    assert_eq!(entered.reading().column_ticks, held.reading().column_ticks);
    assert_eq!(
        entered.reading().operator_basis_evaluations,
        held.reading().operator_basis_evaluations
    );
    assert_eq!(
        entered.reading().operator_cache_bits_peak,
        held.reading().operator_cache_bits_peak
    );
}

#[test]
fn sparse_joint_returns_preserve_the_actual_cut_and_grade_raw_material_moves() {
    let (field, theta, current) = fixture();
    let seed = recorded_word(&field, &theta, &current);
    let shared_source = seed.native_source.as_ref().unwrap().2.clone();
    let receiver = field.receivers()[0].ring;

    // The full native return is the mixed arm and supplies the actual null-factor identity used
    // by the all-null arm. This is a live selector receipt, never a test-authored covector.
    let (mixed_cut, mixed_deposit) = fresh_sparse_native_comparison(
        &field, &theta, &current, shared_source.clone(),
    );
    assert_eq!(mixed_deposit.producer_material(), &theta);
    assert_eq!(mixed_deposit.reach().unwrap().receiver, receiver);
    crate::hnn::constitution::reset_last_robust_contact_candidate();
    let mixed_result = mixed_cut.continue_deposited(
        &field, &current, &shared_source, &mixed_deposit, &mut Charts::new(),
    );
    let mixed_probe = crate::hnn::constitution::take_last_robust_contact_candidate()
        .expect("the actual mixed finite return exposes its current selector pass");
    let (mixed_successor, mixed_return) = mixed_result.expect("the recorded mixed selector pass is admitted");
    let mixed_publication = mixed_return.deposit.present().unwrap();
    assert!(matches!(mixed_publication.contact_candidate_scope,
        Some(ContactCandidateScope::RecordedConditional { .. })));
    let mixed_contact_moves = raw_contact_family_moves(&field, &theta, &mixed_successor);
    let mixed_receiver_moves = raw_receiver_moves(&theta, &mixed_successor, receiver);
    eprintln!("sparse_arm=mixed raw_CKD_families={mixed_contact_moves} raw_R_moved={mixed_receiver_moves}");
    let null_candidate = mixed_probe.candidates.iter().find(|candidate| {
        matches!(candidate.locus, Locus::Channel(_))
            && matches!(candidate.family, Family::Factor(_))
            && candidate.actual_raw_delta.iter().all(Rat::is_zero)
    }).expect("the native mixed selector retains one actual null CKD candidate");
    assert!(null_candidate.eta.is_positive());
    assert_eq!(null_candidate.robust_lower_unit, Rat::zero());
    let (null_channel, null_family) = match (null_candidate.locus, null_candidate.family) {
        (Locus::Channel(channel), Family::Factor(family)) => (channel, family),
        _ => unreachable!(),
    };
    assert!(super::super::factors(&theta, null_channel)[null_family]
        .subtract(super::super::factors(&mixed_successor, null_channel)[null_family])
        .unwrap().entries().iter().all(Rat::is_zero),
        "the selected null factor has no actual raw matrix displacement");
    assert!(mixed_publication.unresolved_contact_material.iter().any(
        |(locus, carrier, _, carry)| *locus == Locus::Channel(null_channel)
            && *carrier == Carrier::Factor(null_family) && !carry.is_zero()
    ), "the actual selected-null candidate keeps its nonzero coarse carry");

    // Receiving-only: retain the exact receiving LinearStep and its reached loci, no CKD steps.
    let (receiving_cut, receiving_deposit) = fresh_sparse_native_comparison(
        &field, &theta, &current, shared_source.clone(),
    );
    let receiving_reach = receiving_deposit.reach().unwrap().clone();
    let receiving_steps = receiving_deposit.linear().iter()
        .filter(|step| step.locus == crate::hnn::constitution::LinearLocus::Receiving(receiver))
        .cloned().collect::<Vec<_>>();
    assert_eq!(receiving_steps.len(), 1, "the original comparison reached one receiver map step");
    let receiving_loci = receiving_deposit.loci().into_iter().filter(|locus| {
        matches!(locus, Locus::Channel(_)) || *locus == Locus::ReceivingMap(receiver)
    }).collect();
    let receiving_part = receiving_deposit
        .part(receiving_steps, Vec::new(), receiving_loci)
        .with_reach(receiving_reach);
    assert!(receiving_part.factors().is_empty());
    assert_eq!(receiving_part.linear().len(), 1);
    assert!(receiving_part.joint_uncertainties().is_empty());
    assert!(receiving_part.produced_on(&theta));
    assert_eq!(receiving_part.reach(), receiving_deposit.reach());
    assert_eq!(receiving_part.cut(), receiving_deposit.cut());
    assert_eq!(receiving_part.contact_candidate_scope(), receiving_deposit.contact_candidate_scope());
    assert_eq!(receiving_part.linear()[0], receiving_deposit.linear()[0],
        "the receiving-only arm retains the same reached station samples");
    assert_eq!(receiving_part.linear(), mixed_deposit.linear(),
        "the fresh receiving-only comparison reproduces the mixed arm's source-issued covector");
    assert_eq!(receiving_part.reach(), mixed_deposit.reach());
    let receiving_cut = receiving_cut.bind_comparison(receiving_part.clone());
    let (receiving_successor, receiving_return) = receiving_cut.continue_deposited(
        &field, &current, &shared_source, &receiving_part, &mut Charts::new(),
    ).expect("the source-bound receiving-only part remains admissible");
    let receiving_publication = receiving_return.deposit.present().unwrap();
    assert!(matches!(receiving_publication.contact_candidate_scope,
        Some(ContactCandidateScope::RecordedConditional { .. })));
    assert_eq!(raw_contact_family_moves(&field, &theta, &receiving_successor), 0,
        "receiving-only has no actual C/K/D displacement");
    assert!(raw_receiver_moves(&theta, &receiving_successor, receiver),
        "receiving-only movement is graded from the actual R matrices");
    eprintln!("sparse_arm=receiving_only raw_CKD_families=0 raw_R_moved=true");

    // Contact-only: retain the original factor covectors and exact Reach, with R fixed.
    let (contact_cut, contact_deposit) = fresh_sparse_native_comparison(
        &field, &theta, &current, shared_source.clone(),
    );
    let contact_reach = contact_deposit.reach().unwrap().clone();
    let contact_factors = contact_deposit.factors().to_vec();
    let contact_loci = contact_deposit.loci().into_iter()
        .filter(|locus| matches!(locus, Locus::Channel(_))).collect();
    let contact_part = contact_deposit
        .part(Vec::new(), contact_factors, contact_loci)
        .with_reach(contact_reach);
    assert!(contact_part.linear().is_empty());
    assert!(!contact_part.factors().is_empty());
    assert!(contact_part.produced_on(&theta));
    assert_eq!(contact_part.reach(), contact_deposit.reach());
    assert_eq!(contact_part.cut(), contact_deposit.cut());
    assert_eq!(contact_part.contact_candidate_scope(), contact_deposit.contact_candidate_scope());
    assert_eq!(contact_part.factors(), contact_deposit.factors(),
        "contact-only keeps the original mixed comparison's factor covectors and norms");
    assert_eq!(contact_part.factors(), mixed_deposit.factors(),
        "the fresh contact-only comparison reproduces the mixed arm's source-issued factor covectors");
    assert_eq!(contact_part.reach(), mixed_deposit.reach());
    let contact_cut = contact_cut.bind_comparison(contact_part.clone());
    let (contact_successor, contact_return) = contact_cut.continue_deposited(
        &field, &current, &shared_source, &contact_part, &mut Charts::new(),
    ).expect("the source-bound contact-only part remains admissible with fixed R");
    let contact_publication = contact_return.deposit.present().unwrap();
    assert!(matches!(contact_publication.contact_candidate_scope,
        Some(ContactCandidateScope::RecordedConditional { .. })));
    assert!(!raw_receiver_moves(&theta, &contact_successor, receiver),
        "contact-only keeps the actual receiving matrix fixed");
    let contact_moves = raw_contact_family_moves(&field, &theta, &contact_successor);
    eprintln!("sparse_arm=contact_only raw_CKD_families={contact_moves} raw_R_moved=false");

    // All-null contact statistics: choose exactly the same factor family from the mixed arm,
    // but use a newly produced Word/comparison/cut under the same source Arc.
    let (null_cut, null_deposit) = fresh_sparse_native_comparison(
        &field, &theta, &current, shared_source.clone(),
    );
    let null_reach = null_deposit.reach().unwrap().clone();
    let null_step = null_deposit.factors().iter().find(|step| {
        step.gradient.locus() == Locus::Channel(null_channel)
            && step.gradient.family() == Family::Factor(null_family)
    }).cloned().expect("the same native comparison reaches the mixed arm's null family");
    let mixed_null_step = mixed_deposit.factors().iter().find(|step| {
        step.gradient.locus() == Locus::Channel(null_channel)
            && step.gradient.family() == Family::Factor(null_family)
    }).expect("the mixed arm retains the selected null family's source-issued covector");
    assert_eq!(&null_step, mixed_null_step,
        "the fresh isolated arm copies the same actual reached covector, before its selector recomputes eta");
    assert!(null_deposit.joint_uncertainties().contains_key(&(
        Locus::Channel(null_channel), Family::Factor(null_family)
    )), "the subset keeps the actual component uncertainty paired to that factor");
    let null_part = null_deposit
        .part(Vec::new(), vec![null_step], vec![Locus::Channel(null_channel)])
        .with_reach(null_reach);
    assert_eq!(null_part.factors().len(), 1);
    assert!(null_part.linear().is_empty());
    assert!(null_part.produced_on(&theta));
    assert_eq!(null_part.cut(), null_deposit.cut());
    assert_eq!(null_part.reach(), null_deposit.reach());
    assert_eq!(null_part.contact_candidate_scope(), null_deposit.contact_candidate_scope());
    let null_cut = null_cut.bind_comparison(null_part.clone());
    crate::hnn::constitution::reset_last_robust_contact_candidate();
    let null_result = null_cut.continue_deposited(
        &field, &current, &shared_source, &null_part, &mut Charts::new(),
    );
    let null_probe = crate::hnn::constitution::take_last_robust_contact_candidate()
        .expect("the all-null arm exposes its current selector pass");
    let (null_successor, null_return) = null_result
        .expect("the all-null selected family publishes its statistics and carry");
    let null_publication = null_return.deposit.present().unwrap();
    assert!(matches!(null_publication.contact_candidate_scope,
        Some(ContactCandidateScope::RecordedConditional { .. })));
    assert!(!raw_receiver_moves(&theta, &null_successor, receiver));
    let null_actual = null_probe.candidates.iter().find(|candidate| {
        candidate.locus == Locus::Channel(null_channel)
            && candidate.family == Family::Factor(null_family)
    }).expect("the selector reading binds the same actual null factor");
    assert!(null_actual.eta.is_positive(), "the null landed factor keeps its selected eta");
    let isolated_contact_moves = raw_contact_family_moves(&field, &theta, &null_successor);
    if null_actual.actual_raw_delta.iter().all(Rat::is_zero) {
        assert_eq!(isolated_contact_moves, 0,
            "the all-null selector receipt agrees with every actual raw C/K/D matrix");
        assert_eq!(null_actual.robust_lower_unit, Rat::zero());
        assert!(null_publication.unresolved_contact_material.iter().any(
            |(locus, carrier, _, carry)| *locus == Locus::Channel(null_channel)
                && *carrier == Carrier::Factor(null_family) && !carry.is_zero()
        ), "the actually all-null statistics publication retains the actual coarse remainder");
        eprintln!("sparse_arm=all_null raw_CKD_families=0 raw_R_moved=false eta={} retained_carry=true scope=RecordedConditional",
            null_actual.eta);
    } else {
        assert!(isolated_contact_moves > 0,
            "a factor that becomes non-null in isolation must change its actual raw matrix");
        assert!(null_actual.robust_lower_unit.is_positive());
        eprintln!("sparse_arm=isolated_factor_material raw_CKD_families={isolated_contact_moves} raw_R_moved=false eta={} (mixed-arm null became material when isolated)",
            null_actual.eta);
    }
}


struct NativeSectionReference {
    sections: usize,
    invalidated: bool,
    malformed_count: bool,
    malformed_mesh: bool,
    foreign: Option<crate::hnn::word::realization::PhysicalSectionImage>,
    capture_foreign: bool,
}
impl ConditionalColumnRealization for NativeSectionReference {
    fn advance(&mut self,_:&ConditionalColumnTick<'_>)->Result<ConditionalColumnImage,HnnError> {
        panic!("a declared section does not round-trip through the per-tick adapter")
    }
    fn realizes_physical_sections(&self)->bool { true }
    fn execute_physical_section(&mut self,p:&crate::hnn::word::realization::PhysicalSectionPacket<'_>)
        ->Result<crate::hnn::word::realization::PhysicalSectionImage,HnnError> {
        assert!(!self.invalidated);self.sections+=1;
        assert_eq!(p.panel().centers().len(),p.panel().directions().len());
        assert_eq!(p.recording().ticks(),p.opened_at());
        assert!(p.stored_bits()? > p.panel().stored_bits()?);
        if let Some(foreign)=self.foreign.take() { return Ok(foreign); }
        let mut image=p.reference_image()?;
        if self.capture_foreign { self.foreign=Some(p.image(image.output.clone()));self.capture_foreign=false; }
        if self.malformed_count { image.output.circulation.count+=1; }
        if self.malformed_mesh { let [_,us,_]=p.operands().contacts()[0].wave_scales(p.operands().step());
            image.output.end.states[0][0][0]+=p.operands().lattice().unwrap().transient().unit()*us/integer(3); }
        Ok(image)
    }
    fn additional_bits(&self)->Result<u64,HnnError> { Ok(0) }
    fn invalidate(&mut self) { self.invalidated=true; }
}

fn native_section_seed<'a>(field:&'a Field,theta:Constitution,current:Current,
    wave:&MatchedWave)->PhysicalReceiver<'a> {
    let receiver=field.receivers()[0].clone();
    let phases=ReceivingPhases::declare(field,&theta,&current,&receiver).unwrap();
    let ticks=phases.junction_steps();
    let (probe,_,_)=native_recorded_word(field,&theta,&current);
    let p=parameter_coordinates(&probe);let s=values(&probe.change().unwrap()).count();
    let rows=phases.aperture()*theta.receiving_map(receiver.ring).unwrap().rows();
    let declared=VariationBudget { ratios:(6*p*s+s+p+1).max(rows*(2*p+s)),
        bits:CAMPAIGN_ONE_BUDGET,column_ticks:4*ticks*(p+s) };
    let empty=crate::hnn::tests::support::encoded(field,&[]);
    let mut host=PhysicalReceiver::new(field,theta,current,WordOpening::Rest).unwrap();
    host.receive_recorded_contact_blind(&empty,&receiver,wave,0,
        Some(RecordingDeclaration {ring:0,coordinate:0,lattice:Some(Lattice::new(32))}),Some(declared)).unwrap();
    let held=host.resident().held_contact_variation().unwrap();let columns=held.columns();
    let ops=Operands::at_cut_charted(field,host.constitution(),host.current(),&mut Charts::new()).unwrap();
    let quantum=dual_scales(&ops,&columns[0]).into_iter()
        .map(|scale|ops.lattice().unwrap().transient().unit()*scale).collect::<Vec<_>>();
    let raw=held.coordinates().iter().map(|d|host.constitution().lattice(Locus::Channel(d.contact)).unwrap().unit())
        .collect::<Vec<_>>();
    let grain=rat(1,65536);
    let envelope=finite_future_envelopes(&ops.clone().unsplit().unwrap(),&columns,&quantum,&raw,&grain,3*ticks,Some(0));
    host.declare_finite_contact_error_future(grain,envelope).unwrap();host
}

#[test]
fn resident_physical_sections_publish_pressure_and_free_with_the_same_native_future() {
    let (field,theta,current)=crate::hnn::physical::contact::recorded_contact_tests::fixture();
    let receiver=field.receivers()[0].clone();
    let phases=ReceivingPhases::declare(&field,&theta,&current,&receiver).unwrap();let ticks=phases.junction_steps();
    let wave=MatchedWave::new(integer(2),field.step().clone(),
        (0..2*ticks).map(|k|rat((k as i64%3)+1,7)).collect()).unwrap();
    let mut host=native_section_seed(&field,theta,current,&wave);
    let mut section=PhysicalReceiver::from_resident(&field,host.resident().fork().unwrap()).unwrap();
    let empty=crate::hnn::tests::support::encoded(&field,&[]);
    let mut backend=NativeSectionReference {sections:0,invalidated:false,malformed_count:false,malformed_mesh:false,foreign:None,capture_foreign:false};
    let a=host.receive_recorded_contact_continuing_blind(&empty,&receiver,&wave,ticks).unwrap();
    let b=section.receive_recorded_contact_continuing_blind_with_realization(&empty,&receiver,&wave,ticks,&mut backend).unwrap();
    assert!(a.closes()&&b.closes());assert_eq!(backend.sections,1);assert!(!backend.invalidated);
    assert_eq!(a.carry,b.carry);assert_eq!(a.recording,b.recording);assert_eq!(a.word,b.word);
    assert_eq!(a.balances.reading(),b.balances.reading());
    assert_eq!(section.resident().held_contact_variation().unwrap().columns(),host.resident().held_contact_variation().unwrap().columns());
    assert_eq!(section.resident().held_contact_variation().unwrap().column_radii(),host.resident().held_contact_variation().unwrap().column_radii());
    assert!(section.resident().held_contact_variation().unwrap().column_radii().iter().flatten().any(|e|!e.is_zero()));
    let retained=section.resident().held_contact_variation().unwrap();
    let family=retained.section_operator_family.as_ref().unwrap().clone();
    let first_basis_count=retained.reading().operator_basis_evaluations;
    assert!(first_basis_count>0);
    assert!(retained.reading().retained_bits>=family.stored_bits().unwrap(),
        "the immutable resident family is charged beside the contemporary J/E");
    let a=host.receive_recorded_contact_free(&empty,&receiver).unwrap();
    let b=section.receive_recorded_contact_free_with_realization(&empty,&receiver,&mut backend).unwrap();
    assert!(a.closes()&&b.closes());assert_eq!(backend.sections,2);assert!(!backend.invalidated);
    assert_eq!(a.carry,b.carry);assert_eq!(a.recording,b.recording);assert_eq!(a.word,b.word);
    assert_eq!(a.balances.reading(),b.balances.reading());
    assert_eq!(section.current(),host.current());assert_eq!(section.constitution(),host.constitution());
    assert_eq!(section.resident().held_contact_variation().unwrap().columns(),host.resident().held_contact_variation().unwrap().columns());
    assert_eq!(section.resident().held_contact_variation().unwrap().column_radii(),host.resident().held_contact_variation().unwrap().column_radii());
    let retained=section.resident().held_contact_variation().unwrap();
    assert!(Arc::ptr_eq(&family,retained.section_operator_family.as_ref().unwrap()),
        "full same-law admission reuses the native-owned immutable family allocation");
    assert_eq!(retained.reading().operator_basis_evaluations,first_basis_count,
        "a phase-covered next section attempts no new native basis compilation");
    assert_eq!(section.resident().recording().unwrap().ticks(),3*ticks);
    // A NEW actual station Word consumes the imported future. This is the existing
    // host observer, not a station response fabricated from the section's final J.
    let target=crate::hnn::tests::support::encoded(&field,&[0]);
    let frame=host.current().clone();
    let mut a_cursor=crate::hnn::ratio::PacketPhaseCursor::open(&field,&target,&frame,&receiver).unwrap();
    let mut b_cursor=crate::hnn::ratio::PacketPhaseCursor::open(&field,&target,&frame,&receiver).unwrap();
    let a=host.communicate_recorded_contact_region_free(&empty,&receiver,|issued| {
        let region=a_cursor.next_region(&field,issued.scope().current(),&receiver)?.unwrap();
        let mask=region.observations().iter().map(Option::is_some).collect();
        issued.answer(region,mask).map(Some)
    }).unwrap();
    let b=section.communicate_recorded_contact_region_free(&empty,&receiver,|issued| {
        let region=b_cursor.next_region(&field,issued.scope().current(),&receiver)?.unwrap();
        let mask=region.observations().iter().map(Option::is_some).collect();
        issued.answer(region,mask).map(Some)
    }).unwrap();
    assert!(a.closes()&&b.closes());assert_eq!(a.carry,b.carry);assert_eq!(a.recording,b.recording);
    assert_eq!(a.station_features,b.station_features);assert_eq!(a.station_response,b.station_response);
    let ca=a.held_comparison.as_ref().unwrap().as_ref().unwrap();
    let cb=b.held_comparison.as_ref().unwrap().as_ref().unwrap();
    assert_eq!(ca.total,cb.total);assert_eq!(ca.carried,cb.carried);assert_eq!(ca.within_word,cb.within_word);
    assert_eq!(ca.total_radius,cb.total_radius);assert_eq!(ca.carried_radius,cb.carried_radius);
    assert_eq!(ca.within_word_radius,cb.within_word_radius);
    assert!(ca.total_radius.iter().any(|e|!e.is_zero()));
    assert_eq!(host.constitution(),section.constitution());assert_eq!(host.resident().carried(),section.resident().carried());
    assert_eq!(host.resident().held_contact_variation().unwrap().columns(),section.resident().held_contact_variation().unwrap().columns());
    assert_eq!(host.resident().held_contact_variation().unwrap().column_radii(),section.resident().held_contact_variation().unwrap().column_radii());
    assert_eq!(backend.sections,2,"later station comparison uses the explicitly selected existing host observer");
}

#[test]
fn resident_physical_section_family_requires_full_recording_shape_and_phase_scope() {
    let (field,theta,current)=crate::hnn::physical::contact::recorded_contact_tests::fixture();
    let receiver=field.receivers()[0].clone();
    let phases=ReceivingPhases::declare(&field,&theta,&current,&receiver).unwrap();
    let ticks=phases.junction_steps();
    let wave=MatchedWave::new(integer(2),field.step().clone(),
        (0..2*ticks).map(|k|rat((k as i64%3)+1,7)).collect()).unwrap();
    let mut host=native_section_seed(&field,theta,current,&wave);
    let empty=crate::hnn::tests::support::encoded(&field,&[]);
    let mut backend=NativeSectionReference {sections:0,invalidated:false,malformed_count:false,
        malformed_mesh:false,foreign:None,capture_foreign:false};
    host.receive_recorded_contact_continuing_blind_with_realization(&empty,&receiver,&wave,ticks,&mut backend).unwrap();
    let held=host.resident().held_contact_variation().unwrap();
    let family=held.section_operator_family.as_ref().unwrap();
    let operator=&family.operators[0];
    let ops=&operator.operands;
    let recorded=operator.recorded.unwrap();
    let shape=operator.input_shape.clone();
    let clock=host.resident().recording().unwrap().ticks();
    assert!(family.covers(ops,recorded,&shape,clock,ticks).unwrap());
    assert!(!family.covers(ops,recorded+1,&shape,clock,ticks).unwrap());
    let mut wrong_shape=shape.clone();
    let moved=wrong_shape.storage[0].pop().unwrap();
    wrong_shape.storage[1].push(moved);
    assert_eq!(values(&wrong_shape).count(),values(&shape).count());
    assert!(!family.covers(ops,recorded,&wrong_shape,clock,ticks).unwrap(),
        "equal flat dimensions do not replace native partition equality");
    let mut wrong_phase=family.as_ref().clone();
    wrong_phase.operators[0].input_shape.resonator_phases[recorded]=Some(usize::MAX);
    assert!(!wrong_phase.covers(ops,recorded,&shape,clock,ticks).unwrap());
    let mut wrong_coefficients=family.as_ref().clone();
    wrong_coefficients.operators[0].signed=wrong_coefficients.operators[0].signed.scaled(&integer(-1));
    assert!(!family.same_family(&wrong_coefficients),
        "complete numeric family equality does not collapse coefficient changes into a label");
}

#[test]
fn resident_physical_section_malformed_and_late_native_outputs_publish_nothing() {
    let (field,theta,current)=crate::hnn::physical::contact::recorded_contact_tests::fixture();
    let receiver=field.receivers()[0].clone();let phases=ReceivingPhases::declare(&field,&theta,&current,&receiver).unwrap();
    let ticks=phases.junction_steps();let empty=crate::hnn::tests::support::encoded(&field,&[]);
    let wave=MatchedWave::new(integer(2),field.step().clone(),
        (0..2*ticks).map(|k|rat((k as i64%3)+1,7)).collect()).unwrap();
    let seed=native_section_seed(&field,theta,current,&wave);
    for late in [false,true] {
        let mut host=PhysicalReceiver::from_resident(&field,seed.resident().fork().unwrap()).unwrap();
        let before=format!("{:?}",host.resident());
        let mut backend=NativeSectionReference {sections:0,invalidated:false,malformed_count:!late,malformed_mesh:false,foreign:None,capture_foreign:false};
        let mut run=||host.receive_recorded_contact_continuing_blind_with_realization(&empty,&receiver,&wave,ticks,&mut backend);
        let result=if late {crate::hnn::physical::contact::with_realized_publication_clock_mismatch(run)} else {run()};
        if late { assert!(matches!(result,Err(HnnError::Unadmitted {
            reason:"recorded publication keeps its actual crossing and immutable recording law" })),"{result:?}"); }
        else { assert!(matches!(result,Err(HnnError::Unadmitted {
            reason:"a resident section preserves full native shape, phases, codecs and circulation counts" })),"{result:?}"); }
        assert_eq!(backend.sections,1);assert!(backend.invalidated);
        assert_eq!(format!("{:?}",host.resident()),before);
    }
}


#[test]
fn resident_physical_section_foreign_issued_result_preserves_the_current() {
    let (field,theta,current)=crate::hnn::physical::contact::recorded_contact_tests::fixture();
    let receiver=field.receivers()[0].clone();let phases=ReceivingPhases::declare(&field,&theta,&current,&receiver).unwrap();
    let ticks=phases.junction_steps();let empty=crate::hnn::tests::support::encoded(&field,&[]);
    let wave=MatchedWave::new(integer(2),field.step().clone(),
        (0..2*ticks).map(|k|rat((k as i64%3)+1,7)).collect()).unwrap();
    let mut host=native_section_seed(&field,theta,current,&wave);
    let mut backend=NativeSectionReference {sections:0,invalidated:false,malformed_count:false,malformed_mesh:false,
        foreign:None,capture_foreign:true};
    host.receive_recorded_contact_continuing_blind_with_realization(&empty,&receiver,&wave,ticks,&mut backend).unwrap();
    let before=format!("{:?}",host.resident());
    let refused=host.receive_recorded_contact_free_with_realization(&empty,&receiver,&mut backend);
    assert!(matches!(refused,Err(HnnError::Unadmitted {
        reason:"a resident section imports only into its own unchanged issued native opening" })),"{refused:?}");
    assert_eq!(backend.sections,2);assert!(backend.invalidated);
    assert_eq!(format!("{:?}",host.resident()),before);
}


#[test]
fn resident_physical_section_off_decoder_mesh_refuses_before_native_publication() {
    let (field,theta,current)=crate::hnn::physical::contact::recorded_contact_tests::fixture();
    let receiver=field.receivers()[0].clone();let phases=ReceivingPhases::declare(&field,&theta,&current,&receiver).unwrap();
    let ticks=phases.junction_steps();let empty=crate::hnn::tests::support::encoded(&field,&[]);
    let wave=MatchedWave::new(integer(2),field.step().clone(),
        (0..2*ticks).map(|k|rat((k as i64%3)+1,7)).collect()).unwrap();
    let mut host=native_section_seed(&field,theta,current,&wave);
    let before=format!("{:?}",host.resident());
    let mut backend=NativeSectionReference {sections:0,invalidated:false,malformed_count:false,
        malformed_mesh:true,foreign:None,capture_foreign:false};
    let refused=host.receive_recorded_contact_continuing_blind_with_realization(&empty,&receiver,&wave,ticks,&mut backend);
    assert!(matches!(refused,Err(HnnError::Unadmitted {
        reason:"a resident primal point lies on its actual wave and decoder-scaled contact meshes" })),"{refused:?}");
    assert_eq!(backend.sections,1);assert!(backend.invalidated);
    assert_eq!(format!("{:?}",host.resident()),before);
}

/// A prepared numerical owner reports its workspace only AFTER preparation and checks
/// the actual common issuance before its explicit host-reference execution. The deliberately
/// over-budget report is a refusal probe; no huge allocation or native tick is attempted.
struct NativeSectionPreparationProbe {
    inner: NativeSectionReference,
    key: Option<crate::hnn::word::realization::PhysicalSectionPreparationKey>,
    preparations: usize,
    declared_workspace_bits: u64,
    workspace_bits: u64,
    fail_preparation: bool,
    retain_foreign_key: bool,
}
impl NativeSectionPreparationProbe {
    fn new(declared_workspace_bits: u64) -> Self {
        Self {
            inner: NativeSectionReference { sections: 0, invalidated: false,
                malformed_count: false, malformed_mesh: false, foreign: None,
                capture_foreign: false },
            key: None, preparations: 0, declared_workspace_bits, workspace_bits: 0,
            fail_preparation: false, retain_foreign_key: false,
        }
    }
}
impl ConditionalColumnRealization for NativeSectionPreparationProbe {
    fn advance(&mut self, _: &ConditionalColumnTick<'_>) -> Result<ConditionalColumnImage, HnnError> {
        panic!("a prepared section does not execute through a per-tick adapter")
    }
    fn realizes_physical_sections(&self) -> bool { true }
    fn prepare_physical_section(&mut self, packet: &crate::hnn::word::realization::PhysicalSectionPacket<'_>)
        -> Result<(), HnnError> {
        assert!(!self.inner.invalidated);
        self.preparations += 1;
        if self.fail_preparation {
            return refuse("the test backend refused its actual section preparation before motion");
        }
        let own = packet.preparation_key();
        assert!(own.matches(packet));
        assert!(own.clone() == packet.preparation_key());
        if self.retain_foreign_key {
            assert!(!self.key.as_ref().expect("one prior preparation").matches(packet),
                "equal native values do not merge separately issued openings");
        } else {
            self.key = Some(own);
        }
        self.workspace_bits = self.declared_workspace_bits;
        Ok(())
    }
    fn additional_bits(&self) -> Result<u64, HnnError> {
        assert!(self.key.is_some(), "workspace is read only after the actual preparation hook");
        Ok(self.workspace_bits)
    }
    fn execute_physical_section(&mut self, packet: &crate::hnn::word::realization::PhysicalSectionPacket<'_>)
        -> Result<crate::hnn::word::realization::PhysicalSectionImage, HnnError> {
        if !self.key.as_ref().is_some_and(|key| key.matches(packet)) {
            return refuse("a prepared section belongs to its actual native packet");
        }
        self.inner.execute_physical_section(packet)
    }
    fn invalidate(&mut self) {
        self.inner.invalidate();
        self.key = None;
    }
}

#[test]
fn resident_physical_section_preparation_and_workspace_refuse_before_motion() {
    let (field, theta, current) = crate::hnn::physical::contact::recorded_contact_tests::fixture();
    let receiver = field.receivers()[0].clone();
    let phases = ReceivingPhases::declare(&field, &theta, &current, &receiver).unwrap();
    let ticks = phases.junction_steps();
    let empty = crate::hnn::tests::support::encoded(&field, &[]);
    let wave = MatchedWave::new(integer(2), field.step().clone(),
        (0..2*ticks).map(|k| rat((k as i64%3)+1,7)).collect()).unwrap();
    let seed = native_section_seed(&field, theta, current, &wave);
    // Reporting the entire fixed native allowance as extra workspace necessarily exceeds
    // it beside the actual nonempty packet/held point. The allowance is not enlarged.
    let allowance = seed.resident().held_contact_variation().unwrap().budget.bits;
    for preparation_error in [true, false] {
        let mut host = PhysicalReceiver::from_resident(&field, seed.resident().fork().unwrap()).unwrap();
        let before = format!("{:?}", host.resident());
        let mut backend = NativeSectionPreparationProbe::new(allowance);
        backend.fail_preparation = preparation_error;
        let refused = host.receive_recorded_contact_continuing_blind_with_realization(
            &empty, &receiver, &wave, ticks, &mut backend);
        let reason = if preparation_error {
            "the test backend refused its actual section preparation before motion"
        } else {
            "the held contact variation exceeded its fixed exact-bit budget"
        };
        assert!(matches!(refused, Err(HnnError::Unadmitted { reason: actual }) if actual == reason));
        assert_eq!(backend.preparations, 1);
        assert_eq!(backend.inner.sections, 0, "workspace refusal executes no native section");
        assert!(backend.inner.invalidated);
        assert!(backend.key.is_none());
        assert_eq!(format!("{:?}", host.resident()), before);
    }
}

#[test]
fn resident_physical_section_preparation_key_refuses_an_equal_foreign_opening() {
    let (field, theta, current) = crate::hnn::physical::contact::recorded_contact_tests::fixture();
    let receiver = field.receivers()[0].clone();
    let phases = ReceivingPhases::declare(&field, &theta, &current, &receiver).unwrap();
    let ticks = phases.junction_steps();
    let empty = crate::hnn::tests::support::encoded(&field, &[]);
    let wave = MatchedWave::new(integer(2), field.step().clone(),
        (0..2*ticks).map(|k| rat((k as i64%3)+1,7)).collect()).unwrap();
    let seed = native_section_seed(&field, theta, current, &wave);
    let mut own = PhysicalReceiver::from_resident(&field, seed.resident().fork().unwrap()).unwrap();
    let mut foreign = PhysicalReceiver::from_resident(&field, seed.resident().fork().unwrap()).unwrap();
    assert_eq!(own.current(), foreign.current());
    assert_eq!(own.constitution(), foreign.constitution());
    assert_eq!(own.resident().carried(), foreign.resident().carried());
    assert_eq!(own.resident().recording(), foreign.resident().recording());
    assert_eq!(own.resident().held_contact_variation().unwrap().columns(),
        foreign.resident().held_contact_variation().unwrap().columns());
    let mut backend = NativeSectionPreparationProbe::new(0);
    let accepted = own.receive_recorded_contact_continuing_blind_with_realization(
        &empty, &receiver, &wave, ticks, &mut backend).unwrap();
    assert!(accepted.closes());
    assert_eq!(backend.preparations, 1);
    assert_eq!(backend.inner.sections, 1);
    assert!(!backend.inner.invalidated);
    backend.retain_foreign_key = true;
    let before = format!("{:?}", foreign.resident());
    let refused = foreign.receive_recorded_contact_continuing_blind_with_realization(
        &empty, &receiver, &wave, ticks, &mut backend);
    assert!(matches!(refused, Err(HnnError::Unadmitted {
        reason: "a prepared section belongs to its actual native packet" })));
    assert_eq!(backend.preparations, 2);
    assert_eq!(backend.inner.sections, 1, "foreign preparation refuses before reference execution");
    assert!(backend.inner.invalidated);
    assert_eq!(format!("{:?}", foreign.resident()), before);
}

#[derive(Clone, Copy, Debug)]
enum LoadedFoldFault {
    State, Remainder, Phase, Output, ReflectedSign, Drive, Width,
    FoldedWork, FieldWork, CopiedWork, LoadedPort, Bound,
}
impl LoadedFoldFault {
    fn reason(self) -> &'static str {
        match self {
            Self::State | Self::Remainder | Self::Phase | Self::Output | Self::Width =>
                "a resident loaded fold and its retained last point share exact state, fibre, phase and output coordinates",
            Self::ReflectedSign | Self::Drive =>
                "the resident recording binds its actual last pressure, reflected output and folded port work",
            Self::CopiedWork =>
                "the actual resident section closes native power and its unsplit recorded circulation",
            Self::FoldedWork | Self::FieldWork | Self::LoadedPort | Self::Bound =>
                "the resident loaded work is the same folded work as its native field receipt",
        }
    }
}
struct NativeSectionLoadedFoldProbe {
    inner: NativeSectionReference,
    fault: LoadedFoldFault,
}
impl ConditionalColumnRealization for NativeSectionLoadedFoldProbe {
    fn advance(&mut self, _: &ConditionalColumnTick<'_>) -> Result<ConditionalColumnImage, HnnError> {
        panic!("a loaded-fold section does not use a per-tick adapter")
    }
    fn realizes_physical_sections(&self) -> bool { true }
    fn execute_physical_section(&mut self, packet: &crate::hnn::word::realization::PhysicalSectionPacket<'_>)
        -> Result<crate::hnn::word::realization::PhysicalSectionImage, HnnError> {
        let mut image = self.inner.execute_physical_section(packet)?;
        let output = &mut image.output;
        let ring = packet.recording().ring();
        let coordinate = packet.recording().coordinate();
        let unit = packet.recording().lattice().unwrap().unit();
        let last = output.resonators[ring].as_mut().unwrap().steps.last_mut().unwrap();
        match self.fault {
            LoadedFoldFault::State => last.state[0][0] += &unit,
            LoadedFoldFault::Remainder => {
                last.remainders.rate[0] = if last.remainders.rate[0].is_zero() {
                    &unit/integer(8)
                } else { Rat::zero() };
            },
            LoadedFoldFault::Phase => last.phase += packet.recording().operands().phases(),
            LoadedFoldFault::Output => {
                let value = last.output.iter_mut().find(|x| !x.is_zero())
                    .expect("the actual pressure fixture has a nonzero last reflected wave");
                *value = -value.clone();
            },
            LoadedFoldFault::ReflectedSign => {
                let before = dot(&output.circulation.last.reflected, &output.circulation.last.reflected);
                let value = output.circulation.last.reflected.iter_mut().find(|x| !x.is_zero())
                    .expect("the actual pressure fixture has a nonzero last reflected wave");
                *value = -value.clone();
                assert_eq!(dot(&output.circulation.last.reflected, &output.circulation.last.reflected), before,
                    "the wrong signed output retains precisely the original energy");
            },
            LoadedFoldFault::Drive => {
                // Preserve b=drive-(2/Y)rate while substituting a foreign last pressure.
                last.drive[coordinate] += integer(1);
                last.rate[coordinate] += packet.recording().operands().admittance()/integer(2);
            },
            LoadedFoldFault::Width => { last.right.pop(); },
            LoadedFoldFault::FoldedWork => {
                last.pump += integer(1);
                last.dissipation += integer(1);
            },
            LoadedFoldFault::FieldWork => {
                output.field_balance.pump += integer(1);
                output.field_balance.resonator_dissipation += integer(1);
            },
            LoadedFoldFault::CopiedWork => {
                output.balance.resist += integer(1);
                output.balance.contrast -= integer(1);
            },
            LoadedFoldFault::LoadedPort => {
                // Both copied balances still close and their terms match each other;
                // only the actual sum of loaded port work exposes this substitution.
                output.balance.loaded_port += integer(1);
                output.balance.resist -= integer(1);
                output.field_balance.loaded_port += integer(1);
                output.field_balance.resist -= integer(1);
                output.field_balance.interconnection += integer(1);
            },
            LoadedFoldFault::Bound => output.field_balance.resonator_bound += integer(1),
        }
        assert!(output.balance.closes(), "the copied native scalar balance still closes: {:?}", self.fault);
        assert!(output.field_balance.closes(), "the separate field scalar balance still closes: {:?}", self.fault);
        assert!(output.circulation.closes());
        for (g, resonance) in output.resonators.iter().enumerate() {
            if let Some(resonance) = resonance {
                assert!(crate::hnn::word::ResonatorBalance::of(g, resonance).closes(),
                    "the separate resonator scalar balance still closes: {:?}", self.fault);
            }
        }
        Ok(image)
    }
    fn additional_bits(&self) -> Result<u64, HnnError> { self.inner.additional_bits() }
    fn invalidate(&mut self) { self.inner.invalidate(); }
}

#[test]
fn resident_physical_section_loaded_fold_and_copied_work_refuse_before_publication() {
    let (field, theta, current) = crate::hnn::physical::contact::recorded_contact_tests::fixture();
    let receiver = field.receivers()[0].clone();
    let phases = ReceivingPhases::declare(&field, &theta, &current, &receiver).unwrap();
    let ticks = phases.junction_steps();
    let empty = crate::hnn::tests::support::encoded(&field, &[]);
    let wave = MatchedWave::new(integer(2), field.step().clone(),
        (0..2*ticks).map(|k| rat((k as i64%3)+1,7)).collect()).unwrap();
    let seed = native_section_seed(&field, theta, current, &wave);
    for fault in [LoadedFoldFault::State, LoadedFoldFault::Remainder, LoadedFoldFault::Phase,
        LoadedFoldFault::Output, LoadedFoldFault::ReflectedSign, LoadedFoldFault::Drive,
        LoadedFoldFault::Width, LoadedFoldFault::FoldedWork, LoadedFoldFault::FieldWork,
        LoadedFoldFault::CopiedWork, LoadedFoldFault::LoadedPort, LoadedFoldFault::Bound] {
        let mut host = PhysicalReceiver::from_resident(&field, seed.resident().fork().unwrap()).unwrap();
        let before = format!("{:?}", host.resident());
        let mut backend = NativeSectionLoadedFoldProbe {
            inner: NativeSectionReference { sections: 0, invalidated: false,
                malformed_count: false, malformed_mesh: false, foreign: None,
                capture_foreign: false }, fault,
        };
        let refused = host.receive_recorded_contact_continuing_blind_with_realization(
            &empty, &receiver, &wave, ticks, &mut backend);
        assert!(matches!(refused, Err(HnnError::Unadmitted { reason }) if reason == fault.reason()),
            "the exact loaded consistency guard refuses {:?}", fault);
        assert_eq!(backend.inner.sections, 1);
        assert!(backend.inner.invalidated);
        assert_eq!(format!("{:?}", host.resident()), before, "no Resident write for {:?}", fault);
    }
}

#[derive(Clone, Copy)]
enum StationSectionFault { None, Clock, MissingColumn, NegativeRadius, LastAnchor }
struct NativeStationSectionReference {
    sections: usize,
    invalidated: bool,
    fault: StationSectionFault,
}
impl ConditionalColumnRealization for NativeStationSectionReference {
    fn advance(&mut self,_:&ConditionalColumnTick<'_>)->Result<ConditionalColumnImage,HnnError> {
        panic!("a station section executes one complete physical section, not the tick adapter")
    }
    fn realizes_physical_sections(&self)->bool {true}
    fn realizes_station_sections(&self)->bool {true}
    fn execute_physical_section(&mut self,p:&crate::hnn::word::realization::PhysicalSectionPacket<'_>)
        ->Result<crate::hnn::word::realization::PhysicalSectionImage,HnnError> {
        assert!(!self.invalidated);self.sections+=1;p.reference_image()
    }
    fn execute_physical_station_section(&mut self,p:&crate::hnn::word::realization::PhysicalSectionPacket<'_>)
        ->Result<crate::hnn::word::realization::PhysicalStationSectionImage,HnnError> {
        assert!(!self.invalidated);self.sections+=1;
        let image=p.reference_station_image()?;
        let (image,mut samples)=image.into_parts();
        match self.fault {
            StationSectionFault::None=>{},
            StationSectionFault::Clock=>samples.station_ticks[0]+=1,
            StationSectionFault::MissingColumn=>{samples.columns.as_mut().unwrap().centers[0].pop();},
            StationSectionFault::NegativeRadius=>samples.columns.as_mut().unwrap().radii[0][0][0]=-integer(1),
            StationSectionFault::LastAnchor=>samples.anchors.last_mut().unwrap()[0]+=integer(1),
        }
        p.station_image(image.output,samples)
    }
    fn additional_bits(&self)->Result<u64,HnnError> {Ok(0)}
    fn invalidate(&mut self) {self.invalidated=true;}
}

#[test]
fn resident_station_sections_read_incoming_columns_and_publish_the_same_current_and_carried_return() {
    let (field,theta,current)=crate::hnn::physical::contact::recorded_contact_tests::fixture();
    let receiver=field.receivers()[0].clone();
    let phases=ReceivingPhases::declare(&field,&theta,&current,&receiver).unwrap();let ticks=phases.junction_steps();
    let wave=MatchedWave::new(integer(2),field.step().clone(),
        (0..2*ticks).map(|k|rat((k as i64%3)+1,7)).collect()).unwrap();
    let mut host=native_section_seed(&field,theta,current,&wave);
    let mut section=PhysicalReceiver::from_resident(&field,host.resident().fork().unwrap()).unwrap();
    let empty=crate::hnn::tests::support::encoded(&field,&[]);
    let target=crate::hnn::tests::support::encoded(&field,&[0]);let frame=host.current().clone();
    let mut a_cursor=crate::hnn::ratio::PacketPhaseCursor::open(&field,&target,&frame,&receiver).unwrap();
    let mut b_cursor=crate::hnn::ratio::PacketPhaseCursor::open(&field,&target,&frame,&receiver).unwrap();
    let mut backend=NativeStationSectionReference {sections:0,invalidated:false,fault:StationSectionFault::None};
    let a=host.communicate_recorded_contact_region_continuing(&empty,&receiver,&wave,ticks,|issued| {
        let region=a_cursor.next_region(&field,issued.scope().current(),&receiver)?.unwrap();
        let mask=region.observations().iter().map(Option::is_some).collect();issued.answer(region,mask).map(Some)
    }).unwrap();
    let b=section.communicate_recorded_contact_region_continuing_with_realization(&empty,&receiver,&wave,ticks,&mut backend,|issued| {
        assert!(issued.scope().inputs().is_none());
        let circulation=issued.scope().section().expect("actual aggregate input receipt");
        assert_eq!(circulation.count,ticks);assert_eq!(issued.scope().pressures().unwrap().len(),ticks);
        let region=b_cursor.next_region(&field,issued.scope().current(),&receiver)?.unwrap();
        let mask=region.observations().iter().map(Option::is_some).collect();issued.answer(region,mask).map(Some)
    }).unwrap();
    assert!(a.closes()&&b.closes());assert_eq!(backend.sections,1);assert!(!backend.invalidated);
    assert_eq!(a.carry,b.carry);assert_eq!(a.recording,b.recording);assert_eq!(a.station_features,b.station_features);
    assert_eq!(a.station_response,b.station_response);
    let ca=a.held_comparison.as_ref().unwrap().as_ref().unwrap();let cb=b.held_comparison.as_ref().unwrap().as_ref().unwrap();
    assert_eq!(ca.total,cb.total);assert_eq!(ca.carried,cb.carried);assert_eq!(ca.within_word,cb.within_word);
    assert_eq!(ca.total_radius,cb.total_radius);assert_eq!(ca.carried_radius,cb.carried_radius);
    assert_eq!(ca.within_word_radius,cb.within_word_radius);
    assert_eq!(host.constitution(),section.constitution());
    assert_eq!(host.resident().held_contact_variation().unwrap().columns(),section.resident().held_contact_variation().unwrap().columns());
    assert_eq!(host.resident().held_contact_variation().unwrap().column_radii(),section.resident().held_contact_variation().unwrap().column_radii());
    // A NEW actual free Word observes the admitted successor, under new native issuance.
    let a=host.communicate_recorded_contact_region_free(&empty,&receiver,|_|Ok(None)).unwrap();
    let b=section.communicate_recorded_contact_region_free_with_realization(&empty,&receiver,&mut backend,|issued| {
        assert!(issued.scope().free_ticks().is_some());assert!(issued.scope().pressures().is_none());
        assert!(issued.scope().section().is_some());Ok(None)
    }).unwrap();
    assert!(a.closes()&&b.closes());assert_eq!(backend.sections,2);assert!(!backend.invalidated);
    assert_eq!(a.carry,b.carry);assert_eq!(a.recording,b.recording);assert_eq!(a.station_features,b.station_features);
    assert_eq!(a.station_response,b.station_response);
    assert_eq!(host.resident().held_contact_variation().unwrap().columns(),section.resident().held_contact_variation().unwrap().columns());
    assert_eq!(host.resident().held_contact_variation().unwrap().column_radii(),section.resident().held_contact_variation().unwrap().column_radii());
}

#[test]
fn malformed_resident_station_crossings_publish_nothing_and_invalidate_the_backend() {
    let (field,theta,current)=crate::hnn::physical::contact::recorded_contact_tests::fixture();
    let receiver=field.receivers()[0].clone();
    let phases=ReceivingPhases::declare(&field,&theta,&current,&receiver).unwrap();let ticks=phases.junction_steps();
    let wave=MatchedWave::new(integer(2),field.step().clone(),vec![rat(1,7);2*ticks]).unwrap();
    let seed=native_section_seed(&field,theta,current,&wave);let empty=crate::hnn::tests::support::encoded(&field,&[]);
    for fault in [StationSectionFault::Clock,StationSectionFault::MissingColumn,StationSectionFault::NegativeRadius,StationSectionFault::LastAnchor] {
        let mut receiver_state=PhysicalReceiver::from_resident(&field,seed.resident().fork().unwrap()).unwrap();
        let before=format!("{:?}",receiver_state.resident());
        let mut backend=NativeStationSectionReference {sections:0,invalidated:false,fault};
        assert!(receiver_state.communicate_recorded_contact_region_continuing_with_realization(
            &empty,&receiver,&wave,ticks,&mut backend,|_|panic!("malformed station samples issue no comparison")).is_err());
        assert_eq!(backend.sections,1);assert!(backend.invalidated);
        assert_eq!(format!("{:?}",receiver_state.resident()),before);
    }
}

#[test]
fn resident_station_observer_extent_and_late_bits_preserve_one_completed_finite_passage() {
    let (field,theta,current)=crate::hnn::physical::contact::recorded_contact_tests::fixture();
    let receiver=field.receivers()[0].clone();
    let phases=ReceivingPhases::declare(&field,&theta,&current,&receiver).unwrap();let ticks=phases.junction_steps();
    let wave=MatchedWave::new(integer(2),field.step().clone(),vec![rat(1,7);2*ticks]).unwrap();
    let host=native_section_seed(&field,theta,current,&wave);let resident=host.resident();
    let held=resident.held_contact_variation().unwrap().clone();
    let make_word=|| {
        let mut charts=Charts::new();let mut prepared=crate::hnn::propagation::PreparedOperands::default();
        Word::continue_source_received_recorded_prepared(&field,resident.constitution(),resident.current(),
            resident.recorded_continuation_source_arc().unwrap(),&mut charts,resident.carried().unwrap(),
            resident.recording().unwrap(),&mut prepared).unwrap().0
    };
    let mut full_word=make_word();let opened=held.opened(&full_word).unwrap();
    let mut full_backend=NativeStationSectionReference {sections:0,invalidated:false,fault:StationSectionFault::None};
    let full=held.run_recorded_station_response_realized(&mut full_word,&opened,&phases,held.station_response_budget(),
        Some((&wave,ticks)),&mut full_backend).unwrap();
    let response=full.response.as_ref().unwrap().response();
    let response_only_bits=response.matrix.entries().iter()
        .chain(response.radius_matrix.as_ref().unwrap().entries()).map(|x|x.numer().bits()+x.denom().bits()).sum::<u64>();
    let opening_bits=response.matrix_bits-response_only_bits;
    assert!(response_only_bits>0);
    let parameters=held.coordinates().len();let coordinates=values(&opened[0]).count();
    let old_matrix_extent=phases.aperture()*response.matrix.rows()/phases.aperture()*(2*parameters+coordinates);
    let mut blind_word=make_word();let mut blind_backend=NativeStationSectionReference {sections:0,invalidated:false,fault:StationSectionFault::None};
    let blind=held.run_recorded_physical_section(&mut blind_word,ticks,&phases,&opened,Some((&wave,ticks)),&mut blind_backend).unwrap();
    for (budget,expected_extra_work) in [
        (gain::StationResponseBudget {ratios:old_matrix_extent,bits:held.budget.bits},0),
        (gain::StationResponseBudget {ratios:held.budget.ratios,bits:opening_bits},ticks*coordinates),
    ] {
        let mut word=make_word();let mut backend=NativeStationSectionReference {sections:0,invalidated:false,fault:StationSectionFault::None};
        let completed=held.run_recorded_station_response_realized(&mut word,&opened,&phases,budget,
            Some((&wave,ticks)),&mut backend).unwrap();
        assert!(completed.response.is_err());assert_eq!(backend.sections,1);assert!(!backend.invalidated);
        assert_eq!(word.change().unwrap(),blind_word.change().unwrap());
        assert_eq!(word.reception_end().unwrap(),blind_word.reception_end().unwrap());
        assert_eq!(word.recording_carry().unwrap(),blind_word.recording_carry().unwrap());
        assert_eq!(completed.next.columns(),blind.columns());assert_eq!(completed.next.column_radii(),blind.column_radii());
        assert!(completed.next.column_radii().iter().flatten().any(|e|!e.is_zero()));
        assert_eq!(completed.next.reading().column_ticks,blind.reading().column_ticks+expected_extra_work);
        assert_eq!(completed.next.reading().words,blind.reading().words);
        assert_eq!(completed.station_anchors,full.station_anchors);
    }
}

#[test]
fn native_station_plan_refuses_an_equal_foreign_packet_issuance_before_motion() {
    let (field,theta,current)=crate::hnn::physical::contact::recorded_contact_tests::fixture();
    let receiver=field.receivers()[0].clone();let phases=ReceivingPhases::declare(&field,&theta,&current,&receiver).unwrap();
    let ticks=phases.junction_steps();let wave=MatchedWave::new(integer(2),field.step().clone(),vec![rat(1,7);2*ticks]).unwrap();
    let host=native_section_seed(&field,theta,current,&wave);let resident=host.resident();
    let held=resident.held_contact_variation().unwrap();
    let make_word=|| {
        let mut charts=Charts::new();let mut prepared=crate::hnn::propagation::PreparedOperands::default();
        Word::continue_source_received_recorded_prepared(&field,resident.constitution(),resident.current(),
            resident.recorded_continuation_source_arc().unwrap(),&mut charts,resident.carried().unwrap(),
            resident.recording().unwrap(),&mut prepared).unwrap().0
    };
    let mut a=make_word();let mut b=make_word();let opened=held.opened(&a).unwrap();
    let pa=held.recorded_physical_packet(&mut a,ticks,&phases,&opened,Some((&wave,ticks))).unwrap();
    let mut pb=held.recorded_physical_packet(&mut b,ticks,&phases,&opened,Some((&wave,ticks))).unwrap();
    assert_eq!(pa.opening(),pb.opening());assert_eq!(pa.current(),pb.current());assert_eq!(pa.drive(),pb.drive());
    let (plan,error)=gain::StationSectionPlan::prepare(held,&a,&opened,&phases,held.station_response_budget(),&pa).unwrap();
    assert!(error.is_none());assert!(plan.matches(&pa));assert!(!plan.matches(&pb));
    assert!(pb.declare_station_plan(plan).is_err());assert_eq!(a.ticks(),0);assert_eq!(b.ticks(),0);
    assert_eq!(a.change().unwrap(),b.change().unwrap());
    assert_eq!(a.recording_carry().unwrap(),b.recording_carry().unwrap());
}
