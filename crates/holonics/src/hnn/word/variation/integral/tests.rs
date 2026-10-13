use super::super::*;
use super::*;
use crate::hnn::chart::Charts;
use crate::hnn::constitution::{CAMPAIGN_ONE_BUDGET, Lattice};
use crate::hnn::encoding::{BoundaryIncidence, DrivenEntrance};
use crate::hnn::field::{ContactDeclaration, CribDeclaration, FieldDeclaration, RingDeclaration};
use crate::hnn::ring::ResonatorMaterial;
use crate::hnn::wave::MatchedWave;
use crate::hnn::word::variation::{
    ContactCoordinate, ContactVariationAction, EndChange, HeldContactVariation, Operands,
    VariationBudget, Word, coordinate_forms, gain,
};
use crate::ratio::{Rat, integer, rat};
use num_traits::Zero;
use std::sync::Arc;

// Reuse the accepted recorded-medium fixture and its native source/recording opening.
// The pressure warm Word below is exactly the first Word of
// recorded_lattice_tests::two_recorded_lattice_words_pair_total_and_carried_columns_with_independent_transposes.
fn fixture() -> (Field, Constitution, Current) {
    super::super::recorded_lattice_tests::fixture()
}

fn recorded_word<'a>(field: &'a Field, theta: &Constitution, current: &Current) -> Word<'a> {
    super::super::recorded_lattice_tests::word(field, theta, current)
}

fn budget(
    word: &Word<'_>,
    phases: &crate::hnn::receiving::ReceivingPhases,
    ticks: usize,
) -> VariationBudget {
    let state_coordinates = values(&word.change().unwrap()).count();
    let parameters = 12;
    VariationBudget {
        ratios: (parameters * state_coordinates)
            .max((parameters + state_coordinates) * phases.aperture() * 4),
        bits: CAMPAIGN_ONE_BUDGET * (ticks.max(1) as u64),
        column_ticks: parameters * ticks,
    }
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
    let (first, _) = Word::open_source_received_recorded_point_prepared(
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
    let mut held = HeldContactVariation::begin_on_word(
        &first,
        VariationBudget {
            ratios: parameters * values(&shape).count(),
            bits: CAMPAIGN_ONE_BUDGET * 12,
            column_ticks: parameters * 12,
        },
        ContactVariationAction::RealizedFactorTranslation,
    )
    .unwrap();
    let mut before_columns = held.columns();
    before_columns[0].storage[1][0] = rat(1, 7);
    before_columns[1].storage[2][0] = rat(2, 9);
    held.columns
        .set(
            before_columns
                .iter()
                .map(IntegralEndChange::encode)
                .collect(),
        )
        .unwrap();
    held.read_bits().unwrap();

    let before = first.reception_end().unwrap();
    let recording = first.recording_carry().unwrap();
    let before_ops = first.operands().clone();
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
    let mut projected = before_columns;
    for column in &mut projected {
        column.storage[1].fill(Rat::zero());
        column.storage[2].fill(Rat::zero());
    }
    assert_eq!(
        entered.columns(),
        projected,
        "the decoded columns equal Π_source J componentwise"
    );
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
