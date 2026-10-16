//! The width-one schedule's reduction addresses and exact online oracle.
use super::learning::chain_declaration;
use super::support::encoded;
use crate::hnn::cohort::{CohortSchedule, PassageExtent, ScheduleError};
use crate::hnn::field::{Current, Field};
use crate::hnn::port::{ExecutionPort, Handle};
use crate::hnn::reference::{Reception, Reference};
use crate::hnn::word::Absorption;

fn extent(learning_index: usize, target_cells: usize) -> PassageExtent {
    PassageExtent {
        learning_index,
        target_cells,
    }
}

#[test]
fn cohort_geometry_orders_real_cells_without_padding_or_reordering() {
    let schedule =
        CohortSchedule::new(vec![extent(7, 2), extent(11, 1), extent(14, 3)], 1).unwrap();
    assert_eq!(schedule.total_cells(), 6);
    assert_eq!(schedule.rounds(), 3);
    let addresses: Vec<_> = (0..schedule.rounds())
        .map(|r| {
            schedule
                .cells(r)
                .map(|c| (c.lane, c.learning_index, c.cell_index))
                .collect::<Vec<_>>()
        })
        .collect();
    assert_eq!(
        addresses,
        vec![
            vec![(0, 7, 0), (1, 11, 0), (2, 14, 0)],
            vec![(0, 7, 1), (2, 14, 1)],
            vec![(2, 14, 2)]
        ]
    );
    assert_eq!(schedule.cells(usize::MAX).count(), 0);
    assert_eq!(
        schedule.require_online(),
        Err(ScheduleError::AggregateDepositRequired)
    );
}

#[test]
fn cohort_geometry_refuses_unsupported_or_ambiguous_extents() {
    for (passages, width, error) in [
        (vec![], 1, ScheduleError::EmptyCohort),
        (vec![extent(0, 0)], 1, ScheduleError::EmptyPassage),
        (
            vec![extent(2, 1), extent(1, 1)],
            1,
            ScheduleError::UnorderedPassages,
        ),
        (
            vec![extent(2, 1), extent(2, 1)],
            1,
            ScheduleError::UnorderedPassages,
        ),
        (vec![extent(0, 1)], 0, ScheduleError::UnsupportedWindow),
        (vec![extent(0, 1)], 2, ScheduleError::UnsupportedWindow),
        (
            vec![extent(0, usize::MAX), extent(1, 1)],
            1,
            ScheduleError::ExtentOverflow,
        ),
    ] {
        assert_eq!(CohortSchedule::new(passages, width), Err(error));
    }
}

#[test]
fn cohort_single_cell_rounds_equal_online_returns_and_continuing_state() {
    let mut declaration = chain_declaration(1 << 16);
    declaration.receivers[0].aperture = 1;
    let field = Field::declare(declaration).unwrap();
    let port = Reference::campaign_one().with_reception(Reception::Carry(Absorption::Nothing));
    let mut online = port.mount(&field, &Current::at_rest(&field)).unwrap();
    let mut scheduled = online.clone();
    // Two exterior sections on the SAME residents, rather than resetting the carry at a boundary.
    // This isolates schedule equivalence; listener diagnostics and precision policy remain exterior.
    for (section, targets) in [vec![1, 2], vec![3, 0]].into_iter().enumerate() {
        let source = encoded(&field, &[0, 1, 2]);
        let (direct_moment, direct_ingest) = port.ingest(&mut online, None, &source).unwrap();
        let (round_moment, round_ingest) = port.ingest(&mut scheduled, None, &source).unwrap();
        assert_eq!(direct_ingest, round_ingest);
        let schedule = CohortSchedule::new(vec![extent(section, targets.len())], 1).unwrap();
        schedule.require_online().unwrap();
        for (j, &class) in targets.iter().enumerate() {
            let cells: Vec<_> = schedule.cells(j).collect();
            assert_eq!(cells.len(), 1);
            assert_eq!((cells[0].learning_index, cells[0].cell_index), (section, j));
            let phases = online.admitted()[0].clone();
            let round_phases = scheduled.admitted()[0].clone();
            assert_eq!(phases, round_phases);
            let target = encoded(&field, &[class]);
            let round_target = encoded(&field, &[targets[cells[0].cell_index]]);
            let (dp, dr) = port.refine(&mut online, &direct_moment, &phases).unwrap();
            let (ds, dc) = port.compare(&mut online, dp, &target).unwrap();
            let dd = port.deposit(&mut online, ds).unwrap();
            let executed = crate::hnn::cohort::OnlineRound::new(
                &schedule,
                j,
                round_moment,
                round_phases,
                round_target.clone(),
            )
            .unwrap()
            .advance(&port, &mut scheduled)
            .unwrap();
            assert_eq!(dr, executed.refined);
            assert_eq!(dc, executed.compared);
            assert_eq!(dd, executed.deposited);
            assert_eq!(
                port.ingest(&mut online, Some(&direct_moment), &target)
                    .unwrap(),
                port.ingest(&mut scheduled, Some(&round_moment), &round_target)
                    .unwrap()
            );
            assert_eq!(online.constitution(), scheduled.constitution());
            assert_eq!(online.charts(), scheduled.charts());
            assert_eq!(online.carried(), scheduled.carried());
            assert_eq!(online.address(), scheduled.address());
            assert_eq!(online.ledger(), scheduled.ledger());
        }
        assert_eq!(
            port.discard(&mut online, Handle::Moment(direct_moment))
                .unwrap(),
            port.discard(&mut scheduled, Handle::Moment(round_moment))
                .unwrap()
        );
        assert_eq!(
            online.continuing_state(0).unwrap(),
            scheduled.continuing_state(0).unwrap()
        );
    }
}

fn receiving_fixture() -> (
    Field,
    Reference,
    CohortSchedule,
    Vec<crate::hnn::Resident>,
    Vec<crate::hnn::reference::cohort::RoundInput>,
) {
    let mut declaration = chain_declaration(1 << 16);
    declaration.receivers[0].aperture = 1;
    let field = Field::declare(declaration).unwrap();
    let port = Reference::campaign_one().with_reception(Reception::Carry(Absorption::Nothing));
    let base = port.mount(&field, &Current::at_rest(&field)).unwrap();
    let schedule = CohortSchedule::new(vec![extent(4, 1), extent(9, 1)], 1).unwrap();
    let mut residents = vec![base.clone(), base];
    let mut inputs = Vec::new();
    for (cell, (source, target)) in schedule.cells(0).zip([([0, 1, 2], 1), ([3, 2, 1], 3)]) {
        let resident = &mut residents[cell.lane];
        let (moment, _) = port
            .ingest(resident, None, &encoded(&field, &source))
            .unwrap();
        inputs.push(crate::hnn::reference::cohort::RoundInput {
            cell,
            moment,
            phases: resident.admitted()[0].clone(),
            target: encoded(&field, &[target]),
        });
    }
    (field, port, schedule, residents, inputs)
}

#[test]
fn cohort_receiving_b2_executes_one_joined_deposit_and_exact_member_certificate() {
    use crate::hnn::constitution::{Family, Locus};
    use crate::hnn::field::ConstitutionRead;
    use crate::hnn::reference::cohort::dispatch_receiving_map_round;
    use crate::ratio::{Rat, integer, rat};
    use num_traits::{One, Signed, Zero};
    let (_, port, schedule, mut residents, inputs) = receiving_fixture();
    let predecessor = residents[0].constitution().clone();
    let mut tree = predecessor.landmarks(2).unwrap().clone();
    let mut population = predecessor.population(2).unwrap().clone();
    let result =
        dispatch_receiving_map_round(&schedule, 0, &port, &mut residents, &inputs).unwrap();
    assert_eq!(residents[0].constitution(), residents[1].constitution());
    assert_eq!(result.reading.commit, predecessor.commit() + 1);
    assert_eq!(result.reading.landmarks, 2);
    assert_eq!(result.reading.storage_growth, Rat::zero());
    assert!(
        result
            .reading
            .steps
            .iter()
            .all(|(l, s)| *l == Locus::ReceivingMap(2) && s.family == Family::Map)
    );
    assert_eq!(
        result.joined.linear()[0].samples,
        result
            .members
            .iter()
            .flat_map(|m| m.samples.clone())
            .collect::<Vec<_>>()
    );
    assert_eq!(result.joined.reach().unwrap().stations.len(), 0);
    assert!(
        result
            .members
            .iter()
            .all(|m| !m.reach.stations.is_empty() && !m.omitted_loci.is_empty())
    );
    for step in result.joined.landmarks() {
        tree.deposit(&step.address, step.class).unwrap();
    }
    for step in result.joined.receiving() {
        population.receive(&step.faces()).unwrap();
    }
    assert_eq!(residents[0].constitution().landmarks(2).unwrap(), &tree);
    assert_eq!(
        residents[0].constitution().population(2).unwrap(),
        &population
    );
    // An independently written scalar evaluation of the joined direction's Fisher form.
    // s=1/2; b=2 sum |w|[(119/80) Var_p(Re Df)+(1/4)||Im Df||²].
    let (unit, admitted_alignment, moves, cap) = result.direction.as_ref().unwrap();
    let mut total = Rat::zero();
    let mut widest = Rat::one();
    for (member, input) in result.members.iter().zip(&inputs) {
        let target = input.target.classes_read().next().unwrap();
        let mut block = Rat::zero();
        for sample in &member.samples {
            let delta = unit.apply(&sample.feature).unwrap();
            let real: Vec<_> = delta.iter().step_by(2).cloned().collect();
            let masses: Vec<_> = sample.masses.clone().unwrap_or_else(|| {
                sample
                    .covector
                    .iter()
                    .step_by(2)
                    .enumerate()
                    .map(|(class, g)| {
                        (if class == target {
                            Rat::one()
                        } else {
                            Rat::zero()
                        }) - g
                    })
                    .collect()
            });
            let mean: Rat = masses.iter().zip(&real).map(|(p, x)| p * x).sum();
            let variance: Rat = masses
                .iter()
                .zip(&real)
                .map(|(p, x)| p * (x - &mean) * (x - &mean))
                .sum();
            let phase: Rat = delta.iter().skip(1).step_by(2).map(|x| x * x).sum();
            block +=
                integer(2) * sample.weight.abs() * (rat(119, 80) * variance + rat(1, 4) * phase);
            widest = widest.max(real.iter().max().unwrap() - real.iter().min().unwrap());
        }
        assert_eq!(member.direction_metric.as_ref().unwrap().0, block);
        total += block;
    }
    let raw_alignment: Rat = result
        .members
        .iter()
        .map(|m| m.direction_metric.as_ref().unwrap().2.clone())
        .sum();
    let defect = crate::hnn::constitution::odometer_alignment_defect_probe(
        &result.joined.linear()[0].samples,
        &unit.to_rows(),
    )
    .unwrap();
    let expected_alignment = if raw_alignment.is_negative() {
        raw_alignment
    } else {
        (raw_alignment - defect).max(Rat::zero())
    };
    assert_eq!(admitted_alignment, &expected_alignment);
    assert_eq!(&total, moves);
    assert_eq!(&widest, cap);
    let joint = result
        .reading
        .joint
        .as_ref()
        .expect("fixture has a nonzero certified map direction");
    assert!(joint.holds());
    for (_, step) in &result.reading.steps {
        assert_eq!(step.gain, Rat::one());
        assert!(step.step.curvature >= rat(1, 2) * moves);
        assert!(&step.step.step * cap <= Rat::one());
    }
    // The immutable predecessor still carries its original commit/statistics.
    assert_eq!(
        predecessor.commit() + 1,
        residents[0].constitution().commit()
    );
    assert_ne!(
        predecessor.population(2),
        residents[0].constitution().population(2)
    );
}

#[test]
fn cohort_receiving_b2_late_collection_refusal_is_atomic() {
    use crate::hnn::port::MomentId;
    use crate::hnn::reference::cohort::dispatch_receiving_map_round;
    let (_, port, schedule, mut residents, mut inputs) = receiving_fixture();
    let before: Vec<_> = residents
        .iter()
        .map(|r| r.continuing_state(0).unwrap())
        .collect();
    // The first member is already refined/compared on private state when this second lookup fails.
    inputs[1].moment = MomentId(u64::MAX);
    assert!(dispatch_receiving_map_round(&schedule, 0, &port, &mut residents, &inputs).is_err());
    assert_eq!(
        before,
        residents
            .iter()
            .map(|r| r.continuing_state(0).unwrap())
            .collect::<Vec<_>>()
    );
}

#[test]
fn cohort_online_dispatcher_preserves_refused_pending_handle_and_retry() {
    use super::support::encoded_classes;
    use crate::hnn::cohort::OnlineRound;
    let (field, port, _, mut members, inputs) = receiving_fixture();
    let mut native = members.remove(0);
    let mut dispatched = native.clone();
    let input = &inputs[0];
    let schedule = CohortSchedule::new(vec![extent(4, 1)], 1).unwrap();
    let bad = encoded_classes(8, &[1]);
    let (pending, refined) = port
        .refine(&mut native, &input.moment, &input.phases)
        .unwrap();
    assert!(port.compare(&mut native, pending, &bad).is_err());
    let mut cursor =
        OnlineRound::new(&schedule, 0, input.moment, input.phases.clone(), bad).unwrap();
    assert!(cursor.advance(&port, &mut dispatched).is_err());
    assert_eq!(cursor.pending(), Some(pending));
    assert_eq!(
        native.continuing_state(0).unwrap_err(),
        dispatched.continuing_state(0).unwrap_err()
    );
    assert_eq!(native.constitution(), dispatched.constitution());
    assert_eq!(native.charts(), dispatched.charts());
    assert_eq!(native.carried(), dispatched.carried());
    assert_eq!(native.address(), dispatched.address());
    assert_eq!(native.ledger(), dispatched.ledger());
    let target = encoded(&field, &[1]);
    let (staged, compared) = port.compare(&mut native, pending, &target).unwrap();
    let deposited = port.deposit(&mut native, staged).unwrap();
    cursor.replace_target(target).unwrap();
    let result = cursor.advance(&port, &mut dispatched).unwrap();
    assert_eq!(result.refined, refined);
    assert_eq!(result.compared, compared);
    assert_eq!(result.deposited, deposited);
    assert_eq!(
        native.continuing_state(0).unwrap(),
        dispatched.continuing_state(0).unwrap()
    );
    assert!(cursor.advance(&port, &mut dispatched).is_err());
}

#[test]
fn cohort_receiving_singleton_matches_native_restricted_deposit() {
    use crate::hnn::constitution::{LinearLocus, Locus};
    use crate::hnn::port::Deposit;
    use crate::hnn::reference::cohort::dispatch_receiving_map_round;
    let (_, port, _, mut residents, mut inputs) = receiving_fixture();
    residents.truncate(1);
    inputs.truncate(1);
    let schedule = CohortSchedule::new(vec![extent(4, 1)], 1).unwrap();
    let mut native = residents[0].clone();
    let input = &inputs[0];
    let (pending, _) = port
        .refine(&mut native, &input.moment, &input.phases)
        .unwrap();
    let (_, compared) = port.compare(&mut native, pending, &input.target).unwrap();
    let produced = compared.deposit.present().unwrap();
    let restricted = Deposit::new(
        produced.commit(),
        produced
            .linear()
            .iter()
            .filter(|s| s.locus == LinearLocus::Receiving(2))
            .cloned()
            .collect(),
        vec![],
        vec![Locus::ReceivingMap(2)],
    )
    .with_reach(produced.reach().unwrap().clone())
    .with_landmarks(produced.landmarks().to_vec())
    .with_landmark_observations(
        produced
            .landmark_partition()
            .map(|p| (p, produced.landmark_observations().unwrap().to_vec())),
    )
    .unwrap()
    .with_receiving(produced.receiving().to_vec());
    let (expected, reading) = native
        .constitution()
        .deposited_within(&restricted, &native.retention())
        .unwrap();
    let result =
        dispatch_receiving_map_round(&schedule, 0, &port, &mut residents, &inputs).unwrap();
    assert_eq!(&expected, residents[0].constitution());
    assert_eq!(reading.joint, result.reading.joint);
    assert_eq!(reading.storage_growth, result.reading.storage_growth);
    assert_eq!(reading.steps.len(), result.reading.steps.len());
    for ((l, a), (r, b)) in reading.steps.iter().zip(&result.reading.steps) {
        assert_eq!(l, r);
        assert_eq!(a.step, b.step);
        assert_eq!(a.moves, b.moves);
        assert_eq!(a.gain, b.gain);
        assert_eq!(a.bound, b.bound);
    }
}

#[test]
fn cohort_online_budget_stop_consumes_the_native_staged_handle() {
    use crate::hnn::HnnError;
    use crate::hnn::cohort::OnlineRound;
    let mut declaration = chain_declaration(1 << 16);
    declaration.receivers[0].aperture = 1;
    let field = Field::declare(declaration).unwrap();
    let port = Reference::new(64, 1).with_reception(Reception::Carry(Absorption::Nothing));
    let mut direct = port.mount(&field, &Current::at_rest(&field)).unwrap();
    let (moment, _) = port
        .ingest(&mut direct, None, &encoded(&field, &[0, 1, 2]))
        .unwrap();
    let mut scheduled = direct.clone();
    let phases = direct.admitted()[0].clone();
    let target = encoded(&field, &[1]);
    let (pending, _) = port.refine(&mut direct, &moment, &phases).unwrap();
    let (staged, _) = port.compare(&mut direct, pending, &target).unwrap();
    let native_error = port.deposit(&mut direct, staged).unwrap_err();
    assert!(matches!(native_error, HnnError::ConstitutionBudget { .. }));
    let schedule = CohortSchedule::new(vec![extent(0, 1)], 1).unwrap();
    let mut cursor = OnlineRound::new(&schedule, 0, moment, phases, target).unwrap();
    assert!(matches!(
        cursor.advance(&port, &mut scheduled),
        Err(HnnError::ConstitutionBudget { .. })
    ));
    assert_eq!(cursor.staged(), None);
    assert_eq!(direct.stopped(), scheduled.stopped());
    assert_eq!(
        direct.continuing_state(0).unwrap_err(),
        scheduled.continuing_state(0).unwrap_err()
    );
    assert_eq!(direct.constitution(), scheduled.constitution());
    assert_eq!(direct.charts(), scheduled.charts());
    assert_eq!(direct.carried(), scheduled.carried());
    assert_eq!(direct.address(), scheduled.address());
    assert_eq!(direct.ledger(), scheduled.ledger());
    assert!(matches!(
        port.deposit(&mut direct, staged),
        Err(HnnError::DepositsStopped { .. })
    ));
    assert!(matches!(
        cursor.advance(&port, &mut scheduled),
        Err(HnnError::DepositsStopped { .. })
    ));
}
