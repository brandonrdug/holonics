//! Bounded host observed continuation, using the same source/learning/retention owners.
use super::learning::{OPEN_BUDGET, chain_declaration};
use crate::hnn::constitution::{Constitution, ContinuingState};
use crate::hnn::encoding::observed::PairedObservation;
use crate::hnn::encoding::placement::OccurrencePlacement;
use crate::hnn::field::{ConstitutionRead, Current, Field};
use crate::hnn::paired::{PairedCarrier, PairingDeclaration};
use crate::hnn::port::ExecutionPort;
use crate::hnn::reference::{ExposedResident, Reference, Resident};
use crate::ratio::integer;
use crate::ratio::linear::ExactRatMatrix;

fn fixture(aperture: usize) -> (Reference, Resident, PairingDeclaration) {
    fixture_population(aperture, 1 << 16)
}

fn fixture_population(
    aperture: usize,
    population: u64,
) -> (Reference, Resident, PairingDeclaration) {
    fixture_receiver(aperture, population, 2)
}

fn fixture_receiver(
    aperture: usize,
    population: u64,
    receiver: usize,
) -> (Reference, Resident, PairingDeclaration) {
    // One predeclared population, independent of the content or its chunk lengths.
    let mut declaration = chain_declaration(population);
    declaration.receivers[0].aperture = aperture;
    declaration.receivers[0].ring = receiver;
    declaration.lattice.clear();
    let field = Field::declare(declaration.by_lattice_rule()).unwrap();
    let pairing = PairingDeclaration::Family {
        table: vec![(0, 1), (1, 0), (2, 3), (3, 2)],
    };
    let free = ExactRatMatrix::shaped(
        8,
        4,
        (0..8)
            .map(|r| {
                (0..4)
                    .map(|c| integer(i64::from((r == 2 && c == 0) || (r == 3 && c == 2))))
                    .collect()
            })
            .collect(),
    )
    .unwrap();
    let port = PairedCarrier::complete_port(&field, 0, &pairing, &free).unwrap();
    let carrier = PairedCarrier::admit(&field, 0, &pairing, &port).unwrap();
    let material = Constitution::initial(&field, OPEN_BUDGET)
        .unwrap()
        .with_symmetric_source(0, port, carrier.symmetry())
        .unwrap();
    // A source-local control has a declared nonzero receiving map so its adjoint
    // reaches E immediately. The ordinary chain's receiving map is founded at zero.
    let material = if receiver == 0 {
        material
            .with_ports(0, None, None, Some(ExactRatMatrix::identity(8).unwrap()))
            .unwrap()
    } else {
        material
    };
    let reference = Reference::new(4, OPEN_BUDGET);
    let resident = reference
        .mount_with(&field, &Current::at_rest(&field), material)
        .unwrap();
    (reference, resident, pairing)
}

#[test]
fn observed_continuation_reencodes_the_same_cell_after_a_source_deposit() {
    // The aperture-one receiver shares the source ring so its return reaches E in this
    // one-tick fixture; the distant receiver's first short words need not change E.
    let (reference, mut resident, pairing) = fixture_receiver(1, 1 << 16, 0);
    reference
        .observe_cell_continuing(&mut resident, &pairing, 0, None)
        .unwrap();
    let (field, _, _) = reference.read(&resident).unwrap();
    let stale = PairedObservation::admit(&field, resident.constitution(), &pairing)
        .unwrap()
        .encode(&[2])
        .unwrap();
    let before_port = resident.constitution().source_port(0).unwrap().clone();
    let receipt = reference
        .observe_cell_continuing(&mut resident, &pairing, 2, None)
        .unwrap();
    assert_eq!(receipt.cells, 2);
    assert_ne!(
        resident.constitution().source_port(0).unwrap(),
        &before_port,
        "the fixture must actually change E, not merely reencode an unchanged boundary"
    );
    assert!(
        stale
            .check_observed_material(resident.constitution())
            .is_err()
    );
    let before = format!("{resident:?}");
    let (moment, _) = resident.continuing().unwrap();
    assert!(
        reference
            .ingest(&mut resident, Some(&moment), &stale)
            .is_err()
    );
    assert_eq!(
        format!("{resident:?}"),
        before,
        "all state is unchanged on stale refusal"
    );
    let source = resident.moment(&moment).unwrap();
    assert_eq!(source.cells(), 2);
    assert_eq!(source.phase_counts(0, 1).unwrap(), &[1, 0, 0, 0]);
    assert_eq!(source.phase_counts(0, 2).unwrap(), &[0, 0, 1, 0]);
}

#[test]
fn observed_continuation_two_external_chunks_equal_one_and_fork_leaves_trunk_exact() {
    let (reference, trunk, pairing) = fixture(1);
    let trunk_before = format!("{trunk:?}");
    let mut whole = trunk.clone();
    let mut split = trunk.clone();
    let classes = [0, 2];
    let whole_receipts: Vec<_> = classes
        .iter()
        .map(|&class| {
            reference
                .observe_cell_continuing(&mut whole, &pairing, class, None)
                .unwrap()
        })
        .collect();
    let mut split_receipts = Vec::new();
    for chunk in classes.chunks(1) {
        for &class in chunk {
            split_receipts.push(
                reference
                    .observe_cell_continuing(&mut split, &pairing, class, None)
                    .unwrap(),
            );
        }
    }
    assert_eq!(whole_receipts, split_receipts);
    assert_eq!(whole.constitution(), split.constitution());
    assert_eq!(whole.current(), split.current());
    assert_eq!(whole.carried(), split.carried());
    assert_eq!(whole.charts(), split.charts());
    assert_eq!(whole.address(), split.address());
    assert_eq!(
        whole.continuing_state(0).unwrap(),
        split.continuing_state(0).unwrap()
    );
    assert_eq!(
        format!("{trunk:?}"),
        trunk_before,
        "fork changes no trunk state or caches"
    );
    let learned_trunk = format!("{whole:?}");
    let mut generation = whole.clone();
    let (moment, _) = generation.continuing().unwrap();
    let phases = generation.admitted()[0].clone();
    reference.refine(&mut generation, &moment, &phases).unwrap();
    assert_eq!(
        format!("{whole:?}"),
        learned_trunk,
        "a generation fork's carry, handles and chart reads never mutate its learned trunk"
    );
}

#[test]
fn observed_continuation_is_blind_and_preserves_occurrence_placement() {
    let (reference, trunk, pairing) = fixture(1);
    let (field, _, _) = reference.read(&trunk).unwrap();
    let mut a = trunk.clone();
    let mut b = trunk.clone();
    let placement = OccurrencePlacement::at(&field, trunk.current(), &[vec![1, 1, 1]]).unwrap();
    let ra = reference
        .observe_cell_continuing(&mut a, &pairing, 0, Some(&placement))
        .unwrap();
    let rb = reference
        .observe_cell_continuing(&mut b, &pairing, 2, None)
        .unwrap();
    assert_eq!(ra.prediction, rb.prediction);
    assert_eq!(
        ra.refine, rb.refine,
        "current target and placement cannot affect blind refine"
    );
    assert_eq!(a.current().lift(), placement.arrivals()[0]);
    let (moment, _) = a.continuing().unwrap();
    assert_eq!(
        a.moment(&moment).unwrap().phase_counts(0, 1).unwrap(),
        &[1, 0, 0, 0]
    );
    let before = format!("{a:?}");
    assert!(
        reference
            .observe_cell_continuing(&mut a, &pairing, 0, Some(&placement))
            .is_err()
    );
    assert_eq!(
        format!("{a:?}"),
        before,
        "wrong opening cannot consume or deposit a cell"
    );
}

#[test]
fn observed_continuation_refuses_wider_apertures_without_state_change() {
    let (reference, mut resident, pairing) = fixture(2);
    let before = format!("{resident:?}");
    assert!(
        reference
            .observe_cell_continuing(&mut resident, &pairing, 0, None)
            .is_err()
    );
    assert_eq!(format!("{resident:?}"), before);
}

#[test]
fn observed_continuation_keeps_its_cumulative_count_across_joint_clock_closure() {
    use num_bigint::BigInt;
    let (reference, mounted, pairing) = fixture(1);
    let field = mounted.field();
    let opening = Current::at(
        field,
        field
            .rings()
            .iter()
            .map(|ring| BigInt::from(ring.period() - 1))
            .collect(),
    )
    .unwrap();
    let mut resident = reference
        .mount_with(field, &opening, mounted.constitution().clone())
        .unwrap();
    let first = reference
        .observe_cell_continuing(&mut resident, &pairing, 0, None)
        .unwrap();
    assert!(first.close.is_some(), "the fixture crosses the joint clock");
    let (moment, aeon_cells) = resident.continuing().unwrap();
    assert_eq!(aeon_cells, 0);
    assert_eq!(resident.moment(&moment).unwrap().cells(), 1);
    let second = reference
        .observe_cell_continuing(&mut resident, &pairing, 2, None)
        .unwrap();
    assert_eq!(second.cells, 2);
    assert_eq!(
        resident.continuing().unwrap().0,
        moment,
        "never discard and reopen"
    );
}

#[test]
fn observed_continuation_refuses_past_the_predeclared_population_atomically() {
    let (_, opening, _) = fixture(1);
    let population = opening.field().capacity().n_star();
    let (reference, mut resident, pairing) = fixture_population(1, population);
    let cell = PairedObservation::admit(resident.field(), resident.constitution(), &pairing)
        .unwrap()
        .encode(&[0])
        .unwrap();
    let mut moment = None;
    for _ in 0..population {
        let (id, fed) = reference
            .ingest(&mut resident, moment.as_ref(), &cell)
            .unwrap();
        moment = Some(id);
        if fed.forward.into_present().unwrap().carry_out {
            let family = resident.admitted().to_vec();
            reference.close_aeon(&mut resident, &family).unwrap();
        }
    }
    assert_eq!(
        resident.moment(&moment.unwrap()).unwrap().cells(),
        population
    );
    let before = format!("{resident:?}");
    assert!(
        reference
            .observe_cell_continuing(&mut resident, &pairing, 2, None)
            .is_err()
    );
    assert_eq!(format!("{resident:?}"), before);
}

#[test]
fn integrated_observation_keeps_refine_blind_and_reencodes_same_placed_class_after_deposit() {
    let (reference, trunk, pairing) = fixture_receiver(1, 1 << 16, 0);
    let field = trunk.field();
    let placement = OccurrencePlacement::at(field, trunk.current(), &[vec![1, 1, 1]]).unwrap();

    // The delivered class and its placement enter after the same blind refine.
    let mut zero = trunk.clone();
    let mut two = trunk.clone();
    let zero_receipt = reference
        .observe_cell_continuing_with_precision(&mut zero, &pairing, 0, Some(&placement))
        .unwrap();
    let two_receipt = reference
        .observe_cell_continuing_with_precision(&mut two, &pairing, 2, Some(&placement))
        .unwrap();
    assert_eq!(zero_receipt.prediction, two_receipt.prediction);
    assert_eq!(zero_receipt.refine, two_receipt.refine);
    assert!(zero_receipt.precision.checked && two_receipt.precision.checked);
    assert_eq!(zero.current().lift(), placement.arrivals()[0]);
    assert_eq!(two.current().lift(), placement.arrivals()[0]);
    let (zero_moment, _) = zero.continuing().unwrap();
    let (two_moment, _) = two.continuing().unwrap();
    assert_eq!(
        zero.moment(&zero_moment)
            .unwrap()
            .phase_counts(0, 1)
            .unwrap(),
        &[1, 0, 0, 0]
    );
    assert_eq!(
        two.moment(&two_moment).unwrap().phase_counts(0, 1).unwrap(),
        &[0, 0, 1, 0]
    );

    // On the source-local paired fixture, class 2 changes the actual source material. The
    // observation compared below was admitted at the old material and must be encoded again
    // with the same class and placement after its deposit/publication.
    let mut continuing = trunk.clone();
    reference
        .observe_cell_continuing_with_precision(&mut continuing, &pairing, 0, None)
        .unwrap();
    let before = continuing.constitution().clone();
    let next_placement =
        OccurrencePlacement::at(field, continuing.current(), &[vec![2, 1, 0]]).unwrap();
    let stale = PairedObservation::admit(field, &before, &pairing)
        .unwrap()
        .encode_placed(&[2], &next_placement)
        .unwrap();
    stale.check_observed_material(&before).unwrap();
    let before_port = before.source_port(0).unwrap().clone();
    let receipt = reference
        .observe_cell_continuing_with_precision(&mut continuing, &pairing, 2, Some(&next_placement))
        .unwrap();
    assert_eq!(receipt.cells, 2);
    assert_eq!(continuing.current().lift(), next_placement.arrivals()[0]);
    assert_ne!(
        continuing.constitution().source_port(0).unwrap(),
        &before_port,
        "the comparison's reached source material must actually change"
    );
    assert!(
        stale
            .check_observed_material(continuing.constitution())
            .is_err()
    );
    assert_eq!(receipt.comparison_commit, before.commit());
    assert_ne!(receipt.precision.before_commit, receipt.comparison_commit);
    assert_eq!(receipt.ingestion_commit, receipt.precision.after_commit);
    let (moment, _) = continuing.continuing().unwrap();
    assert_eq!(
        continuing
            .moment(&moment)
            .unwrap()
            .phase_counts(0, 1)
            .unwrap(),
        &[1, 0, 0, 0]
    );
    assert_eq!(
        continuing
            .moment(&moment)
            .unwrap()
            .phase_counts(0, 2)
            .unwrap(),
        &[0, 0, 1, 0]
    );
}

#[test]
fn integrated_natural_no_event_leaves_precision_accounting_unchanged() {
    // This unmodified paired receiver-2 fixture is a natural no-event control. No carried map
    // remainder or feature is seeded by the test.
    let (reference, mut resident, pairing) = fixture(1);
    let receipt = reference
        .observe_cell_continuing_with_precision(&mut resident, &pairing, 0, None)
        .unwrap();
    let precision = &receipt.precision;
    assert!(precision.checked);
    assert!(precision.event.is_none());
    assert_eq!(precision.before_commit, precision.after_commit);
    assert_eq!(precision.before_exponent, precision.after_exponent);
    assert_eq!(precision.balance_before, precision.balance_after);
    assert_eq!(precision.balance_after.publications, 0);
}

#[test]
fn integrated_precision_continuation_restores_v4_provenance_through_carryout() {
    use num_bigint::BigInt;

    let (reference, mounted, pairing) = fixture(1);
    let field = mounted.field();
    let opening = Current::at(
        field,
        field
            .rings()
            .iter()
            .map(|ring| BigInt::from(ring.period() - 1))
            .collect(),
    )
    .unwrap();
    let mut warm = reference
        .mount_with(field, &opening, mounted.constitution().clone())
        .unwrap();
    let first = reference
        .observe_cell_continuing_with_precision(&mut warm, &pairing, 0, None)
        .unwrap();
    assert!(
        first.close.is_some(),
        "the first cell crosses the joint clock"
    );

    // The carried passage, including the producing receiver of the retained arrived operand,
    // is restored from v4 rather than reconstructed from the still-admitted family.
    let state = warm.continuing_state(field.sources()[0]).unwrap();
    let cold_state = ContinuingState::from_text(&state.to_text()).unwrap();
    assert!(
        cold_state
            .passage()
            .unwrap()
            .starts_with("resident-passage 4\n")
    );
    let mut cold = reference
        .mount_continued(
            field,
            &Current::at_rest(field),
            mounted.constitution().clone(),
            &cold_state,
        )
        .unwrap();
    assert_eq!(cold.charts(), warm.charts());
    assert_eq!(cold.address(), warm.address());
    assert_eq!(cold.current(), warm.current());
    assert_eq!(cold.continuing(), warm.continuing());

    let warm_next = reference
        .observe_cell_continuing_with_precision(&mut warm, &pairing, 2, None)
        .unwrap();
    let cold_next = reference
        .observe_cell_continuing_with_precision(&mut cold, &pairing, 2, None)
        .unwrap();
    assert_eq!(warm_next, cold_next);
    assert_eq!(
        warm.continuing_state(0).unwrap(),
        cold.continuing_state(0).unwrap()
    );
    assert_eq!(warm.constitution(), cold.constitution());
    assert_eq!(warm.current(), cold.current());
    assert_eq!(warm.carried(), cold.carried());
    assert_eq!(warm.charts(), cold.charts());
}

#[test]
fn the_fixed_precision_control_is_unchanged() {
    // Captured before this change on the exact R1 base 59bb0724134154deaa1f444ea0728dbeb3f841ca.
    // Compare every old receipt field exactly, omitting only the newly added, empty evidence.
    let baseline = include_str!("observed_continuing_fixed_precision_59bb072.txt");
    let (reference, mut resident, pairing) = fixture(1);
    let mut actual = String::new();
    for (cell, class) in [0, 2, 0, 2].into_iter().enumerate() {
        let receipt = reference
            .observe_cell_continuing(&mut resident, &pairing, class, None)
            .unwrap();
        assert!(!receipt.precision.checked);
        assert!(receipt.precision.source.is_empty());
        assert!(receipt.precision.source_exponent_before.is_empty());
        assert!(receipt.precision.source_exponent_after.is_empty());
        assert!(receipt.precision.pair_read_after.is_empty());
        let added = ", source: [], source_exponent_before: [], source_exponent_after: [], pair_read_after: []";
        let debug = format!("{receipt:?}");
        assert_eq!(debug.matches(added).count(), 1);
        actual.push_str(&format!(
            "FIXED_PRECISION_BASELINE_CELL_{cell}={}\n",
            debug.replacen(added, "", 1)
        ));
    }
    assert_eq!(
        actual, baseline,
        "all exact R1 control receipts must stay equal"
    );
}

#[test]
fn observed_continuation_publishes_the_pair_port() {
    use num_traits::Zero;

    // The smallest ordinary observed fixture: its distant receiver starts at W = 0.
    // The source-local E-deposit control instead declares W = I and can already publish pairs
    // on the coarse grain. No pair remainder or nonzero receiving map is seeded here.
    let (reference, mut resident, pairing) = fixture(1);
    let field = resident.field().clone();
    let mut published = false;
    let mut later_deposit_changed_pairs = false;
    for class in [0, 2, 0, 2, 0, 2, 0, 2] {
        let before: Vec<_> = field
            .offsets()
            .iter()
            .map(|&offset| {
                (
                    offset,
                    resident
                        .constitution()
                        .pair_port(0, offset)
                        .unwrap()
                        .clone(),
                )
            })
            .collect();
        let receipt = reference
            .observe_cell_continuing_with_precision(&mut resident, &pairing, class, None)
            .unwrap();
        for event in &receipt.precision.source {
            let (_, reads) = receipt
                .precision
                .pair_read_after
                .iter()
                .find(|(ring, _)| *ring == event.ring())
                .unwrap();
            for &(offset, row) in event.erased() {
                let (_, read) = reads
                    .iter()
                    .find(|(declared, _)| *declared == offset)
                    .unwrap();
                assert!(
                    !read[row].is_zero(),
                    "each erased offset row must be published"
                );
            }
        }
        if published && receipt.precision.source.is_empty() {
            // With no source rebase in this cell, only its actual pair deposit changes these
            // published factors. This witnesses a later deposit reaching the finer grain.
            later_deposit_changed_pairs |= before.iter().any(|(offset, pair)| {
                resident.constitution().pair_port(0, *offset).unwrap() != pair
            });
        }
        published |= !receipt.precision.source.is_empty();
        println!(
            "natural_pair_publication cell={} events={:?} pair_read_after={:?}",
            receipt.cells, receipt.precision.source, receipt.precision.pair_read_after
        );
    }
    assert!(
        published,
        "the unmodified observed fixture must derive its first source event"
    );
    assert!(
        later_deposit_changed_pairs,
        "a later pair deposit must publish a nonzero factor delta without another rebase"
    );
}

#[test]
fn source_precision_save_restore_preserves_the_next_observed_cell() {
    let (reference, mut warm, pairing) = fixture(1);
    let field = warm.field().clone();
    let opening = warm.constitution().clone();
    let mut first_publication = None;
    for (index, class) in [0, 2, 0, 2, 0, 2, 0, 2].into_iter().enumerate() {
        let receipt = reference
            .observe_cell_continuing_with_precision(&mut warm, &pairing, class, None)
            .unwrap();
        if !receipt.precision.source.is_empty() {
            first_publication = Some(index);
            break;
        }
    }
    let index = first_publication.expect("a natural source rebase precedes the save");
    let state = warm.continuing_state(0).unwrap();
    let state = ContinuingState::from_text(&state.to_text()).unwrap();
    let mut cold = reference
        .mount_continued(&field, &Current::at_rest(&field), opening, &state)
        .unwrap();
    // Whole-constitution equality includes every pair factor and its carried remainder.
    assert_eq!(warm.constitution(), cold.constitution());
    assert_eq!(
        warm.constitution()
            .lattice(crate::hnn::Locus::SourcePort(0))
            .unwrap(),
        cold.constitution()
            .lattice(crate::hnn::Locus::SourcePort(0))
            .unwrap(),
    );
    for &offset in field.offsets() {
        assert_eq!(
            warm.constitution().pair_port(0, offset),
            cold.constitution().pair_port(0, offset)
        );
    }
    assert_eq!(
        warm.continuing_state(0).unwrap(),
        cold.continuing_state(0).unwrap()
    );
    let next = [0, 2][(index + 1) % 2];
    let warm_next = reference
        .observe_cell_continuing_with_precision(&mut warm, &pairing, next, None)
        .unwrap();
    let cold_next = reference
        .observe_cell_continuing_with_precision(&mut cold, &pairing, next, None)
        .unwrap();
    assert_eq!(warm_next, cold_next);
    assert_eq!(
        warm.continuing_state(0).unwrap(),
        cold.continuing_state(0).unwrap()
    );
}
