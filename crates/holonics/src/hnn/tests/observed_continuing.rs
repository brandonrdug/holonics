//! Bounded host observed continuation, using the same source/learning/retention owners.
use super::learning::{OPEN_BUDGET, chain_declaration};
use crate::hnn::constitution::Constitution;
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
