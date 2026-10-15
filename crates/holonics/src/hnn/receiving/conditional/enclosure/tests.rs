use super::*;
use crate::hnn::constitution::{
    ContinuingState, LandmarkStep, Lattice, LinearLocus, LinearStep, Sample,
};
use crate::hnn::port::Deposit;
use crate::ratio::rat;

fn fixture(trained: bool) -> (Field, Constitution, ReceivingPhases, Current, ActiveAddress) {
    let field = crate::hnn::tests::learning::chain();
    let current = Current::at_rest(&field);
    let mut theta = Constitution::initial(&field, 1 << 32).unwrap();
    let phases = ReceivingPhases::declare(&field, &theta, &current, &field.receivers()[0]).unwrap();
    if trained {
        for _ in 0..4 {
            let deposit = Deposit::new(&theta, Vec::new(), Vec::new(), Vec::new())
                .with_landmarks(vec![
                    LandmarkStep {
                        ring: phases.ring(),
                        address: vec![Letter::Cell(0), Letter::Boundary],
                        class: 1,
                    },
                    LandmarkStep {
                        ring: phases.ring(),
                        address: vec![Letter::Cell(1), Letter::Boundary],
                        class: 0,
                    },
                ])
                .with_receiving(vec![ReceivingStep {
                    ring: phases.ring(),
                    tree: rat(3, 4),
                    combined: ExactInterval::point(rat(1, 4)),
                }]);
            theta = theta.deposited(&deposit).unwrap().0;
        }
    }
    let address = ActiveAddress::of_field(&field, &current, &theta).unwrap();
    (field, theta, phases, current, address)
}

fn waves(enclosures: &[ReceivingWaveEnclosure], grain: u64) -> Faces {
    Faces::of_reads(
        &enclosures
            .iter()
            .map(|enclosure| enclosure.executed.clone())
            .collect::<Vec<_>>(),
        grain,
    )
    .unwrap()
}

fn enclosures(
    field: &Field,
    theta: &Constitution,
    phases: &ReceivingPhases,
    current: &Current,
    release: Rat,
) -> Vec<ReceivingWaveEnclosure> {
    let release = ReceivingMapRelease::at(
        phases.ring(),
        theta.clock(Locus::ReceivingMap(phases.ring())),
        release,
    )
    .unwrap();
    (0..phases.aperture())
        .map(|j| {
            let mut anchor = vec![Rat::zero(); field.ring(phases.ring()).width()];
            let index = j % anchor.len();
            anchor[index] = Rat::one();
            phases
                .enclose_map_release(field, theta, current, &anchor, &release)
                .unwrap()
        })
        .collect()
}

// Numerical normal-law control, not a substitute for a source-issued comparison.
fn map_update(theta: &Constitution, phases: &ReceivingPhases) -> Constitution {
    let sample = Sample {
        weight: Rat::one(),
        feature: vec![rat(1, 3), rat(1, 5), rat(-1, 7), rat(1, 11)],
        covector: (0..4)
            .flat_map(|class| {
                [
                    if class == 0 { rat(3, 4) } else { rat(-1, 4) },
                    if class == 0 { rat(1, 7) } else { Rat::zero() },
                ]
            })
            .collect(),
        masses: None,
    };
    let deposit = Deposit::new(
        theta,
        vec![LinearStep {
            locus: LinearLocus::Receiving(phases.ring()),
            samples: vec![sample],
        }],
        Vec::new(),
        vec![Locus::ReceivingMap(phases.ring())],
    )
    .with_reach(crate::hnn::constitution::Reach {
        receiver: phases.ring(),
        stations: phases.epochs().map(|epoch| u64::try_from(epoch).unwrap()).collect(),
        entries: vec![0],
        phases: 1,
        loci: crate::hnn::retention::loci(&crate::hnn::tests::learning::chain())
            .into_iter()
            .collect(),
    });
    theta.deposited(&deposit).unwrap().0
}

#[test]
fn physical_and_native_read_share_the_carried_centre_and_release_transport() {
    let lattice = Lattice::new(4);
    let unit = lattice.unit();
    let relation = PhysicalReceiving::seeded(
        vec![vec![Rat::zero(); 2]; 4],
        lattice,
        &[(0, &unit * rat(1, 4)), (3, &unit * rat(-1, 4))],
        7,
    );
    let feature = [rat(-2, 3), rat(3, 5)];
    let carrier = relation.carrier().unwrap();
    let released = &unit / integer(2) * carrier.release_budget();
    let shared =
        PhysicalReceiving::enclose_carried_coefficients(4, 2, &feature, &released, |index| {
            carrier.remainder(index)
        })
        .unwrap();
    assert_eq!(relation.enclosure(&feature).unwrap(), Some(shared.clone()));
    assert_eq!(shared.0[0], &unit * rat(1, 4) * &feature[0]);
    assert_eq!(shared.0[1], &unit * rat(-1, 4) * &feature[1]);
    assert_eq!(shared.1, &released * (feature[0].abs() + feature[1].abs()));
    assert_eq!(carrier.release_budget(), rat(7, 8));
    // A later finer mesh cannot shrink the bound supplied from the old origin.
    let finer = lattice.finer(3).unwrap();
    assert!(released > finer.unit() / integer(2) * carrier.release_budget());
    assert_eq!(
        PhysicalReceiving::enclose_carried_coefficients(4, 2, &feature, &released, |index| carrier
            .remainder(index))
        .unwrap(),
        shared
    );
    assert!(
        PhysicalReceiving::enclose_carried_coefficients(4, 2, &[Rat::one()], &released, |_| {
            Rat::zero()
        })
        .is_err()
    );
    let (field, theta, phases, current, _) = fixture(false);
    let theta = map_update(&theta, &phases);
    let release = ReceivingMapRelease::at(
        phases.ring(),
        theta.clock(Locus::ReceivingMap(phases.ring())),
        released,
    )
    .unwrap();
    let anchor = vec![rat(1, 3), rat(1, 5), rat(-1, 7), rat(1, 11)];
    let actual = phases
        .enclose_map_release(&field, &theta, &current, &anchor, &release)
        .unwrap();
    let law = theta.receiving_law(phases.ring()).unwrap();
    let remainder = law.map_remainder();
    assert!(remainder.entries().iter().any(|entry| !entry.is_zero()));
    assert!(actual.carried().iter().any(|entry| !entry.is_zero()));
    for i in 0..law.map().rows() {
        let retained: Rat = (0..law.map().columns())
            .map(|j| {
                let index = i * law.map().columns() + j;
                (&law.map().entries()[index] + &remainder.entries()[index]) * &actual.feature()[j]
            })
            .sum();
        assert_eq!(
            &actual.executed().logits[i] + &actual.carried()[i],
            retained
        );
        assert_eq!(
            actual.reference()[i].lower,
            &retained - actual.release_radius()
        );
        assert_eq!(
            actual.reference()[i].upper,
            retained + actual.release_radius()
        );
    }
}

#[test]
fn degenerate_enclosure_is_the_existing_scored_conditional_read() {
    let (field, theta, phases, current, address) = fixture(true);
    let enclosures = enclosures(&field, &theta, &phases, &current, Rat::zero());
    let waves = waves(&enclosures, phases.grain());
    let targets = vec![0, 1];
    let trees = phases.tree_faces(&theta, &address, &targets).unwrap();
    let combined = phases.combine(&waves, &trees).unwrap();
    let scored = score(
        theta.population(phases.ring()).unwrap(),
        phases.ring(),
        &combined,
        &trees,
        &targets,
    )
    .unwrap();
    for j in 0..targets.len() {
        let point = phases
            .conditional_read(&theta, &address, &waves, &targets[..j])
            .unwrap();
        let enclosed = phases
            .conditional_enclosed_read(&theta, &address, &waves, &enclosures, &targets[..j])
            .unwrap();
        assert_eq!(point.combined, enclosed.combined);
        assert_eq!(point.combined_face, enclosed.combined_face);
        assert_eq!(point.classes, enclosed.classes);
        assert_eq!(point.leaders, enclosed.leaders);
        assert_eq!(point.work, enclosed.work);
        assert_eq!(enclosed.classes[targets[j]].step, scored.steps[j]);
        assert_eq!(enclosed.classes[targets[j]].model_code, scored.model[j]);
        assert!(
            enclosed
                .enclosure
                .as_ref()
                .unwrap()
                .logits
                .iter()
                .all(|interval| interval.lower == interval.upper)
        );
    }
}

#[test]
fn cell_boundaries_normalize_the_whole_family_and_keep_lifted_phase_intervals() {
    let box_read = ConditionalReceivingEnclosure::of_logits(
        vec![
            ExactInterval::new(integer(-1), integer(1)).unwrap(),
            ExactInterval::new(integer(-5), integer(7)).unwrap(),
            ExactInterval::new(integer(-1), integer(1)).unwrap(),
            ExactInterval::point(integer(6)),
        ],
        1,
    )
    .unwrap();
    assert_eq!(
        box_read.masses,
        vec![ExactInterval::new(rat(1, 5), rat(4, 5)).unwrap(); 2]
    );
    assert_eq!(
        box_read.phases,
        vec![
            ExactInterval::new(rat(-5, 2), rat(7, 2)).unwrap(),
            ExactInterval::point(integer(3)),
        ]
    );
    // These exact points include both boundary cells and both opposite leaders.
    for first in [-1, 0, 1] {
        for second in [-1, 0, 1] {
            let face = Face::of_read(
                &ReceivingRead::of_logits(
                    vec![integer(first), Rat::zero(), integer(second), Rat::zero()],
                    1,
                ),
                1,
            )
            .unwrap();
            for class in 0..2 {
                let mass = face_enclosure(&face, class).unwrap();
                assert!(box_read.masses[class].lower <= mass.lower);
                assert!(mass.upper <= box_read.masses[class].upper);
            }
        }
    }
    let (field, theta, phases, current, address) = fixture(false);
    let enclosures = enclosures(&field, &theta, &phases, &current, rat(1, 16));
    let read = phases
        .conditional_enclosed_read(
            &theta,
            &address,
            &waves(&enclosures, phases.grain()),
            &enclosures,
            &[],
        )
        .unwrap();
    assert_eq!(read.leaders, vec![0, 1, 2, 3]);
    let family = read.enclosure.unwrap();
    assert!(
        family
            .cells
            .iter()
            .all(|(lo, hi)| (&lo.carry, lo.phase) < (&hi.carry, hi.phase))
    );
    assert_eq!(
        family.phases,
        vec![ExactInterval::new(rat(-1, 32), rat(1, 32)).unwrap(); 4]
    );
}

#[test]
fn interval_prefix_updates_use_existing_population_without_sibling_or_material_writes() {
    let (field, theta, phases, current, address) = fixture(true);
    let enclosures = enclosures(&field, &theta, &phases, &current, rat(1, 16));
    let waves = waves(&enclosures, phases.grain());
    let before = (
        theta.clone(),
        address.clone(),
        waves.clone(),
        enclosures.clone(),
    );
    let first = phases
        .conditional_enclosed_read(&theta, &address, &waves, &enclosures, &[])
        .unwrap();
    let zero = phases
        .conditional_enclosed_read(&theta, &address, &waves, &enclosures, &[0])
        .unwrap();
    let one = phases
        .conditional_enclosed_read(&theta, &address, &waves, &enclosures, &[1])
        .unwrap();
    assert_ne!(zero.tree.probabilities, one.tree.probabilities);
    assert_eq!(
        zero,
        phases
            .conditional_enclosed_read(&theta, &address, &waves, &enclosures, &[0])
            .unwrap()
    );
    let mut population = theta.population(phases.ring()).unwrap().clone();
    population.receive(&first.classes[0].step.faces()).unwrap();
    for class in &zero.classes {
        assert_eq!(
            class.model,
            population.face_of(&class.step.faces()).unwrap()
        );
        assert_eq!(
            class.model_code,
            population.code_of(&class.step.faces()).unwrap()
        );
    }
    assert_eq!(zero.work.population_receives, 1);
    assert_eq!((theta, address, waves, enclosures), before);
}

#[test]
fn actual_frame_norm_and_uncertain_feature_cross_term_are_not_dropped() {
    let (field, theta, phases, current, _) = fixture(false);
    let width = field.ring(phases.ring()).width();
    let mut lift = current.lift().to_vec();
    lift[phases.ring()] += 1;
    let current = Current::at(&field, lift).unwrap();
    let release = ReceivingMapRelease::at(phases.ring(), 0, Rat::one()).unwrap();
    let zero = vec![Rat::zero(); width];
    let mut radius = zero.clone();
    radius[0] = Rat::one();
    let uncertain = phases
        .enclose_map_release_with_radius(&field, &theta, &current, &zero, &radius, &release)
        .unwrap();
    assert_eq!(
        uncertain.feature_radius(),
        field
            .ring(phases.ring())
            .rotate(&radius, &current.lift()[phases.ring()])
    );
    assert_eq!(uncertain.feature_norm(), &Rat::zero());
    assert_eq!(uncertain.release_radius(), &Rat::zero());
    // W+r=0 and x0=0; E=1, dx=1 attains +1 only through B*a.
    assert_eq!(
        uncertain.reference(),
        vec![ExactInterval::new(integer(-1), integer(1)).unwrap(); 8]
    );
    let anchor = vec![integer(1), integer(-2), integer(3), integer(-4)];
    let exact = phases
        .enclose_map_release(&field, &theta, &current, &anchor, &release)
        .unwrap();
    assert_eq!(
        exact.feature(),
        field
            .ring(phases.ring())
            .rotate(&anchor, &current.lift()[phases.ring()])
    );
    assert_eq!(exact.feature_norm(), &integer(10));
    assert_eq!(exact.release_radius(), &integer(10));
    assert_eq!(exact.current(), &current);
    // No use of the Gram/chart lattice or a borrowed norm hides this larger read.
    assert_eq!(
        exact.reference(),
        vec![ExactInterval::new(integer(-10), integer(10)).unwrap(); 8]
    );
}

#[test]
fn cold_material_reconstructs_enclosures_and_stale_or_malformed_reads_refuse() {
    let (field, theta, phases, current, address) = fixture(true);
    let theta = map_update(&theta, &phases);
    let enclosures = enclosures(&field, &theta, &phases, &current, rat(3, 64));
    let waves = waves(&enclosures, phases.grain());
    let state = theta.continuing_state(field.sources()[0]).unwrap();
    let text = state.to_text();
    let restored = Constitution::initial(&field, theta.budget())
        .unwrap()
        .continued(&ContinuingState::from_text(&text).unwrap())
        .unwrap();
    let rebuilt = self::enclosures(&field, &restored, &phases, &current, rat(3, 64));
    assert_eq!(enclosures, rebuilt);
    let warm = phases
        .conditional_enclosed_read(&theta, &address, &waves, &enclosures, &[0])
        .unwrap();
    let cold = phases
        .conditional_enclosed_read(&restored, &address, &waves, &rebuilt, &[0])
        .unwrap();
    assert_eq!(warm, cold);
    // The read is reconstructed, not serialized as a past occurrence. Native's
    // release-state serializer separately owes restoration of the supplied B.
    let before = (theta.clone(), waves.clone(), enclosures.clone());
    let width = field.ring(phases.ring()).width();
    let anchor = vec![Rat::one(); width];
    let clock = theta.clock(Locus::ReceivingMap(phases.ring()));
    let stale = ReceivingMapRelease::at(phases.ring(), clock + 1, Rat::one()).unwrap();
    assert!(
        phases
            .enclose_map_release(&field, &theta, &current, &anchor, &stale)
            .is_err()
    );
    let foreign = ReceivingMapRelease::at(0, 0, Rat::one()).unwrap();
    assert!(
        phases
            .enclose_map_release(&field, &theta, &current, &anchor, &foreign)
            .is_err()
    );
    assert!(ReceivingMapRelease::at(phases.ring(), 0, integer(-1)).is_err());
    let valid = ReceivingMapRelease::at(phases.ring(), clock, Rat::one()).unwrap();
    assert!(
        phases
            .enclose_map_release_with_radius(
                &field,
                &theta,
                &current,
                &anchor,
                &[Rat::zero()],
                &valid
            )
            .is_err()
    );
    let mut wrong = waves.clone();
    wrong.logits[0][1] += Rat::one();
    assert!(
        phases
            .conditional_enclosed_read(&theta, &address, &wrong, &enclosures, &[])
            .is_err()
    );
    let mut stale = enclosures.clone();
    stale[0].commit += 1;
    assert!(
        phases
            .conditional_enclosed_read(&theta, &address, &waves, &stale, &[])
            .is_err()
    );
    assert!(
        phases
            .conditional_enclosed_read(&theta, &address, &waves, &enclosures[..1], &[])
            .is_err()
    );
    assert_eq!((theta, waves, enclosures), before);
}
