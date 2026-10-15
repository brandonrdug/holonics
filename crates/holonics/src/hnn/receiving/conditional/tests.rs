use super::*;
use crate::hnn::constitution::{Constitution, LandmarkStep};
use crate::hnn::port::Deposit;
use crate::ratio::{integer, rat};

fn fixture(trained: bool) -> (Constitution, ReceivingPhases, ActiveAddress, Faces) {
    let field = crate::hnn::tests::learning::chain();
    let mut theta = Constitution::initial(&field, 1 << 32).unwrap();
    let current = Current::at_rest(&field);
    let phases = ReceivingPhases::declare(&field, &theta, &current, &field.receivers()[0]).unwrap();
    let address = ActiveAddress::of_field(&field, &current, &theta).unwrap();
    let ring = phases.ring();
    if trained {
        for _ in 0..16 {
            let landmarks = vec![
                LandmarkStep {
                    ring,
                    address: vec![Letter::Cell(0), Letter::Boundary],
                    class: 1,
                },
                LandmarkStep {
                    ring,
                    address: vec![Letter::Cell(1), Letter::Boundary],
                    class: 0,
                },
            ];
            // Numerical evidence for the declared two-family law, not authored
            // labels/covectors standing in for a public producing Word.
            let deposit = Deposit::new(&theta, Vec::new(), Vec::new(), Vec::new())
                .with_landmarks(landmarks)
                .with_receiving(vec![ReceivingStep {
                    ring,
                    tree: rat(3, 4),
                    combined: ExactInterval::point(rat(1, 4)),
                }]);
            theta = theta.deposited(&deposit).unwrap().0;
        }
    }
    let reads = (0..phases.aperture())
        .map(|j| {
            ReceivingRead::of_logits(
                (0..2 * field.alphabet())
                    .map(|i| {
                        if i % 2 == 0 {
                            rat((i / 2) as i64, 8)
                        } else {
                            rat(1, (j + 3) as i64)
                        }
                    })
                    .collect(),
                phases.grain(),
            )
        })
        .collect::<Vec<_>>();
    let waves = Faces::of_reads(&reads, phases.grain()).unwrap();
    (theta, phases, address, waves)
}

#[test]
fn conditional_prefix_is_exactly_the_same_score_step_with_phase_and_local_population() {
    let (theta, phases, address, waves) = fixture(true);
    let before = (theta.clone(), address.clone(), waves.clone());
    let targets = vec![0, 1];
    assert_eq!(targets.len(), phases.aperture());
    let trees = phases.tree_faces(&theta, &address, &targets).unwrap();
    let combined = phases.combine(&waves, &trees).unwrap();
    let population = theta.population(phases.ring()).unwrap();
    assert!(population.weight(TREE).unwrap().lower > rat(1, 2));
    let scored = score(population, phases.ring(), &combined, &trees, &targets).unwrap();
    for j in 0..targets.len() {
        let read = phases
            .conditional_read(&theta, &address, &waves, &targets[..j])
            .unwrap();
        assert_eq!(read.station, j);
        assert_eq!(read.tree, trees[j]);
        assert_eq!(read.combined_face, combined.faces[j]);
        assert_eq!(read.combined.phases, waves.faces[j].phases());
        assert_eq!(read.classes[targets[j]].model_code, scored.model[j]);
        assert_eq!(read.classes[targets[j]].tree_code, scored.tree[j]);
        assert_eq!(read.classes[targets[j]].step, scored.steps[j]);
        assert_eq!(read.work.population_receives, j);
        assert_eq!(read.work.class_reads, j + trees[j].probabilities.len());
    }
    assert_eq!((theta, address, waves), before);
}

#[test]
fn output_prefixes_change_the_tree_without_sibling_or_future_leakage() {
    let (theta, phases, address, waves) = fixture(true);
    let zero = phases
        .conditional_read(&theta, &address, &waves, &[0])
        .unwrap();
    let one = phases
        .conditional_read(&theta, &address, &waves, &[1])
        .unwrap();
    assert_ne!(zero.tree.probabilities, one.tree.probabilities);
    assert_eq!(
        zero,
        phases
            .conditional_read(&theta, &address, &waves, &[0])
            .unwrap()
    );
    // Each full target's current/suffix class is absent from the same read.
    for target in [vec![0, 0], vec![0, 1], vec![0, 2], vec![0, 3]] {
        let trees = phases.tree_faces(&theta, &address, &target).unwrap();
        assert_eq!(trees[1], zero.tree);
    }
}

#[test]
fn retained_population_can_reverse_the_blind_combined_preference() {
    let mut population = receiving_population();
    for _ in 0..4 {
        population
            .receive(&[
                ExactInterval::point(rat(3, 4)),
                ExactInterval::point(rat(1, 4)),
            ])
            .unwrap();
    }
    let tree = LandmarkFace {
        grain: 1,
        probabilities: vec![rat(3, 4), rat(1, 4)],
        exponents: vec![(-1).into(), (-2).into()],
    };
    let combined = ReceivingRead::combined(
        vec![integer(0), integer(0), integer(4), integer(0)],
        &tree,
        1,
    )
    .unwrap();
    let face = Face::of_read(&combined, 1).unwrap();
    assert_eq!(crate::hnn::prediction::cell_leaders(face.cells()), vec![1]);
    let reads = (0..2)
        .map(|class| conditional_class(&population, 0, &face, &tree, class).unwrap())
        .collect::<Vec<_>>();
    assert!(reads[0].model.lower > reads[1].model.upper);
    assert_eq!(possible_leaders(&reads).unwrap(), vec![0]);
}

#[test]
fn equal_and_overlapping_mass_enclosures_keep_their_whole_possible_fibre() {
    let (theta, phases, address, _) = fixture(false);
    let waves = Faces::of_reads(
        &(0..phases.aperture())
            .map(|_| ReceivingRead::of_logits(vec![Rat::zero(); 8], phases.grain()))
            .collect::<Vec<_>>(),
        phases.grain(),
    )
    .unwrap();
    let read = phases
        .conditional_read(&theta, &address, &waves, &[])
        .unwrap();
    assert_eq!(read.leaders, vec![0, 1, 2, 3]);
    let mut overlap = read.classes[..3].to_vec();
    overlap[0].model = ExactInterval::new(rat(3, 10), rat(1, 2)).unwrap();
    overlap[1].model = ExactInterval::new(rat(3, 10), rat(1, 2)).unwrap();
    overlap[2].model = ExactInterval::new(Rat::zero(), rat(1, 10)).unwrap();
    let original = overlap.clone();
    assert_eq!(possible_leaders(&overlap).unwrap(), vec![0, 1]);
    assert_eq!(overlap, original); // no renormalization of outward boxes
}

#[test]
fn conditional_shape_and_prefix_refusals_write_no_context_or_material() {
    let (theta, phases, address, waves) = fixture(true);
    let before = (theta.clone(), address.clone(), waves.clone());
    assert!(
        phases
            .conditional_read(&theta, &address, &waves, &vec![0; phases.aperture()])
            .is_err()
    );
    assert!(
        phases
            .conditional_read(&theta, &address, &waves, &[99])
            .is_err()
    );
    let mut wrong = waves.clone();
    wrong.logits.pop();
    assert!(
        phases
            .conditional_read(&theta, &address, &wrong, &[])
            .is_err()
    );
    let mut unused = waves.clone();
    unused.logits.last_mut().unwrap().pop();
    assert!(
        phases
            .conditional_read(&theta, &address, &unused, &[])
            .is_err()
    );
    let mut foreign_phase = waves.clone();
    let mut changed = foreign_phase.logits.last().unwrap().clone();
    changed[1] += rat(1, 7);
    *foreign_phase.faces.last_mut().unwrap() = Face::of_read(
        &ReceivingRead::of_logits(changed, phases.grain()),
        phases.grain(),
    )
    .unwrap();
    assert!(
        phases
            .conditional_read(&theta, &address, &foreign_phase, &[])
            .is_err()
    );
    let other = ActiveAddress::boundary(address.depth() + 1);
    assert!(
        phases
            .conditional_read(&theta, &other, &waves, &[])
            .is_err()
    );
    assert_eq!((theta, address, waves), before);
}
