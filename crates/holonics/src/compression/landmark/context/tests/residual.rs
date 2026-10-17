//! Residual founding: a finer level is founded only by a contradicted coarser reading.
use super::super::{
    BaseMeasure, ObservationRole, Topology, TreeFounding, Widths, observed_branches,
    residual_bound, widths_admit,
};
use super::*;
use std::collections::BTreeMap;

fn residual_declaration(alphabet: usize, population: u64) -> LandmarkDeclaration {
    LandmarkDeclaration {
        founding: TreeFounding::Residual,
        population,
        ..declaration(alphabet, 1)
    }
}

fn word(value: usize, length: usize) -> Vec<Letter> {
    (0..length)
        .map(|at| Letter::Cell((value >> (length - 1 - at)) & 1))
        .collect()
}

fn champernowne_passage(length: usize) -> Vec<usize> {
    let mut digits = Vec::new();
    let mut value = 1usize;
    while digits.len() < length {
        let bits = usize::BITS - value.leading_zeros();
        for bit in (0..bits).rev() {
            digits.push((value >> bit) & 1);
        }
        value += 1;
    }
    let mut cells = Vec::with_capacity(length);
    for (t, &digit) in digits[..length].iter().enumerate() {
        let one = t.checked_sub(1).map_or(0, |at| cells[at]);
        let three = t.checked_sub(3).map_or(0, |at| cells[at]);
        cells.push((one + 2 * three + digit) % 4);
    }
    cells
}

#[test]
fn a_one_sided_node_founds_nothing() {
    let declared = residual_declaration(2, 64);
    let mut tree = Landmarks::new(declared.clone()).unwrap();
    let mut ideal = IdealLandmarks::new(declared.clone(), None).unwrap();
    let mut first = IdealLandmarks::new(declared.at_depth(4), None).unwrap();
    let (mut residual_code, mut first_code) = (Rat::one(), Rat::one());
    for value in 0..64 {
        let here = word(value, 6);
        tree.receive(&here, 0).unwrap();
        residual_code *= ideal.receive(&here, 0).unwrap();
        first_code *= first.receive(&here[..4], 0).unwrap();
        assert_eq!(tree.nodes(), 1);
        assert_eq!(tree.need(), 1);
        assert_eq!(tree.deepest(), vec![0]);
    }
    assert!(
        residual_code >= first_code,
        "one-sided stopping dominates every finer tree exactly"
    );
}

#[test]
fn a_contradiction_founds_one_child_with_its_count() {
    let mut tree = Landmarks::new(residual_declaration(2, 64)).unwrap();
    let here = word(0, 4);
    tree.receive(&here, 0).unwrap();
    assert_eq!(tree.need(), 1);
    let touched = tree.touched(&here, 1).unwrap().0;
    tree.receive(&here, 1).unwrap();
    assert_eq!(tree.nodes(), 2);
    assert_eq!(tree.need(), 2);
    let root = tree.nodes.arena.roots[1].unwrap();
    let child = tree.nodes.arena.child(root, 1).unwrap();
    assert_eq!(tree.nodes.arena.halves(child), [1, 1 + tree.law.unit]);
    assert_eq!(tree.nodes.arena.bottom(child), 1);
    assert_eq!(tree.nodes.charts[child as usize], tree.law.founding[1]);
    assert!(
        touched.contains(&child),
        "touched includes the child this deposit founds"
    );
}

fn plant(tree: &mut Landmarks, order: usize) {
    for _ in 0..5 {
        for value in 0..1usize << (order + 1) {
            let here = word(value, order + 1);
            tree.receive(&here, here[order - 1].cell().unwrap())
                .unwrap();
        }
    }
}

#[test]
fn a_planted_order_three_source_is_located_at_depth_three() {
    let mut tree = Landmarks::new(residual_declaration(2, 128)).unwrap();
    plant(&mut tree, 3);
    assert_eq!(tree.deepest(), vec![3]);
    assert_eq!(tree.need(), 4);
    assert!(
        tree.nodes
            .arena
            .depths
            .iter()
            .all(|word| word & !super::super::BRANCH_BIT < 4)
    );
}

#[test]
fn residual_faces_are_normalized() {
    let cells = champernowne_passage(2048);
    let mut tree = Landmarks::new(residual_declaration(4, cells.len() as u64)).unwrap();
    for (t, &class) in cells.iter().enumerate() {
        let here = address(&cells, t, tree.need());
        let face = tree.face(&here, 16).unwrap();
        assert_eq!(
            face.probabilities.iter().cloned().sum::<Rat>(),
            Rat::one(),
            "cell {t}"
        );
        assert!(face.probabilities.iter().all(|mass| *mass > Rat::zero()));
        tree.receive(&here, class).unwrap();
    }
}

/// Independent ℚ reference: words to counts and β, with no arena, labels or compacted chain.
#[derive(Clone)]
struct WordNode {
    halves: [u32; 2],
    beta: Rat,
}
struct WordReference {
    nodes: BTreeMap<(usize, Vec<u32>), WordNode>,
    bound: usize,
    unit: u32,
    prior: StopPrior,
}
impl WordReference {
    fn new(declared: &LandmarkDeclaration) -> Self {
        Self {
            nodes: BTreeMap::new(),
            bound: declared.depth().unwrap(),
            unit: 1 << declared.mass,
            prior: declared.prior.clone(),
        }
    }
    fn opening(&self, depth: usize) -> WordNode {
        WordNode {
            halves: [1, 1],
            beta: Rat::from_integer(BigInt::from(self.prior.founding(depth))),
        }
    }
    fn receive_digit(&mut self, dyadic: usize, symbol: usize, letters: &[u32]) -> Rat {
        let mut context = Vec::new();
        let mut path = Vec::new();
        while self.nodes.contains_key(&(dyadic, context.clone())) {
            path.push(context.clone());
            if context.len() == self.bound || context.len() == letters.len() {
                break;
            }
            context.push(letters[context.len()]);
        }
        if path.is_empty() {
            let mut node = self.opening(0);
            node.halves[symbol] += self.unit;
            self.nodes.insert((dyadic, Vec::new()), node);
            return rat(1, 2);
        }
        let own = |node: &WordNode| {
            Rat::new(
                BigInt::from(node.halves[symbol]),
                BigInt::from(u64::from(node.halves[0]) + u64::from(node.halves[1])),
            )
        };
        let mut faces = vec![Rat::zero(); path.len()];
        let last = path.len() - 1;
        faces[last] = own(&self.nodes[&(dyadic, path[last].clone())]);
        for depth in (0..last).rev() {
            let node = &self.nodes[&(dyadic, path[depth].clone())];
            faces[depth] = (&node.beta * own(node) + &faces[depth + 1]) / (Rat::one() + &node.beta);
        }
        for depth in 0..last {
            let node = self.nodes.get_mut(&(dyadic, path[depth].clone())).unwrap();
            node.beta = &node.beta * own(node) / &faces[depth + 1];
        }
        let stopped = path.last().unwrap();
        let node = &self.nodes[&(dyadic, stopped.clone())];
        if node.halves[1 - symbol] > 1
            && stopped.len() < letters.len()
            && stopped.len() < self.bound
        {
            let mut child = stopped.clone();
            child.push(letters[stopped.len()]);
            let mut opening = self.opening(child.len());
            opening.halves[symbol] += self.unit;
            assert!(self.nodes.insert((dyadic, child), opening).is_none());
        }
        for context in path {
            self.nodes.get_mut(&(dyadic, context)).unwrap().halves[symbol] += self.unit;
        }
        faces[0].clone()
    }
    fn receive(&mut self, declared: &LandmarkDeclaration, address: &[Letter], class: usize) -> Rat {
        let letters = address
            .iter()
            .map(|letter| letter.code() as u32)
            .collect::<Vec<_>>();
        declared
            .emitted(class)
            .into_iter()
            .map(|(dyadic, symbol)| self.receive_digit(dyadic, symbol, &letters))
            .product()
    }
}

#[test]
fn residual_executed_tree_matches_the_ideal() {
    let cells = champernowne_passage(2048);
    let declared = residual_declaration(4, cells.len() as u64);
    let mut tree = Landmarks::new(declared.clone()).unwrap();
    let mut ideal = IdealLandmarks::new(declared.clone(), None).unwrap();
    let mut independent = WordReference::new(&declared);
    for (t, &class) in cells.iter().enumerate() {
        let here = address(&cells, t, tree.need());
        let reading = tree.receive(&here, class).unwrap();
        let exact = ideal.receive(&here, class).unwrap();
        let reference = independent.receive(&declared, &here, class);
        assert_eq!(exact, reference, "independent word reference, cell {t}");
        assert!(
            within(&reading.executed, &exact, &reading.residual),
            "cell {t}"
        );
    }
}

#[test]
fn first_arrival_is_unchanged() {
    let tree = Landmarks::new(declaration(2, 4)).unwrap();
    let mut text = String::new();
    tree.standing().write(&mut text);
    // Exact empty-standing bytes of base59bb072, unchanged by the founding declaration's codec.
    assert_eq!(text, "tree 2 0 0 0 0 0 0 0\n- -\n\n");
    assert_eq!(tree.declaration().founding.word(), 4);
    use crate::hnn::field::{
        Field, FieldDeclaration, RECEIVING_LAW, RECEIVING_LAW_LETTERED,
        RECEIVING_LAW_LETTERED_RESIDUAL, RECEIVING_LAW_RESIDUAL, natural, rational,
    };
    use crate::hnn::receiving::{Feature, FeatureFamily};
    for (lettered, expected) in [
        (
            false,
            include_str!("fixtures/base-59bb072-field-depth-zero.txt"),
        ),
        (
            true,
            include_str!("fixtures/base-59bb072-field-lettered-depth-zero.txt"),
        ),
    ] {
        let field_of = |founding| {
            let mut declared = FieldDeclaration::campaign_one(65536);
            declared.receivers[0].founding = founding;
            let field = Field::declare(declared).unwrap();
            if lettered {
                let period = field.ring(0).period();
                field
                    .with_letter_family(
                        FeatureFamily::new(vec![Feature::Phase {
                            ring: 0,
                            grain: period,
                        }])
                        .unwrap(),
                    )
                    .unwrap()
            } else {
                field
            }
        };
        let first = field_of(TreeFounding::FirstArrival { depth: 0 });
        let residual = field_of(TreeFounding::Residual);
        let code = first.describe(1 << 40, 64);
        let text = code
            .iter()
            .map(|bit| if *bit { '1' } else { '0' })
            .collect::<String>();
        assert_eq!(
            text.as_bytes(),
            expected.as_bytes(),
            "base root-only declaration, lettered={lettered}"
        );
        let mut suffix = Vec::new();
        if lettered {
            for value in [1, 3, 0, 0, first.ring(0).period()] {
                natural(&mut suffix, value);
            }
        }
        rational(&mut suffix, &rat(1, 2));
        for value in [2, 1 << 40, 64] {
            natural(&mut suffix, value);
        }
        assert!(code.ends_with(&suffix));
        let (old, new) = if lettered {
            (RECEIVING_LAW_LETTERED, RECEIVING_LAW_LETTERED_RESIDUAL)
        } else {
            (RECEIVING_LAW, RECEIVING_LAW_RESIDUAL)
        };
        assert_eq!((old, new), if lettered { (4, 6) } else { (3, 5) });
        let mut old_word = Vec::new();
        natural(&mut old_word, old);
        let at = code.len() - suffix.len() - old_word.len();
        assert_eq!(&code[at..at + old_word.len()], old_word);
        let mut changed = code[..at].to_vec();
        natural(&mut changed, new);
        changed.extend(suffix);
        assert_eq!(
            residual.describe(1 << 40, 64),
            changed,
            "only the receiving-law code changes"
        );
    }

    // The existing nonempty observed-standing fixture, from exact base59bb072 in an
    // isolated target. Freeze the complete node/label/child/chart text in both roles.
    let cells = (0..24u64)
        .map(|t| ((t * 7 + t / 3) % 5) as usize)
        .collect::<Vec<_>>();
    for (role, expected) in [
        (
            ObservationRole::Route,
            include_str!("fixtures/base-59bb072-route-standing.txt"),
        ),
        (
            ObservationRole::Refine,
            include_str!("fixtures/base-59bb072-refine-standing.txt"),
        ),
    ] {
        let mut tree = Landmarks::new_observed(declaration(5, 2), 3, role).unwrap();
        for (t, &class) in cells.iter().enumerate() {
            let here = ObservedAddress::new(section_path(t), address(&cells, t, 2));
            tree.receive_observed(&here, class).unwrap();
        }
        let mut actual = String::new();
        tree.standing().write(&mut actual);
        assert_eq!(
            actual.as_bytes(),
            expected.as_bytes(),
            "nonempty base fixture {role:?}"
        );
    }
}

#[test]
fn residual_standing_round_trips() {
    let cells = champernowne_passage(256);
    let declared = residual_declaration(4, 512);
    let mut tree = Landmarks::new(declared.clone()).unwrap();
    for (t, &class) in cells[..128].iter().enumerate() {
        let here = address(&cells, t, tree.need());
        tree.receive(&here, class).unwrap();
    }
    let mut text = String::new();
    tree.standing().write(&mut text);
    assert!(text.starts_with("tree-residual "));
    let saved = TreeStanding::read(&mut text.lines()).unwrap();
    let mut restored = Landmarks::new(declared.clone())
        .unwrap()
        .with_standing(&saved)
        .unwrap();
    assert_eq!(restored, tree);
    for t in 128..228 {
        let here = address(&cells, t, tree.need());
        assert_eq!(
            tree.receive(&here, cells[t]).unwrap(),
            restored.receive(&here, cells[t]).unwrap()
        );
        assert_eq!(tree, restored);
    }
    let first = Landmarks::new(declared.at_depth(4)).unwrap();
    assert!(matches!(
        first.with_standing(&saved),
        Err(ContextError::Founding { .. })
    ));
    assert!(matches!(
        tree.with_standing(&first.standing()),
        Err(ContextError::Founding { .. })
    ));
}

fn listener_declaration(population: u64) -> LandmarkDeclaration {
    LandmarkDeclaration {
        grain: 32,
        mass: 3,
        base: BaseMeasure::Root,
        ..residual_declaration(32, population)
    }
}

#[test]
fn the_bound_stops_and_is_counted() {
    let (mut lo, mut hi) = (1u64, 1 << 24);
    while lo < hi {
        let mid = lo + (hi - lo).div_ceil(2);
        if residual_bound(&listener_declaration(mid), 0, ObservationRole::Route)
            .is_ok_and(|depth| depth >= 2)
        {
            lo = mid;
        } else {
            hi = mid - 1;
        }
    }
    let declared = listener_declaration(lo);
    // The listener's lattice locates the limiting population; the planted source stays binary.
    // Keep that declaration's alphabet so its bound is exactly the one just bisected.
    for cut_to_need in [false, true] {
        let mut tree = Landmarks::new(declared.clone()).unwrap();
        let bound = tree.bound();
        assert_eq!(bound, 2);
        let order = bound + 2;
        for _ in 0..5 {
            for value in 0..1usize << (order + 1) {
                let mut here = word(value, order + 1);
                let class = here[order - 1].cell().unwrap();
                if cut_to_need {
                    here.truncate(tree.need());
                }
                tree.face(&here, 16).unwrap();
                tree.receive(&here, class).unwrap();
            }
        }
        assert_eq!(tree.deepest(), vec![bound]);
        assert!(tree.bounded() > 0, "cut_to_need={cut_to_need}");
        assert!(
            tree.nodes
                .arena
                .depths
                .iter()
                .all(|word| (word & !super::super::BRANCH_BIT) as usize <= bound)
        );
    }
}

#[test]
fn residual_window_equals_sequential_deposits() {
    let mut tree = Landmarks::new(residual_declaration(2, 64)).unwrap();
    tree.receive(&word(0, 4), 0).unwrap();
    tree.receive(&word(0, 4), 1).unwrap();
    let addresses = vec![word(0, 4), word(1, 4), word(2, 4), word(3, 4)];
    let known = [1, 0, 1];
    let window = tree.window(&addresses, &known).unwrap();
    let mut sequential = tree.clone();
    for phase in 0..4 {
        assert_eq!(
            window.face(phase, 16).unwrap(),
            sequential.face(&addresses[phase], 16).unwrap()
        );
        if phase > 0 {
            let overlay = &window.standings[phase - 1];
            assert_eq!(overlay.len(), sequential.nodes());
            for node in 0..overlay.len() as u32 {
                assert_eq!(overlay.word(node), sequential.nodes.word(node));
                assert_eq!(overlay.halves(node), sequential.nodes.halves(node));
            }
        }
        if phase < known.len() {
            sequential.receive(&addresses[phase], known[phase]).unwrap();
        }
    }
}

#[test]
fn residual_refuses_refining_observations() {
    let declared = residual_declaration(4, 64);
    assert!(matches!(
        Landmarks::new_observed(declared, 3, ObservationRole::Refine),
        Err(ContextError::Founding { .. })
    ));
    use crate::hnn::field::{Field, FieldDeclaration};
    use crate::hnn::receiving::ObservationPartition;
    let mut field = FieldDeclaration::campaign_one(1 << 16);
    field.receivers[0].founding = TreeFounding::Residual;
    let ring = field.receivers[0].ring;
    let field = Field::declare(field.by_lattice_rule()).unwrap();
    assert!(matches!(
        field.with_receiving_context(ring, ObservationPartition::ReceivingSection),
        Err(crate::hnn::HnnError::Context(ContextError::Founding { .. }))
    ));
}

#[test]
#[ignore = "population-bound receipt, run explicitly with --nocapture"]
fn residual_bound_at_populations() {
    let mut previous = usize::MAX;
    let mut refused = false;
    for exponent in [16u32, 18, 20, 22, 23, 24] {
        match residual_bound(
            &listener_declaration(1 << exponent),
            0,
            ObservationRole::Route,
        ) {
            Ok(bound) => {
                assert!(!refused);
                assert!(bound <= previous);
                previous = bound;
                println!("population=2^{exponent} bound={bound}");
            }
            Err(_) => {
                refused = true;
                println!("population=2^{exponent} bound=refused");
            }
        }
    }
}

#[test]
fn residual_bound_descends_past_a_shallow_refusal() {
    let declared = LandmarkDeclaration {
        prior: StopPrior::global(35).unwrap(),
        ..listener_declaration(1 << 16)
    };
    let admit = |depth| {
        let first = declared.at_depth(depth);
        let branches = observed_branches(&first, 0, ObservationRole::Route)?;
        let widths = Widths::at_depth(&first, first.path_depth(), None);
        widths_admit(&first, &widths, &branches, 0, ObservationRole::Route)
    };
    assert!(admit(1).is_err());
    let bound = residual_bound(&declared, 0, ObservationRole::Route).unwrap();
    assert!(bound >= 16);
    assert!(admit(bound).is_ok());
    assert!(bound == declared.population as usize || admit(bound + 1).is_err());
    assert_eq!(Landmarks::new(declared.clone()).unwrap().bound(), bound);

    // The base checks only rungs at mixing depths: unused root-only rungs do not refuse.
    assert!(Landmarks::new(declared.at_depth(0)).is_ok());
    // Forced depth is another lower threshold, not part of the downward-closed carrier caps.
    let forced = LandmarkDeclaration {
        forced: 2,
        ..declared
    };
    assert!(residual_bound(&forced, 0, ObservationRole::Route).unwrap() >= 2);
    assert!(Landmarks::new(forced).is_ok());
}

#[test]
fn residual_short_forced_addresses_are_refused_without_mutation() {
    let declared = LandmarkDeclaration {
        forced: 1,
        ..residual_declaration(2, 64)
    };
    let mut tree = Landmarks::new(declared.clone()).unwrap();
    let mut ideal = IdealLandmarks::new(declared, None).unwrap();
    for founded in [false, true] {
        if founded {
            tree.receive(&word(0, 2), 0).unwrap();
            ideal.receive(&word(0, 2), 0).unwrap();
        }
        let before = tree.clone();
        let ideal_before = ideal.clone();
        assert!(matches!(
            tree.receive(&[], 0),
            Err(ContextError::Extent { .. })
        ));
        assert!(matches!(
            tree.face(&[], 16),
            Err(ContextError::Extent { .. })
        ));
        assert!(matches!(
            ideal.receive(&[], 0),
            Err(ContextError::Extent { .. })
        ));
        assert_eq!(tree, before);
        assert_eq!(ideal, ideal_before);
    }
}
