//! **The budget's answer at the normal law: confidence forgotten at retained addresses** (the
//! [forgetting record](../../../../../research/records/2026-10-11_A_BUDGET_NEVER_STOPS_DEPOSITION_IT_FORGETS_PRECISION_AND_CONFIDENCE_AT_RETAINED_ADDRESSES.md)).
//! Each test fixes an exact reading of `NormalLaw::confidence_forgotten`, `NormalLaw::probe` or
//! `Constitution::forgotten`: positivity on the actual Gram where an entrywise floor fails, the next
//! update a confidence change alters (Codex's scalar `γ/4` against `γ/3`), the diagonal probe that
//! does not bound the move at another address (Codex's counterexample), a forgotten address built
//! again from new evidence, and a forgetting that moves no present reading and remounts whole. None
//! claims retention, a modal re-representation or a receiving tolerance: the forgetting is a
//! declared, adaptive change of future learning.

use std::collections::BTreeSet;

use num_traits::{One, Signed, Zero};

use super::learning::{OPEN_BUDGET, chain_of};
use super::support::Draw;
use crate::hnn::constitution::{
    BudgetedCarry, Carrier, ChartRule, Constitution, ContinuingState, Forgotten, Lattice, Locus,
    NormalLaw, Sample,
};
use crate::hnn::field::{ConstitutionRead, Current, Field};
use crate::hnn::port::{Deposit, ExecutionPort};
use crate::hnn::reference::{Cut, Reference};
use crate::hnn::tests::support::encoded;
use crate::hnn::HnnError;
use crate::ratio::linear::ExactRatMatrix;
use crate::ratio::linear::inertia::{SymmetricForm, inertia};
use crate::ratio::{Rat, integer, rat};

/// The laws' declared lattice `2^(−4)ℤ` and grain `L_R = 1`.
fn rule() -> (ChartRule, Lattice) {
    let lattice = Lattice::new(4);
    (ChartRule::new(lattice, 1), lattice)
}

fn sample(weight: i64, feature: &[i64], covector: &[Rat]) -> Sample {
    Sample {
        weight: integer(weight),
        feature: feature.iter().map(|&x| integer(x)).collect(),
        covector: covector.to_vec(),
        masses: None,
    }
}

/// The law's prox step at `η = 1` through its budgeted carry at the deposit clock `clock`.
fn deposited(law: &NormalLaw, samples: &[Sample], clock: u64) -> NormalLaw {
    let (rule, lattice) = rule();
    let mut at = BudgetedCarry::new(lattice, clock);
    law.deposited(samples, &Rat::one(), &rule, &mut at).unwrap().0
}

fn rows(values: &[&[i64]]) -> Vec<Vec<Rat>> {
    values
        .iter()
        .map(|row| row.iter().map(|&x| integer(x)).collect())
        .collect()
}

/// `(positive, zero, negative)`, exact.
fn signature(form: Vec<Vec<Rat>>) -> (usize, usize, usize) {
    let found = inertia(&SymmetricForm::from_rows(form).unwrap());
    (found.positive, found.zero, found.negative)
}

/// Codex's falsifier of an entrywise floor: `H₀ = I` and the excess `ffᵀ`, `f = (1, −1)`. Half the
/// excess floored entrywise is `[[0, −1], [−1, 0]]`, so `H₀ + ⌊(H − H₀)/2⌋ = [[1, −1], [−1, 1]]` is
/// singular (inertia `(1, 1, 0)`). Forgetting the confidence at address 1 keeps the principal block
/// of the actual Gram beside the prior, `[[2, 0], [0, 1]]`, certified positive (inertia `(2, 0, 0)`),
/// releases the three entries it held exactly, and leaves `W`; forgetting both returns `I` with the
/// exact chart `δ = 0`.
#[test]
fn forgetting_confidence_keeps_positivity_where_an_entrywise_floor_fails() {
    let founded = NormalLaw::with_prior(ExactRatMatrix::zero(1, 2).unwrap());
    let law = deposited(&founded, &[sample(1, &[1, -1], &[Rat::zero()])], 1);
    let gram = law.gram().to_rows();
    assert_eq!(gram, rows(&[&[2, -1], &[-1, 2]]));
    let floored: Vec<Vec<Rat>> = (0..2)
        .map(|i| {
            (0..2)
                .map(|j| {
                    let prior = if i == j { Rat::one() } else { Rat::zero() };
                    &prior + ((&gram[i][j] - &prior) / integer(2)).floor()
                })
                .collect()
        })
        .collect();
    assert_eq!(floored, rows(&[&[1, -1], &[-1, 1]]));
    assert_eq!(signature(floored), (1, 1, 0));
    let (rule, _) = rule();
    let (kept, closed, released) = law
        .confidence_forgotten(&BTreeSet::from([1]), &rule)
        .unwrap()
        .unwrap();
    assert_eq!(closed, BTreeSet::from([1]));
    assert_eq!(kept.gram().to_rows(), rows(&[&[2, 0], &[0, 1]]));
    assert_eq!(signature(kept.gram().to_rows()), (2, 0, 0));
    assert_eq!(
        released,
        vec![
            (Carrier::Gram, 1, integer(-1)),
            (Carrier::Gram, 2, integer(-1)),
            (Carrier::Gram, 3, integer(1)),
        ]
    );
    assert_eq!(kept.map(), law.map());
    let (prior, ..) = law
        .confidence_forgotten(&BTreeSet::from([0, 1]), &rule)
        .unwrap()
        .unwrap();
    assert_eq!(prior.gram().to_rows(), rows(&[&[1, 0], &[0, 1]]));
    assert_eq!(prior.chart().certificate(), &Rat::zero());
}

/// Codex's scalar witness that confidence is future state: prior `1`, `W = 0`, and `H = 3` against
/// `H = 2` read every present input alike, yet one arrival `w = f = g = 1` steps by the chart of
/// `H + 1`: `1/4` exactly at `H = 3`, and within the chart's certificate `δ ≤ δ_ℓ` of `1/3` at
/// `H = 2`, a difference of `1/12` up to that certificate. Forgetting the confidence of `H = 3` is
/// reported by its probe: `1/4` before, `1/2` after (the chart of `1 + 1`).
#[test]
fn a_confidence_change_is_reported_by_its_next_step() {
    let founded = || NormalLaw::with_prior(ExactRatMatrix::zero(1, 1).unwrap());
    let at = |weight: i64| deposited(&founded(), &[sample(weight, &[1], &[Rat::zero()])], 1);
    let (three, two) = (at(2), at(1));
    assert_eq!(three.gram().to_rows(), rows(&[&[3]]));
    assert_eq!(two.gram().to_rows(), rows(&[&[2]]));
    assert_eq!(three.map(), two.map());
    let (rule, _) = rule();
    let step_three = three.probe(0, &rule).unwrap().unwrap();
    let step_two = two.probe(0, &rule).unwrap().unwrap();
    eprintln!("next step at H = 3: {step_three}; at H = 2: {step_two}");
    assert_eq!(step_three, rat(1, 4));
    assert!((&step_two * integer(3) - Rat::one()).abs() <= rule.target());
    assert!(step_two > step_three);
    let (forgot, closed, released) = three
        .confidence_forgotten(&BTreeSet::from([0]), &rule)
        .unwrap()
        .unwrap();
    assert_eq!(closed, BTreeSet::from([0]));
    assert_eq!(released, vec![(Carrier::Gram, 0, integer(2))]);
    assert_eq!(forgot.gram().to_rows(), rows(&[&[1]]));
    assert_eq!(forgot.probe(0, &rule).unwrap(), Some(rat(1, 2)));
}

/// Codex's counterexample to the diagonal probe as a bound: `H = [[3, 2], [2, 3]]` over `H₀ = I`,
/// address 0 forgotten, gives `H′ = diag(1, 3)`. After one arrival `f = e₀`, `g = 1`, `η = 1`, the
/// original chart of `[[4, 2], [2, 3]]` has inverse `[[3/8, −1/4], [−1/4, 1/2]]` and the forgotten
/// one's first column is `(1/2, 0)`. The map's read at `e₀` (the probe's address) moves `1/8`, its
/// read at `e₁` moves `1/4`: the probe does not bound the move at another address. The readings are
/// the map's entries on its lattice `2^(−4)ℤ`, exact.
#[test]
fn the_diagonal_probe_does_not_bound_the_move_at_another_address() {
    let founded = NormalLaw::with_prior(ExactRatMatrix::zero(1, 2).unwrap());
    let law = deposited(&founded, &[sample(2, &[1, 1], &[Rat::zero()])], 1);
    assert_eq!(law.gram().to_rows(), rows(&[&[3, 2], &[2, 3]]));
    let (rule, _) = rule();
    let (forgot, ..) = law
        .confidence_forgotten(&BTreeSet::from([0]), &rule)
        .unwrap()
        .unwrap();
    assert_eq!(forgot.gram().to_rows(), rows(&[&[1, 0], &[0, 3]]));
    let arrival = [sample(1, &[1, 0], &[Rat::one()])];
    let (held, moved) = (deposited(&law, &arrival, 2), deposited(&forgot, &arrival, 2));
    let read = |law: &NormalLaw, j: usize| law.map().get(0, j).unwrap().clone();
    eprintln!(
        "after one arrival at e0: held reads ({}, {}), forgotten reads ({}, {})",
        read(&held, 0),
        read(&held, 1),
        read(&moved, 0),
        read(&moved, 1)
    );
    assert_eq!((read(&held, 0), read(&held, 1)), (rat(3, 8), rat(-1, 4)));
    assert_eq!((read(&moved, 0), read(&moved, 1)), (rat(1, 2), Rat::zero()));
    let at_probe = read(&moved, 0) - read(&held, 0);
    let elsewhere = read(&moved, 1) - read(&held, 1);
    assert_eq!((at_probe.clone(), elsewhere.clone()), (rat(1, 8), rat(1, 4)));
    assert!(elsewhere.abs() > at_probe.abs());
    // The diagonal probes themselves: the executed charts at e₀, within their certificates of 3/8
    // and 1/2.
    let before = law.probe(0, &rule).unwrap().unwrap();
    let after = forgot.probe(0, &rule).unwrap().unwrap();
    eprintln!("the diagonal probe at e0: {before} before, {after} after");
    assert!((&before - rat(3, 8)).abs() * integer(8) <= rule.target() * integer(3));
    assert_eq!(after, rat(1, 2));
}

/// **A forgotten address is built again from new evidence, not reconstructed.** A `1 × 2` law reads
/// `1` at `e₀` after eight arrivals there (its Gram at `e₀` is `9`); the evidence then reads `2`.
/// Forgetting the confidence at `e₀` keeps the read (its column of `W`) and returns `H₀₀` to `1`.
/// Over the next four arrivals at `e₀` (covector `2 − W e₀`, `η = 1`) the forgotten law's `H₀₀` is
/// `1 + k` exactly, the evidence it received since, and its read is strictly closer to `2` than the
/// held law's after every arrival. The readings per arrival are printed exactly.
#[test]
fn a_forgotten_address_is_built_again_from_new_evidence() {
    let read = |law: &NormalLaw| law.map().get(0, 0).unwrap().clone();
    let arrival = |law: &NormalLaw, target: i64| [sample(1, &[1, 0], &[integer(target) - read(law)])];
    let mut law = NormalLaw::with_prior(ExactRatMatrix::zero(1, 2).unwrap());
    for clock in 1..=8 {
        law = deposited(&law, &arrival(&law, 1), clock);
    }
    assert_eq!(law.gram().get(0, 0).unwrap(), &integer(9));
    let (rule, _) = rule();
    let (forgot, ..) = law
        .confidence_forgotten(&BTreeSet::from([0]), &rule)
        .unwrap()
        .unwrap();
    assert_eq!(forgot.map(), law.map());
    assert_eq!(forgot.gram().get(0, 0).unwrap(), &Rat::one());
    eprintln!("before the change: read {}", read(&law));
    let (mut held, mut rebuilt) = (law, forgot);
    for k in 1..=4u64 {
        held = deposited(&held, &arrival(&held, 2), 8 + k);
        rebuilt = deposited(&rebuilt, &arrival(&rebuilt, 2), 1 + k);
        let gap = |law: &NormalLaw| (integer(2) - read(law)).abs();
        eprintln!(
            "arrival {k}: held H00 {} read {}; forgotten H00 {} read {}",
            held.gram().get(0, 0).unwrap(),
            read(&held),
            rebuilt.gram().get(0, 0).unwrap(),
            read(&rebuilt)
        );
        assert_eq!(rebuilt.gram().get(0, 0).unwrap(), &integer(1 + k as i64));
        assert!(gap(&rebuilt) < gap(&held));
    }
}

/// A periodic source with a little noise over four classes (the reference tests' source).
fn source(length: usize, seed: u64) -> Vec<usize> {
    let mut draw = Draw::new(seed);
    (0..length)
        .map(|k| {
            if draw.below(8) == 0 {
                draw.below(4)
            } else {
                [0, 1, 2, 1][k % 4]
            }
        })
        .collect()
}

/// The exposure's chain and cut (the reference tests' fixture).
fn fixture() -> (Field, Cut) {
    let n_star = chain_of(1 << 20).capacity().n_star() as usize;
    let length = n_star + n_star % 2;
    let field = chain_of(length as u64);
    let cut = Cut {
        cells: encoded(&field, &source(length, 81)),
        held_out: vec![2..4, length - 4..length],
    };
    (field, cut)
}

/// Every material read the field's motion takes, at every ring and contact.
fn present(field: &Field, theta: &Constitution) -> String {
    let mut text = String::new();
    for g in 0..field.rings().len() {
        text += &format!(
            "{g}: {:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?}\n",
            theta.standing(g),
            theta.passive_factor(g),
            theta.contrast_port(g),
            theta.slices(g),
            theta.source_port(g),
            theta.receiving_map(g),
            theta.receiving_carrier(g),
            ConstitutionRead::transport(theta, g),
            theta.landmarks(g),
            theta.population(g),
        );
        for &offset in field.offsets() {
            text += &format!("{:?}\n", theta.pair_port(g, offset));
        }
    }
    for a in 0..field.contacts().len() {
        text += &format!(
            "{a}: {:?} {:?} {:?}\n",
            theta.contact_storage(a),
            theta.contact_stiffness(a),
            theta.contact_dissipation(a)
        );
    }
    text
}

/// **A forgetting moves no present reading, is a commit, and remounts whole.** On the exposure's
/// constitution after three deposits, forgetting the source port's and the element's confidence at
/// every address of their supports (`Constitution::forgotten`) leaves every material read equal and
/// the next window's comparison identical at a resident mounted on either; it advances the commit,
/// so a deposit staged against the predecessor is stale; each forgetting names its locus, its
/// address set, its released parts and its probes; and the continuing state written after it
/// restores it exactly.
#[test]
fn a_forgetting_moves_no_present_reading_and_remounts_whole() {
    let (field, cut) = fixture();
    let theta = Reference::new(64, OPEN_BUDGET)
        .with_deadline(3)
        .expose(&field, &cut)
        .unwrap()
        .retained;
    let mut next = theta.clone();
    let mut moves = Vec::new();
    for locus in [Locus::SourcePort(0), Locus::Element(0)] {
        let support: BTreeSet<usize> = match locus {
            Locus::SourcePort(g) => next.source_law(g).unwrap().chart().support().iter().copied().collect(),
            _ => next.contrast_law(0).chart().support().iter().copied().collect(),
        };
        assert!(!support.is_empty(), "{locus:?} holds confidence");
        let (forgot, taken) = next.forgotten(locus, &support).unwrap();
        assert_eq!(forgot.commit(), next.commit() + 1);
        next = forgot;
        moves.extend(taken);
    }
    for taken in &moves {
        eprintln!(
            "{:?} {:?} clock {} bits {:?} released {:?} probes {:?}",
            taken.locus, taken.kind, taken.clock, taken.bits, taken.released, taken.probes
        );
        assert!(taken.bits.1 <= taken.bits.0);
        if let Forgotten::Confidence { coordinates } = &taken.kind {
            assert_eq!(taken.probes.len(), coordinates.len());
        }
    }
    assert!(moves.iter().any(|taken| matches!(taken.kind, Forgotten::Confidence { .. })));
    assert_eq!(present(&field, &next), present(&field, &theta));
    assert!(next.source_law(0).unwrap().chart().support().is_empty());
    assert!(next.contrast_law(0).chart().support().is_empty());
    assert!(next.exact_bits() < theta.exact_bits());
    // A deposit staged against the predecessor is stale on the forgotten constitution.
    let stale = Deposit::new(&theta, Vec::new(), Vec::new(), Vec::new());
    assert!(matches!(next.deposited(&stale), Err(HnnError::StaleDeposit { .. })));
    // The next window compares identically at a resident mounted on either.
    let reference = Reference::new(64, OPEN_BUDGET);
    let compare = |material: Constitution| {
        let mut resident = reference
            .mount_with(&field, &Current::at_rest(&field), material)
            .unwrap();
        let phases = resident.admitted()[0].clone();
        let (moment, _) = reference
            .ingest(&mut resident, None, &encoded(&field, &source(6, 81)))
            .unwrap();
        let (pending, refined) = reference.refine(&mut resident, &moment, &phases).unwrap();
        let (_, compared) = reference
            .compare(&mut resident, pending, &encoded(&field, &[2, 1]))
            .unwrap();
        (refined.into_return().forward, compared.forward)
    };
    assert_eq!(compare(next.clone()), compare(theta.clone()));
    // The continuing state carries the forgotten laws, carries, charts and clocks whole.
    let state = next.continuing_state(0).unwrap();
    let read = ContinuingState::from_text(&state.to_text()).unwrap();
    let restored = Constitution::initial(&field, OPEN_BUDGET)
        .unwrap()
        .continued(&read)
        .unwrap();
    assert_eq!(restored, next);
}
