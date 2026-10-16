//! Exact finite controls for the opt-in pair proposal norm. The uniform proof is recorded
//! beside the owner; its Lean lift and the nonlinear model descent obligation remain #62.
use super::*;
use crate::ratio::{integer, rat};

type Phase = Vec<(usize, usize, Rat)>;
#[derive(Clone)]
struct Rank {
    e: Vec<Rat>,
    a: Vec<Rat>,
    b: Vec<Rat>,
    de: Vec<Rat>,
    da: Vec<Rat>,
    db: Vec<Rat>,
}
fn inf2(x: &[Rat]) -> Rat {
    let m = widest(x);
    &m * &m
}
fn energies(phases: &[Phase]) -> (Rat, Rat) {
    (
        phases.iter().flatten().map(|(_, _, x)| x * x).sum(),
        phases
            .iter()
            .map(|p| {
                let n: Rat = p.iter().map(|(_, _, x)| x.abs()).sum();
                &n * &n
            })
            .sum(),
    )
}
fn moves(ranks: &[Rank], one: Option<&Rat>, rounded: bool) -> Moves {
    let face = |x: Rat| if rounded { ceiling(&x) } else { x };
    Moves::Pair {
        ranks: ranks
            .iter()
            .map(|r| {
                [
                    squared(&r.de),
                    squared(&r.da),
                    squared(&r.db),
                    squared(&r.e),
                    squared(&r.a),
                    squared(&r.b),
                ]
                .map(face)
            })
            .collect(),
        entry_one: one.map(|one| {
            (
                face(one.clone()),
                ranks
                    .iter()
                    .map(|r| [inf2(&r.da), inf2(&r.db), inf2(&r.a), inf2(&r.b)].map(face))
                    .collect(),
            )
        }),
    }
}
fn contract(p: &Phase, a: &[Rat], b: &[Rat]) -> Rat {
    p.iter().map(|(i, j, x)| x * &a[*i] * &b[*j]).sum()
}
fn ray(x: &[Rat], dx: &[Rat], t: &Rat) -> Vec<Rat> {
    x.iter().zip(dx).map(|(x, d)| x + t * d).collect()
}
fn derivative(phases: &[Phase], ranks: &[Rank], t: &Rat) -> Rat {
    phases
        .iter()
        .map(|p| {
            let mut out = vec![Rat::zero(); ranks.first().map_or(0, |r| r.e.len())];
            for r in ranks {
                let (e, a, b) = (
                    ray(&r.e, &r.de, t),
                    ray(&r.a, &r.da, t),
                    ray(&r.b, &r.db, t),
                );
                let (ab, dab, adb) = (
                    contract(p, &a, &b),
                    contract(p, &r.da, &b),
                    contract(p, &a, &r.db),
                );
                for (j, x) in out.iter_mut().enumerate() {
                    *x += &r.de[j] * &ab + &e[j] * &dab + &e[j] * &adb;
                }
            }
            squared(&out)
        })
        .sum()
}
fn rank(seed: i64, rows: usize, columns: usize) -> Rank {
    let v = |n, shift| {
        (0..n)
            .map(|i| rat((seed + shift + 3 * i as i64) % 7 - 3, (i % 3 + 1) as i64))
            .collect()
    };
    Rank {
        e: v(2, 0),
        a: v(rows, 1),
        b: v(columns, 2),
        de: v(2, 3),
        da: v(rows, 4),
        db: v(columns, 5),
    }
}
fn step(energy: Rat) -> FactorStep {
    FactorStep::new(
        FactorGradient::PairPort {
            ring: 0,
            offset: 1,
            outputs: vec![vec![rat(2, 3), rat(-1, 5)]],
            current: vec![vec![rat(1, 3), rat(-2, 5)]],
            earlier: vec![vec![rat(-3, 7), rat(1, 2)]],
        },
        energy,
        rat(7, 3),
    )
}

#[test]
fn pair_norm_exact_signed_sparse_dense_zero_and_learned_read_contractions() {
    for (rows, columns) in [(1, 1), (2, 2), (2, 3), (3, 2)] {
        for seed in 0..31 {
            let p: Phase = (0..rows)
                .flat_map(|i| {
                    (0..columns).map(move |j| {
                        (
                            i,
                            j,
                            rat((seed + 3 * i + 5 * j) as i64 % 7 - 3, (i + j + 1) as i64),
                        )
                    })
                })
                .collect();
            let r = rank(seed as i64, rows, columns);
            let (e2, e1) = energies(&[p.clone()]);
            for (a, b) in [(&r.a, &r.b), (&r.da, &r.b), (&r.a, &r.db)] {
                let c = contract(&p, a, b);
                let c2 = &c * &c;
                assert!(c2 <= squared(a) * squared(b) * &e2);
                assert!(c2 <= inf2(a) * inf2(b) * &e1);
            }
        }
    }
    let empty: Phase = vec![];
    assert_eq!(energies(&[empty.clone()]), (Rat::zero(), Rat::zero()));
    assert!(contract(&empty, &[], &[]).is_zero());
}

#[test]
fn pair_norm_complete_cubic_ray_all_terms_monotone_and_upward_rounded() {
    for seed in 0..17 {
        let phases: Vec<Phase> = (0..3)
            .map(|c| {
                (0..2)
                    .flat_map(|i| {
                        (0..3).map(move |j| {
                            (
                                i,
                                j,
                                rat(
                                    (seed + 2 * c + 3 * i + j) as i64 % 5 - 2,
                                    (c + j + 1) as i64,
                                ),
                            )
                        })
                    })
                    .collect()
            })
            .collect();
        let ranks: Vec<Rank> = (0..3).map(|r| rank((seed + r) as i64, 2, 3)).collect();
        let (e2, e1) = energies(&phases);
        let new = moves(&ranks, Some(&e1), false);
        let old = moves(&ranks, None, false);
        let rounded = moves(&ranks, Some(&e1), true);
        let mut previous = Rat::zero();
        for eta in [Rat::zero(), rat(1, 32), rat(1, 4), Rat::one(), integer(2)] {
            let b = new.own(&e2, &eta).unwrap();
            assert!(b >= previous);
            previous = b.clone();
            assert!(b <= old.own(&e2, &eta).unwrap());
            assert!(b <= rounded.own(&ceiling(&e2), &eta).unwrap());
            for t in [Rat::zero(), &eta / integer(3), eta.clone()] {
                assert!(derivative(&phases, &ranks, &t) <= b);
            }
        }
    }
    // Complete rank cancellation and empty ranks have zero actual derivatives.
    let r = rank(3, 2, 2);
    let mut opposite = r.clone();
    opposite.e.iter_mut().for_each(|x| *x = -x.clone());
    opposite.de.iter_mut().for_each(|x| *x = -x.clone());
    let phases = vec![vec![(0, 0, Rat::one()), (1, 1, rat(-2, 3))]];
    assert!(derivative(&phases, &[r, opposite], &rat(1, 3)).is_zero());
    assert!(
        moves(&[], Some(&Rat::zero()), true)
            .own(&Rat::zero(), &Rat::one())
            .unwrap()
            .is_zero()
    );
    // Force non-exact 64-significant-bit input ceilings with no new precision parameter.
    let large = Rat::new((BigInt::one() << 95usize) + BigInt::one(), BigInt::from(7));
    assert!(ceiling(&large) > large);
    let mut r = rank(1, 2, 2);
    r.a[0] = large;
    let (e2, e1) = energies(&phases);
    assert!(
        moves(&[r.clone()], Some(&e1), true)
            .own(&ceiling(&e2), &rat(1, 3))
            .unwrap()
            >= moves(&[r], Some(&e1), false).own(&e2, &rat(1, 3)).unwrap()
    );
}

#[test]
fn pair_norm_non_domination_retains_old_bound_and_reproduces_saved_j1_ratios() {
    let r = Rank {
        e: vec![Rat::zero()],
        a: vec![Rat::one(), Rat::zero()],
        b: vec![Rat::one(), Rat::zero()],
        de: vec![Rat::one()],
        da: vec![Rat::zero(); 2],
        db: vec![Rat::zero(); 2],
    };
    let (e2, e1) = (integer(4), integer(16));
    assert_eq!(
        moves(&[r.clone()], Some(&e1), true)
            .own(&e2, &Rat::one())
            .unwrap(),
        moves(&[r], None, true).own(&e2, &Rat::one()).unwrap()
    );
    // Saved predecessor source-clock 209, not the post-ingest clock 210.
    for (count_squares, population_squares, numerator, denominator) in
        [(224, 1318, 114688, 659), (231, 1305, 78848, 435)]
    {
        let r = Rank {
            e: vec![Rat::zero(); 66],
            de: vec![Rat::one(); 66],
            a: vec![Rat::one(); 32],
            b: vec![integer(-1); 32],
            da: vec![Rat::zero(); 32],
            db: vec![Rat::zero(); 32],
        };
        let (e2, e1) = (integer(count_squares), integer(population_squares));
        let old = moves(&[r.clone()], None, true)
            .own(&e2, &rat(1, 65536))
            .unwrap();
        let new = moves(&[r], Some(&e1), true)
            .own(&e2, &rat(1, 65536))
            .unwrap();
        assert_eq!(old / new, rat(numerator, denominator));
    }
}

#[test]
fn pair_norm_witness_is_phase_squared_ephemeral_and_invalidated_on_mutation() {
    let phases = vec![
        vec![(0, 0, integer(2)), (1, 0, integer(-3))],
        vec![(0, 1, integer(4))],
    ];
    let mut s = step(integer(29)).with_pair_operand(7, &phases).unwrap();
    assert_eq!(s.pair_operand_norm(), Some(&integer(41))); // 5^2 + 4^2, never 9^2
    assert!(s.validate_pair_operand(7).is_ok());
    assert!(matches!(
        s.validate_pair_operand(8),
        Err(HnnError::StaleDeposit { .. })
    ));
    let mut energy_changed = s.clone();
    energy_changed.energy += Rat::one();
    assert!(energy_changed.validate_pair_operand(7).is_err());
    assert!(step(integer(28)).with_pair_operand(7, &phases).is_err());
    if let FactorGradient::PairPort { offset, .. } = s.gradient_mut() {
        *offset = 2;
    }
    assert!(s.pair_operand_norm().is_none());
    assert!(s.validate_pair_operand(8).is_ok()); // explicit old-bound path
    assert!(step(Rat::zero()).pair_operand_norm().is_none());
    assert_eq!(
        step(Rat::zero())
            .with_pair_operand(0, &[vec![]])
            .unwrap()
            .pair_operand_norm(),
        Some(&Rat::zero())
    );
}

#[test]
fn pair_norm_preparation_preserves_statistics_directions_alignment_and_covector() {
    let phases = vec![vec![(0, 0, rat(1, 3)), (1, 1, rat(-2, 5))]];
    let (energy, _) = energies(&phases);
    let old = step(energy);
    let new = old.clone().with_pair_operand(3, &phases).unwrap();
    assert_eq!(old.gradient(), new.gradient());
    assert_eq!(old.energy, new.energy);
    assert_eq!(old.covector, new.covector);
    let prepare = |steps: &[FactorStep]| {
        let mut source = None;
        let pair = crate::hnn::moment::PairPort::new(
            vec![vec![rat(1, 2), rat(-1, 3)]],
            vec![vec![rat(2, 3), integer(-2)]],
            vec![vec![integer(3), rat(1, 5)]],
        )
        .unwrap();
        let mut pairs = vec![(1, pair.clone()), (2, pair)];
        let mut scale = Rat::one();
        let mut carries = Carries::new();
        let mut carry = BudgetedCarry::new(Lattice::new(20), 1);
        let mut material = LocusMaterial::SourcePort {
            source: &mut source,
            pairs: &mut pairs,
            scale: &mut scale,
        };
        let prepared: Vec<_> = steps
            .iter()
            .map(|s| {
                factor_prepared(&mut material, &mut carries, s, &mut carry, &Rat::one()).unwrap()
            })
            .collect();
        (prepared, scale, carries, carry.staged)
    };
    let mut old_second = old.clone();
    if let FactorGradient::PairPort { offset, .. } = old_second.gradient_mut() {
        *offset = 2;
    }
    let new_second = old_second.clone().with_pair_operand(3, &phases).unwrap();
    let (old, old_scale, old_carries, old_staged) = prepare(&[old, old_second]);
    let (new, new_scale, new_carries, new_staged) = prepare(&[new, new_second]);
    assert_eq!(old_scale, new_scale);
    assert_eq!(old_carries, new_carries);
    assert_eq!(old_staged, new_staged);
    for (old, new) in old.iter().zip(&new) {
        assert_eq!(old.scale, new.scale);
        assert_eq!(old.alignment, new.alignment);
        assert_eq!(old.energy, new.energy);
        assert_eq!(old.covector, new.covector);
        let (Moves::Pair { ranks: old, .. }, Moves::Pair { ranks: new, .. }) =
            (&old.moves, &new.moves)
        else {
            panic!("pair moves")
        };
        assert_eq!(old, new);
    }
    assert!(new[1].scale > new[0].scale); // shared statistic advances in deposit offset order
}
