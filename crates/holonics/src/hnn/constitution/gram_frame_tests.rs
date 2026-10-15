use super::*;

fn independent_certificate(chart: &[Vec<Rat>], gram: &[Vec<Rat>]) -> Rat {
    let n = chart.len();
    (0..n)
        .map(|i| {
            (0..n)
                .map(|j| {
                    let image: Rat = (0..n).map(|k| &chart[i][k] * &gram[k][j]).sum();
                    ((if i == j { Rat::one() } else { Rat::zero() }) - image).abs()
                })
                .sum::<Rat>()
        })
        .max()
        .unwrap_or_else(Rat::zero)
}

#[test]
fn wide_common_gram_decoder_preserves_the_same_residual_and_target() {
    let tiny = Lattice::new(150).unit();
    let gram = vec![
        vec![Rat::from_integer(2.into()) + &tiny, -&tiny],
        vec![-&tiny, Rat::one() + &tiny],
    ];
    let rule = ChartRule::new(Lattice::new(10), 16);
    let carried = GramBlock::of(&gram, &Rat::one()).unwrap();
    assert_eq!(carried.exponent, 150);
    assert!(carried.coordinates.iter().any(|v| v.to_i128().is_none()));
    let (chart, work) = SolvedChart::identity().deposited(&gram, &[], &rule).unwrap();
    assert!(chart.exponent + carried.exponent > RESIDUAL_SHIFT);
    assert!(work.cold);
    assert!(chart.certificate <= rule.target());
    assert_eq!(chart.certificate, independent_certificate(&chart.dense(2), &gram));
    assert!(work.residual_workspace_bits > work.residual_bits);

    // Warm, reduced and prior-moved paths all certify the ACTUAL same decoded Gram, not an ideal
    // inverse or a denominator-rounded surrogate. No target or refinement-count change is used.
    let (warm, _) = chart.deposited(&gram, &[], &rule).unwrap();
    let (reduced, _) = warm.reduced(&gram, &rule).unwrap();
    for next in [&warm, &reduced] {
        assert_eq!(next.certificate, independent_certificate(&next.dense(2), &gram));
        assert!(next.certificate <= rule.target());
    }
    let mut moved_gram = gram.clone();
    moved_gram[0][0] += Rat::one();
    moved_gram[1][1] += Rat::one();
    let (moved, _) = warm.moved(&moved_gram, 1, &rule).unwrap();
    assert_eq!(moved.certificate, independent_certificate(&moved.dense(2), &moved_gram));
    assert!(moved.certificate <= rule.target());
}

#[test]
fn wide_signed_products_and_ties_match_the_rational_decoder() {
    let unit = BigInt::one() << 180usize;
    let gram = vec![&unit + 3, -&unit, -&unit, &unit + 5];
    let q: Vec<BigInt> = [i128::MAX / 2, -(i128::MAX / 2), -(i128::MAX / 2), i128::MAX / 2].into_iter().map(BigInt::from).collect();
    let shift = 205;
    let (residual, delta, workspace) = certified(&q, &gram, 2, shift).unwrap();
    let denominator = BigInt::one() << shift as usize;
    for i in 0..2 {
        for j in 0..2 {
            let exact: BigInt = (0..2).map(|k| &gram[k * 2 + j] * &q[i * 2 + k]).sum();
            assert_eq!(residual[i * 2 + j], if i == j { &denominator - exact } else { -exact });
        }
    }
    let expected = (0..2)
        .map(|i| residual[i * 2..(i + 1) * 2].iter().map(BigInt::abs).sum::<BigInt>())
        .max().unwrap();
    assert_eq!(delta, Rat::new(expected, denominator));
    assert!(workspace >= gram.iter().chain(&residual).map(integer_payload_bits).sum());
    assert!(certified(&q[..3], &gram, 2, shift).is_none());
    assert!(certified(&q, &gram[..3], 2, shift).is_none());

    for k in [1, 2, 63, 126, 127, 128, 200] {
        let half = BigInt::one() << (k - 1) as usize;
        for multiple in [-3, -1, 1, 3] {
            let at_tie = &half * multiple;
            assert_eq!(nearest_shift_wide(&at_tie, k), BigInt::from((multiple + 1) / 2));
            assert_eq!(nearest_shift_wide(&(&at_tie - 1), k), BigInt::from((multiple - 1) / 2));
        }
    }
    assert_eq!(nearest_shift(i128::MIN, 128), Some(0));
    assert_eq!(nearest_shift(i128::MAX, 127), Some(1));
}

#[test]
fn wide_host_coefficients_keep_their_decoder_and_nondyadic_refusal() {
    let identity = SolvedChart::identity();
    assert_eq!(identity.carried_to(&[0], 127).unwrap(), vec![BigInt::one() << 127usize]);
    let nondyadic = vec![vec![Rat::new(4.into(), 3.into())]];
    assert!(matches!(GramBlock::of(&nondyadic, &Rat::one()), Err(HnnError::Linear(ExactLinearError::InverseCertificateFailure))));
    let chart = SolvedChart { exponent: 128, scale: 128, support: vec![0], block: vec![BigInt::one()], certificate: Rat::zero() };
    assert_eq!(chart.carried_to(&[0], 129).unwrap(), vec![BigInt::from(2)]);
}

#[test]
fn adaptive_retained_chart_survives_normal_return_and_exact_cold_read() {
    // An admitted ill-conditioned Gram requires a wide encoded inverse, although every decoded
    // coefficient is bounded. This is the real distinction from a fine common denominator.
    let large = Rat::from_integer(BigInt::one() << 120usize);
    let gram = vec![vec![Rat::from_integer(2.into()), Rat::one()], vec![Rat::one(), large + Rat::one()]];
    let rule = ChartRule::new(Lattice::new(10), 16);
    let (chart, reading) = SolvedChart::identity().deposited(&gram, &[], &rule).unwrap();
    assert!(chart.exponent < rule.exponent(2, GramBlock::of(&gram, &Rat::one()).unwrap().norm));
    assert_eq!(chart.certificate, independent_certificate(&chart.dense(2), &gram));
    assert!(chart.certificate <= rule.target());
    assert!(reading.residual_workspace_bits > chart.bits(2));
    let mut law = NormalLaw::with_prior(ExactRatMatrix::zero(1, 2).unwrap());
    law.gram = gram;
    law.chart = chart;
    let mut saved = String::new();
    write_law(&mut saved, &law);
    let restored = read_law(&mut saved.lines(), law.map.clone()).unwrap();
    assert_eq!(law, restored);
    let sample = Sample { weight: Rat::one(), feature: vec![Rat::one(), -Rat::one()], covector: vec![rat(1, 4)], masses: None };
    let mut at = BudgetedCarry::new(Lattice::new(10), 1);
    let (next, reading) = restored.deposited(&[sample], &Rat::one(), &rule, &mut at).unwrap();
    let reading = reading.expect("the actual nonempty normal return has its chart reading");
    assert_ne!(next.map, law.map);
    assert!(reading.certificate <= reading.target);
    assert_eq!(next.chart.certificate, independent_certificate(&next.chart.dense(2), &next.gram));
    let mut saved_next = String::new();
    write_law(&mut saved_next, &next);
    assert_eq!(read_law(&mut saved_next.lines(), next.map.clone()).unwrap(), next);
}

#[test]
fn host_limb_refinement_equals_the_original_primitive_rounding_where_it_fits() {
    let q: Vec<i128> = vec![128, -16, -16, 192];
    let g: Vec<i128> = vec![12, 1, 1, 8];
    let (l, e) = (8, 2);
    let mut p = vec![0i128; 4];
    for i in 0..2 {
        for j in 0..2 {
            p[i * 2 + j] = (if i == j { 1i128 << (l + e) } else { 0 })
                - (0..2).map(|k| q[i * 2 + k] * g[k * 2 + j]).sum::<i128>();
        }
    }
    let qb: Vec<BigInt> = q.iter().copied().map(BigInt::from).collect();
    let gb: Vec<BigInt> = g.iter().copied().map(BigInt::from).collect();
    let (actual_p, _, _) = certified(&qb, &gb, 2, l + e).unwrap();
    assert_eq!(actual_p, p.iter().copied().map(BigInt::from).collect::<Vec<_>>());
    let rounded: Vec<i128> = p.iter().map(|&value| nearest_shift(value, e).unwrap()).collect();
    let mut old = vec![0i128; 4];
    for i in 0..2 {
        for j in i..2 {
            let product: i128 = (0..2).map(|k| rounded[i * 2 + k] * q[k * 2 + j]).sum();
            let value = q[i * 2 + j] + nearest_shift(product, l).unwrap();
            old[i * 2 + j] = value;
            old[j * 2 + i] = value;
        }
    }
    let (new, _) = refined(&qb, &actual_p, 2, e, l).unwrap();
    assert_eq!(new, old.into_iter().map(BigInt::from).collect::<Vec<_>>());
}

#[test]
fn certified_codec_compresses_irrelevant_bits_once_and_reports_the_exact_delta() {
    let rule = ChartRule::new(Lattice::new(5), 16);
    let gram = GramBlock::of(&[vec![Rat::from_integer(2.into())]], &Rat::one()).unwrap();
    let exponent = 160;
    let epsilon = Lattice::new(exponent).unit();
    let before = SolvedChart {
        exponent, scale: 0, support: vec![0],
        block: vec![(BigInt::one() << 159usize) + 1],
        certificate: &epsilon * Rat::from_integer(2.into()),
    };
    struct Arithmetic { batches: Vec<usize> }
    impl response::realization::LocalResponseArithmetic for Arithmetic {
        fn chart_products(&mut self, blocks: &[Vec<BigInt>], gram: &[BigInt], width: usize)
            -> Result<Vec<Vec<BigInt>>, HnnError> {
            self.batches.push(blocks.len());
            response::realization::HostLocalResponseArithmetic.chart_products(blocks, gram, width)
        }
        fn gram(&mut self, rows: &[Vec<Rat>], gram: &[Vec<Rat>]) -> Result<Rat, HnnError> {
            response::realization::HostLocalResponseArithmetic.gram(rows, gram)
        }
    }
    let mut arithmetic = Arithmetic { batches: Vec::new() };
    let mut work = chart_precision::SearchWork::default();
    let (after, reading) = chart_precision::compress(before.clone(), &gram, &rule, &mut work,
        &mut arithmetic).unwrap();
    assert_eq!(arithmetic.batches, vec![1, 2]); // Three products, not the 160-grid horizon.
    assert_eq!(after.exponent, 1);
    assert_eq!(after.block, vec![BigInt::one()]);
    assert_eq!(after.certificate, Rat::zero());
    assert_eq!(reading.residual, vec![(0, 0, epsilon.clone())]);
    assert_eq!(reading.coarsening_attempts, 2);
    assert!(after.bits(1) < before.bits(1));
    assert_eq!(after.dense(1)[0][0].clone() + &reading.residual[0].2, before.dense(1)[0][0]);
}

#[test]
fn a_finer_declared_receiver_requirement_refines_the_same_actual_gram() {
    let gram = vec![vec![rat(3, 1), Rat::one()], vec![Rat::one(), rat(2, 1)]];
    let coarse = ChartRule::new(Lattice::new(2), 16);
    let fine = ChartRule::new(Lattice::new(12), 16);
    let (first, _) = SolvedChart::identity().deposited(&gram, &[], &coarse).unwrap();
    let (second, work) = first.deposited(&gram, &[], &fine).unwrap();
    assert!(second.exponent > first.exponent);
    assert!(work.precision.lattice_attempts > 1);
    assert_eq!(second.certificate, independent_certificate(&second.dense(2), &gram));
    assert!(second.certificate <= fine.target());
}

#[test]
fn adaptive_normal_return_closes_with_both_signed_carries_and_its_actual_chart() {
    let mut law = NormalLaw::with_prior(flat_matrix(1, 1, vec![rat(1, 4)]).unwrap());
    law.gram = vec![vec![rat(2, 1)]];
    let tiny = Lattice::new(160).unit();
    law.chart = SolvedChart {
        exponent: 160, scale: 0, support: vec![0],
        block: vec![(BigInt::one() << 159usize) + 1],
        certificate: rat(2, 1) * &tiny,
    };
    law.gram_carry.0.insert(0, rat(1, 997));
    law.map_carry.0.insert(0, -rat(1, 991));
    let samples = [Sample {
        weight: rat(1, 3), feature: vec![rat(1, 2)],
        covector: vec![rat(2, 5)], masses: None,
    }];
    let rule = ChartRule::new(Lattice::new(4), 16);
    let eta = rat(3, 7);
    let mut at = BudgetedCarry::new(Lattice::new(4), 5);
    let (next, reading) = law.deposited(&samples, &eta, &rule, &mut at).unwrap();
    let reading = reading.unwrap();
    assert!(reading.precision.coarsened_levels > 0);
    assert!(reading.precision.residual_bits > 0);
    assert_eq!(next.chart.certificate, independent_certificate(&next.chart.dense(1), &next.gram));
    let released = |carrier| at.released().iter()
        .filter(|(kind, index, _)| *kind == carrier && *index == 0)
        .map(|(_, _, value)| value.clone()).sum::<Rat>();
    let c_h = law.gram_carry.at(0) - next.gram_carry.at(0) - released(Carrier::Gram);
    let c_w = law.map_carry.at(0) - next.map_carry.at(0) - released(Carrier::Map);
    let f = &samples[0].weight * &samples[0].feature[0] * &samples[0].feature[0];
    let g = &samples[0].weight * &samples[0].covector[0] * &samples[0].feature[0];
    let w = law.map.get(0, 0).unwrap();
    let w_next = next.map.get(0, 0).unwrap();
    let h_next = &next.gram[0][0];
    let p = Rat::one() - &next.chart.dense(1)[0][0] * h_next;
    let lhs = w_next * h_next - (w * &law.gram[0][0] + w * f + &eta * &g);
    let rhs = -&eta * &g * &p + w * c_h + c_w * h_next;
    assert_eq!(lhs, rhs);
    assert!((&eta * &g * p).abs() <= reading.released);
    assert!(reading.residual_workspace_bits >= reading.precision.residual_bits);
    assert_eq!(next.phase, law.phase);
    assert_eq!(next.map_codec, law.map_codec);
}

#[test]
fn realized_norm_rejoins_the_selected_charts_independent_native_residual() {
    struct FalseNorm;
    impl response::realization::LocalResponseArithmetic for FalseNorm {
        fn chart_norms(&mut self, blocks: &[Vec<BigInt>], _: &[BigInt], _: usize,
            _: &[u32]) -> Result<Vec<BigInt>, HnnError> {
            Ok(vec![BigInt::zero(); blocks.len()])
        }
        fn gram(&mut self, rows: &[Vec<Rat>], gram: &[Vec<Rat>]) -> Result<Rat,HnnError> {
            response::realization::HostLocalResponseArithmetic.gram(rows,gram)
        }
    }
    let result=SolvedChart::identity().deposited_realized(&[vec![rat(2,1)]],&[],
        &ChartRule::new(Lattice::new(5),16),&mut FalseNorm);
    assert!(matches!(result,Err(HnnError::Realization {..})));
}
