use super::*;
use holonics::ratio::{integer, rat};

fn reference(rows: &[Vec<Rat>], metric: &[Vec<Rat>]) -> Rat {
    rows.iter()
        .map(|r| {
            (0..r.len())
                .map(|i| {
                    (0..r.len())
                        .map(|j| &r[i] * &metric[i][j] * &r[j])
                        .sum::<Rat>()
                })
                .sum::<Rat>()
        })
        .sum()
}

#[test]
fn the_integer_chart_preserves_odd_denominators_signs_and_more_than_256_bits() {
    let huge = BigInt::one() << 521usize;
    let rows = vec![
        vec![Rat::new(huge.clone() + 1, 7.into()), rat(-2, 3)],
        vec![rat(1, 11), rat(5, 13)],
    ];
    let metric = vec![vec![rat(3, 5), rat(-1, 17)], vec![rat(-1, 17), rat(2, 19)]];
    let p = PreparedGram::new(&rows, &metric).unwrap();
    assert!(p.limbs > 8);
    let input = |i: u32| {
        BigInt::new(
            if p.signs[i as usize] != 0 {
                Sign::Minus
            } else {
                Sign::Plus
            },
            p.operands[i as usize * p.limbs..(i as usize + 1) * p.limbs].to_vec(),
        )
    };
    let numerator: BigInt = p
        .terms
        .iter()
        .map(|t| input(t.a) * input(t.b) * input(t.c))
        .sum();
    assert_eq!(
        Rat::new(numerator, p.denominator),
        reference(&rows, &metric)
    );
}

#[test]
fn exact_cancellation_and_changed_material_keep_their_own_contraction() {
    let rows = vec![vec![rat(1, 3), rat(-1, 3)]];
    let a = vec![vec![integer(1), integer(1)], vec![integer(1), integer(1)]];
    let b = vec![vec![integer(2), integer(1)], vec![integer(1), integer(1)]];
    assert_eq!(reference(&rows, &a), Rat::zero());
    assert_eq!(reference(&rows, &b), rat(1, 9));
    assert_ne!(
        PreparedGram::new(&rows, &a).unwrap().operands,
        PreparedGram::new(&rows, &b).unwrap().operands
    );
    assert!(PreparedGram::new(&rows, &[vec![integer(1)]]).is_err());
}

#[test]
#[ignore = "requires an idle CUDA card; exact arithmetic and full transfer/synchronization scope"]
fn gpu_contemporary_gram_and_runtime_precision_are_exact() {
    let card = Card::open(0).unwrap();
    let mut backend = ResidentGram::new(&card);
    let mut previous_limbs = 0;
    // This checks lossless storage growth AND shrink after a changed native
    // operand scale. It declares no chart tolerance or coarsening policy.
    for bits in [3usize, 257, 521, 257, 3] {
        let rows = vec![
            vec![Rat::new((BigInt::one() << bits) + 1, 7.into()), rat(-2, 3)],
            vec![rat(3, 11), rat(5, 13)],
        ];
        for diagonal in [2, 3] {
            let metric = vec![
                vec![integer(diagonal), rat(-1, 17)],
                vec![rat(-1, 17), integer(2)],
            ];
            assert_eq!(
                backend.quadrance(&rows, &metric).unwrap(),
                reference(&rows, &metric)
            );
            eprintln!(
                "learner_gram bits={bits} material={diagonal} timing={:?}",
                backend.last_timing()
            );
            if diagonal == 2 {
                if previous_limbs != 0 {
                    assert_ne!(backend.last_timing().limbs_per_integer, previous_limbs);
                    assert!(backend.last_timing().workspace_replaced);
                }
                previous_limbs = backend.last_timing().limbs_per_integer;
            } else {
                assert!(!backend.last_timing().workspace_replaced);
            }
        }
    }
    let rows = vec![vec![rat(1, 3), rat(-1, 3)]];
    let metric = vec![vec![integer(1), integer(1)], vec![integer(1), integer(1)]];
    assert_eq!(backend.quadrance(&rows, &metric).unwrap(), Rat::zero());
}

#[test]
#[ignore = "requires a CUDA card; exact native chart products including all transfers"]
fn gpu_chart_products_keep_signed_cancellation_and_changing_integer_extents() {
    use holonics::hnn::constitution::response::realization::{
        HostLocalResponseArithmetic, LocalResponseArithmetic,
    };
    let card = Card::open(0).unwrap();
    let mut backend = ResidentGram::new(&card);
    let mut previous = 0;
    for bits in [3usize, 257, 521, 257, 3] {
        let large: BigInt = (BigInt::one() << bits) + 1;
        // Negative Gram/chart entries, exact cancellation, and different native grids.
        let gram = vec![large.clone(), -&large, 1.into(), 1.into()];
        let blocks = vec![
            vec![1.into(), large.clone(), (-1).into(), -&large],
            vec![-&large, 1.into(), large.clone(), (-1).into()],
            vec![0.into(), 0.into(), 0.into(), 0.into()],
        ];
        let expected = HostLocalResponseArithmetic
            .chart_products(&blocks, &gram, 2)
            .unwrap();
        assert_eq!(
            backend.chart_product_batch(&blocks, &gram, 2).unwrap(),
            expected
        );
        assert_eq!(expected[0][1], BigInt::zero());
        let timing = backend.last_chart_timing();
        assert!(timing.launches > 0);
        assert!(timing.uploaded_bytes > 0 && timing.downloaded_bytes > 0);
        if previous != 0 {
            assert_ne!(previous, timing.limbs_per_integer);
        }
        previous = timing.limbs_per_integer;
        eprintln!("chart_product bits={bits} timing={timing:?}");
        let shifts = vec![0, u32::try_from(bits * 3 + 7).unwrap(), 1];
        assert_eq!(
            backend
                .chart_norm_batch(&blocks, &gram, 2, &shifts)
                .unwrap(),
            HostLocalResponseArithmetic
                .chart_norms(&blocks, &gram, 2, &shifts)
                .unwrap()
        );
        let mut changed = gram.clone();
        changed[0] += 1;
        assert_eq!(
            backend.chart_product_batch(&blocks, &changed, 2).unwrap(),
            HostLocalResponseArithmetic
                .chart_products(&blocks, &changed, 2)
                .unwrap()
        );
        assert_eq!(
            backend
                .chart_norm_batch(&blocks, &changed, 2, &shifts)
                .unwrap(),
            HostLocalResponseArithmetic
                .chart_norms(&blocks, &changed, 2, &shifts)
                .unwrap()
        );
    }
    assert!(
        backend
            .chart_product_batch(&[vec![1.into()]], &[1.into()], 2)
            .is_err()
    );
    assert_eq!(
        backend.chart_product_batch(&[], &[1.into()], 1).unwrap(),
        Vec::<Vec<BigInt>>::new()
    );
    assert_eq!(
        backend.chart_product_batch(&[vec![]], &[], 0).unwrap(),
        vec![Vec::<BigInt>::new()]
    );
}
