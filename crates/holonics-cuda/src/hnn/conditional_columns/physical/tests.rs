use super::*;
use holonics::ratio::rat;

#[test]
#[ignore = "requires an NVIDIA GPU and the single native lease"]
fn gpu_physical_arithmetic_preserves_signed_rounding_cross_cancellation_and_reuse() {
    let card = Card::open(0).unwrap();
    let z = root();
    let mut output = Vec::new();
    let mut expected = Vec::new();
    for numerator in -9..=9 {
        let x = z.c(rat(numerator, 2));
        output.push(x.nearest());
        output.push(x.ceil());
        expected.push(rat(numerator + 1, 2).floor());
        expected.push(rat(numerator, 2).ceil());
    }
    let large = Rat::from_integer(BigInt::one() << 200usize);
    let a = z.c(large.clone() / integer(7));
    let b = z.c(integer(7) / large);
    output.push(a.mul(&b));
    expected.push(integer(1));
    let mut x = z.c(rat(3, 7));
    for k in 1..33 {
        let term = z.c(rat(k, 11));
        x = x.add(&term).sub(&term);
    }
    output.push(x);
    expected.push(rat(3, 7));
    let lowered = z.program.borrow().lower(&output).unwrap();
    assert!(
        lowered.initial.len() < z.program.borrow().initial.len(),
        "actual scratch cells are reused after the last reader"
    );
    assert_eq!(lowered.execute(&card).unwrap(), expected);
}

#[test]
#[ignore = "requires an NVIDIA GPU and the single native lease"]
fn gpu_physical_failed_certificate_prevents_any_output() {
    let card = Card::open(0).unwrap();
    let z = root();
    let a = z.c(rat(1, 3));
    let b = z.c(rat(1, 2));
    a.equal(&b);
    let output = vec![a.add(&b)];
    let lowered = z.program.borrow().lower(&output).unwrap();
    assert!(lowered.execute(&card).is_err());
}

#[test]
#[ignore = "requires an NVIDIA GPU and the single native lease"]
fn gpu_physical_resident_inputs_refresh_constants_and_refuse_without_reuse() {
    let card = Card::open(0).unwrap();
    let z = root();
    let input = z.input(resident::Ingress::Pressure(0), &Rat::zero());
    let constant = z.c(Rat::zero());
    assert_ne!(input.id, constant.id);
    input.at_most(&z.c(integer(8)));
    let output = vec![input.add(&z.c(integer(1))).add(&constant)];
    let p = z.program.borrow().lower(&output).unwrap();
    let mut stages = StageAccounting::default();
    let r = resident::ResidentArithmetic::new(&card, &p, &mut stages).unwrap();
    let values = |n| {
        vec![resident::WireIngress {
            slot: p.inputs[0].0,
            value: WireRatio {
                n: wire(&BigInt::from(n)).unwrap(),
                d: wire(&BigInt::one()).unwrap(),
            },
        }]
    };
    assert_eq!(
        r.execute(&card, &values(2), &mut stages).unwrap(),
        vec![integer(3)]
    );
    assert_eq!(
        r.execute(&card, &values(5), &mut stages).unwrap(),
        vec![integer(6)]
    );
    assert!(r.execute(&card, &values(9), &mut stages).is_err());
    assert!(r.execute(&card, &values(2), &mut stages).is_err());
    assert_eq!(stages.input_values_uploaded, 3);
}

#[test]
#[ignore = "requires an NVIDIA GPU and the single native lease"]
fn gpu_independent_physical_arithmetic_cohort_reuses_and_joins_refusal() {
    let card = Card::open(0).unwrap();
    let mut laws = Vec::new();
    for weight in [3, 7] {
        let z = root();
        let x = z.input(resident::Ingress::Pressure(0), &Rat::zero());
        x.at_most(&z.c(integer(10)));
        let outputs = vec![x.mul(&z.c(integer(weight)))];
        laws.push(z.program.borrow().lower(&outputs).unwrap());
    }
    let p = LoweredArithmetic::interconnect_independent(&laws.iter().collect::<Vec<_>>()).unwrap();
    assert_eq!(p.regions, 2);
    assert_eq!(
        p.layers[0].len(),
        laws[0].layers[0].len() + laws[1].layers[0].len()
    );
    let mut stages = StageAccounting::default();
    let r = resident::ResidentArithmetic::new(&card, &p, &mut stages).unwrap();
    let values = |xs: [i64; 2]| {
        p.inputs
            .iter()
            .zip(xs)
            .map(|((slot, _), n)| resident::WireIngress {
                slot: *slot,
                value: WireRatio {
                    n: wire(&BigInt::from(n)).unwrap(),
                    d: wire(&BigInt::one()).unwrap(),
                },
            })
            .collect::<Vec<_>>()
    };
    assert_eq!(
        r.execute(&card, &values([2, 5]), &mut stages).unwrap(),
        vec![integer(6), integer(35)]
    );
    assert_eq!(
        r.execute(&card, &values([4, 1]), &mut stages).unwrap(),
        vec![integer(12), integer(7)]
    );
    // One real numeric region refusal with no cohort result released.
    assert!(r.execute(&card, &values([2, 11]), &mut stages).is_err());
    assert!(r.execute(&card, &values([2, 5]), &mut stages).is_err());
}
