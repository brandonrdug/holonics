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
