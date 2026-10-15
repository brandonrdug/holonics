//! Exact addition in the canonical rational carrier, without redundant reduction.
//!
//! `Rat` is a reduced pair with positive denominator. For a/b+c/d, let
//! g=gcd(b,d), b'=b/g, d'=d/g and t=a*d'+c*b'. Since gcd(b',d')=1
//! and the input pairs are reduced, t is coprime to both b' and d'. Thus
//! gcd(t,lcm(b,d))=gcd(t,g): reduce only against the common denominator
//! factor, not against a newly materialized huge output denominator.
//!
//! This preserves every numerator/denominator bit of the canonical result.
//! It is not deferred normalization, an approximation, a carry release or
//! a public constructor for arbitrary unreduced integer pairs.

use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};

use super::{Rat, gcd};

/// Normalize one exact integer pair with the crate's existing Euclidean remainder owner.
///
/// This returns the same positive, coprime pair as `Rat::new`, including canonical zero
/// and negative denominators. It is not an unreduced or deferred rational carrier. The
/// native integral contractions already have the complete output pair; normalizing it
/// here avoids the general carrier's bit-at-a-time GCD on a wide dense denominator.
pub(crate) fn canonical_ratio(mut numerator: BigInt, mut denominator: BigInt) -> Rat {
    assert!(!denominator.is_zero(), "a rational denominator is nonzero");
    if numerator.is_zero() {
        return Rat::zero();
    }
    if denominator.is_negative() {
        numerator = -numerator;
        denominator = -denominator;
    }
    let denominator_twos = denominator.trailing_zeros().expect("a positive denominator");
    if denominator.bits() == denominator_twos + 1 {
        let cancel = numerator.trailing_zeros().expect("a nonzero numerator").min(denominator_twos);
        return Rat::new_raw(numerator >> cancel as usize, denominator >> cancel as usize);
    }
    let divisor = gcd(&numerator, &denominator);
    if divisor.is_one() {
        Rat::new_raw(numerator, denominator)
    } else {
        Rat::new_raw(numerator / &divisor, denominator / divisor)
    }
}

/// Add two canonical `Rat`s. Native carry and comparison owners supply reduced
/// updates, integer-split remainders and the actual declared target covector.
pub(crate) fn add_canonical(left: &Rat, right: &Rat) -> Rat {
    // Keep the existing arithmetic behavior for a foreign raw denominator.
    // Valid native ratios already have positive denominators by construction.
    if !left.denom().is_positive() || !right.denom().is_positive() {
        return left + right;
    }
    if left.is_zero() {
        return right.clone();
    }
    if right.is_zero() {
        return left.clone();
    }
    if left.denom() == right.denom() {
        return canonical_ratio(left.numer() + right.numer(), left.denom().clone());
    }
    let common = gcd(left.denom(), right.denom());
    let left_denominator = left.denom() / &common;
    let right_denominator = right.denom() / &common;
    let numerator = left.numer() * &right_denominator + right.numer() * &left_denominator;
    if numerator.is_zero() {
        return Rat::zero();
    }
    let cancel = gcd(&numerator, &common);
    // The proof above establishes coprimality and the denominator is positive.
    Rat::new_raw(numerator / &cancel, left_denominator * (right.denom() / cancel))
}

#[cfg(test)]
mod tests {
    use super::*;
    use num_bigint::BigInt;
    use num_traits::One;

    fn same_pair(actual: &Rat, expected: &Rat) {
        assert_eq!((actual.numer(), actual.denom()), (expected.numer(), expected.denom()));
        assert!(actual.denom().is_positive());
        assert_eq!(gcd(actual.numer(), actual.denom()), BigInt::one());
    }

    #[test]
    fn normalization_response_integer_pairs_keep_sign_zero_and_all_common_factors() {
        for numerator in -12..=12 {
            for denominator in -12..=12 {
                if denominator == 0 { continue; }
                for factor in [1, 3, 32] {
                    let n = BigInt::from(numerator * factor);
                    let d = BigInt::from(denominator * factor);
                    same_pair(&canonical_ratio(n.clone(), d.clone()), &Rat::new(n, d));
                }
            }
        }
    }

    #[test]
    #[should_panic(expected = "a rational denominator is nonzero")]
    fn normalization_response_even_zero_has_no_zero_denominator() {
        canonical_ratio(BigInt::zero(), BigInt::zero());
    }

    #[test]
    fn normalization_response_wide_pairs_and_equal_denominator_addition_match_cost() {
        for width in [30_144usize, 119_111usize] {
            // Widths come from completed8464 metadata; these are synthetic integer pairs,
            // not private covectors. Both paths receive the identical unreduced operands.
            let d: BigInt = (BigInt::one() << width) + 43;
            let pairs: Vec<_> = (1..=8).map(|k| {
                let factor = BigInt::from(k * 15);
                ((&d - BigInt::from(k)) * &factor, &d * factor)
            }).collect();
            let start = std::time::Instant::now();
            let old: Vec<_> = pairs.iter().map(|(n,d)| Rat::new(n.clone(),d.clone())).collect();
            let old_ns = start.elapsed().as_nanos();
            let start = std::time::Instant::now();
            let new: Vec<_> = pairs.iter().map(|(n,d)| canonical_ratio(n.clone(),d.clone())).collect();
            let new_ns = start.elapsed().as_nanos();
            for (a,b) in new.iter().zip(&old) { same_pair(a,b); }
            let a = Rat::new(&d - 1, d.clone());
            let b = Rat::new(BigInt::one(), d.clone());
            same_pair(&add_canonical(&a,&b), &(&a+&b));
            same_pair(&add_canonical(&a,&(-&a)), &Rat::zero());
            eprintln!("response_normalization_operation kind=CanonicalPair synthetic_width={width} count=8 old_ns={old_ns} new_ns={new_ns} canonical_equal=true");
        }
    }

    #[test]
    fn normalization_response_integral_row_image_keeps_the_original_contraction_and_cost() {
        use crate::ratio::linear::vector::{integral, integer_dot, row_dot};
        let width=30_144usize;
        let d:BigInt=(BigInt::one()<<width)+43;
        let values=vec![&d-7,-&d+3,&d*2-5,BigInt::one()];
        let coefficient:BigInt=(BigInt::one()<<1295usize)+17;
        let rows:Vec<Vec<Rat>>=(0..16usize).map(|r| (0..4usize).map(|c| {
            let n:BigInt=(&coefficient>>c)*(BigInt::from(r)-7)+BigInt::from(c);
            canonical_ratio(n,BigInt::one()<<1282usize)
        }).collect()).collect();
        let encoded:Vec<_>=rows.iter().map(|row|integral(row)).collect();
        let start=std::time::Instant::now();
        let old:Vec<_>=encoded.iter().map(|(n,denominator)|
            Rat::new(integer_dot(n,&values),denominator*&d)).collect();
        let old_ns=start.elapsed().as_nanos();
        let start=std::time::Instant::now();
        let new:Vec<_>=rows.iter().map(|row|row_dot(row,&values,&d)).collect();
        let new_ns=start.elapsed().as_nanos();
        for (a,b) in new.iter().zip(&old) {same_pair(a,b);}
        eprintln!("response_normalization_operation kind=IntegralRow synthetic_width={width} count=16 old_ns={old_ns} new_ns={new_ns} canonical_equal=true");
    }

    fn check(left: &Rat, right: &Rat) {
        let actual = add_canonical(left, right);
        let reference = left + right;
        // Exact canonical parts, not only an order/decimal reading.
        assert_eq!(actual.numer(), reference.numer());
        assert_eq!(actual.denom(), reference.denom());
        assert!(actual.denom().is_positive());
        assert_eq!(gcd(actual.numer(), actual.denom()), BigInt::one());
    }

    #[test]
    fn signed_zero_shared_and_coprime_denominators_match_the_original_carrier() {
        for a in -4..=4 {
            for b in 1..=8 {
                let left = Rat::new(a.into(), b.into());
                for c in -4..=4 {
                    for d in 1..=8 {
                        check(&left, &Rat::new(c.into(), d.into()));
                    }
                }
            }
        }
    }

    #[test]
    fn unequal_wide_denominators_keep_exact_canonical_cancellation() {
        for width in [257usize, 4096usize] {
            let denominator: BigInt = (BigInt::one() << width) + 43;
            let numerator: BigInt = (BigInt::one() << (width - 3)) + 7;
            let wide = Rat::new(numerator, denominator.clone());
            for small in [Rat::new(1.into(), 15.into()), Rat::new((-7).into(), 21.into())] {
                check(&wide, &small);
                check(&small, &wide);
                check(&(-&wide), &small);
            }
            // Large shared factor and genuine cancellation against it.
            let left = Rat::new(1.into(), &denominator * 15);
            let right = Rat::new(1.into(), &denominator * 21);
            check(&left, &right);
            check(&left, &(-&left));
        }
    }
}
