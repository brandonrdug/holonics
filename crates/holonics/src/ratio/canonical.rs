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

use num_traits::{Signed, Zero};

use super::{Rat, gcd};

/// Add two canonical `Rat`s. The private native Map owner supplies updates
/// from rational arithmetic and remainders from its proved integer split.
pub(crate) fn add_canonical(left: &Rat, right: &Rat) -> Rat {
    // Keep the existing arithmetic behavior for a foreign raw denominator.
    // Valid native ratios already have positive denominators by construction.
    if !left.denom().is_positive() || !right.denom().is_positive()
        || left.denom() == right.denom()
    {
        return left + right;
    }
    if left.is_zero() {
        return right.clone();
    }
    if right.is_zero() {
        return left.clone();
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
