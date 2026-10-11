//! **The irreducible factors of a rational polynomial over `ℚ`, with their multiplicities.**
//!
//! [definition; agent-inferred, October 11] A polynomial's lines over `ℚ` are its irreducible
//! factors: `p = c · ∏_k p_k^(e_k)`, each `p_k` monic and irreducible over `ℚ`. They are what a
//! receiver can name without leaving the rational chart: every root of `p_k` is conjugate to every
//! other, so no rational reading separates them, and two different factors share no root. The
//! squarefree decomposition ([`RationalPolynomial::squarefree_decomposition`]) groups the factors by
//! multiplicity but merges distinct lines of equal multiplicity (`(s² + 1)(s² + 4)` is one squarefree
//! block); this owner separates them. The consumer is `receiver::globe`, whose interior modes are
//! the irreducible factors of `det(sI − A)`.
//!
//! [proved-standard] **The construction (Zassenhaus).** Each squarefree block `V` is cleared to its
//! primitive integer form `F` of degree `n` and leading coefficient `c`, and:
//!
//! 1. **A prime chart.** The first prime `p` with `p ∤ c` and `F mod p` squarefree. Every refused
//!    prime divides the nonzero integer `c · disc(F)`, so at most `bits(c · disc F)` primes are refused;
//!    that count is the derived guard, not a budget.
//! 2. **Berlekamp's split mod `p`.** The `g` with `g^p ≡ g mod F̄` form the kernel of `Q − I`,
//!    `Q_(ij) = [x^j] x^(ip) mod F̄`; its dimension is the number of irreducible factors of `F̄`, and
//!    `gcd(g, v − a)` over `a ∈ 𝔽_p` splits them.
//! 3. **Hensel's lift** to `p^k > 2B` by the linear two-factor step over a split tree: with
//!    `sG + tH ≡ 1 (mod p)` and `F − GH = p^j e`, `(q, a) = divmod(t e, G)`, `b = s e + q H` give
//!    `F ≡ (G + p^j a)(H + p^j b) (mod p^(j+1))`, `G` kept monic.
//! 4. **Recombination.** Subsets of the lifted factors in increasing size: `c · ∏_S g_i` in the
//!    symmetric residues mod `p^k`, made primitive, is a factor exactly when it divides `F` over `ℚ`.
//!    `B = |c| · 2^n · ‖F‖₁` bounds every coefficient of `c·G/lc(G)` for a factor `G` of `F` (Mignotte:
//!    `‖G‖_∞ ≤ 2^(deg G) ‖F‖₂ ≤ 2^n ‖F‖₁`), so a true factor is recovered exactly from its residues and
//!    a recombination that divides no subset of size below `|S|` proves the remainder irreducible.
//!
//! The recombination is exponential in the number of modular factors in the worst case (the
//! Swinnerton-Dyer family); the receivers' interiors read here are small, and no limit is imposed.
//! The return is certified by the exact product `c · ∏ p_k^(e_k) = p`, checked before it leaves.

use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};

use super::{
    ExactPolynomialError, RationalPolynomial, floor_mod, integer_discriminant, integer_gcd,
    inverse_mod_big, is_small_prime, residue_u64,
};
use crate::ratio::Rat;

/// [definition] **The irreducible factorization** `p = leading · ∏_k factor_k^(multiplicity_k)` over
/// `ℚ`: monic irreducible factors, pairwise distinct, ordered by degree and then by coefficients.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IrreducibleFactorization {
    /// The leading coefficient `c` of the factored polynomial.
    pub leading: Rat,
    /// `(p_k, e_k)`: each monic irreducible factor and its multiplicity.
    pub factors: Vec<(RationalPolynomial, u32)>,
}

impl IrreducibleFactorization {
    /// `c · ∏ p_k^(e_k)`, the polynomial the factorization names.
    pub fn product(&self) -> RationalPolynomial {
        self.factors.iter().fold(
            RationalPolynomial::constant(self.leading.clone()),
            |product, (factor, multiplicity)| {
                (0..*multiplicity).fold(product, |product, _| product.times(factor))
            },
        )
    }
}

/// [proved-standard] **The irreducible factors over `ℚ`** (module header). Refused for the zero
/// polynomial; a nonzero constant has no factors.
pub fn irreducible_factorization(
    polynomial: &RationalPolynomial,
) -> Result<IrreducibleFactorization, ExactPolynomialError> {
    let leading = polynomial
        .leading()
        .ok_or(ExactPolynomialError::ZeroPolynomial)?
        .clone();
    let mut factors = Vec::new();
    if polynomial.degree() != Some(0) {
        for (multiplicity, block) in polynomial.squarefree_decomposition()? {
            for factor in squarefree_factors(&block)? {
                factors.push((factor, multiplicity));
            }
        }
    }
    factors.sort_by(|(left, _), (right, _)| {
        left.degree()
            .cmp(&right.degree())
            .then_with(|| left.coefficients().cmp(right.coefficients()))
    });
    let factorization = IrreducibleFactorization { leading, factors };
    if &factorization.product() != polynomial {
        return Err(ExactPolynomialError::FactorizationCertificateFailure);
    }
    Ok(factorization)
}

/// The monic irreducible factors of a monic squarefree polynomial over `ℚ`.
fn squarefree_factors(
    block: &RationalPolynomial,
) -> Result<Vec<RationalPolynomial>, ExactPolynomialError> {
    let degree = block.degree().ok_or(ExactPolynomialError::ZeroPolynomial)?;
    if degree <= 1 {
        return Ok(vec![block.made_monic()]);
    }
    let primitive = block.primitive_integer_form()?.coefficients;
    let leading = primitive.last().cloned().ok_or(ExactPolynomialError::ZeroPolynomial)?;
    let prime = factor_prime(&primitive, &leading)?;
    let reduced: Vec<u64> = primitive.iter().map(|c| residue_u64(c, prime)).collect();
    let monic = fp_monic(&reduced, prime);
    let modular = berlekamp(&monic, prime);
    if modular.len() == 1 {
        return Ok(vec![block.made_monic()]);
    }
    // Mignotte: every coefficient of `c·G/lc(G)` for a factor `G` lies in `[−B, B]`.
    let norm: BigInt = primitive.iter().map(Signed::abs).sum();
    let bound = leading.abs() * (BigInt::one() << degree) * norm;
    let modulus_prime = BigInt::from(prime);
    let mut exponent = 1u32;
    let mut modulus = modulus_prime.clone();
    while modulus <= BigInt::from(2) * &bound {
        modulus *= &modulus_prime;
        exponent += 1;
    }
    let lifted = hensel_lift(&primitive, &modular, prime, exponent)?;
    let found = recombine(&primitive, lifted, &modulus)?;
    Ok(found
        .iter()
        .map(|factor| RationalPolynomial::from_integers(factor).made_monic())
        .collect())
}

/// The first prime `p ∤ c` at which `F mod p` stays squarefree (module header, step 1).
fn factor_prime(primitive: &[BigInt], leading: &BigInt) -> Result<u64, ExactPolynomialError> {
    let integer = crate::ratio::algebraic::IntegerPolynomial::new(primitive.to_vec())?;
    let (discriminant, _) = integer_discriminant(&integer)?;
    let refusable = (leading * discriminant).abs();
    if refusable.is_zero() {
        return Err(ExactPolynomialError::VanishingDiscriminant);
    }
    let ceiling = refusable.bits() + 1;
    let mut prime = 1u64;
    for _ in 0..=ceiling {
        prime += 1;
        while !is_small_prime(prime) {
            prime += 1;
        }
        if residue_u64(leading, prime) == 0 {
            continue;
        }
        let reduced: Vec<u64> = primitive.iter().map(|c| residue_u64(c, prime)).collect();
        let reduced = fp_trim(reduced);
        let derivative = fp_derivative(&reduced, prime);
        if fp_degree(&fp_gcd(&reduced, &derivative, prime)) == Some(0) {
            return Ok(prime);
        }
    }
    Err(ExactPolynomialError::FactorPrimesExhausted { ceiling })
}

// -----------------------------------------------------------------------------------------------
// 𝔽_p[x], coefficients ascending, trimmed, `p` a small prime

fn fp_trim(mut value: Vec<u64>) -> Vec<u64> {
    while value.last() == Some(&0) {
        value.pop();
    }
    value
}

fn fp_degree(value: &[u64]) -> Option<usize> {
    value.len().checked_sub(1)
}

fn mul_mod(left: u64, right: u64, prime: u64) -> u64 {
    ((u128::from(left) * u128::from(right)) % u128::from(prime)) as u64
}

fn fp_inverse(value: u64, prime: u64) -> u64 {
    // Fermat: value^(p−2).
    let (mut base, mut exponent, mut accumulated) = (value % prime, prime - 2, 1u64);
    while exponent > 0 {
        if exponent & 1 == 1 {
            accumulated = mul_mod(accumulated, base, prime);
        }
        base = mul_mod(base, base, prime);
        exponent >>= 1;
    }
    accumulated
}

fn fp_add(left: &[u64], right: &[u64], prime: u64) -> Vec<u64> {
    let extent = left.len().max(right.len());
    fp_trim(
        (0..extent)
            .map(|i| (left.get(i).copied().unwrap_or(0) + right.get(i).copied().unwrap_or(0)) % prime)
            .collect(),
    )
}

fn fp_sub(left: &[u64], right: &[u64], prime: u64) -> Vec<u64> {
    let extent = left.len().max(right.len());
    fp_trim(
        (0..extent)
            .map(|i| {
                (left.get(i).copied().unwrap_or(0) + prime - right.get(i).copied().unwrap_or(0))
                    % prime
            })
            .collect(),
    )
}

fn fp_mul(left: &[u64], right: &[u64], prime: u64) -> Vec<u64> {
    if left.is_empty() || right.is_empty() {
        return Vec::new();
    }
    let mut out = vec![0u64; left.len() + right.len() - 1];
    for (i, a) in left.iter().enumerate() {
        for (j, b) in right.iter().enumerate() {
            out[i + j] = (out[i + j] + mul_mod(*a, *b, prime)) % prime;
        }
    }
    fp_trim(out)
}

fn fp_scale(value: &[u64], factor: u64, prime: u64) -> Vec<u64> {
    fp_trim(value.iter().map(|c| mul_mod(*c, factor, prime)).collect())
}

fn fp_monic(value: &[u64], prime: u64) -> Vec<u64> {
    let value = fp_trim(value.to_vec());
    match value.last() {
        Some(&leading) => fp_scale(&value, fp_inverse(leading, prime), prime),
        None => value,
    }
}

/// Euclidean division in `𝔽_p[x]` by a nonzero divisor.
fn fp_divrem(dividend: &[u64], divisor: &[u64], prime: u64) -> (Vec<u64>, Vec<u64>) {
    let divisor = fp_trim(divisor.to_vec());
    let degree = divisor.len() - 1;
    let inverse = fp_inverse(divisor[degree], prime);
    let mut remainder = fp_trim(dividend.to_vec());
    let mut quotient = vec![0u64; remainder.len().saturating_sub(degree)];
    while remainder.len() > degree {
        let shift = remainder.len() - 1 - degree;
        let factor = mul_mod(remainder[remainder.len() - 1], inverse, prime);
        quotient[shift] = factor;
        for (k, c) in divisor.iter().enumerate() {
            let product = mul_mod(factor, *c, prime);
            remainder[shift + k] = (remainder[shift + k] + prime - product) % prime;
        }
        remainder = fp_trim(remainder);
    }
    (fp_trim(quotient), remainder)
}

/// The monic gcd in `𝔽_p[x]`.
fn fp_gcd(left: &[u64], right: &[u64], prime: u64) -> Vec<u64> {
    let (mut a, mut b) = (fp_trim(left.to_vec()), fp_trim(right.to_vec()));
    while !b.is_empty() {
        let (_, r) = fp_divrem(&a, &b, prime);
        a = b;
        b = r;
    }
    fp_monic(&a, prime)
}

/// `(g, s, t)` with `s·left + t·right = g` monic, in `𝔽_p[x]`.
fn fp_bezout(left: &[u64], right: &[u64], prime: u64) -> (Vec<u64>, Vec<u64>, Vec<u64>) {
    let (mut r0, mut r1) = (fp_trim(left.to_vec()), fp_trim(right.to_vec()));
    let (mut s0, mut s1) = (vec![1u64], Vec::new());
    let (mut t0, mut t1) = (Vec::new(), vec![1u64]);
    while !r1.is_empty() {
        let (q, r) = fp_divrem(&r0, &r1, prime);
        let s = fp_sub(&s0, &fp_mul(&q, &s1, prime), prime);
        let t = fp_sub(&t0, &fp_mul(&q, &t1, prime), prime);
        r0 = std::mem::replace(&mut r1, r);
        s0 = std::mem::replace(&mut s1, s);
        t0 = std::mem::replace(&mut t1, t);
    }
    let inverse = r0.last().map_or(1, |&leading| fp_inverse(leading, prime));
    (
        fp_scale(&r0, inverse, prime),
        fp_scale(&s0, inverse, prime),
        fp_scale(&t0, inverse, prime),
    )
}

fn fp_derivative(value: &[u64], prime: u64) -> Vec<u64> {
    fp_trim(
        value
            .iter()
            .enumerate()
            .skip(1)
            .map(|(k, c)| mul_mod(*c, (k as u64) % prime, prime))
            .collect(),
    )
}

/// `base^exponent mod modulus` in `𝔽_p[x]`.
fn fp_power_mod(base: &[u64], mut exponent: u64, modulus: &[u64], prime: u64) -> Vec<u64> {
    let mut standing = fp_divrem(base, modulus, prime).1;
    let mut accumulated = fp_divrem(&[1], modulus, prime).1;
    while exponent > 0 {
        if exponent & 1 == 1 {
            accumulated = fp_divrem(&fp_mul(&accumulated, &standing, prime), modulus, prime).1;
        }
        standing = fp_divrem(&fp_mul(&standing, &standing, prime), modulus, prime).1;
        exponent >>= 1;
    }
    accumulated
}

/// The kernel of an `rows × columns` matrix over `𝔽_p`, by reduced row echelon form.
fn fp_kernel(mut matrix: Vec<Vec<u64>>, columns: usize, prime: u64) -> Vec<Vec<u64>> {
    let mut pivots = Vec::new();
    let mut row = 0;
    for column in 0..columns {
        let Some(found) = (row..matrix.len()).find(|&r| matrix[r][column] != 0) else {
            continue;
        };
        matrix.swap(row, found);
        let inverse = fp_inverse(matrix[row][column], prime);
        for entry in matrix[row].iter_mut() {
            *entry = mul_mod(*entry, inverse, prime);
        }
        let pivot_row = matrix[row].clone();
        for (other, entries) in matrix.iter_mut().enumerate() {
            if other != row && entries[column] != 0 {
                let factor = entries[column];
                for (entry, pivot) in entries.iter_mut().zip(&pivot_row) {
                    *entry = (*entry + prime - mul_mod(factor, *pivot, prime)) % prime;
                }
            }
        }
        pivots.push(column);
        row += 1;
    }
    (0..columns)
        .filter(|column| !pivots.contains(column))
        .map(|free| {
            let mut vector = vec![0u64; columns];
            vector[free] = 1;
            for (r, &pivot) in pivots.iter().enumerate() {
                vector[pivot] = (prime - matrix[r][free]) % prime;
            }
            vector
        })
        .collect()
}

/// Berlekamp's split of a monic squarefree `f` into its monic irreducible factors mod `p`.
fn berlekamp(monic: &[u64], prime: u64) -> Vec<Vec<u64>> {
    let degree = monic.len() - 1;
    if degree <= 1 {
        return vec![monic.to_vec()];
    }
    let frobenius = fp_power_mod(&[0, 1], prime, monic, prime);
    let mut rows = vec![vec![1u64]];
    for _ in 1..degree {
        let next = fp_divrem(&fp_mul(rows.last().expect("one row"), &frobenius, prime), monic, prime).1;
        rows.push(next);
    }
    // (Q − I)ᵀ: entry (j, i) = Q_(ij) − δ_(ij).
    let transposed: Vec<Vec<u64>> = (0..degree)
        .map(|j| {
            (0..degree)
                .map(|i| {
                    let q = rows[i].get(j).copied().unwrap_or(0);
                    if i == j { (q + prime - 1) % prime } else { q }
                })
                .collect()
        })
        .collect();
    let basis: Vec<Vec<u64>> = fp_kernel(transposed, degree, prime)
        .into_iter()
        .map(fp_trim)
        .filter(|v| v.len() > 1)
        .collect();
    let count = basis.len() + 1;
    let mut factors = vec![monic.to_vec()];
    for v in &basis {
        if factors.len() == count {
            break;
        }
        let mut next = Vec::new();
        for g in factors.drain(..) {
            let mut remaining = g;
            for shift in 0..prime {
                if remaining.len() <= 2 {
                    break;
                }
                let h = fp_gcd(&remaining, &fp_sub(v, &[shift], prime), prime);
                if h.len() > 1 && h.len() < remaining.len() {
                    remaining = fp_divrem(&remaining, &h, prime).0;
                    next.push(h);
                }
            }
            next.push(fp_monic(&remaining, prime));
        }
        factors = next;
    }
    factors
}

// -----------------------------------------------------------------------------------------------
// ℤ[x] lifted along p

fn int_trim(mut value: Vec<BigInt>) -> Vec<BigInt> {
    while value.last().is_some_and(Zero::is_zero) {
        value.pop();
    }
    value
}

fn int_mul(left: &[BigInt], right: &[BigInt]) -> Vec<BigInt> {
    if left.is_empty() || right.is_empty() {
        return Vec::new();
    }
    let mut out = vec![BigInt::zero(); left.len() + right.len() - 1];
    for (i, a) in left.iter().enumerate() {
        for (j, b) in right.iter().enumerate() {
            out[i + j] += a * b;
        }
    }
    int_trim(out)
}

fn lift_u64(value: &[u64]) -> Vec<BigInt> {
    value.iter().map(|c| BigInt::from(*c)).collect()
}

/// Lift `F ≡ G·H (mod p)`, `G` monic, `lc(H) = lc(F)`, to `F ≡ G·H (mod p^k)` (module header, step 3).
fn lift_pair(
    target: &[BigInt],
    left: &[u64],
    right: &[u64],
    prime: u64,
    exponent: u32,
) -> Result<(Vec<BigInt>, Vec<BigInt>), ExactPolynomialError> {
    let (gcd, s, t) = fp_bezout(left, right, prime);
    if gcd != vec![1] {
        return Err(ExactPolynomialError::FactorizationCertificateFailure);
    }
    let leading = target.last().cloned().ok_or(ExactPolynomialError::ZeroPolynomial)?;
    let mut g = lift_u64(left);
    let mut h = lift_u64(right);
    if let Some(last) = h.last_mut() {
        *last = leading;
    }
    let p = BigInt::from(prime);
    let mut power = p.clone();
    for _ in 1..exponent {
        let product = int_mul(&g, &h);
        let extent = target.len().max(product.len());
        let mut e = Vec::with_capacity(extent);
        for k in 0..extent {
            let difference = target.get(k).cloned().unwrap_or_default()
                - product.get(k).cloned().unwrap_or_default();
            if !(&difference % &power).is_zero() {
                return Err(ExactPolynomialError::FactorizationCertificateFailure);
            }
            e.push(residue_u64(&(difference / &power), prime));
        }
        let e = fp_trim(e);
        let (q, a) = fp_divrem(&fp_mul(&t, &e, prime), left, prime);
        let b = fp_add(&fp_mul(&s, &e, prime), &fp_mul(&q, right, prime), prime);
        if b.len() >= h.len() {
            return Err(ExactPolynomialError::FactorizationCertificateFailure);
        }
        for (k, c) in a.iter().enumerate() {
            g[k] += &power * BigInt::from(*c);
        }
        for (k, c) in b.iter().enumerate() {
            h[k] += &power * BigInt::from(*c);
        }
        power *= &p;
    }
    Ok((g, h))
}

/// The monic lifts mod `p^k` of the modular factors, over a split tree.
fn hensel_lift(
    target: &[BigInt],
    factors: &[Vec<u64>],
    prime: u64,
    exponent: u32,
) -> Result<Vec<Vec<BigInt>>, ExactPolynomialError> {
    let modulus = BigInt::from(prime).pow(exponent);
    if factors.len() == 1 {
        let leading = target.last().ok_or(ExactPolynomialError::ZeroPolynomial)?;
        let inverse = inverse_mod_big(leading, &modulus)
            .ok_or(ExactPolynomialError::FactorizationCertificateFailure)?;
        return Ok(vec![
            target
                .iter()
                .map(|c| floor_mod(&(c * &inverse), &modulus))
                .collect(),
        ]);
    }
    let middle = factors.len() / 2;
    let product = |part: &[Vec<u64>]| {
        part.iter()
            .fold(vec![1u64], |accumulated, factor| fp_mul(&accumulated, factor, prime))
    };
    let leading = residue_u64(
        target.last().ok_or(ExactPolynomialError::ZeroPolynomial)?,
        prime,
    );
    let left = product(&factors[..middle]);
    let right = fp_scale(&product(&factors[middle..]), leading, prime);
    let (g, h) = lift_pair(target, &left, &right, prime, exponent)?;
    let mut lifted = hensel_lift(&g, &factors[..middle], prime, exponent)?;
    lifted.extend(hensel_lift(&h, &factors[middle..], prime, exponent)?);
    Ok(lifted)
}

/// The primitive integer form with a positive leading coefficient.
fn primitive(value: Vec<BigInt>) -> Vec<BigInt> {
    let value = int_trim(value);
    let content = value
        .iter()
        .filter(|c| !c.is_zero())
        .map(Signed::abs)
        .reduce(|a, b| integer_gcd(&a, &b))
        .unwrap_or_else(BigInt::one);
    let sign = if value.last().is_some_and(Signed::is_negative) {
        -BigInt::one()
    } else {
        BigInt::one()
    };
    value.into_iter().map(|c| c * &sign / &content).collect()
}

/// Zassenhaus's recombination (module header, step 4): the integer factors of `F`.
fn recombine(
    target: &[BigInt],
    mut lifted: Vec<Vec<BigInt>>,
    modulus: &BigInt,
) -> Result<Vec<Vec<BigInt>>, ExactPolynomialError> {
    let half = modulus / BigInt::from(2);
    let symmetric = |value: BigInt| -> BigInt {
        let value = floor_mod(&value, modulus);
        if value > half { value - modulus } else { value }
    };
    let mut remaining = target.to_vec();
    let mut found = Vec::new();
    let mut size = 1usize;
    'sizes: while 2 * size <= lifted.len() {
        let mut subset: Vec<usize> = (0..size).collect();
        loop {
            let leading = remaining.last().cloned().ok_or(ExactPolynomialError::ZeroPolynomial)?;
            let product = subset
                .iter()
                .fold(vec![leading], |accumulated, &i| int_mul(&accumulated, &lifted[i]));
            let candidate = primitive(product.into_iter().map(symmetric).collect());
            let over_q = RationalPolynomial::from_integers(&candidate);
            let whole = RationalPolynomial::from_integers(&remaining);
            let (quotient, rest) = whole.divided_by(&over_q)?;
            if rest.is_zero() && candidate.len() > 1 {
                found.push(candidate);
                remaining = quotient.primitive_integer_form()?.coefficients;
                for &i in subset.iter().rev() {
                    lifted.remove(i);
                }
                continue 'sizes;
            }
            // The next subset of this size, in lexicographic order.
            let mut position = size;
            while position > 0 && subset[position - 1] == lifted.len() - size + position - 1 {
                position -= 1;
            }
            if position == 0 {
                break;
            }
            subset[position - 1] += 1;
            for k in position..size {
                subset[k] = subset[k - 1] + 1;
            }
        }
        size += 1;
    }
    if remaining.len() > 1 {
        found.push(remaining);
    }
    Ok(found)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ratio::integer;

    fn poly(coefficients: &[i64]) -> RationalPolynomial {
        RationalPolynomial::new(coefficients.iter().map(|c| integer(*c)).collect())
    }

    fn factors(coefficients: &[i64]) -> Vec<(Vec<i64>, u32)> {
        irreducible_factorization(&poly(coefficients))
            .expect("factored")
            .factors
            .into_iter()
            .map(|(factor, multiplicity)| {
                (
                    factor
                        .coefficients()
                        .iter()
                        .map(|c| i64::try_from(c.to_integer()).expect("small"))
                        .collect(),
                    multiplicity,
                )
            })
            .collect()
    }

    /// **Distinct lines of equal multiplicity are separated.** `(s² + 1)(s² + 4)(s² + 9)` is one
    /// squarefree block and three irreducible factors over `ℚ`; the squared factor keeps its index.
    #[test]
    fn the_squarefree_block_of_three_lines_splits_into_its_irreducible_factors() {
        // (s² + 1)(s² + 4)(s² + 9) = s⁶ + 14s⁴ + 49s² + 36.
        assert_eq!(
            factors(&[36, 0, 49, 0, 14, 0, 1]),
            vec![(vec![1, 0, 1], 1), (vec![4, 0, 1], 1), (vec![9, 0, 1], 1)]
        );
        // (s − 1)²(s² − 2)(s² + s + 1), times 3.
        let product = poly(&[-1, 1])
            .times(&poly(&[-1, 1]))
            .times(&poly(&[-2, 0, 1]))
            .times(&poly(&[1, 1, 1]))
            .scaled(&integer(3));
        let factorization = irreducible_factorization(&product).expect("factored");
        assert_eq!(factorization.leading, integer(3));
        assert_eq!(
            factorization.factors,
            vec![(poly(&[-1, 1]), 2), (poly(&[-2, 0, 1]), 1), (poly(&[1, 1, 1]), 1)]
        );
    }

    /// **An irreducible polynomial that splits modulo every prime is recombined, not split.**
    /// `s⁴ + 1` is irreducible over `ℚ` and reducible mod every prime, so the return rests on the
    /// recombination's exhaustion; `s⁴ − 10s² + 1` (the minimal polynomial of `√2 + √3`) likewise.
    #[test]
    fn a_polynomial_reducible_at_every_prime_stays_irreducible_over_q() {
        assert_eq!(factors(&[1, 0, 0, 0, 1]), vec![(vec![1, 0, 0, 0, 1], 1)]);
        assert_eq!(factors(&[1, 0, -10, 0, 1]), vec![(vec![1, 0, -10, 0, 1], 1)]);
        // (s⁴ + 1)(s⁴ − 10s² + 1): two such lines, each recovered whole.
        let product = poly(&[1, 0, 0, 0, 1]).times(&poly(&[1, 0, -10, 0, 1]));
        let factorization = irreducible_factorization(&product).expect("factored");
        assert_eq!(
            factorization.factors,
            vec![(poly(&[1, 0, -10, 0, 1]), 1), (poly(&[1, 0, 0, 0, 1]), 1)]
        );
    }

    /// Rational coefficients and a non-monic leading coefficient: `(2s − 1)(3s² + 1)/6`.
    #[test]
    fn rational_coefficients_factor_with_their_leading_coefficient_kept() {
        let product = RationalPolynomial::new(vec![crate::ratio::rat(-1, 2), integer(1)])
            .times(&RationalPolynomial::new(vec![crate::ratio::rat(1, 3), integer(0), integer(1)]));
        let factorization = irreducible_factorization(&product).expect("factored");
        assert_eq!(factorization.leading, integer(1));
        assert_eq!(factorization.factors.len(), 2);
        assert_eq!(factorization.product(), product);
        assert!(irreducible_factorization(&RationalPolynomial::zero()).is_err());
        assert!(irreducible_factorization(&poly(&[5])).expect("constant").factors.is_empty());
    }
}
