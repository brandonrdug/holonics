//! **The word on declared lattices: certified inverse charts and carried transients** (the lattice word;
//! Lean `HNN/LatticeWord`).
//!
//! [definition] Every inverse the word executes is a **lattice chart** `X̂` on `2^(−L_c)ℤ`, carried
//! as the integer matrix `Q` of its coordinates ([`ChartWords`]: `X̂ = Q·2^(−L_c)`, signed 64-bit
//! words), with an exact **certificate** `δ = ‖1 − A X̂‖∞`, the largest absolute row sum of the right
//! residual, computed in integers and read as a ratio ([`certificate`]). The chart is refined by
//! rounded Newton–Schulz steps until `δ` is at most the declared target ([`refine`]):
//!
//! ```text
//! A = Ā/D                       the operator's integer coordinates over one positive denominator
//! P = Ā Q                       exact, scale 1/(D·2^L_c)
//! N = Q (2D·2^L_c·1 − P)        exact, scale 1/(D·2^(2L_c))       X(2 − AX), Lean `nsStep`
//! Q' = ⌊(2N + S)/(2S)⌋,  S = D·2^L_c          the nearest point of 2^(−L_c)ℤ, ties upward
//! δ' = max_i Σ_j |(S·1 − Ā Q')_ij| / S        the certificate, exact
//! ```
//!
//! The rounded step keeps the certificate below `δ² + ‖A‖∞·n·2^(−L_c)/2`
//! (`rounded_refinement_certificate`); for `δ ≤ c ≤ 1/2` and a rounding term at most `c/2` it never
//! grows past `c` (`roundedIter_certificate`). An epoch's read **warm-starts** from the chart the
//! last epoch left for the same operator, since a deposit moves `A` by `D_A` and the start's
//! residual grows by at most `‖D_A‖∞‖X̂‖∞` (`warm_start_certificate`); the warm start is taken when
//! that certificate is at most `1/2`, the certified regime ([`ChartStart::Warm`]).
//!
//! [definition; agent-inferred] **The cold start is Newton–Schulz from the scaled transpose**
//! `2^(−p)Aᵀ`, `2^p ≥ ‖A‖₁‖A‖∞` ([`ChartStart::Transpose`]), for the first chart of an operator and
//! for a warm start above `1/2`. Its right residual `1 − 2^(−p)AAᵀ` is symmetric with spectrum in
//! `[0, 1 − 2^(−p)σ_min²]`, and every operator the word inverts has `σ_min ≥ 1` by passivity (the
//! ring's `I − ½K` has symmetric part `1 + ½ffᵀ ⪰ 1`, the contact's `m ⪰ 1`), so it reaches the
//! certified regime in `p + ⌈log₂(1 + ⌈log₂ n⌉)⌉ + 1` steps, all in integers. The two other starts
//! are refused by the data: a scaled identity needs `‖1 − A‖∞ < 1`, which campaign 1's initial ring
//! element already breaks (its unit slices give `‖½K‖∞ = 9/8`), and a deposit moves campaign 1's
//! ring elements by 1.4 to 2.3 in the certificate's norm, outside the warm start's regime; one exact
//! inverse, rounded, certifies at the rounding term alone but costs 27.7 ms for the 26-wide ring
//! (measured on the standing real cut), so it is kept only as the fallback when the cold phase's
//! step bound passes ([`ChartStart::Exact`]; it exists for every operator the word admits,
//! `cayley_denominator_det_rat` for the ring, positive definiteness for the contact). A refinement
//! in the certified regime that does not lower the certificate is refused
//! ([`HnnError::ChartCertificate`]), never rounded.
//!
//! [definition; agent-inferred, October 12] **The step reads the operator on the chart's lattice when its exact step
//! outgrows the carrier** ([`refine`]). The step's integers live at scale `D·2^(2L_c)`, so an operator whose own
//! denominator `D` is finer than the chart's lattice (`D > 2^L_c`) can refuse the rounded step `N = Q(2S·1 − ĀQ)` while
//! its certificate `S·1 − ĀQ` still fits (the joined text field's audio resonator: a 61-bit `D` against `L_c = 38`,
//! measured October 12). The step is then taken with `B`, the operator's nearest point of `2^(−L_c)ℤ` (ties upward),
//! whose scale is `2^(2L_c) < D·2^L_c`: `1 − A·X(2 − BX) = (1 − AX)² + AX(B − A)X` (Lean
//! `lattice_read_refinement_residual`), so the certificate after the rounded step is at most
//! `δ² + ‖A‖∞‖X̂‖∞²‖B − A‖∞ + ‖A‖∞·n·2^(−L_c)/2` with `‖B − A‖∞ ≤ n·2^(−L_c)/2`
//! (`lattice_read_refinement_certificate`), the rounding's order. The certificate is always computed exactly
//! against `A`; in the certified phase every step must still lower it (the cold phase is bounded by its step count,
//! not by decrease). The step itself differs from the exact one by `X(A − B)X`, so the chart it accepts may differ
//! from the one an exact step would have reached: it is the same operator's chart, certified at the same target, not
//! the same entries. The exact step is taken whenever it fits (the card's realization,
//! `holonics-cuda::hnn::store`, runs the exact step only, so every word it runs keeps the same charts); an operator no
//! finer than the lattice has no lattice read, and its refusal stands. The steps taken this way are reported
//! ([`ChartReading::lattice_steps`]).
//!
//! [definition] **Integer products under the ℓ1 certificate** (the device's carrier,
//! `holonics-cuda::hnn::lattice`): a chart's coordinates are signed 64-bit words; each product
//! entry is a sum of 128-bit products, admitted only when its bound `Σ_j |q_ij x_j|` stays below
//! `2^127`, whatever its value, so the refusal depends on the exact terms alone
//! ([`HnnError::Carrier`]). Under that bound every partial sum, in any order, lies in
//! `(−2^127, 2^127)`, so the 128-bit ring read is the integer sum (Lean
//! `HNN/LatticeWord.{carrier_partial_sum, carrier_ring_read}`). An operand enters a product as its integral chart (integers over one
//! denominator, `crate::ratio::linear::vector::integral`): a carried transient on `2^(−L_w)ℤ` is
//! its coordinates over `2^(L_w)`.
//!
//! [definition] **Error feedback** ([`carry`], Lean `feedback_tick`): an image `y` plus the carried
//! remainder `r` splits at the nearest point of `2^(−L_w)ℤ`, ties upward, into the carried value `x`
//! and the next remainder, `x + r' = y + r` (the Ratio's `div_rem`, `hnn::Lattice::div_rem`). Over
//! a word, `Σ_t x_t + r_T = Σ_t y_t + r_0` (`feedback_accounting`), and the word releases `r_T`
//! at its end ([`Remainders`]).
//!
//! [definition; agent-inferred] **The declared precisions** ([`WordLattice::by_rule`]), from the
//! finest receiver grain `L_R`, the receiving fan-in `X_w = 2d_R` (the ℓ1 of the operand one read
//! sums, as for `R`'s `L_ℓ`), the widest local solve `w` and the word's junction steps `e_max`:
//!
//! ```text
//! δ = 2^(−D_c),  D_c = ⌈log₂(8 L_R X_w w e_max)⌉      the certificate's target
//! L_c = 2 D_c                                           the charts' lattice
//! L_w = ⌈log₂(4 L_R X_w e_max s)⌉,  s = 3               the transients' lattice
//! ```
//!
//! - Every inverse the word executes has `‖A⁻¹‖₂ ≤ 1` by passivity (the ring's `I − ½K` has
//!   symmetric part `1 + ½ffᵀ ⪰ 1`; the contact's `m = 1 + (G/2h)(2C + hD + ½h²K) ⪰ 1`), so
//!   `|A⁻¹_ij| ≤ 1` and `‖A⁻¹‖∞ ≤ w`. The executed solve deviates from the exact one by
//!   `‖(A⁻¹ − X̂)y‖∞ ≤ ‖A⁻¹‖∞ δ ‖y‖∞ ≤ w δ ‖y‖∞` (`A⁻¹ − X̂ = A⁻¹R`, the step of
//!   `inverse_chart_deviation`), at most `2wδ` on the element's unit-scale operand `2b + W_c c`;
//!   a read of `X_w` unit coefficients then moves by at most `2 X_w w δ` a tick, and over `e_max`
//!   ticks by at most `1/(4L_R)`. The adjoint's deviation is the same bound read on the ℓ1 side
//!   (`executed_adjoint_deviation`, `inverse_chart_adjoint_deviation`).
//! - `L_c = 2D_c` puts the rounding term `‖A‖∞ w 2^(−L_c)/2` at most `δ/2` whenever
//!   `‖A‖∞ w ≤ 2^(D_c)`, the hypothesis of `roundedIter_certificate` at `c = δ`; past it the
//!   refinement refuses.
//! - Each carried transient moves by less than one unit a split (`feedback_tick_deviation`), and a
//!   path crosses at most `s = 3` splits a tick ([`SPLITS`]: the junction's anchor, the contact's
//!   wave-coordinate solve `ζ/h`, then its decoded state `(u/(hG),w/G)` or arriving wave;
//!   the element's storage is the second on
//!   its own path), so a read moves by less than `3 X_w 2^(−L_w)` a tick and `1/(4L_R)` over the
//!   word.
//! - Together a read moves by less than `1/(2L_R)`, below the receiver's grain. The waves' unit
//!   scale and a non-expansive propagation of a deviation through the later ticks are the
//!   assumptions, as for `L_ℓ`; the counterfactual bound of the carried transient against the exact
//!   word's trajectory is owed in #62 (the Lean header's open item).
//!
//! Campaign 1 (`L_R = 16`, `X_w = 22`, `w = 26`, `e_max = 4`): `D_c = ⌈log₂ 292,864⌉ = 19`,
//! `L_c = 38`, `L_w = ⌈log₂ 16,896⌉ = 15`.
//!
//! | Lean (`HNN/LatticeWord`) | Rust |
//! |---|---|
//! | `nsStep`, `rounded_refinement_certificate`, `roundedIter_certificate`, `latticeChart` | [`refine`], [`newton_schulz_step`], [`ChartWords`] |
//! | `lattice_read_refinement_residual`, `lattice_read_refinement_certificate` | the lattice-read step in [`refine`] |
//! | `rowNorm` (the certificate), `warm_start_certificate`, `inverse_chart_deviation` | [`certificate`], [`Charts`] (the warm start), [`WordLattice::by_rule`] |
//! | `feedback_tick`, `feedback_accounting_zero`, `carried_word_accounting` | [`carry`], [`Remainders`] |
//! | `executed_adjoint_pairing`, `executed_adjoint_unique` | [`ChartWords::apply_transpose`] |
//! | `carrier_partial_sum`, `carrier_ring_read` | `certified_dot` (the ℓ1 certificate) |
//! | `foldl_certify`, `Reduction.{bound_eq, order_free, refused_iff, read_of_bound_lt}` | `certified_dot` (the certificate's order-free refusal) |
//!
//! [open] Owed in #62 (Lean): the scaled transpose's convergence (`σ_min ≥ 1` by passivity) is an
//! efficiency claim only, since every certificate is computed exactly and the exact inverse is the
//! fallback.

use std::collections::BTreeMap;

use num_bigint::BigInt;
use num_traits::{One, Signed, ToPrimitive, Zero};

use crate::hnn::HnnError;
use crate::hnn::constitution::Lattice;
use crate::ratio::Rat;
use crate::ratio::linear::ExactRatMatrix;
use crate::ratio::linear::vector::integral;

/// The ℓ1 certificate's bound: a sum of 128-bit products is admitted below `2^127`.
const CARRIER: u128 = 1 << 127;

// -------------------------------------------------------------------------------------------
// the declared precisions

/// [definition; agent-inferred] **The word's declared precisions** (module header): the charts'
/// lattice `L_c`, the certificate's target `δ = 2^(−D_c)` and the transients' lattice `L_w`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WordLattice {
    chart: u32,
    target: u32,
    transient: u32,
}

/// [definition; agent-inferred] **The most splits one path crosses in a tick**: the junction's
/// anchor, the contact's solved `ζ`, and the contact's state or arriving wave (module header).
pub const SPLITS: u64 = 3;

/// `⌈log₂ x⌉` of a positive integer (zero at one).
fn ceil_log2(x: u128) -> u32 {
    if x <= 1 {
        0
    } else {
        128 - (x - 1).leading_zeros()
    }
}

impl WordLattice {
    /// **The rule** (module header): from the finest receiver grain `L_R`, the receiving fan-in
    /// `X_w`, the widest local solve `w` and the junction steps `e_max`.
    pub fn by_rule(grain: u64, fan_in: u64, width: u64, steps: u64) -> Self {
        // A quarter of the grain over the word's reads: 4 L_R X_w e_max.
        let reach = 4u128
            .saturating_mul(u128::from(grain.max(1)))
            .saturating_mul(u128::from(fan_in.max(1)))
            .saturating_mul(u128::from(steps.max(1)));
        // The solve's deviation on its operand's scale, 2wδ.
        let target = ceil_log2(
            reach
                .saturating_mul(2)
                .saturating_mul(u128::from(width.max(1))),
        );
        Self {
            chart: 2 * target,
            target,
            transient: ceil_log2(reach.saturating_mul(u128::from(SPLITS))),
        }
    }

    /// Precisions as declared: `L_c`, `D_c`, `L_w`.
    pub const fn new(chart: u32, target: u32, transient: u32) -> Self {
        Self {
            chart,
            target,
            transient,
        }
    }

    /// `L_c`.
    pub fn chart_exponent(&self) -> u32 {
        self.chart
    }

    /// `D_c`: the target is `2^(−D_c)`.
    pub fn target_exponent(&self) -> u32 {
        self.target
    }

    /// `L_w`.
    pub fn transient_exponent(&self) -> u32 {
        self.transient
    }

    /// The charts' lattice `2^(−L_c)ℤ`.
    pub fn chart(&self) -> Lattice {
        Lattice::new(self.chart)
    }

    /// The transients' lattice `2^(−L_w)ℤ`.
    pub fn transient(&self) -> Lattice {
        Lattice::new(self.transient)
    }

    /// The certificate's target `δ = 2^(−D_c)`.
    pub fn target(&self) -> Rat {
        Rat::new(BigInt::one(), BigInt::one() << self.target as usize)
    }
}

// -------------------------------------------------------------------------------------------
// the chart

/// [definition] **A lattice chart's coordinates**: `rows × columns` signed 64-bit words `Q`,
/// row-major, the chart being `Q·2^(−exponent)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ChartWords {
    rows: usize,
    columns: usize,
    exponent: u32,
    words: Vec<i64>,
}

fn carrier(what: &'static str) -> HnnError {
    HnnError::Carrier { what }
}

/// An exact ratio as a signed 64-bit word, or the carrier's refusal.
fn word(value: &BigInt, what: &'static str) -> Result<i64, HnnError> {
    value.to_i64().ok_or_else(|| carrier(what))
}

/// **An operand's integral chart in the carrier**: its entries as signed 64-bit words over one
/// positive denominator, or the carrier's refusal.
fn operand(vector: &[Rat]) -> Result<(Vec<i64>, BigInt), HnnError> {
    let (numerators, denominator) = integral(vector);
    let words = numerators
        .iter()
        .map(|n| word(n, "an operand's coordinate beyond the 64-bit word"))
        .collect::<Result<Vec<i64>, HnnError>>()?;
    Ok((words, denominator))
}

/// `Σ_j q_j x_j` under the ℓ1 certificate: admitted when `Σ_j |q_j x_j| < 2^127`, so every partial
/// sum is a word of the carrier (`carrier_partial_sum`, `carrier_ring_read`). The running bound is
/// the certificate's left comb (`foldl_certify`): it refuses at the first prefix that reaches
/// `2^127`, which is exactly when the whole sum of magnitudes does, so its refusals are the card's
/// block tree's (`Reduction.order_free`, `Reduction.refused_iff`).
fn certified_dot(pairs: impl Iterator<Item = (i128, i128)>) -> Result<i128, HnnError> {
    let (mut bound, mut sum) = (0u128, 0i128);
    for (q, x) in pairs {
        if q == 0 || x == 0 {
            continue;
        }
        let magnitude = q
            .unsigned_abs()
            .checked_mul(x.unsigned_abs())
            .ok_or_else(|| carrier("a product's ℓ1 certificate at 2^127"))?;
        bound = bound
            .checked_add(magnitude)
            .filter(|b| *b < CARRIER)
            .ok_or_else(|| carrier("a product's ℓ1 certificate at 2^127"))?;
        // |sum| ≤ bound < 2^127: every partial sum is a word of the carrier.
        sum += q * x;
    }
    Ok(sum)
}

impl ChartWords {
    /// A chart from its coordinates, each refused past the 64-bit word. Public for a realization
    /// that refines the chart off the host and returns its coordinates.
    pub fn of_coordinates(
        rows: usize,
        columns: usize,
        exponent: u32,
        coordinates: &[BigInt],
    ) -> Result<Self, HnnError> {
        let words = coordinates
            .iter()
            .map(|q| word(q, "a chart coordinate beyond the 64-bit word"))
            .collect::<Result<Vec<i64>, HnnError>>()?;
        Ok(Self {
            rows,
            columns,
            exponent,
            words,
        })
    }

    /// **The lattice chart of an exact matrix** (Lean `latticeChart`): every entry at its nearest
    /// point of `2^(−exponent)ℤ`, ties upward.
    pub fn of_matrix(matrix: &ExactRatMatrix, exponent: u32) -> Result<Self, HnnError> {
        let lattice = Lattice::new(exponent);
        let coordinates: Vec<BigInt> = matrix
            .entries()
            .iter()
            .map(|entry| lattice.div_rem(entry).0)
            .collect();
        Self::of_coordinates(matrix.rows(), matrix.columns(), exponent, &coordinates)
    }

    pub fn rows(&self) -> usize {
        self.rows
    }

    pub fn columns(&self) -> usize {
        self.columns
    }

    /// The lattice exponent `L`: the chart is `Q·2^(−L)`.
    pub fn exponent(&self) -> u32 {
        self.exponent
    }

    /// The coordinates `Q`, row-major.
    pub fn words(&self) -> &[i64] {
        &self.words
    }

    fn scale(&self) -> BigInt {
        BigInt::one() << self.exponent as usize
    }

    /// The chart's entry `Q_ij·2^(−L)`, exactly.
    pub fn entry(&self, row: usize, column: usize) -> Rat {
        Rat::new(
            BigInt::from(self.words[row * self.columns + column]),
            self.scale(),
        )
    }

    /// The chart as an exact matrix.
    pub fn to_matrix(&self) -> Result<ExactRatMatrix, HnnError> {
        Ok(ExactRatMatrix::shaped(
            self.rows,
            self.columns,
            (0..self.rows)
                .map(|i| (0..self.columns).map(|j| self.entry(i, j)).collect())
                .collect(),
        )?)
    }

    /// The chart's bits: each word's magnitude bits and its sign, a reading.
    pub fn bits(&self) -> u64 {
        self.words
            .iter()
            .map(|w| u64::from(64 - w.unsigned_abs().leading_zeros()) + 1)
            .sum()
    }

    /// **`X̂ x`**, exactly: the operand's integral chart against the coordinates, each entry an
    /// integer sum under the ℓ1 certificate, read over `2^L · D`.
    pub fn apply(&self, vector: &[Rat]) -> Result<Vec<Rat>, HnnError> {
        if vector.len() != self.columns {
            return Err(HnnError::Shape {
                what: "a chart's operand",
                expected: self.columns,
                found: vector.len(),
            });
        }
        let (x, denominator) = operand(vector)?;
        let scale = self.scale() * denominator;
        (0..self.rows)
            .map(|i| {
                let row = &self.words[i * self.columns..(i + 1) * self.columns];
                let sum = certified_dot(
                    row.iter()
                        .zip(&x)
                        .map(|(q, x)| (i128::from(*q), i128::from(*x))),
                )?;
                Ok(Rat::new(BigInt::from(sum), scale.clone()))
            })
            .collect()
    }

    /// Host input composition through the SAME signed-64 chart and signed-128
    /// certified products. A positive common denominator and signed base-B limbs
    /// re-represent the input exactly; every limb is certified separately and all
    /// integer images recombine BEFORE decoding or any native split. The strict
    /// single-word [`Self::apply`] API and device domain remain unchanged.
    pub(crate) fn apply_factored(&self, vector: &[Rat]) -> Result<Vec<Rat>, HnnError> {
        self.apply_factored_on(vector, false)
    }

    /// The independently transposed composition of the same executed chart.
    pub(crate) fn apply_transpose_factored(&self, vector: &[Rat]) -> Result<Vec<Rat>, HnnError> {
        self.apply_factored_on(vector, true)
    }

    fn apply_factored_on(&self, vector: &[Rat], transposed: bool) -> Result<Vec<Rat>, HnnError> {
        let entries = self.rows.checked_mul(self.columns).ok_or(HnnError::CountOverflow)?;
        if self.words.len() != entries {
            return Err(HnnError::Shape { what: "a factored chart's complete coefficients",
                expected: entries, found: self.words.len() });
        }
        let strict = if transposed { self.apply_transpose(vector) } else { self.apply(vector) };
        match strict {
            Ok(image) => return Ok(image),
            Err(HnnError::Carrier { .. }) => {},
            Err(error) => return Err(error),
        }
        // Width is derived from BOTH actual row and column L1 sums. With b their
        // maximum bit-length and k<=127-b, sum |Q*d| < 2^(b+k) <= 2^127.
        // k<=63 also keeps signed digits in [-i64::MAX,i64::MAX]. No word cap moves.
        let mut largest = BigInt::zero();
        for i in 0..self.rows {
            let row: BigInt = self.words[i*self.columns..(i+1)*self.columns].iter()
                .map(|q| BigInt::from(*q).abs()).sum();
            largest = largest.max(row);
        }
        for j in 0..self.columns {
            let column: BigInt = (0..self.rows)
                .map(|i| BigInt::from(self.words[i*self.columns+j]).abs()).sum();
            largest = largest.max(column);
        }
        let width = u64::from(i128::BITS-1).saturating_sub(largest.bits())
            .min(u64::from(i64::BITS-1));
        if width == 0 { return Err(carrier("a chart has no admitted signed input limb")); }
        let (numerators, denominator) = integral(vector);
        let bits = numerators.iter().map(BigInt::bits).max().unwrap_or(0);
        let width = usize::try_from(width).map_err(|_| HnnError::CountOverflow)?;
        let bits = usize::try_from(bits).map_err(|_| HnnError::CountOverflow)?;
        let mask = (BigInt::one() << width) - BigInt::one();
        let out = if transposed { self.columns } else { self.rows };
        let mut sums = vec![BigInt::zero(); out];
        for offset in (0..bits).step_by(width) {
            // Abs magnitude plus sign terminates for negative integers, including -1.
            let digits = numerators.iter().map(|n| {
                let digit = ((n.abs() >> offset) & &mask).to_i64()
                    .ok_or_else(|| carrier("a derived input limb exceeds its signed word"))?;
                Ok(if n.is_negative() { -digit } else { digit })
            }).collect::<Result<Vec<_>, HnnError>>()?;
            for (i, total) in sums.iter_mut().enumerate() {
                let sum = certified_dot(digits.iter().enumerate().map(|(j,d)| {
                    let q = if transposed { self.words[j*self.columns+i] }
                        else { self.words[i*self.columns+j] };
                    (i128::from(q), i128::from(*d))
                }))?;
                *total += BigInt::from(sum) << offset;
            }
        }
        let denominator = self.scale() * denominator;
        Ok(sums.into_iter().map(|n| Rat::new(n, denominator.clone())).collect())
    }

    /// **`X̂ᵀ λ`**, exactly: the executed adjoint (Lean `executed_adjoint_unique`), each entry an
    /// integer sum under the ℓ1 certificate.
    pub fn apply_transpose(&self, vector: &[Rat]) -> Result<Vec<Rat>, HnnError> {
        if vector.len() != self.rows {
            return Err(HnnError::Shape {
                what: "a transposed chart's operand",
                expected: self.rows,
                found: vector.len(),
            });
        }
        let (x, denominator) = operand(vector)?;
        let scale = self.scale() * denominator;
        (0..self.columns)
            .map(|j| {
                let sum = certified_dot((0..self.rows).map(|i| {
                    (
                        i128::from(self.words[i * self.columns + j]),
                        i128::from(x[i]),
                    )
                }))?;
                Ok(Rat::new(BigInt::from(sum), scale.clone()))
            })
            .collect()
    }
}

// -------------------------------------------------------------------------------------------
// the operator in integers

/// A square operator `A = Ā/D` as its integer coordinates over one positive denominator.
struct Operator {
    n: usize,
    entries: Vec<i128>,
    denominator: i128,
}

impl Operator {
    fn of(matrix: &ExactRatMatrix) -> Result<Self, HnnError> {
        let (numerators, denominator) = integral(matrix.entries());
        let as_word = |value: &BigInt| {
            value
                .to_i128()
                .ok_or_else(|| carrier("an operator's coordinate beyond the 128-bit word"))
        };
        Ok(Self {
            n: matrix.rows(),
            entries: numerators.iter().map(as_word).collect::<Result<_, _>>()?,
            denominator: as_word(&denominator)?,
        })
    }

    /// **The operator read on the chart's lattice** `2^(−L_c)ℤ` (module header, "The step reads the operator on the
    /// chart's lattice"): each coordinate at its nearest lattice point, ties upward, over `2^L_c`. `None` when the
    /// operator is no finer than the lattice (`D ≤ 2^L_c`): its own step's scale is then no larger.
    fn on_lattice(&self, exponent: u32) -> Result<Option<Self>, HnnError> {
        let unit = BigInt::one() << exponent as usize;
        let denominator = BigInt::from(self.denominator);
        if denominator <= unit {
            return Ok(None);
        }
        let entries = self
            .entries
            .iter()
            .map(|&entry| {
                // ⌊(2t + D)/(2D)⌋, D > 0: the nearest integer to t/D, ties upward.
                let twice = (BigInt::from(entry) << (exponent as usize + 1)) + &denominator;
                let divisor = &denominator << 1usize;
                let mut rounded = &twice / &divisor;
                if (&twice % &divisor).is_negative() {
                    rounded -= 1;
                }
                rounded
                    .to_i128()
                    .ok_or_else(|| carrier("an operator's lattice coordinate beyond the 128-bit word"))
            })
            .collect::<Result<_, _>>()?;
        Ok(Some(Self {
            n: self.n,
            entries,
            denominator: unit
                .to_i128()
                .ok_or_else(|| carrier("the chart's lattice unit beyond the 128-bit word"))?,
        }))
    }

    /// `S = D·2^L`, the scale of `A X̂`.
    fn scale(&self, exponent: u32) -> Result<i128, HnnError> {
        1i128
            .checked_shl(exponent)
            .filter(|unit| *unit > 0)
            .and_then(|unit| unit.checked_mul(self.denominator))
            .ok_or_else(|| carrier("the certificate's scale D·2^L_c beyond the 128-bit word"))
    }

    /// `Ā Q`, each entry under the ℓ1 certificate.
    fn times(&self, chart: &ChartWords) -> Result<Vec<i128>, HnnError> {
        let n = self.n;
        let mut product = Vec::with_capacity(n * n);
        for i in 0..n {
            let row = &self.entries[i * n..(i + 1) * n];
            for j in 0..n {
                product.push(certified_dot(
                    (0..n).map(|k| (row[k], i128::from(chart.words[k * n + j]))),
                )?);
            }
        }
        Ok(product)
    }

    /// `S·1 − Ā Q` at scale `1/S`: the right residual's integer coordinates.
    fn residual(&self, chart: &ChartWords) -> Result<(Vec<i128>, i128), HnnError> {
        let scale = self.scale(chart.exponent)?;
        let mut residual = self.times(chart)?;
        for (index, entry) in residual.iter_mut().enumerate() {
            let diagonal = if index / self.n == index % self.n {
                scale
            } else {
                0
            };
            *entry = diagonal
                .checked_sub(*entry)
                .ok_or_else(|| carrier("a residual's coordinate beyond the 128-bit word"))?;
        }
        Ok((residual, scale))
    }
}

/// **The certificate** `δ = ‖1 − A X̂‖∞` (Lean `rowNorm`), exact: the largest absolute row sum of
/// the right residual's integer coordinates, over their scale.
fn certificate_of(operator: &Operator, chart: &ChartWords) -> Result<Rat, HnnError> {
    let (residual, scale) = operator.residual(chart)?;
    let n = operator.n;
    let mut largest = 0u128;
    for i in 0..n {
        let mut sum = 0u128;
        for entry in &residual[i * n..(i + 1) * n] {
            sum = sum
                .checked_add(entry.unsigned_abs())
                .ok_or_else(|| carrier("a certificate's row sum beyond the 128-bit word"))?;
        }
        largest = largest.max(sum);
    }
    Ok(Rat::new(BigInt::from(largest), BigInt::from(scale)))
}

/// **The certificate of a chart of `A⁻¹`**: `‖1 − A X̂‖∞`, exact.
pub fn certificate(matrix: &ExactRatMatrix, chart: &ChartWords) -> Result<Rat, HnnError> {
    certificate_of(&Operator::of(matrix)?, chart)
}

/// `⌊(2n + d)/(2d)⌋` for `d > 0`: the nearest integer to `n/d`, ties upward.
fn nearest(numerator: i128, denominator: i128) -> Result<i128, HnnError> {
    let twice = numerator
        .checked_mul(2)
        .and_then(|n| n.checked_add(denominator))
        .ok_or_else(|| carrier("a refinement's rounding beyond the 128-bit word"))?;
    let divisor = denominator
        .checked_mul(2)
        .ok_or_else(|| carrier("a refinement's rounding beyond the 128-bit word"))?;
    Ok(twice.div_euclid(divisor))
}

/// **One rounded Newton–Schulz step** (Lean `nsStep` then `latticeChart`): `X(2 − AX)` in integers
/// at scale `1/(D·2^(2L_c))`, rounded to `2^(−L_c)ℤ`, ties upward.
fn newton_schulz(operator: &Operator, chart: &ChartWords) -> Result<ChartWords, HnnError> {
    let n = operator.n;
    let (residual, scale) = operator.residual(chart)?;
    // 2S·1 − ĀQ = S·1 + (S·1 − ĀQ).
    let mut twice = residual;
    for i in 0..n {
        twice[i * n + i] = twice[i * n + i]
            .checked_add(scale)
            .ok_or_else(|| carrier("a refinement's coordinate beyond the 128-bit word"))?;
    }
    let mut words = Vec::with_capacity(n * n);
    for i in 0..n {
        let row = &chart.words[i * n..(i + 1) * n];
        for j in 0..n {
            let sum = certified_dot((0..n).map(|k| (i128::from(row[k]), twice[k * n + j])))?;
            let rounded = nearest(sum, scale)?;
            words.push(
                i64::try_from(rounded)
                    .map_err(|_| carrier("a chart coordinate beyond the 64-bit word"))?,
            );
        }
    }
    Ok(ChartWords {
        rows: n,
        columns: n,
        exponent: chart.exponent,
        words,
    })
}

/// **The refinement's step** (module header, "The step reads the operator on the chart's lattice"): the exact rounded
/// step, or, when the carrier refuses it and the operator has a lattice read, the rounded step through that read,
/// counted in `taken`. Any other refusal stands.
fn refinement_step(
    operator: &Operator,
    on_lattice: Option<&Operator>,
    chart: &ChartWords,
    taken: &mut u32,
) -> Result<ChartWords, HnnError> {
    match (newton_schulz(operator, chart), on_lattice) {
        (Err(HnnError::Carrier { .. }), Some(read)) => {
            *taken += 1;
            newton_schulz(read, chart)
        }
        (stepped, _) => stepped,
    }
}

/// **One rounded Newton–Schulz step** of a chart of `A⁻¹` (Lean `nsStep`, then `latticeChart`):
/// `X(2 − AX)` in integers, rounded to the chart's lattice, ties upward. The host's value of the
/// step a device kernel computes.
#[cfg(test)]
pub(crate) fn newton_schulz_step(
    matrix: &ExactRatMatrix,
    chart: &ChartWords,
) -> Result<ChartWords, HnnError> {
    newton_schulz(&Operator::of(matrix)?, chart)
}

/// [definition] **Where an epoch's refinement started**: the chart the last epoch left (warm),
/// Newton–Schulz from the scaled transpose `2^(−p)Aᵀ` (cold), or one exact inverse, rounded (the
/// fallback when neither reaches the certified regime).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ChartStart {
    /// No refinement was executed: a prepared cut reused this exact operator and solved
    /// chart's existing certificate. This is distinct from re-certifying a warm start.
    Reused,
    Warm,
    Transpose,
    Exact,
}

/// [definition] **What a chart's refinement reports**: the chart's key and width, its certificate
/// against the target, where it started, and the rounded Newton–Schulz steps it took in this
/// epoch's read (the cold start's included).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ChartReading {
    pub key: ChartKey,
    pub width: usize,
    pub certificate: Rat,
    pub target: Rat,
    pub steps: u32,
    /// Of those steps, the ones taken through the operator's lattice read (module header, "The step reads the
    /// operator on the chart's lattice"); zero wherever the exact step fits.
    pub lattice_steps: u32,
    pub start: ChartStart,
}

impl ChartReading {
    /// Read an unchanged prepared coefficient without charging its earlier construction
    /// again. The certificate and target belong to that identical operator/chart pair;
    /// no new Newton–Schulz step or warm-start certificate was computed here.
    pub(crate) fn reused(&self) -> Self {
        Self {
            steps: 0,
            lattice_steps: 0,
            start: ChartStart::Reused,
            ..self.clone()
        }
    }
}

/// [definition] **Which operator a chart inverts**: a ring's `I − ½K_r`, or a contact's `m_a` at the
/// carry `n_a` of its conductance (the contact's operator moves with `G_a = 2^(n_a) Y_a`, so each
/// carry keeps its own chart, moved only by deposits).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ChartKey {
    Ring(usize),
    Contact { contact: usize, carry: BigInt },
}

/// `⌈log₂(a/b)⌉` of a positive ratio of integers.
fn ceil_log2_ratio(numerator: &BigInt, denominator: &BigInt) -> i64 {
    // The least e with a ≤ b·2^e.
    let mut exponent = numerator.bits() as i64 - denominator.bits() as i64 - 1;
    let fits = |e: i64| {
        if e >= 0 {
            numerator <= &(denominator << e as usize)
        } else {
            (numerator << (-e) as usize) <= *denominator
        }
    };
    while !fits(exponent) {
        exponent += 1;
    }
    while fits(exponent - 1) {
        exponent -= 1;
    }
    exponent
}

impl Operator {
    /// **The scaled transpose** `2^(−p)Aᵀ` on the chart's lattice, with `2^p ≥ ‖A‖₁‖A‖∞ ≥ ‖A‖₂²`,
    /// and the cold phase's step bound `k = p + ⌈log₂(1 + ⌈log₂ n⌉)⌉ + 1`.
    ///
    /// [definition; agent-inferred] The right residual `1 − 2^(−p)AAᵀ` is symmetric with spectrum in
    /// `[0, 1 − 2^(−p)σ_min²]`, and every operator the word inverts has `σ_min ≥ 1` by passivity
    /// (module header), so `k` exact refinements leave `‖R_k‖₂ ≤ (1 − 2^(−p))^(2^k) ≤
    /// exp(−2^(k−p))` and `‖R_k‖∞ ≤ √n‖R_k‖₂ ≤ 1/2` once `2^(k−p) ≥ log₂(2√n)`; one step more
    /// absorbs the roundings (each at most `‖A‖∞ n 2^(−L_c)/2`).
    fn transpose_start(&self, exponent: u32) -> Result<(ChartWords, u32), HnnError> {
        let n = self.n;
        let (mut rows, mut columns) = (0u128, 0u128);
        for i in 0..n {
            let (mut row, mut column) = (0u128, 0u128);
            for j in 0..n {
                row = row.saturating_add(self.entries[i * n + j].unsigned_abs());
                column = column.saturating_add(self.entries[j * n + i].unsigned_abs());
            }
            rows = rows.max(row);
            columns = columns.max(column);
        }
        let product = BigInt::from(rows) * BigInt::from(columns);
        let square = BigInt::from(self.denominator) * BigInt::from(self.denominator);
        let power = ceil_log2_ratio(&product.max(BigInt::one()), &square).max(0) as u32;
        // (2^(−p)Aᵀ)_ij = Ā_ji 2^(L_c − p)/D, at its nearest lattice point, ties upward.
        let shift = i64::from(exponent) - i64::from(power);
        let mut words = Vec::with_capacity(n * n);
        for i in 0..n {
            for j in 0..n {
                let entry = BigInt::from(self.entries[j * n + i]);
                let (top, bottom) = if shift >= 0 {
                    (entry << shift as usize, BigInt::from(self.denominator))
                } else {
                    (entry, BigInt::from(self.denominator) << (-shift) as usize)
                };
                // ⌊(2t + b)/(2b)⌋, b > 0: the nearest integer to t/b, ties upward.
                let (twice, divisor) = ((&top << 1usize) + &bottom, &bottom << 1usize);
                let mut rounded = &twice / &divisor;
                if (&twice % &divisor).is_negative() {
                    rounded -= 1;
                }
                words.push(word(&rounded, "a chart coordinate beyond the 64-bit word")?);
            }
        }
        // k = p + ⌈log₂(1 + ⌈log₂ n⌉)⌉ + 1.
        let width_bits = u64::from(ceil_log2(n.max(1) as u128));
        let bound = power + ceil_log2(u128::from(1 + width_bits)) + 1;
        Ok((
            ChartWords {
                rows: n,
                columns: n,
                exponent,
                words,
            },
            bound,
        ))
    }
}

/// **The cold start of a chart of `A⁻¹`**: the scaled transpose `2^(−p)Aᵀ` on the chart's lattice
/// `2^(−exponent)ℤ` and the cold phase's step bound `p + ⌈log₂(1 + ⌈log₂ n⌉)⌉ + 1` ([`refine`]'s
/// own start). Public for a realization that refines the chart off the host from the same start.
pub fn transpose_start(
    matrix: &ExactRatMatrix,
    exponent: u32,
) -> Result<(ChartWords, u32), HnnError> {
    Operator::of(matrix)?.transpose_start(exponent)
}

/// **Refine a chart of `A⁻¹` to the declared target** (module header): warm-started from `start`
/// when it has the operator's shape and lattice and its certificate is at most `1/2` (the
/// certified regime, `roundedIter_certificate` at `c = 1/2`); otherwise cold, by rounded
/// Newton–Schulz steps from the scaled transpose until the certificate is at most `1/2`
/// (the scaled transpose's step bound); and if that bound passes, from one exact inverse,
/// rounded. Then rounded Newton–Schulz steps until the certificate is at most `δ`, each lowering
/// it; a step that does not is refused.
pub fn refine(
    key: ChartKey,
    matrix: &ExactRatMatrix,
    start: Option<&ChartWords>,
    lattice: &WordLattice,
) -> Result<(ChartWords, ChartReading), HnnError> {
    let n = matrix.rows();
    let exponent = lattice.chart_exponent();
    let operator = Operator::of(matrix)?;
    let on_lattice = operator.on_lattice(exponent)?;
    let mut lattice_steps = 0u32;
    let target = lattice.target();
    let half = Rat::new(BigInt::one(), BigInt::from(2));
    let warm = start
        .filter(|chart| chart.rows == n && chart.columns == n && chart.exponent == exponent)
        .map(|chart| certificate_of(&operator, chart).map(|delta| (chart.clone(), delta)))
        .transpose()?
        .filter(|(_, delta)| *delta <= half);
    let mut steps = 0u32;
    let (mut chart, mut delta, begun) = match warm {
        Some((chart, delta)) => (chart, delta, ChartStart::Warm),
        None => {
            let (mut chart, bound) = operator.transpose_start(exponent)?;
            let mut delta = certificate_of(&operator, &chart)?;
            while delta > half && steps < bound {
                chart = refinement_step(&operator, on_lattice.as_ref(), &chart, &mut lattice_steps)?;
                delta = certificate_of(&operator, &chart)?;
                steps += 1;
            }
            if delta <= half {
                (chart, delta, ChartStart::Transpose)
            } else {
                let chart = ChartWords::of_matrix(&matrix.inverse()?, exponent)?;
                let delta = certificate_of(&operator, &chart)?;
                (chart, delta, ChartStart::Exact)
            }
        }
    };
    while delta > target {
        let next = refinement_step(&operator, on_lattice.as_ref(), &chart, &mut lattice_steps)?;
        let next_delta = certificate_of(&operator, &next)?;
        if next_delta >= delta {
            return Err(HnnError::ChartCertificate {
                chart: key,
                certificate: Box::new(next_delta),
                target: Box::new(target),
            });
        }
        chart = next;
        delta = next_delta;
        steps += 1;
    }
    Ok((
        chart,
        ChartReading {
            key,
            width: n,
            certificate: delta,
            target,
            steps,
            lattice_steps,
            start: begun,
        },
    ))
}

// -------------------------------------------------------------------------------------------
// the charts a resident keeps

/// [definition; agent-inferred] **The executed charts a resident keeps between epochs**: the last
/// chart of each ring's `(I − ½K_r)⁻¹` and each contact's `m_a⁻¹` per conductance carry, the start
/// of the next epoch's refinement (the warm start). A chart is a function of its operator only
/// through its certificate: every epoch's read re-certifies it against the published constitution
/// and refines it when the certificate is above the target, so a read at an unchanged operator
/// returns the same chart. The charts are the executed operators' representation, like the
/// constitution's solved charts, so the resident counts their bits ([`Charts::bits`]).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Charts {
    charts: BTreeMap<ChartKey, ChartWords>,
}

impl Charts {
    /// No chart yet: every first refinement is seeded.
    pub fn new() -> Self {
        Self::default()
    }

    pub fn get(&self, key: &ChartKey) -> Option<&ChartWords> {
        self.charts.get(key)
    }

    /// The keys of the charts kept, in order.
    pub fn keys(&self) -> impl Iterator<Item = &ChartKey> {
        self.charts.keys()
    }

    pub(crate) fn insert(&mut self, key: ChartKey, chart: ChartWords) {
        self.charts.insert(key, chart);
    }

    /// The charts kept.
    pub fn len(&self) -> usize {
        self.charts.len()
    }

    pub fn is_empty(&self) -> bool {
        self.charts.is_empty()
    }

    /// Their bits, a reading.
    pub fn bits(&self) -> u64 {
        self.charts.values().map(ChartWords::bits).sum()
    }

    /// [definition; agent-inferred, October 4; the reception carry §10] **The charts' text**, a part
    /// of a continuing state (the next epoch's refinements start from them): `charts n`, then per
    /// chart its key (`ring g` or `contact a n_a`) with `rows columns exponent`, and its words on
    /// one line.
    pub fn write(&self, s: &mut String) {
        *s += &format!("charts {}\n", self.charts.len());
        for (key, chart) in &self.charts {
            match key {
                ChartKey::Ring(ring) => *s += &format!("ring {ring}"),
                ChartKey::Contact { contact, carry } => *s += &format!("contact {contact} {carry}"),
            }
            *s += &format!(" {} {} {}\n", chart.rows, chart.columns, chart.exponent);
            crate::hnn::state_text::line(s, "words", &chart.words);
        }
    }

    /// **The charts read back from their text** ([`Charts::write`]); refused, typed, on any line out
    /// of its form or a chart whose words are not `rows × columns`.
    pub fn read<'a>(head: &str, next: crate::hnn::state_text::Next<'_, 'a>) -> Result<Self, HnnError> {
        use crate::hnn::state_text::{keyed, refused, value, values};
        let what = "the charts";
        let count: usize = value(keyed(head, "charts", what)?.first(), what)?;
        let mut charts = BTreeMap::new();
        for _ in 0..count {
            let words: Vec<&str> = next("a chart's key")?.split_whitespace().collect();
            let (key, shape) = match words.first().copied() {
                Some("ring") if words.len() == 5 => (ChartKey::Ring(value(words.get(1), what)?), &words[2..]),
                Some("contact") if words.len() == 6 => (
                    ChartKey::Contact {
                        contact: value(words.get(1), what)?,
                        carry: value(words.get(2), what)?,
                    },
                    &words[3..],
                ),
                _ => return refused("a chart's key"),
            };
            let (rows, columns, exponent): (usize, usize, u32) = (
                value(shape.first(), what)?,
                value(shape.get(1), what)?,
                value(shape.get(2), what)?,
            );
            let words: Vec<i64> = values(&keyed(next("a chart's words")?, "words", what)?, what)?;
            if Some(words.len()) != rows.checked_mul(columns) {
                return refused("a chart's words against its shape");
            }
            charts.insert(key, ChartWords { rows, columns, exponent, words });
        }
        Ok(Self { charts })
    }
}

// -------------------------------------------------------------------------------------------
// the carried transient

/// **Error feedback at the transients' lattice** (Lean `feedback_tick`): each image plus its
/// carried remainder is split at the nearest point of the lattice, ties upward; the remainders are
/// replaced by the new ones and the carried values returned, `x + r' = y + r` entry by entry.
pub fn carry(lattice: &Lattice, image: &[Rat], remainder: &mut [Rat]) -> Vec<Rat> {
    image
        .iter()
        .zip(remainder.iter_mut())
        .map(|(y, r)| {
            let (quotient, rest) = lattice.div_rem(&(y + &*r));
            *r = rest;
            Rat::from_integer(quotient) * lattice.unit()
        })
        .collect()
}

/// [definition] **Released remainders, read**: how many are nonzero, the largest in magnitude, their
/// ℓ1 sum and their exact bits (each by its numerator's and denominator's bits). The word releases
/// its forward remainders at its end and the return its adjoint remainders at the open; neither is
/// carried to another word.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Remainders {
    pub entries: u64,
    pub largest: Rat,
    pub total: Rat,
    pub bits: u64,
}

impl Default for Remainders {
    fn default() -> Self {
        Self {
            entries: 0,
            largest: Rat::zero(),
            total: Rat::zero(),
            bits: 0,
        }
    }
}

impl Remainders {
    /// Read a family of released remainders.
    pub fn of<'a>(values: impl IntoIterator<Item = &'a Rat>) -> Self {
        let mut read = Self::default();
        for value in values {
            if value.is_zero() {
                continue;
            }
            let magnitude = value.abs();
            read.entries += 1;
            read.bits += value.numer().bits() + value.denom().bits();
            read.total += &magnitude;
            if magnitude > read.largest {
                read.largest = magnitude;
            }
        }
        read
    }

    /// Two readings joined.
    pub fn join(&self, other: &Self) -> Self {
        Self {
            entries: self.entries + other.entries,
            largest: if other.largest > self.largest {
                other.largest.clone()
            } else {
                self.largest.clone()
            },
            total: &self.total + &other.total,
            bits: self.bits + other.bits,
        }
    }
}

#[cfg(test)]
mod witness {
    use super::*;
    use crate::ratio::{integer, rat};

    #[test]
    fn factored_chart_input_preserves_signed_large_denominators_and_the_exact_transpose() {
        let big=BigInt::from(i64::MAX);
        let chart=ChartWords::of_coordinates(2,3,17,&[
            big.clone(),-big.clone(),big.clone(),
            BigInt::from(7),BigInt::from(-11),BigInt::from(13)]).unwrap();
        let matrix=chart.to_matrix().unwrap();
        let a=(BigInt::one()<<91usize)-BigInt::one();
        let b=(BigInt::one()<<89usize)-BigInt::one();
        // A common denominator can exceed the primitive numerator carrier even when every
        // decoded input is bounded. Keep that representation case separate from large motion.
        let bounded=vec![Rat::new(BigInt::one(),a.clone()),
            Rat::new(-BigInt::one(),b.clone()),rat(1,5)];
        assert!(bounded.iter().all(|value| value.abs() <= Rat::one()));
        assert!(matches!(chart.apply(&bounded),Err(HnnError::Carrier{..})));
        assert_eq!(chart.apply_factored(&bounded).unwrap(),matrix.apply(&bounded).unwrap());
        let x=vec![Rat::new(BigInt::one(),a), Rat::new(-BigInt::one(),b),
            Rat::new((BigInt::one()<<173usize)+BigInt::from(3),BigInt::from(5))];
        let lambda=vec![Rat::new(-(BigInt::one()<<181usize)-BigInt::one(),BigInt::from(7)),
            rat(5,11)];
        assert!(matches!(chart.apply(&x),Err(HnnError::Carrier{..})));
        let image=chart.apply_factored(&x).unwrap();
        let transposed=chart.apply_transpose_factored(&lambda).unwrap();
        assert_eq!(image,matrix.apply(&x).unwrap());
        assert_eq!(transposed,matrix.transpose().unwrap().apply(&lambda).unwrap());
        assert_eq!(crate::ratio::linear::vector::dot(&lambda,&image),
            crate::ratio::linear::vector::dot(&transposed,&x));
        assert!(chart.apply_factored(&x[..2]).is_err());
        let malformed=ChartWords::of_coordinates(2,3,0,&[BigInt::one()]).unwrap();
        assert!(malformed.apply_factored(&x).is_err());
        let cancel=ChartWords::of_coordinates(1,3,0,&[big.clone(),big.clone(),-big.clone()]).unwrap();
        let value=Rat::from_integer(big);
        assert!(matches!(cancel.apply(&[value.clone(),value.clone(),value.clone()]),Err(HnnError::Carrier{..})));
        assert_eq!(cancel.apply_factored(&[value.clone(),value.clone(),value.clone()]).unwrap(),
            cancel.to_matrix().unwrap().apply(&[value.clone(),value.clone(),value]).unwrap());
        let unit=ChartWords::of_coordinates(1,1,0,&[BigInt::one()]).unwrap();
        assert_eq!(unit.apply_factored(&[integer(-1)]).unwrap(),vec![integer(-1)]);
    }

    /// **Two certified charts of one operator can split one image into different representatives**
    /// (the October 8 trace of the carry-chain regressions). The word's face reads the junction's
    /// carried representatives (`Word::anchor`), never their remainders, and a representative is the
    /// chart's image split at the transients' lattice ([`carry`]), so the read is not invariant
    /// under the choice among certified charts: where a chart puts an image exactly on a tie of the
    /// transients' lattice (ties upward) and another certified chart of the same operator puts it one
    /// chart unit below, the two representatives differ by one transient unit. This is why the
    /// resident's kept charts are a retained operand. The read through them is the law's, and the
    /// retention quotient must not merge residents that differ only in their charts, while a chain
    /// whose images straddle no tie reads them equal (the regressions' printed separation count).
    #[test]
    fn two_certified_charts_of_one_operator_split_one_image_differently() {
        let lattice = WordLattice::new(28, 12, 12);
        let entries = |rows: [[i64; 2]; 2]| -> Vec<Vec<Rat>> {
            rows.iter().map(|row| row.iter().map(|&x| integer(x)).collect()).collect()
        };
        let operator_matrix = ExactRatMatrix::shaped(2, 2, entries([[3, 1], [1, 2]])).unwrap();
        let operator = Operator::of(&operator_matrix).unwrap();
        let target = lattice.target();
        // The rounded exact inverse, certified at the target.
        let exact = ChartWords::of_matrix(
            &operator_matrix.inverse().unwrap(),
            lattice.chart_exponent(),
        )
        .unwrap();
        assert!(certificate_of(&operator, &exact).unwrap() <= target);
        // A second certified chart of the same operator: its first coordinate one chart unit lower.
        let mut coordinates: Vec<BigInt> =
            exact.words().iter().map(|&word| BigInt::from(word)).collect();
        coordinates[0] -= BigInt::one();
        let other = ChartWords::of_coordinates(2, 2, lattice.chart_exponent(), &coordinates).unwrap();
        assert!(certificate_of(&operator, &other).unwrap() <= target);
        assert_ne!(exact, other);
        // A right side whose first image under the first chart lies exactly on a tie of the
        // transients' lattice: X̂₀₀ s = u/2 with u = 2^(−L_w).
        let transients = lattice.transient();
        let tie = transients.unit() * rat(1, 2);
        let right = vec![&tie / exact.entry(0, 0), Rat::zero()];
        let image = |chart: &ChartWords| chart.to_matrix().unwrap().apply(&right).unwrap();
        let (first, second) = (image(&exact), image(&other));
        assert_eq!(first[0], tie);
        assert!(second[0] < tie);
        let (mut kept, mut cold) = (vec![Rat::zero(); 2], vec![Rat::zero(); 2]);
        let read_kept = carry(&transients, &first, &mut kept);
        let read_cold = carry(&transients, &second, &mut cold);
        // Ties upward: the first reads one transient unit, the second zero.
        assert_eq!(read_kept[0], transients.unit());
        assert!(read_cold[0].is_zero());
        assert_ne!(read_kept, read_cold);
        // Each split is exact: representative plus remainder is the chart's image.
        for (read, (rest, image)) in [(&read_kept, (&kept, &first)), (&read_cold, (&cold, &second))] {
            for i in 0..2 {
                assert_eq!(&read[i] + &rest[i], image[i].clone());
            }
        }
    }
}
