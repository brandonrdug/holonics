//! **The globe receiver: what a receiver perceives of an arrival is the arrival's content on its
//! interior's modes** (the [endgame record](../../../../research/records/2026-10-11_THE_LIBRARY_ENDGAME_ONE_CATEGORY_OF_HOLONS_ONE_MOTION_AND_NOTHING_FROZEN.md)
//! §3b, §3c and L7; the [globe record](../../../../research/records/2026-10-11_THE_GLOBE_RECEIVER_READS_AN_ARRIVAL_ON_ITS_INTERIOR_MODES_THROUGH_ITS_CAUSAL_CHORD.md);
//! #73, #63).
//!
//! [project-postulate] Brandon, October 11: "the actual globe as a field reflects perturbing waves
//! and information transport, those perturbing waves are of particular spectral modes like atomic
//! spectra, that is the information that is perceived"; and at the hourglass necks "color theorems
//! kick-in there and that's where the spectral gaps are actually perceived and measured".
//!
//! [definition; agent-inferred, October 11] **A receiver is a globe**: a Holon with an interior
//! `ẋ = Ax + Bu` behind a boundary port, read `y = Cx`. What it perceives of an arrival `u` is the
//! source–mode–receiver response, the **causal chord** `H(s) = C(sI − A)⁻¹B`
//! (`docs/RECEIVER_HOLARCHY.md#the-causal-chord`, Lean `Foundation/CausalChord`), read on its modes:
//!
//! ```text
//! det(sI − A) = ∏_k p_k(s)^(e_k)                  p_k monic irreducible over ℚ: the interior's lines
//! H(s) = C adj(sI − A) B / det(sI − A) = Σ_k N_k(s) / p_k(s)^(m_k),   deg N_k < m_k deg p_k,  m_k ≤ e_k
//! reading(u) = { (k, m_k(u), N_k(s) u) : N_k u ≠ 0 }      the excited modes; every other mode is silent
//! ```
//!
//! - **Exact over ℚ.** One Faddeev–LeVerrier recurrence returns both halves
//!   ([`ExactRatMatrix::characteristic_adjugate`]), certified by `(sI − A)·adj = det·I` in each of its
//!   `n + 1` coefficients. The lines are the irreducible factors over `ℚ`
//!   ([`irreducible_factorization`]), so the decomposition needs no algebraic number: each mode is
//!   named by its factor, placed by its half-plane population ([`half_plane_count`]), and a simple
//!   mode's residue is the element `N_k · (p_k′)⁻¹ mod p_k` of its own residue field `ℚ[x]/(p_k)`.
//!   The partial fractions are certified by `Σ_k N_k · det/p_k^(e_k) = C adj B` before reduction.
//! - **Cancellation is reported, never lost.** A line the declared source cannot excite or the read
//!   cannot observe has `m_k = 0` and stays in [`CausalChord::modes`] with its multiplicity.
//! - **The modes in the state.** The primary decomposition `ℚⁿ = ⊕_k ker p_k(A)^(e_k)` has rational
//!   projectors `P_k = E_k(A)`, `E_k = (det/p_k^(e_k))·((det/p_k^(e_k))⁻¹ mod p_k^(e_k))`, certified
//!   by `Σ P_k = I`, `P_k² = P_k`, `A P_k = P_k A` and `p_k(A)^(e_k) P_k = 0`. Since `P_k` commutes
//!   with every function of `A`, `C P_k (sI − A)⁻¹ B = N_k / p_k^(m_k)`: the mode's content in an
//!   executing medium's state is the chord's partial fraction (the consumer, `hnn::wave::WavePort`).
//! - **A gain is not a response.** The skew laws `[[0, −1], [1, 0]]` and `[[0, −2], [2, 0]]` with
//!   `B = e₀`, `C = e₀ᵀ` give `s/(s² + 1)` and `s/(s² + 4)`, whose ratio is `2/5` at `s = 1` and
//!   `5/8` at `s = 2` (Epime's review): no constant multiplier carries one reading to the other.
//!
//! [definition; agent-inferred] **The neck** (atlas `tube.neck-rank-bound`, Lean
//! `Transport/HolonicChain.transfer_rank_le_neck_rank`). Behind a neck of inner width `r`,
//! `rank H(s) ≤ r` at every `s` off the lines. The receiver reports its **read rank**, the rank of
//! `H` over `ℚ(s)`, which is exactly `max_(s ∈ S) rank N(s)` over any `min(p, m)·(n − 1) + 1`
//! distinct rational points `S`: a nonzero `ρ × ρ` minor of the polynomial matrix `N = C adj B` has
//! degree at most `ρ(n − 1)`, so it is nonzero at one of them. At every `s` off the lines the
//! receiver's readings span at most that many independent directions.
//!
//! [definition; agent-inferred] **Colour: the perceived class** (atlas `wave.metamer-unison`). Two
//! arrivals are one perceived class exactly when their readings are equal, that is `H(u₁ − u₂) ≡ 0`,
//! that is `u₁ − u₂` lies in the receiver's **kernel on arrivals**
//! `⋂_j ker N_j = ⋂_k ker(C Aᵏ B)` ([`CausalChord::kernel`], reported as an exact basis). A projection
//! onto the globe is a [`LinearRestriction`] `π` that keeps its residual `u − σπu`, never an effort
//! multiplier, so `ker π` lies in the kernel ([`GlobeReceiver`]). This reading is linear: its classes
//! are the cosets of the kernel (the unisons of the atlas row's linear bank), and the row's quadratic
//! colour receiver is a different receiver that this owner does not restate.
//!
//! [definition] **What is not claimed.** The interior keeps its continuing motion; a spectral gap
//! conditions only its proved invariant mode family. No relative-completeness theorem (owed in #62)
//! and no atomic-spectrum identification is asserted here.
//!
//! The computational object is the helical pair interaction; of the winding guide's objects this
//! owner touches **faces and placement** (the receiver's face, the modes' spectral placement) and the
//! **tube** (the neck, the transfer between cross-sections).
//!
//! | Law | Lean | Rust |
//! |---|---|---|
//! | resolvent identity, `charpoly · transfer = numerator`, poles ⊆ lines | `Foundation/CausalChord.{resolvent_identity, denominator_smul_transfer_eq_numerator}` | [`CausalChord::new`] |
//! | cancellation is strict | `Foundation/CausalChord.cancellation_is_strict` | [`Mode::order`] `= 0` |
//! | the neck bounds every transfer's rank | `Transport/HolonicChain.{transfer_rank_le_neck_rank, pinhole_transfer_rank_le_one, full_rank_ports_read_a_pinhole_as_one}` | [`CausalChord::read_rank`], [`GlobeReceiver::neck`] |
//! | partial fractions over the irreducible lines, the modal projectors, the Cayley series | owed (#62) | [`Mode`], [`CausalChord::series`] |
//! | the read rank by sampling; the perceived class is the kernel's coset | owed (#62) | [`CausalChord::read_rank`], [`GlobeReceiver::compare`] |
//! | the port's news on its lines is the chord's Cayley series | owed (#62) | `hnn::wave::WavePort::perceive` |
//! | the irreducible lines (Zassenhaus) | proved-standard, not formalized | [`irreducible_factorization`] |

use num_traits::{One, Zero};
use thiserror::Error;

use crate::holon::HolonError;
use crate::holon::restriction::LinearRestriction;
use crate::holon::restriction::tower::Transition;
use crate::ratio::Rat;
use crate::ratio::gaussian::GaussianRat;
use crate::ratio::linear::{ExactLinearError, ExactRatMatrix};
use crate::ratio::polynomial::{
    ExactPolynomialError, HalfPlaneCount, RationalPolynomial, half_plane_count,
    irreducible_factorization,
};

pub mod memory;
pub use memory::{
    BoundaryMemoryPairing, BoundaryMemoryPoint, BoundaryMemoryReading, ReflectedBoundaryMemory,
};

/// [definition] **A matrix of polynomials over `ℚ`**, row-major.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PolynomialMatrix {
    rows: usize,
    columns: usize,
    entries: Vec<RationalPolynomial>,
}

impl PolynomialMatrix {
    fn new(rows: usize, columns: usize, entries: Vec<RationalPolynomial>) -> Self {
        Self { rows, columns, entries }
    }

    pub fn rows(&self) -> usize {
        self.rows
    }

    pub fn columns(&self) -> usize {
        self.columns
    }

    /// The entry at `(row, column)`.
    pub fn entry(&self, row: usize, column: usize) -> Option<&RationalPolynomial> {
        (row < self.rows && column < self.columns).then(|| &self.entries[row * self.columns + column])
    }

    pub fn is_zero(&self) -> bool {
        self.entries.iter().all(RationalPolynomial::is_zero)
    }

    /// `N(point)`, the exact rational matrix.
    pub fn at(&self, point: &Rat) -> Result<ExactRatMatrix, GlobeError> {
        Ok(ExactRatMatrix::shaped(
            self.rows,
            self.columns,
            (0..self.rows)
                .map(|i| (0..self.columns).map(|j| self.entries[i * self.columns + j].evaluate(point)).collect())
                .collect(),
        )?)
    }

    /// `N(s) u`: a column of polynomials.
    pub fn apply(&self, vector: &[Rat]) -> Result<Vec<RationalPolynomial>, GlobeError> {
        if vector.len() != self.columns {
            return Err(GlobeError::Shape { what: "an arrival on the chord's source port", expected: self.columns, found: vector.len() });
        }
        Ok((0..self.rows)
            .map(|i| {
                (0..self.columns).fold(RationalPolynomial::zero(), |sum, j| {
                    sum.plus(&self.entries[i * self.columns + j].scaled(&vector[j]))
                })
            })
            .collect())
    }

    /// The coefficient matrices `[N_0, N_1, …]` of `N(s) = Σ_j N_j s^j`.
    pub fn coefficients(&self) -> Result<Vec<ExactRatMatrix>, GlobeError> {
        let extent = self.entries.iter().filter_map(RationalPolynomial::degree).max().map_or(0, |d| d + 1);
        (0..extent)
            .map(|power| {
                Ok(ExactRatMatrix::shaped(
                    self.rows,
                    self.columns,
                    (0..self.rows)
                        .map(|i| (0..self.columns).map(|j| self.entries[i * self.columns + j].coefficient(power)).collect())
                        .collect(),
                )?)
            })
            .collect()
    }
}

/// [definition; agent-inferred] **One line of the interior**: an irreducible factor `p_k` of
/// `det(sI − A)` over `ℚ`, its multiplicity `e_k`, its pole order `m_k ≤ e_k` in the chord (zero when
/// every entry cancels it), the chord's block `N_k` over `p_k^(m_k)`, its half-plane population, its
/// residue in `ℚ[x]/(p_k)` when it is simple (`m_k = 1`), and its projector `P_k` onto
/// `ker p_k(A)^(e_k)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Mode {
    factor: RationalPolynomial,
    multiplicity: u32,
    order: u32,
    numerator: PolynomialMatrix,
    residue: Option<PolynomialMatrix>,
    half_plane: HalfPlaneCount,
    projector: ExactRatMatrix,
}

impl Mode {
    /// `p_k`, monic and irreducible over `ℚ`: the mode's name.
    pub fn factor(&self) -> &RationalPolynomial {
        &self.factor
    }

    /// `e_k`, its multiplicity in `det(sI − A)`.
    pub fn multiplicity(&self) -> u32 {
        self.multiplicity
    }

    /// `m_k`, its pole order in the chord; `0` when the source cannot excite it or the read cannot
    /// observe it.
    pub fn order(&self) -> u32 {
        self.order
    }

    /// `N_k`, the chord's block: `H = Σ_k N_k / p_k^(m_k)`.
    pub fn numerator(&self) -> &PolynomialMatrix {
        &self.numerator
    }

    /// The residue `N_k · (p_k′)⁻¹ mod p_k ∈ ℚ[x]/(p_k)` of a simple mode (`m_k = 1`), read at every
    /// root of `p_k` at once; `None` otherwise.
    pub fn residue(&self) -> Option<&PolynomialMatrix> {
        self.residue.as_ref()
    }

    /// The half-plane population of the mode's roots: decaying (`left`), conserving (`axis`) and
    /// growing (`right`), exactly.
    pub fn half_plane(&self) -> &HalfPlaneCount {
        &self.half_plane
    }

    /// `P_k`, the rational projector onto the mode's primary component.
    pub fn projector(&self) -> &ExactRatMatrix {
        &self.projector
    }
}

/// [definition; agent-inferred] **One excited mode of an arrival**: the mode's index, its pole order
/// in the reading, and the reading's numerator column `N_k(s) u` reduced to that order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModalReading {
    pub mode: usize,
    pub order: u32,
    pub numerator: Vec<RationalPolynomial>,
}

/// [definition; agent-inferred] **An arrival's reading**: every excited mode with its numerator, and
/// every silent mode by index. It is never collapsed to a scalar.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Excitation {
    pub readings: Vec<ModalReading>,
    pub silent: Vec<usize>,
}

impl Excitation {
    /// The indices of the excited modes.
    pub fn excited(&self) -> Vec<usize> {
        self.readings.iter().map(|reading| reading.mode).collect()
    }
}

/// [definition; agent-inferred] **The read rank** of a chord: its rank over `ℚ(s)` and a rational
/// point at which `N(s)` attains it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReadRank {
    pub rank: usize,
    pub witness: Rat,
}

/// [definition; agent-inferred, October 11] **The causal chord** `H(s) = C(sI − A)⁻¹B` of a linear
/// interior, exact over `ℚ`, with its lines and their partial fractions (module header).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CausalChord {
    interior: ExactRatMatrix,
    source: ExactRatMatrix,
    read: ExactRatMatrix,
    denominator: RationalPolynomial,
    numerator: PolynomialMatrix,
    modes: Vec<Mode>,
}

/// `value^power` in `ℚ[s]`.
fn power(value: &RationalPolynomial, exponent: u32) -> RationalPolynomial {
    (0..exponent).fold(RationalPolynomial::one(), |product, _| product.times(value))
}

/// `polynomial(A)` by Horner.
fn evaluate_at_matrix(polynomial: &RationalPolynomial, matrix: &ExactRatMatrix) -> Result<ExactRatMatrix, GlobeError> {
    let identity = ExactRatMatrix::identity(matrix.rows())?;
    let mut value = ExactRatMatrix::zero(matrix.rows(), matrix.columns())?;
    for coefficient in polynomial.coefficients().iter().rev() {
        value = matrix.multiply(&value)?.add(&identity.scaled(coefficient))?;
    }
    Ok(value)
}

/// The largest `v ≤ ceiling` with `factor^v` dividing every entry (the entries not all zero).
fn valuation(entries: &[RationalPolynomial], factor: &RationalPolynomial, ceiling: u32) -> Result<u32, GlobeError> {
    let mut reduced = entries.to_vec();
    let mut count = 0;
    while count < ceiling {
        let mut next = Vec::with_capacity(reduced.len());
        for entry in &reduced {
            let (quotient, remainder) = entry.divided_by(factor)?;
            if !remainder.is_zero() {
                return Ok(count);
            }
            next.push(quotient);
        }
        reduced = next;
        count += 1;
    }
    Ok(count)
}

impl CausalChord {
    /// **The chord of `(A, B, C)`** (module header): refused unless `A` is square, `B` has its rows
    /// and `C` its columns; every certificate is checked before the chord is returned.
    pub fn new(interior: ExactRatMatrix, source: ExactRatMatrix, read: ExactRatMatrix) -> Result<Self, GlobeError> {
        let n = interior.rows();
        if !interior.is_square() {
            return Err(GlobeError::Shape { what: "a square interior A", expected: n, found: interior.columns() });
        }
        if source.rows() != n {
            return Err(GlobeError::Shape { what: "the source port B's rows (the interior's extent)", expected: n, found: source.rows() });
        }
        if read.columns() != n {
            return Err(GlobeError::Shape { what: "the read C's columns (the interior's extent)", expected: n, found: read.columns() });
        }
        let (p, m) = (read.rows(), source.columns());
        let (denominator, adjugate) = interior.characteristic_adjugate()?;
        // (sI − A)·adj(sI − A) = det(sI − A)·I, coefficient by coefficient (s^j, j = 0..n).
        let identity = ExactRatMatrix::identity(n)?;
        for j in 0..=n {
            let mut coefficient = ExactRatMatrix::zero(n, n)?;
            if (1..=n).contains(&j) {
                coefficient = coefficient.add(&adjugate[n - j])?;
            }
            if j < n {
                coefficient = coefficient.subtract(&interior.multiply(&adjugate[n - j - 1])?)?;
            }
            if coefficient != identity.scaled(&denominator.coefficient(j)) {
                return Err(GlobeError::Certificate { what: "(sI − A)·adj(sI − A) = det(sI − A)·I, coefficientwise" });
            }
        }
        // N(s) = C adj(sI − A) B = Σ_k (C M_k B) s^(n−k).
        let blocks = adjugate
            .iter()
            .map(|block| read.multiply(block)?.multiply(&source))
            .collect::<Result<Vec<_>, _>>()?;
        let entries = (0..p * m)
            .map(|flat| {
                let (i, j) = (flat / m, flat % m);
                let mut coefficients = vec![Rat::zero(); n];
                for (k, block) in blocks.iter().enumerate() {
                    coefficients[n - 1 - k] = block.get(i, j).cloned().unwrap_or_else(|_| Rat::zero());
                }
                Ok(RationalPolynomial::new(coefficients))
            })
            .collect::<Result<Vec<_>, GlobeError>>()?;
        let numerator = PolynomialMatrix::new(p, m, entries);
        let modes = Self::lines(&interior, &denominator, &numerator)?;
        Ok(Self { interior, source, read, denominator, numerator, modes })
    }

    /// The lines, their partial fractions and projectors, each certified.
    fn lines(interior: &ExactRatMatrix, denominator: &RationalPolynomial, numerator: &PolynomialMatrix) -> Result<Vec<Mode>, GlobeError> {
        let n = interior.rows();
        if n == 0 {
            return Ok(Vec::new());
        }
        let factorization = irreducible_factorization(denominator)?;
        let mut modes = Vec::with_capacity(factorization.factors.len());
        let mut recombined = vec![RationalPolynomial::zero(); numerator.entries.len()];
        let mut projector_sum = ExactRatMatrix::zero(n, n)?;
        for (factor, multiplicity) in factorization.factors {
            let block = power(&factor, multiplicity);
            let cofactor = denominator.divided_exactly_by(&block)?;
            let (gcd, inverse, _) = cofactor.bezout(&block)?;
            if gcd != RationalPolynomial::one() {
                return Err(GlobeError::Certificate { what: "distinct lines are coprime" });
            }
            let inverse = inverse.divided_by(&block)?.1;
            // N_k = N · (det/p_k^e)⁻¹ mod p_k^e, before reduction.
            let full: Vec<RationalPolynomial> = numerator
                .entries
                .iter()
                .map(|entry| Ok(entry.times(&inverse).divided_by(&block)?.1))
                .collect::<Result<_, GlobeError>>()?;
            for (sum, entry) in recombined.iter_mut().zip(&full) {
                *sum = sum.plus(&entry.times(&cofactor));
            }
            let (order, reduced) = if full.iter().all(RationalPolynomial::is_zero) {
                (0, full)
            } else {
                let cancelled = valuation(&full, &factor, multiplicity)?;
                let divisor = power(&factor, cancelled);
                let reduced = full
                    .iter()
                    .map(|entry| Ok(entry.divided_exactly_by(&divisor)?))
                    .collect::<Result<Vec<_>, GlobeError>>()?;
                (multiplicity - cancelled, reduced)
            };
            let residue = if order == 1 {
                let (gcd, slope_inverse, _) = factor.derivative().bezout(&factor)?;
                if gcd != RationalPolynomial::one() {
                    return Err(GlobeError::Certificate { what: "an irreducible line is separable over ℚ" });
                }
                Some(PolynomialMatrix::new(
                    numerator.rows,
                    numerator.columns,
                    reduced
                        .iter()
                        .map(|entry| Ok(entry.times(&slope_inverse).divided_by(&factor)?.1))
                        .collect::<Result<_, GlobeError>>()?,
                ))
            } else {
                None
            };
            // P_k = E_k(A), E_k = cofactor · inverse mod det.
            let selector = cofactor.times(&inverse).divided_by(denominator)?.1;
            let projector = evaluate_at_matrix(&selector, interior)?;
            if projector.multiply(&projector)? != projector
                || interior.multiply(&projector)? != projector.multiply(interior)?
                || !evaluate_at_matrix(&block, interior)?.multiply(&projector)?.entries().iter().all(Zero::is_zero)
            {
                return Err(GlobeError::Certificate { what: "the modal projector is idempotent, commutes with A and lies in ker p_k(A)^(e_k)" });
            }
            projector_sum = projector_sum.add(&projector)?;
            modes.push(Mode {
                half_plane: half_plane_count(&factor)?,
                factor,
                multiplicity,
                order,
                numerator: PolynomialMatrix::new(numerator.rows, numerator.columns, reduced),
                residue,
                projector,
            });
        }
        if recombined != numerator.entries {
            return Err(GlobeError::Certificate { what: "Σ_k N_k · det/p_k^(e_k) = C adj(sI − A) B" });
        }
        if projector_sum != ExactRatMatrix::identity(n)? {
            return Err(GlobeError::Certificate { what: "the modal projectors sum to the identity" });
        }
        Ok(modes)
    }

    pub fn interior(&self) -> &ExactRatMatrix {
        &self.interior
    }

    pub fn source(&self) -> &ExactRatMatrix {
        &self.source
    }

    pub fn read(&self) -> &ExactRatMatrix {
        &self.read
    }

    /// `det(sI − A)`, monic.
    pub fn denominator(&self) -> &RationalPolynomial {
        &self.denominator
    }

    /// `C adj(sI − A) B`.
    pub fn numerator(&self) -> &PolynomialMatrix {
        &self.numerator
    }

    /// The interior's lines, ordered by degree and then by coefficients.
    pub fn modes(&self) -> &[Mode] {
        &self.modes
    }

    /// **`H(point)`** off the lines; `None` at a root of `det(sI − A)`, where the resolvent does not
    /// exist.
    pub fn at(&self, point: &Rat) -> Result<Option<ExactRatMatrix>, GlobeError> {
        let determinant = self.denominator.evaluate(point);
        if determinant.is_zero() {
            return Ok(None);
        }
        Ok(Some(self.numerator.at(point)?.scaled(&(Rat::one() / determinant))))
    }

    /// **The read rank** (module header, "The neck"): the rank of `H` over `ℚ(s)`, the maximum of
    /// `rank N(s)` over `s = 0, 1, …, min(p, m)·(n − 1)`, with the first point attaining it.
    pub fn read_rank(&self) -> Result<ReadRank, GlobeError> {
        let n = self.interior.rows();
        let points = self.read.rows().min(self.source.columns()) * n.saturating_sub(1) + 1;
        let mut best = ReadRank { rank: 0, witness: Rat::zero() };
        for point in 0..points {
            let point = Rat::from_integer(point.into());
            let rank = self.numerator.at(&point)?.rank()?;
            if rank > best.rank {
                best = ReadRank { rank, witness: point };
            }
        }
        Ok(best)
    }

    /// **The kernel on arrivals**, `{u : H(s) u ≡ 0} = ⋂_j ker N_j`, as an exact basis.
    pub fn kernel(&self) -> Result<Vec<Vec<Rat>>, GlobeError> {
        let m = self.source.columns();
        let rows: Vec<Vec<Rat>> = self
            .numerator
            .coefficients()?
            .iter()
            .flat_map(ExactRatMatrix::to_rows)
            .collect();
        if rows.is_empty() {
            return Ok((0..m).map(|j| (0..m).map(|i| if i == j { Rat::one() } else { Rat::zero() }).collect()).collect());
        }
        Ok(ExactRatMatrix::shaped(rows.len(), m, rows)?.kernel_basis()?)
    }

    /// **An arrival's reading** (module header): for each mode the column `N_k(s) u` reduced to its
    /// order, or the mode is silent.
    pub fn excite(&self, arrival: &[Rat]) -> Result<Excitation, GlobeError> {
        let mut readings = Vec::new();
        let mut silent = Vec::new();
        for (index, mode) in self.modes.iter().enumerate() {
            let column = mode.numerator.apply(arrival)?;
            if mode.order == 0 || column.iter().all(RationalPolynomial::is_zero) {
                silent.push(index);
                continue;
            }
            let cancelled = valuation(&column, &mode.factor, mode.order)?;
            let divisor = power(&mode.factor, cancelled);
            let numerator = column
                .iter()
                .map(|entry| Ok(entry.divided_exactly_by(&divisor)?))
                .collect::<Result<Vec<_>, GlobeError>>()?;
            readings.push(ModalReading { mode: index, order: mode.order - cancelled, numerator });
        }
        Ok(Excitation { readings, silent })
    }

    /// **The Cayley series of the chord at the step `h`**: the coefficients `M_j` of
    /// `H((2/h)(z − 1)/(z + 1)) = Σ_j M_j z^(−j)`, the impulse response of the chord's implicit
    /// midpoint realization read at the midpoint state (module header; `hnn::wave::WavePort`).
    /// Refused when `2/h` is a line (`det(I − hA/2) = 0`, the Cayley pole).
    pub fn series(&self, hop: &Rat, terms: usize) -> Result<Vec<ExactRatMatrix>, GlobeError> {
        cayley_series(&self.numerator, &self.denominator, hop, terms)
    }

    /// **One mode's Cayley series**: the coefficients of `(N_k / p_k^(m_k))((2/h)(z − 1)/(z + 1))`.
    pub fn mode_series(&self, mode: usize, hop: &Rat, terms: usize) -> Result<Vec<ExactRatMatrix>, GlobeError> {
        let line = self.modes.get(mode).ok_or(GlobeError::Shape { what: "a mode of the chord", expected: self.modes.len(), found: mode })?;
        cayley_series(&line.numerator, &power(&line.factor, line.order), hop, terms)
    }
}

/// The `z⁻¹` series of `N(s)/D(s)` at `s = (2/h)(z − 1)/(z + 1)`, `N` strictly proper over `D`.
fn cayley_series(numerator: &PolynomialMatrix, denominator: &RationalPolynomial, hop: &Rat, terms: usize) -> Result<Vec<ExactRatMatrix>, GlobeError> {
    if hop <= &Rat::zero() {
        return Err(GlobeError::Shape { what: "a positive step", expected: 1, found: 0 });
    }
    let degree = denominator.degree().ok_or(GlobeError::Certificate { what: "a nonzero denominator" })?;
    let scale = Rat::from_integer(2.into()) / hop;
    let falling = RationalPolynomial::new(vec![-Rat::one(), Rat::one()]);
    let rising = RationalPolynomial::new(vec![Rat::one(), Rat::one()]);
    // basis_i(z) = (2/h)^i (z − 1)^i (z + 1)^(δ − i).
    let basis: Vec<RationalPolynomial> = (0..=degree)
        .map(|i| {
            let mut value = power(&falling, i as u32).times(&power(&rising, (degree - i) as u32));
            for _ in 0..i {
                value = value.scaled(&scale);
            }
            value
        })
        .collect();
    let substitute = |polynomial: &RationalPolynomial| -> RationalPolynomial {
        polynomial
            .coefficients()
            .iter()
            .enumerate()
            .fold(RationalPolynomial::zero(), |sum, (i, c)| sum.plus(&basis[i].scaled(c)))
    };
    let lifted = substitute(denominator);
    let leading = lifted.coefficient(degree);
    if leading.is_zero() {
        return Err(GlobeError::CayleyPole { hop: hop.clone() });
    }
    let lifted_entries: Vec<RationalPolynomial> = numerator.entries.iter().map(&substitute).collect();
    // In w = 1/z: N(z)/z^δ = Σ_j n_(δ−j) w^j, likewise D; divide the series.
    let mut series: Vec<Vec<Rat>> = Vec::with_capacity(terms);
    for j in 0..terms {
        let row: Vec<Rat> = lifted_entries
            .iter()
            .enumerate()
            .map(|(flat, entry)| {
                let mut value = if j <= degree { entry.coefficient(degree - j) } else { Rat::zero() };
                for i in 1..=j.min(degree) {
                    value -= lifted.coefficient(degree - i) * &series[j - i][flat];
                }
                value / &leading
            })
            .collect();
        series.push(row);
    }
    series
        .into_iter()
        .map(|flat| {
            Ok(ExactRatMatrix::shaped(
                numerator.rows,
                numerator.columns,
                flat.chunks(numerator.columns.max(1)).map(<[Rat]>::to_vec).collect(),
            )?)
        })
        .collect()
}

// -------------------------------------------------------------------------------------------
// a second-order interior behind its boundary; a mode's own complex chart and its phase series

impl CausalChord {
    /// [definition; agent-inferred, October 11; the cross-medium record] **The globe of a
    /// second-order interior behind its boundary**: `C ẍ + D ẋ + K x = P u` on node coordinates
    /// (`C` invertible), read at the boundary as the rate it returns, `y = Pᵀ ẋ`. On the state
    /// `(x, ẋ)`,
    ///
    /// ```text
    /// A = [[0, I], [−C⁻¹K, −C⁻¹D]]      B = [0; C⁻¹P]      read = [0, Pᵀ]
    /// ```
    ///
    /// so `H(s) = Pᵀ s (C s² + D s + K)⁻¹ P`. The ring behind a boundary
    /// (`holon::parametron::Parametron::holon_behind`) is this law, and its port's force and rate are
    /// `u` and `y`. Refused for a singular `C` (the descriptor chord is owed) or shapes that disagree.
    pub fn second_order(
        capacity: &ExactRatMatrix,
        stiffness: &ExactRatMatrix,
        dissipation: &ExactRatMatrix,
        boundary: &ExactRatMatrix,
    ) -> Result<Self, GlobeError> {
        let n = capacity.rows();
        for (what, matrix) in [("the stiffness K", stiffness), ("the dissipation D", dissipation)] {
            if matrix.rows() != n || matrix.columns() != n {
                return Err(GlobeError::Shape { what, expected: n, found: matrix.rows() });
            }
        }
        if boundary.rows() != n {
            return Err(GlobeError::Shape { what: "the boundary incidence's rows (the nodes)", expected: n, found: boundary.rows() });
        }
        let inverse = capacity.inverse().map_err(|_| GlobeError::Certificate { what: "an invertible capacity C (the descriptor chord is owed)" })?;
        let stiff = inverse.multiply(stiffness)?;
        let damp = inverse.multiply(dissipation)?;
        let drive = inverse.multiply(boundary)?;
        let m = boundary.columns();
        let interior = ExactRatMatrix::shaped(
            2 * n,
            2 * n,
            (0..2 * n)
                .map(|i| {
                    (0..2 * n)
                        .map(|j| match (i < n, j < n) {
                            (true, false) if j - n == i => Rat::one(),
                            (true, _) => Rat::zero(),
                            (false, true) => -stiff.get(i - n, j).cloned().unwrap_or_else(|_| Rat::zero()),
                            (false, false) => -damp.get(i - n, j - n).cloned().unwrap_or_else(|_| Rat::zero()),
                        })
                        .collect()
                })
                .collect(),
        )?;
        let source = ExactRatMatrix::shaped(
            2 * n,
            m,
            (0..2 * n)
                .map(|i| (0..m).map(|j| if i < n { Rat::zero() } else { drive.get(i - n, j).cloned().unwrap_or_else(|_| Rat::zero()) }).collect())
                .collect(),
        )?;
        let read = ExactRatMatrix::shaped(
            m,
            2 * n,
            (0..m)
                .map(|j| (0..2 * n).map(|i| if i < n { Rat::zero() } else { boundary.get(i - n, j).cloned().unwrap_or_else(|_| Rat::zero()) }).collect())
                .collect(),
        )?;
        Self::new(interior, source, read)
    }

    /// [definition; agent-inferred, October 11; the cross-medium record] **A mode's own complex
    /// chart** ([`GaussianChart`]), when the mode is a simple quadratic line whose residue field is
    /// the Gaussian field and some boundary channel reaches it; `None` otherwise (an irreducible line
    /// with another field keeps its residue in `ℚ[x]/(p_k)`, read by [`Mode::residue`]).
    pub fn gaussian_chart(&self, mode: usize) -> Result<Option<GaussianChart>, GlobeError> {
        let line = self.modes.get(mode).ok_or(GlobeError::Shape { what: "a mode of the chord", expected: self.modes.len(), found: mode })?;
        if line.multiplicity != 1 || line.factor.degree() != Some(2) {
            return Ok(None);
        }
        // p(s) = s² + a s + b (monic): λ = −a/2 + iω with ω² = b − a²/4.
        let (a, b) = (line.factor.coefficient(1), line.factor.coefficient(0));
        let centre = -(&a / Rat::from_integer(2.into()));
        let Some(frequency) = rational_root(&(&b - &centre * &centre)) else {
            return Ok(None);
        };
        if frequency.is_zero() {
            return Ok(None);
        }
        let reached = (0..self.source.columns()).find_map(|j| {
            let column: Vec<Rat> = (0..self.source.rows()).map(|i| self.source.get(i, j).cloned().unwrap_or_else(|_| Rat::zero())).collect();
            line.projector.apply(&column).ok().filter(|r| r.iter().any(|x| !x.is_zero()))
        });
        let Some(anchor) = reached else {
            return Ok(None);
        };
        let turned = self.interior.apply(&anchor)?;
        let n = anchor.len();
        let basis = ExactRatMatrix::shaped(n, 2, (0..n).map(|i| vec![anchor[i].clone(), turned[i].clone()]).collect())?;
        if basis.rank()? != 2 {
            return Err(GlobeError::Certificate { what: "an anchor of an irreducible quadratic line spans its component with its turn" });
        }
        Ok(Some(GaussianChart { mode, centre, frequency, projector: line.projector.clone(), basis }))
    }
}

/// `√q` when `q ≥ 0` is the square of a rational, else `None`.
fn rational_root(q: &Rat) -> Option<Rat> {
    if q < &Rat::zero() {
        return None;
    }
    let (numerator, denominator) = (q.numer().magnitude(), q.denom().magnitude());
    let (p, r) = (numerator.sqrt(), denominator.sqrt());
    (&p * &p == *numerator && &r * &r == *denominator)
        .then(|| Rat::new(num_bigint::BigInt::from(p), num_bigint::BigInt::from(r)))
}

/// [definition; agent-inferred, October 11; the cross-medium record] **A mode's own complex chart**:
/// for a simple line `p(s) = s² + a s + b` whose residue field `ℚ[x]/(p)` is the Gaussian field
/// (`b − a²/4 = ω²`, `ω` rational and positive), the ℚ-linear map `φ` of the mode's primary component
/// onto `ℚ(i)` with `φ(A v) = λ φ(v)`, `λ = −a/2 + iω`. On the basis `(r, A r)` of the component,
/// `φ(α r + β A r) = α + β λ`; its anchor `r = P_k B e_j` is the mode's response to the first boundary
/// channel that reaches it, so the chart is the chord's and moves with the state under a re-charting
/// `(TAT⁻¹, TB, CT⁻¹)`. Every function of `A` acts on it as a multiplication, so the midpoint tick of
/// step `h` multiplies `φ` by the Cayley image `(1 + hλ/2)/(1 − hλ/2)`: a free mode turns by a
/// Gaussian rational, and a forced one is read in the same chart.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GaussianChart {
    mode: usize,
    centre: Rat,
    frequency: Rat,
    projector: ExactRatMatrix,
    basis: ExactRatMatrix,
}

/// [definition; agent-inferred, October 11; the cross-medium record] **A mode's magnitude and phase
/// series, with its carry**: per tick, the mode's point `φ(P_k x_t)` in `ℚ(i)` (its exact phase and
/// magnitude), its quadrance `|φ|²`, and the whole turns of its logarithm's lift
/// ([`crate::ratio::LogRatio`], `log(φ_t : 1)`), anchored on the principal branch at the
/// first nonzero point and continued segment by segment through the series. A zero point has no
/// logarithm (`None`); a segment through zero breaks the lift, and the next nonzero point anchors a new
/// one, named in `restarts`. Never one number: the reading is the series.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PhaseSeries {
    pub mode: usize,
    pub points: Vec<GaussianRat>,
    pub quadrance: Vec<Rat>,
    pub winding: Vec<Option<i64>>,
    pub restarts: Vec<usize>,
}

impl PhaseSeries {
    /// Whether every point is zero: the mode was not excited.
    pub fn is_silent(&self) -> bool {
        self.points.iter().all(GaussianRat::is_zero)
    }
}

impl GaussianChart {
    pub fn mode(&self) -> usize {
        self.mode
    }

    /// `λ = −a/2 + iω`, the line's root in the upper half-plane.
    pub fn eigenvalue(&self) -> GaussianRat {
        GaussianRat::new(self.centre.clone(), self.frequency.clone())
    }

    /// **`φ(P_k state)`**: the state's part on the mode, in the mode's own complex chart.
    pub fn read(&self, state: &[Rat]) -> Result<GaussianRat, GlobeError> {
        let part = self.projector.apply(state)?;
        if part.iter().all(Zero::is_zero) {
            return Ok(GaussianRat::zero());
        }
        let coordinates = match self.basis.preimage_fibre(&part)? {
            Some((coordinates, kernel)) if kernel.is_empty() => coordinates,
            _ => return Err(GlobeError::Certificate { what: "a mode's part lies in the span of its anchor and its turn" }),
        };
        let (alpha, beta) = (&coordinates[0], &coordinates[1]);
        Ok(GaussianRat::new(alpha + beta * &self.centre, beta * &self.frequency))
    }

    /// **The mode's magnitude and phase series with its carry** ([`PhaseSeries`]) over a series of
    /// states: the states pushed one at a time through [`PhaseReader`].
    pub fn series(&self, states: &[Vec<Rat>]) -> Result<PhaseSeries, GlobeError> {
        let mut reader = self.reader();
        for state in states {
            reader.push(self, state)?;
        }
        Ok(reader.finish())
    }

    /// **A reader of this mode's series, state by state** ([`PhaseReader`]): the series a passage
    /// streams as it executes, holding the output series and the lift's current segment only.
    pub fn reader(&self) -> PhaseReader {
        PhaseReader {
            mode: self.mode,
            points: Vec::new(),
            quadrance: Vec::new(),
            winding: Vec::new(),
            restarts: Vec::new(),
            lift: None,
        }
    }
}

/// [definition; agent-inferred, October 11] **A mode's series being read one state at a time**: the
/// receipt's output series ([`PhaseSeries`]) and the logarithm's lift at the last nonzero point,
/// which the next point continues; no state is kept. [`GaussianChart::series`] is its fold over a
/// series of states.
#[derive(Clone, Debug)]
pub struct PhaseReader {
    mode: usize,
    points: Vec<GaussianRat>,
    quadrance: Vec<Rat>,
    winding: Vec<Option<i64>>,
    restarts: Vec<usize>,
    lift: Option<crate::ratio::LogRatio>,
}

impl PhaseReader {
    /// **Read the next state** on `chart`: its point, quadrance and the whole turns of the lift,
    /// continued from the last nonzero point or anchored anew after a zero.
    pub fn push(&mut self, chart: &GaussianChart, state: &[Rat]) -> Result<(), GlobeError> {
        use crate::ratio::LogRatio;
        let point = chart.read(state)?;
        let tick = self.points.len();
        self.quadrance.push(point.norm_sq());
        if point.is_zero() {
            if self.lift.is_some() {
                self.restarts.push(tick);
            }
            self.lift = None;
            self.winding.push(None);
            self.points.push(point);
            return Ok(());
        }
        let next = match &self.lift {
            Some(current) => current.continued(std::slice::from_ref(&point)).ok(),
            None => None,
        };
        let next = match next {
            Some(next) => next,
            None => {
                if self.lift.is_some() {
                    self.restarts.push(tick);
                }
                LogRatio::new(point.clone(), GaussianRat::one(), 0)?
            }
        };
        self.winding.push(Some(next.winding));
        self.lift = Some(next);
        self.points.push(point);
        Ok(())
    }

    /// The series read so far.
    pub fn finish(self) -> PhaseSeries {
        PhaseSeries {
            mode: self.mode,
            points: self.points,
            quadrance: self.quadrance,
            winding: self.winding,
            restarts: self.restarts,
        }
    }
}

/// [definition; agent-inferred] **A globe's reading of one arrival**: what crossed onto its boundary
/// (`π u`), what the projection did not carry (the residual `u − σπu`, kept) and the modal reading.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GlobeReading {
    pub crossed: Vec<Rat>,
    pub residual: Vec<Rat>,
    pub excitation: Excitation,
}

/// [definition; agent-inferred] **The neck a globe reads**: the projection's width `rank π` and the
/// chord's read rank, with `read_rank ≤ width` (Lean `Transport/HolonicChain.transfer_rank_le_neck_rank`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Neck {
    pub width: usize,
    pub read: ReadRank,
}

/// [definition; agent-inferred] **The perceived class of two arrivals**: one class, with their
/// difference and its exact coordinates in the reported kernel basis; or separated, with the modes on
/// which their readings differ.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PerceivedClass {
    One { difference: Vec<Rat>, coordinates: Vec<Rat> },
    Separated { modes: Vec<usize> },
}

/// [definition; agent-inferred, October 11] **The globe receiver** (module header): an interior `A`
/// read by `C`, its boundary port `B`, and the restriction `π` that projects an arrival onto that
/// port. Its chord is that of `(A, Bπ, C)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GlobeReceiver {
    projection: LinearRestriction,
    chord: CausalChord,
}

impl GlobeReceiver {
    /// A globe: refused unless the projection lands on the boundary port's width.
    pub fn new(interior: ExactRatMatrix, boundary: ExactRatMatrix, read: ExactRatMatrix, projection: LinearRestriction) -> Result<Self, GlobeError> {
        if projection.target_extent() != boundary.columns() {
            return Err(GlobeError::Shape { what: "the projection's target (the boundary port's width)", expected: boundary.columns(), found: projection.target_extent() });
        }
        let source = boundary.multiply(projection.map())?;
        Ok(Self { chord: CausalChord::new(interior, source, read)?, projection })
    }

    pub fn chord(&self) -> &CausalChord {
        &self.chord
    }

    pub fn projection(&self) -> &LinearRestriction {
        &self.projection
    }

    /// **Read an arrival**: its crossing, its kept residual and its modal reading.
    pub fn read(&self, arrival: &[Rat]) -> Result<GlobeReading, GlobeError> {
        self.projection.check_source(arrival)?;
        let source = arrival.to_vec();
        Ok(GlobeReading {
            crossed: self.projection.apply(&source),
            residual: self.projection.residual(&source),
            excitation: self.chord.excite(arrival)?,
        })
    }

    /// **The neck**: `rank π` and the read rank; refused if the read rank exceeds the width, which
    /// would contradict the factorization `H = (C(sI − A)⁻¹B)·π`.
    pub fn neck(&self) -> Result<Neck, GlobeError> {
        let width = self.projection.map().rank()?;
        let read = self.chord.read_rank()?;
        if read.rank > width {
            return Err(GlobeError::Certificate { what: "rank H(s) ≤ rank π through the projection" });
        }
        Ok(Neck { width, read })
    }

    /// **The kernel on arrivals** (`ker π` included).
    pub fn kernel(&self) -> Result<Vec<Vec<Rat>>, GlobeError> {
        self.chord.kernel()
    }

    /// **Compare two arrivals** at this receiver: one perceived class exactly when their difference
    /// excites no mode, with its coordinates in [`Self::kernel`]'s basis.
    pub fn compare(&self, first: &[Rat], second: &[Rat]) -> Result<PerceivedClass, GlobeError> {
        self.projection.check_source(first)?;
        self.projection.check_source(second)?;
        let difference: Vec<Rat> = first.iter().zip(second).map(|(a, b)| a - b).collect();
        let excitation = self.chord.excite(&difference)?;
        if !excitation.readings.is_empty() {
            return Ok(PerceivedClass::Separated { modes: excitation.excited() });
        }
        let kernel = self.kernel()?;
        let m = difference.len();
        let coordinates = if kernel.is_empty() {
            if difference.iter().any(|x| !x.is_zero()) {
                return Err(GlobeError::Certificate { what: "a silent difference lies in the kernel" });
            }
            Vec::new()
        } else {
            let basis = ExactRatMatrix::shaped(m, kernel.len(), (0..m).map(|i| kernel.iter().map(|v| v[i].clone()).collect()).collect())?;
            match basis.preimage_fibre(&difference)? {
                Some((coordinates, _)) => coordinates,
                None => return Err(GlobeError::Certificate { what: "a silent difference lies in the kernel" }),
            }
        };
        Ok(PerceivedClass::One { difference, coordinates })
    }
}

/// [definition] **A globe receiver's refusal.**
#[derive(Clone, Debug, Error, PartialEq, Eq)]
pub enum GlobeError {
    #[error("{what}: expected {expected}, found {found}")]
    Shape { what: &'static str, expected: usize, found: usize },
    #[error("a globe certificate failed: {what}")]
    Certificate { what: &'static str },
    #[error("the step {hop} puts 2/h on an interior line: the Cayley realization has no solve there")]
    CayleyPole { hop: Rat },
    #[error(transparent)]
    Linear(#[from] ExactLinearError),
    #[error(transparent)]
    Polynomial(#[from] ExactPolynomialError),
    #[error(transparent)]
    Holon(#[from] HolonError),
    #[error(transparent)]
    Gaussian(#[from] crate::ratio::gaussian::GaussianError),
}

#[cfg(test)]
mod tests;
