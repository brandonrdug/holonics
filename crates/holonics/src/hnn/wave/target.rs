//! **The physical target face**: the port's learned receiving relation as a causal, damped and carried
//! instance of the existing exogenous target law (Lean `TargetFace`; the LibriSpeech record §12; Codex's law
//! review e7e2a61d and 78fe3f01, adopted; Refs #73 #62).
//!
//! [definition; agent-inferred, October 10] **What it retains.** For one fixed reader (its units, symmetric
//! positive semidefinite metric `G`), one carrier chart and one declared prior `H₀ = 2^k I`, `W₀ = 0`:
//! - the map `W` on its bounded carry ([`super::MapCarrier`], the budgeted lattice carry);
//! - the Gram `H = H₀ + Σ f fᵀ` and the target cross statistic `B = W₀H₀ + Σ y fᵀ` of the comparisons that
//!   actually reached it: `f` the producing carrier frozen at its pending slot, `y` the actual observed reading.
//!   They are exact, on the product of the admitted lattices of `f` and `y`, each arrival admitted on them, so no
//!   tail is released. Their bits grow only with the integer magnitude, reported per arrival. Fixed-size
//!   statistics, not a passage list.
//!
//! [definition] **One arrival** (`F = f fᵀ`, `T = y fᵀ`, `H′ = H + F`, `B′ = B + T`):
//! - the old normal residual `R = W H − B` (a carried map does not satisfy `W H = B`) and the innovation
//!   `U = B′ − W H′ = T − W F − R`;
//! - the metric-preconditioned unit step `D = U X̂` with `X̂ = H′⁻¹` exact (the chart defect `1 − X̂H′` is zero).
//!   It differs from the old Euclidean ray `G(y − W f) fᵀ`, and the difference is the law's: `D` is the descent
//!   direction of the cumulative comparison, not of the sample;
//! - the cumulative comparison `J(W) = ½ tr(G W H′ Wᵀ) − tr(G W B′ᵀ)` (the reached physical quadratic
//!   comparisons plus the `H₀`-centred prior, up to a constant), its descent covector `G U`, and along `D` the
//!   exact reads `a = tr(G U Dᵀ)`, `C = tr(G D H′ Dᵀ)` into the unchanged
//!   [`crate::holon::deposition::CertifiedStep`];
//! - the ideal `W_i = W + η D`, carried per entry to `W′ = W_i + c_W`, with `c_W = r − r′ − e`;
//! - checked exactly: `J(W_i) ≤ J(W) − η a / 2`; the carried defect
//!   `J(W′) − J(W_i) = tr(G (W_i H′ − B′) c_Wᵀ) + ½ tr(G c_W H′ c_Wᵀ)`; and the complete residual
//!   `W′H′ − B′ = −(1 − η) U − η U (1 − X̂ H′) + c_W H′`;
//! - published only where `J(W′) ≤ J(W)`, the cumulative nonincrease. A candidate that would raise `J` is
//!   refused whole ([`HnnError::CarriedStepRaises`]): neither the map nor the statistics change, and the arrival
//!   is not absorbed.
//! - Where nothing descends (`a = 0`) the statistics still absorb the arrival and the map is held: a
//!   statistics-only receipt ([`TargetStep::moved`] false). The map's deposit clock counts published nonzero map
//!   updates only; the statistics count arrivals absorbed.
//!
//! [definition; Codex's review 4c04a704] **Scope.**
//! - The chart is the exact host inverse of each arrival's `H′` (`ExactRatMatrix::inverse`, both identities
//!   `X̂H′ = I` and `H′X̂ = I` checked, with `C = a`). It is not the resident `NormalLaw` solved chart, and no
//!   hardware or scaled HNN claim follows. Its cost is charged per arrival.
//! - The carrier lattice and the reading lattice are the declarations' (the Word's transients' lattice, which
//!   the junctions split the anchor on and `Ring::rotate` permutes, and the recording port's state lattice), passed
//!   in by the consumer and admitted per arrival, never hard-coded here.
//! - The declared prior `H₀ = I` (`k = 0`) is held, not located from the speech. The data comparison and the
//!   prior's share are reported apart ([`TargetReceiving::objectives`]). A prior-dominated outcome is measured as
//!   such, not credited as acquisition.
//! - **Two certificates, not one.** The step descends the cumulative, prior-weighted comparison `J`. It may trade
//!   one sample against others: the old own-sample nonincrease of [`super::PhysicalReceiving`] is not promised,
//!   and the cumulative certificate does not supply it.
//! - Lean `TargetFace` owns the exact exogenous identity. The damped, carried residual and the physical-metric
//!   certificate here are agent-derived extensions, checked exactly per arrival, not formal-checked.
//!
//! [definition; Codex's source review 5640496b] **The executed realization is the full step.** With the exact
//! chart `X̂ = H′⁻¹`, `C = a` and no covector bound, `CertifiedStep` gives `η = 1`, so each moving arrival's ideal
//! candidate is `W_i = B′H′⁻¹`, the cumulative regularized normal solution of the reached comparisons, whatever
//! the old `W`; the published map is its carried candidate. It is still a causal online law (each arrival reads
//! only the current statistics and the new comparison), not the diagnostic's exterior solve. The damped case
//! `η < 1` is the law's general form and is not executed here. Its behaviour is the prior's at `H₀ = I` when the
//! reached Gram is small against it, which a read reports.
//!
//! [definition; Codex's source review 5640496b] **The declaration is bound.** The face keeps the reader it was
//! founded with (units, metric) and the carrier chart's declaration (the receiving ring and epoch it reads);
//! a receipt, a prediction or an objective under another reader, and an arrival from another ring or epoch, are
//! refused, so `B` never mixes incompatible coordinates.
//!
//! [definition] **Why it is the machine's own iterate.** Each arrival uses only the current state and the newly
//! reached comparison, the exact chart, `η` and the bounded carry; there is no end-of-training pass and no batch
//! solver. In the exact, uncarried, `η = 1` limit `W` equals the cumulative regularized normal solution `B H⁻¹`:
//! that is the target law's own content, stated, not hidden. With carry or `η < 1` the residual above is its
//! measure. Nothing here claims usefulness on unseen material.

use num_traits::{One, Zero};

use super::{MapCarrier, ModalReader};

mod sealed {
    /// Only the crate's certified metrics implement [`super::ReadingMetric`].
    pub trait Sealed {}
    impl Sealed for super::ModalReader {}
    impl Sealed for super::DeclaredMetric {}
}

/// [definition; agent-inferred, October 11; the LibriSpeech record §17; the reviewer's 63f70d4b, 788fb3b4] **A reading
/// metric** a target face is founded on: the reading's width and its metric `G v`, with equality binding the face to
/// it. The target law below uses nothing else of its reader. Sealed: only the modal reader (the storage metric of its
/// resonator) and a [`DeclaredMetric`] admitted by the inertia owner implement it, so no foreign implementation can
/// bypass the certificate.
pub trait ReadingMetric: sealed::Sealed + Clone + PartialEq + std::fmt::Debug {
    /// The reading's width.
    fn width(&self) -> usize;
    /// `G v`.
    fn metric(&self, v: &[Rat]) -> Result<Vec<Rat>, HnnError>;
}

impl ReadingMetric for ModalReader {
    fn width(&self) -> usize {
        ModalReader::width(self)
    }

    fn metric(&self, v: &[Rat]) -> Result<Vec<Rat>, HnnError> {
        ModalReader::metric(self, v)
    }
}

/// [definition; agent-inferred, October 11; the LibriSpeech record §17; the reviewer's 63f70d4b] **A declared metric**:
/// an exact matrix `G` admitted only when it is a symmetric form with no negative inertia, read by the inertia owner
/// (`ratio::linear::inertia`: exact symmetric pivoting and Schur congruences, the hyperbolic `2 × 2` case included),
/// as the resonator's storage admission reads it. Anything else is refused.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeclaredMetric {
    metric: ExactRatMatrix,
}

impl DeclaredMetric {
    /// Admit `metric` by its certificate.
    pub fn certified(metric: ExactRatMatrix) -> Result<Self, HnnError> {
        let form = crate::hnn::contact::symmetric(&metric)?;
        if crate::ratio::linear::inertia::inertia(&form).negative != 0 {
            return Err(HnnError::Unadmitted { reason: "a declared metric is a symmetric form with no negative inertia" });
        }
        Ok(Self { metric })
    }

    /// The admitted matrix `G`.
    pub fn matrix(&self) -> &ExactRatMatrix {
        &self.metric
    }
}

impl ReadingMetric for DeclaredMetric {
    fn width(&self) -> usize {
        self.metric.rows()
    }

    fn metric(&self, v: &[Rat]) -> Result<Vec<Rat>, HnnError> {
        Ok(self.metric.apply(v)?)
    }
}
use crate::hnn::HnnError;
use crate::hnn::constitution::{BudgetedCarry, Carrier, Lattice};
use crate::ratio::linear::ExactRatMatrix;
use crate::ratio::{Rat, integer};

/// [definition] **The physical target face** (module header).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TargetReceiving<M = ModalReader> {
    reader: M,
    chart: (usize, usize),
    map: Vec<Vec<Rat>>,
    carrier: MapCarrier,
    gram: Vec<Vec<Rat>>,
    cross: Vec<Vec<Rat>>,
    prior: u32,
    features: Lattice,
    targets: Lattice,
    absorbed: u64,
}

/// [definition] **One arrival's reading** (module header; Codex's source review 971fafca): whether a
/// positive-alignment update was published (`moved`: the carry may then move only remainders, so `stepped` counts
/// the map coordinates whose lattice point actually changed), the certified step (absent where nothing descends),
/// the absorbed-data comparison `J` before, at the ideal and at the published candidate (over the arrivals the
/// statistics absorbed plus this one, with the declared prior, up to the target-energy constant), the carried
/// defect, the map's clock and the carry's precision, and the bits of the map, its remainders, the statistics and
/// the chart.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TargetStep {
    pub moved: bool,
    /// Map coordinates whose lattice point changed (`BudgetedCarry::stepped`); zero where nothing was published.
    pub stepped: u64,
    /// The carry's precision `k_m` at a published step.
    pub precision: Option<u32>,
    pub step: Option<crate::holon::deposition::CertifiedStep>,
    pub before: Rat,
    pub ideal: Rat,
    pub after: Rat,
    pub defect: Rat,
    pub clock: u64,
    pub absorbed: u64,
    pub map_bits: u64,
    pub remainder_bits: u64,
    pub statistic_bits: u64,
    /// The exact chart's bits (`X̂ = H′⁻¹`), charged per arrival.
    pub chart_bits: u64,
}

/// Column `j` of a row-major `m × n` matrix.
fn column(m: &[Vec<Rat>], j: usize) -> Vec<Rat> {
    m.iter().map(|row| row[j].clone()).collect()
}

fn dot(a: &[Rat], b: &[Rat]) -> Rat {
    a.iter().zip(b).map(|(x, y)| x * y).sum()
}

fn bits(m: &[Vec<Rat>]) -> u64 {
    m.iter().flatten().map(|x| x.numer().bits() + x.denom().bits()).sum()
}

/// `M N` for row-major matrices.
fn product(m: &[Vec<Rat>], n: &[Vec<Rat>]) -> Vec<Vec<Rat>> {
    let inner = n.len();
    let columns = n.first().map_or(0, Vec::len);
    m.iter()
        .map(|row| (0..columns).map(|j| (0..inner).map(|k| &row[k] * &n[k][j]).sum()).collect())
        .collect()
}

fn minus(a: &[Vec<Rat>], b: &[Vec<Rat>]) -> Vec<Vec<Rat>> {
    a.iter().zip(b).map(|(x, y)| x.iter().zip(y).map(|(p, q)| p - q).collect()).collect()
}

impl<M: ReadingMetric> TargetReceiving<M> {
    /// **The face at its prior** (module header): bound to `reader` (its rows are the reader's width) and to the
    /// carrier chart's declaration `chart = (receiving ring, epoch)`; `W₀ = 0` on the bounded carry declared by
    /// output grain `L_R` and operand bound `X` (as [`super::PhysicalReceiving::carried`]), `H₀ = 2^k I`, `B₀ = 0`,
    /// and the admitted lattices of the carriers `f` and the readings `y`. Refused as the bounded carrier is.
    #[allow(clippy::too_many_arguments)]
    pub fn founded(
        reader: &M,
        chart: (usize, usize),
        columns: usize,
        prior: u32,
        grain: u64,
        bound: u64,
        features: Lattice,
        targets: Lattice,
    ) -> Result<Self, HnnError> {
        let rows = reader.width();
        let carried = super::PhysicalReceiving::carried(rows, columns, grain, bound)?;
        let carrier = carried.carrier().expect("a carried map has its carrier").clone();
        let scale = Rat::from_integer(num_bigint::BigInt::one() << prior as usize);
        let gram = (0..columns)
            .map(|i| (0..columns).map(|j| if i == j { scale.clone() } else { Rat::zero() }).collect())
            .collect();
        Ok(Self {
            reader: reader.clone(),
            chart,
            map: vec![vec![Rat::zero(); columns]; rows],
            carrier,
            gram,
            cross: vec![vec![Rat::zero(); columns]; rows],
            prior,
            features,
            targets,
            absorbed: 0,
        })
    }

    /// The published map `W`.
    pub fn map(&self) -> &[Vec<Rat>] {
        &self.map
    }

    /// The map's bounded carrier.
    pub fn carrier(&self) -> &MapCarrier {
        &self.carrier
    }

    /// The retained Gram `H` and target cross statistic `B`.
    pub fn statistics(&self) -> (&[Vec<Rat>], &[Vec<Rat>]) {
        (&self.gram, &self.cross)
    }

    /// The prior's exponent `k` (`H₀ = 2^k I`) and the arrivals the statistics absorbed.
    pub fn prior_and_absorbed(&self) -> (u32, u64) {
        (self.prior, self.absorbed)
    }

    /// The carrier chart's declaration: the receiving ring and the epoch the face reads.
    pub fn chart(&self) -> (usize, usize) {
        self.chart
    }

    /// The reader (metric) the face was founded with.
    pub fn reader(&self) -> &M {
        &self.reader
    }

    /// Refused unless `reader` is the one the face was founded with.
    fn admit_reader(&self, reader: &M) -> Result<(), HnnError> {
        if *reader != self.reader {
            return Err(HnnError::Unadmitted { reason: "a target face reads under the reader (units, metric) it was founded with" });
        }
        Ok(())
    }

    /// **The produced reading** `ŷ = W f` under the founding reader; refused for another reader or a carrier of
    /// another width.
    pub fn predict(&self, reader: &M, carrier: &[Rat]) -> Result<Vec<Rat>, HnnError> {
        self.admit_reader(reader)?;
        if carrier.len() != self.gram.len() {
            return Err(HnnError::Shape { what: "a carrier read by the target face", expected: self.gram.len(), found: carrier.len() });
        }
        Ok(self.map.iter().map(|row| dot(row, carrier)).collect())
    }

    /// `G` applied to each column of an `m × n` matrix, returned row-major.
    fn metric_columns(reader: &M, m: &[Vec<Rat>]) -> Result<Vec<Vec<Rat>>, HnnError> {
        let columns = m.first().map_or(0, Vec::len);
        let applied = (0..columns).map(|j| reader.metric(&column(m, j))).collect::<Result<Vec<_>, _>>()?;
        Ok((0..m.len()).map(|i| (0..columns).map(|j| applied[j][i].clone()).collect()).collect())
    }

    /// `tr(G M N Pᵀ)` for `m × n` `M`, `P` and `n × n` `N`: `Σ_(j,k) N_jk ⟨P[:,k] … ⟩` read as
    /// `Σ_(j,k) N_jk ⟨M[:,j], G P[:,k]⟩`.
    fn form(reader: &M, m: &[Vec<Rat>], n: &[Vec<Rat>], p: &[Vec<Rat>]) -> Result<Rat, HnnError> {
        let gp = Self::metric_columns(reader, p)?;
        let columns = n.len();
        let mut total = Rat::zero();
        for j in 0..columns {
            let mj = column(m, j);
            for k in 0..columns {
                if !n[j][k].is_zero() {
                    total += &n[j][k] * dot(&mj, &column(&gp, k));
                }
            }
        }
        Ok(total)
    }

    /// `tr(G M Pᵀ) = Σ_j ⟨M[:,j], G P[:,j]⟩`.
    fn pairing(reader: &M, m: &[Vec<Rat>], p: &[Vec<Rat>]) -> Result<Rat, HnnError> {
        let gp = Self::metric_columns(reader, p)?;
        let columns = m.first().map_or(0, Vec::len);
        Ok((0..columns).map(|j| dot(&column(m, j), &column(&gp, j))).sum())
    }

    /// **The cumulative comparison** `J(W) = ½ tr(G W H Wᵀ) − tr(G W Bᵀ)` at statistics `(H, B)`.
    fn objective(reader: &M, w: &[Vec<Rat>], h: &[Vec<Rat>], b: &[Vec<Rat>]) -> Result<Rat, HnnError> {
        Ok(Self::form(reader, w, h, w)? / integer(2) - Self::pairing(reader, w, b)?)
    }

    /// **The absorbed-data comparison of the published map** at the retained statistics, with its prior, and on
    /// the absorbed data alone (`H₀` and `B₀` subtracted); their difference is the prior's contribution
    /// `2^k tr(G W Wᵀ)/2`. Zero's is `0` on both (the target-energy constant omitted). It is over the arrivals the
    /// statistics absorbed: a refused arrival is not in it (Codex's source review 971fafca).
    pub fn objectives(&self, reader: &M) -> Result<(Rat, Rat), HnnError> {
        self.admit_reader(reader)?;
        let total = Self::objective(reader, &self.map, &self.gram, &self.cross)?;
        let scale = Rat::from_integer(num_bigint::BigInt::one() << self.prior as usize);
        let prior = Self::pairing(reader, &self.map, &self.map)? * scale / integer(2);
        Ok((total.clone(), total - prior))
    }

    /// **Receive one arrival** (module header): the carrier `f` frozen at its pending slot and the reading `y`
    /// of the comparison that reached it. Refused before any change on a shape mismatch, a carrier or reading off
    /// its admitted lattice, a failed exact check, or a candidate that would raise `J`.
    pub(crate) fn receive(&mut self, reader: &M, carrier: &[Rat], observed: &[Rat]) -> Result<TargetStep, HnnError> {
        self.admit_reader(reader)?;
        let (rows, columns) = (self.map.len(), self.gram.len());
        if carrier.len() != columns || observed.len() != rows || reader.width() != rows {
            return Err(HnnError::Shape { what: "a target face's carrier and reading", expected: columns + rows, found: carrier.len() + observed.len() });
        }
        // The declared operand bound ‖f‖₁ ≤ X is enforced here, whole (Codex's source review 971fafca).
        let norm: Rat = carrier.iter().map(num_traits::Signed::abs).sum();
        if norm > Rat::from_integer(self.carrier.bound.into()) {
            return Err(HnnError::Unadmitted { reason: "a target face's carrier within its declared operand bound ‖f‖₁ ≤ X" });
        }
        // The absorbed count, checked before anything is published.
        let absorbed = self.absorbed.checked_add(1).ok_or(HnnError::Unadmitted { reason: "a target face's absorbed count within u64" })?;
        if !carrier.iter().all(|x| self.features.contains(x)) || !observed.iter().all(|x| self.targets.contains(x)) {
            return Err(HnnError::Unadmitted { reason: "a target face's arrival lies on its admitted carrier and reading lattices" });
        }
        let gram: Vec<Vec<Rat>> = (0..columns).map(|i| (0..columns).map(|j| &self.gram[i][j] + &carrier[i] * &carrier[j]).collect()).collect();
        let cross: Vec<Vec<Rat>> = (0..rows).map(|i| (0..columns).map(|j| &self.cross[i][j] + &observed[i] * &carrier[j]).collect()).collect();
        let innovation = minus(&cross, &product(&self.map, &gram));
        let inverse = ExactRatMatrix::shaped(columns, columns, gram.clone())?.inverse()?;
        let solved: Vec<Vec<Rat>> = (0..columns).map(|i| inverse.row(i).expect("in range").to_vec()).collect();
        let identity: Vec<Vec<Rat>> =
            (0..columns).map(|i| (0..columns).map(|j| if i == j { Rat::one() } else { Rat::zero() }).collect()).collect();
        if product(&solved, &gram) != identity || product(&gram, &solved) != identity {
            return Err(HnnError::Unadmitted { reason: "the target face's exact chart X̂H′ = H′X̂ = I" });
        }
        let unit = product(&innovation, &solved);
        let alignment = Self::pairing(reader, &unit, &innovation)?;
        let curvature = Self::form(reader, &unit, &gram, &unit)?;
        if curvature != alignment {
            return Err(HnnError::Unadmitted { reason: "the target face's exact chart gives C = a" });
        }
        let step = crate::holon::deposition::CertifiedStep::certify(&alignment, &curvature, &Rat::zero())?;
        let before = Self::objective(reader, &self.map, &gram, &cross)?;
        let statistic_bits = bits(&gram) + bits(&cross);
        let chart_bits = bits(&solved);
        let Some(certified) = step.clone() else {
            // Nothing descends: the statistics absorb the arrival and the map is held.
            self.gram = gram;
            self.cross = cross;
            self.absorbed = absorbed;
            return Ok(TargetStep {
                moved: false,
                stepped: 0,
                precision: None,
                step,
                ideal: before.clone(),
                after: before.clone(),
                before,
                defect: Rat::zero(),
                clock: self.carrier.clock,
                absorbed: self.absorbed,
                map_bits: bits(&self.map),
                remainder_bits: self.carrier.remainder_bits(),
                statistic_bits,
                chart_bits,
            });
        };
        let eta = certified.step.clone();
        let ideal: Vec<Vec<Rat>> = self.map.iter().zip(&unit).map(|(w, d)| w.iter().zip(d).map(|(x, y)| x + &eta * y).collect()).collect();
        let j_ideal = Self::objective(reader, &ideal, &gram, &cross)?;
        if j_ideal > &before - &eta * &alignment / integer(2) {
            return Err(HnnError::Unadmitted { reason: "the target face's ideal certificate J(W_i) ≤ J(W) − η a / 2" });
        }
        // The map's bounded carry, staged.
        let clock = self.carrier.clock.checked_add(1).ok_or(HnnError::Unadmitted { reason: "a deposit clock within u64" })?;
        let mut carry = self.carrier.carry.clone();
        let mut at = BudgetedCarry::new(self.carrier.lattice, clock);
        let old: Vec<Rat> = self.map.iter().flatten().cloned().collect();
        let update: Vec<Rat> = unit.iter().flatten().map(|d| &eta * d).collect();
        let mut new = old.clone();
        carry.deposit_all(&mut at, Carrier::Map, &mut new, &update);
        let released: std::collections::BTreeMap<usize, Rat> =
            at.released().into_iter().filter(|(c, _, _)| *c == Carrier::Map).map(|(_, k, e)| (k, e)).collect();
        let half = self.carrier.lattice.unit() / integer(2);
        let mut shift = vec![vec![Rat::zero(); columns]; rows];
        for k in 0..old.len() {
            let (r_old, r_new) = (self.carrier.carry.remainder(k), carry.remainder(k));
            let e = released.get(&k).cloned().unwrap_or_else(Rat::zero);
            if &new[k] - &old[k] + &r_new - &r_old + &e != update[k]
                || !self.carrier.lattice.contains(&new[k])
                || -&half > r_new
                || r_new >= half
            {
                return Err(HnnError::Unadmitted { reason: "the target face's carry accounting W′ − W + r′ − r + e = Δ, on the lattice" });
            }
            shift[k / columns][k % columns] = r_old - r_new - e;
        }
        let candidate: Vec<Vec<Rat>> = new.chunks(columns).map(<[Rat]>::to_vec).collect();
        let after = Self::objective(reader, &candidate, &gram, &cross)?;
        // The carried defect, exactly.
        let defect = &after - &j_ideal;
        let expected = Self::pairing(reader, &minus(&product(&ideal, &gram), &cross), &shift)?
            + Self::form(reader, &shift, &gram, &shift)? / integer(2);
        if defect != expected {
            return Err(HnnError::Unadmitted { reason: "the target face's carried defect tr(G(W_i H′ − B′)c_Wᵀ) + ½tr(G c_W H′ c_Wᵀ)" });
        }
        // The complete residual: W′H′ − B′ = −(1 − η)U − ηU(1 − X̂H′) + c_W H′.
        let chart_defect = minus(
            &(0..columns).map(|i| (0..columns).map(|j| if i == j { Rat::one() } else { Rat::zero() }).collect::<Vec<_>>()).collect::<Vec<_>>(),
            &product(&solved, &gram),
        );
        let residual = minus(&product(&candidate, &gram), &cross);
        let complete: Vec<Vec<Rat>> = (0..rows)
            .map(|i| {
                (0..columns)
                    .map(|j| {
                        -(Rat::one() - &eta) * &innovation[i][j] - &eta * &product(&innovation, &chart_defect)[i][j]
                            + &product(&shift, &gram)[i][j]
                    })
                    .collect()
            })
            .collect();
        if residual != complete {
            return Err(HnnError::Unadmitted { reason: "the target face's complete residual −(1 − η)U − ηU(1 − X̂H′) + c_W H′" });
        }
        if after > before {
            return Err(HnnError::CarriedStepRaises { before, ideal: j_ideal, carried: after });
        }
        self.map = candidate;
        self.carrier.carry = carry;
        if at.moved() {
            self.carrier.clock = clock;
        }
        self.gram = gram;
        self.cross = cross;
        self.absorbed = absorbed;
        Ok(TargetStep {
            moved: true,
            stepped: at.stepped(),
            precision: Some(at.precision()),
            step,
            before,
            ideal: j_ideal,
            after,
            defect,
            clock: self.carrier.clock,
            absorbed: self.absorbed,
            map_bits: bits(&self.map),
            remainder_bits: self.carrier.remainder_bits(),
            statistic_bits,
            chart_bits,
        })
    }
}
