//! Numerical placement of an already prepared local material direction.
//!
//! This interface grants no comparison, lineage, step, precision or publication
//! authority. The caller supplies the contemporary complete D and Gram M; the
//! realization returns exactly sum_r D_r M D_r^T or refuses before publication.
//!
//! Native chart precision is a different operation: its certificate is
//! `X H + P = I`, and coarsening reports `X_fine = X_coarse + Delta_X`.
//! `H + r_H` and `W + r_W`, their grains, and those residuals remain native.
//! Their interaction-driven changes produce the NEXT complete D/M here. Every
//! rational scale and signed remainder in these operands must cross losslessly;
//! integer limb count is only storage and never selects a model tolerance.
//! An expanded device owner of chart preparation would also owe P, Delta_X and
//! the material carries; this exact contraction does not replace that owner.
use crate::hnn::HnnError;
use crate::ratio::Rat;
use num_bigint::BigInt;

pub trait LocalResponseArithmetic {
    /// Exact row-sum residual norms for the supplied native grid decoders.
    /// Grid selection and the selected chart's full P check remain native.
    fn chart_norms(
        &mut self,
        blocks: &[Vec<BigInt>],
        gram: &[BigInt],
        width: usize,
        shifts: &[u32],
    ) -> Result<Vec<BigInt>, HnnError> {
        if blocks.len() != shifts.len() {
            return Err(HnnError::Unadmitted {
                reason: "each native chart has its own exact residual decoder",
            });
        }
        let products = self.chart_products(blocks, gram, width)?;
        Ok(products
            .iter()
            .zip(shifts)
            .map(|(p, shift)| {
                let one = BigInt::from(1u32) << *shift as usize;
                (0..width)
                    .map(|i| {
                        (0..width)
                            .map(|j| {
                                use num_traits::Signed;
                                ((if i == j {
                                    one.clone()
                                } else {
                                    BigInt::from(0u32)
                                }) - &p[i * width + j])
                                    .abs()
                            })
                            .sum::<BigInt>()
                    })
                    .max()
                    .unwrap_or_else(|| BigInt::from(0u32))
            })
            .collect())
    }

    /// Complete integer products Q_e H for independent, natively rounded chart candidates.
    /// The native receiver selects the grid and computes P and signed Delta_X; this method
    /// cannot alter precision, the carried material, or publication authority.
    fn chart_products(
        &mut self,
        blocks: &[Vec<BigInt>],
        gram: &[BigInt],
        width: usize,
    ) -> Result<Vec<Vec<BigInt>>, HnnError> {
        let extent = width.checked_mul(width).ok_or(HnnError::CountOverflow)?;
        if gram.len() != extent || blocks.iter().any(|q| q.len() != extent) {
            return Err(HnnError::Unadmitted {
                reason: "complete chart products keep their native square domain",
            });
        }
        Ok(blocks
            .iter()
            .map(|q| {
                (0..extent)
                    .map(|at| {
                        let (i, j) = (at / width, at % width);
                        (0..width)
                            .map(|k| &q[i * width + k] * &gram[k * width + j])
                            .sum()
                    })
                    .collect()
            })
            .collect())
    }

    fn gram(&mut self, rows: &[Vec<Rat>], metric: &[Vec<Rat>]) -> Result<Rat, HnnError>;
}

/// CPU reference for the same contraction, with no changed material policy.
pub struct HostLocalResponseArithmetic;

impl LocalResponseArithmetic for HostLocalResponseArithmetic {
    fn gram(&mut self, rows: &[Vec<Rat>], metric: &[Vec<Rat>]) -> Result<Rat, HnnError> {
        let n = metric.len();
        if rows.iter().any(|r| r.len() != n) || metric.iter().any(|r| r.len() != n) {
            return Err(HnnError::Unadmitted {
                reason: "the actual normal direction and carried Gram have complete equal dimensions",
            });
        }
        Ok(rows
            .iter()
            .map(|r| {
                (0..n)
                    .map(|i| (0..n).map(|j| &r[i] * &metric[i][j] * &r[j]).sum::<Rat>())
                    .sum::<Rat>()
            })
            .sum())
    }
}
