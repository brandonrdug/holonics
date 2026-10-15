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

pub trait LocalResponseArithmetic {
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
