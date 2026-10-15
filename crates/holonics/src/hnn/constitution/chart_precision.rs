//! Receiver-grain precision of the EXISTING normal chart.
//!
//! The material statistic and map keep their signed carries. This numerical codec satisfies
//! `X H + P = I`; a changed grid is usable only after the actual `P` meets `ChartRule::target`.
//! For a coarsening, `X_fine = X_coarse + Delta_X` exactly. Delta_X is reported, not hidden in a
//! learner reset or kept as history. The prox residual and receiver-read bound use the NEW chart.

use super::*;

/// Work and released detail of one actual chart preparation. Counts describe native operator
/// attempts, not arithmetic operations. Residual entries use the original feature indices.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ChartPrecisionReading {
    pub first_exponent: u32,
    pub final_exponent: u32,
    pub lattice_attempts: u32,
    pub certificate_attempts: u32,
    pub coarsening_attempts: u32,
    pub coarsened_levels: u32,
    pub residual: Vec<(usize, usize, Rat)>,
    pub residual_bits: u64,
}

#[derive(Default)]
pub(super) struct SearchWork {
    pub(super) refinements: u32,
    pub(super) certificates: u32,
    pub(super) workspace: u64,
}

impl SearchWork {
    pub(super) fn certify(
        &mut self, block: &[BigInt], gram: &[BigInt], width: usize, shift: u32,
    ) -> Option<(Vec<BigInt>, Rat, u64)> {
        self.certificates = self.certificates.checked_add(1)?;
        let result = certified(block, gram, width, shift)?;
        self.workspace = self.workspace.max(result.2);
        Some(result)
    }
}

/// Search the coarse-to-fine rounding family of ONE certified point. Each candidate is rounded
/// directly from that point, never from a previously rounded candidate (double-rounding can
/// manufacture drift). No monotonic certificate assumption or globally optimal chart is used.
/// This is a present-read numerical policy; it does not prove identical arbitrary future learning.
pub(super) fn compress(
    mut chart: SolvedChart, gram: &GramBlock, rule: &ChartRule, work: &mut SearchWork,
) -> Result<(SolvedChart, ChartPrecisionReading), HnnError> {
    let before = chart.clone();
    let mut reading = ChartPrecisionReading {
        first_exponent: chart.exponent, ..Default::default()
    };
    let s = chart.support.len();
    let retained_inputs = before.block.iter().map(integer_payload_bits).sum::<u64>()
        + chart.block.iter().map(integer_payload_bits).sum::<u64>();
    for exponent in chart.scale..before.exponent {
        reading.coarsening_attempts = reading.coarsening_attempts.checked_add(1)
            .ok_or(HnnError::CountOverflow)?;
        let shift_down = before.exponent - exponent;
        let block: Vec<BigInt> = before.block.iter()
            .map(|q| nearest_shift_wide(q, shift_down)).collect();
        let shift = exponent.checked_add(gram.exponent).ok_or(ExactLinearError::ExtentOverflow)?;
        let Some((_, certificate, workspace)) = work.certify(&block, &gram.coordinates, s, shift) else {
            return Err(ExactLinearError::InverseCertificateFailure.into());
        };
        work.workspace = work.workspace.max(workspace + retained_inputs);
        if certificate <= rule.target() {
            chart.block = block;
            chart.exponent = exponent;
            chart.certificate = certificate;
            reading.coarsened_levels = before.exponent - exponent;
            break;
        }
    }
    let old_scale = BigInt::one() << before.exponent as usize;
    let new_scale = BigInt::one() << chart.exponent as usize;
    for (a, &i) in chart.support.iter().enumerate() {
        for (b, &j) in chart.support.iter().enumerate() {
            let delta = Rat::new(before.block[a * s + b].clone(), old_scale.clone())
                - Rat::new(chart.block[a * s + b].clone(), new_scale.clone());
            if !delta.is_zero() {
                reading.residual_bits += bits(&delta);
                reading.residual.push((i, j, delta));
            }
        }
    }
    // The released exact codec reading is real workspace, not retained flux/history or zero cost.
    work.workspace = work.workspace.max(retained_inputs + reading.residual_bits
        + gram.coordinates.iter().map(integer_payload_bits).sum::<u64>()
        + 8 * (u64::from(before.exponent.max(chart.exponent)) + 2));
    reading.final_exponent = chart.exponent;
    Ok((chart, reading))
}

/// The old rule's derived lattice remains a sufficient search horizon, not a machine-word cap.
/// Begin with the current chart precision (and enough grid to carry the cold scaled identity),
/// refine only on an actual failed certificate, then compress only by actual accepted checks, with each candidate rounded once.
pub(super) fn prepare<F>(
    current: &SolvedChart, gram: GramBlock, scale: u32, n: usize, rule: &ChartRule,
    mut warm: F,
) -> Result<(SolvedChart, Refinement), HnnError>
where F: FnMut(u32) -> Result<Vec<BigInt>, HnnError> {
    let upper = rule.exponent(n, gram.norm).max(scale);
    let first = current.exponent.min(upper).max(gram.norm).max(scale);
    let mut exponent = first;
    let mut attempts = 0u32;
    let mut work = SearchWork::default();
    loop {
        attempts = attempts.checked_add(1).ok_or(HnnError::CountOverflow)?;
        match settled(warm(exponent)?, &gram, exponent, scale, n, rule, &mut work) {
            Ok((chart, mut reading)) => {
                let (chart, mut precision) = compress(chart, &gram, rule, &mut work)?;
                precision.first_exponent = first;
                precision.lattice_attempts = attempts;
                precision.certificate_attempts = work.certificates;
                reading.refinements = work.refinements;
                let shift = chart.exponent.checked_add(gram.exponent)
                    .ok_or(ExactLinearError::ExtentOverflow)?;
                let (p, _, _) = work.certify(&chart.block, &gram.coordinates, chart.support.len(), shift)
                    .ok_or(ExactLinearError::InverseCertificateFailure)?;
                reading.residual_bits = residual_bits(&p, shift);
                // The final check and the exact released codec detail coexist with the chart
                // reading; neither is an uncounted operation after the search's peak was read.
                reading.residual_workspace_bits = reading.residual_workspace_bits.max(
                    work.workspace + precision.residual_bits,
                );
                precision.certificate_attempts = work.certificates;
                reading.precision = precision;
                return Ok((chart, reading));
            }
            Err(HnnError::Linear(ExactLinearError::InverseCertificateFailure)) if exponent < upper => {
                exponent += 1;
            }
            Err(error) => return Err(error),
        }
    }
}
