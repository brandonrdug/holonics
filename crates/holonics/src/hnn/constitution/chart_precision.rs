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
    arithmetic: &mut dyn response::realization::LocalResponseArithmetic,
) -> Result<(SolvedChart, ChartPrecisionReading), HnnError> {
    let before = chart.clone();
    let mut reading = ChartPrecisionReading {
        first_exponent: chart.exponent, ..Default::default()
    };
    let s = chart.support.len();
    let retained_inputs = before.block.iter().map(integer_payload_bits).sum::<u64>()
        + chart.block.iter().map(integer_payload_bits).sum::<u64>();
    // [agent-inferred] The native search first reads its coarsest grid. After a
    // refused batch, double the tested span. This is a binary partition of the
    // SAME ordered grid family, with no monotonicity assumption or fixed bit cap.
    // It avoids materializing an entire fine horizon when a coarse grid accepts.
    let mut first = chart.scale;
    let mut span = 1u32;
    'search: while first < before.exponent {
        let end = first.saturating_add(span).min(before.exponent);
        let blocks = (first..end).map(|exponent| {
            before.block.iter().map(|q| nearest_shift_wide(q, before.exponent-exponent)).collect()
        }).collect::<Vec<Vec<BigInt>>>();
        let shifts=(first..end).map(|e| e.checked_add(gram.exponent).ok_or(ExactLinearError::ExtentOverflow))
            .collect::<Result<Vec<_>,_>>()?;
        let norms=arithmetic.chart_norms(&blocks,&gram.coordinates,s,&shifts)?;
        if norms.len()!=blocks.len() || norms.iter().any(|n| n.is_negative()) {
            return Err(HnnError::Unadmitted { reason: "every native chart has one nonnegative complete residual norm" });
        }
        let inputs=blocks.iter().flatten().chain(&norms).map(integer_payload_bits).sum::<u64>();
        // Conservative common logical product/residual upper bound; actual card traffic and
        // allocation are separately metered. Both realizations owe the same exact norm.
        let batch_workspace=blocks.iter().zip(&shifts).map(|(q,shift)| {
            certificate_workspace(q,&gram.coordinates,s,*shift)
        }).sum::<u64>() + inputs;
        for ((exponent, block), norm) in (first..end).zip(blocks).zip(norms) {
            reading.coarsening_attempts = reading.coarsening_attempts.checked_add(1)
                .ok_or(HnnError::CountOverflow)?;
            let shift = exponent.checked_add(gram.exponent).ok_or(ExactLinearError::ExtentOverflow)?;
            work.certificates = work.certificates.checked_add(1).ok_or(HnnError::CountOverflow)?;
            let certificate=Rat::new(norm,BigInt::one()<<shift as usize);
            work.workspace=work.workspace.max(batch_workspace+retained_inputs);
            if certificate <= rule.target() {
                chart.block=block;chart.exponent=exponent;chart.certificate=certificate;
                reading.coarsened_levels=before.exponent-exponent;
                break 'search;
            }
        }
        first = end;
        span = span.saturating_mul(2);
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
    warm: F,
) -> Result<(SolvedChart, Refinement), HnnError>
where F: FnMut(u32) -> Result<Vec<BigInt>, HnnError> {
    prepare_realized(current, gram, scale, n, rule,
        &mut response::realization::HostLocalResponseArithmetic, warm)
}

pub(super) fn prepare_realized<F>(current: &SolvedChart, gram: GramBlock, scale: u32,
    n: usize, rule: &ChartRule, arithmetic: &mut dyn response::realization::LocalResponseArithmetic,
    mut warm: F) -> Result<(SolvedChart, Refinement), HnnError>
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
                let (chart, mut precision) = compress(chart, &gram, rule, &mut work, arithmetic)?;
                precision.first_exponent = first;
                precision.lattice_attempts = attempts;
                precision.certificate_attempts = work.certificates;
                reading.refinements = work.refinements;
                let shift = chart.exponent.checked_add(gram.exponent)
                    .ok_or(ExactLinearError::ExtentOverflow)?;
                let (p, certificate, _) = work.certify(&chart.block, &gram.coordinates, chart.support.len(), shift)
                    .ok_or(ExactLinearError::InverseCertificateFailure)?;
                if certificate != chart.certificate || certificate > rule.target() {
                    return Err(HnnError::Realization { what: "the selected chart independently closes XH+P=I at its actual receiver target" });
                }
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
