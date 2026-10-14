//! A bounded adaptive exchange of confidence between two receiving constitutions.
//!
//! [agent-inferred, October 14] The complete precision is `G = H + r_H`, not just the
//! stored Gram. At the actual fixed prior `P = 2^k I`, `b = tr(P^-1 (G-P))` is
//! dimensionless. A nonstoring passive contact supplies an attained transmission
//! fraction `omega = W_sink/L_source`. One directed exchange is
//! `d = omega b_source/(1+omega)`. The donor keeps `P+r(G-P)`, where
//! `r = (b_source-d)/b_source`; the recipient receives `(d/e) A`, where its genuine
//! reached feature form is `A = sum w f f^T` and `e = tr(P^-1 A)`.
//!
//! The transfer is an adaptive confidence policy, not new observations, a
//! future-sufficient quotient, or a certified decrease. It preserves the maps,
//! map remainders, phase statistics and located priors. The ordinary numerical
//! response subsequently consumes its ORIGINAL samples once. A held exchange
//! leaves that response active; there is no successor search or score reread.
//!
//! This numerical owner issues no source, current, clock, contact-registration or
//! publication authority. Its consumer must admit the original comparison first,
//! bind these readings to one attained interval of one Resident, prepare this
//! pair before the same ordinary response, and publish both loci atomically.
//! Prior motion, paired ports and installed codecs are outside this first scope.

use super::*;
use crate::holon::element::ContactConstitution;

/// The already-attained receiving comparison's original alignment and rate.
/// The odometer defect is separate; `eta*a` is uncertified first-order
/// comparison-score pressure, never measured bits removed. Quadrance is not
/// accepted as a substitute for alignment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AttainedEffort {
    pub original_alignment: Rat,
    pub applied_rate: Rat,
    pub odometer_defect: Rat,
}

/// Signed readings of one actual nonstoring contact interval, oriented source to
/// sink. Energies are sums of `h G_a |wave|^2/4` over that SAME interval.
/// `source_work` leaves the source ring; `sink_work` enters the sink ring.
/// Both defects have the native balance's added-work sign:
/// `source_work - sink_work = heat - solve_defect - split_defect`.
/// These are attained readings, not fabricated driving waves or a new observer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AttainedContact {
    pub contact: usize,
    pub source_ring: usize,
    pub sink_ring: usize,
    pub outgoing_energy: [Rat; 2],
    pub source_work: Rat,
    pub sink_work: Rat,
    pub heat: Rat,
    pub solve_defect: Rat,
    pub split_defect: Rat,
}

/// A receiving locus's actual normal law and the original incoming samples.
/// `prior_scale` binds the fixed prior used by the attained readings. The
/// publisher additionally binds its actual material/source/clock issuance.
pub struct ConfidenceLocus<'a> {
    pub ring: usize,
    pub law: &'a NormalLaw,
    pub rule: ChartRule,
    pub prior_scale: u32,
    pub samples: &'a [Sample],
    pub effort: Option<&'a AttainedEffort>,
}

/// A reason to leave confidence alone. Ordinary source admission and learning
/// still belong to the original response; this enum cannot authorize either.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ConsolidationHold {
    MissingContact,
    ForeignPair,
    StoringOrActiveContact,
    InvalidTransmission,
    ContactBalance,
    MissingOrNonpositiveEffort,
    UphillPermission,
    UnsupportedReceivingLaw,
    ForeignPrior,
    InvalidObservation,
    NoRecipientObservation,
    InvalidPrecision,
    NonpositiveDonorConfidence,
    RoundedGramNotPositive,
    ChartUnavailable,
    PairBudget,
}

/// Attained work counters. Arithmetic-operation and peak-workspace metering are
/// unavailable here: the inertia/chart owners do not expose them. The publisher
/// must charge their attempted workspace too, not infer it from these counters.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ConsolidationWork {
    pub observation_terms: usize,
    pub chart_attempts: usize,
    /// Refinements from successful chart returns only; a refused chart's
    /// internal arithmetic work is not exposed by that owner.
    pub completed_chart_refinements: u64,
    pub pair_bits_before: u64,
    pub pair_bits_after: Option<u64>,
    pub reading_ratio_bits: u64,
}

/// Exact numerical readings of the policy, separate from genuine evidence.
/// No copy of a producing Word or past observation is retained here.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConfidenceExchangeReading {
    pub rings: [usize; 2],
    pub fraction: Rat,
    pub transferred: Rat,
    pub confidence_before: [Rat; 2],
    pub confidence_after: [Rat; 2],
    pub observation_mass: [Rat; 2],
    pub contact: AttainedContact,
    pub effort: [AttainedEffort; 2],
    pub work: ConsolidationWork,
}

/// Staged laws only; the existing Resident consumer owns publication. Held
/// returns no replacement laws and therefore cannot suppress ordinary learning.
#[derive(Debug)]
pub enum ConfidenceExchange {
    Held {
        reason: ConsolidationHold,
        work: ConsolidationWork,
    },
    Prepared {
        laws: Box<[NormalLaw; 2]>,
        reading: Box<ConfidenceExchangeReading>,
    },
}

fn held(reason: ConsolidationHold, work: ConsolidationWork) -> ConfidenceExchange {
    ConfidenceExchange::Held { reason, work }
}

fn precision(locus: &ConfidenceLocus<'_>) -> Result<(Vec<Vec<Rat>>, Rat), ConsolidationHold> {
    let law = locus.law;
    let (m, n) = (law.map.rows(), law.map.columns());
    if m == 0
        || m % 2 != 0
        || n == 0
        || law.phase.is_none()
        || law.located.is_none()
        || law.symmetry.is_some()
        || law.map_codec.is_some()
        || law.carrier != crate::hnn::receiving::ReceivingCarrier::Anchor
    {
        return Err(ConsolidationHold::UnsupportedReceivingLaw);
    }
    if locus.prior_scale != law.chart.scale {
        return Err(ConsolidationHold::ForeignPrior);
    }
    let extent = n
        .checked_mul(n)
        .ok_or(ConsolidationHold::InvalidPrecision)?;
    let half = locus.rule.lattice.unit() * rat(1, 2);
    if law.gram.len() != n
        || law.gram.iter().any(|row| row.len() != n)
        || law
            .gram
            .iter()
            .flatten()
            .any(|value| !locus.rule.lattice.contains(value))
        || law.gram_carry.0.iter().any(|(&index, value)| {
            index >= extent || value < &(-&half) || value >= &half || value.is_zero()
        })
    {
        return Err(ConsolidationHold::InvalidPrecision);
    }
    let p = law.chart.prior();
    let g: Vec<Vec<Rat>> = (0..n)
        .map(|i| {
            (0..n)
                .map(|j| &law.gram[i][j] + law.gram_carry.at(i * n + j))
                .collect()
        })
        .collect();
    let excess: Vec<Vec<Rat>> = (0..n)
        .map(|i| {
            (0..n)
                .map(|j| &g[i][j] - if i == j { p.clone() } else { Rat::zero() })
                .collect()
        })
        .collect();
    let form = SymmetricForm::from_rows(excess.clone())
        .map_err(|_| ConsolidationHold::InvalidPrecision)?;
    if inertia(&form).negative != 0 {
        return Err(ConsolidationHold::InvalidPrecision);
    }
    let b = (0..n).map(|i| &excess[i][i] / &p).sum();
    Ok((g, b))
}

fn observations(
    locus: &ConfidenceLocus<'_>,
    work: &mut ConsolidationWork,
) -> Result<(Vec<Vec<Rat>>, Rat), ConsolidationHold> {
    let (m, n) = (locus.law.map.rows(), locus.law.map.columns());
    let mut a = vec![vec![Rat::zero(); n]; n];
    for sample in locus.samples {
        if sample.weight.is_negative() || sample.feature.len() != n || sample.covector.len() != m {
            return Err(ConsolidationHold::InvalidObservation);
        }
        if sample.weight.is_zero() || sample.feature.iter().all(Rat::is_zero) {
            continue;
        }
        work.observation_terms += 1;
        for (i, row) in a.iter_mut().enumerate() {
            for (j, entry) in row.iter_mut().enumerate() {
                *entry += &sample.weight * &sample.feature[i] * &sample.feature[j];
            }
        }
    }
    let p = locus.law.chart.prior();
    let e = (0..n).map(|i| &a[i][i] / &p).sum();
    Ok((a, e))
}

fn resplit(
    locus: &ConfidenceLocus<'_>,
    g: &[Vec<Rat>],
    work: &mut ConsolidationWork,
) -> Result<NormalLaw, ConsolidationHold> {
    let mut law = locus.law.clone();
    let n = law.gram.len();
    law.gram_carry.0.clear();
    for (i, row) in g.iter().enumerate() {
        for (j, value) in row.iter().enumerate() {
            let (q, remainder) = locus.rule.lattice.div_rem(value);
            law.gram[i][j] = Rat::from_integer(q) * locus.rule.lattice.unit();
            if !remainder.is_zero() {
                law.gram_carry.0.insert(i * n + j, remainder);
            }
        }
    }
    let form = SymmetricForm::from_rows(law.gram.clone())
        .map_err(|_| ConsolidationHold::RoundedGramNotPositive)?;
    if inertia(&form).positive != n {
        return Err(ConsolidationHold::RoundedGramNotPositive);
    }
    work.chart_attempts += 1;
    let (chart, refinement) = locus
        .law
        .chart
        .reduced(&law.gram, &locus.rule)
        .map_err(|_| ConsolidationHold::ChartUnavailable)?;
    work.completed_chart_refinements += u64::from(refinement.refinements);
    law.chart = chart;
    Ok(law)
}

/// Prepare ONE directed confidence exchange from already-attained readings.
/// `pair_budget_bits` is the caller's remaining MATERIAL budget for these two
/// laws after charging all other retained material. Returned reading ratios and
/// attempted workspace are reported separately and still need caller admission.
/// No native state is modified, including on chart or resource refusal.
pub fn prepare_confidence_exchange(
    source: ConfidenceLocus<'_>,
    sink: ConfidenceLocus<'_>,
    contact_material: &ContactConstitution,
    attained: Option<&AttainedContact>,
    pair_budget_bits: u64,
) -> ConfidenceExchange {
    let mut work = ConsolidationWork {
        pair_bits_before: source.law.carrier_bits().total() + sink.law.carrier_bits().total(),
        ..ConsolidationWork::default()
    };
    let Some(contact) = attained else {
        return held(ConsolidationHold::MissingContact, work);
    };
    if source.ring == sink.ring
        || contact.source_ring != source.ring
        || contact.sink_ring != sink.ring
    {
        return held(ConsolidationHold::ForeignPair, work);
    }
    let (c, k, d) = contact_material.forms();
    let passive =
        SymmetricForm::from_rows(d.to_rows()).is_ok_and(|form| inertia(&form).negative == 0);
    if c.rows() == 0
        || c.entries().iter().any(|v| !v.is_zero())
        || k.entries().iter().any(|v| !v.is_zero())
        || !passive
    {
        return held(ConsolidationHold::StoringOrActiveContact, work);
    }
    if contact.outgoing_energy.iter().any(|v| !v.is_positive())
        || !contact.sink_work.is_positive()
        || contact.sink_work > contact.source_work
        || contact.source_work > contact.outgoing_energy[0]
        || contact.heat.is_negative()
    {
        return held(ConsolidationHold::InvalidTransmission, work);
    }
    if &contact.source_work - &contact.sink_work - &contact.heat
        + &contact.solve_defect
        + &contact.split_defect
        != Rat::zero()
    {
        return held(ConsolidationHold::ContactBalance, work);
    }
    let effort = match (source.effort, sink.effort) {
        (Some(a), Some(b))
            if [a, b].iter().all(|e| {
                e.original_alignment.is_positive()
                    && e.applied_rate.is_positive()
                    && !e.odometer_defect.is_negative()
            }) =>
        {
            [a, b]
        }
        _ => return held(ConsolidationHold::MissingOrNonpositiveEffort, work),
    };
    let pressure = effort.map(|e| &e.original_alignment * &e.applied_rate);
    // L_source/pressure_source >= L_sink/pressure_sink, without a new decoder/read.
    if &contact.outgoing_energy[0] * &pressure[1] < &contact.outgoing_energy[1] * &pressure[0] {
        return held(ConsolidationHold::UphillPermission, work);
    }
    let (source_g, source_b) = match precision(&source) {
        Ok(v) => v,
        Err(reason) => return held(reason, work),
    };
    let (sink_g, sink_b) = match precision(&sink) {
        Ok(v) => v,
        Err(reason) => return held(reason, work),
    };
    if !source_b.is_positive() {
        return held(ConsolidationHold::NonpositiveDonorConfidence, work);
    }
    let (_, source_e) = match observations(&source, &mut work) {
        Ok(v) => v,
        Err(reason) => return held(reason, work),
    };
    let (sink_a, sink_e) = match observations(&sink, &mut work) {
        Ok(v) => v,
        Err(reason) => return held(reason, work),
    };
    if !sink_e.is_positive() {
        return held(ConsolidationHold::NoRecipientObservation, work);
    }
    let fraction = &contact.sink_work / &contact.outgoing_energy[0];
    let transferred = &fraction * &source_b / (Rat::one() + &fraction);
    let r = (&source_b - &transferred) / &source_b;
    let p = source.law.chart.prior();
    let donor: Vec<Vec<Rat>> = source_g
        .iter()
        .enumerate()
        .map(|(i, row)| {
            row.iter()
                .enumerate()
                .map(|(j, value)| {
                    let base = if i == j { p.clone() } else { Rat::zero() };
                    &base + &r * (value - &base)
                })
                .collect()
        })
        .collect();
    let recipient: Vec<Vec<Rat>> = sink_g
        .iter()
        .zip(&sink_a)
        .map(|(row, a)| {
            row.iter()
                .zip(a)
                .map(|(value, observation)| value + &transferred / &sink_e * observation)
                .collect()
        })
        .collect();
    let source_next = match resplit(&source, &donor, &mut work) {
        Ok(v) => v,
        Err(reason) => return held(reason, work),
    };
    let sink_next = match resplit(&sink, &recipient, &mut work) {
        Ok(v) => v,
        Err(reason) => return held(reason, work),
    };
    let after_bits = source_next.carrier_bits().total() + sink_next.carrier_bits().total();
    work.pair_bits_after = Some(after_bits);
    if after_bits > pair_budget_bits {
        return held(ConsolidationHold::PairBudget, work);
    }
    let before = [source_b, sink_b];
    let after = [&before[0] - &transferred, &before[1] + &transferred];
    work.reading_ratio_bits = [&fraction, &transferred]
        .into_iter()
        .chain(before.iter())
        .chain(after.iter())
        .chain([&source_e, &sink_e])
        .chain(contact.outgoing_energy.iter())
        .chain([
            &contact.source_work,
            &contact.sink_work,
            &contact.heat,
            &contact.solve_defect,
            &contact.split_defect,
        ])
        .chain(
            effort
                .iter()
                .flat_map(|e| [&e.original_alignment, &e.applied_rate, &e.odometer_defect]),
        )
        .map(bits)
        .sum();
    ConfidenceExchange::Prepared {
        laws: Box::new([source_next, sink_next]),
        reading: Box::new(ConfidenceExchangeReading {
            rings: [source.ring, sink.ring],
            fraction,
            transferred,
            confidence_before: before,
            confidence_after: after,
            observation_mass: [source_e, sink_e],
            contact: contact.clone(),
            effort: [effort[0].clone(), effort[1].clone()],
            work,
        }),
    }
}

#[cfg(test)]
mod tests;
