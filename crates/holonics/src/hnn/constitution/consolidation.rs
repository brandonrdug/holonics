//! A bounded one-observer confidence exchange between two constituted loci.
//!
//! [agent-inferred, October 14] The complete precision is `G = H + r_H`, not just the
//! stored Gram. At the actual fixed prior `P = 2^k I`, `b = tr(P^-1 (G-P))` is
//! the prior-normalized trace of accumulated carried normal-law precision above
//! that prior. It is a material reading, not calibrated certainty or permission
//! to act. Absent donor excess holds only this optional donation; ordinary action,
//! physical transport and genuine reception keep their own admission and continue.
//! A passive stored contact supplies a charging-tick adjusted two-port work
//! bound `D`: on each actual native full tick, `f-g=delta_E+heat-s`, so
//! `g-s^+<=f` when `delta_E>=0`. Sum `min(f^+,(g-s^+)^+)` on these ticks
//! BEFORE regrouping. Release-tick overlap is diagnostic and never exchanged.
//! This scalar bound establishes no unique stored-mode energy provenance.
//! The attained fraction is `omega = D/L_source`. One directed exchange is
//! `d = omega b_source/(1+omega)`. The donor keeps `P+r(G-P)`, where
//! `r = (b_source-d)/b_source`; the recipient receives `(d/e) A`, where its genuine
//! reached feature form is `A = sum w f f^T` and `e = tr(P^-1 A)`.
//! The donor's confidence comes from its existing prior-backed normal law; it
//! need not have a new sample or comparison. The recipient alone needs an actual
//! receiving observation. Contact work supplies direction, not a fabricated
//! donor learning effort or a score-temperature ordering.
//! Both complete precisions must be positive definite. Only the donor needs
//! positive semidefinite excess over its prior: the recipient's actual carried
//! excess may be indefinite after native entrywise release. Its additive move
//! `G_next = G + (d/e) A`, with `A` positive semidefinite, preserves full positivity
//! without reconstructing released evidence or moving the original prior.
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
//! Prior motion and paired ports are outside this scope. An installed receiving
//! Map codec is admitted only by its existing complete decoder/carry guard;
//! confidence transport preserves that descriptor and all of its Map values.

use super::*;
use crate::holon::element::ContactConstitution;

mod contact_interval;
pub use contact_interval::ContactInterval;
pub(crate) use contact_interval::ContactWorkTick;

/// Optional diagnostic of an already-attained comparison's alignment and rate.
/// The odometer defect is separate; `eta*a` is uncertified first-order
/// comparison-score pressure, never measured bits removed. Quadrance is not
/// accepted as a substitute for alignment. Its producing metric stage is owned
/// by the caller; it does not authorize or prevent confidence transport.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AttainedEffort {
    pub original_alignment: Rat,
    pub applied_rate: Rat,
    pub odometer_defect: Rat,
}

/// Signed readings of one actual stored contact interval, oriented source to
/// sink. Energies are sums of `h G_a |wave|^2/4` over that SAME interval.
/// `source_work` leaves the source ring; `sink_work` enters the sink ring.
/// Both defects have the native balance's added-work sign:
/// `source_work - sink_work = delta_E + heat - solve_defect - split_defect`.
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
    /// Per-native-tick accounting, distinct from the signed physical port work.
    pub interval: ContactInterval,
}

impl AttainedContact {
    #[cfg(test)]
    pub(crate) fn accounted_nonstoring(mut self) -> Self {
        let mut interval = ContactInterval::default();
        interval
            .record(ContactWorkTick {
                outgoing_energy: self.outgoing_energy.clone(),
                port_work: [self.source_work.clone(), self.sink_work.clone()],
                storage_change: [Rat::zero(), Rat::zero()],
                heat: self.heat.clone(),
                solve_defect: self.solve_defect.clone(),
                split_defect: self.split_defect.clone(),
            })
            .expect("the declared nonstoring test atom closes");
        self.interval = interval;
        self
    }

    fn closes(&self) -> bool {
        self.interval.closes()
            && self.outgoing_energy == self.interval.outgoing_energy
            && self.source_work == self.interval.source_work()
            && self.sink_work == self.interval.sink_work()
            && self.heat == self.interval.heat
            && self.solve_defect == self.interval.solve_defect
            && self.split_defect == self.interval.split_defect
            && self
                .interval
                .charging_ticks
                .checked_add(self.interval.releasing_ticks)
                .is_some_and(|n| n > 0)
    }
}

/// An actual normal law and the original incoming samples at its exact locus.
/// `prior_scale` binds the fixed prior used by the attained readings. The
/// publisher additionally binds its actual material/source/clock issuance.
/// An unsampled donor carries prior evidence, not an invented observation.
pub struct ConfidenceLocus<'a> {
    pub locus: LinearLocus,
    pub law: &'a NormalLaw,
    pub rule: ChartRule,
    pub prior_scale: u32,
    pub samples: &'a [Sample],
    pub effort: Option<&'a AttainedEffort>,
}

impl ConfidenceLocus<'_> {
    /// The physical endpoint is derived from the declared material locus; an
    /// independently supplied ring cannot redirect that locus's confidence.
    pub fn ring(&self) -> usize {
        match self.locus {
            LinearLocus::SourcePort(g) | LinearLocus::Contrast(g) | LinearLocus::Receiving(g) => g,
        }
    }
}

/// A reason to leave confidence alone. Ordinary source admission and learning
/// still belong to the original response; this enum cannot authorize either.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ConsolidationHold {
    MissingContact,
    ForeignPair,
    NonpassiveContact,
    /// Surface and signed-boost supplements need their own work account.
    ContactSupplement,
    /// No positive charging-tick adjusted work into the actual observed sink.
    NoChargingWork,
    ContactBalance,
    UnsupportedNormalLaw,
    RecipientNotReceiving,
    ForeignPrior,
    InvalidObservation,
    NoRecipientObservation,
    InvalidPrecision,
    /// No positive retained precision excess to donate. Ordinary reception and
    /// response remain active; this is not an action-permission refusal.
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
    pub loci: [LinearLocus; 2],
    pub fraction: Rat,
    pub transferred: Rat,
    pub confidence_before: [Rat; 2],
    pub confidence_after: [Rat; 2],
    pub observation_mass: [Rat; 2],
    pub contact: AttainedContact,
    pub effort: [Option<AttainedEffort>; 2],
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

#[derive(Clone, Copy, PartialEq, Eq)]
enum PrecisionRole {
    Donor,
    Recipient,
}

fn precision(
    locus: &ConfidenceLocus<'_>,
    role: PrecisionRole,
) -> Result<(Vec<Vec<Rat>>, Rat), ConsolidationHold> {
    let law = locus.law;
    let (m, n) = (law.map.rows(), law.map.columns());
    let invalid_receiving = matches!(locus.locus, LinearLocus::Receiving(_))
        && (m % 2 != 0
            || law.phase.is_none()
            || law.located.is_none()
            || law.carrier != crate::hnn::receiving::ReceivingCarrier::Anchor);
    if m == 0
        || n == 0
        || invalid_receiving
        || law.symmetry.is_some()
        // This first bounded Map scope has no confidence-resplit transport
        // theorem for its released Gram family. Hold THIS optional exchange
        // before either endpoint moves; ordinary deposition remains available.
        || law.receiving_release.is_some()
        || coarsening::admit_restored_map_codec(law).is_err()
    {
        return Err(ConsolidationHold::UnsupportedNormalLaw);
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
    let complete =
        SymmetricForm::from_rows(g.clone()).map_err(|_| ConsolidationHold::InvalidPrecision)?;
    if inertia(&complete).positive != n {
        return Err(ConsolidationHold::InvalidPrecision);
    }
    let excess: Vec<Vec<Rat>> = (0..n)
        .map(|i| {
            (0..n)
                .map(|j| &g[i][j] - if i == j { p.clone() } else { Rat::zero() })
                .collect()
        })
        .collect();
    // The donor supplies prior-backed evidence. A recipient receives a PSD
    // addition to its actual positive precision; its excess over the prior is
    // not itself required to be an unreleased observation form.
    if role == PrecisionRole::Donor {
        let form = SymmetricForm::from_rows(excess.clone())
            .map_err(|_| ConsolidationHold::InvalidPrecision)?;
        if inertia(&form).negative != 0 {
            return Err(ConsolidationHold::InvalidPrecision);
        }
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
    // Confidence changes the complete Gram, not the separate Map representation.
    // Keep its installed decoder and signed Map cell admitted after chart renewal.
    coarsening::admit_restored_map_codec(&law)
        .map_err(|_| ConsolidationHold::UnsupportedNormalLaw)?;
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
    if source.ring() == sink.ring()
        || contact.source_ring != source.ring()
        || contact.sink_ring != sink.ring()
    {
        return held(ConsolidationHold::ForeignPair, work);
    }
    if !matches!(sink.locus, LinearLocus::Receiving(_)) {
        return held(ConsolidationHold::RecipientNotReceiving, work);
    }
    let (c, k, d) = contact_material.forms();
    let passive = [c, k, d].iter().all(|form| {
        SymmetricForm::from_rows(form.to_rows()).is_ok_and(|f| inertia(&f).negative == 0)
    });
    if c.rows() == 0 || !passive {
        return held(ConsolidationHold::NonpassiveContact, work);
    }
    if !contact.closes() {
        return held(ConsolidationHold::ContactBalance, work);
    }
    let delivery = &contact.interval.charging_work[0];
    if !contact.outgoing_energy[0].is_positive() || !delivery.is_positive() {
        return held(ConsolidationHold::NoChargingWork, work);
    }
    let effort = [source.effort, sink.effort];
    let (source_g, source_b) = match precision(&source, PrecisionRole::Donor) {
        Ok(v) => v,
        Err(reason) => return held(reason, work),
    };
    let (sink_g, sink_b) = match precision(&sink, PrecisionRole::Recipient) {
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
    let fraction = delivery / &contact.outgoing_energy[0];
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
    work.reading_ratio_bits = contact.interval.ratio_bits()
        + [&fraction, &transferred]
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
                    .flatten()
                    .flat_map(|e| [&e.original_alignment, &e.applied_rate, &e.odometer_defect]),
            )
            .map(bits)
            .sum::<u64>();
    ConfidenceExchange::Prepared {
        laws: Box::new([source_next, sink_next]),
        reading: Box::new(ConfidenceExchangeReading {
            rings: [source.ring(), sink.ring()],
            loci: [source.locus, sink.locus],
            fraction,
            transferred,
            confidence_before: before,
            confidence_after: after,
            observation_mass: [source_e, sink_e],
            contact: contact.clone(),
            effort: [effort[0].cloned(), effort[1].cloned()],
            work,
        }),
    }
}

#[cfg(test)]
mod tests;
