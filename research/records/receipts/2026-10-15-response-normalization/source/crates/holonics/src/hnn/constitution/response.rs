//! A declared local material response, applied once through the native numerical law.
//!
//! [agent-inferred] In each prepared material chart let q = <D,M'D>, L > 0 and rho >= 0.
//! eta = 4 rho L / (4 L + rho² q) gives q eta² <= L, since (1-t)² >= 0 for
//! t = rho² q/(4 L). This bounds the requested metric displacement. It is not a
//! station-score certificate, a stability theorem, or a bound on a landed lattice point
//! without its old/new carry. Each normal law still applies its phase and prior action.
//!
//! Standing requests load their existing carried position while the joint endpoint keeps
//! its reached lobes. Crossings require the original comparison's finite lock admission.
//! Existing unpumped unsaturated passive resonators admit D at exact zero storage work;
//! their other gain families remain held. C/K cross at the actual held u and p=Cw.
//! A positive-work or unsupported storage crossing reflects that contact's C/K response;
//! its original factors and factor carries remain, while attained statistics are absorbed.
//! No rejected physical displacement is put in the arithmetic remainder. Other active
//! port responses retain their native constitutive meaning; no whole-field passivity claim
//! follows from the zero-supply C/K interface.

use super::*;
use crate::hnn::field::Current;
use crate::hnn::reference::NativeHeldContext;

mod strain;
pub use strain::{LocalStandingDecision, LocalStandingReading};
use strain::StandingProposal;

pub mod realization;
use realization::LocalResponseArithmetic;
#[cfg(test)]
use realization::HostLocalResponseArithmetic;

/// Mobility and squared excursion in the producing raw material/metric chart.
/// These are constitutive declarations, independent of grain, bit budget and I/O counts.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LocalResponseLaw {
    mobility: Rat,
    excursion_squared: Rat,
}

impl LocalResponseLaw {
    pub fn new(mobility: Rat, excursion_squared: Rat) -> Result<Self, HnnError> {
        if mobility.is_negative() || !excursion_squared.is_positive() {
            return refuse(
                "a local response declares nonnegative mobility and positive metric excursion",
            );
        }
        Ok(Self {
            mobility,
            excursion_squared,
        })
    }
    pub fn mobility(&self) -> &Rat {
        &self.mobility
    }
    pub fn excursion_squared(&self) -> &Rat {
        &self.excursion_squared
    }

    fn rate(&self, quadrance: &Rat, nonzero: bool) -> Result<Rat, HnnError> {
        let _cost = migration_profile::Span::begin("response.rate", None);
        migration_profile::Span::rats("response.rate", "q", std::iter::once(quadrance));
        if quadrance.is_negative() || (quadrance.is_zero() && nonzero) {
            return refuse(
                "a nonzero local response has a positive actual prepared metric quadrance",
            );
        }
        if !nonzero {
            return Ok(Rat::zero());
        }
        // rho=r/s, L=l/m, q=a/b:
        // 4 rho L/(4 L+rho^2 q)=4 r l s b/(4 l s^2 b+r^2 a m).
        // Keep the same rate, normalizing its one complete integer pair once.
        let (r,s)=(self.mobility.numer(),self.mobility.denom());
        let (l,m)=(self.excursion_squared.numer(),self.excursion_squared.denom());
        let (a,b)=(quadrance.numer(),quadrance.denom());
        let eta = crate::ratio::canonical_ratio(
            BigInt::from(4)*r*l*s*b,
            BigInt::from(4)*l*s*s*b+r*r*a*m);
        migration_profile::Span::rats("response.rate", "eta", std::iter::once(&eta));
        Ok(eta)
    }
}

#[cfg(test)]
mod normalization_rate_tests {
    use super::*;

    #[test]
    fn normalization_response_rate_keeps_original_formula_refusals_and_cost() {
        let original=|rho:&Rat,l:&Rat,q:&Rat| {
            let four_l=rat(4,1)*l;
            rho*&four_l/(&four_l+rho*rho*q)
        };
        let same=|a:&Rat,b:&Rat|assert_eq!((a.numer(),a.denom()),(b.numer(),b.denom()));
        for mobility in [rat(1,64),rat(3,2)] {
            for excursion in [rat(1,32),rat(9,5)] {
                let law=LocalResponseLaw::new(mobility.clone(),excursion.clone()).unwrap();
                for q in [rat(1,9),rat(5,7),rat(17,4)] {
                    same(&law.rate(&q,true).unwrap(),&original(&mobility,&excursion,&q));
                }
                same(&law.rate(&Rat::zero(),false).unwrap(),&Rat::zero());
                assert!(law.rate(&Rat::zero(),true).is_err());
                assert!(law.rate(&rat(-1,2),true).is_err());
            }
        }
        let law=LocalResponseLaw::new(rat(1,64),rat(1,32)).unwrap();
        let numer:BigInt=(BigInt::one()<<119_111usize)-1;
        let denom:BigInt=(BigInt::one()<<113_948usize)+43;
        let quadrances:Vec<_>=(1..=4).map(|k|Rat::new(&numer+k,denom.clone())).collect();
        let start=std::time::Instant::now();
        let old:Vec<_>=quadrances.iter().map(|q|original(&law.mobility,&law.excursion_squared,q)).collect();
        let old_ns=start.elapsed().as_nanos();
        let start=std::time::Instant::now();
        let new:Vec<_>=quadrances.iter().map(|q|law.rate(q,true).unwrap()).collect();
        let new_ns=start.elapsed().as_nanos();
        for (a,b) in new.iter().zip(&old) {same(a,b);}
        eprintln!("response_normalization_operation kind=LocalRate synthetic_width=119111 count=4 old_ns={old_ns} new_ns={new_ns} canonical_equal=true");
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LocalResponseDisposition {
    Applied,
    /// The normalization/statistics advance; this physical family is outside the admitted scope.
    StatisticsOnly,
    Reflected {
        reason: &'static str,
    },
}

/// A changed passive D endpoint, read at the actual held continuation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LocalResonatorWork {
    pub ring: usize,
    pub storage_work: Option<Rat>,
    pub disposition: LocalResponseDisposition,
}

/// Both timings include the genuine current normalization. These returned alignments
/// are diagnostics; a before-policy permission cannot reuse the transported metric.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LocalMetricTiming {
    OriginalPreparation,
    AfterConfidenceTransport,
}

/// Requested rates and actual raw displacement are deliberately separate readings.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LocalFamilyResponse {
    pub locus: Locus,
    pub family: Family,
    pub quadrance: Rat,
    /// Original issued covector paired with the actual prepared unit direction.
    /// Distinct from quadrance, a certificate face, or measured score removal.
    pub original_alignment: Rat,
    pub metric_timing: LocalMetricTiming,
    /// The direct receiving odometer bound when attained by the original preparation.
    /// None means unobserved/unsupported at this locus, never a fabricated zero.
    pub odometer_defect: Option<Rat>,
    pub requested_step: Rat,
    pub applied_step: Rat,
    /// eta D before splitting or any additional native prior/phase action.
    pub requested_delta: Vec<Rat>,
    pub disposition: LocalResponseDisposition,
    pub actual_delta: Vec<Rat>,
}

/// Actual fixed-u/fixed-p work of the single proposed C/K crossing, before reflection.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LocalMaterialWork {
    pub contact: usize,
    pub capacitive: Option<Rat>,
    pub stiffness: Rat,
    pub applied: Rat,
    pub disposition: LocalResponseDisposition,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReceivingMapRefinementWithheld {
    MetricExcursion,
    MaterialBudget,
}

/// A real receiving-material endpoint, NOT an unchanged executed face or a
/// score/finite-ray certificate. The represented total W+r is unchanged.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReceivingMapRefinement {
    pub ring: usize,
    pub from: Lattice,
    pub to: Lattice,
    pub levels: u32,
    /// Least strict landing level, before any original-metric rounding bound.
    pub landing_levels: u32,
    pub attempts: usize,
    pub first_quadrance: Rat,
    pub total_quadrance: Option<Rat>,
    pub bound_levels: Option<u32>,
    pub largest: Rat,
    /// The attempted complete carry landing, even when withheld.
    pub landed: Vec<(usize, Rat)>,
    /// The complete native prox/phase/prior endpoint BEFORE re-expression,
    /// measured from the original producer, distinct from requested eta D.
    pub native_delta: Vec<Rat>,
    /// Exact post-native and proposed post-reexpression carry in full row order.
    pub native_carry: Vec<Rat>,
    pub proposed_carry: Vec<Rat>,
    /// Full producer-to-proposed-map Delta in the ORIGINAL prepared rate metric.
    pub quadrance: Rat,
    pub excursion_squared: Rat,
    pub withheld: Option<ReceivingMapRefinementWithheld>,
    pub entries_split: usize,
    pub metric_products: usize,
    /// Additional numerical helper images/arithmetic, not whole-Resident RSS.
    pub workspace_bits: u64,
}

/// Numerical data only. The Resident owns admission of the attained interval,
/// original comparison, source/current/material, fixed priors and one-use lineage.
/// This crate-private input cannot issue a contact, comparison or publication.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct LocalConsolidationInput {
    pub rings: [usize; 2],
    /// Exact material roles; rings are redundant physical endpoints checked against these.
    pub loci: [LinearLocus; 2],
    pub prior_scales: [u32; 2],
    pub effort: [Option<consolidation::AttainedEffort>; 2],
    pub contact: Option<consolidation::AttainedContact>,
}

/// A confidence policy's own stage, distinct from the genuine ordinary samples
/// which the same numerical response subsequently absorbs once. Later prior
/// movement and fine releases are reported by their ordinary owners separately.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LocalConsolidationReading {
    Held {
        reason: consolidation::ConsolidationHold,
        work: consolidation::ConsolidationWork,
    },
    Prepared(Box<consolidation::ConfidenceExchangeReading>),
}

/// Contemporary arithmetic and material readings. No CertifiedStep or JointReading is issued.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConstitutiveResponseReading {
    pub law: LocalResponseLaw,
    pub families: Vec<LocalFamilyResponse>,
    pub material_work: Vec<LocalMaterialWork>,
    pub resonator_work: Vec<LocalResonatorWork>,
    pub standing: Option<LocalStandingReading>,
    pub(crate) standing_proposal: Option<StandingProposal>,
    pub backtracks: Vec<GainBacktrack>,
    /// The complete fixed-u/fixed-p endpoint of each attempted channel refinement.
    pub refinement_work: Vec<LocalMaterialWork>,
    pub refined: Vec<GrainRefinement>,
    pub map_refinements: Vec<ReceivingMapRefinement>,
    /// Applied nonzero families whose actual material coordinates still did not move.
    pub vanished: Vec<(Locus, Family)>,
    pub commit: u64,
    pub bits: u64,
    pub budget: u64,
    pub loci: Vec<Locus>,
    pub stepped: u64,
    pub charts: Vec<(Locus, ChartReading)>,
    /// Actual native receiving decoders admitted prospectively before their first nonzero
    /// Map update. Current material/carry is unchanged at admission; no old release is restored.
    pub map_precision_started: Vec<(usize, Lattice)>,
    pub released: Vec<(Locus, Carrier, usize, Rat)>,
    pub carry_before: Vec<(Locus, Carrier, usize, Rat)>,
    pub carries: Vec<(Locus, Carrier, usize, Rat)>,
    pub landmarks: u64,
    pub receiving: u64,
    pub storage_growth: Rat,
    pub consolidation: Option<LocalConsolidationReading>,
}

// Exact full endpoint in the ORIGINAL prepared metric; never eta D alone.
// The returned arithmetic footprint is a conservative logical helper upper bound.
pub(super) fn local_map_metric(
    original: &ExactRatMatrix,
    endpoint: &ExactRatMatrix,
    metric: &[Vec<Rat>],
) -> Result<(Rat, usize, u64), HnnError> {
    let (m, n) = (endpoint.rows(), endpoint.columns());
    if n == 0
        || (original.rows(), original.columns()) != (m, n)
        || metric.len() != n
        || metric.iter().any(|row| row.len() != n)
    {
        return refuse(
            "adaptive Map precision consumes its complete original prepared metric and raw domain",
        );
    }
    let delta = endpoint
        .entries()
        .iter()
        .zip(original.entries())
        .map(|(a, b)| a - b)
        .collect::<Vec<_>>();
    let mut q = Rat::zero();
    let mut payload = 0u64;
    for x in delta.iter().chain(metric.iter().flatten()) {
        payload = payload
            .checked_add(bits(x))
            .ok_or(HnnError::CountOverflow)?;
    }
    for row in delta.chunks_exact(n) {
        for i in 0..n {
            for j in 0..n {
                let pair = &row[i] * &metric[i][j];
                let product = &pair * &row[j];
                payload = payload
                    .checked_add(bits(&pair))
                    .and_then(|b| b.checked_add(bits(&product)))
                    .ok_or(HnnError::CountOverflow)?;
                q += product;
                payload = payload
                    .checked_add(bits(&q))
                    .ok_or(HnnError::CountOverflow)?;
            }
        }
    }
    if q.is_negative() {
        return refuse("adaptive Map precision keeps its positive original prepared rate metric");
    }
    let products = m
        .checked_mul(n)
        .and_then(|p| p.checked_mul(n))
        .and_then(|p| p.checked_mul(2))
        .ok_or(HnnError::CountOverflow)?;
    Ok((q, products, payload))
}

fn refuse<T>(reason: &'static str) -> Result<T, HnnError> {
    Err(HnnError::Unadmitted { reason })
}

impl Constitution {
    /// Candidate arithmetic only. The consuming Resident checks its immutable comparison,
    /// issuer, current/source and held context, then prepares its whole publication before writing.
    pub(crate) fn respond_locally_realized(
        &self,
        deposit: &Deposit,
        retained: &BTreeSet<Locus>,
        held: &NativeHeldContext<'_>,
        law: &LocalResponseLaw,
        input: Option<&LocalConsolidationInput>,
        arithmetic: &mut dyn LocalResponseArithmetic,
    ) -> Result<(Self, ConstitutiveResponseReading), HnnError> {
        self.local_response_on_realized(
            deposit,
            retained,
            held.field(),
            held.current(),
            held.carry(),
            law,
            input,
            arithmetic,
        )
    }

    #[cfg(test)]
    fn local_response_on(
        &self,
        deposit: &Deposit,
        retained: &BTreeSet<Locus>,
        field: &Field,
        current: &Current,
        carry: Option<&ReceptionCarry>,
        law: &LocalResponseLaw,
    ) -> Result<(Self, ConstitutiveResponseReading), HnnError> {
        self.local_response_on_with_consolidation(
            deposit, retained, field, current, carry, law, None,
        )
    }

    #[cfg(test)]
    fn local_response_on_with_consolidation(
        &self,
        deposit: &Deposit,
        retained: &BTreeSet<Locus>,
        field: &Field,
        current: &Current,
        carry: Option<&ReceptionCarry>,
        law: &LocalResponseLaw,
        input: Option<&LocalConsolidationInput>,
    ) -> Result<(Self, ConstitutiveResponseReading), HnnError> {
        self.local_response_on_realized(deposit, retained, field, current, carry, law, input,
            &mut HostLocalResponseArithmetic)
    }

    fn local_response_on_realized(
        &self,
        deposit: &Deposit,
        retained: &BTreeSet<Locus>,
        field: &Field,
        current: &Current,
        carry: Option<&ReceptionCarry>,
        law: &LocalResponseLaw,
        input: Option<&LocalConsolidationInput>,
        arithmetic: &mut dyn LocalResponseArithmetic,
    ) -> Result<(Self, ConstitutiveResponseReading), HnnError> {
        let _response_cost = migration_profile::Span::begin("response.total", None);
        self.admit_producer(deposit)?;
        if deposit.contact_candidate_scope().is_some() || !deposit.joint_uncertainties().is_empty()
        {
            return refuse(
                "the first local material response is an ordinary exact comparison, without a recorded/finite conditional return",
            );
        }
        if current.lift().len() != field.rings().len()
            || self.rings.len() != field.rings().len()
            || self.contacts.len() != field.contacts().len()
            || self.hop != *field.step()
        {
            return refuse(
                "a local response keeps the actual held field, current and material domain",
            );
        }
        // The Resident retains a deferred descriptor in its producing material frame.
        // Cross it through the CURRENT material before reading fixed-u/fixed-p work;
        // its historical rate is not the current canonical rate after a C publication.
        // PowerForm::opening consumes ReceptionCarry::crossed and the actual current
        // conductances/capacities, without advancing or rewriting the retained descriptor.
        let canonical = carry
            .map(|carry| {
                crate::hnn::word::PowerForm::read(field, self, current)?.opening(field, carry)
            })
            .transpose()?;
        let mut groups: BTreeMap<Locus, Vec<(usize, LocusStep<'_>)>> = BTreeMap::new();
        for (i, step) in deposit.linear().iter().enumerate() {
            if step.samples.iter().any(|s| s.weight.is_negative()) {
                return refuse("a local normal response has nonnegative attained sample weights");
            }
            let group = groups.entry(step.locus.locus()).or_default();
            if !group.is_empty() {
                return Err(HnnError::RepeatedLinearStep {
                    locus: step.locus.locus(),
                });
            }
            group.push((i, LocusStep::Linear(step)));
        }
        let mut named = BTreeSet::new();
        let linear = deposit.linear().len();
        for (i, step) in deposit.factors().iter().enumerate() {
            let locus = step.gradient.locus();
            if !named.insert((locus, step.gradient.family())) {
                return Err(HnnError::RepeatedFactorStep {
                    locus,
                    family: step.gradient.family(),
                });
            }
            if step.energy.is_negative() || step.covector.is_negative() {
                return refuse(
                    "a local factor response receives nonnegative normalization and covector extent",
                );
            }
            self.admit_local_factor(&step.gradient)?;
            groups
                .entry(locus)
                .or_default()
                .push((linear + i, LocusStep::Factor(step)));
        }
        let factors = linear + deposit.factors().len();
        for (i, step) in deposit.landmarks().iter().enumerate() {
            groups
                .entry(Locus::ReceivingMap(step.ring))
                .or_default()
                .push((factors + i, LocusStep::Landmark(step)));
        }
        let landmarks = factors + deposit.landmarks().len();
        for (i, step) in deposit.receiving().iter().enumerate() {
            groups
                .entry(Locus::ReceivingMap(step.ring))
                .or_default()
                .push((landmarks + i, LocusStep::Receiving(step)));
        }

        let mut next = self.clone();
        // Stage the optional policy only after original producer/group admission,
        // on this detached candidate. It neither reissues nor changes the Deposit.
        let consolidation = input
            .map(|input| {
                self.confidence_before_response(&mut next, deposit, retained, field, input)
            })
            .transpose()?;
        let mut materials = LocusMaterial::split(&mut next.rings, &mut next.contacts, &groups);
        let mut strokes = BTreeMap::new();
        let mut readings = Vec::new();
        let mut charts = Vec::new();
        let mut prepared_moved = BTreeMap::new();
        let mut receiving_metrics = BTreeMap::new();
        let mut map_precision_started = Vec::new();
        // The same two passes as certified deposition, with an exact local rate between them.
        // No station reread, certificate search, candidate halving or second material pass occurs.
        for (group_index, (locus, steps)) in groups.iter().enumerate() {
            let _locus_cost = migration_profile::Span::begin("response.locus", Some(group_index));
            let mut material = materials.remove(locus);
            let mut carries = Carries::new();
            let keys: Vec<_> = next
                .carries
                .keys()
                .filter(|(l, _)| l == locus)
                .copied()
                .collect();
            for key in keys {
                carries.insert(key, next.carries.remove(&key).expect("listed key"));
            }
            let prepare_cost = migration_profile::Span::begin("response.prepare_at", Some(group_index));
            let mut prepared = self
                .prepare_at_realized(*locus, steps, material.as_mut(), &mut carries, arithmetic)
                .map_err(|(_, e)| e)?;
            drop(prepare_cost);
            prepared_moved.insert(
                *locus,
                prepared.stroke.as_ref().is_some_and(BudgetedCarry::moved),
            );
            let mut rates = BTreeMap::new();
            if let Some((_, _, Some(normal))) = &mut prepared.linear {
                let rows = normal.unit.to_rows();
                let n = normal.law.gram.len();
                if rows.iter().any(|row| row.len() != n)
                    || normal.law.gram.iter().any(|row| row.len() != n)
                {
                    return refuse(
                        "the actual normal direction and carried Gram have complete equal dimensions",
                    );
                }
                migration_profile::Span::rats("response.map", "D", rows.iter().flatten());
                migration_profile::Span::rats("response.map", "Mprime", normal.law.gram.iter().flatten());
                let gram_cost = migration_profile::Span::begin("response.gram", Some(group_index));
                let q = arithmetic.gram(&rows, &normal.law.gram)?;
                drop(gram_cost);
                let eta = law.rate(&q, rows.iter().flatten().any(|v| !v.is_zero()))?;
                if let Locus::ReceivingMap(ring) = *locus
                    && eta.is_positive()
                    && coarsening::start_native_map(
                        &mut normal.law,
                        prepared.stroke.as_ref().ok_or(HnnError::Lattice { locus: *locus })?,
                        &normal.rule,
                    )?
                {
                    map_precision_started.push((ring, normal.rule.lattice()));
                }
                if let Locus::ReceivingMap(ring) = *locus
                    && normal.law.map_codec.is_some()
                {
                    receiving_metrics.insert(ring, normal.law.gram.clone());
                }
                rates.insert(Family::Map, eta.clone());
                readings.push(LocalFamilyResponse {
                    locus: *locus,
                    family: Family::Map,
                    quadrance: q,
                    original_alignment: normal.original_alignment.clone(),
                    metric_timing: if matches!(
                        consolidation,
                        Some(LocalConsolidationReading::Prepared(_))
                    ) && input.is_some_and(|input| {
                        input.loci.iter().any(|linear| linear.locus() == *locus)
                    }) {
                        LocalMetricTiming::AfterConfidenceTransport
                    } else {
                        LocalMetricTiming::OriginalPreparation
                    },
                    odometer_defect: normal.odometer_defect.clone(),
                    requested_step: eta.clone(),
                    applied_step: eta.clone(),
                    requested_delta: normal.unit.scaled_rows(&eta).into_iter().flatten().collect(),
                    disposition: LocalResponseDisposition::Applied,
                    actual_delta: Vec::new(),
                });
            }
            for factor in &prepared.factors {
                let step = steps
                    .iter()
                    .find_map(|(i, s)| match s {
                        LocusStep::Factor(step) if *i == factor.index => Some(*step),
                        _ => None,
                    })
                    .ok_or(HnnError::Lattice { locus: *locus })?;
                if !factor.scale.is_positive() {
                    return refuse(
                        "a local factor direction has positive actual carried normalization",
                    );
                }
                // FactorPrepared.alignment is a certificate floor; recompute the exact quadrance.
                let _factor_cost = migration_profile::Span::begin("response.factor", Some(factor.index));
                migration_profile::Span::rats("response.factor", "issued_g", step.gradient.entries());
                migration_profile::Span::rats("response.factor", "scale", std::iter::once(&factor.scale));
                let entries: Vec<_> = step.gradient.entries().cloned().collect();
                let quadrance_cost = migration_profile::Span::begin("response.factor_quadrance", Some(factor.index));
                let q = squared(&entries) / &factor.scale;
                drop(quadrance_cost);
                let unit_entries = match (&step.gradient, material.as_ref()) {
                    (
                        FactorGradient::Stiffness { gradient, .. },
                        Some(LocusMaterial::Channel(channel)),
                    ) if channel.boost.is_some() => signed_columns(
                        gradient,
                        &channel.boost.as_ref().expect("matched boost").signature,
                    )?
                    .entries()
                    .to_vec(),
                    _ => entries.clone(),
                };
                let original_alignment = if entries == unit_entries {
                    q.clone()
                } else {
                    entries
                        .iter()
                        .zip(&unit_entries)
                        .map(|(g, d)| g * d)
                        .sum::<Rat>()
                        / &factor.scale
                };
                let eta = law.rate(&q, entries.iter().any(|v| !v.is_zero()))?;
                let requested_rate = &eta / &factor.scale;
                let admitted_d = matches!((*locus, factor.family), (Locus::Resonator(_), Family::Resonator(2)))
                    && canonical.is_some()
                    && match *locus {
                        Locus::Resonator(g) => self.rings[g].resonator.as_ref().is_some_and(|r| r.pump().is_none() && r.saturation().is_none()),
                        _ => false,
                    };
                let fixed = matches!(factor.family, Family::Standing | Family::Resonator(_)) && !admitted_d;
                let applied = if fixed { Rat::zero() } else { eta.clone() };
                rates.insert(factor.family, applied.clone());
                readings.push(LocalFamilyResponse {
                    locus: *locus,
                    family: factor.family,
                    quadrance: q,
                    original_alignment,
                    metric_timing: LocalMetricTiming::OriginalPreparation,
                    odometer_defect: None,
                    requested_step: eta.clone(),
                    applied_step: applied,
                    requested_delta: unit_entries
                        .iter()
                        .map(|g| rate_times(&requested_rate, g))
                        .collect(),
                    disposition: if fixed {
                        LocalResponseDisposition::StatisticsOnly
                    } else {
                        LocalResponseDisposition::Applied
                    },
                    actual_delta: Vec::new(),
                });
            }
            let deposit_cost = migration_profile::Span::begin("response.deposit_at", Some(group_index));
            let (stroke, read) = self
                .deposit_at(
                    *locus,
                    steps,
                    material.as_mut(),
                    &mut carries,
                    prepared,
                    |family| rates.get(&family).cloned().unwrap_or_else(Rat::zero),
                    PriorStep::Move,
                    None,
                )
                .map_err(|(_, e)| e)?;
            drop(deposit_cost);
            next.carries.extend(carries);
            strokes.insert(*locus, stroke);
            charts.extend(read.into_iter().map(|read| (*locus, read)));
        }
        drop(materials);
        let (standing, standing_proposal) = self.load_local_standings(
            &mut next, &mut readings, &mut strokes, deposit.reach())?;
        let resonator_work = self.admit_local_resonator_d(
            &mut next, &mut readings, &mut strokes, &prepared_moved,
            field, current, canonical.as_ref())?;

        let post_cost = migration_profile::Span::begin("response.crossing_refinement_finalize", None);
        let mut work = Vec::new();
        for contact in 0..next.contacts.len() {
            let old = &self.contacts[contact];
            let new = &next.contacts[contact];
            if old.storage == new.storage && old.stiffness == new.stiffness {
                continue;
            }
            let LocalStorageCrossing {
                capacitive,
                stiffness,
                refusal,
                ..
            } = self.local_storage_crossing(&next, contact, canonical.as_ref(), carry)?;
            let reason = refusal.map(local_refinement_reason);
            let disposition = if let Some(reason) = reason {
                next.contacts[contact].storage = old.storage.clone();
                next.contacts[contact].stiffness = old.stiffness.clone();
                let locus = Locus::Channel(contact);
                for family in [0, 1] {
                    let key = (locus, Carrier::Factor(family));
                    next.carries.remove(&key);
                    if let Some(old) = self.carries.get(&key) {
                        next.carries.insert(key, old.clone());
                    }
                }
                if let Some(stroke) = strokes.get_mut(&locus) {
                    stroke
                        .staged
                        .retain(|(c, _), _| !matches!(c, Carrier::Factor(0 | 1)));
                    stroke.moved = prepared_moved.get(&locus).copied().unwrap_or(false)
                        || readings.iter().any(|r| {
                            r.locus == locus
                                && r.family == Family::Factor(2)
                                && !r.applied_step.is_zero()
                                && !r.quadrance.is_zero()
                        });
                }
                for r in readings
                    .iter_mut()
                    .filter(|r| r.locus == locus && matches!(r.family, Family::Factor(0 | 1)))
                {
                    r.applied_step = Rat::zero();
                    r.disposition = LocalResponseDisposition::Reflected { reason };
                }
                LocalResponseDisposition::Reflected { reason }
            } else {
                LocalResponseDisposition::Applied
            };
            let applied = if matches!(disposition, LocalResponseDisposition::Applied) {
                capacitive.as_ref().expect("admitted range") + &stiffness
            } else {
                Rat::zero()
            };
            work.push(LocalMaterialWork {
                contact,
                capacitive,
                stiffness,
                applied,
                disposition,
            });
        }
        // Only actually applied nonzero families participate. A channel with any landed
        // participating family stays at its current grain. A wholly null channel re-expresses
        // its exact retained material carry by the existing least-level owner, once; there is
        // no minimum rate/grain, score reread, repeated material step or candidate search.
        let mut vanished = Vec::new();
        for r in &readings {
            if r.applied_step.is_positive()
                && r.quadrance.is_positive()
                && self.local_values(r.locus, r.family)? == next.local_values(r.locus, r.family)?
            {
                vanished.push((r.locus, r.family));
            }
        }
        let frozen: Vec<_> = vanished
            .iter()
            .filter(|(locus, _)| {
                matches!(locus, Locus::Channel(_))
                    && readings.iter().all(|r| {
                        r.locus != *locus
                            || !r.applied_step.is_positive()
                            || !r.quadrance.is_positive()
                            || vanished.contains(&(r.locus, r.family))
                    })
            })
            .copied()
            .collect();
        let mut refinement_work = Vec::new();
        let mut map_refinements = Vec::new();
        {
            for &(locus, family) in &vanished {
                let (Locus::ReceivingMap(ring), Family::Map) = (locus, family) else {
                    continue;
                };
                let Some(metric) = receiving_metrics.get(&ring) else {
                    continue;
                };
                let stroke = strokes.get(&locus).ok_or(HnnError::Lattice { locus })?;
                let normal = next
                    .receiving_law(ring)
                    .ok_or(HnnError::MissingReceivingMap { ring })?;
                let Some(candidate) = coarsening::adaptive_map(normal, stroke)? else {
                    continue;
                };
                let native_map = normal.map.clone();
                let native_carry = (0..native_map.entries().len())
                    .map(|i| normal.map_carry.at(i))
                    .collect::<Vec<_>>();
                let original = self
                    .receiving_law(ring)
                    .ok_or(HnnError::MissingReceivingMap { ring })?;
                let mut candidate = candidate;
                let landing_levels = candidate.levels;
                let (mut quadrance, mut metric_products, mut metric_bits) =
                    local_map_metric(&original.map, &candidate.law.map, metric)?;
                let first_quadrance = quadrance.clone();
                let mut attempts = 1usize;
                let mut total_quadrance = None;
                let mut bound_levels = None;
                let mut retired_bits = 0u64;
                let mut entries_split = candidate.entries_split;
                if quadrance > law.excursion_squared {
                    if let Some((bound, total, products, payload)) = coarsening::excursion_levels(
                        normal,
                        &original.map,
                        metric,
                        &law.excursion_squared,
                    )? {
                        total_quadrance = Some(total);
                        bound_levels = Some(bound);
                        metric_products = metric_products
                            .checked_add(products)
                            .ok_or(HnnError::CountOverflow)?;
                        metric_bits = metric_bits
                            .checked_add(payload)
                            .ok_or(HnnError::CountOverflow)?;
                        if bound > landing_levels {
                            retired_bits = candidate.workspace_bits;
                            candidate = coarsening::adaptive_map_at(normal, stroke, bound)?
                                .ok_or(HnnError::Unadmitted {reason:"the same nonzero attained carry remains present at its metric-derived cell"})?;
                            entries_split = entries_split
                                .checked_add(candidate.entries_split)
                                .ok_or(HnnError::CountOverflow)?;
                            let (q, products, payload) =
                                local_map_metric(&original.map, &candidate.law.map, metric)?;
                            quadrance = q;
                            metric_products = metric_products
                                .checked_add(products)
                                .ok_or(HnnError::CountOverflow)?;
                            metric_bits = metric_bits
                                .checked_add(payload)
                                .ok_or(HnnError::CountOverflow)?;
                            attempts = 2;
                        }
                    }
                }
                let coarsening::AdaptiveMap {
                    law: map,
                    stroke: map_stroke,
                    from,
                    to,
                    levels,
                    largest,
                    landed,
                    entries_split: _,
                    mut workspace_bits,
                } = candidate;
                workspace_bits = workspace_bits
                    .checked_add(retired_bits)
                    .and_then(|b| b.checked_add(metric_bits))
                    .ok_or(HnnError::CountOverflow)?;
                let delta = map
                    .map
                    .entries()
                    .iter()
                    .zip(original.map.entries())
                    .map(|(a, b)| a - b)
                    .collect::<Vec<_>>();
                let native_delta = native_map
                    .entries()
                    .iter()
                    .zip(original.map.entries())
                    .map(|(a, b)| a - b)
                    .collect::<Vec<_>>();
                let proposed_carry = (0..map.map.entries().len())
                    .map(|i| map.map_carry.at(i))
                    .collect::<Vec<_>>();
                for x in delta.iter().chain(metric.iter().flatten()) {
                    workspace_bits = workspace_bits
                        .checked_add(bits(x))
                        .ok_or(HnnError::CountOverflow)?;
                }
                for x in native_map
                    .entries()
                    .iter()
                    .chain(&native_delta)
                    .chain(&native_carry)
                    .chain(&proposed_carry)
                {
                    workspace_bits = workspace_bits
                        .checked_add(bits(x))
                        .ok_or(HnnError::CountOverflow)?;
                }
                let mut proposed = next.clone();
                proposed.rings[ring].receiving = Some(map);
                let mut counted = retained.clone();
                counted.insert(locus);
                let withheld = if quadrance > law.excursion_squared {
                    Some(ReceivingMapRefinementWithheld::MetricExcursion)
                } else if proposed.bits_within(&counted) > self.budget {
                    Some(ReceivingMapRefinementWithheld::MaterialBudget)
                } else {
                    None
                };
                if withheld.is_none() {
                    next = proposed;
                    strokes.insert(locus, map_stroke);
                }
                map_refinements.push(ReceivingMapRefinement {
                    ring,
                    from,
                    to,
                    levels,
                    landing_levels,
                    attempts,
                    first_quadrance,
                    total_quadrance,
                    bound_levels,
                    largest,
                    landed,
                    native_delta,
                    native_carry,
                    proposed_carry,
                    quadrance,
                    excursion_squared: law.excursion_squared.clone(),
                    withheld,
                    entries_split,
                    metric_products,
                    workspace_bits,
                });
            }
        }
        let refined = next.refined_below_grain_admitted(
            &frozen,
            retained,
            self.budget,
            |candidate, contact| {
                // Re-expression divides all six carriers, so an old C/K remainder can land
                // even when only D was requested. Admit the FULL resulting C/K endpoint at
                // this same actual canonical u/p; no positive supply is supplied by rebase.
                let crossing =
                    self.local_storage_crossing(candidate, contact, canonical.as_ref(), carry)?;
                let disposition = match crossing.refusal {
                    Some(reason) => LocalResponseDisposition::Reflected {
                        reason: local_refinement_reason(reason),
                    },
                    None => LocalResponseDisposition::Applied,
                };
                let applied = if crossing.refusal.is_none() {
                    crossing.capacitive.as_ref().expect("admitted range") + &crossing.stiffness
                } else {
                    Rat::zero()
                };
                refinement_work.push(LocalMaterialWork {
                    contact,
                    capacitive: crossing.capacitive,
                    stiffness: crossing.stiffness,
                    applied,
                    disposition,
                });
                Ok(crossing.refusal)
            },
        )?;
        // Physical work admission alone does not publish a refinement whose boost or
        // retained bits subsequently refuse. Keep its proposed work but mark zero applied.
        for r in &refined {
            if let Some(reason) = r.withheld {
                let Locus::Channel(contact) = r.locus else {
                    unreachable!("only channels refine here")
                };
                if let Some(work) = refinement_work.iter_mut().find(|w| w.contact == contact) {
                    work.applied = Rat::zero();
                    work.disposition = LocalResponseDisposition::Reflected {
                        reason: local_refinement_reason(reason),
                    };
                }
            }
        }
        vanished.retain(|(locus, family)| {
            !map_refinements.iter().any(|r| {
                r.withheld.is_none()
                    && *locus == Locus::ReceivingMap(r.ring)
                    && *family == Family::Map
            }) && !refined
                .iter()
                .any(|r| r.locus == *locus && r.landed.iter().any(|(c, ..)| family.carries(c)))
        });
        // The retained storage bound belongs to the actual final endpoint, including accepted
        // carry landing. It is not the sum of a coarse and a refined intermediate crossing.
        let mut growth = Rat::zero();
        for contact in 0..next.contacts.len() {
            growth += self
                .local_storage_crossing(&next, contact, canonical.as_ref(), carry)?
                .growth
                .expect("every final storage endpoint was admitted");
        }
        for (contact, material) in next.contacts.iter().enumerate() {
            if let Some(boost) = &material.boost {
                boost.certify(contact, material)?;
            }
        }
        field.holarchy(&next)?;
        for r in &mut readings {
            let before = self.local_values(r.locus, r.family)?;
            let after = next.local_values(r.locus, r.family)?;
            if before.len() != after.len() {
                return refuse("the local response preserves each complete material carrier shape");
            }
            r.actual_delta = after.iter().zip(before).map(|(a, b)| a - b).collect();
        }
        next.carries.retain(|_, c| !c.0.is_empty());
        let mut released = Vec::new();
        let mut stepped = 0;
        for (locus, stroke) in &strokes {
            if stroke.moved() {
                next.clocks.insert(*locus, stroke.clock());
            }
            stepped += stroke.stepped();
            released.extend(
                stroke
                    .released()
                    .into_iter()
                    .map(|(c, i, r)| (*locus, c, i, r)),
            );
        }
        next.finalize_receiving_releases(&strokes)?;
        next.commit = self.commit.checked_add(1).ok_or(HnnError::CountOverflow)?;
        next.storage_product = &self.storage_product * (Rat::one() + &growth);
        let bits = next.bits_within(retained);
        if bits > self.budget {
            return Err(HnnError::ConstitutionBudget {
                bits,
                budget: self.budget,
                commit: self.commit,
                loci: self.grown(&next, retained),
            });
        }
        drop(post_cost);
        let reading_cost = migration_profile::Span::begin("response.reading", None);
        for (index, family) in readings.iter().enumerate() {
            let _family = migration_profile::Span::begin("response.family_reading", Some(index));
            migration_profile::Span::rats("response.family_reading", "etaD", &family.requested_delta);
            migration_profile::Span::rats("response.family_reading", "actual_delta", &family.actual_delta);
        }
        migration_profile::Span::rats("response.final", "released", released.iter().map(|(_,_,_,v)|v));
        let reading = ConstitutiveResponseReading {
            law: law.clone(),
            families: readings,
            material_work: work,
            resonator_work,
            standing,
            standing_proposal,
            backtracks: strokes.values().flat_map(|s| s.backtracks().iter().cloned()).collect(),
            refinement_work,
            refined,
            map_refinements,
            vanished,
            commit: next.commit,
            bits: next.exact_bits(),
            budget: self.budget,
            loci: deposit.loci(),
            stepped,
            charts,
            map_precision_started,
            released,
            carry_before: self.carried_remainders(),
            carries: next.carried_remainders(),
            landmarks: deposit.landmarks().len() as u64,
            receiving: deposit.receiving().len() as u64,
            storage_growth: growth,
            consolidation,
        };
        drop(reading_cost);
        Ok((next, reading))
    }

    fn local_storage_crossing(
        &self,
        candidate: &Self,
        contact: usize,
        canonical: Option<&crate::hnn::word::EndChange>,
        carry: Option<&ReceptionCarry>,
    ) -> Result<LocalStorageCrossing, HnnError> {
        let old = &self.contacts[contact];
        let new = &candidate.contacts[contact];
        if old.storage == new.storage && old.stiffness == new.stiffness {
            return Ok(LocalStorageCrossing {
                capacitive: Some(Rat::zero()),
                stiffness: Rat::zero(),
                growth: Some(Rat::zero()),
                refusal: None,
            });
        }
        let width = old.storage.rows();
        let (u, w, p) = match carry {
            Some(c) => {
                let s = canonical
                    .expect("the retained descriptor was crossed above")
                    .states
                    .get(contact)
                    .ok_or(HnnError::HeldMomentum { contact })?;
                let p = c
                    .momenta
                    .get(contact)
                    .ok_or(HnnError::HeldMomentum { contact })?;
                if s[0].len() != width || s[1].len() != width || p.len() != width {
                    return Err(HnnError::HeldMomentum { contact });
                }
                (s[0].clone(), s[1].clone(), p.clone())
            }
            None => (
                vec![Rat::zero(); width],
                vec![Rat::zero(); width],
                vec![Rat::zero(); width],
            ),
        };
        let (old_c, new_c) = (gram(&old.storage)?, gram(&new.storage)?);
        if old_c.apply(&w)? != p {
            return Err(HnnError::HeldMomentum { contact });
        }
        let old_k = signed_stiffness(
            &old.stiffness,
            old.boost.as_ref().map(|b| b.signature.as_slice()),
        )?;
        let new_k = signed_stiffness(
            &new.stiffness,
            new.boost.as_ref().map(|b| b.signature.as_slice()),
        )?;
        let stiffness = (dot(&u, &new_k.apply(&u)?) - dot(&u, &old_k.apply(&u)?)) / rat(2, 1);
        let target = crate::ratio::linear::vector::sub(&p, &new_c.apply(&w)?);
        let after_w = new_c
            .preimage_fibre(&target)?
            .map(|(jump, _)| crate::ratio::linear::vector::add(&w, &jump));
        let capacitive = after_w
            .as_ref()
            .map(|after| dot(&p, &crate::ratio::linear::vector::sub(after, &w)) / rat(2, 1));
        let growth = match (
            direct_growth(&old_c, &new_c)?,
            direct_growth(&gram(&old.stiffness)?, &gram(&new.stiffness)?)?,
        ) {
            (Some(c), Some(k)) => Some(c + k),
            _ => None,
        };
        let refusal = match &capacitive {
            None => Some(RefinementWithheld::HeldMomentum),
            Some(c) if c + &stiffness > Rat::zero() => Some(RefinementWithheld::MaterialWork),
            _ if growth.is_none() => Some(RefinementWithheld::UncertifiedStorage),
            _ => None,
        };
        Ok(LocalStorageCrossing {
            capacitive,
            stiffness,
            growth,
            refusal,
        })
    }

    /// Read only the named actual normal-law role. This numerical getter issues no
    /// contact, comparison or sample; the publisher binds ring/frame/prior/clock.
    pub(crate) fn confidence_normal_law(&self, locus: LinearLocus) -> Option<&NormalLaw> {
        let ring = self.rings.get(confidence_ring(locus))?;
        match locus {
            LinearLocus::SourcePort(_) => ring.source.as_ref(),
            LinearLocus::Contrast(_) => Some(&ring.contrast),
            LinearLocus::Receiving(_) => ring.receiving.as_ref(),
        }
    }

    fn confidence_normal_law_mut(&mut self, locus: LinearLocus) -> Option<&mut NormalLaw> {
        let ring = self.rings.get_mut(confidence_ring(locus))?;
        match locus {
            LinearLocus::SourcePort(_) => ring.source.as_mut(),
            LinearLocus::Contrast(_) => Some(&mut ring.contrast),
            LinearLocus::Receiving(_) => ring.receiving.as_mut(),
        }
    }

    fn confidence_before_response(
        &self,
        next: &mut Self,
        deposit: &Deposit,
        retained: &BTreeSet<Locus>,
        field: &Field,
        input: &LocalConsolidationInput,
    ) -> Result<LocalConsolidationReading, HnnError> {
        use consolidation::{
            ConfidenceExchange, ConfidenceLocus, ConsolidationHold, ConsolidationWork,
        };
        let held = |reason| LocalConsolidationReading::Held {
            reason,
            work: ConsolidationWork::default(),
        };
        let [source, sink] = input.rings;
        if input.rings != input.loci.map(confidence_ring)
            || !matches!(input.loci[1], LinearLocus::Receiving(_))
            || source == sink
            || input.loci.iter().any(|locus| {
                confidence_ring(*locus) >= self.rings.len()
                    || !retained.contains(&locus.locus())
                    || self.released.contains(&locus.locus())
                    || matches!(locus, LinearLocus::SourcePort(g) if !field.is_source(*g))
            })
        {
            return Ok(held(ConsolidationHold::ForeignPair));
        }
        let Some(contact) = input.contact.as_ref() else {
            return Ok(held(ConsolidationHold::MissingContact));
        };
        let Some(geometry) = field.contacts().get(contact.contact) else {
            return Ok(held(ConsolidationHold::ForeignPair));
        };
        let (from, to) = geometry.ends();
        if !((source == from && sink == to) || (source == to && sink == from)) {
            return Ok(held(ConsolidationHold::ForeignPair));
        }
        let material = &self.contacts[contact.contact];
        // Surface and signed-boost supplements remain outside this contact-work policy.
        // No absent supplement or nominal passive form substitutes for that scope.
        if material.surface.is_some() || material.boost.is_some() {
            return Ok(held(ConsolidationHold::ContactSupplement));
        }
        let (Some(source_law), Some(sink_law)) = (
            self.confidence_normal_law(input.loci[0]),
            self.confidence_normal_law(input.loci[1]),
        ) else {
            return Ok(held(ConsolidationHold::UnsupportedNormalLaw));
        };
        let pair_bits = source_law
            .carrier_bits()
            .total()
            .checked_add(sink_law.carrier_bits().total())
            .ok_or(HnnError::CountOverflow)?;
        let outside = self
            .bits_within(retained)
            .checked_sub(pair_bits)
            .ok_or(HnnError::CountOverflow)?;
        let pair_budget = self.budget.saturating_sub(outside);
        let samples = |locus| {
            deposit
                .linear()
                .iter()
                .find_map(|step| (step.locus == locus).then_some(step.samples.as_slice()))
                .unwrap_or(&[])
        };
        let contact_law = crate::holon::element::ContactConstitution::new(
            gram(&material.storage)?,
            gram(&material.stiffness)?,
            gram(&material.dissipation)?,
        )?;
        let exchange = consolidation::prepare_confidence_exchange(
            ConfidenceLocus {
                locus: input.loci[0],
                law: source_law,
                rule: self.chart_rule(input.loci[0].locus())?,
                prior_scale: input.prior_scales[0],
                samples: samples(input.loci[0]),
                effort: input.effort[0].as_ref(),
            },
            ConfidenceLocus {
                locus: input.loci[1],
                law: sink_law,
                rule: self.chart_rule(input.loci[1].locus())?,
                prior_scale: input.prior_scales[1],
                samples: samples(input.loci[1]),
                effort: input.effort[1].as_ref(),
            },
            &contact_law,
            Some(contact),
            pair_budget,
        );
        Ok(match exchange {
            ConfidenceExchange::Held { reason, work } => {
                LocalConsolidationReading::Held { reason, work }
            }
            ConfidenceExchange::Prepared { laws, reading } => {
                let [source_next, sink_next] = *laws;
                *next
                    .confidence_normal_law_mut(input.loci[0])
                    .ok_or(HnnError::Lattice {
                        locus: input.loci[0].locus(),
                    })? = source_next;
                *next
                    .confidence_normal_law_mut(input.loci[1])
                    .ok_or(HnnError::Lattice {
                        locus: input.loci[1].locus(),
                    })? = sink_next;
                // One combined material event: ordinary strokes below use these same
                // original-clock+1 values, so they cannot advance a policy locus twice.
                for linear in input.loci {
                    let locus = linear.locus();
                    let clock = self
                        .clock(locus)
                        .checked_add(1)
                        .ok_or(HnnError::CountOverflow)?;
                    next.clocks.insert(locus, clock);
                }
                LocalConsolidationReading::Prepared(reading)
            }
        })
    }

    fn local_values(&self, locus: Locus, family: Family) -> Result<Vec<Rat>, HnnError> {
        let values = match (locus, family) {
            (Locus::Channel(a), Family::Factor(f)) => {
                factor_matrix(&self.contacts[a], f)?.entries().to_vec()
            }
            (Locus::Element(g), Family::Passive) => self.rings[g].passive.entries().to_vec(),
            (Locus::Element(g), Family::Slices) => self.rings[g]
                .slices
                .iter()
                .flat_map(|(u, v)| u.iter().chain(v))
                .cloned()
                .collect(),
            (Locus::Standing(g), Family::Standing) => self.rings[g].standing.clone(),
            (Locus::Resonator(g), Family::Resonator(f)) => vec![
                self.rings[g]
                    .resonator
                    .as_ref()
                    .ok_or(HnnError::Lattice { locus })?
                    .gains()[f]
                    .clone(),
            ],
            (Locus::SourcePort(g), Family::Pair(offset)) => {
                let pair = &self.rings[g]
                    .pairs
                    .iter()
                    .find(|(o, _)| *o == offset)
                    .ok_or(HnnError::Offset { offset })?
                    .1;
                pair.outputs()
                    .iter()
                    .chain(pair.current_reads())
                    .chain(pair.earlier_reads())
                    .flatten()
                    .cloned()
                    .collect()
            }
            (Locus::SourcePort(g), Family::Map) => self.rings[g]
                .source
                .as_ref()
                .ok_or(HnnError::MissingSourcePort { ring: g })?
                .map
                .entries()
                .to_vec(),
            (Locus::Element(g), Family::Map) => self.rings[g].contrast.map.entries().to_vec(),
            (Locus::ReceivingMap(g), Family::Map) => self.rings[g]
                .receiving
                .as_ref()
                .ok_or(HnnError::MissingReceivingMap { ring: g })?
                .map
                .entries()
                .to_vec(),
            _ => return Err(HnnError::Lattice { locus }),
        };
        Ok(values)
    }

    fn admit_local_factor(&self, g: &FactorGradient) -> Result<(), HnnError> {
        let locus = g.locus();
        let valid = match g {
            FactorGradient::Passive { ring, gradient } => self
                .rings
                .get(*ring)
                .is_some_and(|r| same_shape(&r.passive, gradient)),
            FactorGradient::Storage { contact, gradient } => self
                .contacts
                .get(*contact)
                .is_some_and(|r| same_shape(&r.storage, gradient)),
            FactorGradient::Stiffness { contact, gradient } => self
                .contacts
                .get(*contact)
                .is_some_and(|r| same_shape(&r.stiffness, gradient)),
            FactorGradient::Dissipation { contact, gradient } => self
                .contacts
                .get(*contact)
                .is_some_and(|r| same_shape(&r.dissipation, gradient)),
            FactorGradient::Slices { ring, gradient } => self.rings.get(*ring).is_some_and(|r| {
                r.slices.len() == gradient.len()
                    && r.slices
                        .iter()
                        .zip(gradient)
                        .all(|((u, v), (du, dv))| u.len() == du.len() && v.len() == dv.len())
            }),
            FactorGradient::Standing { ring, gradient, .. } => self
                .rings
                .get(*ring)
                .is_some_and(|r| r.standing.len() == gradient.len()),
            FactorGradient::Resonator { ring, family, .. } => self
                .rings
                .get(*ring)
                .and_then(|r| r.resonator.as_ref())
                .is_some_and(|r| *family < r.gain_count()),
            FactorGradient::PairPort {
                ring,
                offset,
                outputs,
                current,
                earlier,
            } => self
                .rings
                .get(*ring)
                .and_then(|r| r.pairs.iter().find(|(o, _)| o == offset))
                .is_some_and(|(_, p)| {
                    [
                        (p.outputs(), outputs),
                        (p.current_reads(), current),
                        (p.earlier_reads(), earlier),
                    ]
                    .iter()
                    .all(|(a, b)| {
                        a.len() == b.len()
                            && a.iter().zip(b.iter()).all(|(a, b)| a.len() == b.len())
                    })
                }),
        };
        if !valid {
            return Err(HnnError::Lattice { locus });
        }
        Ok(())
    }
}

fn confidence_ring(locus: LinearLocus) -> usize {
    match locus {
        LinearLocus::SourcePort(g) | LinearLocus::Contrast(g) | LinearLocus::Receiving(g) => g,
    }
}

struct LocalStorageCrossing {
    capacitive: Option<Rat>,
    stiffness: Rat,
    growth: Option<Rat>,
    refusal: Option<RefinementWithheld>,
}

fn local_refinement_reason(reason: RefinementWithheld) -> &'static str {
    match reason {
        RefinementWithheld::HeldMomentum => {
            "the requested storage cannot hold the actual canonical momentum"
        }
        RefinementWithheld::MaterialWork => {
            "the requested fixed-u/fixed-p C/K crossing needs positive undeclared material supply"
        }
        RefinementWithheld::UncertifiedStorage => {
            "the requested storage crossing has no supported direct growth bound"
        }
        RefinementWithheld::SingularBoost => "the refined boost solve is singular",
        RefinementWithheld::Budget => "the refined material exceeds its actual retained budget",
    }
}

fn dot(a: &[Rat], b: &[Rat]) -> Rat {
    a.iter().zip(b).map(|(a, b)| a * b).sum()
}

/// One algebraically derived candidate, checked by the existing exact inertia owner.
/// The column range solves give a generalized quotient on the old support; its trace
/// bounds the PSD generalized eigenvalues. No grid, spectral search or halving is used.
fn direct_growth(old: &ExactRatMatrix, new: &ExactRatMatrix) -> Result<Option<Rat>, HnnError> {
    if old == new {
        return Ok(Some(Rat::zero()));
    }
    if !same_shape(old, new) || old.rows() != old.columns() {
        return Ok(None);
    }
    let rows = new.to_rows();
    let mut trace = Rat::zero();
    for j in 0..old.columns() {
        let column = rows.iter().map(|r| r[j].clone()).collect::<Vec<_>>();
        let Some((point, _)) = old.preimage_fibre(&column)? else {
            return Ok(None);
        };
        trace += &point[j];
    }
    if trace.is_negative() {
        return Ok(None);
    }
    let old = matrix_form(old).map_err(crate::holon::HolonError::from)?;
    let new = matrix_form(new).map_err(crate::holon::HolonError::from)?;
    Ok(CommittedEnergyBound::certify_deposit(&old, &new, &trace)
        .is_ok()
        .then_some(trace))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hnn::word::EndChange;

    fn setup() -> (Field, Constitution, Current, LocalResponseLaw) {
        let field = crate::hnn::tests::learning::chain();
        let theta = crate::hnn::tests::learning::generic(&field, 9);
        let current = Current::at_rest(&field);
        let law = LocalResponseLaw::new(Rat::one(), Rat::one()).unwrap();
        (field, theta, current, law)
    }

    fn receiving_codec_setup() -> (Field, Constitution, Current, LocalResponseLaw, Deposit) {
        let (field, mut theta, current, law) = setup();
        let dimensions = theta.receiving_law(2).unwrap().map();
        let mut normal = NormalLaw::with_receiving_prior(
            ExactRatMatrix::zero(dimensions.rows(), dimensions.columns()).unwrap(),
            0,
        );
        normal.map_codec = coarsening::read_map_codec(
            &mut format!(
                "map-codec 16 {} {} 0 1",
                dimensions.rows(),
                dimensions.columns()
            )
            .lines(),
            &normal.map,
        )
        .unwrap();
        theta.rings[2].receiving = Some(normal);
        let n = theta.receiving_law(2).unwrap().map.columns();
        let mut feature = vec![Rat::zero(); n];
        feature[0] = Rat::one();
        let mut covector = vec![Rat::zero(); theta.receiving_law(2).unwrap().map.rows()];
        covector[0] = rat(1, 100);
        covector[2] = rat(-1, 100);
        let deposit = Deposit::new(
            &theta,
            vec![LinearStep {
                locus: LinearLocus::Receiving(2),
                samples: vec![Sample {
                    weight: Rat::one(),
                    feature,
                    covector,
                    masses: Some(receiving_masses(theta.receiving_law(2).unwrap().map.rows())),
                }],
            }],
            Vec::new(),
            Vec::new(),
        );
        (field, theta, current, law, deposit)
    }

    fn receiving_masses(rows: usize) -> Vec<Rat> {
        assert!(rows > 0 && rows % 2 == 0);
        vec![Rat::new(BigInt::one(), BigInt::from(rows / 2)); rows / 2]
    }

    #[test]
    fn ordinary_native_receiving_map_bootstraps_its_actual_tiny_local_response() {
        let (field, mut theta, current, law, old) = receiving_codec_setup();
        theta.rings[2].receiving.as_mut().unwrap().map_codec = None;
        let mut linear = old.linear().to_vec();
        for sample in &mut linear[0].samples {
            sample.covector.fill(Rat::zero());
            sample.covector[0] = Lattice::new(100).unit();
            sample.covector[2] = -Lattice::new(100).unit();
        }
        let deposit = Deposit::new(&theta, linear, Vec::new(), Vec::new());
        let before = theta.clone();
        let (next, read) = theta.local_response_on(
            &deposit, &theta.held(), &field, &current, None, &law).unwrap();
        assert_eq!(theta, before);
        assert_eq!(read.map_precision_started.len(), 1);
        assert_eq!(read.map_precision_started[0].0, 2);
        assert!(next.receiving_law(2).unwrap().map_codec.is_some());
        let response = read.families.iter().find(|r| r.locus == Locus::ReceivingMap(2)).unwrap();
        assert!(response.quadrance.is_positive());
        assert!(response.applied_step.is_positive());
        assert!(response.actual_delta.iter().any(|x| !x.is_zero()));
        assert!(!read.vanished.contains(&(Locus::ReceivingMap(2), Family::Map)));
        assert!(read.released.iter().all(|(l, c, ..)| *l != Locus::ReceivingMap(2) || *c != Carrier::Map));
        for i in 0..response.actual_delta.len() {
            assert_eq!(&response.actual_delta[i] + next.receiving_law(2).unwrap().map_carry.at(i),
                &response.requested_delta[i] + theta.receiving_law(2).unwrap().map_carry.at(i));
        }
        assert_eq!(next.commit(), theta.commit() + 1);
        assert_ne!(next.receiving_law(2).unwrap().map.apply(&deposit.linear()[0].samples[0].feature).unwrap(),
            theta.receiving_law(2).unwrap().map.apply(&deposit.linear()[0].samples[0].feature).unwrap());
        let mut saved = String::new(); write_law(&mut saved, next.receiving_law(2).unwrap());
        assert_eq!(read_law(&mut saved.lines(), next.receiving_law(2).unwrap().map.clone()).unwrap(),
            *next.receiving_law(2).unwrap());
    }

    #[test]
    fn installed_receiving_map_lands_a_tiny_local_response_in_its_original_metric() {
        let (field, theta, current, law, deposit) = receiving_codec_setup();
        let original = theta.clone();
        let (next, reading) = theta
            .local_response_on(&deposit, &theta.held(), &field, &current, None, &law)
            .unwrap();
        assert_eq!(theta, original);
        assert_eq!(reading.map_refinements.len(), 1);
        let refinement = &reading.map_refinements[0];
        assert_eq!(refinement.withheld, None);
        assert!(refinement.to.unit() / rat(2, 1) < refinement.largest);
        assert!(refinement.quadrance <= law.excursion_squared);
        assert!(refinement.landed.iter().any(|(_, x)| !x.is_zero()));
        let response = reading
            .families
            .iter()
            .find(|r| r.locus == Locus::ReceivingMap(2))
            .unwrap();
        assert!(response.requested_delta.iter().any(|x| !x.is_zero()));
        assert!(response.requested_delta.iter().all(|x| x.abs() < rat(1, 2)));
        assert!(response.actual_delta.iter().any(|x| !x.is_zero()));
        assert_eq!(next.commit(), theta.commit() + 1);
        assert_eq!(
            next.clock(Locus::ReceivingMap(2)),
            theta.clock(Locus::ReceivingMap(2)) + 1
        );
        assert!(
            !reading
                .vanished
                .contains(&(Locus::ReceivingMap(2), Family::Map))
        );
        assert!(
            reading
                .released
                .iter()
                .all(|(l, c, ..)| *l != Locus::ReceivingMap(2) || *c != Carrier::Map)
        );
        for i in 0..response.actual_delta.len() {
            assert_eq!(
                &response.actual_delta[i] + next.receiving_law(2).unwrap().map_carry.at(i),
                &response.requested_delta[i] + theta.receiving_law(2).unwrap().map_carry.at(i)
            );
        }
    }

    #[test]
    fn receiving_response_derives_one_finer_cell_when_first_landing_exceeds_excursion() {
        let (field, mut theta, current, law, old_deposit) = receiving_codec_setup();
        let n = theta.receiving_law(2).unwrap().map.columns();
        for row in 0..4 {
            theta.rings[2]
                .receiving
                .as_mut()
                .unwrap()
                .map_carry
                .0
                .insert(row * n, rat(3, 10));
        }
        let deposit = Deposit::new(
            &theta,
            old_deposit.linear().to_vec(),
            Vec::new(),
            Vec::new(),
        );
        let (next, reading) = theta
            .local_response_on(&deposit, &theta.held(), &field, &current, None, &law)
            .unwrap();
        let refinement = &reading.map_refinements[0];
        assert_eq!(refinement.attempts, 2);
        assert!(refinement.first_quadrance > law.excursion_squared);
        assert!(refinement.total_quadrance.as_ref().unwrap() < &law.excursion_squared);
        assert!(refinement.levels > refinement.landing_levels);
        assert!(refinement.quadrance <= law.excursion_squared);
        assert_eq!(refinement.withheld, None);
        assert_eq!(next.commit(), theta.commit() + 1);
        for i in 0..refinement.native_carry.len() {
            let took = refinement
                .landed
                .iter()
                .find(|(j, _)| *j == i)
                .map_or_else(Rat::zero, |(_, x)| x.clone());
            assert_eq!(
                took + &refinement.proposed_carry[i],
                refinement.native_carry[i]
            );
        }
    }

    #[test]
    fn old_idle_receiving_carry_is_in_the_full_metric_and_withheld_endpoint_stays_coarse() {
        let (field, mut theta, current, _, _) = receiving_codec_setup();
        // This idle column is orthogonal to the new sample. Re-expression must
        // nevertheless account/admit it, rather than checking only eta D.
        theta.rings[2]
            .receiving
            .as_mut()
            .unwrap()
            .map_carry
            .0
            .insert(1, rat(2, 5));
        let mut feature = vec![Rat::zero(); theta.receiving_law(2).unwrap().map.columns()];
        feature[0] = Rat::one();
        let mut covector = vec![Rat::zero(); theta.receiving_law(2).unwrap().map.rows()];
        covector[0] = rat(1, 100);
        covector[2] = rat(-1, 100);
        let deposit = Deposit::new(
            &theta,
            vec![LinearStep {
                locus: LinearLocus::Receiving(2),
                samples: vec![Sample {
                    weight: Rat::one(),
                    feature,
                    covector,
                    masses: Some(receiving_masses(theta.receiving_law(2).unwrap().map.rows())),
                }],
            }],
            Vec::new(),
            Vec::new(),
        );
        let law = LocalResponseLaw::new(rat(1, 100), rat(1, 100)).unwrap();
        let (next, reading) = theta
            .local_response_on(&deposit, &theta.held(), &field, &current, None, &law)
            .unwrap();
        let refinement = &reading.map_refinements[0];
        assert_eq!(
            refinement.withheld,
            Some(ReceivingMapRefinementWithheld::MetricExcursion)
        );
        assert!(refinement.quadrance > law.excursion_squared);
        assert!(refinement.landed.iter().any(|(i, _)| *i == 1));
        assert_eq!(
            next.receiving_precision_mesh(2),
            theta.receiving_precision_mesh(2)
        );
        assert_eq!(
            next.receiving_law(2).unwrap().map,
            theta.receiving_law(2).unwrap().map
        );
        assert_eq!(next.receiving_law(2).unwrap().map_carry.at(1), rat(2, 5));
        assert_eq!(next.commit(), theta.commit() + 1);
        let response = reading
            .families
            .iter()
            .find(|r| r.locus == Locus::ReceivingMap(2))
            .unwrap();
        assert!(
            &response.requested_step * &response.requested_step * &response.quadrance
                <= law.excursion_squared
        );
        assert!(response.actual_delta.iter().all(Zero::is_zero));
        assert!(
            reading
                .vanished
                .contains(&(Locus::ReceivingMap(2), Family::Map))
        );
    }

    #[test]
    fn no_reached_or_zero_receiving_response_never_wakes_an_old_map_carry() {
        let (field, mut theta, current, law, _) = receiving_codec_setup();
        theta.rings[2]
            .receiving
            .as_mut()
            .unwrap()
            .map_carry
            .0
            .insert(0, rat(1, 7));
        let n = theta.receiving_law(2).unwrap().map.columns();
        let mut feature = vec![Rat::zero(); n];
        feature[0] = Rat::one();
        for samples in [
            Vec::new(),
            vec![Sample {
                weight: Rat::one(),
                feature,
                covector: vec![Rat::zero(); theta.receiving_law(2).unwrap().map.rows()],
                masses: Some(receiving_masses(theta.receiving_law(2).unwrap().map.rows())),
            }],
        ] {
            let deposit = Deposit::new(
                &theta,
                vec![LinearStep {
                    locus: LinearLocus::Receiving(2),
                    samples,
                }],
                Vec::new(),
                Vec::new(),
            );
            let (next, reading) = theta
                .local_response_on(&deposit, &theta.held(), &field, &current, None, &law)
                .unwrap();
            assert!(reading.map_refinements.is_empty());
            assert_eq!(
                next.receiving_precision_mesh(2),
                theta.receiving_precision_mesh(2)
            );
            assert_eq!(next.receiving_law(2).unwrap().map_carry.at(0), rat(1, 7));
        }
    }

    #[test]
    fn receiving_remesh_budget_refusal_keeps_exact_complete_native_coarse_successor() {
        let (field, mut theta, current, law, deposit) = receiving_codec_setup();
        let (fine, _) = theta
            .local_response_on(&deposit, &theta.held(), &field, &current, None, &law)
            .unwrap();
        let mut coarse = fine.clone();
        let normal = coarse.rings[2].receiving.as_mut().unwrap();
        let total = (0..normal.map.entries().len())
            .map(|i| &normal.map.entries()[i] + normal.map_carry.at(i))
            .collect::<Vec<_>>();
        let mesh = Lattice::new(0);
        let mut values = Vec::new();
        let mut rest = Carry::default();
        for (i, x) in total.into_iter().enumerate() {
            let (q, r) = mesh.div_rem(&x);
            values.push(Rat::new(q, mesh.scale()));
            if !r.is_zero() {
                rest.0.insert(i, r);
            }
        }
        normal.map = flat_matrix(normal.map.rows(), normal.map.columns(), values).unwrap();
        normal.map_carry = rest;
        normal.map_codec = coarsening::read_map_codec(
            &mut format!(
                "map-codec 16 {} {} 0 1",
                normal.map.rows(),
                normal.map.columns()
            )
            .lines(),
            &normal.map,
        )
        .unwrap();
        let retained = theta.held();
        let budget = coarse.bits_within(&retained);
        assert!(
            fine.bits_within(&retained) > budget,
            "fixture separates actual refined/coarse bit populations"
        );
        theta.budget = budget;
        let deposit = Deposit::new(&theta, deposit.linear().to_vec(), Vec::new(), Vec::new());
        let (next, reading) = theta
            .local_response_on(&deposit, &retained, &field, &current, None, &law)
            .unwrap();
        coarse.budget = budget;
        assert_eq!(
            reading.map_refinements[0].withheld,
            Some(ReceivingMapRefinementWithheld::MaterialBudget)
        );
        assert_eq!(next, coarse);
        assert!(next.bits_within(&retained) <= budget);
        assert_eq!(reading.commit, theta.commit() + 1);
    }
    fn held(field: &Field, theta: &Constitution, u: Vec<Rat>, w: Vec<Rat>) -> ReceptionCarry {
        let states = field
            .contacts()
            .iter()
            .enumerate()
            .map(|(a, c)| {
                if a == 0 {
                    [u.clone(), w.clone()]
                } else {
                    [vec![Rat::zero(); c.width()], vec![Rat::zero(); c.width()]]
                }
            })
            .collect::<Vec<_>>();
        let momenta = states
            .iter()
            .enumerate()
            .map(|(a, s)| {
                gram(&theta.contacts[a].storage)
                    .unwrap()
                    .apply(&s[1])
                    .unwrap()
            })
            .collect();
        ReceptionCarry {
            change: EndChange {
                storage: field
                    .rings()
                    .iter()
                    .map(|r| vec![Rat::zero(); r.width()])
                    .collect(),
                arrivals: field
                    .contacts()
                    .iter()
                    .map(|c| {
                        let (from, to) = c.ends();
                        [
                            vec![Rat::zero(); field.ring(from).width()],
                            vec![Rat::zero(); field.ring(to).width()],
                        ]
                    })
                    .collect(),
                states,
                resonators: vec![None; field.rings().len()],
                resonator_phases: vec![None; field.rings().len()],
            },
            ticks: 0,
            conductances: vec![Rat::one(); field.contacts().len()],
            momenta,
            resonator_momenta: vec![None; field.rings().len()],
            contact_feedback: None,
        }
    }

    #[test]
    fn direct_rate_has_no_grain_floor_and_obeys_its_declared_metric_excursion() {
        let law = LocalResponseLaw::new(rat(3, 2), rat(5, 7)).unwrap();
        for q in [rat(1, 1 << 20), rat(1, 1), rat(1 << 20, 1)] {
            let eta = law.rate(&q, true).unwrap();
            assert!(eta.is_positive());
            assert!(&eta * &eta * &q <= law.excursion_squared);
        }
        assert!(law.rate(&Rat::zero(), true).is_err());
        assert_eq!(law.rate(&Rat::zero(), false).unwrap(), Rat::zero());
        assert!(LocalResponseLaw::new(rat(-1, 1), Rat::one()).is_err());
        assert!(LocalResponseLaw::new(Rat::one(), Rat::zero()).is_err());
    }

    #[test]
    fn local_normal_response_absorbs_zero_error_statistics_and_moves_real_source_material() {
        let (field, theta, current, law) = setup();
        let source = theta.source_law(0).unwrap();
        let samples = |value| {
            vec![Sample {
                weight: Rat::one(),
                feature: vec![Rat::one(); source.map.columns()],
                covector: vec![value; source.map.rows()],
                masses: None,
            }]
        };
        let deposit = Deposit::new(
            &theta,
            vec![LinearStep {
                locus: LinearLocus::SourcePort(0),
                samples: samples(Rat::zero()),
            }],
            Vec::new(),
            Vec::new(),
        );
        let (zero, reading) = theta
            .local_response_on(&deposit, &theta.held(), &field, &current, None, &law)
            .unwrap();
        assert_eq!(zero.source_law(0).unwrap().map, source.map);
        assert_eq!(reading.families[0].requested_step, Rat::zero());
        for (a, b) in zero
            .source_law(0)
            .unwrap()
            .gram
            .iter()
            .flatten()
            .zip(source.gram.iter().flatten())
        {
            assert_eq!(*a, b + Rat::one());
        }
        let deposit = Deposit::new(
            &theta,
            vec![LinearStep {
                locus: LinearLocus::SourcePort(0),
                samples: samples(Rat::one()),
            }],
            Vec::new(),
            Vec::new(),
        );
        let (moved, reading) = theta
            .local_response_on(&deposit, &theta.held(), &field, &current, None, &law)
            .unwrap();
        assert_ne!(moved.source_law(0).unwrap().map, source.map);
        let normal = &reading.families[0];
        assert!(normal.requested_step.is_positive());
        assert!(
            &normal.requested_step * &normal.requested_step * &normal.quadrance
                <= law.excursion_squared
        );
        assert!(normal.actual_delta.iter().any(|v| !v.is_zero()));
        assert_eq!(reading.commit, theta.commit() + 1);
    }

    #[test]
    fn local_factor_reexpresses_exact_subcell_motion_and_keeps_remaining_carry() {
        let (field, theta, current, law) = setup();
        let shape = &theta.contacts[0].dissipation;
        let q = theta.lattice(Locus::Channel(0)).unwrap().unit();
        let g = &q / rat(100, 1);
        let gradient = ExactRatMatrix::shaped(
            shape.rows(),
            shape.columns(),
            vec![vec![g.clone(); shape.columns()]; shape.rows()],
        )
        .unwrap();
        let deposit = Deposit::new(
            &theta,
            Vec::new(),
            vec![FactorStep {
                gradient: FactorGradient::Dissipation {
                    contact: 0,
                    gradient: gradient.clone(),
                },
                energy: Rat::one(),
                covector: Rat::one(),
            }],
            Vec::new(),
        );
        let (next, reading) = theta
            .local_response_on(&deposit, &theta.held(), &field, &current, None, &law)
            .unwrap();
        assert_ne!(next.contacts[0].dissipation, theta.contacts[0].dissipation);
        assert_eq!(reading.refined.len(), 1);
        let refined = &reading.refined[0];
        assert_eq!(refined.locus, Locus::Channel(0));
        assert_eq!(refined.withheld, None);
        assert!(refined.levels > 0);
        assert!(refined.lattice.unit() / rat(2, 1) < refined.largest);
        assert!(refined.largest <= refined.lattice.unit());
        assert!(reading.vanished.is_empty());
        assert_eq!(
            next.clock(Locus::Channel(0)),
            theta.clock(Locus::Channel(0)) + 1
        );
        let before = theta
            .carries
            .get(&(Locus::Channel(0), Carrier::Factor(2)))
            .cloned()
            .unwrap_or_default();
        let after = next
            .carries
            .get(&(Locus::Channel(0), Carrier::Factor(2)))
            .cloned()
            .unwrap_or_default();
        for i in 0..gradient.entries().len() {
            assert_eq!(
                &reading.families[0].actual_delta[i] + after.at(i),
                &reading.families[0].requested_delta[i] + before.at(i),
            );
        }
        assert!(
            reading.families[0]
                .actual_delta
                .iter()
                .any(|x| !x.is_zero())
        );
        assert!(
            reading
                .released
                .iter()
                .all(|(l, c, ..)| *l != Locus::Channel(0) || *c != Carrier::Factor(2))
        );
    }

    #[test]
    fn actual_issued_tiny_responses_land_carried_d_and_run_a_later_native_comparison() {
        use crate::hnn::port::ExecutionPort;
        use crate::hnn::receiving::ReceivingPhases;
        use crate::hnn::reference::LocalResponseAuditRequest;
        use crate::hnn::tests::support::encoded;
        use crate::hnn::{Handle, Reference};
        let field = crate::hnn::tests::learning::chain();
        let mut declared = crate::hnn::tests::learning::generic(&field, 9);
        // A declared purely dissipative contact makes the control's actual C/K
        // factor pullbacks zero. R and the source maps remain native nonzero laws.
        // No gradient, eta, comparison or adjoint is authored by this fixture.
        for a in 0..field.contacts().len() {
            let n = field.contact(a).width();
            declared = declared
                .with_channel(
                    a,
                    ExactRatMatrix::zero(n, n).unwrap(),
                    ExactRatMatrix::zero(n, n).unwrap(),
                    ExactRatMatrix::identity(n).unwrap(),
                )
                .unwrap();
        }
        let reference = Reference::new(16, 1 << 40);
        let mut learned = reference
            .mount_with(&field, &Current::at_rest(&field), declared.clone())
            .unwrap();
        let mut withheld = reference
            .mount_with(&field, &Current::at_rest(&field), declared.clone())
            .unwrap();
        let source = encoded(&field, &[0, 2, 0]);
        let (moment, _) = reference.ingest(&mut learned, None, &source).unwrap();
        let (foil_moment, _) = reference.ingest(&mut withheld, None, &source).unwrap();
        let phases = ReceivingPhases::declare(
            &field,
            learned.constitution(),
            learned.current(),
            &field.receivers()[0],
        )
        .unwrap();
        let foil_phases = ReceivingPhases::declare(
            &field,
            withheld.constitution(),
            withheld.current(),
            &field.receivers()[0],
        )
        .unwrap();
        let law = LocalResponseLaw::new(rat(1, 1 << 16), Rat::one()).unwrap();
        let target = encoded(&field, &[2, 3]);
        let mut actual_d = 0;
        let mut refined_d = 0;
        for _ in 0..3 {
            let (pending, _) = reference.refine(&mut learned, &moment, &phases).unwrap();
            let (foil_pending, _) = reference
                .refine(&mut withheld, &foil_moment, &foil_phases)
                .unwrap();
            let (staged, comparison) = reference.compare(&mut learned, pending, &target).unwrap();
            let (foil_staged, _) = reference
                .compare(&mut withheld, foil_pending, &target)
                .unwrap();
            let before = learned.constitution().clone();
            assert!(comparison.deposit.produced_on(&before));
            let source_before = learned.moment(&moment).cloned();
            let current_before = learned.current().clone();
            let point_before = learned.carried().cloned();
            let returned = reference
                .respond_locally(
                    &mut learned,
                    staged,
                    &law,
                    LocalResponseAuditRequest::NotRequested,
                )
                .unwrap();
            reference
                .discard(&mut withheld, Handle::Staged(foil_staged))
                .unwrap();
            assert_eq!(learned.moment(&moment).cloned(), source_before);
            assert_eq!(*learned.current(), current_before);
            assert_eq!(learned.carried().cloned(), point_before);
            assert_eq!(learned.constitution().commit(), before.commit() + 1);
            for family in &returned.response.families {
                if let (Locus::Channel(a), Family::Factor(2)) = (family.locus, family.family)
                    && family.applied_step.is_positive()
                {
                    actual_d += 1;
                    let founding_half =
                        declared.lattice(Locus::Channel(a)).unwrap().unit() / rat(2, 1);
                    assert!(
                        family
                            .requested_delta
                            .iter()
                            .all(|x| x.abs() < founding_half)
                    );
                    let old = before
                        .carries
                        .get(&(family.locus, Carrier::Factor(2)))
                        .cloned()
                        .unwrap_or_default();
                    let new = learned
                        .constitution()
                        .carries
                        .get(&(family.locus, Carrier::Factor(2)))
                        .cloned()
                        .unwrap_or_default();
                    for i in 0..family.requested_delta.len() {
                        assert_eq!(
                            &family.actual_delta[i] + new.at(i),
                            &family.requested_delta[i] + old.at(i)
                        );
                    }
                }
            }
            refined_d += returned
                .response
                .refined
                .iter()
                .filter(|r| {
                    r.withheld.is_none() && r.landed.iter().any(|(c, ..)| *c == Carrier::Factor(2))
                })
                .count();
        }
        assert!(
            actual_d >= 3,
            "each NEW issued comparison must reach a real D direction"
        );
        assert!(
            refined_d > 0,
            "at least one actual carried D move must land by the new join"
        );
        assert!(
            learned
                .constitution()
                .contacts
                .iter()
                .zip(&declared.contacts)
                .any(|(new, old)| new.dissipation != old.dissipation)
        );
        let (later, _) = reference.refine(&mut learned, &moment, &phases).unwrap();
        let (foil_later, _) = reference
            .refine(&mut withheld, &foil_moment, &foil_phases)
            .unwrap();
        let later_target = encoded(&field, &[0, 1]);
        let (_, later) = reference
            .compare(&mut learned, later, &later_target)
            .unwrap();
        let (_, foil_later) = reference
            .compare(&mut withheld, foil_later, &later_target)
            .unwrap();
        // This is the complete ordinary material response, including genuine tree/population
        // evidence. It does not attribute the later whole read solely to D or assert class gain.
        assert_ne!(later.forward, foil_later.forward);
    }

    #[test]
    fn local_refinement_past_the_actual_budget_keeps_coarse_carry_and_zero_applied_work() {
        let (field, mut theta, current, law) = setup();
        let shape = &theta.contacts[0].dissipation;
        let q = theta.lattice(Locus::Channel(0)).unwrap().unit();
        let gradient = ExactRatMatrix::identity(shape.rows())
            .unwrap()
            .scaled(&(&q / rat(100, 1)));
        let deposit = |theta: &Constitution| {
            Deposit::new(
                theta,
                Vec::new(),
                vec![FactorStep {
                    gradient: FactorGradient::Dissipation {
                        contact: 0,
                        gradient: gradient.clone(),
                    },
                    energy: Rat::one(),
                    covector: Rat::one(),
                }],
                Vec::new(),
            )
        };
        let (fine, read) = theta
            .local_response_on(
                &deposit(&theta),
                &theta.held(),
                &field,
                &current,
                None,
                &law,
            )
            .unwrap();
        assert_eq!(read.refined[0].withheld, None);
        // Reconstruct the known null coarse endpoint only to declare the resource
        // boundary. No such reconstruction is used by the numerical publication law.
        // All normalization increments here are exact integer lattice values.
        let mut coarse = fine.clone();
        coarse.contacts[0].dissipation = theta.contacts[0].dissipation.clone();
        coarse
            .lattices
            .insert(Locus::Channel(0), theta.lattice(Locus::Channel(0)).unwrap());
        let mut rest = Carry::default();
        for (i, delta) in read.families[0].requested_delta.iter().enumerate() {
            if !delta.is_zero() {
                rest.0.insert(i, delta.clone());
            }
        }
        coarse
            .carries
            .insert((Locus::Channel(0), Carrier::Factor(2)), rest.clone());
        let budget = coarse.bits_within(&theta.held());
        assert!(budget < fine.bits_within(&theta.held()));
        assert!(budget >= theta.bits_within(&theta.held()));
        theta.budget = budget;
        coarse.budget = budget;
        let (next, reading) = theta
            .local_response_on(
                &deposit(&theta),
                &theta.held(),
                &field,
                &current,
                None,
                &law,
            )
            .unwrap();
        assert_eq!(
            reading.refined[0].withheld,
            Some(RefinementWithheld::Budget)
        );
        assert!(reading.refined[0].landed.is_empty());
        assert_eq!(reading.refinement_work[0].applied, Rat::zero());
        assert!(matches!(
            reading.refinement_work[0].disposition,
            LocalResponseDisposition::Reflected { .. }
        ));
        assert_eq!(next, coarse);
        assert_eq!(
            next.carries.get(&(Locus::Channel(0), Carrier::Factor(2))),
            Some(&rest)
        );
        assert_eq!(
            reading.vanished,
            vec![(Locus::Channel(0), Family::Factor(2))]
        );
    }

    #[test]
    fn local_refinement_withholds_positive_work_and_keeps_the_null_move_carried() {
        let (field, theta, current, law) = setup();
        let n = field.contact(0).width();
        let identity = ExactRatMatrix::identity(n).unwrap();
        let theta = theta
            .with_channel(0, identity.clone(), identity.clone(), identity.clone())
            .unwrap();
        let q = theta.lattice(Locus::Channel(0)).unwrap().unit();
        let gradient = identity.scaled(&(&q / rat(100, 1)));
        let carry = held(&field, &theta, vec![Rat::one(); n], vec![Rat::zero(); n]);
        let deposit = Deposit::new(
            &theta,
            Vec::new(),
            vec![FactorStep {
                gradient: FactorGradient::Stiffness {
                    contact: 0,
                    gradient,
                },
                energy: Rat::one(),
                covector: Rat::one(),
            }],
            Vec::new(),
        );
        let (next, reading) = theta
            .local_response_on(
                &deposit,
                &theta.held(),
                &field,
                &current,
                Some(&carry),
                &law,
            )
            .unwrap();
        assert_eq!(next.contacts[0].stiffness, theta.contacts[0].stiffness);
        assert_eq!(reading.refined.len(), 1);
        assert_eq!(
            reading.refined[0].withheld,
            Some(RefinementWithheld::MaterialWork)
        );
        assert!(reading.refined[0].landed.is_empty());
        assert!(reading.refinement_work[0].stiffness.is_positive());
        assert_eq!(reading.refinement_work[0].applied, Rat::zero());
        assert_eq!(
            reading.vanished,
            vec![(Locus::Channel(0), Family::Factor(1))]
        );
        assert!(reading.families[0].applied_step.is_positive());
        let rest = next
            .carries
            .get(&(Locus::Channel(0), Carrier::Factor(1)))
            .unwrap();
        for (i, requested) in reading.families[0].requested_delta.iter().enumerate() {
            assert_eq!(rest.at(i), *requested);
        }
        assert_eq!(
            next.lattice(Locus::Channel(0)).unwrap(),
            theta.lattice(Locus::Channel(0)).unwrap()
        );
    }

    #[test]
    fn local_refinement_of_d_checks_the_old_k_carry_at_the_same_held_point() {
        let (field, theta, current, law) = setup();
        let n = field.contact(0).width();
        let identity = ExactRatMatrix::identity(n).unwrap();
        let mut theta = theta
            .with_channel(0, identity.clone(), identity.clone(), identity.clone())
            .unwrap();
        let q = theta.lattice(Locus::Channel(0)).unwrap().unit();
        theta
            .carries
            .entry((Locus::Channel(0), Carrier::Factor(1)))
            .or_default()
            .0
            .insert(0, &q / rat(7, 1));
        let old_k_carry = theta
            .carries
            .get(&(Locus::Channel(0), Carrier::Factor(1)))
            .unwrap()
            .clone();
        let carry = held(&field, &theta, vec![Rat::one(); n], vec![Rat::zero(); n]);
        let gradient = identity.scaled(&(&q / rat(100, 1)));
        let deposit = Deposit::new(
            &theta,
            Vec::new(),
            vec![FactorStep {
                gradient: FactorGradient::Dissipation {
                    contact: 0,
                    gradient,
                },
                energy: Rat::one(),
                covector: Rat::one(),
            }],
            Vec::new(),
        );
        let (next, reading) = theta
            .local_response_on(
                &deposit,
                &theta.held(),
                &field,
                &current,
                Some(&carry),
                &law,
            )
            .unwrap();
        assert_eq!(reading.refined[0].families, vec![Family::Factor(2)]);
        assert_eq!(
            reading.refined[0].withheld,
            Some(RefinementWithheld::MaterialWork)
        );
        assert!(reading.refinement_work[0].stiffness.is_positive());
        assert_eq!(next.contacts[0].stiffness, theta.contacts[0].stiffness);
        assert_eq!(next.contacts[0].dissipation, theta.contacts[0].dissipation);
        assert_eq!(
            next.carries.get(&(Locus::Channel(0), Carrier::Factor(1))),
            Some(&old_k_carry)
        );
        let rest = next
            .carries
            .get(&(Locus::Channel(0), Carrier::Factor(2)))
            .unwrap();
        for (i, requested) in reading.families[0].requested_delta.iter().enumerate() {
            assert_eq!(rest.at(i), *requested);
        }
    }

    #[test]
    fn local_exact_canceling_carry_does_not_refine_or_invent_material_movement() {
        let (field, mut theta, current, law) = setup();
        let shape = &theta.contacts[0].dissipation;
        let mut entries = vec![Rat::zero(); shape.rows() * shape.columns()];
        entries[0] = theta.lattice(Locus::Channel(0)).unwrap().unit() / rat(100, 1);
        let gradient = flat_matrix(shape.rows(), shape.columns(), entries.clone()).unwrap();
        let scale = theta.contacts[0].scales[2].clone();
        let q = squared(&entries) / &scale;
        let request = law.rate(&q, true).unwrap() * &entries[0] / &scale;
        theta
            .carries
            .entry((Locus::Channel(0), Carrier::Factor(2)))
            .or_default()
            .0
            .insert(0, -&request);
        let deposit = Deposit::new(
            &theta,
            Vec::new(),
            vec![FactorStep {
                gradient: FactorGradient::Dissipation {
                    contact: 0,
                    gradient,
                },
                energy: Rat::zero(),
                covector: Rat::one(),
            }],
            Vec::new(),
        );
        let (next, reading) = theta
            .local_response_on(&deposit, &theta.held(), &field, &current, None, &law)
            .unwrap();
        assert_eq!(reading.families[0].requested_delta[0], request);
        assert_eq!(next.contacts[0].dissipation, theta.contacts[0].dissipation);
        assert!(reading.refined.is_empty());
        assert!(
            next.carries
                .get(&(Locus::Channel(0), Carrier::Factor(2)))
                .is_none_or(|c| c.0.is_empty())
        );
        assert_eq!(
            reading.vanished,
            vec![(Locus::Channel(0), Family::Factor(2))]
        );
        assert!(reading.families[0].actual_delta.iter().all(Zero::is_zero));
    }

    #[test]
    fn repeated_subcell_responses_keep_full_accounting_and_change_the_next_native_motion() {
        use crate::hnn::moment::SourceMoment;
        use crate::hnn::word::{Absorption, Word, WordOpening};
        let (field, theta, current, law) = setup();
        let n = field.contact(0).width();
        let identity = ExactRatMatrix::identity(n).unwrap();
        let initial = theta
            .with_channel(0, identity.clone(), identity.clone(), identity.clone())
            .unwrap();
        let q = initial.lattice(Locus::Channel(0)).unwrap().unit();
        let gradient = identity.scaled(&(&q / rat(100, 1)));
        let carry = held(&field, &initial, vec![Rat::zero(); n], vec![Rat::one(); n]);
        let original_carry = carry.clone();
        let mut material = initial.clone();
        let mut requested = vec![Rat::zero(); n * n];
        for _ in 0..8 {
            let deposit = Deposit::new(
                &material,
                Vec::new(),
                vec![FactorStep {
                    gradient: FactorGradient::Dissipation {
                        contact: 0,
                        gradient: gradient.clone(),
                    },
                    energy: Rat::one(),
                    covector: Rat::one(),
                }],
                Vec::new(),
            );
            let (next, reading) = material
                .local_response_on(
                    &deposit,
                    &material.held(),
                    &field,
                    &current,
                    Some(&carry),
                    &law,
                )
                .unwrap();
            assert!(reading.families[0].applied_step.is_positive());
            assert!(reading.vanished.is_empty());
            assert!(reading.refined.iter().all(|r| r.withheld.is_none()));
            assert_eq!(
                next.clock(Locus::Channel(0)),
                material.clock(Locus::Channel(0)) + 1
            );
            for (i, delta) in reading.families[0].requested_delta.iter().enumerate() {
                requested[i] += delta;
            }
            let rest = next
                .carries
                .get(&(Locus::Channel(0), Carrier::Factor(2)))
                .cloned()
                .unwrap_or_default();
            for i in 0..requested.len() {
                assert_eq!(
                    &next.contacts[0].dissipation.entries()[i]
                        - &initial.contacts[0].dissipation.entries()[i]
                        + rest.at(i),
                    requested[i],
                );
            }
            assert!(
                reading
                    .released
                    .iter()
                    .all(|(l, c, ..)| *l != Locus::Channel(0) || *c != Carrier::Factor(2))
            );
            material = next;
        }
        assert_eq!(carry, original_carry);
        assert_eq!(material.contacts[0].storage, initial.contacts[0].storage);
        assert_eq!(
            material.contacts[0].stiffness,
            initial.contacts[0].stiffness
        );
        assert_ne!(
            material.contacts[0].dissipation,
            initial.contacts[0].dissipation
        );
        let source = SourceMoment::open(&field, &current);
        let opening = WordOpening::Received {
            carry,
            absorption: Absorption::Nothing,
        };
        let (mut later, later_receipt) =
            Word::open_exact_received(&field, &material, &current, &source, &opening).unwrap();
        let (mut withheld, withheld_receipt) =
            Word::open_exact_received(&field, &initial, &current, &source, &opening).unwrap();
        assert!(later_receipt.closes() && withheld_receipt.closes());
        assert_eq!(later.change().unwrap(), withheld.change().unwrap());
        later.run(1).unwrap();
        withheld.run(1).unwrap();
        assert_eq!(later.opened_at(), withheld.opened_at());
        assert_eq!(
            later.reception_end().unwrap().ticks,
            withheld.reception_end().unwrap().ticks
        );
        // The actual tick consumes the changed D. Its raw rounded representatives can
        // coincide; compare the complete exact native split future, not only a representative.
        assert!(
            later.change().unwrap() != withheld.change().unwrap()
                || later.wave_remainders().collect::<Vec<_>>()
                    != withheld.wave_remainders().collect::<Vec<_>>()
        );
    }

    #[test]
    fn local_positive_work_reflects_material_and_original_carry_but_keeps_statistics() {
        let (field, theta, current, law) = setup();
        let n = field.contact(0).width();
        let identity = ExactRatMatrix::identity(n).unwrap();
        let mut theta = theta
            .with_channel(0, identity.clone(), identity.clone(), identity.clone())
            .unwrap();
        let q = theta.lattice(Locus::Channel(0)).unwrap().unit();
        theta
            .carries
            .entry((Locus::Channel(0), Carrier::Factor(1)))
            .or_default()
            .0
            .insert(0, &q / rat(7, 1));
        let carry = held(&field, &theta, vec![Rat::one(); n], vec![Rat::zero(); n]);
        let deposit = Deposit::new(
            &theta,
            Vec::new(),
            vec![FactorStep {
                gradient: FactorGradient::Stiffness {
                    contact: 0,
                    gradient: identity,
                },
                energy: Rat::one(),
                covector: Rat::one(),
            }],
            Vec::new(),
        );
        let (next, reading) = theta
            .local_response_on(
                &deposit,
                &theta.held(),
                &field,
                &current,
                Some(&carry),
                &law,
            )
            .unwrap();
        assert_eq!(next.contacts[0].stiffness, theta.contacts[0].stiffness);
        assert_eq!(
            next.carries.get(&(Locus::Channel(0), Carrier::Factor(1))),
            theta.carries.get(&(Locus::Channel(0), Carrier::Factor(1)))
        );
        assert_eq!(
            next.contacts[0].scales[1],
            &theta.contacts[0].scales[1] + Rat::one()
        );
        assert!(reading.material_work[0].stiffness.is_positive());
        assert_eq!(reading.material_work[0].applied, Rat::zero());
        assert!(matches!(
            reading.families[0].disposition,
            LocalResponseDisposition::Reflected { .. }
        ));
        assert_eq!(reading.families[0].applied_step, Rat::zero());
    }

    #[test]
    fn local_singular_storage_checks_actual_work_instead_of_assuming_small_steps_are_safe() {
        let (field, theta, current, law) = setup();
        let n = field.contact(0).width();
        assert!(n >= 2);
        let mut rows = vec![vec![Rat::zero(); n]; n];
        rows[0][0] = Rat::one();
        let capacity = rows_matrix(&rows);
        let zero = ExactRatMatrix::zero(n, n).unwrap();
        let theta = theta.with_channel(0, capacity, zero.clone(), zero).unwrap();
        let mut w = vec![Rat::zero(); n];
        w[0] = Rat::one();
        let carry = held(&field, &theta, vec![Rat::zero(); n], w);
        let mut rows = vec![vec![Rat::zero(); n]; n];
        rows[1][0] = rat(8, 1);
        rows[1][1] = rat(8, 1);
        let gradient = rows_matrix(&rows);
        let deposit = Deposit::new(
            &theta,
            Vec::new(),
            vec![FactorStep {
                gradient: FactorGradient::Storage {
                    contact: 0,
                    gradient,
                },
                energy: Rat::one(),
                covector: Rat::one(),
            }],
            Vec::new(),
        );
        let (next, reading) = theta
            .local_response_on(
                &deposit,
                &theta.held(),
                &field,
                &current,
                Some(&carry),
                &law,
            )
            .unwrap();
        assert_eq!(reading.material_work[0].capacitive, Some(rat(1, 2)));
        assert_eq!(next.contacts[0].storage, theta.contacts[0].storage);
        assert!(matches!(
            reading.material_work[0].disposition,
            LocalResponseDisposition::Reflected { .. }
        ));
    }

    #[test]
    fn local_malformed_and_budget_refusals_publish_no_candidate_or_carry() {
        let (field, mut theta, current, law) = setup();
        let bad = Deposit::new(
            &theta,
            Vec::new(),
            vec![FactorStep {
                gradient: FactorGradient::Storage {
                    contact: 0,
                    gradient: ExactRatMatrix::zero(1, 1).unwrap(),
                },
                energy: Rat::one(),
                covector: Rat::one(),
            }],
            Vec::new(),
        );
        let before = theta.clone();
        assert!(
            theta
                .local_response_on(&bad, &theta.held(), &field, &current, None, &law)
                .is_err()
        );
        assert_eq!(theta, before);
        theta.budget = theta.exact_bits();
        let shape = &theta.contacts[0].dissipation;
        let deposit = Deposit::new(
            &theta,
            Vec::new(),
            vec![FactorStep {
                gradient: FactorGradient::Dissipation {
                    contact: 0,
                    gradient: ExactRatMatrix::zero(shape.rows(), shape.columns()).unwrap(),
                },
                energy: Rat::from_integer(BigInt::one() << 512usize),
                covector: Rat::zero(),
            }],
            Vec::new(),
        );
        let before = theta.clone();
        assert!(matches!(
            theta.local_response_on(&deposit, &theta.held(), &field, &current, None, &law),
            Err(HnnError::ConstitutionBudget { .. })
        ));
        assert_eq!(theta, before);
    }

    #[test]
    fn local_response_consumes_tree_and_population_evidence_in_the_same_successor() {
        let (field, theta, current, law) = setup();
        let deposit = Deposit::new(&theta, Vec::new(), Vec::new(), Vec::new())
            .with_landmarks(vec![LandmarkStep {
                ring: 2,
                address: vec![
                    Letter::Boundary;
                    theta.rings[2].tree.as_ref().unwrap().declaration().depth
                ],
                class: 0,
            }])
            .with_receiving(vec![ReceivingStep {
                ring: 2,
                // These are probability faces, not code lengths.
                tree: rat(1, 2),
                combined: ExactInterval::point(rat(3, 4)),
            }]);
        let (next, reading) = theta
            .local_response_on(&deposit, &theta.held(), &field, &current, None, &law)
            .unwrap();
        assert_ne!(next.rings[2].tree, theta.rings[2].tree);
        assert_ne!(next.rings[2].population, theta.rings[2].population);
        assert_eq!((reading.landmarks, reading.receiving), (1, 1));
        assert_eq!(reading.commit, theta.commit() + 1);
        assert!(reading.families.is_empty());
    }

    #[test]
    fn local_response_crosses_deferred_nonzero_momentum_before_the_next_material_and_word() {
        use crate::hnn::moment::SourceMoment;
        use crate::hnn::word::{Absorption, PowerForm, Word, WordOpening};
        let (field, theta, current, _) = setup();
        let n = field.contact(0).width();
        let identity = ExactRatMatrix::identity(n).unwrap();
        let theta = theta
            .with_channel(
                0,
                identity.clone(),
                ExactRatMatrix::zero(n, n).unwrap(),
                identity,
            )
            .unwrap();
        assert_eq!(theta.contacts[0].scales[0], Rat::one());
        let mut w = vec![Rat::zero(); n];
        w[0] = Rat::one();
        let carry = held(&field, &theta, vec![Rat::zero(); n], w);
        let before = carry.clone();
        let mut rows = vec![vec![Rat::zero(); n]; n];
        rows[0][0] = rat(2, 1);
        let gradient = rows_matrix(&rows);
        let law = LocalResponseLaw::new(rat(2, 1), rat(2, 1)).unwrap();
        let deposit = |material: &Constitution| {
            Deposit::new(
                material,
                Vec::new(),
                vec![FactorStep {
                    gradient: FactorGradient::Storage {
                        contact: 0,
                        gradient: gradient.clone(),
                    },
                    energy: Rat::one(),
                    covector: Rat::one(),
                }],
                Vec::new(),
            )
        };
        let (first, read) = theta
            .local_response_on(
                &deposit(&theta),
                &theta.held(),
                &field,
                &current,
                Some(&carry),
                &law,
            )
            .unwrap();
        assert_eq!(
            gram(&first.contacts[0].storage).unwrap().get(0, 0).unwrap(),
            &rat(4, 1)
        );
        assert!(read.material_work[0].applied.is_negative());
        let point = PowerForm::read(&field, &first, &current)
            .unwrap()
            .opening(&field, &carry)
            .unwrap();
        assert_eq!(point.states[0][1][0], rat(1, 4));
        assert_eq!(carry, before);
        // A second response consumes this current canonical point, while the Resident
        // still keeps its original deferred carry at w=1,p=1,C_producing=1.
        let (second, read) = first
            .local_response_on(
                &deposit(&first),
                &first.held(),
                &field,
                &current,
                Some(&carry),
                &law,
            )
            .unwrap();
        assert_ne!(second.contacts[0].storage, first.contacts[0].storage);
        assert!(read.material_work[0].applied.is_negative());
        let expected = PowerForm::read(&field, &second, &current)
            .unwrap()
            .opening(&field, &carry)
            .unwrap();
        let source = SourceMoment::open(&field, &current);
        let (mut word, receipt) = Word::open_exact_received(
            &field,
            &second,
            &current,
            &source,
            &WordOpening::Received {
                carry: carry.clone(),
                absorption: Absorption::Nothing,
            },
        )
        .unwrap();
        assert!(receipt.closes());
        let opened = word.change().unwrap();
        assert_eq!(opened.states, expected.states);
        for (a, state) in opened.states.iter().enumerate() {
            assert_eq!(
                gram(&second.contacts[a].storage)
                    .unwrap()
                    .apply(&state[1])
                    .unwrap(),
                carry.momenta[a]
            );
        }
        word.run(1).unwrap();
        assert_eq!(word.opened_at(), carry.ticks);
        assert_eq!(word.reception_end().unwrap().ticks, carry.ticks + 1);
        assert_eq!(carry, before);
    }

    fn confidence_fixture() -> (
        Field,
        Constitution,
        Current,
        LocalResponseLaw,
        Deposit,
        LocalConsolidationInput,
    ) {
        use crate::geometry::RatVec3;
        use crate::geometry::screw::ScrewGenerator;
        use crate::hnn::field::FieldDeclaration;
        // A declared four-ring circuit with two receiving roles. This control
        // tests the numerical join, not a minted interval/publication witness.
        let mut declaration = FieldDeclaration::campaign_one(1 << 16);
        declaration.alphabet = 2;
        for ring in &mut declaration.rings {
            ring.period = 2;
            ring.initial = 0;
            ring.lock = vec![0];
            ring.reflector = vec![0, 1];
            ring.screw = ScrewGenerator::new(RatVec3::from_i64(0, 0, 1), RatVec3::zero());
            ring.placements = vec![RatVec3::from_i64(1, 0, 0), RatVec3::from_i64(-1, 0, 0)];
        }
        for contact in &mut declaration.contacts {
            contact.channel = vec![(0, 0)];
            contact.exponent = Rat::zero();
        }
        declaration.receivers[0].depth = 1;
        declaration.receivers[0].receiving_prior = 0;
        let mut receiver = declaration.receivers[0].clone();
        receiver.ring = 3;
        declaration.receivers.push(receiver);
        let field = Field::declare(declaration.by_lattice_rule()).unwrap();
        let mut theta = Constitution::initial(&field, u64::MAX).unwrap();
        let width = field.contact(2).width();
        theta = theta
            .with_channel(
                2,
                ExactRatMatrix::zero(width, width).unwrap(),
                ExactRatMatrix::zero(width, width).unwrap(),
                ExactRatMatrix::identity(width).unwrap(),
            )
            .unwrap();
        let rule = theta.chart_rule(Locus::ReceivingMap(2)).unwrap();
        let donor = theta.rings[2].receiving.as_mut().unwrap();
        donor.gram[0][0] = rat(5, 1);
        donor.chart = donor.chart.reduced(&donor.gram, &rule).unwrap().0;
        let sink = theta.rings[3].receiving.as_ref().unwrap();
        let mut feature = vec![Rat::zero(); sink.map.columns()];
        feature[0] = Rat::one();
        let deposit = Deposit::new(
            &theta,
            vec![LinearStep {
                locus: LinearLocus::Receiving(3),
                samples: vec![Sample {
                    weight: Rat::one(),
                    feature,
                    covector: vec![Rat::zero(); sink.map.rows()],
                    masses: Some(vec![rat(1, 2); 2]),
                }],
            }],
            Vec::new(),
            Vec::new(),
        );
        let effort = consolidation::AttainedEffort {
            original_alignment: Rat::one(),
            applied_rate: Rat::one(),
            odometer_defect: Rat::zero(),
        };
        let input = LocalConsolidationInput {
            rings: [2, 3],
            loci: [LinearLocus::Receiving(2), LinearLocus::Receiving(3)],
            prior_scales: [0, 0],
            effort: [Some(effort.clone()), Some(effort)],
            contact: Some(consolidation::AttainedContact {
                contact: 2,
                source_ring: 2,
                sink_ring: 3,
                outgoing_energy: [rat(4, 1), rat(4, 1)],
                source_work: rat(3, 1),
                sink_work: rat(2, 1),
                heat: Rat::one(),
                solve_defect: Rat::zero(),
                split_defect: Rat::zero(),
                interval: Default::default(),
            }.accounted_nonstoring()),
        };
        let current = Current::at_rest(&field);
        let law = LocalResponseLaw::new(Rat::one(), Rat::one()).unwrap();
        (field, theta, current, law, deposit, input)
    }

    #[test]
    fn confidence_pair_changes_both_clocks_once_before_one_genuine_observation() {
        let (field, theta, current, law, deposit, input) = confidence_fixture();
        let (next, reading) = theta
            .local_response_on_with_consolidation(
                &deposit,
                &theta.held(),
                &field,
                &current,
                None,
                &law,
                Some(&input),
            )
            .unwrap();
        let Some(LocalConsolidationReading::Prepared(policy)) = &reading.consolidation else {
            panic!("expected prepared confidence: {:?}", reading.consolidation);
        };
        assert_eq!(
            policy.confidence_before.iter().cloned().sum::<Rat>(),
            policy.confidence_after.iter().cloned().sum()
        );
        for ring in [2, 3] {
            let locus = Locus::ReceivingMap(ring);
            assert_eq!(next.clock(locus), theta.clock(locus) + 1);
            assert_eq!(
                next.rings[ring].receiving.as_ref().unwrap().map,
                theta.rings[ring].receiving.as_ref().unwrap().map
            );
        }
        assert_ne!(
            next.rings[2].receiving.as_ref().unwrap().gram,
            theta.rings[2].receiving.as_ref().unwrap().gram
        );
        assert_ne!(
            next.rings[3].receiving.as_ref().unwrap().phase,
            theta.rings[3].receiving.as_ref().unwrap().phase
        );
        assert_eq!(reading.families.len(), 1); // donor received no fabricated sample
        assert_eq!(reading.commit, theta.commit() + 1);
    }

    #[test]
    fn held_confidence_keeps_ordinary_learning_and_does_not_move_donor_clock() {
        let (field, theta, current, law, deposit, mut input) = confidence_fixture();
        input.contact = None;
        let (next, reading) = theta
            .local_response_on_with_consolidation(
                &deposit,
                &theta.held(),
                &field,
                &current,
                None,
                &law,
                Some(&input),
            )
            .unwrap();
        assert!(matches!(
            reading.consolidation,
            Some(LocalConsolidationReading::Held {
                reason: consolidation::ConsolidationHold::MissingContact,
                ..
            })
        ));
        assert_eq!(next.rings[2].receiving, theta.rings[2].receiving);
        assert_eq!(
            next.clock(Locus::ReceivingMap(2)),
            theta.clock(Locus::ReceivingMap(2))
        );
        assert_eq!(
            next.clock(Locus::ReceivingMap(3)),
            theta.clock(Locus::ReceivingMap(3)) + 1
        );
        assert_eq!(
            next.rings[3].receiving.as_ref().unwrap().gram[0][0],
            rat(2, 1)
        );
    }

    #[test]
    fn original_receiving_alignment_is_not_quadrance_or_odometer_corrected_face() {
        let (field, theta, current, law, _, _) = confidence_fixture();
        let receiver = theta.rings[3].receiving.as_ref().unwrap();
        let mut feature = vec![Rat::zero(); receiver.map.columns()];
        feature[0] = Rat::one();
        let sample = Sample {
            weight: Rat::one(),
            feature,
            covector: vec![rat(1, 2), Rat::zero(), rat(-1, 2), Rat::zero()],
            masses: Some(vec![rat(1, 2); 2]),
        };
        let deposit = Deposit::new(
            &theta,
            vec![LinearStep {
                locus: LinearLocus::Receiving(3),
                samples: vec![sample.clone()],
            }],
            Vec::new(),
            Vec::new(),
        );
        let (_, reading) = theta
            .local_response_on(&deposit, &theta.held(), &field, &current, None, &law)
            .unwrap();
        let family = &reading.families[0];
        assert!(family.requested_step.is_positive());
        let columns = receiver.map.columns();
        let unit = family
            .requested_delta
            .iter()
            .map(|v| v / &family.requested_step)
            .collect::<Vec<_>>();
        let paired: Rat = unit
            .chunks(columns)
            .zip(&sample.covector)
            .map(|(row, g)| g * dot(row, &sample.feature))
            .sum();
        assert_eq!(family.original_alignment, paired);
        assert_ne!(family.original_alignment, family.quadrance);
        let defect = odometer_alignment_defect(
            &[sample],
            &unit.chunks(columns).map(|r| r.to_vec()).collect::<Vec<_>>(),
        )
        .unwrap();
        assert!(defect.is_positive());
        assert_eq!(family.odometer_defect, Some(defect));
    }
}
