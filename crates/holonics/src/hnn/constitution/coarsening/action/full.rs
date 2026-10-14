//! Full original-comparison deposition with a receiver-relative Map endpoint.
//! Non-R families retain the ordinary native prepared-face selector scope. Their
//! SAME gain/curvature/joint loop reads the freshly realized R endpoint; this is
//! not a feedback-codec derivative or a new all-family finite-ray theorem.

use super::*;
use crate::hnn::reference::{ArrivedRatio, ArrivedReading};
use std::sync::{Arc, Mutex};

const PREVIEW_CAP: &str =
    "the full precision family exceeds its fixed endpoint/certificate work partition";
const WORK_CAP: &str =
    "the full precision family exceeds its declared complete product-work partition";
const BITS_CAP: &str =
    "the full precision family exceeds its declared simultaneous owner/scratch workspace";

fn locked<T>(lock: &Mutex<T>) -> Result<std::sync::MutexGuard<'_, T>, HnnError> {
    lock.lock().map_err(|_| HnnError::Realization {
        what: "the detached full precision accounting owner",
    })
}
fn count(a: usize, b: usize) -> Result<usize, HnnError> {
    a.checked_add(b).ok_or(HnnError::CountOverflow)
}
fn times(a: usize, b: usize) -> Result<usize, HnnError> {
    a.checked_mul(b).ok_or(HnnError::CountOverflow)
}
fn byte_bits(n: usize) -> Result<u64, HnnError> {
    u64::try_from(n)
        .ok()
        .and_then(|n| n.checked_mul(8))
        .ok_or(HnnError::CountOverflow)
}

struct FullWork {
    reading: ReceivingPrecisionActionReading,
    budget: ReceivingPrecisionScanBudget,
    max_previews: usize,
    retained_bits: u64,
    observer: Option<ReceivingPrecisionProgressObserver>,
    cell: Option<ReceivingPrecisionCell>,
    prior_moving: bool,
    passes: usize,
}
impl FullWork {
    fn pulse(&self, stage: &'static str, locus: Option<Locus>, family: Option<Family>, exponent: Option<i64>) {
        if let Some(observer) = &self.observer {
            observer(&ReceivingPrecisionProgress {
                stage, cell: self.cell, prior_moving: self.prior_moving,
                previews: self.reading.previews, certificate_passes: self.passes,
                row_products: self.reading.row_products,
                workspace_bits: self.reading.workspace_bits,
                locus, family, step_exponent: exponent,
                numerator_bits: None, denominator_bits: None,
            });
        }
    }
    fn charge(
        &mut self,
        name: &'static str,
        products: usize,
        scratch: u64,
    ) -> Result<(), HnnError> {
        self.reading.row_products = count(self.reading.row_products, products)?;
        self.reading.work_series.push((name, products));
        let simultaneous = self
            .reading
            .setup_bits
            .checked_add(self.retained_bits)
            .and_then(|b| b.checked_add(scratch))
            .ok_or(HnnError::CountOverflow)?;
        self.reading.workspace_bits = self.reading.workspace_bits.max(simultaneous);
        self.pulse(name, None, None, None);
        if self.reading.row_products > self.budget.row_products {
            return refuse(WORK_CAP);
        }
        if simultaneous > self.budget.bits {
            return refuse(BITS_CAP);
        }
        Ok(())
    }
    fn retain(&mut self, bits: u64) -> Result<(), HnnError> {
        add(&mut self.retained_bits, bits)?;
        self.charge("simultaneously retained complete detached successors", 0, 0)
    }
}

#[derive(Clone)]
struct MapTrace {
    eta: Rat,
    native: ExactRatMatrix,
    selected: ExactRatMatrix,
    carry: ExactRatMatrix,
    precision_delta: ExactRatMatrix,
    normal_product: ExactRatMatrix,
    wide: u64,
}

/// Private numerical hook. Only the full issued-comparison former constructs it.
/// It owns no Issuance, cut or publication authority and changes only the declared
/// Map representation AFTER each complete native prox/phase/prior successor.
pub(in crate::hnn::constitution) struct FullPrecisionEndpoint {
    ring: usize,
    cell: ReceivingPrecisionCell,
    grain: u64,
    native_mesh: Lattice,
    work: Arc<Mutex<FullWork>>,
    trace: Mutex<Option<MapTrace>>,
}
impl FullPrecisionEndpoint {
    pub(in crate::hnn::constitution) fn value_progress<'a>(&self, stage: &'static str, values: impl IntoIterator<Item = &'a Rat>) -> Result<(), HnnError> {
        let work = locked(&self.work)?;
        if let Some(observer) = &work.observer {
            let (mut numerator_bits, mut denominator_bits) = (0, 0);
            for value in values {
                numerator_bits = numerator_bits.max(value.numer().bits());
                denominator_bits = denominator_bits.max(value.denom().bits());
            }
            observer(&ReceivingPrecisionProgress {
                stage, cell: work.cell, prior_moving: work.prior_moving,
                previews: work.reading.previews, certificate_passes: work.passes,
                row_products: work.reading.row_products,
                workspace_bits: work.reading.workspace_bits,
                locus: None, family: None, step_exponent: None,
                numerator_bits: Some(numerator_bits), denominator_bits: Some(denominator_bits),
            });
        }
        Ok(())
    }
    pub(in crate::hnn::constitution) fn pulse(&self, stage: &'static str) -> Result<(), HnnError> {
        locked(&self.work)?.pulse(stage, None, None, None);
        Ok(())
    }
    pub(in crate::hnn::constitution) fn step_progress(&self, stage: &'static str, locus: Locus, family: Family, exponent: i64) -> Result<(), HnnError> {
        locked(&self.work)?.pulse(stage, Some(locus), Some(family), Some(exponent));
        Ok(())
    }
    pub(in crate::hnn::constitution) fn ring(&self) -> usize {
        self.ring
    }
    pub(in crate::hnn::constitution) fn admit_original(
        &self,
        theta: &Constitution,
        deposit: &Deposit,
        loaded: Option<&crate::hnn::word::finite_gain::FiniteContactSpans>,
        mode: DepositMode<'_>,
    ) -> Result<(), HnnError> {
        // A forgetting retry needs a new complete price and original-producer ray.
        // The first full scope refuses that unsupported changed base atomically.
        if theta != deposit.producer_material()
            || loaded.is_some()
            || !matches!(mode, DepositMode::Certified)
            || deposit.contact_candidate_scope().is_some()
            || !deposit.joint_uncertainties().is_empty()
            || deposit.linear().iter().any(|s| {
                matches!(s.locus, LinearLocus::Receiving(r)
                if r != self.ring && theta.receiving_law(r).is_some_and(|l| l.map_codec.is_some()))
            })
        {
            return refuse(
                "a full precision candidate uses the original exact unrecorded native producer and its one receiving decoder",
            );
        }
        Ok(())
    }
    pub(in crate::hnn::constitution) fn prepared(
        &self,
        theta: &Constitution,
        deposit: &Deposit,
        ready: &[Prepared],
    ) -> Result<(), HnnError> {
        let mut payload = theta
            .exact_bits()
            .checked_mul(3)
            .and_then(|b| b.checked_add(deposit.bits()))
            .ok_or(HnnError::CountOverflow)?;
        let mut products = 0usize;
        for region in ready {
            if let Some((_, _, Some(p))) = &region.linear {
                add(&mut payload, p.law.carrier_bits().total())?;
                add(
                    &mut payload,
                    p.unit.stored_bits().ok_or(HnnError::CountOverflow)?,
                )?;
                for x in [
                    &p.source_pair_unit,
                    &p.alignment,
                    &p.moves,
                    &p.covector,
                    &p.shares,
                    &p.unit_norms.0,
                    &p.unit_norms.1,
                    &p.target,
                ] {
                    add(&mut payload, bits(x))?;
                }
                let n = p.law.gram.len();
                // The native chart's actual refinement count: two dense products,
                // certificate and possible narrow-to-wide retry (same six-product
                // bound used by the original receiving precision owner).
                let dense = times(times(n, n)?, n)?;
                let refinements = usize::try_from(p.refinement.refinements)
                    .map_err(|_| HnnError::CountOverflow)?;
                products = count(products, times(times(6, dense)?, count(refinements, 1)?)?)?;
            }
            for p in &region.factors {
                for x in [&p.scale, &p.alignment, &p.covector, &p.energy] {
                    add(&mut payload, bits(x))?;
                }
                let values: Vec<&Rat> = match &p.moves {
                    Moves::Square {
                        weight,
                        unit,
                        factor,
                    } => vec![weight, &unit.0, &unit.1, &factor.0, &factor.1],
                    Moves::Slices { du, dv, u, v } => {
                        vec![&du.0, &du.1, &dv.0, &dv.1, &u.0, &u.1, &v.0, &v.1]
                    }
                    Moves::Standing { unit, reach } => std::iter::once(unit)
                        .chain(reach.iter().map(|(_, e)| e))
                        .collect(),
                    Moves::Resonator { unit, gain } => vec![unit, gain],
                    Moves::Pair { ranks } => ranks.iter().flatten().collect(),
                };
                for x in &values {
                    add(&mut payload, bits(x))?;
                }
                products = count(products, values.len())?;
            }
            if let Some(at) = &region.stroke {
                // This description is actually materialized and discarded. It
                // accounts for full staged quotient/residue/clock ownership;
                // serialized scratch bits are distinct from rational layout/RSS.
                add(&mut payload, byte_bits(format!("{at:?}").len())?)?;
            }
        }
        locked(&self.work)?.charge(
            "all native chart/unit/statistic preparations and staged owners",
            products,
            payload,
        )
    }
    /// Account the actual complete prox/phase/prior path before its execution.
    /// The prospective ridge is located from a clone of the SAME pair, terms and
    /// paired unit; it changes no native statistic. The original Gram and both
    /// ridge terms bound the moved Gram norm by their triangle. This also counts
    /// a chart recertification that ultimately returns PriorHeld::Chart.
    pub(in crate::hnn::constitution) fn native_successor_work(
        &self,
        prepared: &PreparedStep,
        kind: LinearLocus,
        sample_count: usize,
        terms: &Option<Option<(Rat, Rat)>>,
        prior: PriorStep,
    ) -> Result<(), HnnError> {
        let (m, n) = (prepared.law.map.rows(), prepared.law.map.columns());
        let entries = times(m, n)?;
        let mut products = times(entries, 2)?;
        let mut payload = prepared
            .law
            .carrier_bits()
            .total()
            .checked_mul(2)
            .ok_or(HnnError::CountOverflow)?;
        for x in prepared.source_map.entries() {
            add(&mut payload, bits(x))?;
        }
        add(&mut payload, bits(&prepared.source_pair_unit))?;
        if matches!(kind, LinearLocus::Receiving(_)) {
            products = count(products, times(sample_count, entries)?)?;
        }
        if let (Some(pair), Some(Some(window))) = (&prepared.law.located, terms) {
            let mut pair = pair.clone();
            pair.read(window, &prepared.source_pair_unit);
            let (j, _) = pair.member(prepared.law.chart.scale)?;
            add(&mut payload, byte_bits(format!("{pair:?}").len())?)?;
            if matches!(prior, PriorStep::Move) && j != 0 {
                let from = prepared.law.chart.scale;
                let to = u32::try_from(i64::from(from) - j).map_err(|_| HnnError::CountOverflow)?;
                let mut row_norm = Rat::zero();
                for row in &prepared.law.gram {
                    let sum = row.iter().map(Signed::abs).sum::<Rat>();
                    add(&mut payload, bits(&sum))?;
                    row_norm = row_norm.max(sum);
                }
                // ceil(log2(norm)) without converting the exact Gram amplitude
                // to a float or requiring the chart's primitive integer carrier.
                let integer_ceiling =
                    (row_norm.numer() + row_norm.denom() - BigInt::one()) / row_norm.denom();
                let norm = if integer_ceiling <= BigInt::one() {
                    0
                } else {
                    let power_of_two =
                        (&integer_ceiling & (&integer_ceiling - BigInt::one())).is_zero();
                    let exponent = integer_ceiling.bits() - u64::from(power_of_two);
                    u32::try_from(exponent).map_err(|_| HnnError::CountOverflow)?
                };
                let moved_norm = norm
                    .max(from)
                    .max(to)
                    .checked_add(1)
                    .ok_or(HnnError::CountOverflow)?;
                let iterations = usize::try_from(prepared.rule.refinements(n, moved_norm))
                    .map_err(|_| HnnError::CountOverflow)?
                    .checked_add(1)
                    .ok_or(HnnError::CountOverflow)?;
                let dense = times(times(n, n)?, n)?;
                products = count(products, times(times(6, dense)?, iterations)?)?;
            }
        }
        locked(&self.work)?.charge(
            "complete native prox/phase/pair and actual prospective prior-chart work upper",
            products,
            payload,
        )
    }
    pub(in crate::hnn::constitution) fn native_chart_reading(
        &self,
        reading: &ChartReading,
    ) -> Result<(), HnnError> {
        let scratch = byte_bits(format!("{reading:?}").len())?;
        locked(&self.work)?.charge(
            "actual native ChartReading including moved/held prior certificate serialized scratch",
            0,
            scratch,
        )
    }
    pub(in crate::hnn::constitution) fn certificate_pass(
        &self,
        parts: usize,
    ) -> Result<(), HnnError> {
        let mut work = locked(&self.work)?;
        work.passes = count(work.passes, 1)?;
        work.charge(
            "shared all-family gain/own/joint certificate pass",
            parts,
            0,
        )
    }
    pub(in crate::hnn::constitution) fn certificate_values(
        &self,
        read: &[(Rat, Rat)],
        steps: &[Option<CertifiedStep>],
    ) -> Result<(), HnnError> {
        let mut payload = 0;
        for (gain, moves) in read {
            add(&mut payload, bits(gain))?;
            add(&mut payload, bits(moves))?;
        }
        for step in steps.iter().flatten() {
            for x in [&step.step, &step.alignment, &step.curvature, &step.covector] {
                add(&mut payload, bits(x))?;
            }
        }
        locked(&self.work)?.charge(
            "actual full-certificate gain/move/step rational workspace",
            read.len(),
            payload,
        )
    }
    pub(in crate::hnn::constitution) fn reexpress(
        &self,
        law: &mut NormalLaw,
        kind: LinearLocus,
        eta: &Rat,
        publication: bool,
    ) -> Result<(), HnnError> {
        if kind != LinearLocus::Receiving(self.ring) {
            return Ok(());
        }
        if !publication {
            let mut work = locked(&self.work)?;
            if work.reading.previews == work.max_previews {
                return refuse(PREVIEW_CAP);
            }
            work.reading.previews = count(work.reading.previews, 1)?;
        }
        let native = law.map.clone();
        let total = (0..native.entries().len())
            .map(|i| &native.entries()[i] + law.map_carry.at(i))
            .collect::<Vec<_>>();
        let mesh = law.map_codec.map_or(self.native_mesh, |c| c.mesh);
        let (image, wide) = encode(law, self.cell, mesh)?;
        if let ReceivingPrecisionCell::Fixed(mesh) = self.cell {
            // No eta/positive gradient means no authority for an extra map ray.
            if !eta.is_positive() {
                return refuse(
                    "a fixed full precision Map endpoint needs its actual selected receiving ray",
                );
            }
            law.map = image.decode_map()?;
            law.map_carry = Carry(
                image
                    .carry
                    .iter()
                    .enumerate()
                    .filter(|(_, r)| !r.is_zero())
                    .map(|(i, r)| (i, r.clone()))
                    .collect(),
            );
            law.map_codec = Some(MapCodec {
                mesh,
                grain: self.grain,
                rows: native.rows(),
                columns: native.columns(),
            });
            admit_restored_map_codec(law)?;
        }
        if law.map.entries().len() != total.len()
            || total
                .iter()
                .enumerate()
                .any(|(i, x)| &law.map.entries()[i] + law.map_carry.at(i) != *x)
        {
            return refuse(
                "full precision conserves the complete native Map plus contemporary carry",
            );
        }
        let precision_delta = matrix_difference(&law.map, &native)?;
        let (normal_product, product_wide) = product(&precision_delta, &law.gram)?;
        let carry = law.map_remainder();
        let next_trace = MapTrace {
            eta: eta.clone(),
            native,
            selected: law.map.clone(),
            carry,
            precision_delta,
            normal_product,
            wide: wide.max(product_wide),
        };
        if publication {
            if let Some(expected) = locked(&self.trace)?.as_ref() {
                if expected.eta != next_trace.eta
                    || expected.native != next_trace.native
                    || expected.selected != next_trace.selected
                    || expected.carry != next_trace.carry
                {
                    return refuse(
                        "the complete full precision pass-two Map equals its last actual certificate preview",
                    );
                }
            } else if !matches!(self.cell, ReceivingPrecisionCell::Native) {
                return refuse(
                    "a fixed full precision Map is never published without its actual preview",
                );
            }
        }
        let entries = law.map.entries().len();
        let products = count(times(entries, law.map.columns())?, times(entries, 2)?)?;
        let mut payload = law.carrier_bits().total();
        add(&mut payload, image.stored_bits()?)?;
        for matrix in [
            &next_trace.native,
            &next_trace.selected,
            &next_trace.carry,
            &next_trace.precision_delta,
            &next_trace.normal_product,
        ] {
            for x in matrix.entries() {
                add(&mut payload, bits(x))?;
            }
        }
        for x in &total {
            add(&mut payload, bits(x))?;
        }
        add(&mut payload, next_trace.wide)?;
        // The prior preview remains live while its replacement is constructed.
        // Charge BOTH exact traces, including the retained prior eta, rather
        // than treating a cache overwrite as zero transient ownership.
        if let Some(previous) = locked(&self.trace)?.as_ref() {
            if locked(&self.work)?.observer.is_some() {
                self.pulse(if previous.selected == next_trace.selected {
                    "realized receiving endpoint:repeated"
                } else {
                    "realized receiving endpoint:changed"
                })?;
            }
            add(&mut payload, bits(&previous.eta))?;
            for matrix in [
                &previous.native,
                &previous.selected,
                &previous.carry,
                &previous.precision_delta,
                &previous.normal_product,
            ] {
                for x in matrix.entries() {
                    add(&mut payload, bits(x))?;
                }
            }
        }
        locked(&self.work)?.charge(
            "complete native Map reexpression/splits/normal-residual products and wide images",
            products,
            payload,
        )?;
        *locked(&self.trace)? = Some(next_trace);
        Ok(())
    }
    pub(in crate::hnn::constitution) fn check_published(
        &self,
        producer: &Constitution,
        next: &Constitution,
        actual: &BTreeMap<Locus, ExactRatMatrix>,
    ) -> Result<(), HnnError> {
        let before = producer
            .receiving_law(self.ring)
            .ok_or(HnnError::MissingReceivingMap { ring: self.ring })?;
        let after = next
            .receiving_law(self.ring)
            .ok_or(HnnError::MissingReceivingMap { ring: self.ring })?;
        let delta = matrix_difference(after.map(), before.map())?;
        if let Some(expected) = actual.get(&Locus::ReceivingMap(self.ring)) {
            if expected != &delta {
                return refuse(
                    "the full successor's actual R displacement equals its original-producer certificate",
                );
            }
        } else if delta.entries().iter().any(|x| !x.is_zero()) {
            return refuse("an unselected full precision R is exactly fixed through publication");
        }
        if let ReceivingPrecisionCell::Fixed(mesh) = self.cell {
            if after
                .map_codec
                .is_none_or(|c| c.mesh != mesh || c.grain != self.grain)
            {
                return refuse(
                    "the full fixed precision candidate installed its own admitted Map decoder",
                );
            }
        }
        Ok(())
    }
}

fn full_description(
    theta: &Constitution,
    index: usize,
) -> Result<Vec<(&'static str, u64)>, HnnError> {
    let source =
        theta
            .rings
            .iter()
            .position(|r| r.source.is_some())
            .ok_or(HnnError::Unadmitted {
                reason: "a full precision description has its actual native source law",
            })?;
    let state = theta.continuing_state(source)?;
    let text = state.to_text();
    Ok(vec![
        (
            "complete native Constitution/tree/population/carry byte code",
            byte_bits(text.len())?,
        ),
        (
            "complete byte-code length",
            gamma_bits(natural(text.len() + 1))?,
        ),
        ("fixed full-family choice", gamma_bits(natural(index + 1))?),
    ])
}
fn categorical(reading: ArrivedReading) -> Result<(HolonRatio, ExactInterval), HnnError> {
    match reading.ratio {
        ArrivedRatio::Categorical(ratio) => Ok((ratio, reading.code)),
        _ => refuse("full precision re-reads its own categorical actual unrecorded comparison"),
    }
}
fn read_full(
    theta: &Constitution,
    work: &Arc<Mutex<FullWork>>,
    reread: &mut impl FnMut(&Constitution) -> Result<(ArrivedReading, u64, usize), HnnError>,
) -> Result<(HolonRatio, ExactInterval), HnnError> {
    let (reading, workspace, products) = reread(theta)?;
    let (ratio, code) = categorical(reading)?;
    let mut bits_read = workspace;
    for x in ratio
        .faces()
        .logits
        .iter()
        .flatten()
        .chain([&code.lower, &code.upper])
    {
        add(&mut bits_read, bits(x))?;
    }
    for phase in ratio.phases() {
        add(&mut bits_read, bits(&phase.target_phase))?;
    }
    locked(work)?.charge(
        "same actual complete native successor/target/tree/population reread",
        products,
        bits_read,
    )?;
    Ok((ratio, code))
}

impl Constitution {
    /// The original complete staged comparison: no native/tree/population step is
    /// filtered out. Only the declared receiving Map endpoint is re-expressed,
    /// inside the existing all-family gain/certificate/pass-two owner.
    pub(crate) fn certified_full_receiving_precision(
        &self,
        comparison: &CompareReturn,
        declared: &ReceivingPrecisionActionFamily,
        retained: &BTreeSet<Locus>,
        issuer: &Issuer,
        reread_setup_bits: u64,
        mut reread: impl FnMut(&Constitution) -> Result<(ArrivedReading, u64, usize), HnnError>,
        observer: Option<ReceivingPrecisionProgressObserver>,
    ) -> Result<PreparedPrecisionAction, HnnError> {
        let family = &declared.family;
        let deposit = &comparison.deposit;
        self.admit_producer(deposit)?;
        if deposit.cut() != Some(issuer.occurrence()) {
            return Err(HnnError::ForeignDeposit {
                commit: self.commit,
            });
        }
        let witness = deposit.comparison_witness().ok_or(HnnError::Unadmitted {
            reason: "a full precision action consumes its actual issued comparison",
        })?;
        crate::receiver::reception::comparison::check_witnessed_publication(
            witness,
            &crate::hnn::reference::ComparisonProvenance {
                occurrence: Some(issuer.occurrence()),
                commit: self.commit,
            },
            &(),
        )
        .map_err(|reason| HnnError::Unadmitted { reason })?;
        let core = witness.payload();
        core.admit_receiving_precision_return(comparison)?;
        if deposit.contact_candidate_scope().is_some()
            || !deposit.joint_uncertainties().is_empty()
            || comparison.phases.len() != 1
            || comparison.phases[0].ring() != family.ring
            || comparison.phases[0].grain() != family.grain
        {
            return refuse(
                "the first full precision action is exact unrecorded ordinary receiving Anchor material",
            );
        }
        let baseline = self
            .receiving_law(family.ring)
            .ok_or(HnnError::MissingReceivingMap { ring: family.ring })?;
        let linear = deposit
            .linear()
            .iter()
            .filter(|s| s.locus == LinearLocus::Receiving(family.ring))
            .collect::<Vec<_>>();
        if linear.len() != 1 {
            return refuse("a full precision action retains one actually reached receiving map");
        }
        let samples = &linear[0].samples;
        if !retained.contains(&Locus::ReceivingMap(family.ring))
            || baseline.carrier != crate::hnn::receiving::ReceivingCarrier::Anchor
            || baseline.phase.is_none()
            || baseline.located.is_none()
            || baseline.map_codec.is_some_and(|c| c.grain != family.grain)
            || family.feature_box.len() != baseline.map.columns()
            || samples.len() != core.faces.logits.len()
            || samples.iter().any(|s| {
                s.feature.len() != baseline.map.columns()
                    || s.covector.len() != baseline.map.rows()
                    || s.feature
                        .iter()
                        .zip(&family.feature_box)
                        .any(|(x, b)| x.abs() > *b)
            })
        {
            return refuse(
                "full precision retains the reached receiving units, all raw coordinates and its declared attained feature box",
            );
        }
        admit_restored_map_codec(baseline)?;
        let mut setup_bits = self
            .exact_bits()
            .checked_mul(3)
            .and_then(|b| b.checked_add(deposit.bits()))
            .and_then(|b| b.checked_add(reread_setup_bits))
            .ok_or(HnnError::CountOverflow)?;
        for x in &family.feature_box {
            add(&mut setup_bits, bits(x))?;
        }
        if setup_bits > family.budget.bits {
            return refuse(BITS_CAP);
        }
        let work = Arc::new(Mutex::new(FullWork {
            reading: ReceivingPrecisionActionReading {
                candidates: Vec::new(),
                selected: None,
                previews: 0,
                setup_bits,
                workspace_bits: setup_bits,
                row_products: 0,
                work_series: vec![(
                    "complete issued comparison/old owners/Arrived+Charts setup",
                    1,
                )],
                hold: None,
            },
            budget: family.budget,
            max_previews: declared.max_previews,
            retained_bits: 0,
            observer, cell: None, prior_moving: false, passes: 0,
        }));
        locked(&work)?.pulse("baseline reread:start", None, None, None);
        let (before_ratio, before_code) = read_full(self, &work, &mut reread)?;
        let before_description = full_description(self, 0)?;
        let before = price(&before_code, &before_description)?;
        let before_phase = before_ratio.excess();
        let native_mesh = self.lattice(Locus::ReceivingMap(family.ring))?;
        let mut endpoints: Vec<[Option<Endpoint>; 2]> = Vec::new();
        for (index, &cell) in family.cells.iter().enumerate() {
            if locked(&work)?.reading.hold.is_some() {
                break;
            }
            let mut pair = [None, None];
            for (side, prior) in [PriorStep::Move, PriorStep::Hold].into_iter().enumerate() {
                {
                    let mut work = locked(&work)?;
                    work.cell = Some(cell);
                    work.prior_moving = side == 0;
                    work.pulse("candidate preparation:start", None, None, None);
                }
                let endpoint = FullPrecisionEndpoint {
                    ring: family.ring,
                    cell,
                    grain: family.grain,
                    native_mesh,
                    work: Arc::clone(&work),
                    trace: Mutex::new(None),
                };
                let candidate = self.within_budget_with_precision(
                    deposit,
                    retained,
                    None,
                    prior,
                    Some(&endpoint),
                );
                let (next, reading) = match candidate {
                    Ok(x) => x,
                    Err(error) => {
                        let refusal = match &error {
                            HnnError::ConstitutionBudget { .. } => {
                                ReceivingPrecisionActionRefusal::MaterialBudget
                            }
                            HnnError::Unadmitted {
                                reason: PREVIEW_CAP | WORK_CAP,
                            } => ReceivingPrecisionActionRefusal::PreviewWork,
                            HnnError::Unadmitted { reason: BITS_CAP } => {
                                ReceivingPrecisionActionRefusal::BitWorkspace
                            }
                            HnnError::Unadmitted {
                                reason:
                                    "the full precision candidate has positive actual receiving-map alignment",
                            } => ReceivingPrecisionActionRefusal::NonpositiveActualAlignment,
                            HnnError::Unadmitted {
                                reason:
                                    "a fixed full precision Map endpoint needs its actual selected receiving ray"
                                    | "the full fixed precision candidate installed its own admitted Map decoder",
                            } => ReceivingPrecisionActionRefusal::NoReachedStep,
                            _ => return Err(error),
                        };
                        if matches!(
                            refusal,
                            ReceivingPrecisionActionRefusal::PreviewWork
                                | ReceivingPrecisionActionRefusal::BitWorkspace
                        ) {
                            locked(&work)?.reading.hold = Some(refusal.clone());
                        }
                        let zero =
                            ExactRatMatrix::zero(baseline.map.rows(), baseline.map.columns())?;
                        locked(&work)?
                            .reading
                            .candidates
                            .push(ReceivingPrecisionActionCandidate {
                                cell,
                                prior_moving: side == 0,
                                eta: Rat::zero(),
                                map_mesh: native_mesh,
                                delta: zero.clone(),
                                precision_delta: zero.clone(),
                                normal_precision_product: zero,
                                pairings: Vec::new(),
                                certificate: None,
                                joint: None,
                                code: None,
                                phase: None,
                                description_series: Vec::new(),
                                complete_price: None,
                                retained_bits: 0,
                                row_products: 0,
                                wide_bits_peak: 0,
                                refusal: Some(refusal),
                                finite_box_precision_logits: Vec::new(),
                            });
                        if locked(&work)?.reading.hold.is_some() {
                            break;
                        }
                        continue;
                    }
                };
                locked(&work)?.pulse("full successor reread:start", None, None, None);
                let (ratio, code) = read_full(&next, &work, &mut reread)?;
                let description_series = full_description(&next, index)?;
                let complete_price = price(&code, &description_series)?;
                let phase = ratio.excess();
                let law = next
                    .receiving_law(family.ring)
                    .ok_or(HnnError::MissingReceivingMap { ring: family.ring })?;
                let delta = matrix_difference(law.map(), baseline.map())?;
                let selected_read = reading
                    .steps
                    .iter()
                    .find(|(l, s)| {
                        *l == Locus::ReceivingMap(family.ring) && s.family == Family::Map
                    })
                    .map(|(_, s)| s);
                let eta = selected_read.map_or_else(Rat::zero, |s| s.step.step.clone());
                let trace = locked(&endpoint.trace)?.clone();
                let (native, precision_delta, normal_precision_product, wide) = match trace {
                    Some(trace) => (
                        trace.native,
                        trace.precision_delta,
                        trace.normal_product,
                        trace.wide,
                    ),
                    None => (
                        law.map.clone(),
                        ExactRatMatrix::zero(delta.rows(), delta.columns())?,
                        ExactRatMatrix::zero(delta.rows(), delta.columns())?,
                        0,
                    ),
                };
                let native_delta = matrix_difference(&native, baseline.map())?;
                let mut pairings = Vec::new();
                for (station, sample) in samples.iter().enumerate() {
                    let native_logits = native_delta.apply(&sample.feature)?;
                    let neighbor_logits = delta.apply(&sample.feature)?;
                    let pairing = |x: &[Rat]| {
                        sample
                            .covector
                            .iter()
                            .zip(x)
                            .map(|(g, x)| g * x)
                            .sum::<Rat>()
                    };
                    let native = pairing(&native_logits);
                    let neighbor = pairing(&neighbor_logits);
                    pairings.push(ReceivingPrecisionPairing {
                        station,
                        native: native.clone(),
                        neighbor: neighbor.clone(),
                        precision_change: neighbor - native,
                        native_logits,
                        phase_displacement: neighbor_logits
                            .iter()
                            .skip(1)
                            .step_by(2)
                            .map(|x| x / integer(2))
                            .collect(),
                        neighbor_logits,
                    });
                }
                let finite_box_precision_logits = precision_delta
                    .to_rows()
                    .iter()
                    .map(|row| {
                        row.iter()
                            .zip(&family.feature_box)
                            .map(|(d, f)| d.abs() * f)
                            .sum::<Rat>()
                    })
                    .collect();
                let retained_bits = next.bits_within(retained);
                let mut payload = next
                    .exact_bits()
                    .checked_mul(2)
                    .ok_or(HnnError::CountOverflow)?;
                // Full receipts retain every actual native step/chart/release
                // reading. Materialize and count the complete description as
                // private scratch; do not assume it fits a second theta copy.
                add(&mut payload, byte_bits(format!("{reading:?}").len())?)?;
                for (_, term) in &description_series {
                    add(&mut payload, *term)?;
                }
                for matrix in [&delta, &precision_delta, &normal_precision_product] {
                    for x in matrix.entries() {
                        add(&mut payload, bits(x))?;
                    }
                }
                for p in &pairings {
                    for x in p
                        .native_logits
                        .iter()
                        .chain(&p.neighbor_logits)
                        .chain(&p.phase_displacement)
                    {
                        add(&mut payload, bits(x))?;
                    }
                }
                let products = times(times(samples.len(), delta.entries().len())?, 2)?;
                locked(&work)?.charge("full candidate complete description, actual R pairings and exact endpoint metadata", products, payload)?;
                locked(&work)?.retain(payload)?;
                let mut audit = ReceivingPrecisionActionCandidate {
                    cell,
                    prior_moving: side == 0,
                    eta,
                    map_mesh: law.map_codec.map_or(native_mesh, |c| c.mesh),
                    delta,
                    precision_delta,
                    normal_precision_product,
                    pairings,
                    certificate: selected_read.map(|s| s.step.clone()),
                    joint: reading.joint.clone(),
                    code: Some(code.clone()),
                    phase: Some(phase.clone()),
                    description_series,
                    complete_price: Some(complete_price.clone()),
                    retained_bits,
                    row_products: products,
                    wide_bits_peak: wide.max(payload),
                    refusal: None,
                    finite_box_precision_logits,
                };
                if complete_price.upper > &before.lower + &family.code_margin
                    || phase > &before_phase + &family.phase_margin
                {
                    audit.refusal = Some(ReceivingPrecisionActionRefusal::PriceOrPhase);
                    locked(&work)?.reading.candidates.push(audit);
                } else {
                    pair[side] = Some(Endpoint {
                        theta: next,
                        reading,
                        ratio,
                        code,
                        audit,
                    });
                }
            }
            endpoints.push(pair);
        }
        let mut chosen = Vec::new();
        for (index, pair) in endpoints.iter().enumerate() {
            let choice = match (&pair[0], &pair[1]) {
                // A prior move is optional. An invalid moving candidate cannot
                // erase the independently complete/certified held native action.
                (None, Some(_)) => 1,
                (Some(moved), Some(held)) if moved.reading.prior_moved() => {
                    if crate::hnn::word::continuation::decide(
                        &held.code,
                        &held.ratio.excess(),
                        &moved.code,
                        &moved.ratio.excess(),
                        crate::hnn::word::continuation::reading_identity(&held.ratio, &moved.ratio),
                    )
                    .is_ok()
                    {
                        0
                    } else {
                        1
                    }
                }
                (Some(moved), _) if !moved.reading.prior_moved() => 0,
                // A real prior move still needs its actual admitted held foil.
                (Some(_), None) | (None, None) => continue,
                _ => continue,
            };
            chosen.push((index, choice));
        }
        // [agent-inferred] In this NEW full-deposition selector, phase/code
        // margins are receiver-declared admissions; the full description already
        // prices retained representation, and B_Theta remains a hard budget.
        // After actual prior admission, choose only a UNIQUE strictly ordered
        // complete price. An extra cross-candidate phase/bits Pareto preference
        // would let an optional representation veto every reached tree/native
        // update. The existing explicitly R-only selector remains unchanged.
        let mut reading = locked(&work)?.reading.clone();
        let winner = if reading.hold.is_some() {
            None
        } else {
            chosen.iter().copied().find(|&(i, side)| {
                chosen.iter().all(|&(j, other)| {
                    i == j || {
                        let a = &endpoints[i][side]
                            .as_ref()
                            .expect("eligible full endpoint")
                            .audit;
                        let b = &endpoints[j][other]
                            .as_ref()
                            .expect("eligible full endpoint")
                            .audit;
                        a.complete_price
                            .as_ref()
                            .expect("actual complete price")
                            .upper
                            < b.complete_price
                                .as_ref()
                                .expect("actual complete price")
                                .lower
                    }
                })
            })
        };
        if winner.is_none() && reading.hold.is_none() {
            reading.hold = Some(ReceivingPrecisionActionRefusal::AmbiguousPrice);
        }
        let mut expected = Vec::new();
        let mut successors = None;
        for (index, pair) in endpoints.into_iter().enumerate() {
            if winner.is_some_and(|(i, _)| i == index) {
                match pair {
                    [None, Some(held)] => {
                        // Successors' first field is the single candidate slot,
                        // not proof that a prior moved. This actual held endpoint
                        // has no second foil and creates NO PriorCertificate.
                        reading.selected = Some(reading.candidates.len());
                        expected.push((held.theta.clone(), held.ratio.clone(), held.code.clone()));
                        reading.candidates.push(held.audit);
                        successors = Some(CertifiedPrecisionSuccessors {
                            moved: (held.theta, held.reading),
                            held: None,
                        });
                    }
                    [Some(moved), held] => {
                        reading.selected = Some(
                            reading.candidates.len() + winner.expect("selected full endpoint").1,
                        );
                        expected.push((
                            moved.theta.clone(),
                            moved.ratio.clone(),
                            moved.code.clone(),
                        ));
                        reading.candidates.push(moved.audit);
                        let held = if moved.reading.prior_moved() {
                            let held = held
                                .expect("a real moving prior has its actual admitted held foil");
                            expected.push((
                                held.theta.clone(),
                                held.ratio.clone(),
                                held.code.clone(),
                            ));
                            reading.candidates.push(held.audit);
                            Some((held.theta, held.reading))
                        } else {
                            None
                        };
                        successors = Some(CertifiedPrecisionSuccessors {
                            moved: (moved.theta, moved.reading),
                            held,
                        });
                    }
                    [None, None] => unreachable!("a selected full endpoint exists"),
                }
            } else {
                for endpoint in pair.into_iter().flatten() {
                    reading.candidates.push(endpoint.audit);
                }
            }
        }
        Ok(PreparedPrecisionAction {
            reading,
            successors,
            expected,
        })
    }
}
