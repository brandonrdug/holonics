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
pub(in crate::hnn::constitution) const FIXED_TAIL: &str =
    "the actual own receiving certificate fails on every smaller step in its fixed endpoint cell";

/// The nearest/upward-tie cell is [center-q/2,center+q/2). Its zero-step
/// limit may lie on the excluded upper face: every POSITIVE convex combination
/// with an actual point strictly below that face still belongs to this cell.
/// This is only a cell lemma; the caller must own the complete affine native ray.
fn fixed_cell_tail(mesh: Lattice, center: &[Rat], current: &[Rat], limit: &[Rat]) -> bool {
    if center.is_empty() || center.len() != current.len() || center.len() != limit.len() { return false; }
    let half = mesh.unit() / Rat::from_integer(BigInt::from(2));
    center.iter().zip(current).zip(limit).all(|((c, now), end)| {
        mesh.contains(c) && now >= &(c - &half) && now < &(c + &half)
            && end >= &(c - &half) && end <= &(c + &half)
    })
}

#[cfg(test)]
mod fixed_tail_tests {
    use super::*;
    use crate::ratio::{integer, rat};

    #[test]
    fn rejected_fixed_tail_payload_stays_charged_during_the_next_candidate() {
        let map = flat_matrix(2,1,vec![rat(7,3),rat(-2,5)]).unwrap();
        let eta = crate::holon::deposition::dyadic(-17);
        let payload = tail_audit_bits(&eta,Lattice::new(18),[&map,&map,&map]).unwrap();
        let expected = bits(&eta) + natural(18) + 3*(natural(2)+natural(1)
            +map.entries().iter().map(bits).sum::<u64>());
        assert_eq!(payload,expected);
        let mut work = FullWork {
            reading:ReceivingPrecisionActionReading {candidates:Vec::new(),selected:None,
                previews:0,setup_bits:11,workspace_bits:0,row_products:0,work_series:Vec::new(),hold:None},
            budget:ReceivingPrecisionScanBudget {cells:2,row_products:9,bits:11+payload+23},
            max_previews:2,retained_bits:0,observer:None,cell:None,prior_moving:false,passes:0,
        };
        work.retain(payload).unwrap();
        work.charge("next complete candidate scratch",1,23).unwrap();
        assert_eq!(work.reading.workspace_bits,11+payload+23);
        let before = work.retained_bits;
        assert!(matches!(work.charge("one bit over actual complete population",1,24),
            Err(HnnError::Unadmitted {reason:BITS_CAP})));
        assert_eq!(work.retained_bits,before);
        assert_eq!(work.reading.workspace_bits,11+payload+24);
    }

    #[test]
    fn installed_complete_native_map_binds_the_fixed_cell_tail_and_ordinary_map_is_excluded() {
        let mesh = Lattice::new(4);
        let mut law = NormalLaw::with_receiving_prior(
            flat_matrix(4, 1, vec![rat(3,4),integer(0),integer(0),integer(0)]).unwrap(), 0,
        );
        law.map_codec = Some(MapCodec {mesh,grain:16,rows:4,columns:1});
        law.map_carry.0.insert(0,rat(1,100));
        admit_restored_map_codec(&law).unwrap();
        let samples = vec![Sample {weight:integer(1),feature:vec![integer(10)],
            covector:vec![rat(1,2),integer(0),rat(-1,2),integer(0)],
            masses:Some(vec![rat(1,2),rat(1,2)])}];
        let mut at = BudgetedCarry::new(mesh,1);
        let rule = ChartRule::new(mesh,16);
        let prepared = law.prepare(&samples,&rule,&mut at).unwrap().unwrap();
        let staged = Some(at);
        let terms = Some(prequential_terms(&samples,law.map()));
        let candidate = (Locus::ReceivingMap(0),LinearLocus::Receiving(0),&prepared,
            samples.as_slice(),&staged,&terms);
        let mut proofs = 0;
        for prior in [PriorStep::Move,PriorStep::Hold] {
            let work = Arc::new(Mutex::new(FullWork {
                reading:ReceivingPrecisionActionReading {candidates:Vec::new(),selected:None,
                    previews:0,setup_bits:0,workspace_bits:0,row_products:0,work_series:Vec::new(),hold:None},
                budget:ReceivingPrecisionScanBudget {cells:1,row_products:usize::MAX,bits:u64::MAX},
                max_previews:64,retained_bits:0,observer:None,
                cell:Some(ReceivingPrecisionCell::Fixed(Lattice::new(0))),prior_moving:matches!(prior,PriorStep::Move),passes:0,
            }));
            let endpoint = FullPrecisionEndpoint {ring:0,cell:ReceivingPrecisionCell::Fixed(Lattice::new(0)),
                grain:16,native_mesh:mesh,work,trace:Mutex::new(None)};
            let eta = crate::holon::deposition::dyadic(-8);
            let mut stroke = staged.clone().unwrap();
            let (mut native,_) = prepared.native_successor(&eta,&mut stroke,LinearLocus::Receiving(0),&samples,&terms,prior).unwrap();
            endpoint.reexpress(&mut native,LinearLocus::Receiving(0),&eta,false).unwrap();
            let delta = matrix_difference(native.map(),&prepared.source_map).unwrap();
            let rows = delta.to_rows().iter().map(|r|r.iter().map(|x|x/&eta).collect()).collect::<Vec<Vec<Rat>>>();
            let (moves,_,a) = receiving_fisher_face(&samples,&rows).unwrap();
            let defect = odometer_alignment_defect(&samples,&rows).unwrap();
            let step = CertifiedStep {exponent:-8,step:eta.clone(),alignment:floor(&(a-defect)),
                curvature:rat(1,2)*moves,covector:integer(1)};
            assert!(!step.admits(&step.curvature));
            assert!(endpoint.fixed_own_tail(&candidate,&step,&rat(1,2),&step.curvature,prior).unwrap());
            proofs += 1;
            assert!(locked(&endpoint.work).unwrap().reading.row_products > 0);
            assert!(locked(&endpoint.work).unwrap().reading.workspace_bits > 0);
        }
        assert_eq!(proofs,2);
        let mut ordinary = prepared;
        ordinary.law.map_codec = None;
        let work = Arc::new(Mutex::new(FullWork {
            reading:ReceivingPrecisionActionReading {candidates:Vec::new(),selected:None,
                previews:0,setup_bits:0,workspace_bits:0,row_products:0,work_series:Vec::new(),hold:None},
            budget:ReceivingPrecisionScanBudget {cells:1,row_products:0,bits:0},max_previews:0,
            retained_bits:0,observer:None,cell:None,prior_moving:false,passes:0,
        }));
        let endpoint = FullPrecisionEndpoint {ring:0,cell:ReceivingPrecisionCell::Fixed(mesh),
            grain:16,native_mesh:mesh,work,trace:Mutex::new(None)};
        let candidate = (Locus::ReceivingMap(0),LinearLocus::Receiving(0),&ordinary,
            samples.as_slice(),&staged,&terms);
        let step = CertifiedStep {exponent:0,step:integer(1),alignment:integer(1),curvature:integer(2),covector:integer(1)};
        assert!(!endpoint.fixed_own_tail(&candidate,&step,&rat(1,2),&step.curvature,PriorStep::Move).unwrap());
        assert_eq!(locked(&endpoint.work).unwrap().reading.previews,0);
    }

    #[test]
    fn fixed_endpoint_tail_keeps_signed_half_open_cells_and_dyadic_own_obstruction() {
        let mesh = Lattice::new(0);
        // Signed nearest ties go upward. The one-sided upper limit belongs to
        // the positive tail even when its t=0 encoded center differs.
        for center in [-2, 0, 3] {
            let c = integer(center);
            let now = &c + rat(1, 4);
            for end in [&c-rat(1,2), &c+rat(1,2)] {
                assert!(fixed_cell_tail(mesh, &[c.clone()], &[now.clone()], &[end.clone()]));
                for k in [0, -1, -7, -64] {
                    let t = crate::holon::deposition::dyadic(k);
                    let actual = &end + &t * (&now - &end);
                    assert_eq!(mesh.div_rem(&actual).0, BigInt::from(center));
                }
            }
            assert!(!fixed_cell_tail(mesh, &[c.clone()], &[&c+rat(1,2)], &[c.clone()]));
            assert!(!fixed_cell_tail(mesh, &[c.clone()], &[now.clone()], &[&c+rat(51,100)]));
            assert!(!fixed_cell_tail(mesh, &[c.clone()], &[now], &[&c-rat(51,100)]));
        }
        assert!(!fixed_cell_tail(mesh, &[integer(0)], &[], &[integer(0)]));
        // Repeated endpoints are not a tail certificate: a later cell can
        // both change the represented endpoint and heal the OWN inequality.
        let a = rat(149,100); let b = rat(1,25);
        for t in [integer(1),rat(1,2),rat(1,4)] {
            assert_eq!(mesh.div_rem(&(&a+&t*&b)).0, BigInt::from(2));
            assert!(!fixed_cell_tail(mesh, &[integer(2)], &[&a+&t*&b], &[a.clone()]));
        }
        assert_eq!(mesh.div_rem(&(&a+rat(1,8)*&b)).0, BigInt::from(1));
        let sample = Sample { weight: integer(1), feature: vec![integer(1)],
            covector: vec![rat(1,2), integer(0), rat(-1,2), integer(0)],
            masses: Some(vec![rat(1,2),rat(1,2)]) };
        for d in [integer(1), integer(2)] {
            let delta = vec![vec![d.clone()],vec![integer(0)],vec![integer(0)],vec![integer(0)]];
            let (base_moves, _, base_a) = receiving_fisher_face(&[sample.clone()], &delta).unwrap();
            let base_defect = odometer_alignment_defect(&[sample.clone()], &delta).unwrap();
            let base_lower = floor(&(base_a - base_defect));
            assert_eq!(rat(1,2)*&base_moves <= base_lower, d == integer(1));
            for k in [4, 0, -1, -13, -64] {
                let eta = crate::holon::deposition::dyadic(k);
                let unit = delta.iter().map(|row|row.iter().map(|x|x/&eta).collect()).collect::<Vec<Vec<Rat>>>();
                let (moves, _, a) = receiving_fisher_face(&[sample.clone()], &unit).unwrap();
                let defect = odometer_alignment_defect(&[sample.clone()], &unit).unwrap();
                let lower = floor(&(a-defect));
                assert_eq!(&eta*&eta*&moves,base_moves);
                assert_eq!(&eta*&lower,base_lower);
                assert_eq!(&eta*rat(1,2)*moves <= lower, d == integer(1));
            }
        }
    }
}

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

/// Actual numerical payload that remains in a rejected-tail audit while the
/// next declared candidate is prepared. Temporary proof charges do not retain
/// this owner. Matrix dimensions and the selected decoder are carried too.
fn tail_audit_bits(eta: &Rat, mesh: Lattice, matrices: [&ExactRatMatrix; 3]) -> Result<u64, HnnError> {
    let mut payload = bits(eta);
    add(&mut payload, natural(mesh.exponent() as usize))?;
    for matrix in matrices {
        add(&mut payload, natural(matrix.rows()))?;
        add(&mut payload, natural(matrix.columns()))?;
        for x in matrix.entries() { add(&mut payload, bits(x))?; }
    }
    Ok(payload)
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
    /// [agent-inferred] Installed MapCodec::deposit_map conserves the exact
    /// map+carry, with no gamma-grid release. Complete native_successor therefore
    /// has total Z(t)=x*(W+r+t*D), since phase/pair read ORIGINAL source operands
    /// and the prior chart uses the same eta-independent Gram. x is the actual
    /// moved/held scale. This owner executes/counts the numerical t=0 limit and
    /// checks that relation against its CURRENT complete native preview.
    /// No zero step is selected, re-expressed, issued or published.
    pub(in crate::hnn::constitution) fn fixed_own_tail(
        &self, candidate: &LinearCandidateInput<'_>, step: &CertifiedStep, score: &Rat,
        observed_curvature: &Rat, prior: PriorStep,
    ) -> Result<bool, HnnError> {
        let eta = &step.step;
        let ReceivingPrecisionCell::Fixed(mesh) = self.cell else { return Ok(false); };
        let (_, kind, prepared, samples, staged, terms) = candidate;
        // Ordinary Map carry emits a gamma-grid remainder; it is NOT this affine
        // owner. Never infer this proof from repeated quantized endpoints alone.
        if *kind != LinearLocus::Receiving(self.ring) || prepared.law.map_codec.is_none()
            || !eta.is_positive() { return Ok(false); }
        let trace = locked(&self.trace)?.clone().ok_or(HnnError::Unadmitted {
            reason: "a fixed-cell tail uses its actual complete receiving preview",
        })?;
        if trace.eta != *eta { return refuse("a fixed-cell tail binds its actual current selected step"); }
        let mut at = Option::clone(*staged).ok_or(HnnError::Unadmitted {
            reason: "a fixed-cell limit retains its original pass-one staged carry",
        })?;
        {
            let mut work = locked(&self.work)?;
            if work.reading.previews == work.max_previews { return refuse(PREVIEW_CAP); }
            work.reading.previews = count(work.reading.previews, 1)?;
        }
        self.pulse("fixed-cell numerical zero-limit:start")?;
        self.native_successor_work(prepared, *kind, samples.len(), terms, prior)?;
        let (limit_law, limit_reading) = prepared.native_successor(
            &Rat::zero(), &mut at, *kind, samples, terms, prior,
        )?;
        self.native_chart_reading(&limit_reading)?;
        let before = &prepared.law;
        let entries = before.map.entries().len();
        if (limit_law.map.rows(), limit_law.map.columns()) != (before.map.rows(), before.map.columns())
            || trace.selected.entries().len() != entries || trace.carry.entries().len() != entries {
            return refuse("the fixed-cell limit preserves the complete native map dimensions");
        }
        let scale = crate::holon::deposition::dyadic(
            i64::from(before.chart.scale) - i64::from(limit_law.chart.scale),
        );
        let limit: Vec<Rat> = limit_law.map.entries().iter().enumerate()
            .map(|(i, w)| w + limit_law.map_carry.at(i)).collect();
        let current: Vec<Rat> = trace.selected.entries().iter().zip(trace.carry.entries())
            .map(|(w, r)| w + r).collect();
        let update: Vec<Rat> = prepared.unit.scaled_rows(eta).into_iter().flatten().collect();
        if update.len() != entries { return refuse("the fixed-cell ray has every actual prepared map coordinate"); }
        let mut payload = limit_law.carrier_bits().total();
        add(&mut payload, byte_bits(format!("{at:?}").len())?)?;
        // The copied current trace, numerical limit, encoded update and all
        // arithmetic intermediates coexist. They are charged before acceptance.
        add(&mut payload, bits(&trace.eta))?;
        for matrix in [&trace.native, &trace.selected, &trace.carry,
            &trace.precision_delta, &trace.normal_product] {
            // Both the retained actual preview and its copied proof trace live.
            for x in matrix.entries() {
                add(&mut payload, bits(x))?;
                add(&mut payload, bits(x))?;
            }
        }
        let mut affine = true;
        for i in 0..entries {
            let base = before.map.entries()[i].clone() + before.map_carry.at(i);
            let origin = &scale * &base;
            let moved = &scale * &update[i];
            let predicted = &origin + &moved;
            let half = mesh.unit() / Rat::from_integer(BigInt::from(2));
            let low = &trace.selected.entries()[i] - &half;
            let high = &trace.selected.entries()[i] + &half;
            affine &= limit[i] == origin && current[i] == predicted;
            for x in [&base, &origin, &moved, &predicted, &limit[i], &current[i], &update[i], &half, &low, &high] {
                add(&mut payload, bits(x))?;
            }
        }
        add(&mut payload, bits(&scale))?;
        locked(&self.work)?.charge(
            "complete native affine zero-limit/fixed-cell tail and simultaneous exact coordinates",
            times(entries, 4)?, payload,
        )?;
        if !affine { return refuse("the installed native map carry binds its complete affine receiving limit"); }
        let fixed = fixed_cell_tail(mesh, trace.selected.entries(), &current, &limit);
        // Independently read the SAME actual Delta at eta=1. This binds the
        // exact eta-normalized obstruction, rather than assuming that every
        // failure (trust bound, joint bound, price) is invariant under halving.
        let delta = matrix_difference(&trace.selected, &prepared.source_map)?;
        let rows = delta.to_rows();
        let (moves, _, alignment) = receiving_fisher_face(samples, &rows).ok_or(HnnError::Unadmitted {
            reason: "the fixed-cell obstruction has its actual original receiving face",
        })?;
        let defect = odometer_alignment_defect(samples, &rows).ok_or(HnnError::Unadmitted {
            reason: "the fixed-cell obstruction has its actual odometer defect",
        })?;
        let lower = floor(&(alignment - &defect));
        let curvature = score * &moves;
        let mut face_bits = 0;
        for x in delta.entries().iter().chain([&moves, &defect, &lower, &curvature]) {
            add(&mut face_bits, bits(x))?;
        }
        for x in rows.iter().flatten() { add(&mut face_bits, bits(x))?; }
        let face_products = times(samples.len(), times(delta.rows(), count(delta.columns(), 4)?)?)?;
        locked(&self.work)?.charge("actual Delta-normalized own-R obstruction and odometer face", face_products,
            payload.checked_add(face_bits).ok_or(HnnError::CountOverflow)?)?;
        if &step.alignment * eta != lower || eta * eta * observed_curvature != curvature {
            return refuse("the own receiving floor and curvature bind their exact dyadic normalized obstruction");
        }
        let obstructed = curvature > lower && delta.entries().iter().any(|x| !x.is_zero());
        self.pulse(if fixed { "fixed-cell positive tail:proved" } else { "fixed-cell tail:may leave current endpoint" })?;
        if obstructed { self.pulse("same actual Delta own-R obstruction:proved")?; }
        Ok(fixed && obstructed)
    }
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
            || theta.receiving_law(self.ring).is_some_and(|law|law.receiving_release.is_some())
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
                let candidate_work_start = locked(&work)?.reading.row_products;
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
                        let mut refusal = match &error {
                            HnnError::ConstitutionBudget { .. } => {
                                ReceivingPrecisionActionRefusal::MaterialBudget
                            }
                            HnnError::Unadmitted {
                                reason: PREVIEW_CAP | WORK_CAP,
                            } => ReceivingPrecisionActionRefusal::PreviewWork,
                            HnnError::Unadmitted { reason: BITS_CAP } => {
                                ReceivingPrecisionActionRefusal::BitWorkspace
                            }
                            HnnError::Unadmitted { reason: FIXED_TAIL } => {
                                ReceivingPrecisionActionRefusal::NoncontractiveFixedCell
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
                        // An exact tail refusal has an actual attempted eta and
                        // complete native/represented displacement. It has NO
                        // admitted certificate, joint reading or successor reread.
                        let tail = if refusal == ReceivingPrecisionActionRefusal::NoncontractiveFixedCell {
                            locked(&endpoint.trace)?.clone()
                        } else { None };
                        let (eta, map_mesh, delta, precision_delta, normal_precision_product, wide) =
                            if let Some(trace) = tail {
                                (trace.eta, match cell { ReceivingPrecisionCell::Fixed(q) => q, _ => native_mesh },
                                    matrix_difference(&trace.selected, baseline.map())?,
                                    trace.precision_delta, trace.normal_product, trace.wide)
                            } else {
                                (Rat::zero(), native_mesh, zero.clone(), zero.clone(), zero, 0)
                            };
                        let retained_bits = if refusal == ReceivingPrecisionActionRefusal::NoncontractiveFixedCell {
                            let payload = tail_audit_bits(&eta, map_mesh,
                                [&delta, &precision_delta, &normal_precision_product])?;
                            let retained = locked(&work)?.retain(payload);
                            match retained {
                                Ok(()) => {},
                                Err(HnnError::Unadmitted {reason:BITS_CAP}) => {
                                    // Actual attempted audit retention exceeded this
                                    // declared population: stop the family honestly.
                                    // No successor is admitted or published.
                                    refusal = ReceivingPrecisionActionRefusal::BitWorkspace;
                                    locked(&work)?.reading.hold = Some(refusal.clone());
                                },
                                Err(error) => return Err(error),
                            }
                            payload
                        } else { 0 };
                        let attempted_work = locked(&work)?.reading.row_products - candidate_work_start;
                        locked(&work)?
                            .reading
                            .candidates
                            .push(ReceivingPrecisionActionCandidate {
                                cell,
                                prior_moving: side == 0,
                                eta,
                                map_mesh,
                                delta,
                                precision_delta,
                                normal_precision_product,
                                pairings: Vec::new(),
                                certificate: None,
                                joint: None,
                                code: None,
                                phase: None,
                                description_series: Vec::new(),
                                complete_price: None,
                                retained_bits,
                                row_products: attempted_work,
                                wide_bits_peak: wide,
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
