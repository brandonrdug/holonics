//! A declared local material response, applied once through the native numerical law.
//!
//! [agent-inferred] In each prepared material chart let q = <D,M'D>, L > 0 and rho >= 0.
//! eta = 4 rho L / (4 L + rho² q) gives q eta² <= L, since (1-t)² >= 0 for
//! t = rho² q/(4 L). This bounds the requested metric displacement. It is not a
//! station-score certificate, a stability theorem, or a bound on a landed lattice point
//! without its old/new carry. Each normal law still applies its phase and prior action.
//!
//! The first scope keeps discontinuous standing/loaded-gain actions fixed, receives their
//! statistics, and reports that disposition. C/K cross at the actual held u and p=Cw.
//! A positive-work or unsupported storage crossing reflects that contact's C/K response;
//! its original factors and factor carries remain, while attained statistics are absorbed.
//! No rejected physical displacement is put in the arithmetic remainder. Other active
//! port responses retain their native constitutive meaning; no whole-field passivity claim
//! follows from the zero-supply C/K interface.

use super::*;
use crate::hnn::field::Current;
use crate::hnn::reference::NativeHeldContext;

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
        if quadrance.is_negative() || (quadrance.is_zero() && nonzero) {
            return refuse(
                "a nonzero local response has a positive actual prepared metric quadrance",
            );
        }
        if !nonzero {
            return Ok(Rat::zero());
        }
        let four_l = rat(4, 1) * &self.excursion_squared;
        Ok(&self.mobility * &four_l / (&four_l + &self.mobility * &self.mobility * quadrance))
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LocalResponseDisposition {
    Applied,
    /// Only the normalization/statistics advance in this first continuous response scope.
    StatisticsOnly,
    Reflected {
        reason: &'static str,
    },
}

/// Requested rates and actual raw displacement are deliberately separate readings.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LocalFamilyResponse {
    pub locus: Locus,
    pub family: Family,
    pub quadrance: Rat,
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

/// Contemporary arithmetic and material readings. No CertifiedStep or JointReading is issued.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConstitutiveResponseReading {
    pub law: LocalResponseLaw,
    pub families: Vec<LocalFamilyResponse>,
    pub material_work: Vec<LocalMaterialWork>,
    pub commit: u64,
    pub bits: u64,
    pub budget: u64,
    pub loci: Vec<Locus>,
    pub stepped: u64,
    pub charts: Vec<(Locus, ChartReading)>,
    pub released: Vec<(Locus, Carrier, usize, Rat)>,
    pub carry_before: Vec<(Locus, Carrier, usize, Rat)>,
    pub carries: Vec<(Locus, Carrier, usize, Rat)>,
    pub landmarks: u64,
    pub receiving: u64,
    pub storage_growth: Rat,
}

fn refuse<T>(reason: &'static str) -> Result<T, HnnError> {
    Err(HnnError::Unadmitted { reason })
}

impl Constitution {
    /// Candidate arithmetic only. The consuming Resident checks its immutable comparison,
    /// issuer, current/source and held context, then prepares its whole publication before writing.
    pub(crate) fn respond_locally(
        &self,
        deposit: &Deposit,
        retained: &BTreeSet<Locus>,
        held: &NativeHeldContext<'_>,
        law: &LocalResponseLaw,
    ) -> Result<(Self, ConstitutiveResponseReading), HnnError> {
        self.local_response_on(
            deposit,
            retained,
            held.field(),
            held.current(),
            held.carry(),
            law,
        )
    }

    fn local_response_on(
        &self,
        deposit: &Deposit,
        retained: &BTreeSet<Locus>,
        field: &Field,
        current: &Current,
        carry: Option<&ReceptionCarry>,
        law: &LocalResponseLaw,
    ) -> Result<(Self, ConstitutiveResponseReading), HnnError> {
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
        let mut materials = LocusMaterial::split(&mut next.rings, &mut next.contacts, &groups);
        let mut strokes = BTreeMap::new();
        let mut readings = Vec::new();
        let mut charts = Vec::new();
        let mut prepared_moved = BTreeMap::new();
        // The same two passes as certified deposition, with an exact local rate between them.
        // No station reread, certificate search, candidate halving or second material pass occurs.
        for (locus, steps) in &groups {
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
            let prepared = self
                .prepare_at(*locus, steps, material.as_mut(), &mut carries)
                .map_err(|(_, e)| e)?;
            prepared_moved.insert(
                *locus,
                prepared.stroke.as_ref().is_some_and(BudgetedCarry::moved),
            );
            let mut rates = BTreeMap::new();
            if let Some((_, _, Some(normal))) = &prepared.linear {
                let rows = normal.unit.to_rows();
                let n = normal.law.gram.len();
                if rows.iter().any(|row| row.len() != n)
                    || normal.law.gram.iter().any(|row| row.len() != n)
                {
                    return refuse(
                        "the actual normal direction and carried Gram have complete equal dimensions",
                    );
                }
                let q: Rat = rows
                    .iter()
                    .map(|row| {
                        (0..n)
                            .map(|i| {
                                (0..n)
                                    .map(|j| &row[i] * &normal.law.gram[i][j] * &row[j])
                                    .sum::<Rat>()
                            })
                            .sum::<Rat>()
                    })
                    .sum();
                let eta = law.rate(&q, rows.iter().flatten().any(|v| !v.is_zero()))?;
                rates.insert(Family::Map, eta.clone());
                readings.push(LocalFamilyResponse {
                    locus: *locus,
                    family: Family::Map,
                    quadrance: q,
                    requested_step: eta.clone(),
                    applied_step: eta.clone(),
                    requested_delta: rows.iter().flatten().map(|v| v * &eta).collect(),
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
                let entries: Vec<_> = step.gradient.entries().cloned().collect();
                let q = squared(&entries) / &factor.scale;
                let eta = law.rate(&q, entries.iter().any(|v| !v.is_zero()))?;
                let fixed = matches!(factor.family, Family::Standing | Family::Resonator(_));
                let applied = if fixed { Rat::zero() } else { eta.clone() };
                rates.insert(factor.family, applied.clone());
                readings.push(LocalFamilyResponse {
                    locus: *locus,
                    family: factor.family,
                    quadrance: q,
                    requested_step: eta.clone(),
                    applied_step: applied,
                    requested_delta: entries.iter().map(|g| g / &factor.scale * &eta).collect(),
                    disposition: if fixed {
                        LocalResponseDisposition::StatisticsOnly
                    } else {
                        LocalResponseDisposition::Applied
                    },
                    actual_delta: Vec::new(),
                });
            }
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
            next.carries.extend(carries);
            strokes.insert(*locus, stroke);
            charts.extend(read.into_iter().map(|read| (*locus, read)));
        }
        drop(materials);

        let mut work = Vec::new();
        let mut growth = Rat::zero();
        for contact in 0..next.contacts.len() {
            let old = &self.contacts[contact];
            let new = &next.contacts[contact];
            if old.storage == new.storage && old.stiffness == new.stiffness {
                continue;
            }
            let width = old.storage.rows();
            let (u, w, p) = match carry {
                Some(c) => {
                    let s = canonical
                        .as_ref()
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
            let bound = match (
                direct_growth(&old_c, &new_c)?,
                direct_growth(&gram(&old.stiffness)?, &gram(&new.stiffness)?)?,
            ) {
                (Some(c), Some(k)) => Some(c + k),
                _ => None,
            };
            let reason = match &capacitive {
                None => Some("the requested storage cannot hold the actual canonical momentum"),
                Some(c) if c + &stiffness > Rat::zero() => Some(
                    "the requested fixed-u/fixed-p C/K crossing needs positive undeclared material supply",
                ),
                _ if bound.is_none() => {
                    Some("the requested storage crossing has no supported direct growth bound")
                }
                _ => None,
            };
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
                growth += bound.expect("admitted bound");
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
        for (locus, stroke) in strokes {
            if stroke.moved() {
                next.clocks.insert(locus, stroke.clock());
            }
            stepped += stroke.stepped();
            released.extend(
                stroke
                    .released()
                    .into_iter()
                    .map(|(c, i, r)| (locus, c, i, r)),
            );
        }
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
        let reading = ConstitutiveResponseReading {
            law: law.clone(),
            families: readings,
            material_work: work,
            commit: next.commit,
            bits: next.exact_bits(),
            budget: self.budget,
            loci: deposit.loci(),
            stepped,
            charts,
            released,
            carry_before: self.carried_remainders(),
            carries: next.carried_remainders(),
            landmarks: deposit.landmarks().len() as u64,
            receiving: deposit.receiving().len() as u64,
            storage_growth: growth,
        };
        Ok((next, reading))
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
    fn local_factor_retains_exact_subcell_motion_without_a_fake_positive_landing() {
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
        assert_eq!(next.contacts[0].dissipation, theta.contacts[0].dissipation);
        let rate = &reading.families[0].applied_step / &next.contacts[0].scales[2];
        let before = theta
            .carries
            .get(&(Locus::Channel(0), Carrier::Factor(2)))
            .cloned()
            .unwrap_or_default();
        let after = next
            .carries
            .get(&(Locus::Channel(0), Carrier::Factor(2)))
            .unwrap();
        for (i, g) in gradient.entries().iter().enumerate() {
            assert_eq!(after.at(i), &rate * g + before.at(i));
        }
        assert!(reading.families[0].actual_delta.iter().all(Zero::is_zero));
        assert!(
            reading
                .released
                .iter()
                .all(|(l, c, ..)| *l != Locus::Channel(0) || *c != Carrier::Factor(2))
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
}
