//! Admitted strain is the standing's position and its existing carried remainder.
//! No sum of refused requests is retained. One exact joint endpoint either keeps
//! every reached lobe, or is offered once to the original comparison's lock.
//! Refs #73, #62: the finite local-response composition theorem remains owed.

use super::*;
use crate::ratio::integer;

impl Constitution {
    pub(super) fn admit_local_resonator_d(
        &self,
        next: &mut Self,
        readings: &mut [LocalFamilyResponse],
        strokes: &mut BTreeMap<Locus, BudgetedCarry>,
        prepared_moved: &BTreeMap<Locus, bool>,
        field: &Field,
        current: &Current,
        held: Option<&crate::hnn::word::EndChange>,
    ) -> Result<Vec<LocalResonatorWork>, HnnError> {
        let mut work = Vec::new();
        for read in readings
            .iter_mut()
            .filter(|r| r.family == Family::Resonator(2) && r.applied_step.is_positive())
        {
            let Locus::Resonator(ring) = read.locus else {
                return refuse("a D gain belongs to its resonator");
            };
            let mut storage_work = None;
            let attempt = (|| {
                let old = self.rings[ring]
                    .resonator
                    .as_ref()
                    .ok_or(HnnError::Lattice { locus: read.locus })?;
                let new = next.rings[ring]
                    .resonator
                    .as_ref()
                    .ok_or(HnnError::Lattice { locus: read.locus })?;
                if new.pump().is_some()
                    || new.saturation().is_some()
                    || old
                        .gains()
                        .iter()
                        .zip(new.gains())
                        .enumerate()
                        .any(|(i, (a, b))| i != 2 && a != b)
                    || crate::ratio::linear::inertia::inertia(&crate::hnn::contact::symmetric(
                        new.forms().1,
                    )?)
                    .negative
                        != 0
                {
                    return refuse(
                        "local D admission keeps a time-invariant passive unsaturated storage law",
                    );
                }
                new.certify(
                    ring,
                    next.rings[ring]
                        .resonator_step
                        .as_ref()
                        .ok_or(HnnError::Lattice { locus: read.locus })?,
                )?;
                let mut before_d = next.clone();
                before_d.rings[ring].resonator = Some(old.clone());
                let before = crate::hnn::word::PowerForm::read(field, &before_d, current)?;
                let after = crate::hnn::word::PowerForm::read(field, next, current)?;
                let actual_work = before.deposition_work(
                    &after,
                    held.ok_or(HnnError::Unadmitted {
                        reason: "D admission reads the actual canonical held continuation",
                    })?,
                )?;
                storage_work = Some(actual_work.clone());
                if !actual_work.is_zero() {
                    return refuse("local D admission changes no storage at its held point");
                }
                Ok(())
            })();
            let disposition = if attempt.is_err() {
                // Only the D action is reflected. Its attained normalization remains.
                next.rings[ring].resonator = self.rings[ring].resonator.clone();
                let key = (read.locus, Carrier::Resonator(2));
                next.carries.remove(&key);
                if let Some(old) = self.carries.get(&key) {
                    next.carries.insert(key, old.clone());
                }
                if let Some(stroke) = strokes.get_mut(&read.locus) {
                    stroke
                        .staged
                        .retain(|(c, _), _| *c != Carrier::Resonator(2));
                    stroke.moved = prepared_moved.get(&read.locus).copied().unwrap_or(false);
                }
                read.applied_step = Rat::zero();
                LocalResponseDisposition::Reflected {
                    reason: "the passive D endpoint failed its actual phase, storage or held-work admission",
                }
            } else if strokes
                .get(&read.locus)
                .is_some_and(|s| s.backtracks().iter().any(|b| b.family == 2))
            {
                // The existing positive-domain midpoint is an admitted partial move;
                // its excess is reflected and its exact backtrack is reported.
                LocalResponseDisposition::Reflected {
                    reason: "the D request exceeded its positive domain; the native midpoint landed",
                }
            } else {
                LocalResponseDisposition::Applied
            };
            read.disposition = disposition.clone();
            work.push(LocalResonatorWork {
                ring,
                storage_work,
                disposition,
            });
        }
        Ok(work)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LocalStandingDecision {
    Loaded,
    Held,
    Turned,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LocalStandingReading {
    pub crossings: Vec<(usize, usize)>,
    pub decision: LocalStandingDecision,
    pub load_fraction: Rat,
    pub endpoint_evaluations: u64,
    pub held_code: Option<ExactInterval>,
    pub turned_code: Option<ExactInterval>,
    pub held_phase: Option<Rat>,
    pub turned_phase: Option<Rat>,
    pub refusal: Option<String>,
    pub same_target_rereads: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct StandingEndpoint {
    ring: usize,
    standing: Vec<Rat>,
    carry: Carry,
    stroke: BudgetedCarry,
    additional_stepped: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct StandingProposal {
    endpoints: Vec<StandingEndpoint>,
    replaced_stepped: u64,
}

impl Constitution {
    /// The complete request is read first. If it crosses, derive ONE common
    /// joint-ray load fraction from the actual chart, carried position and split
    /// enclosure. An exact landed check remains authoritative, including ties.
    /// A failed enclosure endpoint keeps the old admitted position; no search.
    pub(super) fn load_local_standings(
        &self,
        next: &mut Self,
        readings: &mut [LocalFamilyResponse],
        strokes: &mut BTreeMap<Locus, BudgetedCarry>,
        reach: Option<&Reach>,
    ) -> Result<(Option<LocalStandingReading>, Option<StandingProposal>), HnnError> {
        let trial = |fraction: &Rat| -> Result<Vec<StandingEndpoint>, HnnError> {
            let mut endpoints = Vec::new();
            for read in readings.iter().filter(|r| r.family == Family::Standing) {
                let Locus::Standing(ring) = read.locus else {
                    return refuse("a standing response belongs to its declared ring");
                };
                let delta = read
                    .requested_delta
                    .iter()
                    .map(|d| d * fraction)
                    .collect::<Vec<_>>();
                if delta.iter().all(Rat::is_zero) {
                    continue;
                }
                let mut standing = self.rings[ring].standing.clone();
                let mut carry = self
                    .carries
                    .get(&(read.locus, Carrier::Standing))
                    .cloned()
                    .unwrap_or_default();
                let mut stroke = strokes
                    .get(&read.locus)
                    .cloned()
                    .ok_or(HnnError::Lattice { locus: read.locus })?;
                let before_steps = stroke.stepped();
                carry.deposit_all(&mut stroke, Carrier::Standing, &mut standing, &delta);
                endpoints.push(StandingEndpoint {
                    ring,
                    standing,
                    carry,
                    additional_stepped: stroke
                        .stepped()
                        .checked_sub(before_steps)
                        .ok_or(HnnError::CountOverflow)?,
                    stroke,
                });
            }
            Ok(endpoints)
        };
        let full = trial(&Rat::one())?;
        if full.is_empty() {
            return Ok((None, None));
        }
        let old: Vec<_> = self.rings.iter().map(|r| r.standing.as_slice()).collect();
        let before = self.lock.contrast(&old);
        let offered = |endpoints: &[StandingEndpoint]| {
            let mut new = old.clone();
            for end in endpoints {
                new[end.ring] = &end.standing;
            }
            crossings(&before, &self.lock.contrast(&new))
                .into_iter()
                .filter(|&(r, _)| reach.is_none_or(|reach| reach.reads_ring(r)))
                .collect::<Vec<_>>()
        };
        let full_crossings = offered(&full);
        let mut fraction = Rat::one();
        let mut evaluations = 1;
        let mut held = Vec::new();
        if !full_crossings.is_empty() {
            // Nearest fine then nearest coarse: |r_new + e| <= (u+f)/2.
            // Equality CAN be attained at upward ties. The exact check below,
            // rather than a strict enclosure claim, owns the boundary decision.
            for (r, rows) in self.lock.rows.iter().enumerate() {
                if reach.is_some_and(|reach| !reach.reads_ring(r)) {
                    continue;
                }
                for (rho, row) in rows.iter().enumerate() {
                    let sign = if before[r][rho].is_negative() {
                        -Rat::one()
                    } else {
                        Rat::one()
                    };
                    let mut represented = before[r][rho].clone();
                    let mut drift = Rat::zero();
                    let mut rounding = Rat::zero();
                    for (g, j, w) in row {
                        let Some(read) = readings.iter().find(|read| {
                            read.locus == Locus::Standing(*g) && read.family == Family::Standing
                        }) else {
                            continue;
                        };
                        let d = &read.requested_delta[*j];
                        if d.is_zero() {
                            continue;
                        }
                        let remainder = self
                            .carries
                            .get(&(read.locus, Carrier::Standing))
                            .map_or_else(Rat::zero, |c| c.remainder(*j));
                        represented += w * remainder;
                        drift += w * d;
                        let at = strokes
                            .get(&read.locus)
                            .ok_or(HnnError::Lattice { locus: read.locus })?;
                        let fine = Lattice::new(
                            at.lattice
                                .exponent()
                                .checked_add(at.precision())
                                .ok_or(HnnError::CountOverflow)?,
                        )
                        .unit();
                        rounding += w.abs() * (at.lattice.unit() + fine) / integer(2);
                    }
                    let approach = -&sign * drift;
                    if approach.is_positive() {
                        let room = &sign * represented - rounding;
                        fraction = fraction.min((room / approach).max(Rat::zero()));
                    }
                }
            }
            if fraction.is_positive() && fraction < Rat::one() {
                held = trial(&fraction)?;
                evaluations += 1;
                if !offered(&held).is_empty() {
                    fraction = Rat::zero();
                    held.clear();
                }
            } else {
                fraction = Rat::zero();
            }
        }
        let load = if full_crossings.is_empty() {
            &full
        } else {
            &held
        };
        let replaced_stepped = load.iter().map(|e| e.additional_stepped).sum();
        let load_proposal = StandingProposal {
            endpoints: load.clone(),
            replaced_stepped: 0,
        };
        next.apply_local_standings(&load_proposal);
        for end in load {
            strokes.insert(Locus::Standing(end.ring), end.stroke.clone());
        }
        for read in readings.iter_mut().filter(|r| r.family == Family::Standing) {
            read.applied_step = &read.requested_step * &fraction;
            read.disposition = if full_crossings.is_empty() {
                LocalResponseDisposition::Applied
            } else {
                LocalResponseDisposition::Reflected {
                    reason: "the standing load stays in its lobe; overflow awaits the original lock comparison",
                }
            };
        }
        let reading = LocalStandingReading {
            crossings: full_crossings.clone(),
            decision: if full_crossings.is_empty() {
                LocalStandingDecision::Loaded
            } else {
                LocalStandingDecision::Held
            },
            load_fraction: fraction,
            endpoint_evaluations: evaluations,
            held_code: None,
            turned_code: None,
            held_phase: None,
            turned_phase: None,
            refusal: None,
            same_target_rereads: 0,
        };
        let proposal = (!full_crossings.is_empty()).then_some(StandingProposal {
            endpoints: full,
            replaced_stepped,
        });
        Ok((Some(reading), proposal))
    }

    fn apply_local_standings(&mut self, proposal: &StandingProposal) {
        for end in &proposal.endpoints {
            let locus = Locus::Standing(end.ring);
            self.rings[end.ring].standing = end.standing.clone();
            self.carries.remove(&(locus, Carrier::Standing));
            if !end.carry.0.is_empty() {
                self.carries
                    .insert((locus, Carrier::Standing), end.carry.clone());
            }
            if end.stroke.moved() {
                self.clocks.insert(locus, end.stroke.clock());
            }
        }
    }

    /// Detached endpoint at the ALREADY selected ordinary commit. Only the
    /// original Reference comparison may authorize publishing this endpoint.
    pub(crate) fn local_standing_endpoint(
        &self,
        proposal: &StandingProposal,
    ) -> Result<Self, HnnError> {
        for end in &proposal.endpoints {
            if self.released.contains(&Locus::Standing(end.ring)) {
                return Err(HnnError::ReleasedLocus {
                    locus: Locus::Standing(end.ring),
                });
            }
        }
        let mut next = self.clone();
        next.apply_local_standings(proposal);
        Ok(next)
    }

    pub(crate) fn read_admitted_standing_endpoint(
        &self,
        original: &Self,
        response: &mut ConstitutiveResponseReading,
        proposal: &StandingProposal,
    ) -> Result<(), HnnError> {
        for read in response
            .families
            .iter_mut()
            .filter(|r| r.family == Family::Standing)
        {
            read.applied_step = read.requested_step.clone();
            read.disposition = LocalResponseDisposition::Applied;
            read.actual_delta = self
                .local_values(read.locus, read.family)?
                .iter()
                .zip(original.local_values(read.locus, read.family)?)
                .map(|(a, b)| a - b)
                .collect();
        }
        response
            .released
            .retain(|(_, c, ..)| *c != Carrier::Standing);
        response.stepped = response
            .stepped
            .checked_sub(proposal.replaced_stepped)
            .ok_or(HnnError::CountOverflow)?;
        for end in &proposal.endpoints {
            response.stepped = response
                .stepped
                .checked_add(end.additional_stepped)
                .ok_or(HnnError::CountOverflow)?;
            response.released.extend(
                end.stroke
                    .released()
                    .into_iter()
                    .filter(|(c, ..)| *c == Carrier::Standing)
                    .map(|(c, i, r)| (Locus::Standing(end.ring), c, i, r)),
            );
        }
        response.carries = self.carried_remainders();
        response.bits = self.exact_bits();
        response.vanished.retain(|(_, f)| *f != Family::Standing);
        for read in response
            .families
            .iter()
            .filter(|r| r.family == Family::Standing)
        {
            if !read.applied_step.is_zero()
                && !read.quadrance.is_zero()
                && read.actual_delta.iter().all(Rat::is_zero)
            {
                response.vanished.push((read.locus, read.family));
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests;
