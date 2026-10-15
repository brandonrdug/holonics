//! The lock consumes the SAME issued comparison as the ordinary local response.
//! An endpoint refusal keeps admitted strain and all ordinary reached learning.
//! Publication remains the existing single PreparedLocalResponsePublication commit.
//! Refs #73, #62: finite original-comparison composition formalization is owed.

use super::*;
use crate::hnn::constitution::response::{ConstitutiveResponseReading, LocalStandingDecision};

impl<'r> PreparedLocalResponsePublication<'r, ConstitutiveResponseReading> {
    pub(in crate::hnn::reference) fn admit_standing(
        mut self,
        reference: &Reference,
    ) -> Result<Self, HnnError> {
        let Some(proposal) = self.response.standing_proposal.take() else {
            return Ok(self);
        };
        let start = Instant::now();
        let mut gate = self.response.standing.take().ok_or(HnnError::Unadmitted {
            reason: "a finite standing proposal keeps its actual joint crossing reading",
        })?;
        let attempt = (|| {
            let field = &self.owner.field;
            let next = self.next.local_standing_endpoint(&proposal)?;
            let retained = self.owner.retention();
            if next.commit() != self.next.commit() || next.budget() != self.next.budget() {
                return Err(HnnError::Unadmitted {
                    reason: "the lock endpoint joins the existing one-commit response",
                });
            }
            let bits = next.bits_within(&retained);
            if bits > next.budget() {
                return Err(HnnError::ConstitutionBudget {
                    bits,
                    budget: next.budget(),
                    commit: next.commit(),
                    loci: gate
                        .crossings
                        .iter()
                        .map(|(r, _)| Locus::Standing(*r))
                        .collect(),
                });
            }
            field.holarchy(&next)?;
            if let Some(carry) = &self.owner.carried {
                PowerForm::read(field, &next, &self.owner.current)?.opening(field, carry)?;
            }
            let mut charts = self.charts.clone();
            let operands =
                Operands::at_cut_charted(field, &next, &self.owner.current, &mut charts)?;
            let arrived = self.owner.arrived.as_ref().ok_or(HnnError::Unadmitted {
                reason: "the lock rereads its original actual arrived comparison",
            })?;
            let mut held_charts = self.charts.clone();
            gate.same_target_rereads += 1;
            let held = arrived.reread(field, &self.next, &mut held_charts)?;
            gate.same_target_rereads += 1;
            let turned = arrived.reread(field, &next, &mut charts)?;
            gate.held_code = Some(held.reading.code.clone());
            gate.turned_code = Some(turned.reading.code.clone());
            gate.held_phase = Some(held.reading.ratio.excess());
            gate.turned_phase = Some(turned.reading.ratio.excess());
            // Preserve the actual legacy lock law. Phase is read and reported;
            // a new phase threshold or a score-weighted work supply is not added.
            if !crate::holon::deposition::strictly_better(&held.reading.code, &turned.reading.code)
            {
                return Err(HnnError::Unadmitted {
                    reason: "the original comparison does not certify a strictly better turned sheet",
                });
            }
            let slot = self
                .owner
                .staged
                .get(&self.staged)
                .expect("prepared original comparison");
            let consumed = slot
                .deposit
                .bits()
                .checked_add(slot.capture_resume.as_ref().map_or(0, PendingSlot::bits))
                .and_then(|b| {
                    b.checked_add(
                        slot.consolidation
                            .as_ref()
                            .map_or(0, consolidation::ConsolidationWitness::bits),
                    )
                })
                .ok_or(HnnError::CountOverflow)?;
            let state = self
                .owner
                .state_bits()
                .checked_sub(self.owner.constitution.exact_bits())
                .and_then(|b| b.checked_sub(self.owner.charts.bits()))
                .and_then(|b| b.checked_sub(consumed))
                .and_then(|b| b.checked_add(next.exact_bits()))
                .and_then(|b| b.checked_add(charts.bits()))
                .ok_or(HnnError::CountOverflow)?;
            if state > reference.budget {
                return Err(HnnError::Unadmitted {
                    reason: "the lock endpoint and whole native continuation exceed the declared controller budget",
                });
            }
            let mut response = self.response.clone();
            next.read_admitted_standing_endpoint(
                &self.owner.constitution,
                &mut response,
                &proposal,
            )?;
            let mut tally = self.tally.clone();
            tally.read(&operands.charts());
            tally.read(&held.readings);
            tally.read(&turned.readings);
            let mut ledger = self.before_ledger.clone();
            ledger.deposit(turned.reading.code)?;
            Ok((next, response, charts, tally, ledger))
        })();
        match attempt {
            Ok((next, response, charts, tally, ledger)) => {
                self.next = next;
                self.response = response;
                self.charts = charts;
                self.tally = tally;
                self.missing_ledger = ledger;
                gate.decision = LocalStandingDecision::Turned;
            }
            Err(reason) => {
                gate.refusal = Some(format!("{reason:?}"));
                // self.next remains the held ordinary successor, including prior strain.
            }
        }
        self.response.standing = Some(gate);
        self.deposited += start.elapsed();
        Ok(self)
    }
}

#[cfg(test)]
mod tests;
