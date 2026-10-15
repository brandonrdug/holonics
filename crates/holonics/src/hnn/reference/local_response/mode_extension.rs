//! One separately certified finite passive extension AFTER the original native
//! response has selected its ordinary successor. One staged comparison, one commit.
//! Old-law response evidence is never relabelled as a new-law joint witness.

use super::*;
use crate::hnn::reference::{ArrivedRatio, ReachedModeClosure};
use crate::ratio::linear::inertia::inertia;

/// Actual packed storage reserved at the exterior for the complete contemporary
/// physics declaration. The total code is checked, not a repeatedly free delta.
#[derive(Debug)]
pub struct DeclarationReserve {
    bits: u64,
    packed: Vec<u8>,
    used: u64,
}

impl DeclarationReserve {
    pub fn allocate(bits: u64) -> Result<Self, HnnError> {
        let bytes = usize::try_from(bits.checked_add(7).ok_or(HnnError::CountOverflow)? / 8)
            .map_err(|_| HnnError::CountOverflow)?;
        let mut packed = Vec::new();
        packed
            .try_reserve_exact(bytes)
            .map_err(|_| HnnError::Unadmitted {
                reason: "the declared physical description reserve is actually allocated",
            })?;
        packed.resize(bytes, 0);
        Ok(Self {
            bits,
            packed,
            used: 0,
        })
    }
    pub fn capacity_bits(&self) -> u64 {
        self.bits
    }
    pub fn allocated_bytes(&self) -> usize {
        self.packed.len()
    }
    pub fn used_bits(&self) -> u64 {
        self.used
    }
    fn publish(&mut self, code: &[bool]) {
        self.packed.fill(0);
        for (i, &bit) in code.iter().enumerate() {
            if bit {
                self.packed[i / 8] |= 1 << (i % 8);
            }
        }
        self.used = code.len() as u64;
    }
}

/// Both full native readings remain available as the receiver's series, with
/// their own phase frames. The booleans are decisions, not collapsed scores.
#[derive(Clone, Debug)]
pub struct ModeBirthGate {
    pub ordinary: ArrivedReading,
    pub extended: ArrivedReading,
    pub code_certified: bool,
    pub phase_certified: bool,
    pub reading_identity: bool,
}

#[derive(Debug)]
pub struct ModeBirthReceipt {
    pub ring: usize,
    pub added_state_coordinates: usize,
    pub observable_dimension: usize,
    pub ordinary_commit: u64,
    pub published_commit: u64,
    /// Point/old-state embedding work; never a uniform bound on new axes.
    pub onset_work: Rat,
    pub new_amplitude_scope: Option<Rat>,
    pub ordinary_material_identity: u128,
    pub extended_material_identity: u128,
    pub declaration_before_bits: u64,
    pub declaration_after_bits: u64,
    pub declaration_capacity_bits: u64,
    pub retained_mutable_bits: u64,
    pub mutable_budget: u64,
    pub complete_resident_bits: u64,
    pub controller_budget: u64,
    pub gate: ModeBirthGate,
    pub admission_ns: u128,
}

#[derive(Debug)]
pub enum ModeBirthOutcome {
    Admitted(ModeBirthReceipt),
    Held {
        ring: usize,
        reason: HnnError,
        gate: Option<ModeBirthGate>,
        admission_ns: u128,
    },
}

#[derive(Debug)]
pub struct ModeBirthReturn<R> {
    /// The original response witness remains scoped to the original law/factor.
    pub ordinary: LocalResponseReturn<R>,
    pub birth: ModeBirthOutcome,
}

fn absent(carry: &ReceptionCarry, ring: usize) -> bool {
    carry.change.resonators.get(ring) == Some(&None)
        && carry.change.resonator_phases.get(ring) == Some(&None)
        && carry.resonator_momenta.get(ring) == Some(&None)
}

fn same_code_reading(a: &ArrivedReading, b: &ArrivedReading) -> bool {
    // The extension constructor changes no tree/population/source/target law.
    // Gauge identity therefore fixes the SAME retained population code algebra.
    match (&a.ratio, &b.ratio) {
        (ArrivedRatio::Categorical(a), ArrivedRatio::Categorical(b)) => {
            crate::hnn::word::continuation::reading_identity(a, b)
        }
        _ => false,
    }
}

impl<'r, R> PreparedLocalResponsePublication<'r, R> {
    fn extend_mode(
        mut self,
        reference: &Reference,
        candidate: &ReachedModeClosure,
        reserve: &DeclarationReserve,
    ) -> Result<(Self, ModeBirthOutcome, Option<Vec<bool>>), HnnError> {
        // Issuance failures refuse the whole request before publication. A valid
        // request's structural/finite/resource refusal keeps ordinary learning.
        self.owner.admit_exact_current()?;
        candidate.port().admits(self.owner)?;
        if candidate.port().staged() != self.staged {
            return Err(HnnError::Unadmitted {
                reason: "a mode action consumes its own original staged comparison",
            });
        }
        let ring = candidate.port().ring();
        let locus = Locus::Resonator(ring);
        let start = Instant::now();
        let mut gate = None;
        let attempt = (|| {
            let refuse = |reason| HnnError::Unadmitted { reason };
            let field = &self.owner.field;
            let material = candidate.candidate();
            if self.next.ring_resonator(ring).is_some()
                || self.next.released().contains(&locus)
                || !self.owner.retention().contains(&locus)
                || material.width() != field.ring(ring).width()
                || material.pump().is_some()
                || material.saturation().is_some()
            {
                return Err(refuse(
                    "the first mode action is an absent retained same-width unpumped unsaturated native load",
                ));
            }
            if inertia(&crate::hnn::contact::symmetric(material.forms().1)?).negative != 0 {
                return Err(refuse(
                    "the explicit native mode is certified passive by exact stiffness inertia",
                ));
            }
            let carry = self.owner.carried.as_ref().ok_or_else(|| {
                refuse("the bounded mode action continues a genuine native carried point")
            })?;
            if !absent(carry, ring)
                || self.owner.constitution.clock(locus) != 0
                || self
                    .owner
                    .constitution
                    .carried_remainders()
                    .iter()
                    .any(|(l, _, _, _)| *l == locus)
            {
                return Err(refuse(
                    "new state, momentum, phase and carried material are genuinely absent",
                ));
            }
            let arrived = self.owner.arrived.as_ref().ok_or_else(|| {
                refuse("the mode action keeps its original actual arrived comparison")
            })?;
            if arrived.recorded.is_some() || arrived.comparison.is_paired() {
                return Err(refuse(
                    "the first mode action admits an ordinary unrecorded categorical comparison",
                ));
            }
            if let WordOpening::Received { carry, absorption } = &arrived.opening
                && (!absent(carry, ring) || *absorption != Absorption::Nothing)
            {
                return Err(refuse(
                    "the original issued passage has a genuinely absent candidate interior at its own clock",
                ));
            }
            let before_code = self.next.describe_physics();
            let next = self
                .next
                .clone()
                .with_ring_resonator(field, ring, material.clone())?;
            let declaration = next.describe_physics();
            let declaration_bits =
                u64::try_from(declaration.len()).map_err(|_| HnnError::CountOverflow)?;
            if declaration_bits > reserve.bits {
                return Err(refuse(
                    "the complete exact physical declaration exceeds its actual reserved allocation",
                ));
            }
            let retained = self.owner.retention();
            let mutable = next.bits_within(&retained);
            if mutable > next.budget() {
                return Err(HnnError::ConstitutionBudget {
                    bits: mutable,
                    budget: next.budget(),
                    commit: next.commit(),
                    loci: vec![locus],
                });
            }
            let before_form = PowerForm::read(field, &self.next, &self.owner.current)?;
            let after_form = PowerForm::read(field, &next, &self.owner.current)?;
            let onset_work = before_form.deposition_work(&after_form, &carry.change)?;
            if !onset_work.is_zero() {
                return Err(refuse(
                    "the newly absent native mode adds exactly zero storage at publication",
                ));
            }
            // Recompute actual final-law physical/clock/operand scopes. No old
            // amplitude or uniform storage statement is transported to new axes.
            field.holarchy(&next)?;
            after_form.opening(field, carry)?;
            let mut final_charts = self.charts.clone();
            let operands =
                Operands::at_cut_charted(field, &next, &self.owner.current, &mut final_charts)?;
            let new_amplitude_scope = next.amplitude()?;

            // Independent complete reads of the SAME original issued passage.
            // They mint no teacher, gradient or second staged comparison.
            let mut ordinary_charts = self.charts.clone();
            let ordinary = arrived.reread(field, &self.next, &mut ordinary_charts)?;
            let extended = arrived.reread(field, &next, &mut final_charts)?;
            let identity = same_code_reading(&ordinary.reading, &extended.reading);
            let code_ok = extended.reading.code.upper <= ordinary.reading.code.lower || identity;
            let phase_ok = extended.reading.ratio.excess() <= ordinary.reading.ratio.excess();
            let decision = ModeBirthGate {
                ordinary: ordinary.reading.clone(),
                extended: extended.reading.clone(),
                code_certified: code_ok,
                phase_certified: phase_ok,
                reading_identity: identity,
            };
            gate = Some(decision.clone());
            if !code_ok || !phase_ok {
                return Err(refuse(
                    "the final-law code and complete phase excess are not both certified no worse",
                ));
            }
            let mut tally = self.tally.clone();
            tally.read(&operands.charts());
            tally.read(&ordinary.readings);
            tally.read(&extended.readings);
            let slot = self
                .owner
                .staged
                .get(&self.staged)
                .expect("prepared staged comparison");
            let consumed = slot
                .deposit
                .bits()
                // The same staged owner now carries its current cold-resume
                // operands; publication consumes those alongside its deposit.
                .checked_add(slot.capture_resume.as_ref().map_or(0, PendingSlot::bits))
                .ok_or(HnnError::CountOverflow)?
                .checked_add(
                    slot.consolidation
                        .as_ref()
                        .map_or(0, consolidation::ConsolidationWitness::bits),
                )
                .ok_or(HnnError::CountOverflow)?;
            let base = self
                .owner
                .state_bits()
                .checked_sub(self.owner.constitution.exact_bits())
                .and_then(|v| v.checked_sub(self.owner.charts.bits()))
                .and_then(|v| v.checked_sub(consumed))
                .ok_or(HnnError::CountOverflow)?;
            let state_bits = base
                .checked_add(next.exact_bits())
                .and_then(|v| v.checked_add(final_charts.bits()))
                .ok_or(HnnError::CountOverflow)?;
            if state_bits > reference.budget {
                return Err(refuse(
                    "the complete native current, carry, material and final charts fit the declared controller capacity",
                ));
            }
            let mut ledger = self.before_ledger.clone();
            ledger.deposit(extended.reading.code.clone())?;
            let receipt = ModeBirthReceipt {
                ring,
                added_state_coordinates: material
                    .width()
                    .checked_mul(2)
                    .ok_or(HnnError::CountOverflow)?,
                observable_dimension: candidate.closure().dimension(),
                ordinary_commit: self.next.commit(),
                published_commit: next.commit(),
                onset_work,
                new_amplitude_scope,
                ordinary_material_identity: self.next.material_identity(),
                extended_material_identity: next.material_identity(),
                declaration_before_bits: u64::try_from(before_code.len())
                    .map_err(|_| HnnError::CountOverflow)?,
                declaration_after_bits: declaration_bits,
                declaration_capacity_bits: reserve.bits,
                retained_mutable_bits: mutable,
                mutable_budget: next.budget(),
                complete_resident_bits: state_bits,
                controller_budget: reference.budget,
                gate: decision,
                admission_ns: start.elapsed().as_nanos(),
            };
            Ok((next, final_charts, tally, ledger, declaration, receipt))
        })();
        match attempt {
            Ok((next, charts, tally, ledger, declaration, receipt)) => {
                self.next = next;
                self.charts = charts;
                self.tally = tally;
                self.missing_ledger = ledger;
                self.deposited += start.elapsed();
                Ok((self, ModeBirthOutcome::Admitted(receipt), Some(declaration)))
            }
            Err(reason) => Ok((
                self,
                ModeBirthOutcome::Held {
                    ring,
                    reason,
                    gate,
                    admission_ns: start.elapsed().as_nanos(),
                },
                None,
            )),
        }
    }
}

impl Reference {
    /// Same original native response and optional confidence policy, followed
    /// by one separately admitted passive mode action. A held extension commits
    /// EXACTLY the ordinary prepared successor and consumes the comparison once.
    pub fn respond_locally_with_reached_mode_realized(
        &self,
        resident: &mut Resident,
        candidate: &ReachedModeClosure,
        law: &crate::hnn::constitution::response::LocalResponseLaw,
        consolidate: bool,
        audit: LocalResponseAuditRequest,
        reserve: &mut DeclarationReserve,
        arithmetic: &mut dyn crate::hnn::constitution::response::realization::LocalResponseArithmetic,
    ) -> Result<
        ModeBirthReturn<crate::hnn::constitution::response::ConstitutiveResponseReading>,
        HnnError,
    > {
        candidate.port().admits(resident)?;
        let staged = candidate.port().staged();
        let prepared = if consolidate {
            self.prepare_local_response_consolidating_realized(resident, staged, law, arithmetic)?
        } else {
            self.prepare_local_response_realized(resident, staged, law, arithmetic)?
        };
        let (prepared, birth, declaration) = prepared.extend_mode(self, candidate, reserve)?;
        let ordinary = prepared.commit(audit);
        if let Some(code) = declaration {
            reserve.publish(&code);
        }
        Ok(ModeBirthReturn { ordinary, birth })
    }
}
