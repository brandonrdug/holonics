//! A recorded pressure port and a participating World share one actual native passage.
//!
//! [agent-inferred; #73/#62] Port preparation/work is independent of an affine readout
//! derivative. The actual wave codec is nonlinear: only already located key states are
//! prospected here. Plural state fibres stay retained and refuse, without selecting a point.
//! The request selects a declared action through the common release owner; only the actual
//! post-step World face supplies correction. R is linear at these actual native anchors.
//! No contact, recording or World-policy derivative is supplied by this receiving-only return.
//! Recording/current/source/interior feedback and the World wave remainder continue together.

use super::*;
mod coupled;
pub use coupled::{CoupledRecordedWorldReception, CoupledRecordedWorldCommunication, CoupledReceivingPublication};
use crate::hnn::word::action::AppliedNativePortPreparation;
use crate::hnn::word::{
    RecordedDrive, RecordedReceivingReturn, RecordingCarry, SourceBoundaryCarry,
};

/// One prepared continuing pressure/World passage. Its complete native point and drive are
/// borrowed into the decision; a public old decision cannot be supplied for execution.
pub struct PreparedRecordedWorld<'r, 'f> {
    owner: &'r mut PhysicalReceiver<'f>,
    word: Word<'f>,
    preparation: NativePortPreparation,
    opening: crate::hnn::word::continuation::RecordedSourceOpeningReceipt,
    drive: RecordedDrive,
    chart: Encoded,
    receiver: usize,
}

#[derive(Debug)]
pub struct RecordedWorldComparison {
    pub returned: RecordedReceivingReturn,
    pub publication: Option<DepositReading>,
    pub receiving_before: ExactRatMatrix,
    pub receiving_after: ExactRatMatrix,
}

#[derive(Debug)]
pub struct RecordedWorldReception {
    pub opening: crate::hnn::word::continuation::RecordedSourceOpeningReceipt,
    pub preparation: PortPreparationReceipt,
    pub applied: AppliedNativePortPreparation,
    pub drive: RecordedDrive,
    pub encounter: Result<NativeEncounter, NativeEncounterFailure>,
    pub reads: Vec<StationRead>,
    pub balances: crate::hnn::word::kept::Kept<FieldBalance>,
    pub word: WordBalance,
    pub source_returns: Vec<SourceWaveReturn>,
    pub carry: ReceptionCarry,
    pub recording: RecordingCarry,
    pub boundary_carry: SourceBoundaryCarry,
    /// Refusal preserves the already acknowledged blind physical/recorded/World point.
    pub comparison: Result<Option<RecordedWorldComparison>, HnnError>,
}

#[derive(Debug)]
pub enum RecordedWorldConsequenceReturn {
    Held(WorldConsequenceDecision),
    Executed {
        decision: WorldConsequenceDecision,
        reception: RecordedWorldReception,
        observed: Option<FaceObservation>,
        fulfilled: Option<bool>,
    },
}

impl<'f> PhysicalReceiver<'f> {
    pub fn declared_recorded_world_steps(&self,receiver:&ReceiverDeclaration)->Result<usize,HnnError> {
        self.resident.admit_recorded_world_current()?;
        self.action_receiver_index(receiver)?;
        Ok(ReceivingPhases::declare(self.field,self.constitution(),self.current(),receiver)?.junction_steps())
    }

    /// Bind a World at a distinct nonloaded source port of the existing recorded medium.
    /// The caller must explicitly end any contact differential; no J/E is discarded here.
    pub fn bind_recorded_world(
        &mut self,
        world: BoundJointWorld,
        source_ring: usize,
    ) -> Result<(), HnnError> {
        self.resident
            .bind_recorded_participating_world(world, source_ring)
    }

    pub fn prepare_recorded_world<'r>(
        &'r mut self,
        chart: &Encoded,
        receiver: &ReceiverDeclaration,
        preparation: &PortPreparation,
        compared: &[bool],
        drive: RecordedDrive,
    ) -> Result<PreparedRecordedWorld<'r, 'f>, HnnError> {
        self.resident.admit_recorded_world_current()?;
        self.resident.admit_receiving_chart(chart)?;
        let receiver_index = self.action_receiver_index(receiver)?;
        let world = self.resident.participating_world().expect("admitted World");
        let boundary = world.source_boundary().expect("admitted wave fibre");
        if !chart.is_empty()
            || preparation.ring() != boundary.ring()
            || chart != world.common_chart()
        {
            return Err(HnnError::Unadmitted {
                reason: "the recorded World preparation binds its actual port and complete common chart",
            });
        }
        let source = self.resident.recorded_continuation_source_arc()?;
        let mut charts = self.resident.reception_charts();
        let mut prepared = self.resident.reception_prepared_operands();
        let (mut word, opening) = Word::continue_source_received_recorded_prepared(
            self.field,
            self.constitution(),
            self.current(),
            source,
            &mut charts,
            self.resident.carried().expect("admitted point"),
            self.resident.recording().expect("admitted recording"),
            &mut prepared,
        )?;
        word.restore_source_boundary(boundary)?;
        let phases =
            ReceivingPhases::declare(self.field, self.constitution(), self.current(), receiver)?;
        drive.admit(&mut word, phases.junction_steps())?;
        let native = word.native_port_preparation(preparation, &phases, compared)?;
        world.admit(
            chart,
            word.source_wave(preparation.ring())?,
            self.field.ring(preparation.ring()).admittance(),
            self.field.step(),
            word.opened_at(),
        )?;
        Ok(PreparedRecordedWorld {
            owner: self,
            word,
            preparation: native,
            opening,
            drive,
            chart: chart.clone(),
            receiver: receiver_index,
        })
    }
}

impl PreparedRecordedWorld<'_, '_> {
    pub fn preparation(&self) -> &NativePortPreparation {
        &self.preparation
    }
    pub fn recording(&self) -> Result<RecordingCarry, HnnError> {
        self.word.recording_carry()
    }
    pub fn ask_world_keys(&self, admitted: &AdmittedWaves) -> Result<WorldProbeDecision, HnnError> {
        if !admitted.declared_for_native(&self.preparation) {
            return Err(foreign_declaration());
        }
        let model = self.owner.world_model().ok_or(HnnError::Unadmitted {
            reason: "a recorded consequence consumes the current retained World family",
        })?;
        if model
            .states()
            .iter()
            .any(|state| matches!(state, KeyState::Held { .. }))
        {
            return Err(HnnError::Unadmitted {
                reason: "a recorded consequence retains and refuses unresolved held keys",
            });
        }
        let live: Vec<_> = model
            .states()
            .iter()
            .enumerate()
            .filter_map(|(key, state)| matches!(state, KeyState::Live(_)).then_some(key))
            .collect();
        if live.is_empty() {
            return Err(HnnError::Unadmitted {
                reason: "at least one compatible recorded World key",
            });
        }
        let station = self.preparation.station();
        let phases = self.preparation.phases();
        let mut outcomes = Vec::new();
        for control in admitted.controls() {
            let (word, _) = self.preparation.prepare(&self.word, control)?;
            let mut keys = Vec::new();
            for &key in &live {
                let prospect = model.recorded_coupled_prospect(
                    key,
                    &word,
                    self.preparation.preparation().ring(),
                    phases,
                    self.preparation.compared(),
                    &self.drive,
                )?;
                let (_, raw) = prospect.faces.iter().find(|(at, _)| *at == station).ok_or(
                    HnnError::Unadmitted {
                        reason: "every retained located key declares this actual World face",
                    },
                )?;
                if raw.len() != 2 * self.chart.classes() {
                    return Err(HnnError::Unadmitted {
                        reason: "the recorded key face occupies the complete receiving chart",
                    });
                }
                keys.push((
                    key,
                    Face::of_read(
                        &ReceivingRead::of_logits(raw.clone(), phases.grain()),
                        phases.grain(),
                    )?
                    .observation(),
                ));
            }
            outcomes.push(WorldProbeOutcome {
                control: control.clone(),
                keys,
                classes: Vec::new(),
            });
        }
        world_probe_decision(outcomes, station, live.len())
    }
    pub fn release_world_consequence(
        &self,
        admitted: &AdmittedWaves,
        requested: &FaceObservation,
    ) -> Result<WorldConsequenceDecision, HnnError> {
        world_consequence_decision(
            self.ask_world_keys(admitted)?,
            requested,
            self.preparation.phases().grain(),
            2 * self.chart.classes(),
            self.preparation.station(),
            |u| self.preparation.preparation_work(u),
        )
    }
    pub fn encounter_world_consequence(
        self,
        admitted: &AdmittedWaves,
        requested: &FaceObservation,
    ) -> Result<RecordedWorldConsequenceReturn, HnnError> {
        let decision = self.release_world_consequence(admitted, requested)?;
        let Some(control) = decision.control.as_ref() else {
            return Ok(RecordedWorldConsequenceReturn::Held(decision));
        };
        let station = self.preparation.station();
        let reception = self.encounter(admitted, control)?;
        let encounter = match &reception.encounter {
            Ok(e) => e,
            Err(e) => &e.partial,
        };
        let observed = encounter
            .observed()
            .get(station)
            .and_then(Option::as_ref)
            .map(Face::observation);
        let fulfilled = observed.as_ref().map(|actual| actual == requested);
        Ok(RecordedWorldConsequenceReturn::Executed {
            decision,
            reception,
            observed,
            fulfilled,
        })
    }

    /// A lawfully admitted control can execute without a model or request. Actual correction
    /// and model conditioning still use only the completed native World encounter.
    pub fn encounter(
        self,
        admitted: &AdmittedWaves,
        control: &[Rat],
    ) -> Result<RecordedWorldReception, HnnError> {
        if !admitted.declared_for_native(&self.preparation) || !admitted.contains(control) {
            return Err(foreign_declaration());
        }
        self.owner.resident.admit_recorded_world_current()?;
        let producing = self.owner.constitution().clone();
        let phases = self.preparation.phases().clone();
        let epochs: Vec<_> = phases.epochs().collect();
        let (mut word, preparation, applied) =
            self.preparation.apply(&self.word, control, &self.drive)?;
        let encounter = self
            .owner
            .resident
            .participating_world_mut()?
            .execute_recorded_word(
                &mut word,
                applied.ring(),
                phases.junction_steps(),
                &epochs,
                applied.compared(),
                phases.grain(),
                &self.drive,
            );
        self.owner
            .resident
            .absorb_world_encounter(match &encounter {
                Ok(e) => e,
                Err(e) => &e.partial,
            });
        // A pending acknowledgement already makes the World unavailable. Every escaped late
        // error also poisons it; disarm only after actual blind Resident publication below.
        let result = (|| {
            let carry = word.reception_end()?;
            let recording = word.recording_carry()?;
            let boundary_carry = word.source_boundary_carry(applied.ring())?;
            let world = self
                .owner
                .resident
                .participating_world()
                .expect("actual World");
            world.admit_boundary_candidate(&boundary_carry)?;
            let source = word.recorded_source_operand()?;
            let balance = WordBalance::of(&word.released()?);
            if !preparation.closes() || !balance.closes() || !word.field_record().closes() {
                return Err(HnnError::Unadmitted {
                    reason: "the actual recorded World and native codec close their separate work receipts",
                });
            }
            let reads = phases
                .epochs()
                .enumerate()
                .filter_map(|(station, crossing)| {
                    word.anchor(crossing, phases.ring()).map(|anchor| {
                        Ok(StationRead {
                            station,
                            crossing,
                            tick: word.opened_at() + crossing,
                            read: phases.read(
                                self.owner.field,
                                &producing,
                                self.owner.current(),
                                anchor,
                            )?,
                        })
                    })
                })
                .collect::<Result<Vec<_>, HnnError>>()?;
            self.owner.resident.publish_recorded_world_reception(
                HolonState::at(carry.clone(), producing.commit()),
                &self.chart,
                recording.clone(),
                source,
            )?;
            self.owner
                .resident
                .participating_world_mut()?
                .acknowledge(boundary_carry.clone());
            let comparison = (|| {
                let encounter = encounter.as_ref().map_err(|_| HnnError::Unadmitted {
                    reason: "an interrupted World passage supplies no completed comparison",
                })?;
                let returned = word.return_observed_recorded_receiving(
                    self.receiver,
                    &applied,
                    encounter.observed().to_vec(),
                )?;
                let before = producing
                    .receiving_map(phases.ring())
                    .ok_or(HnnError::MissingReceivingMap {
                        ring: phases.ring(),
                    })?
                    .clone();
                let publication = if let Some(deposit) = &returned.deposit {
                    let (material, reading) = producing.deposited(deposit)?;
                    // Validate the successor's actual grain/coefficient/source frame BEFORE
                    // changing material. No old wave remainder is silently reinterpreted.
                    let mut charts = self.owner.resident.reception_charts();
                    let mut prepared = self.owner.resident.reception_prepared_operands();
                    let (mut candidate, opened) = Word::continue_source_received_recorded_prepared(
                        self.owner.field,
                        &material,
                        self.owner.current(),
                        self.owner.resident.recorded_continuation_source_arc()?,
                        &mut charts,
                        &carry,
                        &recording,
                        &mut prepared,
                    )?;
                    if opened.canonical != carry || opened.recording != recording {
                        return Err(foreign_declaration());
                    }
                    candidate.restore_source_boundary(&boundary_carry)?;
                    self.owner.resident.publish_receiving_translation(
                        material.clone(),
                        HolonState::at(carry.clone(), material.commit()),
                        &self.chart,
                    )?;
                    Some(reading)
                } else {
                    None
                };
                let after = self
                    .owner
                    .constitution()
                    .receiving_map(phases.ring())
                    .ok_or(HnnError::MissingReceivingMap {
                        ring: phases.ring(),
                    })?
                    .clone();
                Ok(Some(RecordedWorldComparison {
                    returned,
                    publication,
                    receiving_before: before,
                    receiving_after: after,
                }))
            })();
            Ok(RecordedWorldReception {
                opening: self.opening,
                preparation,
                applied,
                drive: self.drive,
                encounter,
                reads,
                balances: word.field_record().clone(),
                word: balance,
                source_returns: word.source_returns().to_vec(),
                carry,
                recording,
                boundary_carry,
                comparison,
            })
        })();
        if result.is_err() {
            self.owner.resident.participating_world_mut()?.invalidate();
        }
        result
    }
}
