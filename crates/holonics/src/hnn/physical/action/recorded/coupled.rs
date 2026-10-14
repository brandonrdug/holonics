//! The public recorded blind passage with one explicitly prospective coupled future.
//! It uses the existing pressure/free, Robin, source, canonical and acknowledgement owners.
//! A native-only view cannot consume this future and thereby silently fix the World state.

use super::*;

/// Actual blind native/World passage. Its return carries no port-preparation or
/// comparison authority because this owner applied neither operation.
#[derive(Debug)]
pub struct CoupledRecordedWorldReception {
    pub opening: crate::hnn::word::continuation::RecordedSourceOpeningReceipt,
    pub drive: RecordedDrive,
    pub encounter: NativeEncounter,
    pub reads: Vec<StationRead>,
    pub balances: crate::hnn::word::kept::Kept<FieldBalance>,
    pub word: WordBalance,
    pub source_returns: Vec<SourceWaveReturn>,
    pub carry: ReceptionCarry,
    pub recording: RecordingCarry,
    pub boundary_carry: SourceBoundaryCarry,
    pub variation: crate::hnn::word::variation::VariationReading,
    pub world_variation: crate::hnn::word::variation::CoupledWorldVariationReading,
    /// Fixed quadratic Robin tangent and source split-identity point law, not
    /// a derivative of the primal source-wave error-feedback codec.
    pub world_columns: Vec<Vec<Rat>>,
    pub world_column_radii: Vec<Vec<Rat>>,
}

impl<'f> PhysicalReceiver<'f> {
    /// Declare a new prospective native/World response on the retained actual point.
    /// Zero native configuration and World state derivatives denote this origin only.
    pub fn begin_recorded_world_contact_translation_scope(
        &mut self,
        budget: crate::hnn::word::variation::VariationBudget,
    ) -> Result<crate::hnn::word::variation::VariationReading, HnnError> {
        self.resident
            .begin_recorded_world_contact_translation_scope(budget)
    }

    /// Complete one actual supplied-pressure or still-bound free Word, carrying J/E
    /// and the participating World's Xi/radius through each actual Robin return.
    /// This blind owner issues no comparison or material candidate; later station and
    /// material consumers must explicitly support this coupled scope.
    pub fn receive_recorded_coupled_world_blind(
        &mut self,
        chart: &Encoded,
        receiver: &ReceiverDeclaration,
        drive: RecordedDrive,
    ) -> Result<CoupledRecordedWorldReception, HnnError> {
        self.resident.admit_recorded_coupled_world_current()?;
        self.resident.admit_receiving_chart(chart)?;
        self.action_receiver_index(receiver)?;
        let producing = self.constitution().clone();
        let held = self
            .resident
            .held_contact_variation()
            .expect("admitted coupled future")
            .clone();
        let world = self.resident.participating_world().expect("admitted World");
        let boundary = world.source_boundary().expect("admitted boundary");
        let ring = boundary.ring();
        if !chart.is_empty() || chart != world.common_chart() {
            return Err(HnnError::Unadmitted {
                reason: "a coupled blind passage preserves its actual complete common chart",
            });
        }
        let mut charts = self.resident.reception_charts();
        let mut prepared = self.resident.reception_prepared_operands();
        let (mut word, opening) = Word::continue_source_received_recorded_prepared(
            self.field,
            self.constitution(),
            self.current(),
            self.resident.recorded_continuation_source_arc()?,
            &mut charts,
            self.resident.carried().expect("admitted canonical point"),
            self.resident.recording().expect("admitted recording"),
            &mut prepared,
        )?;
        word.restore_source_boundary(boundary)?;
        let phases =
            ReceivingPhases::declare(self.field, self.constitution(), self.current(), receiver)?;
        drive.admit(&mut word, phases.junction_steps())?;
        let before_world_tick = self
            .resident
            .participating_world()
            .expect("admitted World")
            .state()
            .commit;
        // Arm through the actual execution and every late read, not only its final
        // publication. A no-motion admission refusal leaves the prior World available.
        let result = (|| {
            let (next, encounter) = held.run_recorded_world_blind(
                &mut word,
                self.resident.participating_world_mut()?,
                &phases,
                &drive,
                &vec![false; phases.aperture()],
            )?;
            self.resident.absorb_world_encounter(match &encounter {
                Ok(e) => e,
                Err(e) => &e.partial,
            });
            let encounter = match encounter {
                Ok(actual) => actual,
                Err(failure) => return Err(failure.error),
            };
            let carry = word.reception_end()?;
            let recording = word.recording_carry()?;
            let boundary_carry = word.source_boundary_carry(ring)?;
            self.resident
                .participating_world()
                .expect("actual World")
                .admit_boundary_candidate(&boundary_carry)?;
            let source = word.recorded_source_operand()?;
            let balance = WordBalance::of(&word.released()?);
            if !balance.closes() || !word.field_record().closes() {
                return Err(HnnError::Unadmitted {
                    reason: "coupled blind publication preserves native, World and codec work closure",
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
                            read: phases.read(self.field, &producing, self.current(), anchor)?,
                        })
                    })
                })
                .collect::<Result<Vec<_>, HnnError>>()?;
            let variation = next.reading().clone();
            let world_variation = next
                .coupled_world_reading()?
                .expect("admitted World future");
            let world_columns = next
                .world_columns()
                .expect("retained World future")
                .to_vec();
            let world_column_radii = next
                .world_column_radii()
                .expect("retained World radius")
                .to_vec();
            self.resident.publish_recorded_coupled_world_reception(
                HolonState::at(carry.clone(), producing.commit()),
                chart,
                recording.clone(),
                next,
                source,
            )?;
            self.resident
                .participating_world_mut()?
                .acknowledge(boundary_carry.clone());
            Ok(CoupledRecordedWorldReception {
                opening,
                drive,
                encounter,
                reads,
                balances: word.field_record().clone(),
                word: balance,
                source_returns: word.source_returns().to_vec(),
                carry,
                recording,
                boundary_carry,
                variation,
                world_variation,
                world_columns,
                world_column_radii,
            })
        })();
        if result.is_err()
            && (word.ticks() != 0
                || self
                    .resident
                    .participating_world()
                    .expect("actual World")
                    .state()
                    .commit
                    != before_world_tick)
        {
            self.resident.participating_world_mut()?.invalidate();
        }
        result
    }
}
