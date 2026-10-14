//! The public recorded blind passage with one explicitly prospective coupled future.
//! It uses the existing pressure/free, Robin, source, canonical and acknowledgement owners.
//! A native-only view cannot consume this future and thereby silently fix the World state.

use super::*;
use crate::hnn::word::EndChange;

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

/// Actual station comparison after one acknowledged coupled passage. The full
/// native/World current+carried response is readable; only the direct receiving
/// samples supply a material return in this first coupled scope.
#[derive(Debug)]
pub struct CoupledRecordedWorldCommunication {
    pub blind: CoupledRecordedWorldReception,
    pub station_response: Result<crate::hnn::word::variation::gain::ContactStationResponse,HnnError>,
    pub comparison: Result<Option<crate::hnn::word::variation::HeldContactComparison>,HnnError>,
    pub publication: Result<Option<CoupledReceivingPublication>,HnnError>,
}

#[derive(Debug)]
pub struct CoupledReceivingPublication {
    pub comparison_return: crate::hnn::port::Deposit,
    pub publication: DepositReading,
    pub continuation: crate::hnn::word::continuation::ContinuationReceipt,
    pub before: ExactRatMatrix,
    pub after: ExactRatMatrix,
    pub rebase: crate::hnn::word::variation::VariationReading,
    pub world: crate::hnn::word::variation::CoupledWorldVariationReading,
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
        Ok(self.receive_recorded_coupled_world_on(chart,receiver,drive,None,None)?.blind)
    }

    /// The observation arrives after the SAME completed blind boundary and ACK.
    /// It never enters the forward pressure/World law. Observer/comparison/material
    /// refusal preserves that acknowledged primal, J/E, Xi/E and recording once.
    pub fn communicate_recorded_coupled_world(
        &mut self, chart:&Encoded, receiver:&ReceiverDeclaration, drive:RecordedDrive,
        budget:crate::hnn::word::variation::gain::StationResponseBudget,
        observe:impl FnOnce(&CoupledRecordedWorldReception)->Option<crate::hnn::physical::contact::ContactObservation>,
    )->Result<Box<CoupledRecordedWorldCommunication>,HnnError> {
        self.receive_recorded_coupled_world_on(chart,receiver,drive,Some(budget),Some(Box::new(observe)))
    }

    fn receive_recorded_coupled_world_on<'o>(
        &mut self,chart:&Encoded,receiver:&ReceiverDeclaration,drive:RecordedDrive,
        budget:Option<crate::hnn::word::variation::gain::StationResponseBudget>,
        observe:Option<Box<dyn FnOnce(&CoupledRecordedWorldReception)->Option<crate::hnn::physical::contact::ContactObservation>+'o>>,
    )->Result<Box<CoupledRecordedWorldCommunication>,HnnError> {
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
        let opened=held.opened(&word)?;
        let before_world_tick = self
            .resident
            .participating_world()
            .expect("admitted World")
            .state()
            .commit;
        // Arm through the actual execution and every late read, not only its final
        // publication. A no-motion admission refusal leaves the prior World available.
        let moved=std::cell::Cell::new(false);
        let result = (|| {
            let executed=if observe.is_some() {
                held.run_recorded_world_station(&mut word,self.resident.participating_world_mut()?,
                    &phases,&drive,budget.expect("the requested observer has a declared budget")).map(|(next,encounter,run)|(next,encounter,Some(run)))
            } else {
                held.run_recorded_world_blind(
                &mut word,
                self.resident.participating_world_mut()?,
                &phases,
                &drive,
                &vec![false; phases.aperture()],
            ).map(|(next,encounter)|(next,encounter,None))};
            moved.set(word.ticks()!=0);
            let (next, encounter, run)=executed?;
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
            let blind=CoupledRecordedWorldReception {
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
            };
            self.resident.publish_recorded_coupled_world_reception(
                HolonState::at(blind.carry.clone(),producing.commit()),chart,
                blind.recording.clone(),next.clone(),source)?;
            self.resident.participating_world_mut()?.acknowledge(blind.boundary_carry.clone());
            let mut comparison=Ok(None);let mut publication=Ok(None);
            let station_response=match run {
                Some(Ok(run))=>{
                    let response=run.response().clone();
                    if let Some(answer)=observe.and_then(|observe|observe(&blind)) {
                        (comparison,publication)=self.finish_coupled_comparison(word,&held,&opened,&next,
                            &blind,receiver,chart,answer,run);
                    }
                    Ok(response)
                },
                Some(Err(error))=>Err(error),
                None=>Err(HnnError::Unadmitted {reason:"a blind coupled passage issued no station observer"}),
            };
            Ok(Box::new(CoupledRecordedWorldCommunication {blind,station_response,comparison,publication}))
        })();
        if result.is_err()
            && (moved.get()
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
    #[allow(clippy::too_many_arguments)]
    fn finish_coupled_comparison(
        &mut self,word:Word<'f>,held:&crate::hnn::word::variation::HeldContactVariation,
        opened:&[EndChange],next:&crate::hnn::word::variation::HeldContactVariation,
        blind:&CoupledRecordedWorldReception,receiver:&ReceiverDeclaration,chart:&Encoded,
        answer:crate::hnn::physical::contact::ContactObservation,run:Box<crate::hnn::word::variation::gain::HeldRun>,
    )->(Result<Option<crate::hnn::word::variation::HeldContactComparison>,HnnError>,Result<Option<CoupledReceivingPublication>,HnnError>) {
        let mut publication=Ok(None);
        let comparison=(|| {
                            if answer.observed.len()!=receiver.aperture
                                || answer.observed.part(0..0)?!=*chart
                                || answer.compared.len()!=receiver.aperture
                                || !answer.compared.iter().any(|x|*x) {
                                return Err(HnnError::Unadmitted {reason:"the coupled observation keeps its complete actual target chart and station partition"});
                            }
                            let mut credit=word.compare_contacts_held(self.action_receiver_index(receiver)?,
                                &answer.observed,&answer.compared,held,opened,run,next.reading().clone())?;
                            if let Some((cut,deposit))=credit.reaction.take() {
                                publication=(|| {
                                    if !deposit.factors().is_empty(){return Err(HnnError::Unadmitted {reason:"coupled contact material awaits its actual World-feedback metric bound"});}
                                    let mut successor_charts=self.resident.reception_charts();
                                    let moment=self.resident.recorded_continuation_source_arc()?;
                                    let (material,returned)=cut.continue_deposited(self.field,self.current(),&moment,&deposit,&mut successor_charts)?;
                                    let mut candidate=returned.forward.into_present().ok_or(HnnError::Realization {what:"the coupled receiving return's actual successor opening"})?;
                                    if returned.receipt.held!=blind.carry || candidate.recording_carry()?!=blind.recording {
                                        return Err(HnnError::Unadmitted {reason:"a coupled receiving-only return preserves the complete actual blind point and recording"});
                                    }
                                    candidate.restore_source_boundary(&blind.boundary_carry)?;
                                    let rebased=next.rebound_receiving(self.field,self.current(),&material,&blind.carry)?;
                                    rebased.admit_coupled_world(self.resident.participating_world().expect("actual acknowledged World"))?;
                                    let reading=returned.deposit.into_present().ok_or(HnnError::Realization {what:"the coupled receiving candidate's actual native certificate"})?;
                                    let before=self.constitution().receiving_map(receiver.ring).ok_or(HnnError::MissingReceivingMap {ring:receiver.ring})?.clone();
                                    let after=material.receiving_map(receiver.ring).ok_or(HnnError::MissingReceivingMap {ring:receiver.ring})?.clone();
                                    let rebase=rebased.reading().clone();let world=rebased.coupled_world_reading()?.expect("retained coupled future");
                                    self.resident.publish_receiving_translation(material.clone(),HolonState::at(blind.carry.clone(),material.commit()),chart)?;
                                    Ok(Some(CoupledReceivingPublication {comparison_return:deposit,publication:reading,
                                        continuation:returned.receipt,before,after,rebase,world}))
                                })();
                            }
                            Ok(Some(credit))
                        })();
        (comparison,publication)
    }

}
