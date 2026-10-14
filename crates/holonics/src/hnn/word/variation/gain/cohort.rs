//! The single station owner, prepared before motion and completed after native import.
//! This transient binding grants a read of actual stations; no writable run escapes a cohort.
use super::*;
use crate::hnn::word::realization::PhysicalSectionPacket;

pub(crate) struct PreparedStationCohort {
    observer_error: Option<HnnError>,
    budget: StationResponseBudget,
    execution: super::super::super::StationExecutionWitness,
    rides: super::super::super::continuation::Rides,
    opened: Vec<EndChange>,
    opened_radius: Vec<Vec<Rat>>,
}
impl PreparedStationCohort {
    /// Exact present opening centres/radii and shape. The outer native cohort separately
    /// charges the captured source/field/operand context through its packet and Resident.
    pub(crate) fn opening_bits(&self) -> Result<u64, HnnError> {
        let mut bits = 0u64;
        for shape in &self.opened {
            bits = bits
                .checked_add(integral::shape_bits(shape)?)
                .ok_or(HnnError::CountOverflow)?;
        }
        for x in self
            .opened
            .iter()
            .flat_map(values)
            .chain(self.opened_radius.iter().flatten())
        {
            bits = bits
                .checked_add(x.numer().bits())
                .and_then(|b| b.checked_add(x.denom().bits()))
                .ok_or(HnnError::CountOverflow)?;
        }
        Ok(bits)
    }
}
impl HeldContactVariation {
    pub(crate) fn prepare_recorded_cohort_stations(
        &self,
        word: &Word<'_>,
        packet: &mut PhysicalSectionPacket<'_>,
        opened: &[EndChange],
        phases: &ReceivingPhases,
        budget: StationResponseBudget,
    ) -> Result<PreparedStationCohort, HnnError> {
        let rides = super::super::super::continuation::Rides::of(word)?;
        let execution = packet.execution_witness();
        let opened_radius = self
            .opened_packed(word)?
            .iter()
            .map(integral::IntegralEndChange::decoded_radius)
            .collect();
        let (plan, observer_error) =
            StationSectionPlan::prepare(self, word, opened, phases, budget, packet)?;
        packet.declare_station_plan(plan)?;
        Ok(PreparedStationCohort {
            observer_error,
            budget,
            execution,
            rides,
            opened: opened.to_vec(),
            opened_radius,
        })
    }
    pub(crate) fn finish_recorded_cohort_stations(
        &self,
        word: &Word<'_>,
        packet: &PhysicalSectionPacket<'_>,
        prepared: PreparedStationCohort,
        next: Self,
        samples: StationSectionSamples,
    ) -> Result<CompletedStationPassage, HnnError> {
        let PreparedStationCohort {
            observer_error,
            budget,
            execution,
            rides,
            opened,
            opened_radius,
        } = prepared;
        let station_anchors = samples.anchors.clone();
        let response = (|| {
            if let Some(error) = observer_error {
                return Err(error);
            }
            let response = packet
                .station_plan()
                .ok_or(HnnError::Unadmitted {
                    reason: "a station cohort completes only its own pre-motion plan",
                })?
                .response(self, budget, &samples)?;
            Ok(HeldRun {
                response,
                execution,
                rides,
                station_anchors: station_anchors.clone(),
                producing: self.producing.clone(),
                opened,
                opened_radius,
                coupled_opening: None,
                recorded_input: word
                    .recording
                    .as_ref()
                    .map(super::super::super::recording::RecordedInputBinding::of)
                    .transpose()?,
            })
        })();
        Ok(CompletedStationPassage {
            next,
            response,
            station_anchors,
        })
    }
}
