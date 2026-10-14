//! Reuse the single section's exact admission/import law for a disjoint native cohort.
//! Packets and numerical images are transient; this owner grants no station comparison.

use super::*;
use crate::hnn::word::realization::{PhysicalSectionImage, PhysicalSectionPacket};

impl HeldContactVariation {
    pub(crate) fn mint_recorded_cohort_packet<'a>(
        &self,
        word: &mut Word<'a>,
        ticks: usize,
        phases: &ReceivingPhases,
        input: Option<(&crate::hnn::wave::MatchedWave, usize)>,
    ) -> Result<PhysicalSectionPacket<'a>, HnnError> {
        if self.world_future.is_some() {
            return refuse("a native section cohort has no coupled World transport");
        }
        let opened = self.opened(word)?;
        self.recorded_physical_packet(word, ticks, phases, &opened, input)
    }

    /// Every member admits the actual simultaneous cohort workspace, before execution.
    /// This is conservative shared admission under each already declared member budget.
    pub(crate) fn admit_recorded_cohort_workspace(&self, bits: u64) -> Result<(), HnnError> {
        let mut preflight = self.clone();
        preflight.read_bits_with_extra(bits)
    }

    pub(super) fn import_recorded_physical_image(
        &self,
        word: &mut Word<'_>,
        ticks: usize,
        packet: &PhysicalSectionPacket<'_>,
        image: PhysicalSectionImage,
        samples: Option<gain::StationSectionSamples>,
        backend_bits: u64,
    ) -> Result<(Self, Option<gain::StationSectionSamples>), HnnError> {
        match (packet.station_plan(), samples.as_ref()) {
            (None, None) => {}
            (Some(plan), Some(samples)) => plan.validate_output(packet, samples, &image.output)?,
            _ => return refuse("a physical section imports exactly its declared station carriers"),
        }
        let observer_work = packet.station_plan().map_or(0, |p| p.opening_work());
        let samples_bits = samples
            .as_ref()
            .map(gain::StationSectionSamples::stored_bits)
            .transpose()?
            .unwrap_or(0);
        let columns = packet.panel().import(&image.output.columns)?;
        let mut next = self.clone();
        next.columns.set(columns)?;
        next.section_operator_family = Some(packet.panel().operator_family().clone());
        next.reading.column_ticks = next
            .reading
            .column_ticks
            .checked_add(
                ticks
                    .checked_mul(self.columns.directions().len())
                    .and_then(|n| n.checked_add(observer_work))
                    .ok_or(HnnError::CountOverflow)?,
            )
            .ok_or(HnnError::CountOverflow)?;
        next.reading.words = next
            .reading
            .words
            .checked_add(1)
            .ok_or(HnnError::CountOverflow)?;
        next.reading.next_tick = word
            .opened_at
            .checked_add(ticks)
            .ok_or(HnnError::CountOverflow)?;
        next.reading.operator_basis_evaluations = next
            .reading
            .operator_basis_evaluations
            .checked_add(packet.panel().basis_evaluations())
            .ok_or(HnnError::CountOverflow)?;
        next.read_bits_with_extra(
            packet
                .stored_bits()?
                .checked_add(image.output.stored_bits()?)
                .and_then(|b| b.checked_add(samples_bits))
                .and_then(|b| b.checked_add(backend_bits))
                .and_then(|b| b.checked_add(self.reading.retained_bits))
                .ok_or(HnnError::CountOverflow)?,
        )?;
        packet.import(word, image)?;
        Ok((next, samples))
    }

    pub(crate) fn import_recorded_cohort_image(
        &self,
        word: &mut Word<'_>,
        packet: &PhysicalSectionPacket<'_>,
        image: PhysicalSectionImage,
        samples: Option<gain::StationSectionSamples>,
        other_workspace_bits: u64,
    ) -> Result<(Self, Option<gain::StationSectionSamples>), HnnError> {
        if self.world_future.is_some() {
            return refuse("this native cohort has no coupled World authority");
        }
        self.import_recorded_physical_image(
            word,
            packet.ticks(),
            packet,
            image,
            samples,
            other_workspace_bits,
        )
    }
}
