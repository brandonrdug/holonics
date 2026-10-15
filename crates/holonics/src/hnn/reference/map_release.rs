//! Prospective bounded Map representation and its actual kept-station reader.
//! Source, Word, comparison and deposition remain the existing native owners.
use super::*;
use crate::hnn::receiving::{ReceivingMapRelease, ReceivingWaveEnclosure};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReceivingReleaseDeclaration {
    pub release: ReceivingMapRelease,
    /// Exact transient parts emitted by declaration, not retained history.
    pub migration: Vec<(Carrier, usize, Rat)>,
    pub before_commit: u64,
    pub commit: u64,
}

// A kept Word is an execution cache, not a retained historical law. Capture and
// PendingSlot::clone deliberately omit it. Reconstruct only the SAME-commit
// ordinary passage from its actual ratio/opening using the native read owner.
fn reconstruct(resident: &Resident, slot: &PendingSlot) -> Result<Option<KeptRead>, HnnError> {
    if let Some(kept) = &slot.kept {
        if kept.commit != resident.constitution.commit() {
            return Err(HnnError::Unadmitted {
                reason: "an enclosed pending read keeps its contemporary producing material",
            });
        }
        return Ok(None);
    }
    if slot.ratio.commit() != resident.constitution.commit() || slot.recorded.is_some() {
        return Err(HnnError::Unadmitted {
            reason: "cold Map enclosure reconstruction consumes its own same-commit ordinary ratio and opening",
        });
    }
    let mut charts = resident.charts.clone();
    let (word, faces) = slot.ratio.read_on(
        &resident.field,
        &resident.constitution,
        &mut charts,
        &slot.opening,
    )?;
    Ok(Some(KeptRead {
        commit: resident.constitution.commit(),
        word: word.keep(),
        faces,
    }))
}

fn enclosures(
    resident: &Resident,
    slot: &PendingSlot,
    kept: &KeptRead,
) -> Result<Option<Vec<ReceivingWaveEnclosure>>, HnnError> {
    let phases = slot.ratio.phases();
    let Some(bound) = resident.constitution.receiving_map_release(phases.ring())? else {
        return Ok(None);
    };
    let current = slot.ratio.current(&resident.field)?;
    phases
        .epochs()
        .map(|epoch| {
            let anchor = kept
                .word
                .anchor(epoch, phases.ring())
                .ok_or(HnnError::WordEnded { ticks: epoch })?;
            phases.enclose_map_release(
                &resident.field,
                &resident.constitution,
                &current,
                anchor,
                &bound,
            )
        })
        .collect::<Result<Vec<_>, _>>()
        .map(Some)
}

/// The existing conditional reader consumes one contemporary native passage.
/// Its kept execution may be absent after capture, so reconstruct only through
/// the original same-commit ratio/opening. Neither the scratch Word nor these
/// station enclosures become retained history or new comparison authority.
pub(super) fn with_pending_read<T>(
    resident: &Resident,
    slot: &PendingSlot,
    read: impl FnOnce(&KeptRead, Option<&[ReceivingWaveEnclosure]>) -> Result<T, HnnError>,
) -> Result<T, HnnError> {
    let rebuilt = reconstruct(resident, slot)?;
    let kept = slot
        .kept
        .as_ref()
        .or(rebuilt.as_ref())
        .expect("kept or reconstructed native read");
    let enclosures = enclosures(resident, slot, kept)?;
    read(kept, enclosures.as_deref())
}

#[cfg(test)]
mod tests;

impl Reference {
    /// Explicitly end exact Map carry retention at this current boundary.
    /// All guards and resource checks precede the sole native assignment.
    /// The caller durably captures this new current before acknowledging it.
    pub fn declare_receiving_map_release(
        &self,
        resident: &mut Resident,
        ring: usize,
    ) -> Result<ReceivingReleaseDeclaration, HnnError> {
        let admission_profile = crate::hnn::constitution::migration_profile::Span::begin("reference.current_admission", None);
        resident.admit_exact_current()?;
        drop(admission_profile);
        if !resident.pending.is_empty() || !resident.staged.is_empty() {
            return Err(HnnError::Unadmitted {
                reason: "a Map release declaration has no outstanding issued return",
            });
        }
        let declaration_profile = crate::hnn::constitution::migration_profile::Span::begin("reference.native_declaration", None);
        let (next, migration) = resident
            .constitution
            .with_receiving_map_release_reading(ring, &resident.retention())?;
        drop(declaration_profile);
        let release = next.receiving_map_release(ring)?.expect("declared bound");
        let field_profile = crate::hnn::constitution::migration_profile::Span::begin("reference.field_admission", None);
        resident.field.holarchy(&next)?;
        drop(field_profile);
        let mut charts = resident.charts.clone();
        let chart_profile = crate::hnn::constitution::migration_profile::Span::begin("reference.chart_admission", None);
        let operands =
            Operands::at_cut_charted(&resident.field, &next, &resident.current, &mut charts)?;
        drop(chart_profile);
        let capacity_profile = crate::hnn::constitution::migration_profile::Span::begin("reference.capacity", None);
        let bits = resident
            .state_bits()
            .checked_sub(resident.constitution.exact_bits())
            .and_then(|n| n.checked_sub(resident.charts.bits()))
            .and_then(|n| n.checked_add(next.exact_bits()))
            .and_then(|n| n.checked_add(charts.bits()))
            .ok_or(HnnError::CountOverflow)?;
        if bits > self.budget {
            return Err(HnnError::Unadmitted {
                reason: "a complete bounded Map current fits its declared controller capacity",
            });
        }
        drop(capacity_profile);
        let mut tally = resident.tally.clone();
        tally.read(&operands.charts());
        let reading = ReceivingReleaseDeclaration {
            release,
            migration,
            before_commit: resident.constitution.commit(),
            commit: next.commit(),
        };
        resident.constitution = next;
        resident.charts = charts;
        resident.tally = tally;
        Ok(reading)
    }

    /// Enclose the reference family at this Pending's ACTUAL kept anchors.
    /// BoundCarrier is already rotated; these anchors are deliberately not.
    pub fn receiving_map_enclosures(
        &self,
        resident: &Resident,
        pending: &PendingId,
    ) -> Result<Option<Vec<ReceivingWaveEnclosure>>, HnnError> {
        resident.admit_exact_current()?;
        resident.issuer.admit(pending)?;
        let slot = resident
            .pending
            .get(pending)
            .ok_or(HnnError::UnknownHandle {
                handle: Handle::Pending(*pending),
            })?;
        with_pending_read(resident, slot, |_, bounds| Ok(bounds.map(<[_]>::to_vec)))
    }
}
