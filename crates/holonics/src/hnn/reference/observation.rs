//! Read-only observations of an actually held pending Word or arrived comparison.
//! Neither operation changes material, advances the retained current, consumes a
//! staged comparison or supplies publication authority. Scratch charts belong to
//! the observer. A missing score remains missing in the Resident's ledger.

use super::*;

#[derive(Clone, Debug)]
pub struct PendingContributionObservation {
    pub native: Faces,
    pub trees: Vec<crate::compression::landmark::context::LandmarkFace>,
    pub combined: Faces,
}

#[derive(Debug)]
pub struct ArrivedObservation {
    pub reading: ArrivedReading,
    pub workspace_bits: u64,
    pub dense_products: usize,
}

impl Reference {
    /// Read the actual contemporary kept Word and its tree combination, with no
    /// target supplied to the prediction and no replacement Word substituted.
    pub fn observe_pending_contribution(
        &self,
        resident: &Resident,
        pending: PendingId,
    ) -> Result<PendingContributionObservation, HnnError> {
        let slot = resident.pending.get(&pending).ok_or(HnnError::UnknownHandle {
            handle: Handle::Pending(pending),
        })?;
        let kept = slot.kept.as_ref().filter(|kept| {
            kept.commit == resident.constitution.commit()
        }).ok_or(HnnError::Unadmitted {
            reason: "a pending contribution observes its own contemporary kept Word",
        })?;
        let against = slot.ratio.against(&resident.constitution, &kept.faces, &[])?;
        Ok(PendingContributionObservation {
            native: kept.faces.clone(),
            trees: against.trees().to_vec(),
            combined: against.faces().clone(),
        })
    }

    /// Observe the last actual comparison at the contemporary material, on
    /// detached charts. This diagnostic supplies no deposition certificate and
    /// does not relabel an unread ledger endpoint as a measured update.
    pub fn observe_arrived(&self, resident: &Resident) -> Result<ArrivedObservation, HnnError> {
        let arrived = resident.arrived.as_ref().ok_or(HnnError::Unadmitted {
            reason: "an arrived observation requires an actual previous comparison",
        })?;
        if arrived.recorded.is_some() || arrived.comparison.is_paired() {
            return Err(HnnError::Unadmitted {
                reason: "this observation reads an ordinary unrecorded categorical comparison",
            });
        }
        let (read, workspace_bits, dense_products) = arrived.reread_costed(
            &resident.field, &resident.constitution, &mut resident.charts.clone(),
        )?;
        Ok(ArrivedObservation { reading: read, workspace_bits, dense_products })
    }
}
