//! The committed release and its actual later consequence share one native deciding slot.
//! This composes existing arrival, aeon, comparison and deposition owners; no new learner.

use super::*;
use crate::hnn::port::{CloseAeonReturn, CompareReturn, DepositReturn, IngestReturn};

/// Receipt of an actual consequence, even when its later correction refuses. The arrival is
/// already acknowledged; `publication` never authorizes replaying it. `None` is an explicitly
/// withheld correction, not a zero covector. A refused comparison leaves its pending slot open;
/// the ordinary native comparison owner remains available to resolve that refusal.
#[derive(Debug)]
pub struct ConsequenceCorrection {
    pub arrival: IngestReturn,
    pub moment: MomentId,
    pub closed: Option<CloseAeonReturn>,
    pub compared: Option<CompareReturn>,
    pub publication: Result<Option<DepositReturn>, HnnError>,
}

impl Reference {
    /// Receive the actual later consequence of this slot's committed release, then optionally
    /// admit its native correction. The caller declares the arrival at the trusted boundary;
    /// neither the requested action nor the emitted class is substituted for that arrival.
    ///
    /// The deciding slot remains live from `commit_release` through `return_consequence`.
    /// A real carry-out closes with the currently admitted receiver family before comparison.
    /// Comparison consumes that same slot and deposition consumes its issued covector. A later
    /// refusal returns beside the already acknowledged arrival, rather than erasing the input.
    ///
    /// [agent-inferred] Withholding correction discards the deciding pending slot **without
    /// comparing**. Comparing and discarding a staged deposit would install an Arrived
    /// comparison that a later aeon close can reread, contaminating a no-publication control.
    /// This choice is an admitted operation at the caller, not a different learning law.
    pub fn correct_release_return(
        &self,
        resident: &mut Resident,
        pending: PendingId,
        cells: &Encoded,
        publish: bool,
    ) -> Result<ConsequenceCorrection, HnnError> {
        resident.issuer.admit(&pending)?;
        let slot = resident
            .pending
            .get(&pending)
            .ok_or(HnnError::UnknownHandle {
                handle: Handle::Pending(pending),
            })?;
        if !slot.committed {
            return Err(HnnError::Unadmitted {
                reason: "a release correction consumes its actual committed deciding slot",
            });
        }
        let arrival = self.return_consequence(resident, pending, cells)?;
        let slot = resident
            .pending
            .get(&pending)
            .expect("return keeps its deciding slot");
        let moment = slot
            .moment
            .or(slot.founded)
            .expect("the actual returned cell has a strand");
        let mut receipt = ConsequenceCorrection {
            arrival,
            moment,
            closed: None,
            compared: None,
            publication: Ok(None),
        };
        if receipt.arrival.forward.carry_out {
            let family = resident.admitted().to_vec();
            match self.close_aeon(resident, &family) {
                Ok(closed) => receipt.closed = Some(closed),
                Err(error) => {
                    receipt.publication = Err(error);
                    return Ok(receipt);
                }
            }
        }
        if !publish {
            self.discard(resident, Handle::Pending(pending))?;
            return Ok(receipt);
        }
        match self.compare(resident, pending, cells) {
            Ok((staged, compared)) => {
                receipt.compared = Some(compared);
                receipt.publication = self.deposit(resident, staged).map(Some);
            }
            Err(error) => receipt.publication = Err(error),
        }
        Ok(receipt)
    }
}
