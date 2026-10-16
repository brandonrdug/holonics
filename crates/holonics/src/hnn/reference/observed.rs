//! Host-only, aperture-one observed continuation through the existing execution port.
//!
//! The helical pair interaction keeps its helix, pair, faces and occurrence placement;
//! cell holonomy, tube and tower laws are unchanged. For the same delivered class u and
//! placement x, comparison reads E_Θ(u,x), then ingestion reads E_Θ′(u,x). Both boundaries
//! are admitted independently: no stale producing port is reused after deposition.
//! This is a consumer composition, not another learning or retention law (Refs #73 #62).

use super::*;
use crate::hnn::encoding::observed::PairedObservation;
use crate::hnn::encoding::placement::OccurrencePlacement;
use crate::hnn::paired::PairingDeclaration;

/// Exterior receipt for one delivered cell. The resident retains no receipt history.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ObservedCellReceipt {
    /// Cumulative cells in the same moment, including across joint-clock closures.
    pub cells: u64,
    pub comparison_commit: u64,
    pub ingestion_commit: u64,
    /// Actual sealed blind faces, before this observation was encoded.
    pub prediction: Faces,
    pub refine: PortReceipt,
    pub compare: PortReceipt,
    pub deposit: PortReceipt,
    pub ingest: PortReceipt,
    pub close: Option<PortReceipt>,
}

impl Reference {
    /// Compare, deposit, and ingest exactly one actually delivered observation.
    ///
    /// Exactly one admitted receiver is required; no selection among receivers is inferred.
    /// Call repeatedly across external chunk boundaries on the same resident. Its single
    /// moment is never discarded/reopened here, including at an aeon boundary. Its cumulative
    /// cell count enforces the field's population declared before content arrived. This is
    /// not an unbounded stream or a capacity extension. The ordinary cut/section APIs stay intact.
    ///
    /// The blind refine sees no current class or placement: it runs before the target is
    /// encoded. Admission and the empty opening before it depend only on material and pairing.
    /// A placement must describe this one occurrence and is reused verbatim at ingestion.
    ///
    /// Every refusal leaves the supplied resident unchanged. A full host clone per cell pays
    /// for this first correctness tranche; this is not a device implementation or performance
    /// strategy. Forking a resident for generation similarly owns its private state changes.
    /// Receiving-map precision publication with this open moment is NOT wired: its existing
    /// refusal is preserved, with no discard/reopen escape. Contact-grain scheduling also
    /// refuses rather than ignoring a requested refining configuration. Cut deadlines do not
    /// schedule this one-cell primitive. No serialized-resume claim is made.
    pub fn observe_cell_continuing(
        &self,
        resident: &mut Resident,
        pairing: &PairingDeclaration,
        class: usize,
        placement: Option<&OccurrencePlacement>,
    ) -> Result<ObservedCellReceipt, HnnError> {
        resident.admit_exact_current()?;
        if self.refining {
            return Err(HnnError::Unadmitted {
                reason: "contact-grain scheduling is not wired for the observed continuation consumer",
            });
        }
        if resident.moments.len() > 1 || !resident.pending.is_empty() || !resident.staged.is_empty()
        {
            return Err(HnnError::Unadmitted {
                reason: "observed continuation requires at most one moment and consumed comparison handles",
            });
        }
        if resident.admitted.len() != 1 {
            return Err(HnnError::Unadmitted {
                reason: "observed continuation requires one unambiguous declared receiver",
            });
        }
        let phases = resident
            .admitted
            .first()
            .cloned()
            .ok_or(HnnError::Unadmitted {
                reason: "observed continuation requires a declared receiver",
            })?;
        if phases.aperture() != 1 {
            return Err(HnnError::Unadmitted {
                reason: "observed continuation is wired only for aperture one; no unscored tail",
            });
        }
        let received = resident
            .moments
            .values()
            .next()
            .map_or(0, SourceMoment::cells);
        if received >= resident.field.population() {
            return Err(HnnError::Unadmitted {
                reason: "the observed passage reached its predeclared finite population",
            });
        }
        let mut next = resident.clone();
        let field = next.field.clone();
        let boundary = PairedObservation::admit(&field, &next.constitution, pairing)?;
        let moment = match next.moments.keys().next().copied() {
            Some(moment) => moment,
            None => self.ingest(&mut next, None, &boundary.encode(&[])?)?.0,
        };
        let comparison_commit = next.constitution.commit();
        // No data-dependent selection, target encoding or placement step precedes this read.
        let (pending, refined) = self.refine(&mut next, &moment, &phases)?;
        let encode = |boundary: &PairedObservation| match placement {
            Some(placement) => boundary.encode_placed(&[class], placement),
            None => boundary.encode(&[class]),
        };
        let target = encode(&boundary)?;
        let (staged, compared) = self.compare(&mut next, pending, &target)?;
        let deposited = self.deposit(&mut next, staged)?;
        // Same raw observation, NEW producing operands. Reencoding only the next cell is wrong.
        let successor = PairedObservation::admit(&field, &next.constitution, pairing)?;
        let ingestion = encode(&successor)?;
        let ingestion_commit = next.constitution.commit();
        let (_, ingested) = self.ingest(&mut next, Some(&moment), &ingestion)?;
        let consumed = ingested
            .forward
            .into_present()
            .expect("ingest returns its consumption");
        if consumed.cells != 1 {
            return Err(HnnError::Unadmitted {
                reason: "observed continuation must consume exactly its compared cell",
            });
        }
        let close = if consumed.carry_out {
            let admitted = next.admitted.clone();
            Some(self.close_aeon(&mut next, &admitted)?.receipt)
        } else {
            None
        };
        let cells = next
            .moment(&moment)
            .expect("the continuing moment remains open")
            .cells();
        let receipt = ObservedCellReceipt {
            cells,
            comparison_commit,
            ingestion_commit,
            prediction: refined
                .forward
                .into_present()
                .expect("refine returns blind faces"),
            refine: refined.receipt,
            compare: compared.receipt,
            deposit: deposited.receipt,
            ingest: ingested.receipt,
            close,
        };
        *resident = next;
        Ok(receipt)
    }
}
