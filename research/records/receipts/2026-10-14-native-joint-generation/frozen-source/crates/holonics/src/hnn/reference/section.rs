//! Actual returned spans enter the deciding slot's source, with an acknowledged prefix.
//! This composes native ingest and comparison; it does not mint a joint release certificate.

use super::*;

/// The actual prefix entered by one call, and its total acknowledged extent. A carry-out may
/// leave a suffix unentered. The caller closes that actual aeon, then supplies the same complete
/// comparison operand again; only the suffix enters. A post-publication refusal keeps its actual
/// acknowledged extent beside the error. An absent arrival receipt is not a fabricated receipt.
#[derive(Debug)]
pub struct SectionAcknowledgement {
    pub entered: Range<usize>,
    pub total: usize,
    pub extent: usize,
    pub moment: MomentId,
    pub arrival: Option<IngestReturn>,
    pub refusal: Option<HnnError>,
}

impl SectionAcknowledgement {
    pub fn complete(&self) -> bool {
        self.extent == self.total
    }
}

impl Reference {
    /// Enter an actual boundary section into this native deciding slot. Its target classes and
    /// phases are read from that slot's original anchor, after the blind read, before ingress.
    /// The native driven section must have exactly the receiving aperture. It enters the slot's own source
    /// incidence through ordinary `ingest`; this never makes an unlocated chart admitted.
    ///
    /// [agent-inferred] A partial return retains precisely the comparison operand and its
    /// acknowledged extent, not a flux archive. Neither a compare nor another release may use
    /// that unfinished operand. A resume must denote the same classes and original phases;
    /// the consumed prefix cannot enter again. Every ingress has the native capacity, clock,
    /// resource and failed-open disposition. Material changes do not freeze the old word: the
    /// existing native comparison rereads its producing source at the contemporary constitution.
    ///
    /// This return also admits passive deciding slots, as `return_consequence` does. It supplies
    /// no authority for multi-coordinate generation: `commit_release` retains its scalar guard.
    /// Located charts remain outside this bounded ingress: their complete source-clock/decoder
    /// binding across a partial return needs its own consumer, rather than a receiver-phase-only
    /// equality. The existing native driven chart certifies this field's exact primitive clock.
    pub fn return_section(
        &self,
        resident: &mut Resident,
        pending: PendingId,
        cells: &Encoded,
    ) -> Result<SectionAcknowledgement, HnnError> {
        resident.issuer.admit(&pending)?;
        cells
            .admit_native_driven_chart(&resident.field)
            .map_err(HnnError::from)?;
        let slot = resident
            .pending
            .get(&pending)
            .ok_or(HnnError::UnknownHandle {
                handle: Handle::Pending(pending),
            })?;
        if slot
            .emission
            .as_ref()
            .is_some_and(|emission| !emission.complete())
        {
            return Err(HnnError::Unadmitted {
                reason: "a joint section acknowledges its complete committed emission before its actual return",
            });
        }
        if cells.is_empty() || cells.len() != slot.ratio.phases().aperture() {
            return Err(HnnError::Unadmitted {
                reason: "a returned section is the deciding slot's complete nonempty aperture",
            });
        }
        let mut target = ReturnedTarget::read(&resident.field, &slot.ratio, cells)?;
        let acknowledged = match &slot.returned {
            None => 0,
            Some(prior) => {
                let Some(entered) = prior.acknowledged.filter(|&n| n < prior.cells.len()) else {
                    return Err(HnnError::Unadmitted {
                        reason: "a slot's consequence is returned once",
                    });
                };
                let mut completed = prior.clone();
                completed.acknowledged = None;
                if completed != target {
                    return Err(HnnError::Unadmitted {
                        reason: "a returned section resumes its own classes and original target phases",
                    });
                }
                entered
            }
        };
        let strand = slot.moment.or(slot.founded);
        let mut source_binding = match &slot.return_source {
            Some(binding) => binding.clone(),
            None => SectionSourceBinding::prepare(resident, pending, cells)?,
        };
        source_binding.admit(resident, pending, cells, acknowledged)?;
        let remaining = cells
            .part(acknowledged..cells.len())
            .map_err(HnnError::from)?;
        Self::admit_arrival(resident, strand.as_ref(), &remaining)?;
        let before = strand.and_then(|id| resident.moments.get(&id).cloned());
        let open: Option<BTreeSet<MomentId>> = strand
            .is_none()
            .then(|| resident.moments.keys().copied().collect());
        let result = self.ingest(resident, strand.as_ref(), &remaining);
        let (moment, entered, arrival, mut refusal) = match result {
            Ok((moment, arrival)) => (moment, arrival.forward.cells, Some(arrival), None),
            Err(error) => {
                if let (Some(id), Some(before)) = (strand, &before) {
                    resident.moments.entry(id).or_insert_with(|| before.clone());
                }
                let founded = open.as_ref().and_then(|before| {
                    resident
                        .moments
                        .keys()
                        .find(|id| !before.contains(id))
                        .copied()
                });
                let Some(moment) = strand.or(founded) else {
                    return Err(error);
                };
                let entered = resident.moments.get(&moment).map_or(0, |after| {
                    after
                        .cells()
                        .saturating_sub(before.as_ref().map_or(0, SourceMoment::cells))
                });
                if entered == 0 {
                    return Err(error);
                }
                (moment, entered as usize, None, Some(error))
            }
        };
        let extent = acknowledged + entered;
        debug_assert!(entered > 0 && extent <= cells.len());
        // Preserve measured actual ingress beside a late witness refusal.
        if let Err(error) = source_binding.acknowledge(resident, cells, extent) {
            if refusal.is_none() {
                refusal = Some(error);
            }
        }
        target.acknowledged = Some(extent);
        let slot = resident
            .pending
            .get_mut(&pending)
            .expect("ingest keeps its deciding slot");
        slot.returned = Some(target);
        slot.return_source = Some(source_binding);
        if strand.is_none() {
            slot.founded = Some(moment);
        }
        Ok(SectionAcknowledgement {
            entered: acknowledged..extent,
            total: cells.len(),
            extent,
            moment,
            arrival,
            refusal,
        })
    }
}
