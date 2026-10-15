//! A release and its independently actual return in one continuing Resident.
//!
//! This composes the existing native owners; it introduces no predictor, teacher,
//! material update or release criterion. The target is supplied only after the
//! complete-family decision. A held decision still receives its actual section.

use super::*;
use crate::hnn::constitution::response::realization::LocalResponseArithmetic;
use crate::hnn::constitution::response::{ConstitutiveResponseReading, LocalResponseLaw};
use crate::hnn::encoding::DrivenEntrance;

/// Contemporary progress, including an acknowledged prefix beside a refusal.
/// Ingress and learned extents differ until the original comparison publishes.
/// This reading is not a checkpoint or authority to reconstruct a pending Word.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SituatedProgress {
    pub actual_entered: usize,
    pub actual_total: Option<usize>,
    pub learned: bool,
}

/// One issued section. Neither a clone nor an exterior constructor is provided.
/// Its pending/staged handles belong to the original Resident occurrence; a cold
/// mount or fork invalidates this authority rather than reissuing its old Word.
#[derive(Debug)]
pub struct SituatedSection {
    pending: PendingId,
    issuing_commit: u64,
    issuing_clock: Vec<BigInt>,
    family: Option<JointWordFamily>,
    prepared: Option<PreparedJointSection>,
    committed: bool,
    close_due: bool,
    returned: bool,
    staged: Option<StagedId>,
    finished: bool,
    awaiting_capture: bool,
    progress: SituatedProgress,
}

impl Reference {
    /// Refine the actual source before any target is supplied. The returned
    /// authority must release (or hold) before accepting that section's return.
    pub fn situated_section(
        &self,
        resident: &mut Resident,
        moment: &MomentId,
        phases: &ReceivingPhases,
    ) -> Result<SituatedSection, HnnError> {
        // [agent-inferred] A prequential comparison must meet the material that
        // issued its release, including when actual ingress crosses an aeon.
        // Use the existing full-material continuation rather than silently
        // scoring an old release through a collapsed successor.
        if !self.material_continuation {
            return Err(HnnError::Unadmitted {
                reason: "situated release/return declares full material continuation across aeons",
            });
        }
        let pending = self.refine(resident, moment, phases)?.0;
        Ok(SituatedSection {
            pending,
            issuing_commit: resident.constitution().commit(),
            issuing_clock: resident.current().lift().to_vec(),
            family: None,
            prepared: None,
            committed: false,
            close_due: false,
            returned: false,
            staged: None,
            finished: false,
            awaiting_capture: false,
            progress: SituatedProgress::default(),
        })
    }
}

impl SituatedSection {
    pub fn pending(&self) -> PendingId {
        self.pending
    }
    /// The original issued comparison's handle, once actual comparison completes.
    pub fn staged(&self) -> Option<StagedId> {
        self.staged
    }
    pub fn family(&self) -> Option<&JointWordFamily> {
        self.family.as_ref()
    }
    pub fn progress(&self) -> SituatedProgress {
        self.progress
    }
    /// Material and native clock at the deciding Word, sealed before reveal.
    pub fn issuing_commit(&self) -> u64 {
        self.issuing_commit
    }
    pub fn issuing_clock(&self) -> &[BigInt] {
        &self.issuing_clock
    }

    /// Attain the immutable decision before either emission or actual reveal.
    /// An exterior caller may durably seal this receipt, then call `release`.
    pub fn decide(
        &mut self,
        reference: &Reference,
        resident: &Resident,
        entrance: &DrivenEntrance,
    ) -> Result<&JointWordFamily, HnnError> {
        self.admit(resident)?;
        if self.family.is_none() {
            let prepared =
                reference.prepare_joint_stream_section(resident, self.pending, entrance)?;
            self.family = Some(prepared.family().clone());
            self.prepared = Some(prepared);
        }
        Ok(self
            .family
            .as_ref()
            .expect("the attained decision is retained"))
    }

    fn admit(&self, resident: &Resident) -> Result<(), HnnError> {
        resident.issuer.admit(&self.pending)?;
        if self.finished {
            return Err(HnnError::Unadmitted {
                reason: "a situated section completes once",
            });
        }
        Ok(())
    }

    fn close(&mut self, reference: &Reference, resident: &mut Resident) -> Result<(), HnnError> {
        if self.close_due {
            let family = resident.admitted().to_vec();
            if resident.ledger().complete_balance().is_some() {
                reference.close_aeon(resident, &family)?;
            } else {
                reference.close_aeon_observed(resident, &family)?;
            }
            self.close_due = false;
        }
        Ok(())
    }

    /// Release the prepared prediction to its exterior receiver exactly once.
    /// This boundary is a reading, not a source arrival or simulated actuator:
    /// only `receive` enters the genuinely returned observation into the source.
    pub fn release(
        &mut self,
        reference: &Reference,
        resident: &mut Resident,
        entrance: &DrivenEntrance,
    ) -> Result<&JointWordFamily, HnnError> {
        self.admit(resident)?;
        self.decide(reference, resident, entrance)?;
        if let Some(prepared) = self.prepared.take() {
            let family = match reference.commit_joint_prediction(resident, prepared, entrance) {
                Ok(family) => family,
                Err(error) => {
                    self.family = None;
                    return Err(error);
                }
            };
            self.family = Some(family);
            self.committed = true;
        }
        Ok(self
            .family
            .as_ref()
            .expect("the released decision is retained"))
    }

    /// Receive only the genuine exterior consequence, after release. Native
    /// return_section binds its original anchor and target and admits only the
    /// outstanding suffix. A late error preserves actual acknowledged progress.
    pub fn receive(
        &mut self,
        reference: &Reference,
        resident: &mut Resident,
        actual: &Encoded,
    ) -> Result<(), HnnError> {
        self.admit(resident)?;
        if self.family.is_none() || !self.committed || self.staged.is_some() {
            return Err(HnnError::Unadmitted {
                reason: "the situated actual return follows its completed release decision",
            });
        }
        self.close(reference, resident)?;
        if self.returned {
            return Err(HnnError::Unadmitted {
                reason: "a situated actual section enters once",
            });
        }
        loop {
            let mut received = reference.return_section(resident, self.pending, actual)?;
            self.progress.actual_entered = received.extent;
            self.progress.actual_total = Some(received.total);
            self.returned = received.complete();
            self.close_due = received
                .arrival
                .as_ref()
                .is_some_and(|r| r.forward.carry_out);
            if let Some(error) = received.refusal.take() {
                return Err(error);
            }
            self.close(reference, resident)?;
            if self.returned {
                return Ok(());
            }
        }
    }

    /// Compare the completed actual return through its original native Word.
    /// The returned score series belongs to this comparison, before deposition.
    pub fn compare(
        &mut self,
        reference: &Reference,
        resident: &mut Resident,
        actual: &Encoded,
    ) -> Result<CompareReturn, HnnError> {
        self.admit(resident)?;
        self.close(reference, resident)?;
        if !self.returned || self.staged.is_some() {
            return Err(HnnError::Unadmitted {
                reason: "a situated comparison consumes one complete actual return",
            });
        }
        if resident.constitution().commit() != self.issuing_commit {
            return Err(HnnError::Unadmitted {
                reason: "situated prequential comparison keeps its release's material until publication",
            });
        }
        let (staged, compared) = reference.compare(resident, self.pending, actual)?;
        self.staged = Some(staged);
        Ok(compared)
    }

    /// The ordinary actual-return/comparison composition. A failed publication
    /// is retried from the staged comparison, without receiving the target again.
    pub fn receive_and_compare(
        &mut self,
        reference: &Reference,
        resident: &mut Resident,
        actual: &Encoded,
    ) -> Result<CompareReturn, HnnError> {
        if !self.returned {
            self.receive(reference, resident, actual)?;
        }
        self.compare(reference, resident, actual)
    }

    /// Publish through the existing ordinary/consolidating native owner. Its
    /// arithmetic, installed codec and uncertainty gates remain authoritative.
    /// A refusal keeps the original staged comparison available for correction.
    pub fn respond_locally_realized(
        &mut self,
        reference: &Reference,
        resident: &mut Resident,
        law: &LocalResponseLaw,
        audit: LocalResponseAuditRequest,
        consolidate: bool,
        arithmetic: &mut dyn LocalResponseArithmetic,
    ) -> Result<LocalResponseReturn<ConstitutiveResponseReading>, HnnError> {
        self.admit(resident)?;
        if self.awaiting_capture {
            return Err(HnnError::Unadmitted {
                reason: "a situated captured publication is never deposited twice",
            });
        }
        let staged = self.staged.ok_or(HnnError::Unadmitted {
            reason: "situated deposition consumes its original staged actual comparison",
        })?;
        let returned = if consolidate {
            reference
                .respond_locally_consolidating_realized(resident, staged, law, audit, arithmetic)?
        } else {
            reference.respond_locally_realized(resident, staged, law, audit, arithmetic)?
        };
        self.progress.learned = true;
        self.finished = true;
        Ok(returned)
    }

    /// The durable continuation path owns the Resident until the existing
    /// capture and continuation ACK owners return it. No fallible outward
    /// reporting can unlock another source section before that barrier.
    #[allow(clippy::too_many_arguments)]
    pub fn respond_locally_capturable<'r>(
        &mut self,
        reference: &'r Reference,
        resident: Resident,
        source: usize,
        context: CaptureContext,
        law: &LocalResponseLaw,
        audit: LocalResponseAuditRequest,
        consolidate: bool,
        arithmetic: &mut dyn LocalResponseArithmetic,
    ) -> Result<
        AwaitingCapture<'r, LocalResponseReturn<ConstitutiveResponseReading>>,
        UnpublishedLocalResponse,
    > {
        let admitted = self.admit(&resident).and_then(|()| {
            if self.awaiting_capture {
                return Err(HnnError::Unadmitted {
                    reason: "a situated publication waits for its original capture ACK",
                });
            }
            self.staged.ok_or(HnnError::Unadmitted {
                reason: "situated capture consumes its original actual comparison",
            })
        });
        let staged = match admitted {
            Ok(staged) => staged,
            Err(reason) => return Err(UnpublishedLocalResponse { resident, reason }),
        };
        let awaiting = reference.respond_locally_capturable_realized(
            resident,
            staged,
            source,
            context,
            law,
            audit,
            consolidate,
            arithmetic,
        )?;
        self.awaiting_capture = true;
        Ok(awaiting)
    }

    /// The same original comparison may nominate an already-declared passive
    /// extension. Native finite code/phase/resource admission remains unchanged;
    /// both its ordinary successor and any admitted extension share one capture.
    #[allow(clippy::too_many_arguments)]
    pub fn respond_locally_with_reached_mode_capturable<'r>(
        &mut self,
        reference: &'r Reference,
        resident: Resident,
        candidate: &ReachedModeClosure,
        source: usize,
        context: CaptureContext,
        law: &LocalResponseLaw,
        audit: LocalResponseAuditRequest,
        consolidate: bool,
        reserve: &mut DeclarationReserve,
        arithmetic: &mut dyn LocalResponseArithmetic,
    ) -> Result<
        (
            AwaitingCapture<'r, LocalResponseReturn<ConstitutiveResponseReading>>,
            ModeBirthOutcome,
        ),
        UnpublishedLocalResponse,
    > {
        let admitted = self.admit(&resident).and_then(|()| {
            if self.awaiting_capture || self.staged != Some(candidate.port().staged()) {
                return Err(HnnError::Unadmitted {
                    reason: "situated passive publication consumes its own original staged comparison once",
                });
            }
            Ok(())
        });
        if let Err(reason) = admitted {
            return Err(UnpublishedLocalResponse { resident, reason });
        }
        let result = reference.respond_locally_with_reached_mode_capturable_realized(
            resident,
            candidate,
            source,
            context,
            law,
            audit,
            consolidate,
            reserve,
            arithmetic,
        )?;
        self.awaiting_capture = true;
        Ok(result)
    }

    /// Finish only with the ACK issued after the SAME staged publication's
    /// complete native capture and continuation/device acknowledgment.
    pub fn acknowledge_capture(
        &mut self,
        acknowledgment: &LearningAcknowledgment,
    ) -> Result<(), HnnError> {
        if !self.awaiting_capture
            || self.finished
            || self.staged != Some(acknowledgment.staged())
            || acknowledgment.commit()
                != self
                    .issuing_commit
                    .checked_add(1)
                    .ok_or(HnnError::CountOverflow)?
        {
            return Err(HnnError::Unadmitted {
                reason: "situated learning ACK names its own single captured publication",
            });
        }
        self.progress.learned = true;
        self.finished = true;
        Ok(())
    }

    /// Explicit matched withheld arm: the actual ingress stays, but no teaching
    /// comparison or latent staged deposit survives to be applied on a close.
    pub fn withhold(
        &mut self,
        reference: &Reference,
        resident: &mut Resident,
    ) -> Result<(), HnnError> {
        self.admit(resident)?;
        if !self.returned {
            return Err(HnnError::Unadmitted {
                reason: "withholding follows the actual situated ingress",
            });
        }
        let handle = self
            .staged
            .map_or(Handle::Pending(self.pending), Handle::Staged);
        reference.discard(resident, handle)?;
        self.finished = true;
        Ok(())
    }
}

impl Resident {
    /// Actual native release-as-source arrivals in this continuing field.
    /// Exterior write-ahead predictions do not increment this retained count.
    pub fn native_source_releases(&self) -> u64 {
        self.generated
    }
}
