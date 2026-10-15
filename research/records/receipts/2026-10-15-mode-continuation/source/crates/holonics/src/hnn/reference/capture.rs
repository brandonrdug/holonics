//! A learned publication owns its Resident until complete-current capture and ACK.
//!
//! Native publication still belongs to local_response. Capture includes the SAME
//! ContinuingConstruction, hence the Constitution's own uncertainty payload; it
//! never substitutes a projection or an optional parallel material snapshot.

use super::*;
use crate::hnn::constitution::response::realization::LocalResponseArithmetic;
use crate::hnn::constitution::response::{ConstitutiveResponseReading, LocalResponseLaw};
use std::fmt::{self, Write};
use std::str::FromStr;

/// The exterior's current cursor/output schema and complete opaque boundary.
/// This is a CURRENT, never a list of previous updates. Its owner supplies it
/// prospectively for the same publication; native does not reinterpret its data.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CaptureContext {
    schema: String,
    bytes: Vec<u8>,
}
impl CaptureContext {
    pub fn declare(schema: String, bytes: Vec<u8>) -> Result<Self, HnnError> {
        if schema.is_empty()
            || !schema
                .bytes()
                .all(|c| c.is_ascii_alphanumeric() || b"-_.".contains(&c))
        {
            return Err(HnnError::ContinuingState {
                what: "a capture context has a named boundary schema",
            });
        }
        Ok(Self { schema, bytes })
    }
    pub fn schema(&self) -> &str {
        &self.schema
    }
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }
}

/// An ingress arrival and a learned material publication are different ACKs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PublicationStage {
    Ingress,
    Learned,
}

/// Complete native current plus its same-publication exterior cursor/output.
/// New native uncertainty must round-trip through ContinuingConstruction's own
/// Constitution codec before this image can claim Join A preservation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PublicationImage {
    stage: PublicationStage,
    source: usize,
    commit: u64,
    publication: u64,
    context: CaptureContext,
    native: ContinuingConstruction,
}
impl PublicationImage {
    pub fn stage(&self) -> PublicationStage {
        self.stage
    }
    pub fn source(&self) -> usize {
        self.source
    }
    pub fn commit(&self) -> u64 {
        self.commit
    }
    /// An original local handle NUMBER, not authority admitted after remount.
    pub fn publication_number(&self) -> u64 {
        self.publication
    }
    pub fn context(&self) -> &CaptureContext {
        &self.context
    }
    pub fn native(&self) -> &ContinuingConstruction {
        &self.native
    }
    /// Cold continuation gets a fresh issuer. The original staged/pending
    /// handles remain invalid; this does not acknowledge ingress again.
    pub fn restore(
        &self,
        reference: &Reference,
        field: &Field,
        current: &Current,
        opening: Constitution,
    ) -> Result<Resident, HnnError> {
        if !field.is_source(self.source) {
            return Err(HnnError::ContinuingState {
                what: "a captured source belongs to its declared Field",
            });
        }
        let resident = reference.mount_construction(field, current, opening, &self.native)?;
        if resident.constitution.commit() != self.commit
            || resident.issuer.count() < self.publication
        {
            return Err(HnnError::ContinuingState {
                what: "a captured current matches its publication identity",
            });
        }
        Ok(resident)
    }
}
impl fmt::Display for PublicationImage {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut context = String::new();
        for byte in &self.context.bytes {
            write!(context, "{byte:02x}")?;
        }
        let native = self.native.to_text();
        write!(
            f,
            "publication-current 1\nstage {}\nsource {}\ncommit {}\npublication {}\ncontext-schema {}\ncontext-hex {}\nnative-bytes {}\n{}",
            match self.stage {
                PublicationStage::Ingress => "ingress",
                PublicationStage::Learned => "learned",
            },
            self.source,
            self.commit,
            self.publication,
            self.context.schema,
            context,
            native.len(),
            native
        )
    }
}
impl FromStr for PublicationImage {
    type Err = HnnError;
    fn from_str(text: &str) -> Result<Self, Self::Err> {
        let mut rest = text;
        fn line<'a>(rest: &mut &'a str, key: &str) -> Result<&'a str, HnnError> {
            let (line, tail) = rest.split_once('\n').ok_or(HnnError::ContinuingState {
                what: "a complete publication image",
            })?;
            *rest = tail;
            line.strip_prefix(key).ok_or(HnnError::ContinuingState {
                what: "the publication image schema",
            })
        }
        if line(&mut rest, "publication-current ")? != "1" {
            return Err(HnnError::ContinuingState {
                what: "the publication image version",
            });
        }
        let number = |s: &str| {
            s.parse::<u64>().map_err(|_| HnnError::ContinuingState {
                what: "a publication image integer",
            })
        };
        let stage = match line(&mut rest, "stage ")? {
            "ingress" => PublicationStage::Ingress,
            "learned" => PublicationStage::Learned,
            _ => {
                return Err(HnnError::ContinuingState {
                    what: "the native publication stage",
                });
            }
        };
        let source = usize::try_from(number(line(&mut rest, "source ")?)?)
            .map_err(|_| HnnError::CountOverflow)?;
        let commit = number(line(&mut rest, "commit ")?)?;
        let publication = number(line(&mut rest, "publication ")?)?;
        if publication == 0 {
            return Err(HnnError::ContinuingState {
                what: "a publication identity was actually issued",
            });
        }
        let schema = line(&mut rest, "context-schema ")?.to_owned();
        let hex = line(&mut rest, "context-hex ")?;
        if hex.len() % 2 != 0 {
            return Err(HnnError::ContinuingState {
                what: "complete context bytes",
            });
        }
        let bytes = hex
            .as_bytes()
            .chunks_exact(2)
            .map(|pair| {
                fn digit(c: u8) -> Option<u8> {
                    match c {
                        b'0'..=b'9' => Some(c - b'0'),
                        b'a'..=b'f' => Some(c - b'a' + 10),
                        _ => None,
                    }
                }
                Ok((digit(pair[0]).ok_or(HnnError::ContinuingState {
                    what: "a context byte",
                })? << 4)
                    | digit(pair[1]).ok_or(HnnError::ContinuingState {
                        what: "a context byte",
                    })?)
            })
            .collect::<Result<Vec<u8>, HnnError>>()?;
        let count = usize::try_from(number(line(&mut rest, "native-bytes ")?)?)
            .map_err(|_| HnnError::CountOverflow)?;
        if rest.len() != count {
            return Err(HnnError::ContinuingState {
                what: "the whole native capture extent",
            });
        }
        Ok(Self {
            stage,
            source,
            commit,
            publication,
            context: CaptureContext::declare(schema, bytes)?,
            native: ContinuingConstruction::from_text(rest)?,
        })
    }
}

/// A refusal BEFORE publication returns the original owned current for correction.
#[derive(Debug)]
pub struct UnpublishedLocalResponse {
    pub resident: Resident,
    pub reason: HnnError,
}

/// No mutable Resident escapes before a complete-current sink succeeds.
/// Dropping this value drops that current; it cannot silently unlock a caller's
/// borrowed Resident. Failed capture returns this SAME owner for retry.
#[must_use = "a committed current must be captured before learning acknowledgment"]
#[derive(Debug)]
pub struct AwaitingCapture<'r, R> {
    reference: &'r Reference,
    resident: Resident,
    response: R,
    staged: StagedId,
    source: usize,
    context: CaptureContext,
}
#[derive(Debug)]
pub enum CaptureError<E> {
    Image(HnnError),
    Persistence(E),
}
#[derive(Debug)]
pub struct CaptureFailure<'r, R, E> {
    publication: AwaitingCapture<'r, R>,
    error: CaptureError<E>,
}
impl<'r, R, E> CaptureFailure<'r, R, E> {
    pub fn error(&self) -> &CaptureError<E> {
        &self.error
    }
    pub fn retry(self) -> AwaitingCapture<'r, R> {
        self.publication
    }
}
impl<'r, R> AwaitingCapture<'r, R> {
    /// Crate-owned composition after the SAME native publisher has completed.
    /// No public caller can construct a capture barrier from numerical faces.
    pub(super) fn from_native_publication(
        reference: &'r Reference, resident: Resident, response: R,
        staged: StagedId, source: usize, context: CaptureContext,
    ) -> Self {
        Self { reference, resident, response, staged, source, context }
    }

    pub fn commit(&self) -> u64 {
        self.resident.constitution.commit()
    }
    pub fn context(&self) -> &CaptureContext {
        &self.context
    }
    pub fn image(&self) -> Result<PublicationImage, HnnError> {
        let _cost = crate::hnn::constitution::migration_profile::Span::begin("capture.image", None);
        Ok(PublicationImage {
            stage: PublicationStage::Learned,
            source: self.source,
            commit: self.commit(),
            publication: self.staged.number(),
            context: self.context.clone(),
            native: self
                .reference
                .continuing_construction(&self.resident, self.source)?,
        })
    }
    /// The exterior sink must atomically replace and synchronize the complete
    /// image before returning Ok. Its error never repeats the native publication.
    pub fn try_capture<E>(
        self,
        sink: impl FnOnce(&PublicationImage) -> Result<(), E>,
    ) -> Result<CapturedPublication<R>, CaptureFailure<'r, R, E>> {
        let _cost = crate::hnn::constitution::migration_profile::Span::begin("capture.try_capture", None);
        let image = match self.image() {
            Ok(image) => image,
            Err(error) => {
                return Err(CaptureFailure {
                    publication: self,
                    error: CaptureError::Image(error),
                });
            }
        };
        if let Err(error) = sink(&image) {
            return Err(CaptureFailure {
                publication: self,
                error: CaptureError::Persistence(error),
            });
        }
        Ok(CapturedPublication {
            resident: self.resident,
            response: self.response,
            staged: self.staged,
            image,
        })
    }
}

/// Capture is durable; next mutation still waits on the device/continuation ACK.
#[must_use = "a durable publication must finish its matching acknowledgment"]
#[derive(Debug)]
pub struct CapturedPublication<R> {
    resident: Resident,
    response: R,
    staged: StagedId,
    image: PublicationImage,
}
#[derive(Debug)]
pub struct AcknowledgmentFailure<R, E> {
    publication: CapturedPublication<R>,
    error: E,
}
impl<R, E> AcknowledgmentFailure<R, E> {
    pub fn error(&self) -> &E {
        &self.error
    }
    pub fn retry(self) -> CapturedPublication<R> {
        self.publication
    }
}
/// Issued only after complete capture and the matching continuation ACK.
#[derive(Debug)]
pub struct LearningAcknowledgment {
    staged: StagedId,
    commit: u64,
}
impl LearningAcknowledgment {
    pub fn staged(&self) -> StagedId {
        self.staged
    }
    pub fn commit(&self) -> u64 {
        self.commit
    }
}
impl<R> CapturedPublication<R> {
    pub fn image(&self) -> &PublicationImage {
        &self.image
    }
    /// Device adapters verify their own issuance/layout generation here. A
    /// failure retains this captured point; the material operation is not rerun.
    pub fn acknowledge<E>(
        self,
        ack: impl FnOnce(&PublicationImage) -> Result<(), E>,
    ) -> Result<(Resident, R, LearningAcknowledgment), AcknowledgmentFailure<R, E>> {
        let _cost = crate::hnn::constitution::migration_profile::Span::begin("capture.ack", None);
        if let Err(error) = ack(&self.image) {
            return Err(AcknowledgmentFailure {
                publication: self,
                error,
            });
        }
        let acknowledgment = LearningAcknowledgment {
            staged: self.staged,
            commit: self.image.commit,
        };
        Ok((self.resident, self.response, acknowledgment))
    }
}

impl Reference {
    /// Existing native local publication, then an OWNED capture barrier. The
    /// source and exterior context identify that publication's complete boundary.
    #[allow(clippy::too_many_arguments)]
    pub fn respond_locally_capturable_realized<'r>(
        &'r self,
        mut resident: Resident,
        staged: StagedId,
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
        // Capture feasibility of this declared source is checked before material
        // publication. Final whole-image construction remains fallible and owned.
        if !resident.field.is_source(source) {
            return Err(UnpublishedLocalResponse {
                resident,
                reason: HnnError::ContinuingState {
                    what: "the publication's actual source ring",
                },
            });
        }
        let response = if consolidate {
            self.respond_locally_consolidating_realized(
                &mut resident,
                staged,
                law,
                audit,
                arithmetic,
            )
        } else {
            self.respond_locally_realized(&mut resident, staged, law, audit, arithmetic)
        };
        match response {
            Ok(response) => Ok(AwaitingCapture {
                reference: self,
                resident,
                response,
                staged,
                source,
                context,
            }),
            Err(reason) => Err(UnpublishedLocalResponse { resident, reason }),
        }
    }

    /// The existing same-comparison passive-mode publication, held by the same
    /// whole-current capture barrier. A held structural action still captures
    /// its ordinary successor; neither capture retry nor ACK repeats learning.
    #[allow(clippy::too_many_arguments)]
    pub fn respond_locally_with_reached_mode_capturable_realized<'r>(
        &'r self,
        mut resident: Resident,
        candidate: &ReachedModeClosure,
        source: usize,
        context: CaptureContext,
        law: &LocalResponseLaw,
        audit: LocalResponseAuditRequest,
        consolidate: bool,
        reserve: &mut DeclarationReserve,
        arithmetic: &mut dyn LocalResponseArithmetic,
    ) -> Result<
        (AwaitingCapture<'r, LocalResponseReturn<ConstitutiveResponseReading>>, ModeBirthOutcome),
        UnpublishedLocalResponse,
    > {
        if !resident.field.is_source(source) {
            return Err(UnpublishedLocalResponse {
                resident,
                reason: HnnError::ContinuingState {
                    what: "the publication's actual source ring",
                },
            });
        }
        let staged = candidate.port().staged();
        match self.respond_locally_with_reached_mode_realized(
            &mut resident, candidate, law, consolidate, audit, reserve, arithmetic,
        ) {
            Ok(published) => Ok((AwaitingCapture {
                reference: self,
                resident,
                response: published.ordinary,
                staged,
                source,
                context,
            }, published.birth)),
            Err(reason) => Err(UnpublishedLocalResponse { resident, reason }),
        }
    }

}

/// An actual source arrival held for whole-current capture, independently of learning.
#[must_use = "an ingress current must be captured before its ingress acknowledgment"]
#[derive(Debug)]
pub struct AwaitingIngressCapture<'r> {
    reference: &'r Reference,
    resident: Resident,
    moment: MomentId,
    response: IngestReturn,
    source: usize,
    context: CaptureContext,
}
#[derive(Debug)]
pub struct IngressCaptureFailure<'r, E> {
    publication: AwaitingIngressCapture<'r>,
    error: CaptureError<E>,
}
impl<'r, E> IngressCaptureFailure<'r, E> {
    pub fn error(&self) -> &CaptureError<E> {
        &self.error
    }
    pub fn retry(self) -> AwaitingIngressCapture<'r> {
        self.publication
    }
}
#[must_use = "finish the captured ingress acknowledgment before continuing"]
#[derive(Debug)]
pub struct CapturedIngress {
    resident: Resident,
    moment: MomentId,
    response: IngestReturn,
    image: PublicationImage,
}
#[derive(Debug)]
pub struct IngressAcknowledgmentFailure<E> {
    publication: CapturedIngress,
    error: E,
}
impl<E> IngressAcknowledgmentFailure<E> {
    pub fn error(&self) -> &E {
        &self.error
    }
    pub fn retry(self) -> CapturedIngress {
        self.publication
    }
}
#[derive(Debug)]
pub struct IngressAcknowledgment {
    moment: MomentId,
    commit: u64,
}
impl IngressAcknowledgment {
    pub fn moment(&self) -> MomentId {
        self.moment
    }
    pub fn commit(&self) -> u64 {
        self.commit
    }
}
impl<'r> AwaitingIngressCapture<'r> {
    pub fn image(&self) -> Result<PublicationImage, HnnError> {
        let _cost = crate::hnn::constitution::migration_profile::Span::begin("capture.image", None);
        Ok(PublicationImage {
            stage: PublicationStage::Ingress,
            source: self.source,
            commit: self.resident.constitution.commit(),
            publication: self.moment.number(),
            context: self.context.clone(),
            native: self
                .reference
                .continuing_construction(&self.resident, self.source)?,
        })
    }
    pub fn try_capture<E>(
        self,
        sink: impl FnOnce(&PublicationImage) -> Result<(), E>,
    ) -> Result<CapturedIngress, IngressCaptureFailure<'r, E>> {
        let _cost = crate::hnn::constitution::migration_profile::Span::begin("capture.try_capture", None);
        let image = match self.image() {
            Ok(image) => image,
            Err(error) => {
                return Err(IngressCaptureFailure {
                    publication: self,
                    error: CaptureError::Image(error),
                });
            }
        };
        if let Err(error) = sink(&image) {
            return Err(IngressCaptureFailure {
                publication: self,
                error: CaptureError::Persistence(error),
            });
        }
        Ok(CapturedIngress {
            resident: self.resident,
            moment: self.moment,
            response: self.response,
            image,
        })
    }
}
impl CapturedIngress {
    pub fn image(&self) -> &PublicationImage {
        &self.image
    }
    pub fn acknowledge<E>(
        self,
        ack: impl FnOnce(&PublicationImage) -> Result<(), E>,
    ) -> Result<(Resident, IngestReturn, IngressAcknowledgment), IngressAcknowledgmentFailure<E>>
    {
        let _cost = crate::hnn::constitution::migration_profile::Span::begin("capture.ack", None);
        if let Err(error) = ack(&self.image) {
            return Err(IngressAcknowledgmentFailure {
                publication: self,
                error,
            });
        }
        let acknowledgment = IngressAcknowledgment {
            moment: self.moment,
            commit: self.image.commit,
        };
        Ok((self.resident, self.response, acknowledgment))
    }
}
impl Reference {
    /// Execute exactly one native ingress, then retain its owned current until
    /// durable capture and the separate ingress ACK. Refusal returns that current.
    pub fn ingest_capturable<'r>(
        &'r self,
        mut resident: Resident,
        moment: Option<&MomentId>,
        cells: &Encoded,
        source: usize,
        context: CaptureContext,
    ) -> Result<AwaitingIngressCapture<'r>, UnpublishedLocalResponse> {
        if !resident.field.is_source(source) {
            return Err(UnpublishedLocalResponse {
                resident,
                reason: HnnError::ContinuingState {
                    what: "the ingress publication's actual source ring",
                },
            });
        }
        match self.ingest(&mut resident, moment, cells) {
            Ok((moment, response)) => Ok(AwaitingIngressCapture {
                reference: self,
                resident,
                moment,
                response,
                source,
                context,
            }),
            Err(reason) => Err(UnpublishedLocalResponse { resident, reason }),
        }
    }
}

#[cfg(test)]
mod tests;
