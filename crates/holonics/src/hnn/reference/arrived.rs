//! **The arrived comparison and the deposit's admitted successor**, shared by every realization of
//! the execution port (the host [`Reference`] and the card's resident, `holonics-cuda`).
//!
//! [definition; agent-inferred, October 11; the
//! [prior certificate record](../../../../../research/records/2026-10-10_THE_RECEIVING_PRIORS_MOVE_IS_A_CANDIDATE_CERTIFIED_BY_THE_RECEIVING_COMPARISON.md)
//! §2, §4a; device debt #76] A port's deposit is one law whatever executes its words:
//! 1. the deposit's own compared window, bound by identity ([`ArrivedComparison::binds`]);
//! 2. the staged deposit's successors through the checked publication ([`Successors::of`]: the
//!    moving pass, and the held successor where a located receiving prior moved);
//! 3. the arrived targets re-read at each successor in the same producing context, each read as its
//!    population code `L` and its exact phase excess `X` against the stored target phases
//!    ([`ArrivedComparison::read`]);
//! 4. the admission ([`crate::hnn::word::continuation::decide`], the held successor the producing
//!    side), its [`PriorCertificate`] attached whichever branch wins, and only the selected
//!    successor and its re-read handed back ([`Successors::admitted`]).
//!
//! A realization supplies only how a successor's faces are read (its word, its charts, its tree);
//! the binding, the successors, the target phases, the code, the excess, the witness and the
//! decision are these owners'. The card's port reads its own executed faces into
//! [`ArrivedComparison::read`] and publishes through [`Successors`], so a card cannot commit a moved
//! candidate the receiving comparison did not admit.

use super::*;
use crate::hnn::constitution::DepositReading;
use crate::hnn::ratio::{Face, ReceivingFaceRatio};

/// [definition; agent-inferred, October 11; the prior certificate record §2, §4a] **The compared
/// window the first law re-reads** (the arrived operand without its realization's opening): the last
/// compared pending ratio (its producing anchor `λ`, its moment copy `M` and its receiving phases),
/// its `A` target cells, the target phases the compare read in the cut's frame (its branch and one
/// phase per target), and the staged handle that compare produced. It is bounded (one), and its bits
/// are counted with the resident's state ([`ArrivedComparison::bits`]).
#[derive(Clone, Debug)]
pub struct ArrivedComparison {
    ratio: PendingRatio,
    targets: Vec<usize>,
    /// The targets' phases in the cut's frame, from the compare that set this operand: a re-read's
    /// phase excess is read against them.
    anchors: TargetPhases,
    /// The staged handle the compare that set this operand produced: a deposit re-reads (and
    /// certifies on) only its own compared window, and a staged deposit from an earlier compare is
    /// refused ([`HnnError::ReplacedComparison`]). `None` after a restore, which admits no open
    /// staged handle.
    staged: Option<StagedId>,
    /// Soft observation: actual peer faces on the admitted identity contact. No categorical
    /// cells or categorical target phases are invented for this receiving comparison.
    peer: Option<(Vec<Face>, BigInt)>,
}

/// [definition; agent-inferred, October 10; the prior certificate record §2] **One re-read of the
/// arrived targets at a constitution**: the code under the receiver's population (ruling A, the
/// ledger's reading) and the Holon ratio of the re-read faces against the arrived target phases (its
/// exact phase excess and the faces the reading-identity witness compares).
#[derive(Clone, Debug)]
pub struct ArrivedReading {
    pub code: ExactInterval,
    pub ratio: ArrivedRatio,
}

/// The arrived reading's actual ratio, retaining which observation law produced it.
#[derive(Clone, Debug)]
pub enum ArrivedRatio {
    Categorical(HolonRatio),
    Paired { ratio: ReceivingFaceRatio, excess: Rat },
}

impl ArrivedRatio {
    pub fn excess(&self) -> Rat {
        match self {
            Self::Categorical(ratio) => ratio.excess(),
            Self::Paired { excess, .. } => excess.clone(),
        }
    }

    fn reading_identity(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Categorical(a), Self::Categorical(b)) =>
                crate::hnn::word::continuation::reading_identity(a, b),
            (Self::Paired { ratio: a, .. }, Self::Paired { ratio: b, .. }) =>
                crate::hnn::word::continuation::receiving_reading_identity(a, b),
            _ => false,
        }
    }
}

/// The target phases a compared ratio read, every phase a station ([`HolonRatio::compare`]).
fn compared_anchors(holon: &HolonRatio) -> TargetPhases {
    TargetPhases {
        branch: holon
            .phases()
            .first()
            .map_or_else(BigInt::zero, |phase| phase.branch.clone()),
        phases: holon
            .phases()
            .iter()
            .map(|phase| phase.target_phase.clone())
            .collect(),
    }
}

impl ArrivedComparison {
    /// **The window a compare arrived on**: its pending ratio, its targets, the target phases its
    /// Holon ratio read, and the staged handle it produced.
    pub fn compared(
        ratio: PendingRatio,
        targets: Vec<usize>,
        holon: &HolonRatio,
        staged: StagedId,
    ) -> Self {
        Self {
            ratio,
            targets,
            anchors: compared_anchors(holon),
            staged: Some(staged),
            peer: None,
        }
    }

    /// The window a restored passage carries: no staged handle is open after a restore.
    pub(crate) fn restored(ratio: PendingRatio, targets: Vec<usize>, anchors: TargetPhases) -> Self {
        Self {
            ratio,
            targets,
            anchors,
            staged: None,
            peer: None,
        }
    }

    pub(super) fn paired(
        ratio: PendingRatio, peer: Vec<Face>, branch: BigInt, staged: StagedId,
    ) -> Self {
        Self {
            ratio, targets: Vec::new(), anchors: TargetPhases { branch: branch.clone(), phases: Vec::new() },
            staged: Some(staged), peer: Some((peer, branch)),
        }
    }

    pub(super) fn is_paired(&self) -> bool { self.peer.is_some() }

    pub(super) fn read_paired(&self, faces: Faces) -> Result<ArrivedReading, HnnError> {
        let (peer, branch) = self.peer.as_ref().ok_or(HnnError::Unadmitted {
            reason: "the actual paired observation for this arrived window",
        })?;
        let ratio = ReceivingFaceRatio::compare_partition(
            faces, peer.iter().cloned().map(Some).collect(), branch.clone(),
        )?;
        let code = ratio.code_length()?;
        let excess = ratio.excess()?;
        Ok(ArrivedReading { code, ratio: ArrivedRatio::Paired { ratio, excess } })
    }

    /// The compared pending ratio.
    pub fn ratio(&self) -> &PendingRatio {
        &self.ratio
    }

    /// The compared target cells, one per receiving phase.
    pub fn targets(&self) -> &[usize] {
        &self.targets
    }

    /// The target phases the compare read in the cut's frame.
    pub fn anchors(&self) -> &TargetPhases {
        &self.anchors
    }

    /// **The deposit's own compared window, bound by identity** before any successor is formed: a
    /// staged deposit whose window a later compare replaced is refused
    /// ([`HnnError::ReplacedComparison`]).
    pub fn binds(&self, staged: StagedId) -> Result<(), HnnError> {
        if self.staged != Some(staged) {
            return Err(HnnError::ReplacedComparison {
                staged: staged.number(),
            });
        }
        Ok(())
    }

    /// A fork that leaves its staged deposits with its origin binds no staged handle.
    pub(crate) fn unstage(&mut self) {
        self.staged = None;
    }

    /// A fork's copy binds the staged handle its own issuer re-issued.
    pub(crate) fn reissue(&mut self, issuer: &Issuer) -> Result<(), HnnError> {
        self.staged = self.staged.map(|id| issuer.reissued(id)).transpose()?;
        Ok(())
    }

    /// **The arrived targets read at a constitution** from the faces a realization executed and the
    /// constitution's tree read at the targets' addresses (`against`): the population's code
    /// (ruling A) and the Holon ratio against the stored target phases ([`ArrivedReading`]).
    pub fn read(
        &self,
        constitution: &Constitution,
        against: Against,
    ) -> Result<ArrivedReading, HnnError> {
        if self.is_paired() {
            return Err(HnnError::Unadmitted { reason: "a paired arrival rereads its actual peer faces" });
        }
        let scored = self.ratio.scored(constitution, &against, &self.targets)?;
        let ratio = HolonRatio::compare(against.faces, &self.targets, &self.anchors)?;
        Ok(ArrivedReading {
            code: window_code_length(&scored.model)?,
            ratio: ArrivedRatio::Categorical(ratio),
        })
    }

    /// **The exact bits of the compared window**: the pending ratio, every target, and the target
    /// phases (the branch and each phase's numerator and denominator, each with its sign). A
    /// realization adds its opening's bits.
    pub fn bits(&self) -> u64 {
        let rat = |x: &Rat| x.numer().bits() + x.denom().bits() + 1;
        self.ratio.bits()
            + self
                .targets
                .iter()
                .map(|target| BigInt::from(*target).bits() + 1)
                .sum::<u64>()
            + self.anchors.branch.bits()
            + 1
            + self.anchors.phases.iter().map(rat).sum::<u64>()
            + self.peer.as_ref().map_or(0, |(faces, branch)| {
                branch.bits() + 1 + faces.iter().map(|face| face.observation().bits()).sum::<u64>()
            })
    }
}

/// [definition; agent-inferred, October 11; the prior certificate record §2; the enforcement record
/// §3] **A staged deposit's successors**: the moving pass (each located receiving prior moved to its
/// member, the candidate) and, only where a prior moved, the held successor (the same deposit with
/// every prior held, the certified descent). Formed only through the checked publication
/// ([`Successors::of`]), and committed only through the receiving comparison's admission
/// ([`Successors::admitted`]): no realization publishes a moved candidate unadmitted.
#[derive(Debug)]
pub struct Successors {
    moved: (Constitution, DepositReading),
    held: Option<(Constitution, DepositReading)>,
}

/// [definition; agent-inferred, October 11] **The admitted successor**: the constitution to commit,
/// its deposit reading (with the [`PriorCertificate`] where a prior moved), the arrived targets'
/// code at it (the first law's deposition step), and what the realization's re-read of it carried
/// (its charts and readings). Nothing of the unchosen successor is returned.
#[derive(Debug)]
pub struct Successor<T> {
    pub constitution: Constitution,
    pub reading: DepositReading,
    pub reread: ExactInterval,
    pub read: T,
}

impl Successors {
    /// Only the native precision owner constructs this checked token. Source/issuer
    /// admission and actual candidate certificates precede it; this merely retains
    /// the same moving/held pair for the existing prior and publication law.
    pub(super) fn from_precision(
        candidates: crate::hnn::constitution::coarsening::CertifiedPrecisionSuccessors,
    ) -> Self {
        let (moved, held) = candidates.into_parts();
        Self { moved, held }
    }

    /// **The checked publication's successors** of a staged deposit on `predecessor`: refused
    /// unless `issuer`'s occurrence staged it and it was computed on this material at this commit
    /// ([`Constitution::published`]); a successor past `B_Θ` is answered by forgetting, and one no
    /// forgetting fits is refused with [`HnnError::ConstitutionBudget`] (from either pass). The held
    /// successor is formed only where the moving pass moved a located prior.
    pub fn of(
        predecessor: &Constitution,
        deposit: &Deposit,
        retained: &BTreeSet<Locus>,
        issuer: &Issuer,
    ) -> Result<Self, HnnError> {
        let moved = predecessor.published(deposit, retained, issuer)?;
        let held = if moved.1.prior_moved() {
            Some(predecessor.deposited_within_holding_priors(deposit, retained)?)
        } else {
            None
        };
        Ok(Self { moved, held })
    }

    /// The moving pass's successor (every successor's tree and every law but the priors' moves are
    /// the same).
    pub fn moved(&self) -> &Constitution {
        &self.moved.0
    }

    /// The held successor, where a located prior moved.
    pub fn held(&self) -> Option<&Constitution> {
        self.held.as_ref().map(|(held, _)| held)
    }

    /// **The admitted successor** (the prior certificate record §2): `reread` reads the arrived
    /// targets at the moved successor and then, where a prior moved, at the held one, each in the
    /// same producing context. With `(L_h, X_h)` and `(L_m, X_m)` their codes and excesses, the move
    /// commits iff `continuation::decide` admits it with the held successor the producing side
    /// (`upper(L_m) < lower(L_h)` and `X_m ≤ X_h`, or the reading-identity witness and `X_m < X_h`);
    /// otherwise the held successor commits whole. The certificate is attached whichever wins. A
    /// refused re-read refuses the whole; the caller has published nothing.
    pub fn admitted<T>(
        self,
        mut reread: impl FnMut(&Constitution) -> Result<(ArrivedReading, T), HnnError>,
    ) -> Result<Successor<T>, HnnError> {
        let Self {
            moved: (moved, moved_reading),
            held,
        } = self;
        let (moved_read, moved_carried) = reread(&moved)?;
        let Some((held, held_reading)) = held else {
            return Ok(Successor {
                constitution: moved,
                reading: moved_reading,
                reread: moved_read.code,
                read: moved_carried,
            });
        };
        let (held_read, held_carried) = reread(&held)?;
        let certificate = PriorCertificate {
            held: (held_read.code.clone(), held_read.ratio.excess()),
            moved: (moved_read.code.clone(), moved_read.ratio.excess()),
            decision: crate::hnn::word::continuation::decide(
                &held_read.code,
                &held_read.ratio.excess(),
                &moved_read.code,
                &moved_read.ratio.excess(),
                held_read.ratio.reading_identity(&moved_read.ratio),
            ),
        };
        if certificate.decision.is_ok() {
            let mut reading = moved_reading;
            reading.prior_certificate = Some(certificate);
            Ok(Successor {
                constitution: moved,
                reading,
                reread: moved_read.code,
                read: moved_carried,
            })
        } else {
            let mut reading = held_reading;
            reading.prior_certificate = Some(certificate);
            Ok(Successor {
                constitution: held,
                reading,
                reread: held_read.code,
                read: held_carried,
            })
        }
    }
}
