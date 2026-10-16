//! A declared ordering of co-present passage cells at one material cut.
//!
//! This is the host schedule contract, not an aggregate deposit implementation. A round reads
//! one frozen constitution; its tree/population/prior have exactly one publishing owner. Reading
//! several residents then averaging their successors is not this operation. Only width one is
//! specified here: each passage's lattice carry stays sequential. More than one passage changes
//! the online learning schedule even at width one.
//!
//! The single-passage case retains the existing resident across section boundaries. In particular
//! this contract neither resets carry/address/chart warm starts nor moves the listener's
//! section-end precision event to every round. Those would invalidate online equivalence.

/// One passage's exterior learning index and number of target cells.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PassageExtent {
    pub learning_index: usize,
    pub target_cells: usize,
}

/// A cell's passage lane and its canonical reduction address.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RoundCell {
    pub lane: usize,
    pub learning_index: usize,
    pub cell_index: usize,
}

/// Refusals at the schedule boundary, before any resident is changed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ScheduleError {
    EmptyCohort,
    EmptyPassage,
    UnorderedPassages,
    UnsupportedWindow,
    ExtentOverflow,
    AggregateDepositRequired,
}

/// Immutable width-one round geometry, ordered by learning index then cell index.
///
/// A completed lane is absent, never padded with a fake comparison. `cells` only describes a
/// round; it does not advance a resident or assert that a deposit succeeded.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CohortSchedule {
    passages: Vec<PassageExtent>,
    total_cells: usize,
    rounds: usize,
}

impl CohortSchedule {
    pub fn new(passages: Vec<PassageExtent>, window: usize) -> Result<Self, ScheduleError> {
        if window != 1 {
            return Err(ScheduleError::UnsupportedWindow);
        }
        if passages.is_empty() {
            return Err(ScheduleError::EmptyCohort);
        }
        if passages.iter().any(|p| p.target_cells == 0) {
            return Err(ScheduleError::EmptyPassage);
        }
        if passages
            .windows(2)
            .any(|p| p[0].learning_index >= p[1].learning_index)
        {
            return Err(ScheduleError::UnorderedPassages);
        }
        let total_cells = passages.iter().try_fold(0usize, |n, p| {
            n.checked_add(p.target_cells)
                .ok_or(ScheduleError::ExtentOverflow)
        })?;
        let rounds = passages.iter().map(|p| p.target_cells).max().unwrap_or(0);
        Ok(Self {
            passages,
            total_cells,
            rounds,
        })
    }

    pub fn passages(&self) -> &[PassageExtent] {
        &self.passages
    }
    pub fn total_cells(&self) -> usize {
        self.total_cells
    }
    pub fn rounds(&self) -> usize {
        self.rounds
    }

    pub fn cells(&self, round: usize) -> impl Iterator<Item = RoundCell> + '_ {
        self.passages
            .iter()
            .enumerate()
            .filter_map(move |(lane, p)| {
                (round < p.target_cells).then_some(RoundCell {
                    lane,
                    learning_index: p.learning_index,
                    cell_index: round,
                })
            })
    }

    /// Gate the current single-resident online oracle. Larger cohorts require one combined
    /// certified deposit, which the existing ExecutionPort does not yet expose.
    pub fn require_online(&self) -> Result<(), ScheduleError> {
        if self.passages.len() == 1 {
            Ok(())
        } else {
            Err(ScheduleError::AggregateDepositRequired)
        }
    }
}

/// Complete native return from one cell's read, comparison and publication.
/// Ingestion and exterior section-end events remain with their existing caller.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OnlineRoundReturn {
    pub refined: crate::receiver::reception::InteractionReturn<
        super::ratio::Faces,
        (),
        (),
        Vec<super::receiving::ReceivingPhases>,
        super::port::PortReceipt,
    >,
    pub compared: crate::receiver::reception::InteractionReturn<
        super::ratio::HolonRatio,
        super::port::Pullback,
        super::port::Deposit,
        Vec<super::receiving::ReceivingPhases>,
        super::port::PortReceipt,
    >,
    pub deposited: crate::receiver::reception::InteractionReturn<
        (),
        (),
        super::constitution::DepositReading,
        Vec<super::receiving::ReceivingPhases>,
        super::port::PortReceipt,
    >,
}

type RefineReturn = crate::receiver::reception::InteractionReturn<
    super::ratio::Faces,
    (),
    (),
    Vec<super::receiving::ReceivingPhases>,
    super::port::PortReceipt,
>;
type CompareReturn = crate::receiver::reception::InteractionReturn<
    super::ratio::HolonRatio,
    super::port::Pullback,
    super::port::Deposit,
    Vec<super::receiving::ReceivingPhases>,
    super::port::PortReceipt,
>;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum OnlinePhase {
    Ready,
    Pending(super::port::PendingId),
    Staged(super::port::StagedId),
    Complete,
    Stopped,
}

/// A singleton dispatcher retaining the native pending/staged handle across refusals.
/// It neither clones nor rolls back the resident. Retry continues at the verb that refused,
/// including the native finite-comparison halving cursor. A budget stop has exactly the native
/// stopped/consumed-handle semantics. B > 1 is refused at construction.
#[derive(Debug)]
pub struct OnlineRound {
    moment: super::port::MomentId,
    phases: super::receiving::ReceivingPhases,
    target: super::encoding::Encoded,
    phase: OnlinePhase,
    refined: Option<RefineReturn>,
    compared: Option<CompareReturn>,
}

impl OnlineRound {
    pub fn new(
        schedule: &CohortSchedule,
        round: usize,
        moment: super::port::MomentId,
        phases: super::receiving::ReceivingPhases,
        target: super::encoding::Encoded,
    ) -> Result<Self, super::HnnError> {
        schedule
            .require_online()
            .map_err(|_| super::HnnError::Unadmitted {
                reason: "multi-passage rounds require one certified aggregate deposit",
            })?;
        if schedule.cells(round).count() != 1 || phases.aperture() != 1 || target.len() != 1 {
            return Err(super::HnnError::Unadmitted {
                reason: "an active singleton round reads and compares exactly one cell",
            });
        }
        Ok(Self {
            moment,
            phases,
            target,
            phase: OnlinePhase::Ready,
            refined: None,
            compared: None,
        })
    }

    pub fn pending(&self) -> Option<super::port::PendingId> {
        if let OnlinePhase::Pending(id) = self.phase {
            Some(id)
        } else {
            None
        }
    }
    pub fn staged(&self) -> Option<super::port::StagedId> {
        if let OnlinePhase::Staged(id) = self.phase {
            Some(id)
        } else {
            None
        }
    }

    /// Correct a refused target before comparison succeeds; a staged target cannot be replaced.
    pub fn replace_target(
        &mut self,
        target: super::encoding::Encoded,
    ) -> Result<(), super::HnnError> {
        if !matches!(self.phase, OnlinePhase::Ready | OnlinePhase::Pending(_)) || target.len() != 1
        {
            return Err(super::HnnError::Unadmitted {
                reason: "only an unconsumed singleton target may be replaced",
            });
        }
        self.target = target;
        Ok(())
    }

    pub fn advance(
        &mut self,
        port: &super::reference::Reference,
        resident: &mut super::reference::Resident,
    ) -> Result<OnlineRoundReturn, super::HnnError> {
        use super::port::ExecutionPort;
        if self.phase == OnlinePhase::Ready {
            let (id, returned) = port.refine(resident, &self.moment, &self.phases)?;
            self.refined = Some(returned);
            self.phase = OnlinePhase::Pending(id);
        }
        if let OnlinePhase::Pending(id) = self.phase {
            let (staged, returned) = port.compare(resident, id, &self.target)?;
            self.compared = Some(returned);
            self.phase = OnlinePhase::Staged(staged);
        }
        if let OnlinePhase::Staged(id) = self.phase {
            let deposited = match port.deposit(resident, id) {
                Ok(returned) => returned,
                Err(error @ super::HnnError::ConstitutionBudget { .. }) => {
                    // Native budget refusal consumes its staged handle and marks the resident stopped.
                    self.phase = OnlinePhase::Stopped;
                    return Err(error);
                }
                Err(error) => return Err(error),
            };
            self.phase = OnlinePhase::Complete;
            return Ok(OnlineRoundReturn {
                refined: self.refined.take().expect("refine completed before stage"),
                compared: self
                    .compared
                    .take()
                    .expect("compare completed before stage"),
                deposited,
            });
        }
        if self.phase == OnlinePhase::Stopped {
            return Err(super::HnnError::DepositsStopped {
                commit: resident.constitution().commit(),
            });
        }
        Err(super::HnnError::Unadmitted {
            reason: "a completed singleton round cannot publish twice",
        })
    }
}
