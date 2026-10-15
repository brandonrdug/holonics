//! One paired receiving comparison, two own pullbacks and an atomic material publication.
//! Refs #73 #62. Each participant keeps its own Gram, carry and certified step.

use super::*;

mod recorded;
pub use recorded::RecordedPairedContact;

/// The ordinary publication's front admission, shared with the local material response.
/// This borrows the actual issued deposit and arrived comparison; it creates no successor.
pub(super) struct AdmittedDeposit<'r> {
    pub(super) slot: &'r StagedSlot,
    pub(super) arrived: &'r Arrived,
}

pub(super) fn admit_staged_deposit(
    resident: &Resident,
    staged: StagedId,
) -> Result<AdmittedDeposit<'_>, HnnError> {
    let recorded = resident.recording.as_ref().map(|carry| carry.ring());
    if recorded.is_some() {
        resident.admit_recorded_current()?;
    } else {
        resident.admit_exact_current()?;
    }
    resident.issuer.admit(&staged)?;
    let slot = resident.staged.get(&staged).ok_or(HnnError::UnknownHandle {
        handle: Handle::Staged(staged),
    })?;
    // A held recording remains valid only while its ring's material does not move.
    if let Some(ring) = recorded
        && slot.deposit.loci().iter().any(
            |locus| matches!(locus, Locus::Element(g) | Locus::Resonator(g) if *g == ring),
        )
    {
        return Err(HnnError::Unadmitted {
            reason: "a deposit beside a held recording leaves the recorded ring's material unmoved",
        });
    }
    let arrived = resident.arrived.as_ref().ok_or(HnnError::Shape {
        what: "the arrived targets a staged deposit was compared on",
        expected: 1,
        found: 0,
    })?;
    arrived.comparison.binds(staged)?;
    Ok(AdmittedDeposit { slot, arrived })
}

/// Every fallible part of the ordinary deposition law, behind the actual exclusive borrow.
/// Dropping a prepared publication leaves its constitution, charts, tally and ledger unchanged.
#[must_use = "preparation publishes only when consumed by commit"]
pub(super) struct PreparedDepositPublication<'r> {
    owner: &'r mut Resident,
    staged: StagedId,
    next: Constitution,
    charts: Charts,
    tally: ChartTally,
    ledger: EnclosedLedger,
    returned: DepositReturn,
    deposited: Duration,
    reread: Duration,
}

impl<'r> PreparedDepositPublication<'r> {
    pub(super) fn prepare(resident: &'r mut Resident, staged: StagedId) -> Result<Self, HnnError> {
        Self::prepare_with(resident, staged, Successors::of, |_, _| Ok(()))
    }

    /// The SAME checked publication, with a crate-owned certified candidate former.
    /// Every native admission, actual arrived reread/chart/tally/ledger check and
    /// infallible commit remains this owner's; the hook does not publish anything.
    pub(super) fn prepare_with(
        resident: &'r mut Resident,
        staged: StagedId,
        form: impl FnOnce(&Constitution, &Deposit, &BTreeSet<Locus>, &Issuer) -> Result<Successors, HnnError>,
        mut validate: impl FnMut(&Constitution, &ArrivedReading) -> Result<(), HnnError>,
    ) -> Result<Self, HnnError> {
        let AdmittedDeposit { slot, arrived } = admit_staged_deposit(resident, staged)?;
        let field = resident.field.clone();
        let start = Instant::now();
        let retention = resident.retention();
        // The checked publication's successors ([`Successors::of`]): the moving pass, the
        // certified descent with each located receiving prior moved to its member (the candidate
        // the receiving comparison certifies below), and the held successor where a prior moved. A
        // successor past `B_Θ` is answered by forgetting inside the constitution's deposit; one no
        // forgetting fits is refused and its staged deposit discarded, and the resident deposits its
        // next window on its own (the forgetting record §6): nothing stops.
        let successors = form(
            &resident.constitution,
            &slot.deposit,
            &retention,
            &resident.issuer,
        )?;
        // Every fallible step is taken on the successor before anything is published, so a refusal
        // leaves the predecessor, the ledger and the staged deposit as they were (review S12).
        let deposited = start.elapsed();
        let start = Instant::now();
        // The successor re-read can refuse late (for example, a newly certified loaded resonator
        // chart). Keep its chart and tally writes private until the receipt and first-law ledger
        // also accept the same reread. Where a prior moved, both successors are re-read, each with
        // its own charts, and the move commits only when the admission admits it with the held
        // successor the producing side; otherwise the held successor commits whole
        // ([`Successors::admitted`]).
        let charts = &resident.charts;
        let Successor {
            constitution: next,
            reading,
            reread,
            read: (readings, next_charts),
        } = successors.admitted(|successor| {
            let mut charts = charts.clone();
            #[cfg(test)]
            refuse_test_reread(resident.issuer.occurrence())?;
            let Reread { reading, readings } = arrived.reread(&field, successor, &mut charts)?;
            validate(successor, &reading)?;
            Ok((reading, (readings, charts)))
        })?;
        let mut next_tally = resident.tally.clone();
        next_tally.read(&readings);
        let reread_time = start.elapsed();
        let mut work = ExactWork::nothing();
        work.stepped();
        work.resident(reading.bits);
        let zero_ticks = vec![0u64; field.rings().len()];
        let port_receipt = receipt(
            &field,
            &zero_ticks,
            &Rat::one(),
            work,
            ReceiptDetail::Deposit {
                reading: reading.clone(),
                reread: reread.clone(),
            },
        )?;
        // The ledger's step refuses before it moves (`EnclosedLedger::deposit`).
        let mut next_ledger = resident.ledger.clone();
        next_ledger.deposit(reread)?;
        Ok(Self {
            owner: resident,
            staged,
            next,
            charts: next_charts,
            tally: next_tally,
            ledger: next_ledger,
            returned: DepositReturn {
                deposit: reading,
                receipt: port_receipt,
            },
            deposited,
            reread: reread_time,
        })
    }

    pub(super) fn commit(self) -> DepositReturn {
        let Self {
            owner,
            staged,
            next,
            charts,
            tally,
            ledger,
            returned,
            deposited,
            reread,
        } = self;
        owner.staged.remove(&staged);
        owner.constitution = next;
        owner.prepared_recorded.invalidate();
        owner.charts = charts;
        owner.tally = tally;
        owner.ledger = ledger;
        owner.forget_kept_reads();
        owner.wall.deposited += deposited;
        owner.wall.reread += reread;
        returned
    }
}

use crate::hnn::ratio::{Face, ReceivingFaceRatio};

/// A declared identity contact between two native receiving charts. Equal class extent alone
/// does not admit it: the entire Field declaration, receiving section and lifted clock agree.
/// Material, source moments and producing Words remain each participant's own.
///
/// [agent-inferred] This first join admits that identity transport only. A different frame
/// requires its actual class/phase transport and transpose; it is refused here.
#[derive(Debug)]
pub struct PairedContact {
    pending: [PendingId; 2],
    producing: [Constitution; 2],
    current: [Current; 2],
    ratio: [PendingRatio; 2],
    opening: [WordOpening; 2],
    field: Field,
    recorded: Option<recorded::RecordedPeers>,
}

impl PairedContact {
    pub fn identity(
        left: &Resident,
        left_pending: PendingId,
        right: &Resident,
        right_pending: PendingId,
    ) -> Result<Self, HnnError> {
        let slots = [
            own_slot(left, left_pending)?,
            own_slot(right, right_pending)?,
        ];
        if left.issuer.occurrence() == right.issuer.occurrence() {
            return Err(HnnError::Unadmitted {
                reason: "a paired contact joins two distinct learning occurrences",
            });
        }
        if left.field != right.field || slots[0].ratio.phases() != slots[1].ratio.phases() {
            return Err(HnnError::Unadmitted {
                reason: "an identity contact shares the complete declared receiving chart and section",
            });
        }
        if slots[0].ratio.anchor() != slots[1].ratio.anchor() {
            return Err(HnnError::Unadmitted {
                reason: "an identity contact shares its actual lifted receiving clock",
            });
        }
        Ok(Self {
            pending: [left_pending, right_pending],
            producing: [left.constitution.clone(), right.constitution.clone()],
            current: [left.current.clone(), right.current.clone()],
            ratio: [slots[0].ratio.clone(), slots[1].ratio.clone()],
            opening: [slots[0].opening.clone(), slots[1].opening.clone()],
            field: left.field.clone(),
            recorded: None,
        })
    }

    fn slot<'r>(&self, owner: &'r Resident, side: usize) -> Result<&'r PendingSlot, HnnError> {
        if self.recorded.is_some() {
            recorded::slot(owner, self.pending[side])
        } else {
            own_slot(owner, self.pending[side])
        }
    }

    fn read<'f>(
        &self, side: usize, owner: &Resident, field: &'f Field, charts: &mut Charts,
    ) -> Result<(Word<'f>, Faces), HnnError> {
        if let Some(recorded) = &self.recorded {
            let mut prepared = owner.prepared_recorded.clone();
            recorded.read(side, field, &owner.constitution, &self.ratio[side],
                &self.opening[side], charts, &mut prepared)
        } else {
            self.ratio[side].read_riding(field, &owner.constitution, charts,
                &self.opening[side], owner.rides_rings())
        }
    }

    fn admits(&self, owners: [&Resident; 2]) -> Result<(), HnnError> {
        if let Some(recorded) = &self.recorded {
            recorded.admits(owners, self.pending)?;
        }
        for (side, owner) in owners.into_iter().enumerate() {
            let slot = self.slot(owner, side)?;
            if owner.field != self.field
                || owner.current != self.current[side]
                || owner.constitution != self.producing[side]
                || slot.ratio != self.ratio[side]
                || slot.opening != self.opening[side]
            {
                return Err(HnnError::Unadmitted {
                    reason: "a paired contact consumes its own producing material, cut, clock and opening",
                });
            }
        }
        Ok(())
    }
}

fn own_slot(owner: &Resident, pending: PendingId) -> Result<&PendingSlot, HnnError> {
    owner.admit_exact_current()?;
    owner.issuer.admit(&pending)?;
    let slot = owner.pending.get(&pending).ok_or(HnnError::UnknownHandle {
        handle: Handle::Pending(pending),
    })?;
    // Recorded/World and committed consequence contacts need their own source/returned-face
    // transport. This identity contact cannot substitute a peer face for that actual return.
    if slot.recorded.is_some() || slot.committed || owner.generated > 0 {
        return Err(HnnError::Unadmitted {
            reason: "the identity peer contact admits unrecorded native learning reads before committed action",
        });
    }
    if slot.ratio.anchor() != owner.current.lift() {
        return Err(HnnError::Unadmitted {
            reason: "a peer contact uses its actual contemporary lifted receiving clock",
        });
    }
    Ok(slot)
}

/// Proof of the paired request minted only inside the admitted contact consumer. The source
/// moment, field, lifted clock and both actual receiving faces travel with the issued request.
#[derive(Clone, Debug, PartialEq)]
pub(crate) struct PairedReturnBinding {
    pending: PendingId,
    peer: PendingId,
    field: Field,
    own: PendingRatio,
    other: PendingRatio,
    produced: Faces,
    observed: Vec<Face>,
    recorded: Option<recorded::RecordedPeers>,
}

impl PairedReturnBinding {
    pub(crate) fn admits(&self, pending: PendingId) -> Result<(), HnnError> {
        if self.pending != pending
            || self.peer.resident() == pending.resident()
            || self.own.anchor() != self.other.anchor()
            || self.own.phases() != self.other.phases()
        {
            return Err(HnnError::Unadmitted {
                reason: "a paired request preserves its own producer, peer, source and common clock transport",
            });
        }
        Ok(())
    }
}

/// One side of the same undivided comparison, pulled through its own producing Word and map.
#[derive(Debug)]
pub struct MutualComparison {
    pub ratio: ReceivingFaceRatio,
    pub covector: RatioCovector,
    pub pullback: Pullback,
    pub deposit: Deposit,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PairedDisposition {
    Published,
    /// The actual covectors vanish. Both comparisons are received and consumed; no material
    /// statistic, carry or publication clock is changed.
    Unchanged,
    /// Both staged handles are consumed on material refusal. The two arrived observations and
    /// exchange ledger steps remain; the same observation cannot be replayed as a retry.
    Refused,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Participant {
    Left,
    Right,
}

#[derive(Debug)]
pub struct PairedMaterialRefusal {
    pub participant: Participant,
    pub reason: HnnError,
    pub dispositions: [PairedDisposition; 2],
}

/// Reception is acknowledged even if material publication refuses. Preflight refusal returns
/// Err before either comparison is consumed; material refusal is carried beside both returns.
#[derive(Debug)]
pub struct MutualDeposition {
    pub comparisons: [MutualComparison; 2],
    pub publication: Result<Option<[DepositReturn; 2]>, PairedMaterialRefusal>,
    pub dispositions: [PairedDisposition; 2],
}

struct PreparedComparison<'r> {
    owner: &'r mut Resident,
    staged: StagedId,
    pending: PendingId,
    arrived: Arrived,
    comparison: MutualComparison,
    charts: Charts,
    tally: ChartTally,
    ledger: EnclosedLedger,
}

impl PreparedComparison<'_> {
    fn publish(self) -> (StagedId, MutualComparison) {
        let Self {
            owner,
            staged,
            pending,
            arrived,
            mut comparison,
            charts,
            tally,
            ledger,
        } = self;
        owner.pending.remove(&pending);
        comparison.deposit = owner
            .issuer
            .stage(comparison.deposit)
            .expect("exclusive prepared stage");
        owner
            .issuer
            .publish(&staged)
            .expect("exclusive prepared next handle");
        owner.staged.insert(
            staged,
            StagedSlot {
                capture_resume: None,
                deposit: comparison.deposit.clone(),
                consolidation: None,
            },
        );
        owner.arrived = Some(arrived);
        owner.charts = charts;
        owner.tally = tally;
        owner.ledger = ledger;
        (staged, comparison)
    }
}

fn prepare_comparison<'r>(
    owner: &'r mut Resident,
    pending: PendingId,
    word: Word<'_>,
    faces: Faces,
    peer: Vec<Face>,
    charts: Charts,
    contact: &PairedContact,
    side: usize,
) -> Result<PreparedComparison<'r>, HnnError> {
    let slot = contact.slot(owner, side)?;
    let ratio = ReceivingFaceRatio::compare_partition(
        faces.clone(),
        peer.iter().cloned().map(Some).collect(),
        BigInt::zero(),
    )?;
    let covector = ratio.covector()?;
    let binding = PairedReturnBinding {
        pending,
        peer: contact.pending[1 - side],
        field: contact.field.clone(),
        own: contact.ratio[side].clone(),
        other: contact.ratio[1 - side].clone(),
        produced: faces.clone(),
        observed: peer.clone(),
        recorded: contact.recorded.clone(),
    };
    let request = ReturnCapability::paired(pending, binding)?.paired_request(pending)?;
    let material = std::sync::Arc::new(owner.constitution.clone());
    let comparison = Comparison {
        issuance: std::sync::Arc::new(ComparisonIssuance::issue(
            ComparisonProvenance {
                occurrence: Some(owner.issuer.occurrence()),
                commit: material.commit(),
            },
            (),
            material.commit(),
            BigUint::from(material.commit()),
            ComparisonCore {
                field: owner.field.clone(),
                targets: Vec::new(),
                steps: Vec::new(),
                covector: covector.clone(),
                ratio: slot.ratio.clone(),
                material: material.clone(),
                opening: slot.opening.clone(),
                faces: faces.clone(),
                request: Some(request),
            },
        )),
    };
    let phases = slot.ratio.phases();
    let map = material
        .receiving_map(phases.ring())
        .ok_or(HnnError::MissingReceivingMap {
            ring: phases.ring(),
        })?;
    let chart_readings = word.operands().charts();
    let back = word
        .pull_back(&covector, map, &slot.ratio.anchor()[phases.ring()], phases)?
        .bound_to(&comparison);
    let request = comparison.binds(&back)?;
    let diamond = Diamond::opened(&owner.field, phases, &slot.opening.support(&owner.field));
    let mut composed = compose_return(
        &owner.field,
        &material,
        &diamond,
        slot.ratio.anchor(),
        &slot.ratio.current(&owner.field)?,
        slot.ratio.moment(),
        &back,
    )?;
    // Soft observations carry their own produced p masses, as the existing actual-face return
    // requires. One-hot reconstruction from p-q would corrupt the certified metric.
    for step in &mut composed.linear {
        if step.locus == LinearLocus::Receiving(phases.ring()) {
            if step.samples.len() != faces.faces.len() {
                return Err(HnnError::Shape {
                    what: "paired receiving samples at their own stations",
                    expected: faces.faces.len(),
                    found: step.samples.len(),
                });
            }
            for (sample, face) in step.samples.iter_mut().zip(&faces.faces) {
                sample.masses = Some(face.odometer_masses()?);
            }
            step.samples.retain(|sample| {
                !sample.weight.is_zero()
                    && sample.feature.iter().any(|x| !x.is_zero())
                    && sample.covector.iter().any(|x| !x.is_zero())
            });
        }
    }
    composed.linear.retain(|step| !step.samples.is_empty());
    let reach = Reach {
        receiver: phases.ring(),
        stations: phases.epochs().map(|epoch| epoch as u64).collect(),
        entries: vec![0],
        phases: composed.phases,
        loci: diamond.retained(&owner.field),
    };
    let deposit = Deposit::new_on(
        material,
        composed.linear,
        composed.factors,
        composed.reached,
    )
    .with_reach(reach)
    .requested(request)
    .compared_under(comparison.witness());
    let staged = owner.issuer.next()?;
    owner.issuer.admit_stage(&deposit)?;
    let mut tally = owner.tally.clone();
    tally.read(&chart_readings);
    let mut ledger = owner.ledger.clone();
    ledger.arrive(ratio.code_length()?, phases.aperture() as u64);
    let arrived = Arrived {
        comparison: ArrivedComparison::paired(slot.ratio.clone(), peer, BigInt::zero(), staged),
        opening: slot.opening.clone(),
        recorded: slot.recorded.clone(),
    };
    Ok(PreparedComparison {
        owner,
        staged,
        pending,
        charts,
        tally,
        ledger,
        arrived,
        comparison: MutualComparison {
            ratio,
            covector,
            pullback: composed.pullback,
            deposit,
        },
    })
}

impl Reference {
    /// Receive one actual peer ratio on an admitted identity contact; form each pullback from
    /// its own producing operands. Stage both complete material publications before committing
    /// either. Any material refusal consumes both handles once and preserves both arrivals.
    pub fn deposit_mutual(
        &self,
        left: &mut Resident,
        right: &mut Resident,
        contact: PairedContact,
    ) -> Result<MutualDeposition, HnnError> {
        self.receive_pair(left, right, contact)
    }

    fn receive_pair(
        &self, left: &mut Resident, right: &mut Resident, contact: PairedContact,
    ) -> Result<MutualDeposition, HnnError> {
        contact.admits([left, right])?;
        let field = contact.field.clone();
        let mut left_charts = left.charts.clone();
        let mut right_charts = right.charts.clone();
        let (left_word, left_faces) = contact.read(0, left, &field, &mut left_charts)?;
        let (right_word, right_faces) = contact.read(1, right, &field, &mut right_charts)?;
        // The actual boundary is the same tree-plus-wave view release_faces exposes. No
        // categorical observation is invented: the empty target window reads the current tree.
        let left_faces = contact.ratio[0]
            .against(&left.constitution, &left_faces, &[])?
            .faces;
        let right_faces = contact.ratio[1]
            .against(&right.constitution, &right_faces, &[])?
            .faces;
        let left_prepared = prepare_comparison(
            left,
            contact.pending[0],
            left_word,
            left_faces.clone(),
            right_faces.faces.clone(),
            left_charts,
            &contact,
            0,
        )?;
        let right_prepared = prepare_comparison(
            right,
            contact.pending[1],
            right_word,
            right_faces,
            left_faces.faces,
            right_charts,
            &contact,
            1,
        )?;
        let (left_staged, left_comparison) = left_prepared.publish();
        let (right_staged, right_comparison) = right_prepared.publish();
        let unchanged = [&left_comparison, &right_comparison]
            .iter()
            .all(|comparison| {
                comparison
                    .covector
                    .logits()
                    .iter()
                    .flatten()
                    .all(Rat::is_zero)
            });
        let (publication, disposition) = if unchanged {
            left.staged.remove(&left_staged);
            right.staged.remove(&right_staged);
            (Ok(None), PairedDisposition::Unchanged)
        } else {
            let publication = publish_pair(left, left_staged, right, right_staged).map(Some);
            let disposition = if publication.is_ok() {
                PairedDisposition::Published
            } else {
                PairedDisposition::Refused
            };
            (publication, disposition)
        };
        Ok(MutualDeposition {
            comparisons: [left_comparison, right_comparison],
            publication,
            dispositions: [disposition; 2],
        })
    }
}

fn publish_pair(
    left: &mut Resident,
    left_staged: StagedId,
    right: &mut Resident,
    right_staged: StagedId,
) -> Result<[DepositReturn; 2], PairedMaterialRefusal> {
    let mut attempt = || -> Result<[DepositReturn; 2], (Participant, HnnError)> {
        let a = PreparedDepositPublication::prepare(left, left_staged)
            .map_err(|error| (Participant::Left, error))?;
        let b = PreparedDepositPublication::prepare(right, right_staged)
            .map_err(|error| (Participant::Right, error))?;
        Ok([a.commit(), b.commit()])
    };
    match attempt() {
        Ok(returned) => Ok(returned),
        Err((participant, reason)) => {
            left.staged.remove(&left_staged);
            right.staged.remove(&right_staged);
            Err(PairedMaterialRefusal {
                participant,
                reason,
                dispositions: [PairedDisposition::Refused; 2],
            })
        }
    }
}

#[cfg(test)]
thread_local! {
    static REREAD_FAULT: std::cell::Cell<Option<Occurrence>> = const { std::cell::Cell::new(None) };
}

#[cfg(test)]
fn refuse_test_reread(occurrence: Occurrence) -> Result<(), HnnError> {
    if REREAD_FAULT.with(|fault| fault.get()) == Some(occurrence) {
        return Err(HnnError::Realization {
            what: "injected late second-participant successor reread refusal",
        });
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hnn::tests::{learning::chain, support::encoded};

    #[test]
    fn paired_late_reread_refusal_keeps_both_received_comparisons_without_partial_material() {
        let field = chain();
        let reference = Reference::new(16, 1 << 40);
        let mut a = reference.mount(&field, &Current::at_rest(&field)).unwrap();
        let mut b = reference.mount(&field, &Current::at_rest(&field)).unwrap();
        let (ma, _) = reference
            .ingest(&mut a, None, &encoded(&field, &[0, 2, 0]))
            .unwrap();
        let (mb, _) = reference
            .ingest(&mut b, None, &encoded(&field, &[2, 0, 0]))
            .unwrap();
        let phases =
            ReceivingPhases::declare(&field, a.constitution(), a.current(), &field.receivers()[0])
                .unwrap();
        let pa = reference.refine(&mut a, &ma, &phases).unwrap().0;
        let pb = reference.refine(&mut b, &mb, &phases).unwrap().0;
        let staged = reference
            .compare(&mut a, pa, &encoded(&field, &[2, 3]))
            .unwrap()
            .0;
        reference.deposit(&mut a, staged).unwrap();
        let pa = reference.refine(&mut a, &ma, &phases).unwrap().0;
        let before = [a.constitution().clone(), b.constitution().clone()];
        let carries = [a.carried().cloned(), b.carried().cloned()];
        let counts = [
            a.ledger.balance().depositions,
            b.ledger.balance().depositions,
        ];
        let contact = PairedContact::identity(&a, pa, &b, pb).unwrap();
        REREAD_FAULT.with(|fault| fault.set(Some(b.occurrence())));
        let returned = reference.deposit_mutual(&mut a, &mut b, contact).unwrap();
        REREAD_FAULT.with(|fault| fault.set(None));
        let refused = returned.publication.unwrap_err();
        assert_eq!(refused.participant, Participant::Right);
        assert!(matches!(refused.reason, HnnError::Realization { .. }));
        assert_eq!(a.constitution(), &before[0]);
        assert_eq!(b.constitution(), &before[1]);
        assert_eq!(a.carried(), carries[0].as_ref());
        assert_eq!(b.carried(), carries[1].as_ref());
        assert!(a.arrived.as_ref().unwrap().comparison.is_paired());
        assert!(b.arrived.as_ref().unwrap().comparison.is_paired());
        assert!(a.staged.is_empty() && b.staged.is_empty());
        assert!(a.pending.is_empty() && b.pending.is_empty());
        assert_eq!(a.ledger.balance().cells, 4);
        assert_eq!(b.ledger.balance().cells, 2);
        assert_eq!(a.ledger.balance().depositions, counts[0]);
        assert_eq!(b.ledger.balance().depositions, counts[1]);
        assert_eq!(
            returned.comparisons[0].deposit.produced_on(&before[0]),
            true
        );
        assert_eq!(
            returned.comparisons[1].deposit.produced_on(&before[1]),
            true
        );
    }
}
