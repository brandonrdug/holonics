//! An ordinary source relation, read and taught through its own native Word.
//!
//! [definition; agent-inferred, October 14] The binding is the resident-issued pending ratio,
//! not a catalogue of relations. Its oriented counts enter the existing pair material as
//! `Lδ(x,y) = Σ_r e_r a_r(x) b_r(y)`. The Word, comparison and all three pair-factor
//! pullbacks are the existing native owners. A multi-phase reading is passive: independent
//! point leaders do not certify a joint completion family or authorize joint generation.

use super::*;

/// A binding to one ordinary moment's native deciding Word. There is no public constructor,
/// source copy, material copy, or additional retained current in this handle.
#[derive(Debug)]
pub struct SourceRelation {
    moment: MomentId,
    pending: PendingId,
}

impl SourceRelation {
    pub fn moment(&self) -> MomentId {
        self.moment
    }

    pub fn pending(&self) -> PendingId {
        self.pending
    }
}

/// One source phase's oriented pair reading. Each normalized entry is `(current, earlier,
/// weight)`, read by the existing population chart, and `feature` is the native pair port's
/// contraction before the source phase transport. No held source cell is read.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SourcePairPhase {
    pub phase: usize,
    pub normalized: Vec<(usize, usize, Rat)>,
    pub feature: Vec<Rat>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SourcePairReading {
    pub ring: usize,
    pub offset: usize,
    pub population: u64,
    pub rank: usize,
    pub phases: Vec<SourcePairPhase>,
}

/// A transient reading of the same native producer. The borrowed moment is the pending
/// ratio's producing counts, not the strand after later ingress. Receiving phases keep their
/// declaration; faces keep their grain cells, unresolved fibres and remainders. `source_opening`
/// is the native source injection only; a carried Word's other opening motion stays in its
/// native pending slot and is included in `faces`, not relabelled as source injection.
#[derive(Debug)]
pub struct SourceRelationReading<'a> {
    pub moment: &'a SourceMoment,
    pub current: Current,
    pub commit: u64,
    pub capacity: SourceCapacity,
    pub phases: &'a ReceivingPhases,
    pub pairs: Vec<SourcePairReading>,
    pub source_opening: Vec<Vec<Rat>>,
    pub faces: Faces,
}

impl Reference {
    /// Prepare an occupied ordinary pair relation through the existing native refine.
    /// Empty offset populations are not evidence of an oriented relation. All native source,
    /// clock, lattice, carrier and capacity refusals remain in force. In particular this does
    /// not open a dyad or certify reversal of the bilinear pair tensor.
    pub fn prepare_source_relation(
        &self,
        resident: &mut Resident,
        moment: MomentId,
        phases: &ReceivingPhases,
    ) -> Result<(SourceRelation, RefineReturn), HnnError> {
        resident.admit_exact_current()?;
        resident.issuer.admit(&moment)?;
        let source = resident
            .moments
            .get(&moment)
            .ok_or(HnnError::UnknownHandle {
                handle: Handle::Moment(moment),
            })?;
        source.capacity(&resident.field, &resident.current)?;
        let mut occupied = false;
        for &ring in source.incidence() {
            for &offset in resident.field.offsets() {
                occupied |= source.pair_population(ring, offset)? != 0;
            }
        }
        if !occupied {
            return Err(HnnError::Unadmitted {
                reason: "a source relation requires an occupied declared oriented pair population",
            });
        }
        let (pending, forward) = self.refine(resident, &moment, phases)?;
        Ok((SourceRelation { moment, pending }, forward))
    }

    fn source_relation_slot<'a>(
        resident: &'a Resident,
        relation: &SourceRelation,
    ) -> Result<&'a PendingSlot, HnnError> {
        resident.issuer.admit(&relation.moment)?;
        resident.issuer.admit(&relation.pending)?;
        let slot = resident
            .pending
            .get(&relation.pending)
            .ok_or(HnnError::UnknownHandle {
                handle: Handle::Pending(relation.pending),
            })?;
        if slot.moment != Some(relation.moment) || slot.recorded.is_some() {
            return Err(HnnError::Unadmitted {
                reason: "a source relation reads only its own ordinary moment's native pending Word",
            });
        }
        Ok(slot)
    }

    /// The deciding source's producing counts, even after a boundary has dropped its kept
    /// Word. This is a source reading only: it supplies no contemporary face or release.
    pub fn source_relation_moment<'a>(
        &self,
        resident: &'a Resident,
        relation: &SourceRelation,
    ) -> Result<&'a SourceMoment, HnnError> {
        Ok(Self::source_relation_slot(resident, relation)?
            .ratio
            .moment())
    }

    /// Read the native kept Word and its actual source pair features at the same material.
    /// A stale or absent kept Word refuses rather than substituting a bank or another forward.
    pub fn read_source_relation<'a>(
        &self,
        resident: &'a Resident,
        relation: &SourceRelation,
    ) -> Result<SourceRelationReading<'a>, HnnError> {
        let slot = Self::source_relation_slot(resident, relation)?;
        let faces = self.release_faces(resident, &relation.pending)?;
        let field = &resident.field;
        let source = slot.ratio.moment();
        let current = slot.ratio.current(field)?;
        let capacity = source.capacity(field, &current)?;
        let mut pairs = Vec::new();
        for &ring in source.incidence() {
            for &offset in field.offsets() {
                let Some(table) = source.offset_table(field, ring, offset)? else {
                    continue;
                };
                let port = resident
                    .constitution
                    .pair_port(ring, offset)
                    .ok_or(HnnError::Offset { offset })?;
                let phases = (0..field.ring(ring).period() as usize)
                    .map(|phase| SourcePairPhase {
                        phase,
                        normalized: table
                            .normalized(phase, field.alphabet())
                            .into_iter()
                            .map(|(slot, weight)| {
                                (slot / field.alphabet(), slot % field.alphabet(), weight)
                            })
                            .collect(),
                        feature: port.apply_table(
                            &table,
                            phase,
                            field.alphabet(),
                            field.ring(ring).width(),
                        ),
                    })
                    .collect();
                pairs.push(SourcePairReading {
                    ring,
                    offset,
                    population: table.population,
                    rank: port.rank(),
                    phases,
                });
            }
        }
        let source_opening = source.open_storage(field, &resident.constitution, &current)?;
        Ok(SourceRelationReading {
            moment: source,
            current,
            commit: resident.constitution.commit(),
            capacity,
            phases: slot.ratio.phases(),
            pairs,
            source_opening,
            faces,
        })
    }

    /// Admit the actual multi-coordinate return on this relation's own strand. An interrupted
    /// section resumes only its unentered suffix through the native acknowledgement law.
    pub fn return_source_relation(
        &self,
        resident: &mut Resident,
        relation: &SourceRelation,
        actual: &Encoded,
    ) -> Result<SectionAcknowledgement, HnnError> {
        Self::source_relation_slot(resident, relation)?;
        self.return_section(resident, relation.pending, actual)
    }

    /// Compare only the completely entered exterior return. The native comparison supplies
    /// the ratio, complete pullback (including output/current/earlier pair factors), and its
    /// producer-bound staged deposit. Publishing or withholding it is the existing deposit or
    /// discard operation; this method does not teach a speculative continuation.
    pub fn compare_source_relation(
        &self,
        resident: &mut Resident,
        relation: &SourceRelation,
        actual: &Encoded,
    ) -> Result<(StagedId, CompareReturn), HnnError> {
        let slot = Self::source_relation_slot(resident, relation)?;
        if !slot
            .returned
            .as_ref()
            .is_some_and(|returned| returned.acknowledged == Some(returned.cells.len()))
        {
            return Err(HnnError::Unadmitted {
                reason: "a source relation compares only its completely entered actual section",
            });
        }
        self.compare(resident, relation.pending, actual)
    }
}
