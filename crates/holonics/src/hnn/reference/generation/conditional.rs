//! A complete finite output partition read through the same conditional law as scoring.
//!
//! In Exact mode at a fixed producing Word,
//! `read(q[..j]).classes[q[j]].model_code` is the actual point score of that
//! class at that station. Bounded mode instead encloses the declared reference
//! family (W+r+E)x; executed Wx and its actual point score remain separate and
//! need not lie in that reference enclosure. Source placements and OUTPUT
//! prefixes are independent. No hypothetical class enters a native Word or Θ.

use super::*;
use crate::hnn::receiving::{ConditionalReceivingRead, ReceivingWaveEnclosure};

/// One complete output word's detached receiving readings. No comparison or
/// publication authority is carried. Complex phase/fibre stays in each read's
/// combined face; the population's real enclosure does not invent a phase.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JointConditionalWord {
    pub word: Vec<usize>,
    pub readings: Vec<ConditionalReceivingRead>,
    pub full_aperture_tree_faces: usize,
}

/// Actual conditional-owner attempts and their complete finite partition bound.
/// No rational-operation, RSS, cost or global joint-MAP claim follows from these
/// counts. The existing source-family Word executions are not counted again.
/// The finite frontier and outer-vector allocation checks are not a bound on
/// nested exact Face/interval payload or the Reference constitution budget.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ConditionalGenerationWork {
    pub partition_words: usize,
    /// Actual response attempts, including any prerequisite family later replaced.
    pub source_responses: usize,
    pub prefix_read_bound: usize,
    pub terminal_word_bound: usize,
    pub prefix_reads: usize,
    pub terminal_words: usize,
    pub tree_faces: usize,
    pub combined_faces: usize,
    pub class_reads: usize,
    pub population_receives: usize,
    pub full_aperture_preflights: usize,
    pub address_reads: usize,
    pub raw_face_checks: usize,
}

impl ConditionalGenerationWork {
    pub(super) fn include(&mut self, previous: &Self) -> Result<(), HnnError> {
        if self.partition_words != previous.partition_words {
            return Err(HnnError::Unadmitted {
                reason: "joined conditional work keeps the same complete action partition",
            });
        }
        plus(&mut self.source_responses, previous.source_responses)?;
        plus(&mut self.prefix_read_bound, previous.prefix_read_bound)?;
        plus(&mut self.terminal_word_bound, previous.terminal_word_bound)?;
        plus(&mut self.prefix_reads, previous.prefix_reads)?;
        plus(&mut self.terminal_words, previous.terminal_words)?;
        plus(&mut self.tree_faces, previous.tree_faces)?;
        plus(&mut self.combined_faces, previous.combined_faces)?;
        plus(&mut self.class_reads, previous.class_reads)?;
        plus(&mut self.population_receives, previous.population_receives)?;
        plus(
            &mut self.full_aperture_preflights,
            previous.full_aperture_preflights,
        )?;
        plus(&mut self.address_reads, previous.address_reads)?;
        plus(&mut self.raw_face_checks, previous.raw_face_checks)
    }
}

fn plus(to: &mut usize, value: usize) -> Result<(), HnnError> {
    *to = to.checked_add(value).ok_or(HnnError::CountOverflow)?;
    Ok(())
}

fn account(
    work: &mut ConditionalGenerationWork,
    read: &ConditionalReceivingRead,
) -> Result<(), HnnError> {
    plus(&mut work.prefix_reads, 1)?;
    plus(&mut work.tree_faces, read.work.tree_faces)?;
    plus(&mut work.combined_faces, read.work.combined_faces)?;
    plus(&mut work.class_reads, read.work.class_reads)?;
    plus(&mut work.population_receives, read.work.population_receives)?;
    plus(&mut work.address_reads, read.work.address_reads)?;
    plus(&mut work.raw_face_checks, read.work.raw_face_checks)
}

/// Follow all conservative conditional-mode branches within the ALREADY
/// admitted complete action partition. A tie/overlap remains plural. This is
/// not the global maximum of the joint product and not a sampler.
pub(super) fn supported_words(
    material: &Constitution,
    ratio: &PendingRatio,
    raw: &Faces,
    enclosures: Option<&[ReceivingWaveEnclosure]>,
    partition: &[Vec<usize>],
    work: &mut ConditionalGenerationWork,
) -> Result<Vec<JointConditionalWord>, HnnError> {
    match (
        material.receiving_map_release(ratio.phases().ring())?,
        enclosures,
    ) {
        (None, None) => {}
        (Some(bound), Some(reads)) if reads.iter().all(|read| read.release() == &bound) => {}
        _ => {
            return Err(HnnError::Unadmitted {
                reason: "every conditional source member keeps its own declared native Map reference family",
            });
        }
    }
    let stations = ratio.phases().aperture();
    if stations == 0 || partition.is_empty() || partition.iter().any(|w| w.len() != stations) {
        return Err(HnnError::Unadmitted {
            reason: "conditional release keeps its complete nonempty finite action partition",
        });
    }
    let bound = partition
        .len()
        .checked_mul(stations)
        .ok_or(HnnError::CountOverflow)?;
    plus(&mut work.source_responses, 1)?;
    plus(&mut work.prefix_read_bound, bound)?;
    plus(&mut work.terminal_word_bound, partition.len())?;
    let mut stack = Vec::new();
    let mut complete = Vec::new();
    stack
        .try_reserve_exact(partition.len())
        .map_err(|_| HnnError::Unadmitted {
            reason: "the complete conditional prefix frontier fits its admitted finite partition",
        })?;
    complete
        .try_reserve_exact(partition.len())
        .map_err(|_| HnnError::Unadmitted {
            reason: "the complete conditional word fibre fits its admitted finite partition",
        })?;
    stack.push(JointConditionalWord {
        word: Vec::new(),
        readings: Vec::new(),
        full_aperture_tree_faces: 0,
    });
    let mut visits = 0usize;
    while let Some(mut branch) = stack.pop() {
        if branch.word.len() == stations {
            if partition.binary_search(&branch.word).is_err() || complete.len() >= partition.len() {
                return Err(HnnError::Unadmitted {
                    reason: "every conditional terminal belongs to its original complete action partition",
                });
            }
            // Window admission may depend on the complete declared word even
            // though a station's numeric face uses only its earlier prefix.
            // Check the SAME full-aperture domain as compare AFTER reading all
            // prefixes; refusal is explicit, never a branch silently dropped.
            let actual_trees = ratio.tree_faces(material, &branch.word)?;
            if actual_trees.len() != branch.readings.len()
                || actual_trees
                    .iter()
                    .zip(&branch.readings)
                    .any(|(tree, read)| tree != &read.tree)
            {
                return Err(HnnError::Unadmitted {
                    reason: "conditional release equals its same-word actual full-aperture tree read",
                });
            }
            plus(&mut work.full_aperture_preflights, 1)?;
            plus(&mut work.tree_faces, actual_trees.len())?;
            plus(&mut work.address_reads, actual_trees.len())?;
            branch.full_aperture_tree_faces = actual_trees.len();
            plus(&mut work.terminal_words, 1)?;
            complete.push(branch);
            continue;
        }
        plus(&mut visits, 1)?;
        if visits > bound {
            return Err(HnnError::Unadmitted {
                reason: "conditional prefix work stays within the complete finite action partition",
            });
        }
        let read = prefix_read(material, ratio, raw, enclosures, &branch.word)?;
        if read.station != branch.word.len() || read.leaders.is_empty() {
            return Err(HnnError::Unadmitted {
                reason: "a conditional prefix has its own next station and nonempty enclosure fibre",
            });
        }
        account(work, &read)?;
        let leaders = read.leaders.clone();
        branch.readings.push(read);
        for class in leaders.into_iter().rev() {
            if stack.len() >= partition.len() {
                return Err(HnnError::Unadmitted {
                    reason: "a conditional tied frontier remains within its admitted complete word partition",
                });
            }
            let mut next = branch.clone();
            next.word.push(class);
            stack.push(next);
        }
    }
    Ok(complete)
}

impl Reference {
    /// The next receiving station at a proposed OUTPUT prefix. The current
    /// class and suffix are absent. This readonly value issues no capability;
    /// complete-word admission remains the actual comparison's domain.
    pub fn conditional_receiving_read(
        &self,
        resident: &Resident,
        pending: PendingId,
        output_prefix: &[usize],
    ) -> Result<ConditionalReceivingRead, HnnError> {
        resident.admit_exact_current()?;
        resident.issuer.admit(&pending)?;
        let slot = resident
            .pending
            .get(&pending)
            .ok_or(HnnError::UnknownHandle {
                handle: Handle::Pending(pending),
            })?;
        map_release::with_pending_read(resident, slot, |kept, enclosures| {
            prefix_read(
                &resident.constitution,
                &slot.ratio,
                &kept.faces,
                enclosures,
                output_prefix,
            )
        })
    }

    /// Read any proposed OUTPUT word at the same contemporary kept native Word.
    /// Only earlier output classes reach detached tree/population copies; this
    /// issues no target, comparison, action or deposit. A cold cache reconstructs
    /// only the original same-commit numeric passage through its native owner.
    pub fn conditional_pending_read(
        &self,
        resident: &Resident,
        pending: PendingId,
        output_word: &[usize],
    ) -> Result<JointConditionalWord, HnnError> {
        resident.admit_exact_current()?;
        resident.issuer.admit(&pending)?;
        let slot = resident
            .pending
            .get(&pending)
            .ok_or(HnnError::UnknownHandle {
                handle: Handle::Pending(pending),
            })?;
        if output_word.len() != slot.ratio.phases().aperture()
            || output_word.iter().any(|&c| c >= resident.field.alphabet())
        {
            return Err(HnnError::Unadmitted {
                reason: "a conditional word is exactly the deciding slot's complete native class aperture",
            });
        }
        let readings = map_release::with_pending_read(resident, slot, |kept, enclosures| {
            (0..output_word.len())
                .map(|j| {
                    prefix_read(
                        &resident.constitution,
                        &slot.ratio,
                        &kept.faces,
                        enclosures,
                        &output_word[..j],
                    )
                })
                .collect::<Result<Vec<_>, _>>()
        })?;
        let actual_trees = slot.ratio.tree_faces(&resident.constitution, output_word)?;
        if actual_trees.len() != readings.len()
            || actual_trees
                .iter()
                .zip(&readings)
                .any(|(tree, read)| tree != &read.tree)
        {
            return Err(HnnError::Unadmitted {
                reason: "a complete conditional word keeps its actual compare tree domain and readings",
            });
        }
        Ok(JointConditionalWord {
            word: output_word.to_vec(),
            readings,
            full_aperture_tree_faces: actual_trees.len(),
        })
    }
}

/// One owner for both public pending-prefix readers. The bounded family is
/// read at its own actual native anchors; Exact keeps the original point law.
fn prefix_read(
    material: &Constitution,
    ratio: &PendingRatio,
    raw: &Faces,
    enclosures: Option<&[ReceivingWaveEnclosure]>,
    prefix: &[usize],
) -> Result<ConditionalReceivingRead, HnnError> {
    let phases = ratio.phases();
    match enclosures {
        Some(enclosures) => {
            phases.conditional_enclosed_read(material, ratio.address(), raw, enclosures, prefix)
        }
        None => phases.conditional_read(material, ratio.address(), raw, prefix),
    }
}

/// Consume the anchors already produced by THIS member's native Word, in the
/// very same frame as its raw station read. These are transient numerical
/// readings, not retained Words or future ingress into the Resident.
pub(super) fn wave_enclosures(
    field: &Field,
    material: &Constitution,
    current: &Current,
    phases: &ReceivingPhases,
    anchors: &[Vec<Rat>],
) -> Result<Option<Vec<ReceivingWaveEnclosure>>, HnnError> {
    let Some(bound) = material.receiving_map_release(phases.ring())? else {
        return Ok(None);
    };
    if anchors.len() != phases.aperture() {
        return Err(HnnError::Shape {
            what: "a source member's enclosure uses its complete actual station partition",
            expected: phases.aperture(),
            found: anchors.len(),
        });
    }
    anchors
        .iter()
        .map(|anchor| phases.enclose_map_release(field, material, current, anchor, &bound))
        .collect::<Result<Vec<_>, _>>()
        .map(Some)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_complete_conditional_partition_overflow_refuses_before_allocation() {
        assert!(matches!(
            native_words(usize::MAX, 2),
            Err(HnnError::CountOverflow)
        ));
    }

    #[test]
    fn conditional_attempt_counts_never_wrap() {
        let mut count = usize::MAX;
        assert!(matches!(plus(&mut count, 1), Err(HnnError::CountOverflow)));
        assert_eq!(count, usize::MAX);
    }
}
