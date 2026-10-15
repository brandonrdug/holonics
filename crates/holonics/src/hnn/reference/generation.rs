//! A whole native Word response family on the actual source, opening and producing operands.
//! Source placements are the existing SourceMoment::continued law, not future stream ingestion.

use super::*;
mod conditional;
mod stream;
use crate::hnn::encoding::{BoundaryIncidence, DrivenEntrance};
use crate::receiver::face::{DiameterNorm, ReceiverWidth, WidthWitness};
use crate::receiver::release::{BeyondTolerance, WithinTolerance};
pub use conditional::{ConditionalGenerationWork, JointConditionalWord};

/// One complete response. Its source placement is an initial mode configuration, not observed
/// data and never a teacher. `None` is the actual deciding Word, preserved in the common family.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JointWordResponse {
    pub placement: Option<Vec<usize>>,
    /// Blind combined complex diagnostic, not conditional release authority.
    pub faces: Faces,
    /// Complete conservative OUTPUT-word cover through the scored conditional law.
    pub conditional: Vec<JointConditionalWord>,
    raw: Faces,
    /// Contemporary transient station enclosures from THIS source member's
    /// actual native anchors. None is the separately admitted Exact mode.
    enclosures: Option<Vec<crate::hnn::receiving::ReceivingWaveEnclosure>>,
}

/// Complete conservative conditional-mode support over the declared finite source family.
/// Output prefixes retain their shared source alternative across all stations.
/// Overlapping interval leaders need not be independently attainable; its width
/// is the diameter of the traversed cover. Only a singleton cover releases.
/// This is neither a product of station marginals nor a global joint-MAP claim.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JointWordFamily {
    responses: Vec<JointWordResponse>,
    support: Vec<Vec<usize>>,
    decision: ReleaseReturn,
    width: Rat,
    conditional_work: ConditionalGenerationWork,
}

impl JointWordFamily {
    pub fn responses(&self) -> &[JointWordResponse] {
        &self.responses
    }
    pub fn support(&self) -> &[Vec<usize>] {
        &self.support
    }
    pub fn decision(&self) -> &ReleaseReturn {
        &self.decision
    }
    pub fn width(&self) -> &Rat {
        &self.width
    }
    pub fn conditional_work(&self) -> &ConditionalGenerationWork {
        &self.conditional_work
    }
    pub fn emitted(&self) -> Option<&[usize]> {
        matches!(self.decision, ReleaseReturn::Released { .. }).then(|| self.support[0].as_slice())
    }
}

/// Issued only by the same native Word's producer. A public family reading cannot forge this
/// capability. Changing its actual source, material, Current or entrance invalidates its commit.
#[derive(Debug)]
pub struct PreparedJointSection {
    pending: PendingId,
    commit: u64,
    current: Current,
    moment: MomentId,
    source: SourceMoment,
    incidence: BoundaryIncidence,
    family: JointWordFamily,
}

impl PreparedJointSection {
    pub fn pending(&self) -> PendingId {
        self.pending
    }
    pub fn family(&self) -> &JointWordFamily {
        &self.family
    }
}

/// The committed action expression and its acknowledged extent, never a past-input archive.
#[derive(Clone, Debug)]
pub(super) struct JointEmissionState {
    pub(super) classes: Vec<usize>,
    pub(super) extent: usize,
    pub(super) incidence: BoundaryIncidence,
    pub(super) binding: SectionSourceBinding,
}

impl JointEmissionState {
    pub(super) fn reissue(&mut self, issuer: &Issuer) -> Result<(), HnnError> {
        self.binding.reissue(issuer)
    }
    pub(super) fn complete(&self) -> bool {
        self.extent == self.classes.len()
    }
    pub(super) fn bits(&self) -> u64 {
        self.classes
            .iter()
            .map(|class| u64::from(usize::BITS - class.leading_zeros()) + 1)
            .sum::<u64>()
            + u64::from(usize::BITS - self.extent.leading_zeros())
            + 1
            + self.binding.bits()
            + (0..self.incidence.labels())
                .filter_map(|class| self.incidence.label(class))
                .map(|label| u64::from(usize::BITS - label.leading_zeros()) + 1)
                .sum::<u64>()
    }
}

/// Actual ingress of the committed whole section. A carry-out may leave its suffix outstanding;
/// the real prefix remains acknowledged beside any later refusal, and never enters twice.
#[derive(Debug)]
pub struct JointEmissionAcknowledgement {
    pub entered: Range<usize>,
    pub extent: usize,
    pub total: usize,
    pub moment: MomentId,
    pub arrival: Option<IngestReturn>,
    pub refusal: Option<HnnError>,
}

impl JointEmissionAcknowledgement {
    pub fn complete(&self) -> bool {
        self.extent == self.total
    }
}

/// One whole-family decision; its pending slot survives for the independently actual return.
#[derive(Debug)]
pub struct JointSectionCommit {
    pub pending: PendingId,
    pub family: JointWordFamily,
    pub emission: Option<JointEmissionAcknowledgement>,
}

fn native_words(alphabet: usize, stations: usize) -> Result<Vec<Vec<usize>>, HnnError> {
    let mut count = 1usize;
    for _ in 0..stations {
        count = count.checked_mul(alphabet).ok_or(HnnError::CountOverflow)?;
    }
    let mut words = Vec::new();
    words.try_reserve_exact(count).map_err(|_| HnnError::Unadmitted {
        reason: "the complete declared source-placement partition must fit its admitted resources",
    })?;
    for index in 0..count {
        let mut value = index;
        let mut word = vec![0; stations];
        for class in word.iter_mut().rev() {
            *class = value % alphabet;
            value /= alphabet;
        }
        words.push(word);
    }
    Ok(words)
}

fn whole_family(
    material: &Constitution,
    ratio: &PendingRatio,
    responses: Vec<JointWordResponse>,
    words: &[Vec<usize>],
) -> Result<JointWordFamily, HnnError> {
    whole_family_on(
        material,
        ratio,
        responses,
        words,
        "complete clocked source placements and the actual source, through the same producing operands/opening/phases and conservative scored conditional cover",
    )
}

fn whole_family_on(
    material: &Constitution,
    ratio: &PendingRatio,
    mut responses: Vec<JointWordResponse>,
    words: &[Vec<usize>],
    future: &'static str,
) -> Result<JointWordFamily, HnnError> {
    // Every source member reads shared immutable material/Word data and writes
    // its own detached conditional output. These members commute. Support union
    // and checked integer work addition are the only joined reductions.
    let members = crate::hnn::realization::indexed(responses.len(), |i| {
        let mut work = ConditionalGenerationWork {
            partition_words: words.len(),
            ..Default::default()
        };
        let reads = conditional::supported_words(
            material,
            ratio,
            &responses[i].raw,
            responses[i].enclosures.as_deref(),
            words,
            &mut work,
        )?;
        Ok((reads, work))
    })?;
    let mut conditional_work = ConditionalGenerationWork {
        partition_words: words.len(),
        ..Default::default()
    };
    let mut support = std::collections::BTreeSet::new();
    for (response, (readings, work)) in responses.iter_mut().zip(members) {
        conditional_work.include(&work)?;
        response.conditional = readings;
        support.extend(
            response
                .conditional
                .iter()
                .map(|reading| reading.word.clone()),
        );
    }
    let support: Vec<_> = support.into_iter().collect();
    if support.is_empty() {
        return Err(HnnError::Unadmitted {
            reason: "a joint native response has nonempty complete action support",
        });
    }
    let (diameter, witness) = if support.len() == 1 {
        (Rat::zero(), WidthWitness::Point)
    } else {
        (Rat::one(), WidthWitness::Pair { left: 0, right: 1 })
    };
    let width = ReceiverWidth::issued(
        "one native Word's whole section",
        future,
        DiameterNorm::Supremum,
        diameter,
        witness,
        support.len(),
    )?;
    let options = LawfulOptions::assemble(&width, Rat::zero(), None, false)?;
    let decision = release(
        &DecisionRule::new(
            "whole native section, else hold",
            WithinTolerance::Release,
            BeyondTolerance::Hold,
        ),
        &options,
    )?;
    Ok(JointWordFamily {
        responses,
        support,
        decision,
        width: width.diameter().clone(),
        conditional_work,
    })
}

impl Reference {
    /// Spend the opaque complete-family decision once, then enter the generated native class
    /// word through its actual entrance. A held family emits nothing and keeps the deciding
    /// slot for an independent actual returned section. No field response is a teacher.
    pub fn commit_joint_section(
        &self,
        resident: &mut Resident,
        prepared: PreparedJointSection,
        entrance: &DrivenEntrance,
    ) -> Result<JointSectionCommit, HnnError> {
        self.admit_prepared_joint_section(resident, &prepared, entrance)?;
        let pending = prepared.pending;
        let classes = prepared.family.emitted().map(<[usize]>::to_vec);
        let Some(classes) = classes else {
            resident
                .pending
                .get_mut(&pending)
                .expect("checked slot")
                .committed = true;
            return Ok(JointSectionCommit {
                pending,
                family: prepared.family,
                emission: None,
            });
        };
        let labels = classes
            .iter()
            .map(|&class| {
                entrance
                    .incidence()
                    .label(class)
                    .ok_or(HnnError::Unadmitted {
                        reason: "the joint action has its declared primitive boundary label",
                    })
            })
            .collect::<Result<Vec<_>, _>>()?;
        let encoded = entrance
            .admit(&resident.field, &[labels])
            .map_err(HnnError::from)?
            .remove(0);
        Self::admit_arrival(resident, Some(&prepared.moment), &encoded)?;
        let binding = SectionSourceBinding::prepare(resident, pending, &encoded)?;
        let slot = resident.pending.get_mut(&pending).expect("checked slot");
        slot.emission = Some(JointEmissionState {
            classes,
            extent: 0,
            incidence: prepared.incidence,
            binding,
        });
        slot.committed = true;
        let emission = match self.resume_joint_emission(resident, pending, entrance) {
            Ok(entered) => entered,
            Err(error) => {
                // An early failed open published no action; its unchanged deciding slot is usable
                // again. A late refusal returns an acknowledgement through the successful arm.
                if let Some(slot) = resident.pending.get_mut(&pending) {
                    slot.committed = false;
                    slot.emission = None;
                }
                return Err(error);
            }
        };
        Ok(JointSectionCommit {
            pending,
            family: prepared.family,
            emission: Some(emission),
        })
    }

    /// Spend a prepared complete-family prediction at an exterior receiving
    /// boundary. This is a zero-back-action reading: it enters no source cell,
    /// advances no source clock, and claims no actuator/World transport. Only
    /// its independently actual returned section may teach the deciding slot.
    pub fn commit_joint_prediction(
        &self,
        resident: &mut Resident,
        prepared: PreparedJointSection,
        entrance: &DrivenEntrance,
    ) -> Result<JointWordFamily, HnnError> {
        self.admit_prepared_joint_section(resident, &prepared, entrance)?;
        resident.pending.get_mut(&prepared.pending).expect("admitted slot").committed = true;
        Ok(prepared.family)
    }

    fn admit_prepared_joint_section(
        &self,
        resident: &Resident,
        prepared: &PreparedJointSection,
        entrance: &DrivenEntrance,
    ) -> Result<(), HnnError> {
        resident.admit_exact_current()?;
        resident.issuer.admit(&prepared.pending)?;
        let slot = resident
            .pending
            .get(&prepared.pending)
            .ok_or(HnnError::UnknownHandle {
                handle: Handle::Pending(prepared.pending),
            })?;
        if slot.committed || slot.returned.is_some() {
            return Err(HnnError::Unadmitted {
                reason: "a joint section spends its complete-family decision once",
            });
        }
        if prepared.commit != resident.constitution.commit()
            || prepared.current != resident.current
            || resident.moments.get(&prepared.moment) != Some(&prepared.source)
            || slot.moment != Some(prepared.moment)
            || entrance.incidence() != &prepared.incidence
            || slot
                .kept
                .as_ref()
                .is_none_or(|kept| kept.commit != prepared.commit)
        {
            return Err(HnnError::Unadmitted {
                reason: "a joint commit keeps its actual producing source/material/current/entrance and Word",
            });
        }
        Ok(())
    }

    /// Resume only the unentered suffix of the action already decided. The caller first closes
    /// a real carry-out through the existing aeon owner. It cannot replace the entrance or plan,
    /// recompute a different response, replay the prefix, or teach before the action completes.
    pub fn resume_joint_emission(
        &self,
        resident: &mut Resident,
        pending: PendingId,
        entrance: &DrivenEntrance,
    ) -> Result<JointEmissionAcknowledgement, HnnError> {
        resident.issuer.admit(&pending)?;
        let slot = resident
            .pending
            .get(&pending)
            .ok_or(HnnError::UnknownHandle {
                handle: Handle::Pending(pending),
            })?;
        let plan = slot.emission.as_ref().ok_or(HnnError::Unadmitted {
            reason: "a joint emission resumes an actual committed section",
        })?;
        if !slot.committed || plan.complete() || plan.incidence != *entrance.incidence() {
            return Err(HnnError::Unadmitted {
                reason: "a committed joint emission keeps its own entrance and unentered suffix",
            });
        }
        let moment = slot.moment.ok_or(HnnError::Unadmitted {
            reason: "a joint emission has its actual source strand",
        })?;
        let extent = plan.extent;
        let total = plan.classes.len();
        let mut binding = plan.binding.clone();
        let labels = plan
            .classes
            .iter()
            .map(|&class| {
                entrance
                    .incidence()
                    .label(class)
                    .ok_or(HnnError::Unadmitted {
                        reason: "a joint emission enters its declared source labels",
                    })
            })
            .collect::<Result<Vec<_>, _>>()?;
        let encoded = entrance
            .admit(&resident.field, &[labels])
            .map_err(HnnError::from)?
            .remove(0);
        binding.admit(resident, pending, &encoded, extent)?;
        let remaining = encoded.part(extent..total)?;
        Self::admit_arrival(resident, Some(&moment), &remaining)?;
        let before = resident
            .moments
            .get(&moment)
            .cloned()
            .expect("admitted strand");
        let (entered, arrival, mut refusal) = match self.ingest(resident, Some(&moment), &remaining)
        {
            Ok((_, arrival)) => (arrival.forward.cells, Some(arrival), None),
            Err(error) => {
                resident
                    .moments
                    .entry(moment)
                    .or_insert_with(|| before.clone());
                let entered = resident
                    .moments
                    .get(&moment)
                    .map_or(0, |after| after.cells().saturating_sub(before.cells()))
                    as usize;
                if entered == 0 {
                    return Err(error);
                }
                (entered, None, Some(error))
            }
        };
        let next = extent + entered;
        debug_assert!(entered > 0 && next <= total);
        // The actual prefix remains acknowledged even if a late chart/clock read refuses.
        if let Err(error) = binding.acknowledge(resident, &encoded, next) {
            if refusal.is_none() {
                refusal = Some(error);
            }
        }
        if extent == 0 {
            resident.generated += 1;
        }
        let plan = resident
            .pending
            .get_mut(&pending)
            .expect("ingest keeps slot")
            .emission
            .as_mut()
            .expect("committed plan");
        plan.extent = next;
        plan.binding = binding;
        Ok(JointEmissionAcknowledgement {
            entered: extent..next,
            extent: next,
            total,
            moment,
            arrival,
            refusal,
        })
    }

    /// Prepare a native section over the COMPLETE finite class-placement family of its actual
    /// source moment, plus its actual unplaced source. Every configuration uses the same kept
    /// Word's operands, the same carried opening, current frame, receiving phases and blind tree.
    /// No comparison operand or future actual input is an argument.
    ///
    /// [agent-inferred] This admits clocked source placements as `SourceMoment::continued`
    /// defines them. It does not claim a future stream's new cross-pair counts, unknown World
    /// feedback, or a semantic decoder. Unit source transport and a complete primitive class
    /// basis are required. A changed/stale source or cut refuses before a capability is issued.
    /// No response or configuration is deposited. The whole family either agrees on one native
    /// class word or holds; an independent winner per receiving station cannot substitute.
    pub fn prepare_joint_section(
        &self,
        resident: &Resident,
        pending: PendingId,
        entrance: &DrivenEntrance,
    ) -> Result<PreparedJointSection, HnnError> {
        resident.admit_exact_current()?;
        resident.issuer.admit(&pending)?;
        let slot = resident
            .pending
            .get(&pending)
            .ok_or(HnnError::UnknownHandle {
                handle: Handle::Pending(pending),
            })?;
        if slot.committed || slot.returned.is_some() || slot.recorded.is_some() {
            return Err(HnnError::Unadmitted {
                reason: "a joint section prepares an ordinary unused deciding Word",
            });
        }
        let moment = slot.moment.ok_or(HnnError::Unadmitted {
            reason: "a joint section binds one actual issuer-owned source moment",
        })?;
        let source = resident
            .moments
            .get(&moment)
            .ok_or(HnnError::UnknownHandle {
                handle: Handle::Moment(moment),
            })?;
        let current = slot.ratio.current(&resident.field)?;
        if current != resident.current || source != slot.ratio.moment() {
            return Err(HnnError::Unadmitted {
                reason: "a joint section binds its actual unchanged source and current",
            });
        }
        // The retained ACTUAL source uses the proved ingest carrier. The following transient
        // section placements have SourceMoment::continued's separate clocked-span law; they
        // are not retained ingress and cannot be read as SourceCapacity (which refuses extent).
        // Each full placement is checked by continued and by the actual open_storage consumer,
        // under the unit-clock/transport premises below, without publishing its counts.
        SourceCapacity::checked_of(source, &resident.field, &current)?;
        let commit = resident.constitution.commit();
        let kept=slot.kept.as_ref().filter(|kept| kept.commit==commit).ok_or(HnnError::Unadmitted {
            reason:"a joint section uses its actual kept Word at the contemporary constitution",
        })?;
        let field = &resident.field;
        let [ring] = field.sources() else {
            return Err(HnnError::Unadmitted {
                reason: "the joint source-placement consumer has one source incidence",
            });
        };
        if source.incidence() != [*ring]
            || !resident.constitution.transport(*ring).is_one()
            || entrance.incidence().labels() != field.alphabet()
            || (0..field.alphabet())
                .any(|class| !field.ring(*ring).fits(field.ring(*ring).port(class)))
            || (0..*ring).any(|g| {
                (0..field.alphabet()).any(|class| field.ring(g).fits(field.ring(g).port(class)))
            })
        {
            return Err(HnnError::Unadmitted {
                reason: "the joint source-placement family keeps a complete primitive unit source clock and transport",
            });
        }
        let chart = entrance
            .admit(field, &[vec![]])
            .map_err(HnnError::from)?
            .remove(0);
        chart
            .admit_native_driven_chart(field)
            .map_err(HnnError::from)?;
        if chart.sources().iter().map(|&(g, _)| g).collect::<Vec<_>>() != source.incidence() {
            return Err(HnnError::Unadmitted {
                reason: "the joint section's entrance belongs to its source incidence",
            });
        }
        let stations = slot.ratio.phases().aperture();
        source
            .cells()
            .checked_add(u64::try_from(stations).map_err(|_| HnnError::CountOverflow)?)
            .ok_or(HnnError::CountOverflow)?;
        let words = native_words(field.alphabet(), stations)?;
        let actual = self.release_faces(resident, &pending)?;
        let storage = source.open_storage(field, &resident.constitution, &current)?;
        let mut actual_word = Word::open_received_storage(
            field,
            storage,
            kept.word.operands().clone(),
            &slot.opening,
        )?;
        let anchors = actual_word.forward(slot.ratio.phases())?;
        if !kept.word.same_native_execution(&actual_word) {
            return Err(HnnError::Unadmitted {
                reason: "the source-family actual member reproduces its full native opening, primal and carry",
            });
        }
        let reads = crate::hnn::realization::indexed(anchors.len(), |j| {
            slot.ratio
                .phases()
                .read(field, &resident.constitution, &current, &anchors[j])
        })?;
        let raw = Faces::of_reads(&reads, slot.ratio.phases().grain())?;
        if slot.ratio.against(&resident.constitution, &raw, &[])?.faces != actual {
            return Err(HnnError::Unadmitted {
                reason: "the source-family producer reproduces its actual kept Word member exactly",
            });
        }
        let mut responses = vec![JointWordResponse {
            placement: None,
            faces: actual.clone(),
            conditional: Vec::new(),
            raw,
            enclosures: conditional::wave_enclosures(
                field, &resident.constitution, &current, slot.ratio.phases(), &anchors,
            )?,
        }];
        let alternatives = crate::hnn::realization::indexed(words.len(), |index| {
            let placement = &words[index];
            let placed = source.continued(
                field,
                &current,
                *ring,
                &placement.iter().copied().map(Some).collect::<Vec<_>>(),
            )?;
            let storage = placed.open_storage(field, &resident.constitution, &current)?;
            let mut word = Word::open_received_storage(
                field,
                storage,
                kept.word.operands().clone(),
                &slot.opening,
            )?;
            let anchors = word.forward(slot.ratio.phases())?;
            let reads = crate::hnn::realization::indexed(anchors.len(), |j| {
                slot.ratio
                    .phases()
                    .read(field, &resident.constitution, &current, &anchors[j])
            })?;
            let raw = Faces::of_reads(&reads, slot.ratio.phases().grain())?;
            let faces = slot.ratio.against(&resident.constitution, &raw, &[])?.faces;
            Ok(JointWordResponse {
                placement: Some(placement.clone()),
                faces,
                conditional: Vec::new(),
                raw,
                enclosures: conditional::wave_enclosures(
                    field, &resident.constitution, &current, slot.ratio.phases(), &anchors,
                )?,
            })
        })?;
        responses.extend(alternatives);
        Ok(PreparedJointSection {
            pending,
            commit,
            current,
            moment,
            source: source.clone(),
            incidence: entrance.incidence().clone(),
            family: whole_family(&resident.constitution, &slot.ratio, responses, &words)?,
        })
    }
}
