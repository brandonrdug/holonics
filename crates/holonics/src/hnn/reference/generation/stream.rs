//! Prospective native ingress counts on the actual source, read in the deciding frame.
//! Transient branches call the existing ingest/clock/capacity laws, never a second predictor.

use super::*;

impl Reference {
    /// Prepare the complete native ingress span family rather than marginal-only placements.
    /// The branch keeps every actual future offset pair, including request/span cross pairs,
    /// because SourceMoment::ingest owns them. Every native carry-stopped prefix is checked
    /// against its actually reached cloned Current and the proved ingest carrier. Nothing is
    /// entered into the resident, its address or material, and no future target is supplied.
    ///
    /// [agent-inferred] The resulting counts are prospective source initial configurations,
    /// expressed by open_storage in the ORIGINAL deciding frame, at unit source transport.
    /// They all use its same kept native operands/opening/pump clock/phases and blind tree.
    /// This is not execution of a future learning policy or World. Actual emission/return
    /// subsequently uses the existing committed prefix/suffix and independent observation law.
    pub fn prepare_joint_stream_section(
        &self,
        resident: &Resident,
        pending: PendingId,
        entrance: &DrivenEntrance,
    ) -> Result<PreparedJointSection, HnnError> {
        // Reuse every original admission and the full actual-native execution equality gate.
        // This first realization also reads the placement family; its work is charged by the
        // measured consumer rather than concealed as a cheaper native span producer.
        let mut prepared = self.prepare_joint_section(resident, pending, entrance)?;
        // The prerequisite placement read is real work even though this consumer
        // replaces its family with the native ingress family below.
        let prerequisite_work = prepared.family.conditional_work.clone();
        let field = &resident.field;
        let slot = resident
            .pending
            .get(&pending)
            .expect("admitted deciding slot");
        let kept = slot.kept.as_ref().expect("admitted actual kept Word");
        let words = native_words(field.alphabet(), slot.ratio.phases().aperture())?;
        let branches = crate::hnn::realization::indexed(words.len(), |index| {
            let classes = &words[index];
            let labels = classes
                .iter()
                .map(|&class| {
                    entrance
                        .incidence()
                        .label(class)
                        .ok_or(HnnError::Unadmitted {
                            reason: "every prospective class has its native boundary label",
                        })
                })
                .collect::<Result<Vec<_>, _>>()?;
            let cells = entrance.admit(field, &[labels])?.remove(0);
            let mut moment = prepared.source.clone();
            let mut future = prepared.current.clone();
            let mut entered = 0;
            while entered < cells.len() {
                let suffix = cells.part(entered..cells.len())?;
                let ingress = moment.ingest(field, &mut future, &suffix)?;
                if ingress.cells == 0 {
                    return Err(HnnError::Unadmitted {
                        reason: "a prospective native ingress prefix makes actual source-clock progress",
                    });
                }
                entered += ingress.cells;
                SourceCapacity::checked_of(&moment, field, &future)?;
            }
            let storage = moment.open_storage(field, &resident.constitution, &prepared.current)?;
            // Native clock squares and unit source transport give the exact source-frame join:
            // s_lambda0 = P^(lambda0-lambda_w) s_lambda_w on every actual ring.
            let future_storage = moment.open_storage(field, &resident.constitution, &future)?;
            for ring in 0..field.rings().len() {
                let back = &prepared.current.lift()[ring] - &future.lift()[ring];
                if field.ring(ring).rotate(&future_storage[ring], &back) != storage[ring] {
                    return Err(HnnError::Unadmitted {
                        reason: "the native prospective source rechart equals its original deciding-frame imposition",
                    });
                }
            }
            let mut word = Word::open_received_storage(
                field,
                storage,
                kept.word.operands().clone(),
                &slot.opening,
            )?;
            let anchors = word.forward(slot.ratio.phases())?;
            let reads = crate::hnn::realization::indexed(anchors.len(), |j| {
                slot.ratio.phases().read(
                    field,
                    &resident.constitution,
                    &prepared.current,
                    &anchors[j],
                )
            })?;
            let raw = Faces::of_reads(&reads, slot.ratio.phases().grain())?;
            let faces = slot.ratio.against(&resident.constitution, &raw, &[])?.faces;
            Ok((
                JointWordResponse {
                    placement: Some(classes.clone()),
                    faces,
                    conditional: Vec::new(),
                    raw,
                    enclosures: conditional::wave_enclosures(
                        field,
                        &resident.constitution,
                        &prepared.current,
                        slot.ratio.phases(),
                        &anchors,
                    )?,
                },
                future,
            ))
        })?;
        // The primitive source chart must certify a common complete clock. Receiver rows
        // alone cannot stand in for this full source/clock comparison.
        let common = &branches
            .first()
            .expect("nonempty complete class partition")
            .1;
        if branches.iter().any(|(_, current)| current != common) {
            return Err(HnnError::Unadmitted {
                reason: "the complete native ingress family has one declared full source clock",
            });
        }
        let mut responses = vec![prepared.family.responses()[0].clone()];
        responses.extend(branches.into_iter().map(|(response, _)| response));
        prepared.family = whole_family_on(
            &resident.constitution,
            &slot.ratio,
            responses,
            &words,
            "complete native primitive ingress spans, with first/offset/cross-pair counts checked on each reached clone; original deciding frame, same actual operands/opening/phases and conservative scored conditional cover",
        )?;
        prepared
            .family
            .conditional_work
            .include(&prerequisite_work)?;
        Ok(prepared)
    }
}

#[cfg(test)]
mod tests;
