//! Paired receiving through each participant's actual recorded passage.
use super::*;

/// A distinct recorded capability: the ordinary identity contact keeps its original guards.
/// Both actual native station crossings and pump clocks agree; each pressure, material and
/// carried motion remains its producing participant's own. Generating peers require a separate
/// returned-face/source witness and are refused here.
#[derive(Debug)]
pub struct RecordedPairedContact(PairedContact);

impl RecordedPairedContact {
    pub fn identity(
        left: &Resident,
        left_pending: PendingId,
        right: &Resident,
        right_pending: PendingId,
    ) -> Result<Self, HnnError> {
        let pending = [left_pending, right_pending];
        let slots = [slot(left, left_pending)?, slot(right, right_pending)?];
        if left.occurrence() == right.occurrence() {
            return Err(HnnError::Unadmitted {
                reason: "a recorded pair joins distinct learning occurrences",
            });
        }
        if left.field != right.field
            || left.current != right.current
            || slots[0].ratio.phases() != slots[1].ratio.phases()
            || slots[0].ratio.anchor() != slots[1].ratio.anchor()
        {
            return Err(HnnError::Unadmitted {
                reason: "recorded identity peers share the complete field, receiver, current and lifted chart",
            });
        }
        let recorded = RecordedPeers::capture([left, right], pending)?;
        Ok(Self(PairedContact {
            pending,
            producing: [left.constitution.clone(), right.constitution.clone()],
            current: [left.current.clone(), right.current.clone()],
            ratio: [slots[0].ratio.clone(), slots[1].ratio.clone()],
            opening: [slots[0].opening.clone(), slots[1].opening.clone()],
            field: left.field.clone(),
            recorded: Some(recorded),
        }))
    }
}

impl Reference {
    /// The same paired comparison/publication law, with each own recorded forward and adjoint.
    pub fn deposit_mutual_recorded(
        &self,
        left: &mut Resident,
        right: &mut Resident,
        contact: RecordedPairedContact,
    ) -> Result<MutualDeposition, HnnError> {
        self.receive_pair(left, right, contact.0)
    }
}

/// Actual exterior producing inputs and held points bound before either comparison.
#[derive(Clone, Debug, PartialEq)]
pub(super) struct RecordedPeers {
    passages: [RecordedPassage; 2],
    held: [crate::hnn::word::RecordingCarry; 2],
}

pub(super) fn slot(owner: &Resident, pending: PendingId) -> Result<&PendingSlot, HnnError> {
    owner.admit_recorded_current()?;
    owner.issuer.admit(&pending)?;
    let slot = owner.pending.get(&pending).ok_or(HnnError::UnknownHandle {
        handle: Handle::Pending(pending),
    })?;
    if slot.committed || owner.generated > 0 {
        return Err(HnnError::Unadmitted {
            reason: "recorded receiving peers have no committed action or returned soft-face authority",
        });
    }
    if slot.recorded.is_none() || owner.recording.is_none() {
        return Err(HnnError::Unadmitted {
            reason: "each recorded peer carries its own actual pending passage and recording point",
        });
    }
    if slot.ratio.anchor() != owner.current.lift() {
        return Err(HnnError::Unadmitted {
            reason: "a recorded receiving peer keeps its actual source navigator frame",
        });
    }
    Ok(slot)
}

impl RecordedPeers {
    fn capture(owners: [&Resident; 2], pending: [PendingId; 2]) -> Result<Self, HnnError> {
        let slots = [slot(owners[0], pending[0])?, slot(owners[1], pending[1])?];
        let passages = [
            slots[0].recorded.clone().expect("admitted passage"),
            slots[1].recorded.clone().expect("admitted passage"),
        ];
        let held = [
            owners[0].recording.clone().expect("admitted point"),
            owners[1].recording.clone().expect("admitted point"),
        ];
        let mut starts = [0; 2];
        for side in 0..2 {
            if passages[side].end != held[side] {
                return Err(HnnError::Unadmitted {
                    reason: "a recorded identity contact consumes each pending passage at its own held end",
                });
            }
            let length = slots[side]
                .ratio
                .phases()
                .junction_steps()
                .checked_sub(1)
                .ok_or(HnnError::CountOverflow)?;
            starts[side] = held[side]
                .ticks()
                .checked_sub(length)
                .ok_or(HnnError::CountOverflow)?;
            if passages[side].pressure.len() != length {
                return Err(HnnError::Shape {
                    what: "the recorded peer's consumed pressure extent",
                    expected: length,
                    found: passages[side].pressure.len(),
                });
            }
            let opening_tick = match &slots[side].opening {
                WordOpening::Rest => 0,
                WordOpening::Received { carry, .. } => carry.ticks,
            };
            if opening_tick != starts[side] {
                return Err(HnnError::Unadmitted {
                    reason: "a recorded peer preserves its actual native Word opening clock",
                });
            }
            match &passages[side].opening {
                RecordedOpening::Bind(_) if starts[side] != 0 => {
                    return Err(HnnError::Unadmitted {
                        reason: "a peer recording bind has its actual first physical crossing",
                    });
                }
                RecordedOpening::Continue(opening) if opening.ticks() != starts[side] => {
                    return Err(HnnError::Unadmitted {
                        reason: "a peer recording continues from its actual physical opening",
                    });
                }
                _ => {}
            }
        }
        // [agent-inferred] Every native pump frame participating in this first identity
        // transport agrees. Different schedules require their actual intertwiner; matching
        // only the recorded ring's endpoint phase cannot certify the other carried modes.
        for ring in 0..owners[0].field.rings().len() {
            let frame = |owner: &Resident| {
                owner
                    .constitution
                    .ring_resonator(ring)
                    .map(|material| (material.phases(), material.pump().cloned()))
            };
            if frame(owners[0]) != frame(owners[1]) {
                return Err(HnnError::Unadmitted {
                    reason: "recorded identity peers share every declared native pump frame",
                });
            }
        }
        let [a, b] = [&held[0], &held[1]];
        let [ao, bo] = [a.operands(), b.operands()];
        if starts[0] != starts[1]
            || a.ticks() != b.ticks()
            || a.ring() != b.ring()
            || a.coordinate() != b.coordinate()
            || a.lattice() != b.lattice()
            || ao.hop() != bo.hop()
            || ao.phases() != bo.phases()
            || ao.material().pump() != bo.material().pump()
            || (starts[0]..=a.ticks()).any(|tick| ao.phase_at(tick) != bo.phase_at(tick))
        {
            return Err(HnnError::Unadmitted {
                reason: "recorded identity peers share actual station crossings, hop and pump phase transport",
            });
        }
        match (&slots[0].opening, &slots[1].opening) {
            (WordOpening::Rest, WordOpening::Rest) => {}
            (
                WordOpening::Received {
                    carry: a,
                    absorption: aa,
                },
                WordOpening::Received {
                    carry: b,
                    absorption: ba,
                },
            ) if aa == ba && a.change.resonator_phases == b.change.resonator_phases => {}
            _ => {
                return Err(HnnError::Unadmitted {
                    reason: "recorded identity peers share the actual receiving opening and pump frames",
                });
            }
        }
        Ok(Self { passages, held })
    }

    pub(super) fn admits(
        &self,
        owners: [&Resident; 2],
        pending: [PendingId; 2],
    ) -> Result<(), HnnError> {
        for side in 0..2 {
            let actual = slot(owners[side], pending[side])?;
            if actual.recorded.as_ref() != Some(&self.passages[side])
                || owners[side].recording.as_ref() != Some(&self.held[side])
            {
                return Err(HnnError::Unadmitted {
                    reason: "a recorded peer contact preserves each own pressure, opening, end and held point",
                });
            }
        }
        Ok(())
    }

    pub(super) fn read<'f>(
        &self,
        side: usize,
        field: &'f Field,
        material: &Constitution,
        ratio: &PendingRatio,
        opening: &WordOpening,
        charts: &mut Charts,
        prepared: &mut crate::hnn::propagation::PreparedOperands,
    ) -> Result<(Word<'f>, Faces), HnnError> {
        let passage = &self.passages[side];
        let (word, faces) = ratio.read_recorded_riding(
            field,
            material,
            Some(material),
            charts,
            opening,
            passage.opening.as_opening(),
            &passage.pressure,
            0,
            Some(prepared),
        )?;
        if word.recording_carry()? != passage.end {
            return Err(HnnError::Unadmitted {
                reason: "the paired recorded return reproduces its own actual recording end and pump phase",
            });
        }
        Ok((word, faces))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hnn::constitution::Lattice;
    use crate::hnn::propagation::Operands;
    use crate::hnn::ring::ResonatorMaterial;
    use crate::hnn::tests::{learning::chain, support::encoded};
    use crate::hnn::wave::MatchedWave;
    use crate::ratio::{integer, rat};

    fn arm(reference: &Reference, side: usize) -> (Resident, PendingId) {
        let field = chain();
        let width = field.ring(0).width();
        let identity = crate::ratio::linear::ExactRatMatrix::identity(width).unwrap();
        let material = ResonatorMaterial::new(
            identity.clone(),
            identity.scaled(&integer(2)),
            crate::ratio::linear::ExactRatMatrix::zero(width, width).unwrap(),
            None,
        )
        .unwrap();
        let theta = Constitution::initial(&field, 1 << 40)
            .unwrap()
            .with_ring_resonator(&field, 0, material)
            .unwrap();
        let current = Current::at_rest(&field);
        let mut owner = reference.mount_with(&field, &current, theta).unwrap();
        let phases = ReceivingPhases::declare(
            &field,
            owner.constitution(),
            &current,
            &field.receivers()[0],
        )
        .unwrap();
        let mut operands = Operands::at_cut(&field, owner.constitution(), &current).unwrap();
        let port = operands.exact_resonator(0).unwrap();
        let wave = MatchedWave::new(
            port.admittance().clone(),
            port.hop().clone(),
            (0..phases.junction_steps() - 1)
                .map(|k| rat((k as i64 % 5) + 1 + side as i64, 8))
                .collect(),
        )
        .unwrap();
        let binding = RecordingDeclaration {
            ring: 0,
            coordinate: 0,
            lattice: Some(Lattice::new(32)),
        };
        let pending = reference
            .refine_recorded(&mut owner, &phases, &wave, 0, Some(binding))
            .unwrap()
            .0;
        let targets = if side == 0 { vec![2, 3] } else { vec![0, 1] };
        let staged = reference
            .compare(&mut owner, pending, &encoded(&field, &targets))
            .unwrap()
            .0;
        reference.deposit(&mut owner, staged).unwrap();
        let pending = reference
            .refine_recorded(&mut owner, &phases, &wave, 0, None)
            .unwrap()
            .0;
        (owner, pending)
    }

    #[test]
    fn recorded_pair_late_second_reread_retains_own_arrivals_and_recording_without_partial_material()
     {
        let reference = Reference::new(16, 1 << 40);
        let (mut a, pa) = arm(&reference, 0);
        let (mut b, pb) = arm(&reference, 1);
        let before = [a.constitution.clone(), b.constitution.clone()];
        let carries = [a.carried.clone(), b.carried.clone()];
        let recordings = [a.recording.clone(), b.recording.clone()];
        let counts = [
            a.ledger.balance().depositions,
            b.ledger.balance().depositions,
        ];
        let passages = [
            a.pending[&pa].recorded.clone(),
            b.pending[&pb].recorded.clone(),
        ];
        let contact = RecordedPairedContact::identity(&a, pa, &b, pb).unwrap();
        recorded_reread::take();
        REREAD_FAULT.with(|fault| fault.set(Some(b.occurrence())));
        let returned = reference
            .deposit_mutual_recorded(&mut a, &mut b, contact)
            .unwrap();
        REREAD_FAULT.with(|fault| fault.set(None));
        let refusal = returned.publication.unwrap_err();
        assert_eq!(refusal.participant, Participant::Right);
        assert!(matches!(refusal.reason, HnnError::Realization { .. }));
        for (side, owner) in [(0, &a), (1, &b)] {
            assert_eq!(owner.constitution, before[side]);
            assert_eq!(owner.carried, carries[side]);
            assert_eq!(owner.recording, recordings[side]);
            assert_eq!(owner.ledger.balance().depositions, counts[side]);
            assert_eq!(owner.arrived.as_ref().unwrap().recorded, passages[side]);
            assert!(owner.arrived.as_ref().unwrap().comparison.is_paired());
            assert!(owner.staged.is_empty() && owner.pending.is_empty());
            assert!(
                returned.comparisons[side]
                    .covector
                    .logits()
                    .iter()
                    .flatten()
                    .any(|x| !x.is_zero())
            );
        }
        assert!(
            recorded_reread::take()
                .iter()
                .any(|(_, recorded, ordinary)| recorded != ordinary),
            "the prepared first successor consumed real recorded pressure, not ordinary zero drive"
        );
    }

    #[test]
    fn recorded_pair_binds_each_pressure_and_actual_end_before_either_receipt() {
        let reference = Reference::new(16, 1 << 40);
        let (mut a, pa) = arm(&reference, 0);
        let (mut b, pb) = arm(&reference, 1);
        let original = a.pending[&pa].recorded.clone().unwrap();
        let foreign_end = b.pending[&pb].recorded.as_ref().unwrap().end.clone();
        assert_ne!(
            original.end, foreign_end,
            "both peers actually have different driven states"
        );
        a.pending
            .get_mut(&pa)
            .unwrap()
            .recorded
            .as_mut()
            .unwrap()
            .end = foreign_end;
        assert!(RecordedPairedContact::identity(&a, pa, &b, pb).is_err());
        a.pending.get_mut(&pa).unwrap().recorded = Some(original.clone());
        let contact = RecordedPairedContact::identity(&a, pa, &b, pb).unwrap();
        let before = [a.constitution.clone(), b.constitution.clone()];
        let cells = [a.ledger.balance().cells, b.ledger.balance().cells];
        let substituted = MatchedWave::new(
            original.pressure.admittance().clone(),
            original.pressure.hop().clone(),
            vec![Rat::zero(); original.pressure.len()],
        )
        .unwrap();
        a.pending
            .get_mut(&pa)
            .unwrap()
            .recorded
            .as_mut()
            .unwrap()
            .pressure = substituted;
        assert!(
            reference
                .deposit_mutual_recorded(&mut a, &mut b, contact)
                .is_err()
        );
        assert_eq!(a.constitution, before[0]);
        assert_eq!(b.constitution, before[1]);
        assert_eq!([a.ledger.balance().cells, b.ledger.balance().cells], cells);
        assert!(a.pending.contains_key(&pa) && b.pending.contains_key(&pb));
        a.pending.get_mut(&pa).unwrap().recorded = Some(original.clone());
        let short = MatchedWave::new(
            original.pressure.admittance().clone(),
            original.pressure.hop().clone(),
            vec![Rat::zero(); original.pressure.len() - 1],
        )
        .unwrap();
        a.pending
            .get_mut(&pa)
            .unwrap()
            .recorded
            .as_mut()
            .unwrap()
            .pressure = short;
        assert!(matches!(
            RecordedPairedContact::identity(&a, pa, &b, pb),
            Err(HnnError::Shape { .. })
        ));
        a.pending.get_mut(&pa).unwrap().recorded = Some(original);
        let width = a.field.ring(2).width();
        let identity = crate::ratio::linear::ExactRatMatrix::identity(width).unwrap();
        let pump = crate::hnn::ring::PumpDeclaration::new(
            Rat::zero(),
            crate::holon::parametron::Carrier::new(Rat::one(), Rat::zero()).unwrap(),
            crate::hnn::ring::PumpStep::Quarter,
        )
        .unwrap();
        let foreign_frame = ResonatorMaterial::new(
            identity.clone(),
            identity.scaled(&integer(2)),
            crate::ratio::linear::ExactRatMatrix::zero(width, width).unwrap(),
            Some(pump),
        )
        .unwrap();
        a.constitution = a
            .constitution
            .clone()
            .with_ring_resonator(&a.field, 2, foreign_frame)
            .unwrap();
        assert!(matches!(
            RecordedPairedContact::identity(&a, pa, &b, pb),
            Err(HnnError::Unadmitted {
                reason: "recorded identity peers share every declared native pump frame"
            })
        ));
    }
}
