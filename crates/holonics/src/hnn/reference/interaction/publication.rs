//! The common reception publication, prepared against one exclusively borrowed occurrence.
//!
//! [agent-inferred] All current/constitution, canonical momentum, enclosure, held-column and
//! receiving-chart guards run before any resident write. The resident's chart/tally/ledger
//! successors are detached calculation operands, not a fork or another issuer. Dropping this
//! owner leaves the actual occurrence unchanged; consuming it commits exactly once.
//!
//! The outer recorded/source/World owner validates its own operands before calling this
//! common law. This owner mints no Word, source, comparison or publication authority.

use super::super::ingress::RecordedSourceBinding;
use super::*;
use crate::hnn::word::variation::HeldContactVariation;

/// A validated common successor held behind the exclusive borrow of its actual resident.
///
/// It is intentionally neither Clone nor a saved state. Multiple disjoint residents can be
/// prepared before any is committed: if a later preparation refuses, dropping every earlier
/// value publishes nothing. This is a native acknowledgement prerequisite, not a device batch.
#[must_use = "preparation publishes nothing until it is consumed by commit"]
pub(crate) struct PreparedReceptionPublication<'r> {
    owner: &'r mut Resident,
    constitution: Constitution,
    carry: ReceptionCarry,
    error: Option<EndChange>,
    variation: Option<HeldContactVariation>,
    receiving_chart: Encoded,
    charts: Charts,
    tally: ChartTally,
    ledger: EnclosedLedger,
    moved: bool,
}

impl<'r> PreparedReceptionPublication<'r> {
    /// The existing common publication law, with all fallible reads before the final write.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn prepare(
        owner: &'r mut Resident,
        material: Option<Constitution>,
        point: HolonState<ReceptionCarry>,
        charts: Option<Charts>,
        error: Option<EndChange>,
        chart: &Encoded,
        variation: Option<HeldContactVariation>,
        receiving_translation: bool,
        recorded_initialization: bool,
    ) -> Result<Self, HnnError> {
        owner.admit_receiving_chart(chart)?;
        // The invariant belongs to this owner even when a future caller omits its preflight.
        // No unimplemented transport/absorption can silently turn a nonzero box into an exact
        // point. A supported charted producer returns its new box explicitly.
        if error.is_none() {
            owner.admit_exact_current_point()?;
        }
        let next = material.unwrap_or_else(|| owner.constitution.clone());
        match (&owner.held_contact_variation,&variation) {
            (None,None) => {},
            (None,Some(new)) if recorded_initialization && error.is_none()
                && new.matches(&next,&point.configuration)
                && new.action() == crate::hnn::word::variation::ContactVariationAction::RealizedFactorTranslation
                && new.reading().words == 1 => {},
            (Some(old),Some(new)) if error.is_none()
                && (receiving_translation || next == owner.constitution || old.action()==
                    crate::hnn::word::variation::ContactVariationAction::RealizedFactorTranslation)
                && new.matches(&next,&point.configuration)
                && new.coordinates() == old.coordinates()
                && new.action() == old.action()
                && (if receiving_translation { old.reading().words==new.reading().words }
                    else { old.reading().words.checked_add(1)==Some(new.reading().words) }) => {},
            _ => return Err(HnnError::Unadmitted {
                reason:"publication must transport/rebase the held differential at its actual material, clock and parameter identity",
            }),
        }
        if point.commit != next.commit() || !point.configuration.fits(&owner.field) {
            return Err(HnnError::ContinuingState {
                what: "the returned Holon point and its producing material/field",
            });
        }
        let carry = &point.configuration;
        for (a, state) in carry.change.states.iter().enumerate() {
            let factor = FieldMaterial::contact_storage(&next, a);
            let capacity = factor.multiply(&factor.transpose()?)?;
            if capacity.apply(&state[1])? != carry.momenta[a] {
                return Err(HnnError::HeldMomentum { contact: a });
            }
            let exponent = contact_exponent(&owner.field, a, owner.current.lift())?;
            if exponent.phase != 0
                || power_of_two(&exponent.carry)? * owner.field.contact(a).admittance()
                    != carry.conductances[a]
            {
                return Err(HnnError::ContinuingState {
                    what: "the returned current keeps its actual port reference frame",
                });
            }
        }
        for (g, (state, momentum)) in carry
            .change
            .resonators
            .iter()
            .zip(&carry.resonator_momenta)
            .enumerate()
        {
            if let (Some([_, rate]), Some(momentum)) = (state, momentum) {
                let resonator = next.resonator(g).ok_or(HnnError::Resonator {
                    ring: g,
                    what: "a returned loaded current has its producing material",
                })?;
                if resonator.forms().0.apply(rate)? != *momentum {
                    return Err(HnnError::Resonator {
                        ring: g,
                        what: "a returned loaded current keeps its canonical momentum",
                    });
                }
            }
        }
        if let Some(error) = &error {
            let shaped = ReceptionCarry {
                change: error.clone(),
                ..carry.clone()
            };
            if !shaped.fits(&owner.field)
                || coefficients(error).any(|x| x < &Rat::zero())
                || error.resonator_phases != carry.change.resonator_phases
            {
                return Err(HnnError::ContinuingState {
                    what: "the current and nonnegative enclosure have the same native shape and pump frame",
                });
            }
        }
        let moved = next != owner.constitution;
        let mut next_charts = charts.unwrap_or_else(|| owner.charts.clone());
        let mut next_tally = owner.tally.clone();
        let mut next_ledger = owner.ledger.clone();
        if moved {
            if let Some(arrived) = &owner.arrived {
                let (reread, readings) =
                    arrived.code_length(&owner.field, &next, &mut next_charts)?;
                next_tally.read(&readings);
                next_ledger.deposit(reread)?;
            }
        }
        Ok(Self {
            owner,
            constitution: next,
            carry: point.configuration,
            error,
            variation,
            receiving_chart: chart.clone(),
            charts: next_charts,
            tally: next_tally,
            ledger: next_ledger,
            moved,
        })
    }

    /// Publish the already validated common successor. No fallible operation occurs here.
    pub(crate) fn commit(self) {
        self.commit_common();
    }

    /// The outer recorded owner has already admitted these actual recording/source operands.
    /// Its checks must finish before `prepare` takes the exclusive resident borrow.
    pub(super) fn commit_recorded(
        self,
        recording: crate::hnn::word::RecordingCarry,
        source: RecordedSourceBinding,
    ) -> &'r mut Resident {
        let owner = self.commit_common();
        owner.recording = Some(recording);
        owner.recorded_source = Some(source);
        owner
    }

    fn commit_common(self) -> &'r mut Resident {
        let Self {
            owner,
            constitution,
            carry,
            error,
            variation,
            receiving_chart,
            charts,
            tally,
            ledger,
            moved,
        } = self;
        owner.constitution = constitution;
        owner.carried = Some(carry);
        owner.carried_error = error;
        owner.held_contact_variation = variation;
        owner.receiving_chart = Some(receiving_chart);
        owner.charts = charts;
        owner.tally = tally;
        owner.ledger = ledger;
        if moved {
            owner.prepared_recorded.invalidate();
        }
        if moved {
            owner.forget_kept_reads();
        }
        owner
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hnn::constitution::{CAMPAIGN_ONE_BUDGET, Lattice};
    use crate::hnn::physical::PhysicalReceiver;
    use crate::hnn::propagation::Operands;
    use crate::hnn::wave::MatchedWave;
    use crate::hnn::word::variation::VariationBudget;
    use crate::hnn::word::{RecordingCarry, Word, WordOpening};
    use crate::ratio::{integer, rat};

    fn mounted_recorded_current(
        field: &Field,
        theta: &Constitution,
        current: &Current,
        wave: &MatchedWave,
    ) -> Resident {
        let receiver = &field.receivers()[0];
        let phases = ReceivingPhases::declare(field, theta, current, receiver).unwrap();
        let ops = Operands::at_cut_charted(field, theta, current, &mut Charts::new()).unwrap();
        let shape = EndChange::rest(field, &ops);
        let state_coordinates = coefficients(&shape).count();
        let parameters: usize = (0..field.contacts().len())
            .map(|a| {
                [
                    FieldMaterial::contact_storage(theta, a),
                    FieldMaterial::contact_stiffness(theta, a),
                    FieldMaterial::contact_dissipation(theta, a),
                ]
                .iter()
                .map(|f| f.rows() * f.columns())
                .sum::<usize>()
            })
            .sum();
        let budget = VariationBudget {
            ratios: parameters * state_coordinates,
            bits: CAMPAIGN_ONE_BUDGET,
            column_ticks: 3 * phases.junction_steps() * parameters,
        };
        let empty = crate::hnn::tests::support::encoded(field, &[]);
        // Two calls to this helper mount two genuinely distinct occurrences. No resident fork,
        // cloned resident or reissued handle stands in for the all-before-any publication law.
        let mut physical =
            PhysicalReceiver::new(field, theta.clone(), current.clone(), WordOpening::Rest)
                .unwrap();
        let passage = physical
            .receive_recorded_contact_blind(
                &empty,
                receiver,
                wave,
                0,
                Some(RecordingDeclaration {
                    ring: 0,
                    coordinate: 0,
                    lattice: Some(Lattice::new(32)),
                }),
                Some(budget),
            )
            .unwrap();
        assert!(passage.closes());
        assert_eq!(
            physical
                .resident()
                .held_contact_variation()
                .unwrap()
                .reading()
                .words,
            1
        );
        physical.into_resident()
    }

    struct Candidate {
        point: HolonState<ReceptionCarry>,
        charts: Charts,
        recording: RecordingCarry,
        variation: HeldContactVariation,
        source: RecordedSourceBinding,
    }

    fn next_candidate(field: &Field, owner: &Resident, wave: &MatchedWave) -> Candidate {
        owner.admit_recorded_contact_current().unwrap();
        let receiver = &field.receivers()[0];
        let phases =
            ReceivingPhases::declare(field, owner.constitution(), owner.current(), receiver)
                .unwrap();
        let carry = owner.carried().unwrap();
        let recording = owner.recording().unwrap();
        let source = owner.recorded_continuation_source_arc().unwrap();
        let mut charts = owner.reception_charts();
        let mut prepared = owner.reception_prepared_operands();
        // Use the same native no-imposition opener and J transport as the public contact
        // consumer. Only actual completed Word operands mint its source publication operand.
        let (mut word, _) = Word::continue_source_received_recorded_prepared(
            field,
            owner.constitution(),
            owner.current(),
            source,
            &mut charts,
            carry,
            recording,
            &mut prepared,
        )
        .unwrap();
        let held = owner.held_contact_variation().unwrap();
        let opened = held.opened(&word).unwrap();
        let next = held
            .run_recorded_tick_only(
                &mut word,
                wave,
                carry.ticks,
                phases.junction_steps(),
                &opened,
                |_| Ok(()),
            )
            .unwrap();
        let point = HolonState::at(word.reception_end().unwrap(), owner.constitution().commit());
        let recording = word.recording_carry().unwrap();
        let source = owner
            .prepare_recorded_source_publication(
                word.recorded_source_operand().unwrap(),
                owner.constitution(),
                &recording,
                &point.configuration,
            )
            .unwrap();
        assert_eq!(recording.ring(), owner.recording().unwrap().ring());
        assert_eq!(recording.operands(), owner.recording().unwrap().operands());
        assert_eq!(recording.lattice(), owner.recording().unwrap().lattice());
        assert_eq!(recording.ticks(), point.configuration.ticks);
        Candidate {
            point,
            charts,
            recording,
            variation: next,
            source,
        }
    }

    impl Candidate {
        fn prepare<'r>(
            self,
            owner: &'r mut Resident,
            chart: &Encoded,
        ) -> Result<
            (
                PreparedReceptionPublication<'r>,
                RecordingCarry,
                RecordedSourceBinding,
            ),
            HnnError,
        > {
            let prepared = PreparedReceptionPublication::prepare(
                owner,
                None,
                self.point,
                Some(self.charts),
                None,
                chart,
                Some(self.variation),
                false,
                true,
            )?;
            Ok((prepared, self.recording, self.source))
        }
    }

    #[test]
    fn reception_cohort_late_preparation_refusal_publishes_no_member() {
        let (field, theta, current) =
            crate::hnn::physical::contact::recorded_contact_tests::fixture();
        let phases =
            ReceivingPhases::declare(&field, &theta, &current, &field.receivers()[0]).unwrap();
        let wave = MatchedWave::new(
            integer(2),
            field.step().clone(),
            (0..3 * phases.junction_steps())
                .map(|n| rat((n as i64 % 3) + 1, 7))
                .collect(),
        )
        .unwrap();
        let mut first = mounted_recorded_current(&field, &theta, &current, &wave);
        let mut second = mounted_recorded_current(&field, &theta, &current, &wave);
        let before_first = format!("{first:?}");
        let before_second = format!("{second:?}");
        let chart = crate::hnn::tests::support::encoded(&field, &[]);
        let one = next_candidate(&field, &first, &wave);
        let mut two = next_candidate(&field, &second, &wave);
        // After an actual complete passage/source operand, violate the second candidate's
        // canonical momentum. Shape/commit/J identity still match; the common Cw guard refuses.
        two.point.configuration.momenta[0][0] += integer(1);
        let staged_first = one.prepare(&mut first, &chart).unwrap();
        let refused_second = two.prepare(&mut second, &chart);
        assert!(matches!(
            refused_second,
            Err(HnnError::HeldMomentum { contact: 0 })
        ));
        drop(refused_second);
        drop(staged_first);
        assert_eq!(format!("{first:?}"), before_first);
        assert_eq!(format!("{second:?}"), before_second);
    }

    #[test]
    fn reception_cohort_commits_each_native_source_recording_and_differential_once() {
        let (field, theta, current) =
            crate::hnn::physical::contact::recorded_contact_tests::fixture();
        let phases =
            ReceivingPhases::declare(&field, &theta, &current, &field.receivers()[0]).unwrap();
        let ticks = phases.junction_steps();
        let wave = MatchedWave::new(
            integer(2),
            field.step().clone(),
            (0..3 * ticks).map(|n| rat((n as i64 % 3) + 1, 7)).collect(),
        )
        .unwrap();
        let mut first = mounted_recorded_current(&field, &theta, &current, &wave);
        let mut second = mounted_recorded_current(&field, &theta, &current, &wave);
        let chart = crate::hnn::tests::support::encoded(&field, &[]);
        let one = next_candidate(&field, &first, &wave);
        let two = next_candidate(&field, &second, &wave);
        let expected_first = (
            one.point.configuration.clone(),
            one.recording.clone(),
            one.variation.columns(),
            one.variation.column_radii(),
            one.variation.reading().clone(),
        );
        let expected_second = (
            two.point.configuration.clone(),
            two.recording.clone(),
            two.variation.columns(),
            two.variation.column_radii(),
            two.variation.reading().clone(),
        );
        let source_first = first.recorded_continuation_source_arc().unwrap();
        let source_second = second.recorded_continuation_source_arc().unwrap();
        assert!(
            !Arc::ptr_eq(&source_first, &source_second),
            "actual source occurrences are distinct"
        );
        let (staged_first, recording_first, binding_first) =
            one.prepare(&mut first, &chart).unwrap();
        let (staged_second, recording_second, binding_second) =
            two.prepare(&mut second, &chart).unwrap();
        // Both complete preparations exist before either write. Each consuming commit is
        // infallible, so no later preparation/recording/source error can split this cohort.
        staged_first.commit_recorded(recording_first, binding_first);
        staged_second.commit_recorded(recording_second, binding_second);
        for (owner, expected, original_source) in [
            (&first, &expected_first, &source_first),
            (&second, &expected_second, &source_second),
        ] {
            assert_eq!(owner.carried(), Some(&expected.0));
            assert_eq!(owner.recording(), Some(&expected.1));
            let held = owner.held_contact_variation().unwrap();
            assert_eq!(held.columns(), expected.2);
            assert_eq!(held.column_radii(), expected.3);
            assert_eq!(held.reading(), &expected.4);
            assert_eq!(held.reading().words, 2);
            assert_eq!(owner.carried().unwrap().ticks, 2 * ticks);
            assert!(Arc::ptr_eq(
                &owner.recorded_continuation_source_arc().unwrap(),
                original_source
            ));
            for (a, state) in owner.carried().unwrap().change.states.iter().enumerate() {
                let factor = FieldMaterial::contact_storage(owner.constitution(), a);
                let capacity = factor.multiply(&factor.transpose().unwrap()).unwrap();
                assert_eq!(
                    capacity.apply(&state[1]).unwrap(),
                    owner.carried().unwrap().momenta[a]
                );
            }
            // The committed fibre is consumed by a NEW actual continuing native Word, not
            // merely compared as a saved object or accepted under a fake zero historical J.
            let third = next_candidate(&field, owner, &wave);
            assert_eq!(third.point.configuration.ticks, 3 * ticks);
            assert_eq!(third.variation.reading().words, 3);
            assert_eq!(third.recording.ticks(), 3 * ticks);
        }
        let before = format!("{first:?}");
        let repeated = PreparedReceptionPublication::prepare(
            &mut first,
            None,
            HolonState::at(expected_first.0, theta.commit()),
            None,
            None,
            &chart,
            Some(second.held_contact_variation().unwrap().clone()),
            false,
            true,
        );
        assert!(matches!(repeated, Err(HnnError::Unadmitted { .. })));
        drop(repeated);
        assert_eq!(format!("{first:?}"), before);
    }
}
