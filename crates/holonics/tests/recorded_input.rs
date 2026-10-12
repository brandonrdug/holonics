//! Backing fetch boundaries do not introduce native Word boundaries. These fixed exact law
//! fixtures test the existing nongenerating recorded reception; no acoustic learning or arbitrary
//! physical repartition equivalence is claimed. The logical Words/publications are identical.

use std::convert::Infallible;
use std::num::NonZeroUsize;
use num_bigint::BigInt;

use holonics::compression::landmark::context::{BaseMeasure, StopPrior};
use holonics::geometry::{RatVec3, screw::ScrewGenerator};
use holonics::hnn::constitution::{CAMPAIGN_ONE_BUDGET, ContinuingState, Lattice};
use holonics::hnn::encoding::{BoundaryIncidence, DrivenEntrance};
use holonics::hnn::field::{ConstitutionRead, ContactDeclaration, CribDeclaration, ReceiverDeclaration};
use holonics::hnn::physical::PhysicalReceiver;
use holonics::hnn::physical::contact::ContactObservation;
use holonics::hnn::port::{ExecutionPort, Handle};
use holonics::hnn::propagation::Operands;
use holonics::hnn::receiving::ReceivingPhases;
use holonics::hnn::ratio::target_phases;
use holonics::hnn::reference::{RecordingDeclaration, Reference};
use holonics::hnn::ring::ResonatorMaterial;
use holonics::hnn::wave::input::{ExactChunkSource, InputError, MatchedInput};
use holonics::hnn::word::EndChange;
use holonics::hnn::word::variation::VariationBudget;
use holonics::hnn::{Constitution, Current, Field, FieldDeclaration, RingDeclaration};
use holonics::ratio::linear::ExactRatMatrix;
use holonics::ratio::{Rat, integer, rat};

struct Samples {
    values: Vec<Rat>,
    at: usize,
    backing_chunk: usize,
}

impl ExactChunkSource for Samples {
    type Error = Infallible;

    fn read_chunk(&mut self, maximum: NonZeroUsize) -> Result<Vec<Rat>, Self::Error> {
        let end = (self.at + maximum.get().min(self.backing_chunk)).min(self.values.len());
        let out = self.values[self.at..end].to_vec();
        self.at = end;
        Ok(out)
    }
}

fn fixture() -> (Field, Constitution, Current, RecordingDeclaration) {
    let ring = |period: u64, lock: Vec<u64>| RingDeclaration {
        period,
        screw: ScrewGenerator::new(RatVec3::from_i64(0, 0, 1), RatVec3::zero()),
        placements: (0..period).map(|node| FieldDeclaration::quarter_turn(node, period)).collect(),
        lock,
        reflector: (0..period).map(|p| ((period - p) % period) as usize).collect(),
        admittance: integer(2), initial: 0,
    };
    // A fixed three-ring admission fixture, explicitly on the zero-exponent contact
    // specialization. This test does not witness phase-dependent gates or paired machinery.
    let field = Field::declare(FieldDeclaration {
        rings: vec![ring(2, vec![0]), ring(2, vec![0]), ring(3, vec![1, 2])],
        contacts: vec![1, 2].into_iter().map(|source| ContactDeclaration {
            from: 0, to: source, channel: vec![(0, 0), (1, 1)],
            admittance: integer(2), exponent: integer(0),
        }).collect(),
        loops: Vec::new(), sources: vec![1, 2], offsets: Vec::new(), alphabet: 3,
        step: integer(1), exponent_grain: 1,
        receivers: vec![ReceiverDeclaration {
            ring: 0, aperture: 3, tolerance: rat(1, 16), depth: 2,
            prior: StopPrior::half(), mass: 1, base: BaseMeasure::Even, receiving_prior: 0,
        }],
        crib: CribDeclaration { window: 16, offset: 1 }, population: 1 << 16,
        lattice: Default::default(),
    }.by_lattice_rule()).unwrap();
    let width = field.ring(1).width();
    let identity = ExactRatMatrix::identity(width).unwrap();
    let material = ResonatorMaterial::new(
        identity.clone(), identity.scaled(&integer(2)),
        ExactRatMatrix::zero(width, width).unwrap(), None,
    ).unwrap();
    let theta = Constitution::initial(&field, u64::MAX).unwrap()
        .with_ring_resonator(&field, 1, material).unwrap();
    let current = Current::at_rest(&field);
    let recording = RecordingDeclaration { ring: 1, coordinate: 0, lattice: Some(Lattice::new(32)) };
    (field, theta, current, recording)
}

fn run(backing_chunk: usize, cold_at: Option<usize>) -> (String, Vec<Vec<Vec<Rat>>>) {
    let (field, theta, current, recording) = fixture();
    let reference = Reference::new(4, u64::MAX);
    let mut resident = reference.mount_with(&field, &current, theta.clone()).unwrap();
    let phases = ReceivingPhases::declare(&field, &theta, &current, &field.receivers()[0]).unwrap();
    let count = phases.junction_steps() - 1;
    assert!(count > 1, "fetch boundaries must occur within a logical Word");
    let values: Vec<Rat> = (0..4 * count).map(|n| rat(n as i64 - 3, 16)).collect();
    let operands = Operands::at_cut(&field, &theta, &current).unwrap();
    let port = operands.resonators()[recording.ring].as_ref().unwrap();
    let mut input = MatchedInput::new(
        Samples { values: values.clone(), at: 0, backing_chunk }, "fixture-pressure".into(),
        recording, port.admittance().clone(), port.hop().clone(), 0,
        NonZeroUsize::new(values.len()).unwrap(),
    ).unwrap();
    let entrance = DrivenEntrance::found(
        &field, 2, BoundaryIncidence::declared(vec![1, 2]).unwrap(),
    ).unwrap();
    let packet = entrance.admit(&field, &[vec![0, 1, 0]]).unwrap().remove(0);
    let (mut moment, _) = reference.ingest(&mut resident, None, &packet).unwrap();
    let mut readings = Vec::new();
    for word in 0..4 {
        let received = input.refine_recorded_with(&reference, &mut resident, &phases, &moment).unwrap();
        assert_eq!(received.span.samples, word * count..(word + 1) * count);
        assert_eq!(received.span.ticks, word * count..(word + 1) * count);
        assert_eq!(input.offset(), (word + 1) * count);
        assert_eq!(input.buffered(), 0);
        readings.push(received.returned.forward.present().unwrap().logits.clone());
        // Same real publication schedule on every backing realization: compare/deposit on
        // the first Word, discard on the others. No fetch boundary creates either event.
        if word == 0 {
            let (staged, _) = reference.compare(&mut resident, received.pending, &packet).unwrap();
            reference.deposit(&mut resident, staged).unwrap();
        } else {
            reference.discard(&mut resident, Handle::Pending(received.pending)).unwrap();
        }
        if cold_at == Some(word + 1) {
            // This is the existing ordinary nongenerating Word scope. No additional admitted
            // carried material-sensitivity future is silently removed to permit this save.
            let state = resident.continuing_state(2).unwrap();
            let state = ContinuingState::from_text(&state.to_text()).unwrap();
            resident = reference.mount_continued(&field, &current, theta.clone(), &state).unwrap();
            moment = resident.moments().next().expect("cold mount reissues the actual strand");
            let offset = input.offset();
            input = MatchedInput::new(
                Samples { values: values.clone(), at: offset, backing_chunk }, "fixture-pressure".into(),
                recording, port.admittance().clone(), port.hop().clone(), offset,
                NonZeroUsize::new(values.len()).unwrap(),
            ).unwrap();
        }
    }
    (resident.continuing_state(2).unwrap().to_text(), readings)
}

#[test]
fn backing_chunks_preserve_words_publications_and_complete_nongenerating_state() {
    let whole = run(usize::MAX, None);
    assert_eq!(run(1, None), whole);
    assert_eq!(run(2, None), whole);
    assert_eq!(run(1, Some(2)), whole);
}

#[test]
fn exhaustion_and_a_port_refusal_do_not_acknowledge_source_input() {
    let (field, theta, current, recording) = fixture();
    let reference = Reference::new(4, u64::MAX);
    let mut resident = reference.mount_with(&field, &current, theta.clone()).unwrap();
    let phases = resident.admitted()[0].clone();
    let count = phases.junction_steps() - 1;
    let operands = Operands::at_cut(&field, &theta, &current).unwrap();
    let port = operands.resonators()[recording.ring].as_ref().unwrap();
    let source = Samples { values: vec![integer(1); count - 1], at: 0, backing_chunk: 1 };
    let mut short = MatchedInput::new(
        source, "short".into(), recording, port.admittance().clone(), port.hop().clone(), 0,
        NonZeroUsize::new(1).unwrap(),
    ).unwrap();
    let before = resident.continuing_state(2).unwrap();
    assert!(matches!(short.refine_recorded(&reference, &mut resident, &phases),
        Err(InputError::Exhausted { required, available }) if required == count && available == count - 1));
    assert_eq!(short.offset(), 0);
    assert_eq!(short.buffered(), count - 1);
    assert_eq!(resident.continuing_state(2).unwrap(), before);
    assert!(short.refine_recorded(&reference, &mut resident, &phases).is_err());
    assert_eq!(short.offset(), 0);

    let source = Samples { values: vec![integer(1); count], at: 0, backing_chunk: count };
    let mut valid = MatchedInput::new(
        source, "valid".into(), recording, port.admittance().clone(), port.hop().clone(), 0,
        NonZeroUsize::new(count).unwrap(),
    ).unwrap();
    let received = valid.refine_recorded(&reference, &mut resident, &phases).unwrap();
    reference.discard(&mut resident, Handle::Pending(received.pending)).unwrap();
    let before = resident.continuing_state(2).unwrap();
    let mut wrong = MatchedInput::new(
        Samples { values: vec![integer(1); count], at: 0, backing_chunk: count }, "other".into(),
        RecordingDeclaration { coordinate: 1, ..recording },
        port.admittance().clone(), port.hop().clone(), 0, NonZeroUsize::new(count).unwrap(),
    ).unwrap();
    assert!(matches!(wrong.refine_recorded(&reference, &mut resident, &phases), Err(InputError::Interface { .. })));
    assert_eq!(wrong.offset(), 0);
    assert_eq!(wrong.buffered(), 0, "mismatched continuation refuses before fetching");
    assert_eq!(resident.continuing_state(2).unwrap(), before);
}

#[test]
fn a_native_refusal_keeps_the_same_complete_pressure_section_retryable() {
    let (field, theta, current, recording) = fixture();
    let reference = Reference::new(4, u64::MAX);
    let mut resident = reference.mount_with(&field, &current, theta.clone()).unwrap();
    let mut foreign = reference.mount_with(&field, &current, theta.clone()).unwrap();
    let entrance = DrivenEntrance::found(
        &field, 2, BoundaryIncidence::declared(vec![1, 2]).unwrap(),
    ).unwrap();
    let packet = entrance.admit(&field, &[vec![0]]).unwrap().remove(0);
    let (foreign_moment, _) = reference.ingest(&mut foreign, None, &packet).unwrap();
    let phases = resident.admitted()[0].clone();
    let count = phases.junction_steps() - 1;
    let operands = Operands::at_cut(&field, &theta, &current).unwrap();
    let port = operands.resonators()[recording.ring].as_ref().unwrap();
    let mut input = MatchedInput::new(
        Samples { values: vec![integer(1); count], at: 0, backing_chunk: 1 },
        "retry".into(), recording, port.admittance().clone(), port.hop().clone(), 0,
        NonZeroUsize::new(count).unwrap(),
    ).unwrap();
    let before = resident.continuing_state(2).unwrap();
    assert!(matches!(input.refine_recorded_with(&reference, &mut resident, &phases, &foreign_moment),
        Err(InputError::Native(_))));
    assert_eq!(input.offset(), 0);
    assert_eq!(input.buffered(), count);
    assert_eq!(resident.continuing_state(2).unwrap(), before);
    let received = input.refine_recorded(&reference, &mut resident, &phases).unwrap();
    assert_eq!(received.span.samples, 0..count);
    assert_eq!(input.offset(), count);
    assert_eq!(input.buffered(), 0);
    reference.discard(&mut resident, Handle::Pending(received.pending)).unwrap();
}

/// Exact shape/count admission for the finite fixture's prospective domain. The library's
/// campaign bit allowance is used only for this law test, not as a corpus resource forecast.
fn contact_budget(field: &Field, theta: &Constitution, current: &Current, words: usize) -> VariationBudget {
    let operands = Operands::at_cut(field, theta, current).unwrap();
    let end = EndChange::rest(field, &operands);
    let states = end.storage.iter().flatten().count()
        + end.arrivals.iter().flatten().flatten().count()
        + end.states.iter().flatten().flatten().count()
        + end.resonators.iter().flatten().flatten().flatten().count();
    let parameters: usize = (0..field.contacts().len()).map(|contact| {
        [theta.contact_storage(contact), theta.contact_stiffness(contact), theta.contact_dissipation(contact)]
            .iter().map(|factor| factor.rows() * factor.columns()).sum::<usize>()
    }).sum();
    let steps = ReceivingPhases::declare(field, theta, current, &field.receivers()[0]).unwrap().junction_steps();
    VariationBudget { ratios: states * parameters, bits: CAMPAIGN_ONE_BUDGET,
        column_ticks: words * steps * (states + parameters) }
}

#[test]
fn full_tick_contact_admission_is_retryable_but_comparison_refusal_advances_the_published_span() {
    let (field, theta, current, recording) = fixture();
    let reference = Reference::new(4, u64::MAX);
    let resident = reference.mount_with(&field, &current, theta.clone()).unwrap();
    let mut medium = PhysicalReceiver::from_resident(&field, resident).unwrap();
    let receiver = field.receivers()[0].clone();
    let steps = ReceivingPhases::declare(&field, &theta, &current, &receiver).unwrap().junction_steps();
    let entrance = DrivenEntrance::found(&field, 2, BoundaryIncidence::declared(vec![1, 2]).unwrap()).unwrap();
    let packet = entrance.admit(&field, &[vec![0, 1, 0]]).unwrap().remove(0);
    let empty = packet.part(0..0).unwrap();
    let port = Operands::at_cut(&field, &theta, &current).unwrap().resonators()[recording.ring].clone().unwrap();
    let mut input = MatchedInput::new(
        Samples { values: vec![rat(1, 7); 3 * steps], at: 0, backing_chunk: 1 },
        "full-tick".into(), recording, port.admittance().clone(), port.hop().clone(), 0,
        NonZeroUsize::new(steps).unwrap(),
    ).unwrap();
    assert!(matches!(input.communicate_recorded_contact(&mut medium, &empty, &receiver,
        Some(VariationBudget { ratios: 0, bits: 0, column_ticks: 0 }), |_| None), Err(InputError::Native(_))));
    assert_eq!(input.offset(), 0);
    assert_eq!(input.buffered(), steps);
    assert!(medium.resident().recording().is_none());
    let budget = contact_budget(&field, &theta, &current, 3);
    let first = input.communicate_recorded_contact(&mut medium, &empty, &receiver, Some(budget), |_| None).unwrap();
    assert!(first.communication.closes());
    assert_eq!(first.span.samples, 0..steps);
    assert_eq!(first.span.ticks, 0..steps, "the final hop is consumed, unlike phased forward_recorded");
    let second = input.communicate_recorded_contact(&mut medium, &empty, &receiver, None, |_| {
        Some(ContactObservation { observed: packet.clone(), compared: vec![false; receiver.aperture] })
    }).unwrap();
    assert!(second.communication.held_comparison.is_err(), "an undeclared comparison partition is refused");
    assert!(matches!(second.communication.held_publication, Ok(None)));
    assert_eq!(second.span.samples, steps..2 * steps);
    assert_eq!(second.span.ticks, steps..2 * steps);
    assert_eq!(input.offset(), 2 * steps, "the refused comparison still published its real blind passage");
    assert_eq!(input.buffered(), 0);
    let third = input.communicate_recorded_contact(&mut medium, &empty, &receiver, None, |_| {
        Some(ContactObservation { observed: packet, compared: vec![true; receiver.aperture] })
    }).unwrap();
    let publication = third.communication.held_publication.as_ref().unwrap().as_ref()
        .expect("the actual same-comparison receiving bootstrap publishes");
    assert!(publication.receiving.as_ref().is_some_and(|movement| movement.moved()),
        "the zero-R founding must move its receiving map from the actual pressure/comparison, without an authored prior");
    assert_eq!(third.span.samples, 2 * steps..3 * steps);
    assert_eq!(input.offset(), 3 * steps);
}

#[test]
fn full_tick_backing_chunks_and_an_explicitly_ended_future_remount_match() {
    let run = |backing_chunk, cold| {
        let (field, theta, current, recording) = fixture();
        let reference = Reference::new(4, u64::MAX);
        let resident = reference.mount_with(&field, &current, theta.clone()).unwrap();
        let mut medium = PhysicalReceiver::from_resident(&field, resident).unwrap();
        let receiver = field.receivers()[0].clone();
        let phases = ReceivingPhases::declare(&field, &theta, &current, &receiver).unwrap();
        let steps = phases.junction_steps();
        let budget = contact_budget(&field, &theta, &current, 2);
        let entrance = DrivenEntrance::found(&field, 2, BoundaryIncidence::declared(vec![1, 2]).unwrap()).unwrap();
        let packet = entrance.admit(&field, &[vec![0, 1, 0]]).unwrap().remove(0);
        let empty = packet.part(0..0).unwrap();
        let port = Operands::at_cut(&field, &theta, &current).unwrap().resonators()[recording.ring].clone().unwrap();
        let values: Vec<Rat> = (0..4 * steps).map(|n| rat(n as i64 - 3, 16)).collect();
        let source = |at| Samples { values: values.clone(), at, backing_chunk };
        let mut input = MatchedInput::new(source(0), "same-full-passage".into(), recording,
            port.admittance().clone(), port.hop().clone(), 0, NonZeroUsize::new(values.len()).unwrap()).unwrap();
        let mut boundaries = Vec::new();
        for word in 0..4 {
            let begin = (word == 0 || word == 2).then_some(budget);
            let returned = input.communicate_recorded_contact(&mut medium, &empty, &receiver, begin, |_| None).unwrap();
            assert!(returned.communication.closes());
            assert_eq!(returned.span.samples, word * steps..(word + 1) * steps);
            boundaries.push(returned.communication.boundary);
            if word == 1 {
                assert!(medium.resident().continuing_state(2).is_err(), "active material columns cannot be omitted");
                let mut live = medium.into_resident();
                let forgotten = live.forget_receiving_response().unwrap();
                assert!(forgotten.variation.is_some(), "both controls explicitly end the same earlier differential future");
                let next = if cold {
                    let state = ContinuingState::from_text(&live.continuing_state(2).unwrap().to_text()).unwrap();
                    reference.mount_continued(&field, &current, theta.clone(), &state).unwrap()
                } else { live };
                medium = PhysicalReceiver::from_resident(&field, next).unwrap();
                let offset = input.offset();
                input = MatchedInput::new(source(offset), "same-full-passage".into(), recording,
                    port.admittance().clone(), port.hop().clone(), offset, NonZeroUsize::new(values.len()).unwrap()).unwrap();
            }
        }
        let reading = medium.resident().held_contact_variation().unwrap().reading().clone();
        let columns = medium.resident().held_contact_variation().unwrap().columns().to_vec();
        let mut resident = medium.into_resident();
        resident.forget_receiving_response().unwrap();
        (resident.continuing_state(2).unwrap().to_text(), boundaries, reading, columns)
    };
    let whole = run(usize::MAX, false);
    assert_eq!(run(1, false), whole);
    assert_eq!(run(1, true), whole);
}

/// The actual prefix restriction keeps the encoded source's original chart and target-clock
/// frame. This tests the semantic join used by the corpus callback, not its TSV parsing. It
/// certifies only this explicitly partial comparison, not the influence of the omitted suffix
/// on another admitted future or a non-prefix slice whose omitted clock must be transported.
#[test]
fn packet_prefix_preserves_its_original_source_frame_and_unobserved_suffix_fibre() {
    let (field, _, _, _) = fixture();
    let entrance = DrivenEntrance::found(&field, 2, BoundaryIncidence::declared(vec![1, 2]).unwrap()).unwrap();
    let packet = entrance.admit(&field, &[vec![0, 1, 0, 1, 1, 0]]).unwrap().remove(0);
    let changed_suffix = entrance.admit(&field, &[vec![0, 1, 0, 0, 0, 1]]).unwrap().remove(0);
    let aperture = field.receivers()[0].aperture;
    let prefix = packet.part(0..aperture).unwrap();
    assert_eq!(prefix, changed_suffix.part(0..aperture).unwrap(),
        "the declared comparison leaves the suffix label choices unresolved");
    assert_eq!(prefix.part(0..0).unwrap(), packet.part(0..0).unwrap(),
        "prefix restriction retains the producing chart and source incidence");
    assert_eq!(prefix.decoder(), packet.decoder());
    assert_eq!(prefix.fibre(), packet.fibre());
    let anchor = Current::at(&field, vec![BigInt::from(7), BigInt::from(11), BigInt::from(13)]).unwrap();
    for ring in [field.receivers()[0].ring, 2] {
        let whole = target_phases(&field, anchor.lift(), ring, &packet).unwrap();
        let restricted = target_phases(&field, anchor.lift(), ring, &prefix).unwrap();
        assert_eq!(restricted.branch, whole.branch);
        assert_eq!(restricted.phases, whole.phases[..aperture],
            "the actual source/receiver phases are the original prefix's, not a rephased slice");
    }
    assert!(packet.part(0..packet.len() + 1).is_err(), "a short packet cannot be padded by restriction");
}

#[test]
fn blind_backing_chunks_preserve_the_actual_later_observed_response() {
    let run = |backing_chunk| {
        let (field, theta, current, recording) = fixture();
        let reference = Reference::new(4, u64::MAX);
        let resident = reference.mount_with(&field, &current, theta.clone()).unwrap();
        let mut medium = PhysicalReceiver::from_resident(&field, resident).unwrap();
        let receiver = field.receivers()[0].clone();
        let steps = medium.declared_contact_steps(&receiver).unwrap();
        let budget = contact_budget(&field, &theta, &current, 3);
        let entrance = DrivenEntrance::found(&field, 2, BoundaryIncidence::declared(vec![1, 2]).unwrap()).unwrap();
        let packet = entrance.admit(&field, &[vec![0, 1, 0]]).unwrap().remove(0);
        let empty = packet.part(0..0).unwrap();
        let port = Operands::at_cut(&field, &theta, &current).unwrap().resonators()[recording.ring].clone().unwrap();
        let values = (0..3 * steps).map(|at| rat(at as i64 + 1, 17)).collect();
        let mut input = MatchedInput::new(Samples { values, at: 0, backing_chunk },
            "blind-then-observed".into(), recording, port.admittance().clone(), port.hop().clone(), 0,
            NonZeroUsize::new(3 * steps).unwrap()).unwrap();
        for word in 0..2 {
            let received = input.receive_recorded_contact_blind(&mut medium, &empty, &receiver,
                (word == 0).then_some(budget)).unwrap();
            assert!(received.reception.closes());
            assert_eq!(received.span.samples, word * steps..(word + 1) * steps);
        }
        let observed = input.communicate_recorded_contact(&mut medium, &empty, &receiver, None,
            |_| Some(ContactObservation { observed: packet, compared: vec![true; receiver.aperture] })).unwrap();
        assert_eq!(input.offset(), 3 * steps);
        let publication = observed.communication.held_publication.as_ref().unwrap().as_ref().unwrap();
        let receiving = publication.receiving.as_ref().expect("actual zero-map bootstrap");
        assert!(receiving.moved());
        let difference = receiving.difference.clone();
        (medium.constitution().clone(), medium.resident().carried().cloned(),
            medium.resident().recording().cloned(),
            medium.resident().held_contact_variation().unwrap().columns().to_vec(),
            observed.communication.boundary, difference)
    };
    assert_eq!(run(1), run(usize::MAX), "backing reads create no additional physical sections or observation events");
}
