//! Backing fetch boundaries do not introduce native Word boundaries. These fixed exact law
//! fixtures test the existing nongenerating recorded reception; no acoustic learning or arbitrary
//! physical repartition equivalence is claimed. The logical Words/publications are identical.

use std::convert::Infallible;
use std::num::NonZeroUsize;
use num_bigint::BigInt;
use num_traits::{Signed, Zero};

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
use holonics::hnn::ratio::{PacketPhaseCursor, target_phases};
use holonics::hnn::reference::{RecordingDeclaration, Reference};
use holonics::hnn::ring::ResonatorMaterial;
use holonics::hnn::wave::input::{ExactChunkSource, InputError, MatchedFreeTermination, MatchedInput, PacketInput};
use holonics::hnn::word::{EndChange, RecordingInputKind};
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
    VariationBudget { ratios: (states * parameters)
            .max((states + parameters) * field.receivers()[0].aperture * 2 * field.alphabet()),
        bits: CAMPAIGN_ONE_BUDGET,
        column_ticks: words * steps * (states + parameters) }
}

/// A declared constant-coefficient physical fixture: recording0 never steps on symbols,
/// source1 has its actual two-class clock, receiving2's period7 admits this five-cell finite
/// intake before joint carry-out. Null element slices make no changed-lift coefficient claim.
fn packet_fixture(constitution_budget: u64) -> (Field, Constitution, Current, RecordingDeclaration) {
    let ring = |period: u64, lock: Vec<u64>| RingDeclaration {
        period, screw: ScrewGenerator::new(RatVec3::from_i64(0, 0, 1), RatVec3::zero()),
        placements: (0..period).map(|node| FieldDeclaration::quarter_turn(node, period)).collect(),
        lock, reflector: (0..period).map(|p| ((period-p)%period) as usize).collect(),
        admittance: integer(2), initial: 0,
    };
    let field = Field::declare(FieldDeclaration {
        rings: vec![ring(2, vec![]), ring(2, vec![0,1]), ring(7, vec![])],
        contacts: vec![0,1].into_iter().map(|from| ContactDeclaration {
            from, to: 2, channel: vec![(0,0)], admittance: integer(2), exponent: integer(0),
        }).collect(), loops: vec![], sources: vec![0,1], offsets: vec![], alphabet: 2,
        step: integer(1), exponent_grain: 1,
        receivers: vec![ReceiverDeclaration { ring: 2, aperture: 2, tolerance: rat(1,16), depth: 2,
            prior: StopPrior::half(), mass: 1, base: BaseMeasure::Even, receiving_prior: 0 }],
        crib: CribDeclaration { window: 16, offset: 1 }, population: 1<<16,
        lattice: Default::default(),
    }.by_lattice_rule()).unwrap();
    let mut theta = Constitution::initial(&field, constitution_budget).unwrap();
    for ring in 0..field.rings().len() {
        let n = field.ring(ring).width();
        theta = theta.with_element(ring, ExactRatMatrix::identity(n).unwrap(),
            ExactRatMatrix::zero(n,n).unwrap(),
            (0..n).map(|_| (vec![integer(0); n], vec![integer(0); n])).collect()).unwrap();
    }
    for contact in 0..field.contacts().len() {
        let identity = ExactRatMatrix::identity(field.contact(contact).width()).unwrap();
        theta = theta.with_channel(contact, identity.clone(), identity.clone(), identity).unwrap();
    }
    let width = field.ring(0).width();
    let identity = ExactRatMatrix::identity(width).unwrap();
    theta = theta.with_ring_resonator(&field, 0, ResonatorMaterial::new(identity.clone(), identity,
        ExactRatMatrix::zero(width,width).unwrap(), None).unwrap()).unwrap();
    // Off-lattice physical input exposes a genuine opening remainder, not a target prior.
    let source = theta.source_port(1).unwrap().scaled(&rat(2,3));
    theta = theta.with_ports(1, None, Some(source), None).unwrap();
    let current = Current::at_rest(&field);
    (field, theta, current, RecordingDeclaration { ring: 0, coordinate: 0, lattice: Some(Lattice::new(32)) })
}

#[test]
fn whole_native_packet_intake_is_independent_of_no_score_and_backing_partitions() {
    let run = |packet_chunk, backing_chunk| {
        let (field, theta, current, recording) = packet_fixture(u64::MAX);
        let reference = Reference::new(4, u64::MAX);
        let resident = reference.mount_with(&field, &current, theta.clone()).unwrap();
        let mut medium = PhysicalReceiver::from_resident(&field, resident).unwrap();
        let receiver = field.receivers()[0].clone();
        let steps = medium.declared_contact_steps(&receiver).unwrap();
        let allowance = contact_budget(&field, &theta, &current, 4);
        let entrance = DrivenEntrance::found(&field, 1, BoundaryIncidence::declared(vec![0,1]).unwrap()).unwrap();
        let packet = entrance.admit(&field, &[vec![1,0,1,1,0]]).unwrap().remove(0);
        assert!(packet.len() > receiver.aperture);
        let empty = packet.part(0..0).unwrap();
        let mut pressure = MatchedInput::new(Samples {
            values: (0..4*steps).map(|tick| rat((tick as i64 % 3)+1,7)).collect(), at: 0, backing_chunk,
        }, "same-actual-pressure".into(), recording, integer(2), field.step().clone(), 0,
            NonZeroUsize::new(4*steps).unwrap()).unwrap();
        for word in 0..2 {
            if word == 0 {
                pressure.receive_recorded_contact_blind(&mut medium, &empty, &receiver, Some(allowance)).unwrap();
            } else {
                pressure.receive_recorded_contact_continuing_blind(&mut medium, &empty, &receiver).unwrap();
            }
        }
        let delivery_frame = medium.current().clone();
        let before_words = medium.resident().held_contact_variation().unwrap().reading().words;
        let before_ticks = medium.resident().recording().unwrap().ticks();
        // All actual information enters despite no score/prediction being requested.
        let mut incoming = PacketInput::new(&packet, "unscored-actual-information".into(), None,
            NonZeroUsize::new(packet_chunk).unwrap()).unwrap();
        while let Some(received) = incoming.ingest_next(&mut medium).unwrap() {
            assert!(!received.span.carry_out);
            assert_eq!(received.span.recording_ticks, before_ticks..before_ticks);
            assert_eq!(received.ingress.variation.as_ref().expect("existing transported response").words, before_words);
            assert_eq!(received.ingress.variation.as_ref().expect("existing transported response").column_ticks,
                medium.resident().held_contact_variation().unwrap().reading().column_ticks);
        }
        assert_eq!(incoming.offset(), packet.len());
        let moment = incoming.moment().unwrap();
        assert_eq!(medium.resident().moment(&moment).unwrap().cells(), packet.len() as u64);
        let intake = (medium.current().clone(), medium.resident().moment(&moment).unwrap().clone(),
            medium.resident().address().clone(), medium.resident().carried().cloned(),
            medium.resident().recording().cloned(), medium.resident().held_contact_variation().unwrap().columns().to_vec());
        // A fresh imposition cannot replace the native source that information intake published.
        assert!(pressure.communicate_recorded_contact_region(&mut medium, &empty, &receiver,
            None, |_| Ok(None)).is_err());
        assert_eq!(pressure.offset(), 2*steps);
        let mut projection = PacketPhaseCursor::open(&field, &packet, &delivery_frame, &receiver).unwrap();
        let later = pressure.communicate_recorded_contact_region_continuing(&mut medium, &empty, &receiver,
            |boundary| {
                let region = projection.next_region(&field, boundary.scope().current(), &receiver)?.unwrap();
                boundary.answer(region, vec![true; receiver.aperture]).map(Some)
            }).unwrap();
        assert_eq!(later.span.samples, 2*steps..3*steps);
        while projection.next_region(&field, medium.current(), &receiver).unwrap().is_some() {}
        assert_eq!(projection.offset(), packet.len(), "NoScore suffix is projected without extra Words");
        assert_eq!(medium.resident().recording().unwrap().ticks(), 3*steps);
        let credit = later.communication.held_comparison.as_ref().unwrap().as_ref().unwrap();
        let result = (intake, medium.current().clone(), medium.constitution().clone(),
            medium.resident().carried().cloned(), medium.resident().recording().cloned(),
            medium.resident().held_contact_variation().unwrap().columns().to_vec(),
            later.communication.boundary.clone(), credit.ratio.clone(), credit.total.clone());
        result
    };
    assert_eq!(run(usize::MAX, usize::MAX), run(1,1),
        "zero-tick source/backing partitions preserve the actual field and later actual return under this declared coefficient scope");
    assert_eq!(run(usize::MAX, usize::MAX), run(2,2));
}

#[test]
fn native_whole_intake_after_material_publication_refusal_still_consumes_every_cell() {
    // Zero explicitly denies ALL new constitution bit publication in this refusal fixture;
    // it is not a corpus resource policy or a useful-learning claim.
    let (field, theta, current, recording) = packet_fixture(0);
    assert!(theta.exact_bits() > 0);
    let reference = Reference::new(4, 0);
    let resident = reference.mount_with(&field, &current, theta.clone()).unwrap();
    let mut medium = PhysicalReceiver::from_resident(&field, resident).unwrap();
    let receiver = field.receivers()[0].clone();
    let steps = medium.declared_contact_steps(&receiver).unwrap();
    let allowance = contact_budget(&field, &theta, &current, 4);
    let entrance = DrivenEntrance::found(&field, 1, BoundaryIncidence::declared(vec![0,1]).unwrap()).unwrap();
    let packet = entrance.admit(&field, &[vec![1,0,1,1,0]]).unwrap().remove(0);
    let empty = packet.part(0..0).unwrap();
    let mut pressure = MatchedInput::new(Samples { values: vec![rat(3,7); 3*steps], at: 0, backing_chunk: 1 },
        "refused-pub-real-pressure".into(), recording, integer(2), field.step().clone(), 0,
        NonZeroUsize::new(3*steps).unwrap()).unwrap();
    pressure.receive_recorded_contact_blind(&mut medium, &empty, &receiver, Some(allowance)).unwrap();
    let mut projection = PacketPhaseCursor::open(&field, &packet, medium.current(), &receiver).unwrap();
    let returned = pressure.communicate_recorded_contact_region_continuing(&mut medium, &empty, &receiver,
        |boundary| boundary.answer(projection.next_region(&field, boundary.scope().current(), &receiver)?.unwrap(),
            vec![true; receiver.aperture]).map(Some)).unwrap();
    assert!(returned.communication.held_comparison.as_ref().unwrap().is_some());
    assert!(matches!(returned.communication.held_publication,
        Err(holonics::hnn::HnnError::ConstitutionBudget { .. })));
    assert_eq!(pressure.offset(), 2*steps, "actual blind pressure is acknowledged despite publication refusal");
    let before = medium.resident().recording().cloned();
    let mut incoming = PacketInput::new(&packet, "actual-info-after-refusal".into(), None,
        NonZeroUsize::new(packet.len()).unwrap()).unwrap();
    while incoming.ingest_next(&mut medium).unwrap().is_some() {}
    assert_eq!(incoming.offset(), packet.len());
    assert_eq!(medium.resident().moment(&incoming.moment().unwrap()).unwrap().cells(), packet.len() as u64);
    assert_eq!(medium.resident().recording().cloned(), before);
}

#[test]
fn native_packet_carry_out_and_foreign_port_leave_explicit_unconsumed_suffix() {
    let (field, theta, current, recording) = packet_fixture(u64::MAX);
    let reference = Reference::new(4, u64::MAX);
    let resident = reference.mount_with(&field, &current, theta.clone()).unwrap();
    let mut medium = PhysicalReceiver::from_resident(&field, resident).unwrap();
    let receiver = field.receivers()[0].clone();
    let steps = medium.declared_contact_steps(&receiver).unwrap();
    let allowance = contact_budget(&field, &theta, &current, 2);
    let entrance = DrivenEntrance::found(&field, 1, BoundaryIncidence::declared(vec![0,1]).unwrap()).unwrap();
    let packet = entrance.admit(&field, &[vec![1;16]]).unwrap().remove(0);
    let empty = packet.part(0..0).unwrap();
    let mut pressure = MatchedInput::new(Samples { values: vec![rat(3,7); steps], at: 0, backing_chunk: 1 },
        "port-guard-pressure".into(), recording, integer(2), field.step().clone(), 0,
        NonZeroUsize::new(steps).unwrap()).unwrap();
    pressure.receive_recorded_contact_blind(&mut medium, &empty, &receiver, Some(allowance)).unwrap();
    let foreign = DrivenEntrance::found(&field, 0, BoundaryIncidence::declared(vec![0,1]).unwrap()).unwrap()
        .admit(&field, &[vec![1]]).unwrap().remove(0);
    let before = (medium.current().clone(), medium.resident().carried().cloned(), medium.resident().recording().cloned());
    let mut refused = PacketInput::new(&foreign, "wrong-recording-port".into(), None, NonZeroUsize::new(1).unwrap()).unwrap();
    assert!(refused.ingest_next(&mut medium).is_err());
    assert_eq!(refused.offset(), 0);
    assert!(refused.moment().is_none());
    assert_eq!(before, (medium.current().clone(), medium.resident().carried().cloned(), medium.resident().recording().cloned()));
    let mut incoming = PacketInput::new(&packet, "carry-out-source".into(), None, NonZeroUsize::new(packet.len()).unwrap()).unwrap();
    let received = incoming.ingest_next(&mut medium).unwrap().unwrap();
    assert!(received.span.carry_out);
    assert_eq!(received.span.cells.len(), 14, "the declared 2 by 7 source/receiver clocks carry out after 14 real occurrences");
    assert_eq!(incoming.offset(), 14);
    assert!(!incoming.complete());
    let before = (medium.current().clone(), medium.resident().carried().cloned(), medium.resident().recording().cloned(),
        medium.resident().moment(&incoming.moment().unwrap()).unwrap().clone());
    assert!(incoming.ingest_next(&mut medium).is_err());
    assert_eq!(incoming.offset(), 14);
    assert_eq!(before, (medium.current().clone(), medium.resident().carried().cloned(), medium.resident().recording().cloned(),
        medium.resident().moment(&incoming.moment().unwrap()).unwrap().clone()));
}

#[test]
fn whole_packet_response_uses_actual_pressure_then_free_words_without_backing_ack() {
    let (field, theta, current, recording) = packet_fixture(u64::MAX);
    let reference = Reference::new(4, u64::MAX);
    let resident = reference.mount_with(&field, &current, theta.clone()).unwrap();
    let mut medium = PhysicalReceiver::from_resident(&field, resident).unwrap();
    let receiver = field.receivers()[0].clone();
    let steps = medium.declared_contact_steps(&receiver).unwrap();
    let allowance = contact_budget(&field, &theta, &current, 4);
    let entrance = DrivenEntrance::found(&field, 1, BoundaryIncidence::declared(vec![0,1]).unwrap()).unwrap();
    let packet = entrance.admit(&field, &[vec![1,0,1,1,0]]).unwrap().remove(0);
    let empty = packet.part(0..0).unwrap();
    let mut pressure = MatchedInput::new(Samples {
        values: (0..2*steps).map(|tick| rat(tick as i64 % 3 + 1,7)).collect(), at: 0, backing_chunk: 1,
    }, "actual-pressure-before-whole-response".into(), recording, integer(2), field.step().clone(), 0,
        NonZeroUsize::new(2*steps).unwrap()).unwrap();
    pressure.receive_recorded_contact_blind(&mut medium, &empty, &receiver, Some(allowance)).unwrap();
    assert!(pressure.has_bound_source(&medium), "the actual present source needs no fake information intake");
    let delivery_frame = medium.current().clone();
    let mut cursor = PacketPhaseCursor::open(&field, &packet, &delivery_frame, &receiver).unwrap();
    let mut phases = Vec::new();
    let (first, second, tail) = {
        let mut answer = |boundary: &holonics::hnn::physical::contact::RecordedRegionBoundary<'_, '_>| {
            let region = cursor.next_region(&field, boundary.scope().current(), &receiver)?.unwrap();
            phases.extend(region.observations().iter().filter_map(|target|
                target.as_ref().map(|target| target.absolute_turn().clone())));
            let mask = region.observations().iter().map(Option::is_some).collect();
            boundary.answer(region, mask).map(Some)
        };
        let first = pressure.communicate_recorded_contact_region_continuing(&mut medium, &empty, &receiver,
            &mut answer).unwrap();
        let second = MatchedFreeTermination::communicate_recorded_contact_region(&mut medium, &empty,
            &receiver, &mut answer).unwrap();
        let tail = MatchedFreeTermination::communicate_recorded_contact_region(&mut medium, &empty,
            &receiver, &mut answer).unwrap();
        (first, second, tail)
    };
    assert_eq!(first.span.samples, steps..2*steps);
    assert!(first.communication.observer_refusal.is_none());
    assert_eq!(cursor.offset(), packet.len());
    assert_eq!(pressure.offset(), 2*steps, "free Words neither fetch PCM nor ACK a backing span");
    assert_eq!(pressure.buffered(), 0);
    assert_eq!(medium.resident().recording().unwrap().ticks(), 4*steps);
    assert_eq!(medium.resident().held_contact_variation().unwrap().reading().words, 4);
    assert_eq!(medium.resident().moments().count(), 0, "no target entered any forward source");
    let all = [&first.communication, &second.communication, &tail.communication];
    let spans: Vec<_> = all.iter().map(|result|
        result.region.as_ref().expect("an actual sealed region answered this Word").occurrences.clone()).collect();
    assert_eq!(spans, vec![0..2, 2..4, 4..5]);
    assert_eq!(tail.communication.region.as_ref().unwrap().observed, vec![true, false]);
    assert_eq!(tail.communication.region.as_ref().unwrap().compared, vec![true, false]);
    for (index, result) in all.iter().enumerate() {
        let input = result.recorded_input.as_ref().unwrap();
        assert_eq!(input.ticks, (index+1)*steps..(index+2)*steps);
        if index > 0 {
            assert_eq!(input.kind, RecordingInputKind::FreeTermination);
            assert!(input.supplied_samples.is_none());
        }
        assert!(result.held_comparison.as_ref().unwrap().is_some());
    }
    assert!(all.iter().skip(1).any(|result|
        result.held_comparison.as_ref().unwrap().as_ref().unwrap().total.iter().any(|x| !x.is_zero())),
        "later free observations return through a nonzero reached contact differential");
    let expected = target_phases(&field, delivery_frame.lift(), receiver.ring, &packet).unwrap();
    let branch = Rat::from_integer(delivery_frame.winding(&field, receiver.ring).unwrap());
    assert_eq!(phases, expected.phases.into_iter().map(|phase| &branch + phase).collect::<Vec<_>>(),
        "three actual response Words use one original delivered phase passage including the sparse tail");
    let mut information = PacketInput::new(&packet, "whole-actual-info-after-response".into(), None,
        NonZeroUsize::new(2).unwrap()).unwrap();
    while information.ingest_next(&mut medium).unwrap().is_some() {}
    assert_eq!(information.offset(), packet.len());
    assert_eq!(medium.resident().recording().unwrap().ticks(), 4*steps, "separate information ingress adds no pressure tick");
}

#[test]
fn completed_free_observer_refusal_and_no_score_cannot_suppress_whole_information_intake() {
    let (field, theta, current, recording) = packet_fixture(u64::MAX);
    let reference = Reference::new(4, u64::MAX);
    let resident = reference.mount_with(&field, &current, theta.clone()).unwrap();
    let mut medium = PhysicalReceiver::from_resident(&field, resident).unwrap();
    let receiver = field.receivers()[0].clone();
    let steps = medium.declared_contact_steps(&receiver).unwrap();
    let mut allowance = contact_budget(&field, &theta, &current, 2);
    let shape = EndChange::rest(&field, &Operands::at_cut(&field, &theta, &current).unwrap());
    let states = shape.storage.iter().flatten().count() + shape.arrivals.iter().flatten().flatten().count()
        + shape.states.iter().flatten().flatten().count() + shape.resonators.iter().flatten().flatten().flatten().count();
    let parameters: usize = (0..field.contacts().len()).map(|a|
        [theta.contact_storage(a), theta.contact_stiffness(a), theta.contact_dissipation(a)]
            .iter().map(|factor| factor.rows()*factor.columns()).sum::<usize>()).sum();
    // This fixture's J matrix is wider than its observer matrix, so ratio extent admits both.
    // Two actual J-only Words consume 2P*ticks. The second Word's observer additionally needs
    // S*ticks, which this explicitly declared J-only work future does not admit.
    allowance.ratios = states*parameters;
    assert!(allowance.ratios >= (states+parameters)*2*field.alphabet()*receiver.aperture);
    allowance.column_ticks = parameters*2*steps;
    let entrance = DrivenEntrance::found(&field, 1, BoundaryIncidence::declared(vec![0,1]).unwrap()).unwrap();
    let packet = entrance.admit(&field, &[vec![1,0,1,1,0]]).unwrap().remove(0);
    let empty = packet.part(0..0).unwrap();
    let mut pressure = MatchedInput::new(Samples { values: vec![rat(3,7); steps], at: 0, backing_chunk: 1 },
        "limited-observer-actual-pressure".into(), recording, integer(2), field.step().clone(), 0,
        NonZeroUsize::new(steps).unwrap()).unwrap();
    pressure.receive_recorded_contact_blind(&mut medium, &empty, &receiver, Some(allowance)).unwrap();
    let first_work = medium.resident().held_contact_variation().unwrap().reading().column_ticks;
    assert_eq!(first_work, parameters*steps);
    assert!(first_work+(parameters+states)*steps > allowance.column_ticks,
        "the extra observer propagation exceeds the declared two-Word J-only work future");
    let result = MatchedFreeTermination::communicate_recorded_contact_region(&mut medium, &empty,
        &receiver, |_| panic!("an unadmitted observer cannot gate the actual counterpart delivery")).unwrap();
    assert!(result.communication.observer_refusal.is_some());
    assert!(result.communication.region.is_none());
    assert_eq!(result.input.kind, RecordingInputKind::FreeTermination);
    assert!(result.input.supplied_samples.is_none());
    assert_eq!(pressure.offset(), steps);
    assert_eq!(medium.resident().recording().unwrap().ticks(), 2*steps);
    let reading = medium.resident().held_contact_variation().unwrap().reading();
    assert_eq!(reading.column_ticks, allowance.column_ticks, "both admitted J-only Words complete");
    let work_clock = (reading.words, reading.column_ticks, reading.next_tick);
    let words = reading.words;
    let mut no_score = PacketPhaseCursor::open(&field, &packet, medium.current(), &receiver).unwrap();
    while no_score.next_region(&field, medium.current(), &receiver).unwrap().is_some() {}
    assert_eq!(no_score.offset(), packet.len());
    assert_eq!(medium.resident().held_contact_variation().unwrap().reading().words, words,
        "NoScore projections make no additional Words");
    let mut information = PacketInput::new(&packet, "actual-info-after-observer-refusal".into(), None,
        NonZeroUsize::new(1).unwrap()).unwrap();
    while information.ingest_next(&mut medium).unwrap().is_some() {}
    assert_eq!(information.offset(), packet.len());
    assert_eq!(medium.resident().moment(&information.moment().unwrap()).unwrap().cells(), packet.len() as u64);
    assert_eq!(medium.resident().recording().unwrap().ticks(), 2*steps);
    assert_eq!(medium.resident().held_contact_variation().unwrap().reading().words, words);
    let reading = medium.resident().held_contact_variation().unwrap().reading();
    assert_eq!((reading.words, reading.column_ticks, reading.next_tick), work_clock,
        "whole zero-tick ingress transports J without changing its actual work/Word clocks");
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
    let second = input.communicate_recorded_contact_continuing(&mut medium, &empty, &receiver, |_| {
        Some(ContactObservation { observed: packet.clone(), compared: vec![false; receiver.aperture] })
    }).unwrap();
    assert!(second.communication.held_comparison.is_err(), "an undeclared comparison partition is refused");
    assert!(matches!(second.communication.held_publication, Ok(None)));
    assert_eq!(second.span.samples, steps..2 * steps);
    assert_eq!(second.span.ticks, steps..2 * steps);
    assert_eq!(input.offset(), 2 * steps, "the refused comparison still published its real blind passage");
    assert_eq!(input.buffered(), 0);
    let third = input.communicate_recorded_contact_continuing(&mut medium, &empty, &receiver, |_| {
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
            let returned = if input.has_bound_source(&medium) {
                input.communicate_recorded_contact_continuing(&mut medium, &empty, &receiver, |_| None)
            } else {
                input.communicate_recorded_contact(&mut medium, &empty, &receiver, begin, |_| None)
            }.unwrap();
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
            let received = if word == 0 {
                input.receive_recorded_contact_blind(&mut medium, &empty, &receiver, Some(budget))
            } else {
                input.receive_recorded_contact_continuing_blind(&mut medium, &empty, &receiver)
            }.unwrap();
            assert!(received.reception.closes());
            assert_eq!(received.span.samples, word * steps..(word + 1) * steps);
        }
        let observed = input.communicate_recorded_contact_continuing(&mut medium, &empty, &receiver,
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

#[test]
fn ended_contact_scope_keeps_real_packet_intake_and_new_prospective_response_independent() {
    let (field, theta, current, recording) = packet_fixture(u64::MAX);
    let reference = Reference::new(4, u64::MAX);
    let resident = reference.mount_with(&field, &current, theta.clone()).unwrap();
    let mut active = PhysicalReceiver::from_resident(&field, resident).unwrap();
    let receiver = field.receivers()[0].clone();
    let steps = active.declared_contact_steps(&receiver).unwrap();
    let mut allowance = contact_budget(&field, &theta, &current, 4);
    let ops = Operands::at_cut(&field, &theta, &current).unwrap();
    let shape = EndChange::rest(&field, &ops);
    let states = shape.storage.iter().flatten().count()
        + shape.arrivals.iter().flatten().flatten().count()
        + shape.states.iter().flatten().flatten().count()
        + shape.resonators.iter().flatten().flatten().flatten().count();
    let parameters: usize = (0..field.contacts().len()).map(|a|
        [theta.contact_storage(a), theta.contact_stiffness(a), theta.contact_dissipation(a)]
            .iter().map(|m| m.rows()*m.columns()).sum::<usize>()).sum();
    allowance.ratios = allowance.ratios.max(6*parameters*states+states+parameters+1)
        .max(receiver.aperture*2*field.alphabet()*(2*parameters+states));
    // This law fixture tests transport, not content/bit capacity. The native process has its
    // separately projected heap ceiling; no finite all-future bit bound is asserted here.
    allowance.bits = u64::MAX;
    let entrance = DrivenEntrance::found(&field, 1, BoundaryIncidence::declared(vec![0,1]).unwrap()).unwrap();
    let packet = entrance.admit(&field, &[vec![1,0,1,1,0]]).unwrap().remove(0);
    let empty = packet.part(0..0).unwrap();
    let wave = holonics::hnn::wave::MatchedWave::new(integer(2), field.step().clone(),
        (0..steps).map(|tick| rat((tick as i64 % 3)+1,7)).collect()).unwrap();
    active.receive_recorded_contact_blind(&empty, &receiver, &wave, 0,
        Some(recording), Some(allowance)).unwrap();
    active.declare_finite_contact_error_box(rat(1,65536),
        Rat::from_integer(BigInt::from(1)<<32)).unwrap();
    assert!(active.resident().held_contact_variation().unwrap().column_radii()
        .iter().flatten().any(|e| e.is_positive()));
    let mut absent = PhysicalReceiver::from_resident(&field, active.resident().fork().unwrap()).unwrap();
    let ended = absent.end_held_contact_variation().unwrap();
    assert_eq!(ended.words, 1);
    let point = absent.resident().carried().unwrap().clone();
    let port = absent.resident().recording().unwrap().clone();
    let material = absent.constitution().clone();
    let frame = absent.current().clone();
    let address = absent.resident().address().clone();
    let mut denied = allowance;
    denied.ratios = 0;
    assert!(absent.begin_recorded_contact_translation_scope(denied).is_err());
    assert_eq!(absent.resident().carried(), Some(&point));
    assert_eq!(absent.resident().recording(), Some(&port));
    assert_eq!(absent.constitution(), &material);
    assert_eq!(absent.current(), &frame);
    assert_eq!(absent.resident().address(), &address);
    assert!(absent.resident().held_contact_variation().is_none());
    // PresentArc: a new zero-tick prospective origin does not impose a replacement source.
    let opened = absent.begin_recorded_contact_translation_scope(allowance).unwrap();
    assert_eq!(opened.words, 0);
    assert_eq!(opened.column_ticks, 0);
    assert_eq!(opened.next_tick, port.ticks());
    assert_eq!(absent.resident().carried(), Some(&point));
    assert_eq!(absent.resident().recording(), Some(&port));
    assert!(absent.begin_recorded_contact_translation_scope(allowance).is_err(),
        "even a zero response cannot be silently replaced");
    absent.end_held_contact_variation().unwrap();
    // These identical actual packets enter with either a present differential or none.
    // None reports unavailable response, never a manufactured zero historical gradient.
    let mut active_input = PacketInput::new(&packet, "observed-with-response".into(), None,
        NonZeroUsize::new(1).unwrap()).unwrap();
    let mut absent_input = PacketInput::new(&packet, "unscored-with-ended-response".into(), None,
        NonZeroUsize::new(1).unwrap()).unwrap();
    loop {
        let a = active_input.ingest_next(&mut active).unwrap();
        let b = absent_input.ingest_next(&mut absent).unwrap();
        match (a,b) {
            (None,None) => break,
            (Some(a),Some(b)) => {
                assert!(a.ingress.variation.is_some());
                assert!(active.resident().held_contact_variation().unwrap().column_radii()
                    .iter().flatten().any(|e| e.is_positive()), "source projection does not silently forget surviving uncertainty");
                assert!(b.ingress.variation.is_none());
                assert_eq!(a.span.cells, b.span.cells);
                assert_eq!(a.span.before, b.span.before);
                assert_eq!(a.span.after, b.span.after);
                assert_eq!(a.span.recording_ticks, b.span.recording_ticks);
                assert_eq!(a.ingress.opening.canonical, b.ingress.opening.canonical);
                assert_eq!(active.resident().address(), absent.resident().address());
                assert_eq!(active.resident().moment(&a.ingress.moment), absent.resident().moment(&b.ingress.moment));
            }
            _ => panic!("the derivative future cannot gate actual source intake"),
        }
    }
    assert_eq!(absent_input.offset(), packet.len());
    assert_eq!(active.current(), absent.current());
    assert_eq!(active.resident().carried(), absent.resident().carried());
    assert_eq!(active.resident().recording(), absent.resident().recording());
    assert_eq!(active.constitution(), absent.constitution());
    active.end_held_contact_variation().unwrap();
    // EnteredId: both origins use the actual updated source and canonical medium.
    let active_begin = active.begin_recorded_contact_translation_scope(allowance).unwrap();
    let absent_begin = absent.begin_recorded_contact_translation_scope(allowance).unwrap();
    assert_eq!(active_begin, absent_begin);
    assert_eq!(active_begin.next_tick, port.ticks());
    let a = active.receive_recorded_contact_continuing_blind(&empty, &receiver, &wave, 0).unwrap();
    let b = absent.receive_recorded_contact_continuing_blind(&empty, &receiver, &wave, 0).unwrap();
    assert_eq!(a.carry, b.carry);
    assert_eq!(a.recording, b.recording);
    assert_eq!(active.resident().held_contact_variation().unwrap().columns(),
        absent.resident().held_contact_variation().unwrap().columns());
    assert!(active.resident().held_contact_variation().unwrap().columns().iter()
        .flat_map(|c| c.states.iter().flatten().flatten()).any(|x| !x.is_zero()),
        "the new scoped response is actually driven by later native pressure");
}
