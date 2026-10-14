//! Ordinary oriented pair sources, their own native Word, and actual returned sections.
//! Fixture ports are declared probes, not learned semantics or joint generation certificates.

use holonics::compression::landmark::context::{BaseMeasure, StopPrior};
use holonics::geometry::{RatVec3, screw::ScrewGenerator};
use holonics::hnn::constitution::{ContinuingState, FactorGradient};
use holonics::hnn::encoding::{BoundaryIncidence, DrivenEntrance};
use holonics::hnn::field::{
    ConstitutionRead, ContactDeclaration, CribDeclaration, ReceiverDeclaration,
};
use holonics::hnn::moment::{DyadRefusal, PairPort};
use holonics::hnn::port::{ExecutionPort, Handle, MomentId};
use holonics::hnn::receiving::ReceivingPhases;
use holonics::hnn::reference::{Reference, Resident, SourceRelation};
use holonics::hnn::{
    Constitution, Current, Encoded, Field, FieldDeclaration, HnnError, RingDeclaration,
};
use holonics::ratio::linear::ExactRatMatrix;
use holonics::ratio::{integer, rat};
use num_traits::Zero;

fn fixture() -> (Field, Constitution, DrivenEntrance, ReceivingPhases) {
    let ring = |lock| RingDeclaration {
        period: 2,
        screw: ScrewGenerator::new(RatVec3::from_i64(0, 0, 1), RatVec3::zero()),
        placements: (0..2)
            .map(|node| FieldDeclaration::quarter_turn(node, 2))
            .collect(),
        lock,
        reflector: vec![0, 1],
        admittance: integer(2),
        initial: 0,
    };
    let field = Field::declare(
        FieldDeclaration {
            rings: vec![ring(vec![0, 1]), ring(vec![])],
            contacts: vec![ContactDeclaration {
                from: 0,
                to: 1,
                channel: vec![(0, 0), (1, 1)],
                admittance: integer(2),
                exponent: integer(0),
            }],
            loops: vec![],
            sources: vec![0],
            offsets: vec![1],
            alphabet: 2,
            step: integer(1),
            exponent_grain: 1,
            receivers: vec![ReceiverDeclaration {
                ring: 1,
                aperture: 4,
                tolerance: rat(1, 16),
                depth: 2,
                prior: StopPrior::half(),
                mass: 1,
                base: BaseMeasure::Even,
                receiving_prior: 0,
            }],
            crib: CribDeclaration {
                window: 16,
                offset: 1,
            },
            population: 1 << 16,
            lattice: Default::default(),
        }
        .by_lattice_rule(),
    )
    .unwrap();
    let width = field.ring(0).width();
    let mut outputs = vec![vec![integer(0); width]; width];
    let mut current = vec![vec![integer(0); 2]; width];
    let mut earlier = current.clone();
    // Select the actual oriented feature (current 0, earlier 1), keeping all native factor ranks.
    outputs[0][0] = integer(1);
    current[0][0] = integer(1);
    earlier[0][1] = integer(1);
    // The native founding receiving map is zero. Declare a coordinate probe so this test's
    // first actual comparison can reach the source, rather than only teaching R itself.
    let mut receiving = vec![vec![integer(0); width]; 4];
    receiving[0][0] = integer(1);
    receiving[1][0] = integer(-1);
    let theta = Constitution::initial(&field, 1 << 40)
        .unwrap()
        .with_ports(0, None, Some(ExactRatMatrix::zero(width, 2).unwrap()), None)
        .unwrap()
        .with_pair(0, 1, PairPort::new(outputs, current, earlier).unwrap())
        .unwrap()
        .with_ports(1, None, None, Some(ExactRatMatrix::new(receiving).unwrap()))
        .unwrap();
    let entrance =
        DrivenEntrance::found(&field, 0, BoundaryIncidence::declared(vec![0, 1]).unwrap()).unwrap();
    let phases = ReceivingPhases::declare(
        &field,
        &theta,
        &Current::at_rest(&field),
        &field.receivers()[0],
    )
    .unwrap();
    (field, theta, entrance, phases)
}

fn packet(field: &Field, entrance: &DrivenEntrance, labels: &[usize]) -> Encoded {
    entrance.admit(field, &[labels.to_vec()]).unwrap().remove(0)
}

fn ingest_all(reference: &Reference, resident: &mut Resident, input: &Encoded) -> MomentId {
    let mut moment = None;
    let mut entered = 0;
    while entered < input.len() {
        let (id, arrival) = reference
            .ingest(
                resident,
                moment.as_ref(),
                &input.part(entered..input.len()).unwrap(),
            )
            .unwrap();
        moment = Some(id);
        entered += arrival.forward.cells as usize;
        if arrival.forward.carry_out {
            let family = resident.admitted().to_vec();
            reference.close_aeon(resident, &family).unwrap();
        }
    }
    moment.unwrap()
}

fn opened(
    reference: &Reference,
    field: &Field,
    theta: &Constitution,
    entrance: &DrivenEntrance,
    phases: &ReceivingPhases,
    labels: &[usize],
) -> (Resident, MomentId, SourceRelation) {
    let mut resident = reference
        .mount_with(field, &Current::at_rest(field), theta.clone())
        .unwrap();
    let moment = ingest_all(reference, &mut resident, &packet(field, entrance, labels));
    let (relation, _) = reference
        .prepare_source_relation(&mut resident, moment, phases)
        .unwrap();
    (resident, moment, relation)
}

fn return_all(
    reference: &Reference,
    resident: &mut Resident,
    relation: &SourceRelation,
    actual: &Encoded,
) {
    loop {
        let acknowledgement = reference
            .return_source_relation(resident, relation, actual)
            .unwrap();
        assert!(acknowledgement.refusal.is_none());
        if acknowledgement
            .arrival
            .as_ref()
            .is_some_and(|arrival| arrival.forward.carry_out)
        {
            let family = resident.admitted().to_vec();
            reference.close_aeon(resident, &family).unwrap();
        }
        if acknowledgement.complete() {
            break;
        }
    }
}

#[test]
fn equal_marginals_keep_different_oriented_pairs_and_native_injections() {
    let (field, theta, entrance, phases) = fixture();
    let reference = Reference::new(8, u64::MAX);
    let (a, _, ar) = opened(
        &reference,
        &field,
        &theta,
        &entrance,
        &phases,
        &[0, 0, 1, 1],
    );
    let (b, _, br) = opened(
        &reference,
        &field,
        &theta,
        &entrance,
        &phases,
        &[0, 1, 1, 0],
    );
    let a = reference.read_source_relation(&a, &ar).unwrap();
    let b = reference.read_source_relation(&b, &br).unwrap();
    assert_eq!(a.current, b.current);
    for phase in 0..2 {
        assert_eq!(
            a.moment.phase_counts(0, phase).unwrap(),
            b.moment.phase_counts(0, phase).unwrap()
        );
    }
    assert_ne!(a.pairs, b.pairs);
    assert_eq!(a.pairs[0].population, 3);
    assert!(a.source_opening.iter().flatten().all(Zero::is_zero));
    assert!(
        b.source_opening
            .iter()
            .flatten()
            .any(|value| !value.is_zero())
    );
    assert_ne!(
        a.faces.logits, b.faces.logits,
        "same marginal source, actual pair material changes the native Word"
    );
    assert_eq!(b.phases, &phases);
    assert_eq!(b.faces.faces.len(), 4);
    assert!(matches!(
        b.moment.dyad(&field, &b.current, 0, &[Some(1), Some(0)], 0),
        Err(DyadRefusal::PairOffsets { .. })
    ));
}

#[test]
fn actual_return_preserves_the_producing_counts_and_supplies_all_three_pair_pullbacks() {
    let (field, theta, entrance, phases) = fixture();
    let reference = Reference::new(8, u64::MAX);
    let (mut resident, moment, relation) = opened(
        &reference,
        &field,
        &theta,
        &entrance,
        &phases,
        &[0, 1, 1, 0],
    );
    let actual = packet(&field, &entrance, &[1, 0, 1, 0]);
    let before = resident.state_bits();
    assert!(
        reference
            .compare_source_relation(&mut resident, &relation, &actual)
            .is_err()
    );
    assert_eq!(before, resident.state_bits());
    return_all(&reference, &mut resident, &relation, &actual);
    assert_eq!(resident.moment(&moment).unwrap().cells(), 8);
    assert!(
        reference
            .read_source_relation(&resident, &relation)
            .is_err(),
        "the actual boundary dropped the kept Word; no replacement face is minted"
    );
    let source = reference
        .source_relation_moment(&resident, &relation)
        .unwrap();
    assert_eq!(
        source.cells(),
        4,
        "pending operands remain the actual deciding source"
    );
    assert_eq!(source.pair_population(0, 1).unwrap(), 3);
    let wrong = packet(&field, &entrance, &[0, 0, 1, 0]);
    assert!(
        reference
            .compare_source_relation(&mut resident, &relation, &wrong)
            .is_err()
    );
    let (staged, comparison) = reference
        .compare_source_relation(&mut resident, &relation, &actual)
        .unwrap();
    assert_eq!(comparison.forward.faces().faces.len(), 4);
    let pair = &comparison
        .pullback
        .rings
        .iter()
        .find(|ring| ring.ring == 0)
        .unwrap()
        .pair[0];
    assert_eq!(pair.0, 1);
    assert!(
        pair.1
            .iter()
            .flatten()
            .flatten()
            .any(|value| !value.is_zero())
    );
    let factor = comparison
        .deposit
        .factors()
        .iter()
        .find_map(|step| match &step.gradient {
            FactorGradient::PairPort {
                ring: 0,
                offset: 1,
                outputs,
                current,
                earlier,
            } => Some([outputs, current, earlier]),
            _ => None,
        })
        .expect("the same comparison stages its reached pair factors");
    for (positive, descent) in pair.1.iter().zip(factor) {
        assert_eq!(
            positive
                .iter()
                .map(|row| row.iter().map(|x| -x).collect::<Vec<_>>())
                .collect::<Vec<_>>(),
            *descent
        );
    }
    reference.deposit(&mut resident, staged).unwrap();
    assert!(
        reference
            .read_source_relation(&resident, &relation)
            .is_err(),
        "a consumed pending cannot be reread"
    );
}

#[test]
fn matched_actual_ingress_with_held_publication_has_a_different_later_native_return() {
    let (field, theta, entrance, phases) = fixture();
    let reference = Reference::new(8, u64::MAX);
    let actual = packet(&field, &entrance, &[1, 0, 1, 0]);
    let mut later = Vec::new();
    let mut inputs = Vec::new();
    let mut pair_material = Vec::new();
    for publish in [true, false] {
        let (mut resident, moment, relation) = opened(
            &reference,
            &field,
            &theta,
            &entrance,
            &phases,
            &[0, 1, 1, 0],
        );
        return_all(&reference, &mut resident, &relation, &actual);
        let (staged, _) = reference
            .compare_source_relation(&mut resident, &relation, &actual)
            .unwrap();
        if publish {
            reference.deposit(&mut resident, staged).unwrap();
        } else {
            reference
                .discard(&mut resident, Handle::Staged(staged))
                .unwrap();
        }
        inputs.push((
            resident.current().clone(),
            resident.moment(&moment).unwrap().clone(),
        ));
        pair_material.push(resident.constitution().pair_port(0, 1).unwrap().clone());
        let saved =
            ContinuingState::from_text(&resident.continuing_state(0).unwrap().to_text()).unwrap();
        let mut cold = reference
            .mount_continued(&field, &Current::at_rest(&field), theta.clone(), &saved)
            .unwrap();
        let cold_moment = cold.moments().next().unwrap();
        let (cold_relation, _) = reference
            .prepare_source_relation(&mut cold, cold_moment, &phases)
            .unwrap();
        let cold_read = reference
            .read_source_relation(&cold, &cold_relation)
            .unwrap();
        let (next, _) = reference
            .prepare_source_relation(&mut resident, moment, &phases)
            .unwrap();
        let reading = reference.read_source_relation(&resident, &next).unwrap();
        assert_eq!(
            reading.faces, cold_read.faces,
            "admitted cold continuation keeps this source relation"
        );
        later.push(reading.faces);
    }
    assert_eq!(
        inputs[0], inputs[1],
        "the actual source and clock agree; only publication differs"
    );
    assert_ne!(
        pair_material[0], pair_material[1],
        "actual returned covectors change pair material"
    );
    assert_ne!(later[0], later[1]);
}

#[test]
fn empty_foreign_short_and_uncertified_release_controls_preserve_the_native_guards() {
    let (field, theta, entrance, phases) = fixture();
    let reference = Reference::new(8, u64::MAX);
    let mut empty = reference
        .mount_with(&field, &Current::at_rest(&field), theta.clone())
        .unwrap();
    let moment = ingest_all(&reference, &mut empty, &packet(&field, &entrance, &[0]));
    let before = empty.state_bits();
    assert!(
        reference
            .prepare_source_relation(&mut empty, moment, &phases)
            .is_err()
    );
    assert_eq!(before, empty.state_bits());
    let (mut owner, moment, relation) = opened(
        &reference,
        &field,
        &theta,
        &entrance,
        &phases,
        &[0, 1, 1, 0],
    );
    let (mut other, _, _) = opened(
        &reference,
        &field,
        &theta,
        &entrance,
        &phases,
        &[0, 1, 1, 0],
    );
    let actual = packet(&field, &entrance, &[1, 0, 1, 0]);
    let before = other.state_bits();
    assert!(
        reference
            .return_source_relation(&mut other, &relation, &actual)
            .is_err()
    );
    assert_eq!(before, other.state_bits());
    let before = owner.state_bits();
    assert!(
        reference
            .return_source_relation(&mut owner, &relation, &actual.part(0..3).unwrap())
            .is_err()
    );
    assert_eq!(before, owner.state_bits());
    assert!(matches!(
        reference.commit_release(&mut owner, relation.pending(), &entrance, Some(&moment)),
        Err(HnnError::Unadmitted { .. })
    ));
    assert_eq!(before, owner.state_bits());
}
