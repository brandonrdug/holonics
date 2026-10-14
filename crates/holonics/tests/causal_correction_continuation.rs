//! Independent continuation controls on the public native action contracts (Refs #73, #148).
//!
//! Agent-inferred discriminating observation: material movement and live/cold equality alone do
//! not show a correction's later effect. Equal completed physical passages receive the same
//! actual World face; one admits its return and one refuses its material publication. The same
//! later action must separate their receiving readings, including after supported cold restore.
//! The zero budget is a refusal control, never a candidate architecture or an increased limit.
//! Fixed mechanics are declared terrain; no useful-task, active-J or complete World-save claim.

use holonics::compression::landmark::context::{BaseMeasure, StopPrior};
use holonics::geometry::{RatVec3, screw::ScrewGenerator};
use holonics::hnn::constitution::{CAMPAIGN_ONE_BUDGET, ContinuingState};
use holonics::hnn::field::{
    ConstitutionRead, ContactDeclaration, CribDeclaration, ReceiverDeclaration,
};
use holonics::hnn::physical::PhysicalReceiver;
use holonics::hnn::physical::action::{
    ActionCommunication, ActionReception, AdmittedWaves, BoundJointWorld, KeyState, ModelKey,
    WorldConsequenceReturn, WorldModel,
};
use holonics::hnn::ratio::Face;
use holonics::hnn::ring::ResonatorMaterial;
use holonics::hnn::word::action::PortPreparation;
use holonics::hnn::{
    Constitution, Current, Encoded, Field, FieldDeclaration, HnnError, ReceivingRead, Reference,
    RingDeclaration, WordOpening,
};
use holonics::holarchy::terrain::KnownTruth;
use holonics::holon::law::{ReferenceHolon, Scheme};
use holonics::holon::{Holon, HolonState, PortHolon};
use holonics::ratio::linear::ExactRatMatrix;
use holonics::ratio::linear::inertia::SymmetricForm;
use holonics::ratio::{Rat, integer, rat};
use holonics::receiver::receipt::{ReceiptLaw, RegionChart};
use holonics::receiver::reception::{JointLaw, ReceiverFace};
use num_traits::Zero;

// Two realified classes are four physical receiving coordinates in this existing mechanics
// chart. The declared grain and material match the public native_action_return law fixture.
const N: usize = 4;

fn field_and_source() -> (Field, Encoded) {
    let ring = |source| RingDeclaration {
        period: 2,
        screw: ScrewGenerator::new(RatVec3::from_i64(0, 0, 1), RatVec3::zero()),
        placements: (0..2)
            .map(|node| FieldDeclaration::quarter_turn(node, 2))
            .collect(),
        lock: if source { vec![0, 1] } else { vec![] },
        reflector: vec![0, 1],
        admittance: integer(2),
        initial: 0,
    };
    let field = Field::declare(
        FieldDeclaration {
            rings: vec![ring(true), ring(false)],
            contacts: vec![ContactDeclaration {
                from: 0,
                to: 1,
                channel: vec![(0, 0), (1, 1)],
                admittance: integer(2),
                exponent: integer(0),
            }],
            loops: vec![],
            sources: vec![0],
            offsets: vec![],
            alphabet: 2,
            step: integer(1),
            exponent_grain: 1,
            receivers: vec![ReceiverDeclaration {
                ring: 1,
                aperture: 2,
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
    let truth = KnownTruth::uniform(2, 0, 1, 1).unwrap();
    let source = Encoded::identity(&truth, &field).unwrap().remove(0);
    (field, source)
}

fn material(field: &Field, budget: u64) -> Constitution {
    Constitution::initial(field, budget)
        .unwrap()
        .with_ports(1, None, None, Some(ExactRatMatrix::identity(N).unwrap()))
        .unwrap()
        .with_ring_resonator(
            field,
            1,
            ResonatorMaterial::new(
                ExactRatMatrix::identity(N).unwrap(),
                ExactRatMatrix::identity(N).unwrap().scaled(&rat(1, 8)),
                ExactRatMatrix::identity(N).unwrap().scaled(&rat(1, 16)),
                None,
            )
            .unwrap(),
        )
        .unwrap()
}

fn world_law(field: &Field) -> ReferenceHolon {
    let structure = ExactRatMatrix::new(
        (0..2 * N)
            .map(|i| {
                (0..2 * N)
                    .map(|j| {
                        if i < N && j == N + i {
                            -integer(1)
                        } else if i >= N && j == i - N {
                            integer(1)
                        } else {
                            Rat::zero()
                        }
                    })
                    .collect()
            })
            .collect(),
    )
    .unwrap();
    let input = ExactRatMatrix::new(
        (0..2 * N)
            .map(|i| {
                (0..N)
                    .map(|j| if i == j { integer(1) } else { Rat::zero() })
                    .collect()
            })
            .collect(),
    )
    .unwrap();
    let storage = SymmetricForm::from_rows(
        (0..2 * N)
            .map(|i| {
                (0..2 * N)
                    .map(|j| if i == j { integer(1) } else { Rat::zero() })
                    .collect()
            })
            .collect(),
    )
    .unwrap();
    let holon = Holon::new(
        PortHolon::medium(
            &structure,
            &ExactRatMatrix::zero(2 * N, 2 * N).unwrap(),
            storage,
            &input,
            false,
        )
        .unwrap(),
    )
    .unwrap();
    ReferenceHolon::new(holon, field.step().clone(), Scheme::Midpoint).unwrap()
}

fn world(field: &Field, chart: Encoded, state: HolonState, origin: usize) -> BoundJointWorld {
    let law = JointLaw::new(world_law(field), N).unwrap();
    let readers = (0..2 * N)
        .map(|i| {
            (0..2 * N)
                .map(|j| if i == j { integer(1) } else { Rat::zero() })
                .collect()
        })
        .collect();
    let receipt = ReceiptLaw::new(
        2 * N,
        readers,
        vec![RegionChart::new(integer(1), field.step().clone(), 0).unwrap(); 2 * N],
    )
    .unwrap();
    BoundJointWorld::new(
        law,
        state,
        ReceiverFace::receiver_state(N, N).unwrap(),
        receipt,
        vec![integer(2); N],
        chart,
        origin,
    )
    .unwrap()
}

fn receiver<'f>(field: &'f Field, source: &Encoded, budget: u64) -> PhysicalReceiver<'f> {
    let mut receiver = PhysicalReceiver::new(
        field,
        material(field, budget),
        Current::at_rest(field),
        WordOpening::Rest,
    )
    .unwrap();
    let mut point = vec![Rat::zero(); 2 * N];
    point[0] = integer(1);
    receiver
        .bind_world(world(
            field,
            source.part(0..0).unwrap(),
            HolonState::at(point, 0),
            0,
        ))
        .unwrap();
    receiver
}

fn completed(result: ActionCommunication) -> ActionReception {
    match result {
        ActionCommunication::Received(received) => {
            assert!(received.closes());
            received
        }
        other => panic!("the declared native/World passage must complete: {other:?}"),
    }
}

fn restored<'f>(
    field: &'f Field,
    source: &Encoded,
    live: &PhysicalReceiver<'f>,
    budget: u64,
) -> PhysicalReceiver<'f> {
    // No live Resident, pending handle or predecessor is used to mount the cold carrier.
    // The exterior World remains an actual participant rebound at its contemporary state;
    // its configuration is not claimed to be part of the existing native text format.
    let text = live
        .constitution()
        .continuing_state(field.sources()[0])
        .unwrap()
        .with_carry(live.resident().carried().cloned())
        .to_text();
    let state = ContinuingState::from_text(&text).unwrap();
    let resident = Reference::campaign_one()
        .mount_continued(
            field,
            &Current::at_rest(field),
            material(field, budget),
            &state,
        )
        .unwrap();
    assert_eq!(resident.constitution(), live.constitution());
    assert_eq!(resident.carried(), live.resident().carried());
    let mut cold = PhysicalReceiver::from_resident(field, resident).unwrap();
    cold.bind_world(world(
        field,
        source.part(0..0).unwrap(),
        live.participating_world().unwrap().state().clone(),
        state.carry().unwrap().ticks,
    ))
    .unwrap();
    if let Some(model) = live.world_model() {
        cold.bind_world_model(
            WorldModel::restored(model.keys().to_vec(), &model.to_text()).unwrap(),
        )
        .unwrap();
        assert_eq!(cold.world_model(), live.world_model());
    }
    cold
}

#[test]
fn an_actual_correction_separates_the_same_later_action_after_supported_cold_restore() {
    let (field, source) = field_and_source();
    let declared = &field.receivers()[0];
    let preparation =
        PortPreparation::new(&field, 0, ExactRatMatrix::identity(N).unwrap()).unwrap();
    let compared = [false, true];
    // These controls and receiving constraints are fixed before either World moves. A requested
    // carrier selects an action; the actual returned face supplies the only correction target.
    let request = vec![
        vec![Rat::zero(); N],
        vec![rat(1, 4), rat(1, 8), rat(1, 16), rat(-1, 32)],
    ];
    let mut admitted = receiver(&field, &source, CAMPAIGN_ONE_BUDGET);
    let mut refused = receiver(&field, &source, 0);
    let before = admitted.constitution().receiving_map(1).unwrap().clone();
    assert_eq!(before, *refused.constitution().receiving_map(1).unwrap());
    let first = admitted
        .prepare_action(&source, declared, &preparation, &request, &compared)
        .unwrap();
    let foil = refused
        .prepare_action(&source, declared, &preparation, &request, &compared)
        .unwrap();
    assert_eq!(
        first.prospective().baseline(),
        foil.prospective().baseline()
    );
    assert_eq!(
        first.prospective().response(),
        foil.prospective().response()
    );
    assert!(first.prospective().unique_control().is_some());
    assert_eq!(
        first.prospective().unique_control(),
        foil.prospective().unique_control()
    );
    let learned = completed(first.encounter().unwrap());
    let denied = completed(foil.encounter().unwrap());
    assert_eq!(learned.applied.control(), denied.applied.control());
    assert_eq!(learned.carry, denied.carry);
    assert_eq!(learned.source_returns, denied.source_returns);
    assert_eq!(learned.encounter.observed(), denied.encounter.observed());
    assert_eq!(admitted.current(), refused.current());
    assert_eq!(
        admitted.participating_world().unwrap().state(),
        refused.participating_world().unwrap().state()
    );
    assert!(learned.comparison.as_ref().unwrap().publication.is_some());
    assert_ne!(before, *admitted.constitution().receiving_map(1).unwrap());
    assert!(matches!(
        denied.comparison,
        Err(HnnError::ConstitutionBudget { .. })
    ));
    assert_eq!(before, *refused.constitution().receiving_map(1).unwrap());
    assert!(refused.participating_world().unwrap().is_available());
    let mut admitted_cold = restored(&field, &source, &admitted, CAMPAIGN_ONE_BUDGET);
    let mut refused_cold = restored(&field, &source, &refused, 0);
    // One declared source direction is sufficient to discriminate this later observation.
    // Enumerating the four-coordinate request's entire work box would be an unrelated workload.
    let later_preparation = PortPreparation::new(
        &field,
        0,
        ExactRatMatrix::new(vec![
            vec![integer(1)],
            vec![Rat::zero()],
            vec![Rat::zero()],
            vec![Rat::zero()],
        ])
        .unwrap(),
    )
    .unwrap();
    let next = |arm: &mut PhysicalReceiver<'_>| {
        let probe = arm
            .prepare_probe(&source, declared, &later_preparation, &compared)
            .unwrap();
        let feature = probe.feature().clone();
        // This source control is fixed before the first return. It is a fresh encounter:
        // both participants keep their contemporary state and advance their clocks.
        let waves = AdmittedWaves::declare(probe.feature(), 0, integer(8), 32).unwrap();
        let received = completed(probe.encounter(&waves, &[integer(1)]).unwrap().reception);
        (feature, received)
    };
    let (learned_feature, learned_next) = next(&mut admitted);
    let (denied_feature, denied_next) = next(&mut refused);
    let (learned_cold_feature, learned_cold_next) = next(&mut admitted_cold);
    let (denied_cold_feature, denied_cold_next) = next(&mut refused_cold);
    assert_eq!(
        learned_feature.baseline_logits(),
        learned_cold_feature.baseline_logits()
    );
    assert_eq!(
        denied_feature.baseline_logits(),
        denied_cold_feature.baseline_logits()
    );
    assert_ne!(
        learned_feature.baseline_logits(),
        denied_feature.baseline_logits(),
        "the actual admitted correction must change the later receiving observation"
    );
    assert_eq!(
        learned_next.boundary.readings(),
        learned_cold_next.boundary.readings()
    );
    assert_eq!(
        denied_next.boundary.readings(),
        denied_cold_next.boundary.readings()
    );
    assert_ne!(
        learned_next.boundary.readings(),
        denied_next.boundary.readings()
    );
    assert_eq!(learned_next.carry, denied_next.carry);
    assert_eq!(
        learned_next.encounter.observed(),
        denied_next.encounter.observed()
    );
    assert_eq!(admitted_cold.constitution(), admitted.constitution());
    assert_eq!(refused_cold.constitution(), refused.constitution());
    assert_eq!(
        admitted_cold.resident().carried(),
        admitted.resident().carried()
    );
    assert_eq!(
        refused_cold.resident().carried(),
        refused.resident().carried()
    );
    assert!(
        refused.resident().carried().unwrap().ticks > denied.carry.ticks,
        "a material refusal keeps the completed physical future usable, including after restore"
    );
}

#[test]
#[ignore = "bounded continuation measurement; execute explicitly (the failed-key cold future exceeds the fast law-test budget)"]
fn a_missed_consequence_keeps_its_actual_correction_in_the_later_cold_future() {
    let (field, source) = field_and_source();
    let declared = &field.receivers()[0];
    let preparation = PortPreparation::new(
        &field,
        0,
        ExactRatMatrix::new(vec![
            vec![integer(1)],
            vec![Rat::zero()],
            vec![Rat::zero()],
            vec![Rat::zero()],
        ])
        .unwrap(),
    )
    .unwrap();
    let compared = [false, true];
    let mut requested = receiver(&field, &source, CAMPAIGN_ONE_BUDGET);
    let mut actual_only = receiver(&field, &source, CAMPAIGN_ONE_BUDGET);
    // This deliberately wrong key is declared before motion. Its requested face is independent
    // of the actual World's future; neither the key nor its request enters material correction.
    let false_logits = vec![integer(100), Rat::zero(), Rat::zero(), Rat::zero()];
    let false_face = ReceiverFace::new(
        ExactRatMatrix::zero(N, N).unwrap(),
        ExactRatMatrix::zero(N, N).unwrap(),
        false_logits.clone(),
        vec![Rat::zero(); N],
    )
    .unwrap();
    let key = ModelKey::declare(world_law(&field), vec![integer(2); N])
        .unwrap()
        .with_face(false_face, N)
        .unwrap();
    requested
        .bind_world_model(
            WorldModel::found(vec![key], 0)
                .unwrap()
                .with_face_observations(),
        )
        .unwrap();
    let before_r = requested.constitution().receiving_map(1).unwrap().clone();
    let probe = requested
        .prepare_probe(&source, declared, &preparation, &compared)
        .unwrap();
    let grain = probe.receiving_phases().grain();
    let goal = Face::of_read(&ReceivingRead::of_logits(false_logits, grain), grain)
        .unwrap()
        .observation();
    let waves = AdmittedWaves::declare(probe.feature(), 0, integer(8), 32).unwrap();
    let control = probe
        .release_world_consequence(&waves, &goal)
        .unwrap()
        .control
        .unwrap();
    // The matched arm's control is known before either actual encounter. It receives the real
    // return through the same native consumer, without a false hypothesis or requested target.
    let foil = actual_only
        .prepare_probe(&source, declared, &preparation, &compared)
        .unwrap();
    let foil_waves = AdmittedWaves::declare(foil.feature(), 0, integer(8), 32).unwrap();
    let WorldConsequenceReturn::Executed {
        reception,
        observed,
        fulfilled,
        ..
    } = probe.encounter_world_consequence(&waves, &goal).unwrap()
    else {
        panic!("the wrong declared consequence must execute and meet its actual return");
    };
    let missed = completed(reception.reception);
    let matched = completed(foil.encounter(&foil_waves, &control).unwrap().reception);
    assert_eq!(fulfilled, Some(false));
    assert_ne!(observed, Some(goal));
    assert_eq!(missed.carry, matched.carry);
    assert_eq!(missed.source_returns, matched.source_returns);
    assert_eq!(missed.encounter.observed(), matched.encounter.observed());
    assert!(missed.comparison.as_ref().unwrap().publication.is_some());
    assert_ne!(
        before_r,
        *requested.constitution().receiving_map(1).unwrap()
    );
    assert_eq!(requested.constitution(), actual_only.constitution());
    assert!(matches!(
        requested.world_model().unwrap().states()[0],
        KeyState::FaceIncompatible { .. }
    ));
    let mut requested_cold = restored(&field, &source, &requested, CAMPAIGN_ONE_BUDGET);
    let mut actual_cold = restored(&field, &source, &actual_only, CAMPAIGN_ONE_BUDGET);
    let at = requested_cold.resident().carried().unwrap().ticks;
    let next = |arm: &mut PhysicalReceiver<'_>| {
        let probe = arm
            .prepare_probe(&source, declared, &preparation, &compared)
            .unwrap();
        let baseline = probe.feature().baseline_logits().to_vec();
        let waves = AdmittedWaves::declare(probe.feature(), 0, integer(8), 32).unwrap();
        let reception = completed(probe.encounter(&waves, &[integer(1)]).unwrap().reception);
        (baseline, reception)
    };
    let (miss_baseline, miss_next) = next(&mut requested_cold);
    let (true_baseline, true_next) = next(&mut actual_cold);
    assert_eq!(miss_baseline, true_baseline);
    assert_eq!(miss_next.boundary.readings(), true_next.boundary.readings());
    assert_eq!(miss_next.carry, true_next.carry);
    assert_eq!(requested_cold.constitution(), actual_cold.constitution());
    assert!(miss_next.carry.ticks > at);
    assert!(requested_cold.participating_world().unwrap().is_available());
    assert_eq!(
        requested_cold.world_model().unwrap().tick(),
        requested_cold.participating_world().unwrap().state().commit
    );
    assert!(
        matches!(
            requested_cold.world_model().unwrap().states()[0],
            KeyState::FaceIncompatible { .. }
        ),
        "the later action does not resurrect the disproved key or erase the failed action's correction"
    );
}
