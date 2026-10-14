// Native publication controls, with the existing exact reference as an untimed backend.
// No learning, station comparison, GPU cost or task-answer claim follows from these fixtures.
use holonics::compression::landmark::context::{BaseMeasure, StopPrior};
use holonics::geometry::{RatVec3, screw::ScrewGenerator};
use holonics::hnn::constitution::{CAMPAIGN_ONE_BUDGET, Lattice};
use holonics::hnn::encoding::{BoundaryIncidence, DrivenEntrance, Encoded};
use holonics::hnn::field::{
    ConstitutionRead, ContactDeclaration, CribDeclaration, ReceiverDeclaration,
};
use holonics::hnn::physical::PhysicalReceiver;
use holonics::hnn::physical::contact::{
    RecordedPhysicalCohortMember, receive_recorded_physical_cohort_blind,
    receive_recorded_physical_cohort_stations,
};
use holonics::hnn::propagation::Operands;
use holonics::hnn::reference::RecordingDeclaration;
use holonics::hnn::ring::ResonatorMaterial;
use holonics::hnn::wave::MatchedWave;
use holonics::hnn::word::realization::{
    PhysicalSectionImage, PhysicalSectionPacket, PhysicalStationSectionImage,
};
use holonics::hnn::word::variation::{
    ConditionalColumnImage, ConditionalColumnRealization, ConditionalColumnTick, VariationBudget,
};
use holonics::hnn::word::{EndChange, WordOpening};
use holonics::hnn::{Constitution, Current, Field, FieldDeclaration, HnnError, RingDeclaration};
use holonics::ratio::linear::ExactRatMatrix;
use holonics::ratio::{Rat, integer, rat};
use num_traits::Zero;

pub fn fixture(aperture: usize) -> (Field, Constitution, Current, Encoded, MatchedWave) {
    let ring = |lock: Vec<u64>| RingDeclaration {
        period: 2,
        screw: ScrewGenerator::new(RatVec3::from_i64(0, 0, 1), RatVec3::zero()),
        placements: (0..2)
            .map(|n| FieldDeclaration::quarter_turn(n, 2))
            .collect(),
        lock,
        reflector: vec![0, 1],
        admittance: integer(2),
        initial: 0,
    };
    let field = Field::declare(
        FieldDeclaration {
            rings: vec![ring(vec![]), ring(vec![0, 1]), ring(vec![])],
            contacts: vec![0, 1]
                .into_iter()
                .map(|from| ContactDeclaration {
                    from,
                    to: 2,
                    channel: vec![(0, 0)],
                    admittance: integer(2),
                    exponent: integer(0),
                })
                .collect(),
            loops: vec![],
            sources: vec![0, 1],
            offsets: vec![],
            alphabet: 2,
            step: integer(1),
            exponent_grain: 1,
            receivers: vec![ReceiverDeclaration {
                ring: 2,
                aperture,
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
    let mut theta = Constitution::initial(&field, CAMPAIGN_ONE_BUDGET).unwrap();
    for g in 0..field.rings().len() {
        let n = field.ring(g).width();
        theta = theta
            .with_element(
                g,
                ExactRatMatrix::identity(n).unwrap(),
                ExactRatMatrix::zero(n, n).unwrap(),
                (0..n)
                    .map(|_| (vec![Rat::zero(); n], vec![Rat::zero(); n]))
                    .collect(),
            )
            .unwrap();
    }
    for a in 0..field.contacts().len() {
        let eye = ExactRatMatrix::identity(field.contact(a).width()).unwrap();
        theta = theta
            .with_channel(a, eye.clone(), eye.clone(), eye)
            .unwrap();
    }
    let n = field.ring(0).width();
    let eye = ExactRatMatrix::identity(n).unwrap();
    theta = theta
        .with_ring_resonator(
            &field,
            0,
            ResonatorMaterial::new(eye.clone(), eye, ExactRatMatrix::zero(n, n).unwrap(), None)
                .unwrap(),
        )
        .unwrap();
    let source = theta.source_port(1).unwrap().scaled(&rat(2, 3));
    theta = theta.with_ports(1, None, Some(source), None).unwrap();
    let current = Current::at_rest(&field);
    let entrance =
        DrivenEntrance::found(&field, 1, BoundaryIncidence::declared(vec![0, 1]).unwrap()).unwrap();
    let packet = entrance.admit(&field, &[vec![1]]).unwrap().remove(0);
    let empty = packet.part(0..0).unwrap();
    let wave = MatchedWave::new(
        integer(2),
        field.step().clone(),
        (0..64).map(|k| rat((k % 3) + 1, 7)).collect(),
    )
    .unwrap();
    (field, theta, current, empty, wave)
}

pub fn mounted<'a>(
    field: &'a Field,
    theta: &Constitution,
    current: &Current,
    chart: &Encoded,
    wave: &MatchedWave,
    opening_words: usize,
) -> PhysicalReceiver<'a> {
    mounted_with_observer(field, theta, current, chart, wave, opening_words, true)
}

pub fn mounted_with_observer<'a>(
    field: &'a Field,
    theta: &Constitution,
    current: &Current,
    chart: &Encoded,
    wave: &MatchedWave,
    opening_words: usize,
    observer: bool,
) -> PhysicalReceiver<'a> {
    let mut owner =
        PhysicalReceiver::new(field, theta.clone(), current.clone(), WordOpening::Rest).unwrap();
    let receiver = &field.receivers()[0];
    let ticks = owner.declared_contact_steps(receiver).unwrap();
    let ops = Operands::at_cut(field, theta, current).unwrap();
    let shape = EndChange::rest(field, &ops);
    let states = shape
        .storage
        .iter()
        .flatten()
        .chain(shape.arrivals.iter().flatten().flatten())
        .chain(shape.states.iter().flatten().flatten())
        .chain(shape.resonators.iter().flatten().flatten().flatten())
        .count();
    let parameters: usize = (0..field.contacts().len())
        .map(|a| {
            [
                theta.contact_storage(a),
                theta.contact_stiffness(a),
                theta.contact_dissipation(a),
            ]
            .iter()
            .map(|m| m.rows() * m.columns())
            .sum::<usize>()
        })
        .sum();
    let native_ratios = 6 * parameters * states + states + parameters + 1;
    // A full-state upper bound for the existing plan's supported input partition.
    // The actual observer still reads and admits its precise matrix extent.
    let rows_per_station = 2 * field.alphabet();
    let rows = receiver.aperture * rows_per_station;
    let maps = 2 * rows_per_station * states;
    let observer_ratios = (states * states + rows * states + maps)
        .max((2 * parameters + states) * rows + 2 * receiver.aperture * parameters * states + maps);
    let budget = VariationBudget {
        ratios: if observer {
            native_ratios.max(observer_ratios)
        } else {
            native_ratios
        },
        bits: CAMPAIGN_ONE_BUDGET,
        // The NoScore control admits exactly the initial and next native J
        // passages. It does not admit an additional O population at that section.
        column_ticks: if observer {
            8 * ticks * (parameters + states)
        } else {
            2 * ticks * parameters
        },
    };
    owner
        .receive_recorded_contact_blind(
            chart,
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
    owner
        .declare_finite_contact_error_box(
            rat(1, 65536),
            Rat::from_integer(num_bigint::BigInt::from(1) << 32),
        )
        .unwrap();
    for n in 1..opening_words {
        owner
            .receive_recorded_contact_continuing_blind(chart, receiver, wave, n * ticks)
            .unwrap();
    }
    owner
}

pub fn state(owner: &PhysicalReceiver<'_>) -> String {
    // The full Debug view covers every semantic Resident owner, including source,
    // receiving chart, ledger, issuer and pending handles, without another issuance.
    format!("{:?}", owner.resident())
}

#[derive(Default)]
pub struct ReferenceCohort {
    pub prepared: usize,
    pub executed: usize,
    pub acknowledged: usize,
    pub invalidated: usize,
    pub swap: bool,
    pub omit: bool,
    pub bits: u64,
    pub available: bool,
    pub malformed_station: bool,
    pub deny_stations: bool,
    pub malformed_columns: bool,
}
impl ConditionalColumnRealization for ReferenceCohort {
    fn advance(
        &mut self,
        _: &ConditionalColumnTick<'_>,
    ) -> Result<ConditionalColumnImage, HnnError> {
        panic!("a cohort never falls back to a single-tick realization")
    }
    fn additional_bits(&self) -> Result<u64, HnnError> {
        Ok(self.bits)
    }
    fn invalidate(&mut self) {
        self.invalidated += 1;
        self.available = false;
    }
    fn realizes_physical_cohorts(&self) -> bool {
        true
    }
    fn prepare_physical_cohort(
        &mut self,
        packets: &[&PhysicalSectionPacket<'_>],
    ) -> Result<(), HnnError> {
        self.prepared += 1;
        self.available = false;
        assert!(!packets.is_empty());
        for (i, p) in packets.iter().enumerate() {
            assert!(!packets[..i].iter().any(|q| p.preparation_key().matches(q)));
        }
        Ok(())
    }
    fn execute_physical_cohort(
        &mut self,
        packets: &[&PhysicalSectionPacket<'_>],
    ) -> Result<Vec<PhysicalSectionImage>, HnnError> {
        self.executed += 1;
        let mut images = packets
            .iter()
            .map(|p| p.reference_image())
            .collect::<Result<Vec<_>, _>>()?;
        if self.malformed_columns {
            images[1].output.columns.radii[0][0] = integer(-1);
        }
        if self.swap {
            images.swap(0, 1);
        }
        if self.omit {
            images.pop();
        }
        Ok(images)
    }
    fn realizes_station_cohorts(&self) -> bool {
        !self.deny_stations
    }
    fn execute_physical_station_cohort(
        &mut self,
        packets: &[&PhysicalSectionPacket<'_>],
    ) -> Result<Vec<PhysicalStationSectionImage>, HnnError> {
        self.executed += 1;
        let mut images = Vec::new();
        for (i, packet) in packets.iter().enumerate() {
            let image = packet.reference_station_image()?;
            if self.malformed_station && i == 1 {
                let mut samples = image.samples().clone();
                samples.anchors.last_mut().unwrap()[0] += integer(1);
                images.push(packet.station_image(image.output().clone(), samples)?);
            } else {
                images.push(image);
            }
        }
        if self.swap {
            images.swap(0, 1);
        }
        if self.omit {
            images.pop();
        }
        Ok(images)
    }
    fn acknowledge_physical_cohort(&mut self) {
        self.acknowledged += 1;
        self.available = true;
    }
}

#[test]
fn singleton_is_the_same_native_supplied_and_free_continuation() {
    let (field, theta, current, chart, wave) = fixture(2);
    let receiver = &field.receivers()[0];
    let mut a = mounted(&field, &theta, &current, &chart, &wave, 1);
    let mut b = mounted(&field, &theta, &current, &chart, &wave, 1);
    let ticks = a.declared_contact_steps(receiver).unwrap();
    let mut backend = ReferenceCohort::default();
    let expected = a
        .receive_recorded_contact_continuing_blind(&chart, receiver, &wave, ticks)
        .unwrap();
    let actual = receive_recorded_physical_cohort_blind(
        vec![RecordedPhysicalCohortMember::supplied(
            &mut b, &chart, receiver, &wave, ticks,
        )],
        &mut backend,
    )
    .unwrap()
    .remove(0);
    assert!(actual.closes() && expected.closes());
    assert_eq!(actual.carry, expected.carry);
    assert_eq!(actual.recording, expected.recording);
    assert_eq!(actual.word, expected.word);
    assert_eq!(actual.balances.len(), expected.balances.len());
    assert_eq!(actual.balances.reading(), expected.balances.reading());
    let expected = a.receive_recorded_contact_free(&chart, receiver).unwrap();
    let actual = receive_recorded_physical_cohort_blind(
        vec![RecordedPhysicalCohortMember::free(&mut b, &chart, receiver)],
        &mut backend,
    )
    .unwrap()
    .remove(0);
    assert_eq!(actual.carry, expected.carry);
    assert_eq!(actual.recording, expected.recording);
    assert_eq!(
        a.resident().held_contact_variation().unwrap().columns(),
        b.resident().held_contact_variation().unwrap().columns()
    );
    assert_eq!(
        a.resident()
            .held_contact_variation()
            .unwrap()
            .column_radii(),
        b.resident()
            .held_contact_variation()
            .unwrap()
            .column_radii()
    );
    assert_eq!(
        (
            backend.prepared,
            backend.executed,
            backend.acknowledged,
            backend.invalidated
        ),
        (2, 2, 2, 0)
    );
    assert!(backend.available);
}

#[test]
fn distinct_sources_and_clocks_match_each_members_own_native_passage() {
    let (f1, t1, c1, e1, w1) = fixture(2);
    let (f2, t2, c2, e2, _) = fixture(3);
    let w2 = MatchedWave::new(integer(2), f2.step().clone(), vec![rat(-2, 5); 64]).unwrap();
    let r1 = &f1.receivers()[0];
    let r2 = &f2.receivers()[0];
    let mut a = mounted(&f1, &t1, &c1, &e1, &w1, 1);
    let mut ax = mounted(&f1, &t1, &c1, &e1, &w1, 1);
    let mut b = mounted(&f2, &t2, &c2, &e2, &w2, 2);
    let mut bx = mounted(&f2, &t2, &c2, &e2, &w2, 2);
    let n1 = a.declared_contact_steps(r1).unwrap();
    let n2 = b.declared_contact_steps(r2).unwrap();
    let expected1 = ax
        .receive_recorded_contact_continuing_blind(&e1, r1, &w1, n1)
        .unwrap();
    let expected2 = bx
        .receive_recorded_contact_continuing_blind(&e2, r2, &w2, 2 * n2)
        .unwrap();
    let mut backend = ReferenceCohort::default();
    let actual = receive_recorded_physical_cohort_blind(
        vec![
            RecordedPhysicalCohortMember::supplied(&mut a, &e1, r1, &w1, n1),
            RecordedPhysicalCohortMember::supplied(&mut b, &e2, r2, &w2, 2 * n2),
        ],
        &mut backend,
    )
    .unwrap();
    for (actual, expected) in actual.iter().zip([expected1, expected2]) {
        assert!(actual.closes());
        assert_eq!(actual.carry, expected.carry);
        assert_eq!(actual.recording, expected.recording);
    }
    assert_ne!(actual[0].input.ticks.start, actual[1].input.ticks.start);
    assert_ne!(actual[0].full_ticks, actual[1].full_ticks);
    assert_eq!(
        a.resident().held_contact_variation().unwrap().columns(),
        ax.resident().held_contact_variation().unwrap().columns()
    );
    assert_eq!(
        b.resident().held_contact_variation().unwrap().columns(),
        bx.resident().held_contact_variation().unwrap().columns()
    );
    assert_eq!(
        (
            backend.prepared,
            backend.executed,
            backend.acknowledged,
            backend.invalidated
        ),
        (1, 1, 1, 0)
    );
}

#[test]
fn foreign_pressure_refuses_without_any_native_publication() {
    let (f, t, c, e, w) = fixture(2);
    let r = &f.receivers()[0];
    let mut a = mounted(&f, &t, &c, &e, &w, 1);
    let mut b = mounted(&f, &t, &c, &e, &w, 1);
    let before = (state(&a), state(&b));
    let n = a.declared_contact_steps(r).unwrap();
    let bad_pressure =
        MatchedWave::new(integer(3), f.step().clone(), vec![integer(1); 64]).unwrap();
    let bad_hop = MatchedWave::new(integer(2), integer(2), vec![integer(1); 64]).unwrap();
    let short = MatchedWave::new(integer(2), f.step().clone(), vec![integer(1); n]).unwrap();
    for foreign in [&bad_pressure, &bad_hop, &short] {
        for stations in [false, true] {
            let mut backend = ReferenceCohort::default();
            let members = vec![
                RecordedPhysicalCohortMember::supplied(&mut a, &e, r, &w, n),
                RecordedPhysicalCohortMember::supplied(&mut b, &e, r, foreign, n),
            ];
            let refused = if stations {
                receive_recorded_physical_cohort_stations(members, &mut backend).is_err()
            } else {
                receive_recorded_physical_cohort_blind(members, &mut backend).is_err()
            };
            assert!(refused);
            assert_eq!((state(&a), state(&b)), before);
            assert_eq!(
                (backend.prepared, backend.executed, backend.acknowledged),
                (0, 0, 0)
            );
        }
    }
}

#[test]
fn foreign_or_incomplete_images_publish_no_cohort_and_invalidate_backend() {
    for (swap, omit, malformed_columns) in [
        (true, false, false),
        (false, true, false),
        (false, false, true),
    ] {
        let (f, t, c, e, w) = fixture(2);
        let r = &f.receivers()[0];
        let mut a = mounted(&f, &t, &c, &e, &w, 1);
        let mut b = mounted(&f, &t, &c, &e, &w, 1);
        let before = (state(&a), state(&b));
        let n = a.declared_contact_steps(r).unwrap();
        let mut backend = ReferenceCohort {
            swap,
            omit,
            malformed_columns,
            ..Default::default()
        };
        assert!(
            receive_recorded_physical_cohort_blind(
                vec![
                    RecordedPhysicalCohortMember::supplied(&mut a, &e, r, &w, n),
                    RecordedPhysicalCohortMember::free(&mut b, &e, r)
                ],
                &mut backend
            )
            .is_err()
        );
        assert_eq!((state(&a), state(&b)), before);
        assert_eq!(
            (
                backend.prepared,
                backend.executed,
                backend.acknowledged,
                backend.invalidated
            ),
            (1, 1, 0, 1)
        );
        assert!(!backend.available);
    }
}

#[test]
fn prepared_workspace_refuses_before_motion_and_acknowledges_nothing() {
    let (f, t, c, e, w) = fixture(2);
    let r = &f.receivers()[0];
    let mut a = mounted(&f, &t, &c, &e, &w, 1);
    let before = state(&a);
    let n = a.declared_contact_steps(r).unwrap();
    let mut backend = ReferenceCohort {
        bits: CAMPAIGN_ONE_BUDGET,
        ..Default::default()
    };
    assert!(
        receive_recorded_physical_cohort_blind(
            vec![RecordedPhysicalCohortMember::supplied(&mut a, &e, r, &w, n)],
            &mut backend
        )
        .is_err()
    );
    assert_eq!(state(&a), before);
    assert_eq!(
        (
            backend.prepared,
            backend.executed,
            backend.acknowledged,
            backend.invalidated
        ),
        (1, 0, 0, 1)
    );
}

#[test]
fn station_cohort_matches_actual_observations_in_each_independent_clock() {
    let (f1, t1, c1, e1, w1) = fixture(2);
    let (f2, t2, c2, e2, _) = fixture(3);
    let w2 = MatchedWave::new(integer(2), f2.step().clone(), vec![rat(-2, 5); 64]).unwrap();
    let r1 = &f1.receivers()[0];
    let r2 = &f2.receivers()[0];
    let mut a = mounted(&f1, &t1, &c1, &e1, &w1, 1);
    let mut ax = mounted(&f1, &t1, &c1, &e1, &w1, 1);
    let mut b = mounted(&f2, &t2, &c2, &e2, &w2, 2);
    let mut bx = mounted(&f2, &t2, &c2, &e2, &w2, 2);
    let n1 = a.declared_contact_steps(r1).unwrap();
    let n2 = b.declared_contact_steps(r2).unwrap();
    let expected1 = ax
        .communicate_recorded_contact_continuing(&e1, r1, &w1, n1, |_| None)
        .unwrap();
    let expected2 = bx
        .communicate_recorded_contact_region_free(&e2, r2, |_| Ok(None))
        .unwrap();
    let mut backend = ReferenceCohort::default();
    let actual = receive_recorded_physical_cohort_stations(
        vec![
            RecordedPhysicalCohortMember::supplied(&mut a, &e1, r1, &w1, n1),
            RecordedPhysicalCohortMember::free(&mut b, &e2, r2),
        ],
        &mut backend,
    )
    .unwrap();
    for (actual, expected) in actual.iter().zip([expected1, expected2]) {
        assert!(actual.passage.closes());
        assert_eq!(actual.passage.carry, expected.carry);
        assert_eq!(Some(&actual.passage.recording), expected.recording.as_ref());
        assert_eq!(actual.boundary, expected.boundary);
        assert_eq!(actual.station_features, expected.station_features);
        assert_eq!(
            actual.response.as_ref().unwrap(),
            expected.station_response.as_ref().unwrap()
        );
    }
    assert_ne!(
        actual[0].response.as_ref().unwrap().opened_at,
        actual[1].response.as_ref().unwrap().opened_at
    );
    assert_eq!(actual[0].boundary.readings().len(), r1.aperture);
    assert_eq!(actual[1].boundary.readings().len(), r2.aperture);
    assert_eq!(
        a.resident().held_contact_variation().unwrap().columns(),
        ax.resident().held_contact_variation().unwrap().columns()
    );
    assert_eq!(
        b.resident().held_contact_variation().unwrap().columns(),
        bx.resident().held_contact_variation().unwrap().columns()
    );
    assert_eq!(
        (
            backend.prepared,
            backend.executed,
            backend.acknowledged,
            backend.invalidated
        ),
        (1, 1, 1, 0)
    );
    // A newly issued singleton continues the actual receiving point after acknowledgement.
    let actual = receive_recorded_physical_cohort_stations(
        vec![RecordedPhysicalCohortMember::free(&mut a, &e1, r1)],
        &mut backend,
    )
    .unwrap()
    .remove(0);
    let expected = ax
        .communicate_recorded_contact_region_free(&e1, r1, |_| Ok(None))
        .unwrap();
    assert_eq!(actual.boundary, expected.boundary);
    assert_eq!(actual.passage.carry, expected.carry);
    assert_eq!(actual.response.unwrap(), expected.station_response.unwrap());
    assert_eq!(backend.acknowledged, 2);
}

#[test]
fn malformed_or_foreign_station_cohort_keeps_every_native_member() {
    for (swap, malformed_station, omit) in [
        (true, false, false),
        (false, true, false),
        (false, false, true),
    ] {
        let (f, t, c, e, w) = fixture(2);
        let r = &f.receivers()[0];
        let mut a = mounted(&f, &t, &c, &e, &w, 1);
        let mut b = mounted(&f, &t, &c, &e, &w, 1);
        let before = (state(&a), state(&b));
        let n = a.declared_contact_steps(r).unwrap();
        let mut backend = ReferenceCohort {
            swap,
            malformed_station,
            omit,
            ..Default::default()
        };
        assert!(
            receive_recorded_physical_cohort_stations(
                vec![
                    RecordedPhysicalCohortMember::supplied(&mut a, &e, r, &w, n),
                    RecordedPhysicalCohortMember::free(&mut b, &e, r)
                ],
                &mut backend
            )
            .is_err()
        );
        assert_eq!((state(&a), state(&b)), before);
        assert_eq!(
            (
                backend.prepared,
                backend.executed,
                backend.acknowledged,
                backend.invalidated
            ),
            (1, 1, 0, 1)
        );
    }
}

#[test]
fn observer_only_refusal_acknowledges_the_completed_passage_as_noscore() {
    let (f, t, c, e, w) = fixture(2);
    let r = &f.receivers()[0];
    let mut a = mounted_with_observer(&f, &t, &c, &e, &w, 1, false);
    let mut ax = mounted_with_observer(&f, &t, &c, &e, &w, 1, false);
    let n = a.declared_contact_steps(r).unwrap();
    let mut backend = ReferenceCohort::default();
    let expected = ax
        .communicate_recorded_contact_continuing(&e, r, &w, n, |_| None)
        .unwrap();
    let actual = receive_recorded_physical_cohort_stations(
        vec![RecordedPhysicalCohortMember::supplied(&mut a, &e, r, &w, n)],
        &mut backend,
    )
    .unwrap()
    .remove(0);
    assert!(actual.response.is_err());
    assert!(expected.observer_refusal.is_some());
    assert!(actual.passage.closes());
    assert_eq!(actual.passage.carry, expected.carry);
    assert_eq!(actual.boundary, expected.boundary);
    assert_eq!(
        a.resident().held_contact_variation().unwrap().columns(),
        ax.resident().held_contact_variation().unwrap().columns()
    );
    assert_eq!(backend.acknowledged, 1);
    assert_eq!(backend.invalidated, 0);
}

#[test]
fn unavailable_station_capability_refuses_before_any_issuance_or_motion() {
    let (f, t, c, e, w) = fixture(2);
    let r = &f.receivers()[0];
    let mut a = mounted(&f, &t, &c, &e, &w, 1);
    let before = state(&a);
    let n = a.declared_contact_steps(r).unwrap();
    let mut backend = ReferenceCohort {
        deny_stations: true,
        ..Default::default()
    };
    assert!(
        receive_recorded_physical_cohort_stations(
            vec![RecordedPhysicalCohortMember::supplied(&mut a, &e, r, &w, n)],
            &mut backend
        )
        .is_err()
    );
    assert_eq!(state(&a), before);
    assert_eq!(
        (backend.prepared, backend.executed, backend.acknowledged),
        (0, 0, 0)
    );
}
