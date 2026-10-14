//! Existing native cohort fixture and observer-budget declaration, shared as test data only.
//! Frozen native v5: crates/holonics/tests/native_physical_cohort.rs; no product arithmetic copied.
use super::super::super::*;
use holonics::hnn::encoding::Encoded;
use holonics::hnn::word::WordOpening;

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
