// Private visibility-only extraction of the accepted bank owner. Function bodies are verbatim.
use holonics::hnn::ring::ResonatorMaterial;
use holonics::ratio::linear::ExactRatMatrix;
use holonics::ratio::{Rat, integer, rat};
use num_bigint::BigInt;
const QUALITY: i64 = 32;

fn ladder(b: u32) -> Rat {
    rat(1, 50) * Rat::new(BigInt::from(6).pow(b), BigInt::from(5).pow(b))
}

pub(crate) fn joined_text_field_with(
    b: u32,
    budget: u64,
    period: u64,
    exponent: i64,
    resonator: bool,
    founded: bool,
) -> (holonics::hnn::Field, holonics::hnn::Constitution, usize, usize) {
    use holonics::compression::landmark::context::{BaseMeasure, StopPrior};
    use holonics::geometry::{RatVec3, screw::ScrewGenerator};
    use holonics::hnn::field::{ContactDeclaration, CribDeclaration, ReceiverDeclaration};
    use holonics::hnn::{Constitution, Field, FieldDeclaration, RingDeclaration};
    let t = ladder(b);
    let a = &t / integer(QUALITY);
    let admittance = integer(1) / (integer(4) * &a);
    let stiffness = integer(4) * (&a * &a + &t * &t);
    let ring = |period: u64, lock: Vec<u64>, admittance: Rat| RingDeclaration {
        period,
        screw: ScrewGenerator::new(RatVec3::from_i64(0, 0, 1), RatVec3::zero()),
        placements: (0..period).map(|node| FieldDeclaration::quarter_turn(node, period)).collect(),
        lock,
        reflector: (0..period).map(|p| ((period - p) % period) as usize).collect(),
        admittance,
        initial: 0,
    };
    // The receiver is its own ring, reached from both sources through one contact each (the first loop's joined
    // field, `hnn::tests::recording::joined_recording_field_with`): a receiver on a source ring reads at distance 0,
    // so its window holds no tick of the other source's pressure.
    let (audio, text, receiver) = (0, 1, 2);
    let field = Field::declare(
        FieldDeclaration {
            rings: vec![
                ring(2, vec![0], admittance.clone()),
                ring(period, (1..period.min(29)).collect(), integer(2)),
                ring(2, vec![0], integer(2)),
            ],
            contacts: vec![
                ContactDeclaration { from: audio, to: receiver, channel: vec![(0, 0), (1, 1)], admittance: integer(2), exponent: integer(exponent) },
                ContactDeclaration { from: text, to: receiver, channel: vec![(0, 0), (1, 1)], admittance: integer(2), exponent: integer(exponent) },
            ],
            loops: Vec::new(),
            sources: vec![audio, text],
            offsets: Vec::new(),
            alphabet: 29,
            step: integer(1),
            exponent_grain: 1,
            receivers: vec![ReceiverDeclaration {
                ring: receiver,
                aperture: 1,
                tolerance: rat(1, 16),
                depth: 2,
                prior: StopPrior::half(),
                mass: 1,
                base: BaseMeasure::Even,
                receiving_prior: 0,
            }],
            crib: CribDeclaration { window: 16, offset: 1 },
            population: 1 << 24,
            lattice: Default::default(),
        }
        .by_lattice_rule(),
    )
    .unwrap();
    let width = field.ring(audio).width();
    let identity = ExactRatMatrix::identity(width).unwrap();
    let material = ResonatorMaterial::new(identity.clone(), identity.scaled(&stiffness), ExactRatMatrix::zero(width, width).unwrap(), None).unwrap();
    let theta = Constitution::initial(&field, budget).unwrap();
    let theta = if resonator { theta.with_ring_resonator(&field, audio, material).unwrap() } else { theta };
    let theta = if founded {
        let modulus = theta.founding_transport(&field, text).unwrap();
        theta.with_transport(text, modulus).unwrap()
    } else {
        theta
    };
    (field, theta, audio, text)
}
