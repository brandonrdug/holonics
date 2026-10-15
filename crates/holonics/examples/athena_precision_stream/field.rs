//! The existing Athena byte consumer's declared boundary geometry, shared unchanged.
//! Population is the intake declaration, not a physical mode count or a growth policy.
use holonics::compression::landmark::context::{BaseMeasure, StopPrior};
use holonics::geometry::{RatVec3, screw::ScrewGenerator};
use holonics::hnn::field::{ContactDeclaration, CribDeclaration, ReceiverDeclaration};
use holonics::hnn::{Field, FieldDeclaration, RingDeclaration};
use holonics::ratio::{integer, rat};

pub fn field(population: u64) -> Field {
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
    Field::declare(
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
            population,
            lattice: Default::default(),
        }
        .by_lattice_rule(),
    )
    .expect("the measured native bit boundary")
}

/// One explicitly known passive candidate at an existing physical port. This
/// boundary declaration is fixed before any prospective target: the port's
/// metric supplies C=Y I, while K and D are the ring's existing parametron law.
/// It is neither unknown-mode inference nor a task answer/predictor.
pub fn passive_candidate(field: &Field, ring: usize) -> Result<holonics::hnn::ring::ResonatorMaterial, holonics::hnn::HnnError> {
    use holonics::hnn::ring::ResonatorMaterial;
    use holonics::ratio::{Rat, linear::ExactRatMatrix};
    use num_traits::Zero;
    let port=field.rings().get(ring).ok_or(holonics::hnn::HnnError::Unadmitted {
        reason: "an explicit mode candidate names an existing Field port",
    })?;
    let native=ResonatorMaterial::of_parametron(port.parametron(), &Rat::zero(), None)?;
    ResonatorMaterial::new(
        ExactRatMatrix::identity(port.width())?.scaled(port.admittance()),
        native.forms().1.clone(), native.forms().2.clone(), None,
    )
}
