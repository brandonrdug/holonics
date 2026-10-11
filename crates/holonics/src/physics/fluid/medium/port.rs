//! **The pressure port: the medium joined to a ring at a vertex** (the acoustic medium driving a
//! resonator, the bridge to the ear).
//!
//! [definition] A vertex of the medium is a storage of the pressure: the node Holon `N_v` on the
//! condensation `q = p/K` (storage `K`, effort `p`) with two ports,
//!
//! ```text
//! f_S + e_a + f_b = 0     q̇ = e_a + f_b: the junctions' net inflow (given) and the port's inflow
//! f_a − e_S = 0           the inflow port returns the pressure
//! e_b − e_S = 0           the pressure port's effort is the pressure
//! ```
//!
//! power-neutral (`⟨e_S, f_S⟩ + e_a f_a + e_b f_b = 0`) and certified Dirac by its kernel form. The
//! pressure port `b` gives the pressure and takes a flux, as a ring of the HNN field does; a
//! parametron ring's port takes a force and gives its rate ([`crate::holon::parametron::Parametron::holon`]),
//! as a contact does. Joined at equal efforts and opposite flows ([`Gluing::at_ports`]), the
//! vertex's pressure drives the ring and the ring's rate is the flux the vertex loses: a Helmholtz
//! resonator (neck inertance `C`, cavity stiffness `K_r`) on the medium.
//!
//! [proved-derived; implemented-exact] **The Holarchy's advance is the joint advance of its parts.**
//! In the divergence shear the vertex's update is `q⁺ − q = h(inflow + s)` with the port's flux `s`
//! unknown. The Holarchy `N_v ⋈ ring` ([`Holon::interconnect`]) is advanced by its own
//! [`ReferenceHolon`] midpoint under the junctions' inflow; its parts are then checked: the ring
//! alone, driven by the midpoint pressure `p̄_v`, reaches the Holarchy's ring state, and the wave
//! chain's node update with the source `s = −(the ring's rate)` reaches the Holarchy's pressure.
//! Both are exact equalities, refused otherwise. The solve is the vertex's and the ring's own:
//! local, one hop.
//!
//! [definition] **The loaded ring is refused by the Holarchy owner** (`holarchy`, "joining loaded
//! quartic elements"): its quartic relation is not retained through a join yet (the endgame's G2).
//! The linear ring joins.

use num_traits::{One, Zero};

use crate::holarchy::Gluing;
use crate::holon::dirac::DiracStructure;
use crate::holon::element::ResistiveRelation;
use crate::holon::law::{Advance, HolonLaw, ReferenceHolon, Scheme};
use crate::holon::{Holon, HolonError, HolonState, PortCounts, PortHolon};
use crate::physics::wave::WaveState;
use crate::ratio::linear::ExactRatMatrix;
use crate::ratio::linear::inertia::SymmetricForm;
use crate::ratio::linear::vector::{scale, sub};
use crate::ratio::{Rat, integer};

use super::super::FluidError;
use super::{Fibre, FluidMedium};

/// [definition] **A ring joined to the medium at a vertex's pressure port**: the vertex, the law of
/// the Holarchy `N_v ⋈ ring` and the ring's own law, both at the medium's tick.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PressurePort {
    vertex: usize,
    whole: ReferenceHolon,
    ring: ReferenceHolon,
}

/// The port's joint motion over one divergence shear.
pub(super) struct PortMotion {
    /// The flux the ring returns to each fibred vertex (nonzero only at the port's vertex).
    pub(super) source: Vec<Rat>,
    /// The vertex's pressure the Holarchy reached.
    pub(super) pressure: Rat,
    /// The ring's own advance under the midpoint pressure.
    pub(super) ring: Advance,
}

impl PressurePort {
    /// [definition] **Join a ring to a vertex** through [`Holon::interconnect`]; the Holarchy's typed
    /// refusal is returned as it is (a loaded ring is refused there). The medium must carry one real
    /// field, and the joined whole must keep exactly the vertex's inflow port, so the ring declares
    /// one port.
    pub fn attach(medium: &FluidMedium, vertex: usize, ring: Holon) -> Result<Self, FluidError> {
        if medium.fibre() != Fibre::Real {
            return Err(FluidError::Holon(HolonError::Unsupported {
                what: "a pressure port on the complex fibre",
                reason: "the ring is joined to one real pressure",
            }));
        }
        if vertex >= medium.torus().vertices() {
            return Err(FluidError::Shape {
                what: "the port's vertex",
                expected: medium.torus().vertices(),
                found: vertex,
            });
        }
        let node = node_holon(medium.material().bulk())?;
        let holarchy = node
            .interconnect(&ring, &Gluing::at_ports(vec![(1, 0)])?)
            .map_err(HolonError::from)?;
        let external = holarchy.whole().counts().external;
        if external != 1 {
            return Err(FluidError::Shape {
                what: "the joined whole's ports (the vertex's inflow alone)",
                expected: 1,
                found: external,
            });
        }
        let h = medium.tick_length().clone();
        Ok(Self {
            vertex,
            whole: ReferenceHolon::new(holarchy.whole().clone(), h.clone(), Scheme::Midpoint)?,
            ring: ReferenceHolon::new(ring, h, Scheme::Midpoint)?,
        })
    }

    pub fn vertex(&self) -> usize {
        self.vertex
    }

    /// The ring's own law.
    pub fn ring_law(&self) -> &ReferenceHolon {
        &self.ring
    }

    /// [proved-derived; implemented-exact] **The port's joint motion over the divergence shear**
    /// of a shear tick starting at `after`: the junctions' inflow after the pressure shear, the
    /// Holarchy's advance under it, and the parts' equality with it (module doc).
    pub(super) fn advance(
        &self,
        medium: &FluidMedium,
        after: &WaveState,
        ring: &HolonState,
    ) -> Result<PortMotion, FluidError> {
        let k = medium.material().bulk();
        let h = medium.tick_length();
        let incidence = medium.chain().incidence();
        let velocity = sub(
            after.current(),
            &scale(
                &(h / medium.material().density()),
                &incidence.grad(after.voltage())?,
            ),
        );
        let inflow = incidence.div(&velocity)?[self.vertex].clone();
        let q = &after.voltage()[self.vertex] / k;
        let mut configuration = vec![q.clone()];
        configuration.extend(ring.configuration.iter().cloned());
        let joint = self
            .whole
            .advance(&HolonState::at(configuration, ring.commit), &[inflow])?;
        if !joint.balance.is_exact() {
            return Err(conformance("the Holarchy's midpoint balance is exact"));
        }
        let reached = &joint.state.configuration[0];
        let midpoint = k * (&q + reached) / integer(2);
        let own = self.ring.advance(ring, &[midpoint])?;
        if own.state.configuration != joint.state.configuration[1..] {
            return Err(conformance(
                "the ring driven by the midpoint pressure reaches the Holarchy's ring state",
            ));
        }
        let rate = self.ring.kinds(&own)?.external.flow()[0].clone();
        let mut source = vec![Rat::zero(); medium.torus().vertices()];
        source[self.vertex] = -rate;
        Ok(PortMotion {
            source,
            pressure: k * reached,
            ring: own,
        })
    }
}

fn conformance(what: &'static str) -> FluidError {
    FluidError::Holon(HolonError::ConformanceFailed { what })
}

/// [definition] **The vertex's node Holon** `N_v` (module doc): storage `K` on `q = p/K`, an inflow
/// port `a` (effort in, pressure out) and a pressure port `b` (pressure out, flux in).
fn node_holon(bulk: &Rat) -> Result<Holon, FluidError> {
    let one = Rat::one();
    let zero = Rat::zero;
    let flow = ExactRatMatrix::new(vec![
        vec![one.clone(), zero(), one.clone()],
        vec![zero(), one.clone(), zero()],
        vec![zero(), zero(), zero()],
    ])?;
    let effort = ExactRatMatrix::new(vec![
        vec![zero(), one.clone(), zero()],
        vec![-one.clone(), zero(), zero()],
        vec![-one.clone(), zero(), one],
    ])?;
    let storage = SymmetricForm::from_rows(vec![vec![bulk.clone()]]).map_err(HolonError::from)?;
    Ok(Holon::new(PortHolon::new(
        DiracStructure::kernel_form(&flow, &effort)?,
        PortCounts {
            storage: 1,
            resistive: 0,
            external: 2,
            active: 0,
        },
        storage,
        ResistiveRelation::new(ExactRatMatrix::zero(0, 0)?)?,
    )?)?)
}
