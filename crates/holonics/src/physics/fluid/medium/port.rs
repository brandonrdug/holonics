//! **The pressure port: the medium joined to a bank at its boundary vertices** (the acoustic
//! medium driving a globe of resonators, the bridge to the ear).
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
//! boundary is a list of distinct vertices `v_0, …, v_(m−1)`; their nodes stand side by side
//! ([`nodes_holon`], ports `a_0, b_0, a_1, b_1, …`). The pressure port `b_j` gives the pressure and
//! takes a flux, as a ring of the HNN field does; a bank's port `j` takes a force and gives a rate
//! ([`crate::holon::parametron::Parametron::holon_behind`], one port per boundary column), as a
//! contact does. Joined at equal efforts and opposite flows (`b_j ↔ j`, [`Gluing::at_ports`]), the
//! vertices' pressures drive the bank and the bank's port rates are the fluxes the vertices lose: a
//! globe of Helmholtz resonators on the medium. A bank with one port at one vertex is the single
//! resonator.
//!
//! [proved-derived; implemented-exact] **The Holarchy's advance is the joint advance of its parts.**
//! In the divergence shear each boundary vertex's update is `q_j⁺ − q_j = h(inflow_j + a_j + s_j)`
//! with the port's flux `s_j` unknown (`a_j` an arrival injected there). The Holarchy
//! `(N_(v_0) ⊔ … ⊔ N_(v_(m−1))) ⋈ bank` ([`Holon::interconnect`]) is advanced by its own
//! [`ReferenceHolon`] midpoint under the inflows, read through the declared checker
//! ([`check_declared_advance`], G14: the word continued is the checker's issue); its parts are then
//! checked: the bank alone, driven by the midpoint pressures `p̄_j` (its own checked advance), reaches
//! the Holarchy's bank state, and the wave chain's node update with the sources `s_j = −(the bank's
//! port rate j)` reaches the Holarchy's pressures. Both are exact equalities, refused otherwise. The
//! solve is the boundary's and the bank's own: local to the boundary and the bank.
//!
//! [definition] **The loaded ring is refused by the Holarchy owner** (`holarchy`, "joining loaded
//! quartic elements"): its quartic relation is not retained through a join yet (the endgame's G2).
//! The linear bank joins.

use num_traits::{One, Zero};

use crate::holarchy::Gluing;
use crate::holon::conformance::{CheckedAdvance, check_declared_advance};
use crate::holon::dirac::DiracStructure;
use crate::holon::element::ResistiveRelation;
use crate::holon::law::{ReferenceHolon, Scheme};
use crate::holon::{Holon, HolonError, HolonState, PortCounts, PortHolon};
use crate::physics::wave::WaveState;
use crate::ratio::linear::ExactRatMatrix;
use crate::ratio::linear::inertia::SymmetricForm;
use crate::ratio::linear::vector::{matrix, scale, sub};
use crate::ratio::{Rat, integer};

use super::super::FluidError;
use super::{Fibre, FluidMedium};

/// [definition] **A bank joined to the medium at its boundary vertices' pressure ports**: the
/// boundary, the law of the Holarchy `(⊔_j N_(v_j)) ⋈ bank` and the bank's own law, both at the
/// medium's tick.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PressurePort {
    vertices: Vec<usize>,
    whole: ReferenceHolon,
    bank: ReferenceHolon,
}

/// The port's joint motion over one divergence shear.
pub(super) struct PortMotion {
    /// The flux the bank returns to each fibred vertex (nonzero only on the boundary).
    pub(super) source: Vec<Rat>,
    /// The boundary vertices' pressures the Holarchy reached, in boundary order.
    pub(super) pressures: Vec<Rat>,
    /// The bank's own checked advance under the boundary's midpoint pressures.
    pub(super) bank: CheckedAdvance,
}

impl PressurePort {
    /// [definition] **Join a bank to boundary vertices** through [`Holon::interconnect`]; the
    /// Holarchy's typed refusal is returned as it is and first (a loaded ring is refused there). The
    /// medium must carry one real field, the vertices must be distinct vertices of the torus, and the
    /// joined whole must keep exactly the vertices' inflow ports, so the bank declares one port per
    /// vertex.
    pub fn attach(
        medium: &FluidMedium,
        vertices: Vec<usize>,
        bank: Holon,
    ) -> Result<Self, FluidError> {
        if medium.fibre() != Fibre::Real {
            return Err(FluidError::Holon(HolonError::Unsupported {
                what: "a pressure port on the complex fibre",
                reason: "the bank is joined to one real pressure",
            }));
        }
        let v = medium.torus().vertices();
        if let Some(outside) = vertices.iter().find(|vertex| **vertex >= v) {
            return Err(FluidError::Shape {
                what: "a boundary vertex",
                expected: v,
                found: *outside,
            });
        }
        for (index, vertex) in vertices.iter().enumerate() {
            if vertices[..index].contains(vertex) {
                return Err(FluidError::Holon(HolonError::PortJoinedTwice { port: *vertex }));
            }
        }
        let m = vertices.len();
        let nodes = nodes_holon(medium.material().bulk(), m)?;
        let gluing = Gluing::at_ports((0..m).map(|j| (2 * j + 1, j)).collect())?;
        let holarchy = nodes
            .interconnect(&bank, &gluing)
            .map_err(HolonError::from)?;
        let external = holarchy.whole().counts().external;
        if external != m {
            return Err(FluidError::Shape {
                what: "the joined whole's ports (the boundary's inflows alone)",
                expected: m,
                found: external,
            });
        }
        let h = medium.tick_length().clone();
        Ok(Self {
            vertices,
            whole: ReferenceHolon::new(holarchy.whole().clone(), h.clone(), Scheme::Midpoint)?,
            bank: ReferenceHolon::new(bank, h, Scheme::Midpoint)?,
        })
    }

    /// [definition; agent-inferred, October 11] **The same boundary joined to a successor bank** (a
    /// deposit's): the Holarchy is joined again, so its whole is the successor's, never patched.
    pub fn with_bank(&self, medium: &FluidMedium, bank: Holon) -> Result<Self, FluidError> {
        Self::attach(medium, self.vertices.clone(), bank)
    }

    /// The boundary vertices, in port order.
    pub fn vertices(&self) -> &[usize] {
        &self.vertices
    }

    /// The bank's own law.
    pub fn bank_law(&self) -> &ReferenceHolon {
        &self.bank
    }

    /// The Holarchy's law.
    pub fn whole_law(&self) -> &ReferenceHolon {
        &self.whole
    }

    /// [proved-derived; implemented-exact] **The port's joint motion over the divergence shear**
    /// of a shear tick starting at `before` (whose pressure shear this reads): the junctions' inflow
    /// after the pressure shear plus the arrival injected at each boundary vertex, the Holarchy's
    /// checked advance under it, and the parts' equality with it (module doc).
    pub(super) fn advance(
        &self,
        medium: &FluidMedium,
        before: &WaveState,
        bank: &HolonState,
        arrival: &[Rat],
    ) -> Result<PortMotion, FluidError> {
        let k = medium.material().bulk();
        let h = medium.tick_length();
        let incidence = medium.chain().incidence();
        let velocity = sub(
            before.current(),
            &scale(
                &(h / medium.material().density()),
                &incidence.grad(before.voltage())?,
            ),
        );
        let inflow = incidence.div(&velocity)?;
        let inputs: Vec<Rat> = self
            .vertices
            .iter()
            .map(|vertex| &inflow[*vertex] + &arrival[*vertex])
            .collect();
        let condensed: Vec<Rat> = self
            .vertices
            .iter()
            .map(|vertex| &before.voltage()[*vertex] / k)
            .collect();
        let mut configuration = condensed.clone();
        configuration.extend(bank.configuration.iter().cloned());
        let joint = check_declared_advance(
            &self.whole,
            &HolonState::at(configuration, bank.commit),
            &inputs,
        )?;
        if !joint.balance().is_exact() {
            return Err(conformance("the Holarchy's midpoint balance is exact"));
        }
        let m = self.vertices.len();
        let reached = &joint.reached().configuration;
        let midpoints: Vec<Rat> = condensed
            .iter()
            .zip(&reached[..m])
            .map(|(before, after)| k * (before + after) / integer(2))
            .collect();
        let own = check_declared_advance(&self.bank, bank, &midpoints)?;
        if own.reached().configuration[..] != reached[m..] {
            return Err(conformance(
                "the bank driven by the midpoint pressures reaches the Holarchy's bank state",
            ));
        }
        let rates = self.bank.kinds(&own.declared().advance)?.external.flow().to_vec();
        let mut source = vec![Rat::zero(); medium.torus().vertices()];
        for (vertex, rate) in self.vertices.iter().zip(&rates) {
            source[*vertex] = -rate.clone();
        }
        Ok(PortMotion {
            source,
            pressures: reached[..m].iter().map(|q| k * q).collect(),
            bank: own,
        })
    }
}

fn conformance(what: &'static str) -> FluidError {
    FluidError::Holon(HolonError::ConformanceFailed { what })
}

/// [definition] **The boundary's node Holons side by side** (module doc): storage `K` on each
/// `q_j = p_j/K`, and for each vertex an inflow port `a_j` (effort in, pressure out) and a pressure
/// port `b_j` (pressure out, flux in), ports ordered `a_0, b_0, a_1, b_1, …`.
fn nodes_holon(bulk: &Rat, m: usize) -> Result<Holon, FluidError> {
    let total = 3 * m;
    let (inflow, pressure) = (|j: usize| m + 2 * j, |j: usize| m + 2 * j + 1);
    let flow = matrix(total, total, |row, column| {
        let (j, kind) = (row / 3, row % 3);
        match kind {
            0 if column == j || column == pressure(j) => Rat::one(),
            1 if column == inflow(j) => Rat::one(),
            _ => Rat::zero(),
        }
    })?;
    let effort = matrix(total, total, |row, column| {
        let (j, kind) = (row / 3, row % 3);
        match kind {
            0 if column == inflow(j) => Rat::one(),
            1 | 2 if column == j => -Rat::one(),
            2 if column == pressure(j) => Rat::one(),
            _ => Rat::zero(),
        }
    })?;
    let storage = SymmetricForm::from_rows(
        ExactRatMatrix::identity(m)?.scaled(bulk).to_rows(),
    )
    .map_err(HolonError::from)?;
    Ok(Holon::new(PortHolon::new(
        DiracStructure::kernel_form(&flow, &effort)?,
        PortCounts {
            storage: m,
            resistive: 0,
            external: 2 * m,
            active: 0,
        },
        storage,
        ResistiveRelation::new(ExactRatMatrix::zero(0, 0)?)?,
    )?)?)
}
