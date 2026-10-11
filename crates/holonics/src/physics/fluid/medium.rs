//! **The fluid medium executing as a Holon** (the library endgame's L6; #73, #63, #74).
//!
//! [definition] The medium lives on a periodic cubical complex ([`CubicalTorus`]): the pressure
//! `p` on vertices, the velocity coholon `u = α` on edges, its vorticity `dα = ∂₂ᵀα` on faces. Its
//! declared constitution ([`FluidMaterial`]) is the bulk modulus `K = ρ₀c²` (the pressure stored as
//! a wave, `½p²/K`), the rest density `ρ₀` (the kinetic storage `½ρ₀u²`) and the kinematic
//! viscosity `ν ≥ 0`. In the electric chart it is exactly the wave chain's telegrapher medium
//! ([`crate::physics::wave::WaveChain`]) on the complex's 1-skeleton: node capacitance `1/K`,
//! junction inductance `ρ₀`, voltage `p`, current `u`, with no leakage. The continuous law at a cut
//! is the Holon `ẋ = (J_ac + J_adv(cut) − R + L(cut)) Q x`:
//!
//! ```text
//! continuity   ṗ/K = ∂₁u − div(s u*)                 s = p/K the condensation, u* the advector
//! momentum     ρ₀u̇ = −dp − ρ₀ (dα)* × u − μ ∂₂∂₂ᵀu    μ = ρ₀ν, the Lamb cross-current i_u dα
//! ```
//!
//! [definition; agent-inferred] **The clock turns through the couplings, one per tick.** A turn of
//! the medium's clock is `S = 1 + C_T + C_F` ticks and spans the duration `h`; the tick at clock `t`
//! executes the coupling of phase `t mod S` ([`Phase`]), every operand fixed at that tick's cut (the
//! vorticity `(dα)*` and the advector `u* = u` read at its start, as the HNN word's operands are,
//! `hnn::propagation`), and each coupling runs over `h`:
//!
//! 1. **[`Phase::Shears`]**: the pressure shear `ρ₀(u⁺ − u) = −h dp` and the divergence shear
//!    `(p⁺ − p)/K = h ∂₁u⁺`, the wave chain's staggered tick ([`WaveChain::propagate`]): two free
//!    falls whose velocity change is an exact gradient and whose pressure change an exact divergence.
//! 2. **[`Phase::Transport`]** of one edge colour ([`CubicalTorus::edge_colours`]): each edge the
//!    exact midpoint of its own two-vertex Holon (`ReferenceHolon`, [`Scheme::Midpoint`]), the
//!    centred conservative flux `F_e = u*_e (s_tail + s_head)/2` split into its skew part (in `J`)
//!    and its non-skew remainder `−½(div u*) s` (an active relation, booked as the **divergence
//!    work**), on the time-centred pressure `p − c_p`, `c_p = (hK/2) ∂₁u`.
//! 3. **[`Phase::Faces`]** of one face colour ([`CubicalTorus::face_colours`]): each face the exact
//!    midpoint of its own Holon on its (bottom, top, left, right) edges, the Lamb turn `u̇ = W(ω*)u`,
//!    `W(ω) = (ω/4)[[0,0,1,1],[0,0,1,1],[−1,−1,0,0],[−1,−1,0,0]]` (skew: no work, and the face's own
//!    circulation unchanged), and the viscous resistance `R_F = ν b bᵀ` along the boundary chain
//!    `b = ∂₂e_F` (PSD: its heat is `μ ω̄²`, the heat the thermal port receives).
//!
//! [proved-derived; implemented-exact] **The balance closes in the staggered energy every tick.**
//! The wave chain's energy is `E_s = ½|p|²/K + ½ρ₀|u|² − (h/2)⟨u, dp⟩` (Lean
//! `Physics/Wave/Energy.energy`), the scheme's norm under the strict Courant condition. At fixed
//! `u` it is a completed square, `E_s = ½|p − c_p|²/K + g(u)`, so a transport tick changes `E_s` by
//! exactly its blocks' midpoint balance (the booked divergence work); the shears change it by the
//! wave chain's exact balance (zero without a source; Lean `Physics/Wave/Energy.energy_balance`);
//! and a face tick changes it by its blocks' balance (`−` the viscous heat; the turn does no work)
//! plus the **staggering work** `−(h/2)⟨Δu, dp⟩`, booked as the scheme's own term
//! ([`EnergyBalance::discretization_defect`]). The viscous part of `Δu` lies in the range of `∂₂`,
//! so only the turn's divergence pairs with the pressure there. [`EnergyBalance::closed`] computes
//! `E_s(next) − E_s(state)` directly and its residual against these terms; the tests read it zero.
//!
//! [definition; agent-inferred] **Why this motion, and not one global midpoint.** Each choice with
//! its reason, read on the mathematics and measured where the tests say so:
//! - **The whole-complex midpoint is a global solve.** Eliminating the velocity from the Cayley
//!   step of `J_ac` leaves `(I + (h/2)² K ρ₀⁻¹ Δ₀) p⁺ = …`, a screened Poisson solve whose inverse is
//!   dense: one midpoint tick of a pressure pulse reaches every vertex of the torus (measured through
//!   [`WaveChain::holon`]). It breaks the HNN's local-solve law (THE_MACHINE, "The HNN's solves")
//!   and has no causal cone. It stays the reference Holon's motion, not the medium's executed tick.
//! - **A colour splitting of the midpoint into contact blocks is local but breaks `d`.** One edge
//!   colour's velocity change is `−h D_c p̄`, not a gradient: on a face it pairs to the mixed second
//!   difference of `p̄`, so pressure would make vorticity, and neither momentum nor Kelvin's
//!   circulation would survive the acoustic part. The staggered shears keep `d` and `∂` exact: the
//!   acoustic tick conserves mass, momentum, every cycle's circulation and the helicity exactly.
//! - **One coupling per tick keeps the cone exactly one hop.** Within one tick a change supported
//!   in graph distance `t` of a vertex stays within `t + 1` (the tests check vertices and both ends
//!   of every edge, on a vortical, compressed background). Two hop-moving couplings in one tick
//!   chain two hops (measured on the earlier design: a transport colour then the next, or a face turn
//!   after the pressure shear).
//! - **The face turn is not centred.** Turning `u − (h/2ρ₀)dp` would conserve `E_s` exactly, but the
//!   centre carries the pressure of the vertex one hop away onto the far edge of the face, two hops
//!   in one tick. The cone governs; the staggering work is booked instead. The transport's centre
//!   `(hK/2)∂₁u` lives on the vertices of the velocity's own edges, so centring it costs no hop.
//!
//! [definition] **Booked, never hidden** (Codex's review, October 11):
//! - The compressible transport's non-skew part is the **divergence work**, booked with its exact
//!   value. Skewness of the transport holds only under `div u* = 0` (`fluid.advection-skew`); this
//!   medium does not assume it.
//! - **Ideal flow** (`ν = 0`) conserves `E_s` exactly on its shear ticks; its transport ticks change
//!   it by exactly the divergence work and its face ticks by exactly the staggering work. Neither is
//!   claimed zero.
//! - **The complex fluid** `U = a + ib` ([`Fibre::Complex`]) keeps the signed exchange
//!   `2⟨a, B(b,b)⟩` of `fluid.complex-euler`: the face block's frozen complex Lamb operator
//!   `[[W_a, −W_b], [W_b, W_a]]` has the skew part `diag(W_a, W_a)` and the symmetric, indefinite
//!   part `[[0, −W_b], [W_b, 0]]`, an active relation whose declared power the block computes
//!   through [`super::complex::energy_exchange`] (the consumer equation `active = h ρ₀ ⟨ȳ, Mȳ⟩`),
//!   distinct from MHD's cancelling sign and from one real field's Fourier chart.
//!
//! [definition] **The readings belong to their receivers.** Mass `Σ_v p_v` (exact every tick),
//! Kelvin's circulation `⟨u♭ | γ⟩` on a declared cycle with its change as the series Lamb +
//! viscous + pressure (the last exactly zero on a cycle), and in three dimensions the helicity
//! `⟨α, dα⟩` through the cubical cup product ([`CubicalTorus::helicity`]), which the shears leave
//! unchanged (they add an exact form) and the face ticks do not conserve.
//!
//! [open] Named missing terms, each by its measurement or its owner:
//! - **the carrier.** Every operand-dependent tick composes rational solves whose coefficients are
//!   the state's own, so the exact carrier's digits grow with the ticks (measured in the record); a
//!   long run needs the medium's charted solves on a declared lattice with their certified residual,
//!   as the HNN word has (`hnn::chart`), which is not built here;
//! - **the Bernoulli head.** The stored pressure is the head `p + ½ρ₀|u|²` read through the
//!   constitution `p = K s`; the static pressure needs the cubic storage `½s|u|²`, and its frozen
//!   form `−d K(u*)u` couples an edge to the stars of its two ends, outside these blocks;
//! - **the bulk viscous part** `(2μ + λ)|δα|²` of the Newtonian heat (`fluid.newtonian-power`):
//!   `R = ν d*d` dissipates `μ|dα|²`, which equals the Newtonian heat on a periodic complex only
//!   where `div u = 0`;
//! - **the return at the frozen advector.** The full law exposes no adjoint. Any return of its
//!   transport or face ticks at a frozen advector omits `B(δu, ·)` and its finite cross term
//!   `B(δu, δv)`, which stay named, not computed (recovery material: `exact_linear/bilinear.rs` at
//!   `13f8c734`, whose `BilinearOperator::differential` kept both input variations and named the
//!   mixed product the finite remainder). The **acoustic law** ([`Couplings::Acoustic`]) is linear,
//!   and its exact transpose, the boundary port's included, is the cross-medium passage's return
//!   ([`passage`], with its finite cross term computed); the transport it omits is this item;
//! - **the incompressible reading** through the Hodge projection (`fluid.pressure-elimination`)
//!   needs the inverse of `δd` on the nonconstant vertex range, a global solve, so it is a
//!   receiver's reading with its own square and residual, not built here and not inherited by the
//!   medium.
//!
//! | Lean | Rust |
//! |---|---|
//! | `Physics/Wave/Energy.energy`, `energy_balance` (general incidence) | [`Phase::Shears`] through [`WaveChain::propagate`] |
//! | `Holon/Law.advance_law`, `Holon/Element.midpoint_balance` | [`Phase::Transport`], [`Phase::Faces`] blocks through [`ReferenceHolon`] |
//! | `Physics/Fluid/ComplexFluid.complex_energy_exchange` | [`Fibre::Complex`] face blocks through [`super::complex::energy_exchange`] |
//! | `Physics/Thermal/ViscousPort.ViscousWork.ofFluid` | [`FluidTick::heat`] |
//! | owed (#62): the completed square, the staggering work, the one-hop cone on the torus, the cup product's Leibniz rule and gauge invariance | [`FluidMedium::tick`], [`CubicalTorus::helicity`] |
//! | owed (#62): the acoustic law is the full law's motion on exact-gradient flows less the transport `B(u, s)` | [`FluidMedium::acoustic`], [`Couplings`] |
//! | owed (#62): the boundary port's joint midpoint equals its parts' (the bank at the midpoint pressures, the node update at the bank's fluxes) | [`FluidMedium::tick_with_port`], [`PressurePort`] |
//! | owed (#62): the passage's finite return identity and the news as the forced passage | [`passage::CrossMediumPassage`] |

pub mod passage;
pub mod port;
pub mod torus;

#[cfg(test)]
mod tests;

pub use passage::{
    Arrival, Bank, Continuation, Covector, CrossMediumPassage, DepositReading, FiniteReturn,
    ModeReader, ModeReading, Perception, Probe, ReceivingFamily, Release, TickReading,
};
pub use port::PressurePort;
pub use torus::CubicalTorus;

use num_traits::{One, Signed, Zero};

use crate::holon::element::ActiveRelation;
use crate::holon::law::{EnergyBalance, HolonLaw, ReferenceHolon, Scheme};
use crate::holon::{Holon, HolonError, HolonState, PortHolon};
use crate::physics::wave::{Propagation, WaveBalance, WaveChain, WaveMaterial, WaveState};
use crate::ratio::linear::inertia::SymmetricForm;
use crate::ratio::linear::vector::{add, at, dot, matrix, scale, sub};
use crate::ratio::linear::{ExactLinearError, ExactRatMatrix};
use crate::ratio::{Rat, integer};

use super::FluidError;
use super::complex::energy_exchange;
use super::control_volume::{ViscousHeat, circulation};
use torus::{FACE_BOUNDARY, FACE_EDGES, face_circulation};

/// [definition] **The fibre of the medium's values**: one real field, or the complex field
/// `U = a + ib` carried as its two real parts side by side (`a` first).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fibre {
    Real,
    Complex,
}

impl Fibre {
    /// The number of real components.
    pub fn width(self) -> usize {
        match self {
            Self::Real => 1,
            Self::Complex => 2,
        }
    }
}

/// [definition] **The coupling a tick executes**: the residue of the clock modulo the turn's
/// `S = 1 + C_T + C_F` ticks, in the order shears, transport colours, face colours.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Phase {
    Shears,
    Transport(usize),
    Faces(usize),
}

/// [definition; agent-inferred, October 11; the cross-medium record] **The couplings a medium's
/// clock turns through**: all of them (the shears, the transport colours and the face colours), or
/// its **acoustic law** alone, the shears, every tick. The acoustic law is the medium's linear law
/// at rest: `ṗ/K = ∂₁u`, `ρ₀u̇ = −dp`, the wave chain's staggered tick on the complex's 1-skeleton.
/// It declares what it omits: the transport of the condensation by the velocity, `div(s u)`, which is
/// bilinear (`B(u, s)`), and the face couplings (the Lamb turn `(dα)* × u`, bilinear, and the viscous
/// resistance along `∂₂`). On a flow whose velocity is an exact gradient (a pressure arrival from rest
/// with divergence sources only: the shears add exact gradients) the face couplings act on zero
/// vorticity and move nothing, so on that subspace the omitted term is the transport alone; it is
/// open and named, never approximated inside a return ([`FluidMedium::acoustic`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Couplings {
    Full,
    Acoustic,
}

/// [definition] **The fluid's declared constitution**: bulk modulus `K = ρ₀c² > 0`, rest density
/// `ρ₀ > 0`, kinematic viscosity `ν ≥ 0`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FluidMaterial {
    bulk: Rat,
    density: Rat,
    viscosity: Rat,
}

impl FluidMaterial {
    pub fn new(bulk: Rat, density: Rat, viscosity: Rat) -> Result<Self, FluidError> {
        if !bulk.is_positive() {
            return Err(FluidError::NotPositive {
                what: "the bulk modulus",
            });
        }
        if !density.is_positive() {
            return Err(FluidError::NotPositive {
                what: "the rest density",
            });
        }
        if viscosity.is_negative() {
            return Err(FluidError::Holon(HolonError::Negative {
                what: "the kinematic viscosity",
                value: viscosity,
            }));
        }
        Ok(Self {
            bulk,
            density,
            viscosity,
        })
    }

    pub fn bulk(&self) -> &Rat {
        &self.bulk
    }

    pub fn density(&self) -> &Rat {
        &self.density
    }

    pub fn viscosity(&self) -> &Rat {
        &self.viscosity
    }
}

/// [definition] **A point of the medium**: the pressure and the velocity in the wave chain's
/// staggered state (fibred), with the medium's clock count. Only the current point is retained.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FluidState {
    wave: WaveState,
    clock: u64,
}

impl FluidState {
    /// A point at clock zero: `pressure` on the fibred vertices, `velocity` on the fibred edges.
    pub fn new(pressure: Vec<Rat>, velocity: Vec<Rat>) -> Self {
        Self::at(pressure, velocity, 0)
    }

    /// A point at a declared clock count, whose residue names the next tick's coupling.
    pub fn at(pressure: Vec<Rat>, velocity: Vec<Rat>, clock: u64) -> Self {
        Self {
            wave: WaveState::new(pressure, velocity),
            clock,
        }
    }

    pub fn pressure(&self) -> &[Rat] {
        self.wave.voltage()
    }

    pub fn velocity(&self) -> &[Rat] {
        self.wave.current()
    }

    pub fn clock(&self) -> u64 {
        self.clock
    }

    pub fn wave(&self) -> &WaveState {
        &self.wave
    }
}

/// [definition] **The velocity change of one tick, by its part** (fibred edge vectors): the Lamb
/// turn and the viscous resistance of a face tick, and the pressure shear. Their sum is the tick's
/// change.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VelocitySeries {
    pub lamb: Vec<Rat>,
    pub viscous: Vec<Rat>,
    pub pressure: Vec<Rat>,
}

/// [definition] **The pressure change of one tick, by its part** (fibred vertex vectors): the
/// transport of the condensation and the divergence shear. Their sum is the tick's change.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PressureSeries {
    pub transport: Vec<Rat>,
    pub divergence: Vec<Rat>,
}

/// [definition] **The shears' series**: the pressure storage's change in the divergence shear,
/// which is the pressure work `−h⟨p̄, div u⁺⟩` (plus a source's), the kinetic storage's change in the
/// pressure shear, `−h⟨ū, dp⟩`, and the change of the staggered cross term `−(h/2)⟨u, dp⟩`; their
/// sum is the wave chain's stored change. Zero on the other phases.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AcousticSeries {
    pub wave: Option<WaveBalance>,
    pub pressure_work: Rat,
    pub kinetic_work: Rat,
    pub cross: Rat,
}

/// [definition] **The receipt of one tick**: the next point, the balance in the staggered energy
/// with its residual computed, and the series that compose it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FluidTick {
    pub next: FluidState,
    pub phase: Phase,
    /// `stored_change = E_s(next) − E_s(state)`; `dissipated` the viscous heat; `port` a source's
    /// power; `active` the divergence work plus the complex exchange; `discretization_defect` the
    /// face tick's staggering work.
    pub balance: EnergyBalance,
    /// The viscous heat as the rate the thermal port receives over the tick's duration `h`.
    pub heat: ViscousHeat,
    /// The viscous heat face by face: `(face, h⟨f_R, R f_R⟩)`.
    pub face_heat: Vec<(usize, Rat)>,
    /// The transport's booked non-skew work.
    pub divergence_work: Rat,
    /// The complex Lamb operator's signed exchange; zero on the real fibre.
    pub exchange: Rat,
    pub acoustic: AcousticSeries,
    pub velocity: VelocitySeries,
    pub pressure: PressureSeries,
}

/// [definition] **The fluid medium**: the torus, its constitution, its fibre, the duration `h` of
/// one turn of its clock, and the wave chain that carries its shears.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FluidMedium {
    torus: CubicalTorus,
    material: FluidMaterial,
    fibre: Fibre,
    tick: Rat,
    chain: WaveChain,
    face_colours: Vec<Vec<usize>>,
    edge_colours: Vec<Vec<usize>>,
    couplings: Couplings,
}

/// [definition; agent-inferred, October 11; the cross-medium record] **One tick of the medium with
/// its boundary port**: the medium's receipt (its `port` term the power of every source, the bank's
/// fluxes and the arrival together), the bank's checked advance on a shear tick (G14: the word the
/// bank continues from is the checker's issue), and the power the arrival delivered at its vertices,
/// `h Σ_v a_v p̄_v`, so the bank's port power is the receipt's `port` less it.
#[derive(Debug)]
pub struct PortTick {
    pub tick: FluidTick,
    pub bank: Option<crate::holon::conformance::CheckedAdvance>,
    pub arrival: Rat,
}

/// One block's exact midpoint motion: the reached block state, its balance and its midpoint.
struct BlockMotion {
    next: Vec<Rat>,
    balance: EnergyBalance,
    midpoint: Vec<Rat>,
}

/// The face's Lamb pattern `S` on (bottom, top, left, right): `W(ω) = (ω/4) S`.
const LAMB: [[i64; FACE_EDGES]; FACE_EDGES] =
    [[0, 0, 1, 1], [0, 0, 1, 1], [-1, -1, 0, 0], [-1, -1, 0, 0]];

impl FluidMedium {
    /// [definition] **The medium**, refused unless `h` satisfies the strict Courant condition
    /// `h² β < 4` of its wave chain (`β = 4 d K/ρ₀`), under which the staggered energy is a norm
    /// (Lean `Physics/Wave/Energy.energy_definite`).
    pub fn new(
        torus: CubicalTorus,
        material: FluidMaterial,
        fibre: Fibre,
        tick: Rat,
    ) -> Result<Self, FluidError> {
        let incidence = torus.incidence(fibre.width())?;
        let wave_material = WaveMaterial::uniform(
            &incidence,
            &material.bulk.recip(),
            &Rat::zero(),
            &material.density,
        )?;
        let chain = WaveChain::new(incidence, wave_material, tick.clone())?;
        let bound = &tick * &tick * chain.courant_bound();
        if bound >= integer(4) {
            return Err(FluidError::Courant { bound });
        }
        Ok(Self {
            face_colours: torus.face_colours(),
            edge_colours: torus.edge_colours(),
            torus,
            material,
            fibre,
            tick,
            chain,
            couplings: Couplings::Full,
        })
    }

    /// [definition; agent-inferred, October 11; the cross-medium record] **The medium under its
    /// acoustic law** ([`Couplings::Acoustic`]): every tick is the shears, so its turn is one tick
    /// and its motion is linear in the state. The Courant condition is the same.
    pub fn acoustic(
        torus: CubicalTorus,
        material: FluidMaterial,
        fibre: Fibre,
        tick: Rat,
    ) -> Result<Self, FluidError> {
        Ok(Self {
            couplings: Couplings::Acoustic,
            ..Self::new(torus, material, fibre, tick)?
        })
    }

    /// The couplings the clock turns through.
    pub fn couplings(&self) -> Couplings {
        self.couplings
    }

    pub fn torus(&self) -> &CubicalTorus {
        &self.torus
    }

    pub fn material(&self) -> &FluidMaterial {
        &self.material
    }

    pub fn fibre(&self) -> Fibre {
        self.fibre
    }

    /// The duration `h` of one turn of the clock, and of each coupling's motion.
    pub fn tick_length(&self) -> &Rat {
        &self.tick
    }

    /// The wave chain carrying the shears.
    pub fn chain(&self) -> &WaveChain {
        &self.chain
    }

    /// The ticks of one turn, `S = 1 + C_T + C_F`.
    pub fn turn(&self) -> u64 {
        match self.couplings {
            Couplings::Full => (1 + self.edge_colours.len() + self.face_colours.len()) as u64,
            Couplings::Acoustic => 1,
        }
    }

    /// [definition] **The coupling at a clock count**: the residue `t mod S`.
    pub fn phase(&self, clock: u64) -> Phase {
        if self.couplings == Couplings::Acoustic {
            return Phase::Shears;
        }
        let residue = (clock % self.turn()) as usize;
        let transport = self.edge_colours.len();
        if residue == 0 {
            Phase::Shears
        } else if residue <= transport {
            Phase::Transport(residue - 1)
        } else {
            Phase::Faces(residue - 1 - transport)
        }
    }

    /// [definition] **The staggered energy** `E_s` of a point (the wave chain's).
    pub fn energy(&self, state: &FluidState) -> Result<Rat, FluidError> {
        Ok(self.chain.energy(&state.wave)?)
    }

    /// [definition] **The mass reading** `Σ_v p_v` of each component (`K` times the total
    /// condensation).
    pub fn mass(&self, state: &FluidState) -> Vec<Rat> {
        state
            .pressure()
            .chunks(self.torus.vertices())
            .map(|component| component.iter().sum())
            .collect()
    }

    /// One component's edge values.
    pub fn velocity_component<'a>(&self, velocity: &'a [Rat], component: usize) -> &'a [Rat] {
        let e = self.torus.edges();
        &velocity[component * e..(component + 1) * e]
    }

    /// [definition] **Kelvin's circulation** `⟨u♭ | γ⟩` of one component on a declared 1-chain
    /// ([`circulation`]).
    pub fn circulation(
        &self,
        velocity: &[Rat],
        component: usize,
        cycle: &[Rat],
    ) -> Result<Rat, FluidError> {
        circulation(self.velocity_component(velocity, component), cycle)
    }

    /// [definition] **The helicity** `⟨α, dα⟩` of one component (three dimensions only).
    pub fn helicity(&self, velocity: &[Rat], component: usize) -> Result<Rat, FluidError> {
        self.torus
            .helicity(self.velocity_component(velocity, component))
    }

    fn check_state(&self, state: &FluidState) -> Result<(), FluidError> {
        let w = self.fibre.width();
        for (what, expected, found) in [
            (
                "fibred vertex pressures",
                w * self.torus.vertices(),
                state.pressure().len(),
            ),
            (
                "fibred edge velocities",
                w * self.torus.edges(),
                state.velocity().len(),
            ),
        ] {
            if expected != found {
                return Err(FluidError::Shape {
                    what,
                    expected,
                    found,
                });
            }
        }
        Ok(())
    }

    /// [proved-derived; implemented-exact] **One tick** of the medium alone: the coupling of its
    /// clock's phase, with no source.
    pub fn tick(&self, state: &FluidState) -> Result<FluidTick, FluidError> {
        self.check_state(state)?;
        match self.phase(state.clock) {
            Phase::Shears => {
                let silent = vec![Rat::zero(); self.fibre.width() * self.torus.vertices()];
                let propagation = self.chain.propagate(&state.wave, &silent)?;
                self.shears(state, propagation)
            }
            Phase::Transport(colour) => self.transport(state, colour),
            Phase::Faces(colour) => self.faces(state, colour),
        }
    }

    /// [proved-derived; implemented-exact] **One tick with a bank joined at its boundary**
    /// ([`PressurePort`]), with an arrival injected as node sources (`arrival`, one per fibred
    /// vertex). On a shear tick the boundary's divergence shear is solved by the Holarchy at the
    /// port and checked against its parts; the receipt's `port` term is the power of every source,
    /// the bank's checked advance (returned) carries the opposite of the bank's part, and
    /// [`PortTick::arrival`] the arrival's part. The other phases leave the bank where it is (its
    /// motion spans the turn's duration `h`, as each coupling's does) and refuse a nonzero arrival:
    /// a source acts in the divergence shear.
    pub fn tick_with_port(
        &self,
        state: &FluidState,
        port: &PressurePort,
        bank: &HolonState,
        arrival: &[Rat],
    ) -> Result<PortTick, FluidError> {
        self.check_state(state)?;
        if arrival.len() != self.torus.vertices() {
            return Err(FluidError::Shape {
                what: "an arrival's node sources",
                expected: self.torus.vertices(),
                found: arrival.len(),
            });
        }
        if self.phase(state.clock) != Phase::Shears {
            if arrival.iter().any(|a| !a.is_zero()) {
                return Err(FluidError::Holon(HolonError::Unsupported {
                    what: "an arrival off the shear tick",
                    reason: "a source acts in the divergence shear",
                }));
            }
            return Ok(PortTick {
                tick: self.tick(state)?,
                bank: None,
                arrival: Rat::zero(),
            });
        }
        let motion = port.advance(self, &state.wave, bank, arrival)?;
        let source = add(&motion.source, arrival);
        let propagation = self.chain.propagate(&state.wave, &source)?;
        for (vertex, pressure) in port.vertices().iter().zip(&motion.pressures) {
            if &propagation.next.voltage()[*vertex] != pressure {
                return Err(conformance(
                    "the wave chain's node update with the bank's fluxes reaches the Holarchy's pressures",
                ));
            }
        }
        let h = &self.tick;
        let delivered: Rat = arrival
            .iter()
            .enumerate()
            .filter(|(_, a)| !a.is_zero())
            .map(|(vertex, a)| {
                h * a * (&state.pressure()[vertex] + &propagation.next.voltage()[vertex])
                    / integer(2)
            })
            .sum();
        Ok(PortTick {
            tick: self.shears(state, propagation)?,
            bank: Some(motion.bank),
            arrival: delivered,
        })
    }

    /// The shears' receipt from the wave chain's propagation.
    fn shears(
        &self,
        state: &FluidState,
        propagation: Propagation,
    ) -> Result<FluidTick, FluidError> {
        if !propagation.balance.is_exact() {
            return Err(conformance(
                "the wave chain's shears close their staggered balance",
            ));
        }
        let h = &self.tick;
        let k = &self.material.bulk;
        let rho = &self.material.density;
        let incidence = self.chain.incidence();
        let next = &propagation.next;
        let half = Rat::one() / integer(2);
        let square = |x: &[Rat]| x.iter().map(|value| value * value).sum::<Rat>();
        let pressure_work = &half * (square(next.voltage()) - square(state.pressure())) / k;
        let kinetic_work = &half * rho * (square(next.current()) - square(state.velocity()));
        let cross_of = |wave: &WaveState| -> Result<Rat, FluidError> {
            Ok(-(h * &half) * dot(wave.current(), &incidence.grad(wave.voltage())?))
        };
        let cross = cross_of(next)? - cross_of(&state.wave)?;
        if &pressure_work + &kinetic_work + &cross != propagation.balance.stored_change {
            return Err(conformance(
                "the shears' series sums to the wave chain's stored change",
            ));
        }
        let w = self.fibre.width();
        let next_state = FluidState {
            wave: next.clone(),
            clock: state.clock + 1,
        };
        let balance = EnergyBalance::closed(
            self.energy(&next_state)? - self.energy(state)?,
            Rat::zero(),
            propagation.balance.source_power.clone(),
            Rat::zero(),
            Rat::zero(),
            Rat::zero(),
        );
        Ok(FluidTick {
            phase: Phase::Shears,
            balance,
            heat: ViscousHeat::over_tick(&Rat::zero(), h),
            face_heat: Vec::new(),
            divergence_work: Rat::zero(),
            exchange: Rat::zero(),
            velocity: VelocitySeries {
                lamb: vec![Rat::zero(); w * self.torus.edges()],
                viscous: vec![Rat::zero(); w * self.torus.edges()],
                pressure: sub(next.current(), state.velocity()),
            },
            pressure: PressureSeries {
                transport: vec![Rat::zero(); w * self.torus.vertices()],
                divergence: sub(next.voltage(), state.pressure()),
            },
            acoustic: AcousticSeries {
                wave: Some(propagation.balance),
                pressure_work,
                kinetic_work,
                cross,
            },
            next: next_state,
        })
    }

    /// One edge colour's transport blocks on the time-centred pressure `p − (hK/2)∂₁u`, the advector
    /// `u* = u` at the cut.
    fn transport(&self, state: &FluidState, colour: usize) -> Result<FluidTick, FluidError> {
        let (w, v, e) = (
            self.fibre.width(),
            self.torus.vertices(),
            self.torus.edges(),
        );
        let h = &self.tick;
        let k = &self.material.bulk;
        let (pressure, velocity) = (state.pressure(), state.velocity());
        let centre = scale(
            &(h * k / integer(2)),
            &self.chain.incidence().div(velocity)?,
        );
        let mut z = sub(pressure, &centre);
        let mut divergence_work = Rat::zero();
        let compliance = k.recip();
        for &edge in &self.edge_colours[colour] {
            let advector: Vec<Rat> = (0..w).map(|c| velocity[c * e + edge].clone()).collect();
            if advector.iter().all(Zero::is_zero) {
                continue;
            }
            let (tail, head) = self.torus.edge_ends(edge);
            let slots: Vec<usize> = (0..w).flat_map(|c| [c * v + tail, c * v + head]).collect();
            let operator = complexify(&advector, |u| {
                let half = u / integer(2);
                ExactRatMatrix::new(vec![
                    vec![-half.clone(), -half.clone()],
                    vec![half.clone(), half],
                ])
            })?;
            let block: Vec<Rat> = slots.iter().map(|slot| z[*slot].clone()).collect();
            let none = ExactRatMatrix::zero(slots.len(), slots.len())?;
            let motion = advance_block(&operator, &none, &compliance, h, &block)?;
            for (i, slot) in slots.iter().enumerate() {
                z[*slot] = motion.next[i].clone();
            }
            divergence_work += &motion.balance.active;
        }
        let next_pressure = add(&z, &centre);
        let next = FluidState {
            wave: WaveState::new(next_pressure.clone(), velocity.to_vec()),
            clock: state.clock + 1,
        };
        let balance = EnergyBalance::closed(
            self.energy(&next)? - self.energy(state)?,
            Rat::zero(),
            Rat::zero(),
            divergence_work.clone(),
            Rat::zero(),
            Rat::zero(),
        );
        Ok(FluidTick {
            phase: Phase::Transport(colour),
            balance,
            heat: ViscousHeat::over_tick(&Rat::zero(), h),
            face_heat: Vec::new(),
            divergence_work,
            exchange: Rat::zero(),
            velocity: VelocitySeries {
                lamb: vec![Rat::zero(); w * e],
                viscous: vec![Rat::zero(); w * e],
                pressure: vec![Rat::zero(); w * e],
            },
            pressure: PressureSeries {
                transport: sub(&next_pressure, pressure),
                divergence: vec![Rat::zero(); w * v],
            },
            acoustic: AcousticSeries::silent(),
            next,
        })
    }

    /// One face colour's blocks: the Lamb turn at the cut's vorticity and the viscous resistance,
    /// on the velocity itself; the staggering work `−(h/2)⟨Δu, dp⟩` is booked.
    fn faces(&self, state: &FluidState, colour: usize) -> Result<FluidTick, FluidError> {
        let (w, v, e) = (
            self.fibre.width(),
            self.torus.vertices(),
            self.torus.edges(),
        );
        let h = &self.tick;
        let rho = &self.material.density;
        let (pressure, velocity) = (state.pressure(), state.velocity());
        let mut u = velocity.to_vec();
        let mut lamb = vec![Rat::zero(); w * e];
        let mut viscous = vec![Rat::zero(); w * e];
        let mut face_heat = Vec::new();
        let mut exchange = Rat::zero();
        let resistance = self.face_resistance()?;
        for &face in &self.face_colours[colour] {
            let edges = self.torus.face_edges(face);
            let slots: Vec<usize> = (0..w)
                .flat_map(|c| edges.iter().map(move |edge| c * e + edge))
                .collect();
            let vorticity: Vec<Rat> = (0..w)
                .map(|c| face_circulation(&self.torus, face, &velocity[c * e..(c + 1) * e]))
                .collect();
            let operator = complexify(&vorticity, |omega| {
                matrix(FACE_EDGES, FACE_EDGES, |r, c| {
                    omega * integer(LAMB[r][c]) / integer(4)
                })
            })?;
            let block: Vec<Rat> = slots.iter().map(|slot| u[*slot].clone()).collect();
            if vorticity.iter().all(Zero::is_zero) {
                // No turn, and the resistance acts along the circulation, which is zero.
                continue;
            }
            let motion = advance_block(&operator, &resistance, rho, h, &block)?;
            let turned = scale(h, &operator.apply(&motion.midpoint)?);
            let resisted = scale(&-h.clone(), &resistance.apply(&motion.midpoint)?);
            if add(&turned, &resisted) != sub(&motion.next, &block) {
                return Err(conformance(
                    "a face block's change is its turn plus its resistance",
                ));
            }
            if self.fibre == Fibre::Complex {
                let advection = (
                    scale(&-h.recip(), &turned[..FACE_EDGES]),
                    scale(&-h.recip(), &turned[FACE_EDGES..]),
                );
                let declared = h
                    * rho
                    * energy_exchange(
                        &motion.midpoint[..FACE_EDGES],
                        &motion.midpoint[FACE_EDGES..],
                        &advection,
                    );
                if declared != motion.balance.active {
                    return Err(conformance(
                        "the complex face block's active power is its declared exchange",
                    ));
                }
            }
            for (i, slot) in slots.iter().enumerate() {
                u[*slot] = motion.next[i].clone();
                lamb[*slot] += &turned[i];
                viscous[*slot] += &resisted[i];
            }
            exchange += &motion.balance.active;
            face_heat.push((face, motion.balance.dissipated.clone()));
        }
        let change = sub(&u, velocity);
        let staggering = -(h / integer(2)) * dot(&change, &self.chain.incidence().grad(pressure)?);
        let dissipated: Rat = face_heat.iter().map(|(_, heat)| heat).sum();
        let next = FluidState {
            wave: WaveState::new(pressure.to_vec(), u),
            clock: state.clock + 1,
        };
        let balance = EnergyBalance::closed(
            self.energy(&next)? - self.energy(state)?,
            dissipated.clone(),
            Rat::zero(),
            exchange.clone(),
            Rat::zero(),
            staggering,
        );
        Ok(FluidTick {
            phase: Phase::Faces(colour),
            balance,
            heat: ViscousHeat::over_tick(&dissipated, h),
            face_heat,
            divergence_work: Rat::zero(),
            exchange,
            velocity: VelocitySeries {
                lamb,
                viscous,
                pressure: vec![Rat::zero(); w * e],
            },
            pressure: PressureSeries {
                transport: vec![Rat::zero(); w * v],
                divergence: vec![Rat::zero(); w * v],
            },
            acoustic: AcousticSeries::silent(),
            next,
        })
    }

    /// The face blocks' viscous resistance on the block state: `ν b bᵀ` per component.
    fn face_resistance(&self) -> Result<ExactRatMatrix, FluidError> {
        let w = self.fibre.width();
        let nu = &self.material.viscosity;
        Ok(matrix(w * FACE_EDGES, w * FACE_EDGES, |r, c| {
            if r / FACE_EDGES == c / FACE_EDGES {
                nu * integer(FACE_BOUNDARY[r % FACE_EDGES] * FACE_BOUNDARY[c % FACE_EDGES])
            } else {
                Rat::zero()
            }
        })?)
    }
}

impl AcousticSeries {
    fn silent() -> Self {
        Self {
            wave: None,
            pressure_work: Rat::zero(),
            kinetic_work: Rat::zero(),
            cross: Rat::zero(),
        }
    }
}

fn conformance(what: &'static str) -> FluidError {
    FluidError::Holon(HolonError::ConformanceFailed { what })
}

/// [definition] **The complexification of a frozen real operator**: `A(x_a)` on one real field;
/// `[[A(x_a), −A(x_b)], [A(x_b), A(x_a)]]` for the complex operand `x_a + i x_b`.
fn complexify(
    operand: &[Rat],
    real: impl Fn(&Rat) -> Result<ExactRatMatrix, ExactLinearError>,
) -> Result<ExactRatMatrix, FluidError> {
    let a = real(&operand[0])?;
    if operand.len() == 1 {
        return Ok(a);
    }
    let b = real(&operand[1])?;
    let n = a.rows();
    Ok(matrix(2 * n, 2 * n, |r, c| {
        let (i, j) = (r % n, c % n);
        match (r / n, c / n) {
            (0, 0) | (1, 1) => at(&a, i, j),
            (0, 1) => -at(&b, i, j),
            _ => at(&b, i, j),
        }
    })?)
}

/// [proved-derived; implemented-exact] **One block's exact midpoint** as the Holon law's motion:
/// the state moves by `ẏ = (M − R_s) y` under the storage `q I`, so the block is the medium Holon
/// `ẏ = (J − R + L)(q y)` with `J = skew(M)/q`, `L = sym(M)/q` (its active relation, whose power is
/// booked) and `R = R_s/q` (its resistance), advanced by [`ReferenceHolon`] at the midpoint over
/// `step`; the balance is required exact.
fn advance_block(
    operator: &ExactRatMatrix,
    resistance: &ExactRatMatrix,
    storage: &Rat,
    step: &Rat,
    state: &[Rat],
) -> Result<BlockMotion, FluidError> {
    let sigma = state.len();
    let transpose = operator.transpose()?;
    let half_over_q = Rat::one() / (integer(2) * storage);
    let skew = operator.subtract(&transpose)?.scaled(&half_over_q);
    let symmetric = operator.add(&transpose)?.scaled(&half_over_q);
    let form = SymmetricForm::from_rows(
        (0..sigma)
            .map(|r| {
                (0..sigma)
                    .map(|c| if r == c { storage.clone() } else { Rat::zero() })
                    .collect()
            })
            .collect(),
    )
    .map_err(HolonError::from)?;
    let holon = Holon::new(PortHolon::medium(
        &skew,
        &resistance.scaled(&storage.recip()),
        form,
        &ExactRatMatrix::zero(sigma, 0)?,
        true,
    )?)?
    .with_active(ActiveRelation::new(symmetric)?)?;
    let law = ReferenceHolon::new(holon, step.clone(), Scheme::Midpoint)?;
    let advance = law.advance(&HolonState::new(state.to_vec()), &[])?;
    if !advance.balance.is_exact() {
        return Err(conformance("a block's midpoint balance is exact"));
    }
    let midpoint = scale(
        &(Rat::one() / integer(2)),
        &add(state, &advance.state.configuration),
    );
    Ok(BlockMotion {
        next: advance.state.configuration,
        balance: advance.balance,
        midpoint,
    })
}
