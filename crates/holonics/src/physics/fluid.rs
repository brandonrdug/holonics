//! **The fluid instance of the Holon law** (rebuild step 6, K3, #74; restructure plan §3.5 and §3.7
//! at `13f8c734`; [fluid construction](../../../../docs/HOLONIC_FLUID_CONSTRUCTION.md)).
//!
//! [definition] A fluid keeps its constitutive equations, its clocks, its heat and entropy returns
//! and its participating receiver. The instance is built on the elementary objects: cells of a
//! complex joined into a Holarchy, per-face returns paired with oriented boundaries, the Swing, the
//! Möbius navigator and the ratio carried with its winding. Every law computes over exact
//! rationals (Gaussian rationals where a complex number enters); no float and no evaluated
//! logarithm enters a law. Lean owner: `Physics/Fluid` (relative to the library root).
//!
//! - [`cells`] — battle test 1: cubical cells, `∂² = 0`, the Swing as a chain map with its hand
//!   `(−1)^k`, and the reflect-and-join of a square and a cube through [`crate::holarchy`], whose
//!   shared face cancels exactly once (Lean `Physics/Fluid/Cells`).
//! - [`control_volume`] — battle test 3: per-face returns of mass flux, momentum flux and
//!   traction, storage plus outflow equal to the source (against the continuity storage rate), the
//!   joined balance, Newtonian stress and the viscous heat handed to the thermal port with the
//!   cell's mechanical deficit, and the coholon reading of velocity, vorticity, pressure,
//!   circulation (the instantaneous face of Kelvin's) and the Lamb cross-current (Lean
//!   `Physics/Fluid/ControlVolume`). The time advance is the medium's ([`medium`]); battle test 3
//!   stays open (#74) on the control volume's non-affine field.
//! - [`complex`] — battle test 4: the complex-bilinear fluid law and its Hermitian energy
//!   exchange, kept distinct from the Fourier chart of one real field (Lean
//!   `Physics/Fluid/ComplexFluid`); the executing medium consumes its exchange.
//! - [`medium`] — the fluid medium executing as a Holon on a periodic cubical complex: the
//!   compressible pressure stored as a wave (the wave chain's telegrapher medium), the Lamb turn
//!   and the shear viscosity as face blocks, the condensation's transport as edge blocks, one
//!   coupling per tick inside a cone of one hop, every balance closed in the staggered energy with
//!   the divergence work, the staggering work and the complex exchange booked, the heat handed to
//!   the thermal port, Kelvin's circulation and the helicity read, and a ring driven through a
//!   vertex's pressure port.
//! - [`singularity`] — planar point-singularity flows as one-parameter Möbius navigators,
//!   classified by site kind, with the potential carried as the log of an undivided ratio with its
//!   winding (egg record §4; Lean `Physics/Fluid/Singularity`).
//! - [`body`] — a closed dividing streamline, an actual loop continued by path lifting, forces
//!   zero net strength (Gauss/Rankine necessity),
//!   the half-body counterexample, and the Gauss law on a Holarchy block (Lean
//!   `Physics/Fluid/Body`).
//!
//! The exact complex scalar of the last three is the ratio owner's Gaussian rational
//! ([`crate::ratio::GaussianRat`]), and the log of an undivided ratio with its winding is
//! [`crate::ratio::LogRatio`]; the Möbius generators are `compression::landmark`'s
//! [`crate::compression::landmark::MobiusNavigator`] over `ℚ(i)`.
//!
//! [definition] **What is built** ([`medium`]): the time advance of the compressible fluid on a
//! periodic cubical complex as a Holon of the library, every tick a local exact motion (the wave
//! chain's shears, or the exact midpoints of disjoint face or edge blocks through
//! `ReferenceHolon`), its balance closed exactly in the staggered energy, its heat received by the
//! thermal port, its cone one hop per tick, and its join to a ring through `Holon::interconnect`.
//! The pressure is a stored wave, so no pressure Poisson solve enters the medium.
//!
//! [open] Still owed, each by its missing term: the incompressible reading through the Hodge
//! projection (a global inverse of `δd`, a receiver's reading with its own square and residual);
//! the Bernoulli head's cubic storage and the bulk viscous part of the Newtonian heat; the medium's
//! charted solves on a declared lattice (its exact carrier's digits grow with the operand-dependent
//! ticks); any return of the full law's tick beyond the frozen advector (the omitted `B(δu, ·)`
//! and its finite cross term; the acoustic law's exact return is `medium::passage`'s); the
//! discretization defect of a non-affine control-volume field; and the continuum limit (#62). The
//! heat port value is defined here; its consumer is the thermal instance's own module.

pub mod body;
pub mod cells;
pub mod complex;
pub mod control_volume;
pub mod medium;
pub mod singularity;

use thiserror::Error;

use crate::compression::landmark::LandmarkError;
use crate::holon::HolonError;
use crate::physics::wave::WaveError;
use crate::ratio::linear::ExactLinearError;
use crate::ratio::{GaussianError, Rat};

/// Every refusal of the fluid instance. Bad input is a typed return, never a panic.
#[derive(Clone, Debug, Error, PartialEq, Eq)]
pub enum FluidError {
    #[error("{what}: expected {expected}, found {found}")]
    Shape {
        what: &'static str,
        expected: usize,
        found: usize,
    },
    #[error("direction {direction} is not a direction of a grid chart of dimension at most 3")]
    Direction { direction: usize },
    #[error("the directions of a cell must be distinct and increasing")]
    Directions,
    #[error("the cell {what} is not a top cell of its chart")]
    NotATopCell { what: &'static str },
    #[error("{what} has no inverse: its value is zero")]
    ZeroDivisor { what: &'static str },
    #[error("{what} must be positive")]
    NotPositive { what: &'static str },
    #[error("the two singularities of a pair coincide")]
    CoincidentSingularities,
    #[error("the {order}-th roots of unity are not Gaussian rationals; the chart is refused")]
    NotAGaussianRoot { order: usize },
    #[error("the difference matrix is not antisymmetric, so its advection is not skew")]
    NotAntisymmetric,
    #[error("the turn fraction {numerator}/{denominator} has no rational cotangent")]
    IrrationalDirection { numerator: i64, denominator: i64 },
    #[error("the Cayley chart has its pole at this generator: rescale its clock")]
    CayleyPole,
    #[error("a one-parameter generator is traceless; this block is not")]
    NotTraceless,
    #[error(
        "extent {extent} of torus direction {direction} is not even and at least two: its colours need parity"
    )]
    Extent { direction: usize, extent: usize },
    #[error("the tick breaks the strict Courant condition: h²β = {bound} is not below 4")]
    Courant { bound: Rat },
    #[error(transparent)]
    Wave(#[from] WaveError),
    #[error(transparent)]
    Holon(#[from] HolonError),
    #[error(transparent)]
    Linear(#[from] ExactLinearError),
    #[error(transparent)]
    Landmark(#[from] LandmarkError),
    #[error(transparent)]
    Gaussian(#[from] GaussianError),
    #[error(transparent)]
    Globe(#[from] crate::receiver::globe::GlobeError),
    #[error(transparent)]
    Information(#[from] crate::physics::information::InformationError),
}
