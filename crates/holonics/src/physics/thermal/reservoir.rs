//! The ideal reservoir: the bath whose temperature an exchange does not move.

use crate::ratio::Rat;

use super::exchange::ThermalCell;
use super::{ThermalError, positive};

/// [definition] **An ideal heat reservoir** at temperature `T`: the infinite-capacity limit of a
/// [`ThermalCell`] held at `U = C T`. Its temperature is the one thing it declares; the energy it
/// gives or receives does not move it, because an external support returns that energy (the
/// [`ReservoirReturn::support_return`]).
///
/// [definition; agent-inferred] **Why a protocol at one temperature has this bath.** A protocol
/// whose canonical states, partition functions and Clausius bookings all use one `T` (the
/// information instance's `apply`, Lean `Physics/Information/PortWork`) presupposes a bath whose
/// temperature does not move. A finite cell's does: drawing `ΔU` moves it to `T − ΔU/C`. The
/// cell's entropy `C log(U'/U)` is then never more than the reservoir's `ΔU_in/T` and strictly less
/// for any `ΔU_in ≠ 0` (Lean `Physics/Thermal/Exchange.cell_entropy_lt_reservoir`, owed in #62),
/// so booking the reservoir's entropy against a finite cell overstates what the bath gains, and a
/// reversible protocol then destroys entropy (`finite_bath_destroys_entropy`, owed in #62). The
/// reservoir is the limit `C → ∞` (`reservoir_entropy_limit`, owed in #62), where the two agree.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Reservoir {
    temperature: Rat,
}

/// [definition] **What the reservoir returns** when it receives the energy `received` (negative
/// when it gives): its entropy change, exactly `received/T`, and the energy its external support
/// returns to hold the temperature, `−received`. The reservoir's own energy after the support
/// return is its energy before.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReservoirReturn {
    pub received: Rat,
    /// `ΔS = ΔU/T`, exact (Clausius at the one temperature).
    pub entropy: Rat,
    /// The energy the external support supplies so that the temperature is held: `−ΔU`.
    pub support_return: Rat,
}

impl Reservoir {
    /// A reservoir at a strictly positive temperature.
    pub fn new(temperature: Rat) -> Result<Self, ThermalError> {
        positive("a reservoir temperature", &temperature)?;
        Ok(Self { temperature })
    }

    /// [definition; agent-inferred] **The explicit idealization of a finite cell**: the cell's
    /// temperature `U/C` with its capacity declared infinite. The cell's capacity is dropped by
    /// this declaration, and the closed entropy account against the cell itself
    /// (`information::PortApply::closed_entropy_against`) reads what the declaration costs.
    pub fn of_cell(cell: &ThermalCell) -> Self {
        Self {
            temperature: cell.temperature(),
        }
    }

    pub fn temperature(&self) -> &Rat {
        &self.temperature
    }

    /// `β = 1/T`, the Clausius coefficient: the entropy gained per unit of energy received.
    pub fn inverse_temperature(&self) -> Rat {
        self.temperature.recip()
    }

    /// [proved-derived; implemented-exact] **The reservoir receives energy** `ΔU` (negative:
    /// gives): `ΔS = ΔU/T` exactly, the upper end of every finite cell's enclosure at this
    /// temperature (Lean `Physics/Thermal/Exchange.cell_entropy_enclosure` at `U = C T`).
    pub fn receive(&self, energy: &Rat) -> ReservoirReturn {
        ReservoirReturn {
            received: energy.clone(),
            entropy: energy * self.inverse_temperature(),
            support_return: -energy,
        }
    }

    /// The finite cell of capacity `C` at this temperature, `U = C T`: what the reservoir is the
    /// limit of as `C` grows.
    pub fn cell(&self, capacity: &Rat) -> Result<ThermalCell, ThermalError> {
        ThermalCell::new(capacity.clone(), capacity * &self.temperature)
    }
}
