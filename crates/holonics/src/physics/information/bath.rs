//! The bath of a thermal port and the closed entropy account of an ensemble and its bath.

use num_traits::Zero;

use crate::physics::thermal::{EntropyEnclosure, Reservoir, SecondLaw};
use crate::ratio::surprisal::SymbolicSurprisal;
use crate::ratio::{ExactOrdering, Rat};

use super::InformationError;

/// The value of a form whose only prime is `2` (`log₂ 2 = 1`): a rational number of bits.
pub(super) fn rational_bits(form: &SymbolicSurprisal) -> Option<Rat> {
    match form.terms().iter().collect::<Vec<_>>().as_slice() {
        [] => Some(Rat::zero()),
        [(2, coefficient)] => Some((*coefficient).clone()),
        _ => None,
    }
}

/// [definition] **What the port's ideal reservoir returns** for the heat `Q` the ensemble drew
/// from it (Lean `Physics/Thermal/Exchange.reservoir_entropy_limit`, owed in #62; the rational
/// case is [`Reservoir::receive`]). One port unit of energy is `T` units of the bath's energy (the
/// port's unit map), so the reservoir gives `T·Q`, its entropy changes by exactly `−Q` bits, and
/// its external support returns `T·Q` to hold the temperature. Every quantity is an exact form, so
/// an irrational heat is received exactly.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BathReturn {
    /// The reservoir's temperature `T`, the one the protocol's states, partition functions and
    /// Clausius bookings all use.
    pub temperature: Rat,
    /// `T·Q`: the energy the reservoir gave, in the bath's units.
    pub energy_given: SymbolicSurprisal,
    /// `ΔS = −T·Q/T = −Q`: the reservoir's entropy change, in bits.
    pub entropy: SymbolicSurprisal,
    /// The energy the external support returns to the reservoir, `T·Q`: afterwards the
    /// reservoir's energy and temperature are what they were.
    pub support_return: SymbolicSurprisal,
}

impl BathReturn {
    /// The return for the heat `Q` (port units) drawn from `reservoir`.
    pub(super) fn of_heat(reservoir: &Reservoir, heat: &SymbolicSurprisal) -> Self {
        let temperature = reservoir.temperature().clone();
        let energy_given = heat.scaled(&temperature);
        Self {
            entropy: energy_given.scaled(&-reservoir.inverse_temperature()),
            support_return: energy_given.clone(),
            energy_given,
            temperature,
        }
    }

    /// The energy given as a rational number, for a consumer whose energy is rational (the
    /// stress–energy source). Refused when the form is irrational: the consumer cannot receive it
    /// exactly, and it is not rounded.
    pub fn rational_energy_given(&self) -> Result<Rat, InformationError> {
        rational_bits(&self.energy_given).ok_or_else(|| InformationError::IrrationalHeat {
            heat: self.energy_given.clone(),
        })
    }
}

/// [definition] **The bath's side of the closed account**: its entropy change exactly as a form
/// (the ideal reservoir), or enclosed (a finite cell, whose `C ln(U'/U)` is transcendental).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BathEntropy {
    Exact(SymbolicSurprisal),
    Enclosed(EntropyEnclosure),
}

/// [definition] **The closed entropy account of an ensemble and its bath**: the ensemble's entropy
/// change `H₂(after) − H₂(before)` and the bath's, in bits, with the sign of their sum decided. A
/// balance of the protocol's energies and entropies is not this certificate: a protocol can close
/// every balance and still have a total entropy that falls (Lean
/// `Physics/Thermal/Exchange.finite_bath_destroys_entropy`, owed in #62). The account reports its
/// series, the two parts and their sum, never the sum alone.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClosedEntropy {
    pub ensemble: SymbolicSurprisal,
    pub bath: BathEntropy,
}

impl ClosedEntropy {
    /// The sum of the two parts, enclosed. For an exact bath the sum is formed first as an exact
    /// form and then enclosed, so a total that is exactly zero is the point zero.
    pub fn total(&self) -> Result<EntropyEnclosure, InformationError> {
        match &self.bath {
            BathEntropy::Exact(bath) => Ok(EntropyEnclosure::of_interval(
                self.ensemble.plus(bath).enclosure()?,
            )),
            BathEntropy::Enclosed(bath) => Ok(self.ensemble_enclosure()?.plus(bath)),
        }
    }

    /// [proved-derived; implemented-exact] **The second law, decided**: `ΔS_ensemble + ΔS_bath ≥ 0`.
    /// With an exact bath the sum is an exact form and its sign is decided by
    /// [`SymbolicSurprisal::compare`] (equality exactly, strict order by enclosure). With an
    /// enclosed bath the sign is decided by the enclosure of the sum, and an enclosure that touches
    /// zero decides nothing ([`SecondLaw::Undecided`]).
    pub fn second_law(&self) -> Result<SecondLaw, InformationError> {
        match &self.bath {
            BathEntropy::Exact(bath) => Ok(
                match self
                    .ensemble
                    .plus(bath)
                    .compare(&SymbolicSurprisal::zero())?
                {
                    ExactOrdering::Equal | ExactOrdering::Greater => SecondLaw::Certified,
                    ExactOrdering::Less => SecondLaw::Violated,
                    ExactOrdering::Open => SecondLaw::Undecided,
                },
            ),
            BathEntropy::Enclosed(_) => Ok(self.total()?.second_law()),
        }
    }

    /// The ensemble's entropy change, enclosed.
    pub fn ensemble_enclosure(&self) -> Result<EntropyEnclosure, InformationError> {
        Ok(EntropyEnclosure::of_interval(self.ensemble.enclosure()?))
    }
}
