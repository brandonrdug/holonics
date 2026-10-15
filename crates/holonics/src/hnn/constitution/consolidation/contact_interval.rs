//! A sum of work readings over the SAME executed native full ticks.
//!
//! On each atom, `f-g=delta_E+heat-s`, with `s=solve+split`. If
//! `delta_E>=0` and `heat>=0`, then `g-s^+<=f`. Thus
//! `min(f^+,(g-s^+)^+)` is bounded by positive source port work and the
//! source's outgoing wave energy. This is a scalar two-port work bound,
//! never unique energy provenance through the contact's stored modes.
//! Releasing atoms are reported separately and authorize no exchange.
//!
//! Positive parts, minimum and eligibility are evaluated BEFORE summation.
//! Regrouping these same atoms is lawful; replacing them by a net-work atom
//! or changing the physical step is not this receipt's interchange law.

use super::*;

/// One producing native full tick. This temporary reading is never retained.
pub(crate) struct ContactWorkTick {
    pub outgoing_energy: [Rat; 2],
    /// Source into contact, then contact into sink (opposite port orientations).
    pub port_work: [Rat; 2],
    /// Capacitive and stiffness energy changes, in that order.
    pub storage_change: [Rat; 2],
    pub heat: Rat,
    pub solve_defect: Rat,
    pub split_defect: Rat,
}

/// Bounded-size exact interval readings; no input list or tick history.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ContactInterval {
    pub outgoing_energy: [Rat; 2],
    pub port_positive: [Rat; 2],
    pub port_negative: [Rat; 2],
    pub storage_charge: [Rat; 2],
    pub storage_release: [Rat; 2],
    pub heat: Rat,
    pub solve_defect: Rat,
    pub split_defect: Rat,
    /// Positive/negative parts of each atom's SUMMED signed defect.
    pub defect_positive: Rat,
    pub defect_negative: Rat,
    /// Charging-atom adjusted work bounds, source->sink and sink->source.
    pub charging_work: [Rat; 2],
    /// The same overlap on releasing atoms; diagnostic, never exchanged.
    pub releasing_overlap: [Rat; 2],
    pub charging_ticks: u64,
    pub releasing_ticks: u64,
}

fn positive(value: &Rat) -> Rat {
    if value.is_positive() {
        value.clone()
    } else {
        Rat::zero()
    }
}

fn overlap(source: &Rat, sink: &Rat, defect_positive: &Rat) -> Rat {
    positive(source).min(positive(&(sink - defect_positive)))
}

impl ContactInterval {
    /// Admit and aggregate one actual full-tick balance before any grouping.
    pub(crate) fn record(&mut self, tick: ContactWorkTick) -> Result<(), HnnError> {
        let [f, g] = &tick.port_work;
        let storage = tick.storage_change.iter().sum::<Rat>();
        let defect = &tick.solve_defect + &tick.split_defect;
        if tick.outgoing_energy.iter().any(Rat::is_negative)
            || tick.heat.is_negative()
            || f > &tick.outgoing_energy[0]
            || -g > tick.outgoing_energy[1]
            || f - g != &storage + &tick.heat - &defect
        {
            return Err(HnnError::Unadmitted {
                reason: "one contact work atom keeps its actual port, storage, heat and signed-defect balance",
            });
        }
        let charging = !storage.is_negative();
        let count = if charging {
            &mut self.charging_ticks
        } else {
            &mut self.releasing_ticks
        };
        let next_count = count.checked_add(1).ok_or(HnnError::CountOverflow)?;
        let supply = positive(&defect);
        let work = [overlap(f, g, &supply), overlap(&(-g), &(-f), &supply)];
        // No mutation occurs until all fallible admission/count work succeeded.
        *count = next_count;
        for end in 0..2 {
            self.outgoing_energy[end] += &tick.outgoing_energy[end];
            self.port_positive[end] += positive(&tick.port_work[end]);
            self.port_negative[end] += positive(&(-&tick.port_work[end]));
            self.storage_charge[end] += positive(&tick.storage_change[end]);
            self.storage_release[end] += positive(&(-&tick.storage_change[end]));
            if charging {
                self.charging_work[end] += &work[end];
            } else {
                self.releasing_overlap[end] += &work[end];
            }
        }
        self.heat += tick.heat;
        self.solve_defect += tick.solve_defect;
        self.split_defect += tick.split_defect;
        self.defect_positive += supply;
        self.defect_negative += positive(&(-defect));
        Ok(())
    }

    /// Add already-read atoms without re-evaluating nonlinear credit from nets.
    #[cfg(test)]
    pub(super) fn join(&mut self, other: &Self) -> Result<(), HnnError> {
        let charging = self
            .charging_ticks
            .checked_add(other.charging_ticks)
            .ok_or(HnnError::CountOverflow)?;
        let releasing = self
            .releasing_ticks
            .checked_add(other.releasing_ticks)
            .ok_or(HnnError::CountOverflow)?;
        for end in 0..2 {
            self.outgoing_energy[end] += &other.outgoing_energy[end];
            self.port_positive[end] += &other.port_positive[end];
            self.port_negative[end] += &other.port_negative[end];
            self.storage_charge[end] += &other.storage_charge[end];
            self.storage_release[end] += &other.storage_release[end];
            self.charging_work[end] += &other.charging_work[end];
            self.releasing_overlap[end] += &other.releasing_overlap[end];
        }
        self.heat += &other.heat;
        self.solve_defect += &other.solve_defect;
        self.split_defect += &other.split_defect;
        self.defect_positive += &other.defect_positive;
        self.defect_negative += &other.defect_negative;
        self.charging_ticks = charging;
        self.releasing_ticks = releasing;
        Ok(())
    }

    pub fn storage_change(&self) -> Rat {
        self.storage_charge.iter().sum::<Rat>() - self.storage_release.iter().sum::<Rat>()
    }

    pub fn source_work(&self) -> Rat {
        &self.port_positive[0] - &self.port_negative[0]
    }
    pub fn sink_work(&self) -> Rat {
        &self.port_positive[1] - &self.port_negative[1]
    }

    pub(crate) fn ratio_bits(&self) -> u64 {
        self.outgoing_energy
            .iter()
            .chain(&self.port_positive)
            .chain(&self.port_negative)
            .chain(&self.storage_charge)
            .chain(&self.storage_release)
            .chain(&self.charging_work)
            .chain(&self.releasing_overlap)
            .chain([
                &self.heat,
                &self.solve_defect,
                &self.split_defect,
                &self.defect_positive,
                &self.defect_negative,
            ])
            .map(|x| x.numer().bits() + x.denom().bits())
            .sum::<u64>()
            + 2 * u64::from(u64::BITS)
    }

    pub(crate) fn closes(&self) -> bool {
        self.outgoing_energy
            .iter()
            .chain(&self.port_positive)
            .chain(&self.port_negative)
            .chain(&self.storage_charge)
            .chain(&self.storage_release)
            .chain(&self.charging_work)
            .chain(&self.releasing_overlap)
            .chain([&self.heat, &self.defect_positive, &self.defect_negative])
            .all(|v| !v.is_negative())
            && self.source_work() - self.sink_work()
                == self.storage_change() + &self.heat - &self.solve_defect - &self.split_defect
            && &self.solve_defect + &self.split_defect
                == &self.defect_positive - &self.defect_negative
            && self.charging_work[0] <= self.port_positive[0]
            && self.port_positive[0] <= self.outgoing_energy[0]
            && self.charging_work[1] <= self.port_negative[1]
            && self.port_negative[1] <= self.outgoing_energy[1]
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ratio::integer;

    fn tick(f: i64, g: i64, storage: i64, defect: i64) -> ContactWorkTick {
        ContactWorkTick {
            outgoing_energy: std::array::from_fn(|_| integer(f.abs().max(g.abs()) + 1)),
            port_work: [integer(f), integer(g)],
            storage_change: [integer(storage), Rat::zero()],
            heat: Rat::zero(),
            solve_defect: integer(defect),
            split_defect: Rat::zero(),
        }
    }

    fn read(ticks: &[(i64, i64, i64, i64)]) -> ContactInterval {
        let mut sum = ContactInterval::default();
        for &(f, g, storage, defect) in ticks {
            sum.record(tick(f, g, storage, defect)).unwrap();
        }
        assert!(sum.closes());
        sum
    }

    #[test]
    fn native_atom_grouping_preserves_reversals_storage_and_defect_cancellation() {
        for (atoms, expected) in [
            ([(1, 1, 0, 0), (-1, -1, 0, 0)], integer(1)),
            ([(1, 0, 1, 0), (0, 1, -1, 0)], Rat::zero()),
            ([(1, 2, 0, 1), (1, 0, 0, -1)], integer(1)),
        ] {
            let sum = read(&atoms);
            let mut grouped = read(&atoms[..1]);
            grouped.join(&read(&atoms[1..])).unwrap();
            assert_eq!(sum, grouped);
            assert_eq!(sum.charging_work[0], expected);
            let coarse = read(&[(
                atoms.iter().map(|a| a.0).sum(),
                atoms.iter().map(|a| a.1).sum(),
                atoms.iter().map(|a| a.2).sum(),
                atoms.iter().map(|a| a.3).sum(),
            )]);
            assert_ne!(sum.charging_work[0], coarse.charging_work[0]);
        }
    }

    #[test]
    fn released_storage_and_positive_defects_never_authorize_charging_credit() {
        let released = read(&[(0, 1, -1, 0)]);
        assert_eq!(released.charging_work[0], Rat::zero());
        assert_eq!(released.releasing_ticks, 1);
        let defect = read(&[(1, 2, 0, 1)]);
        assert_eq!(defect.charging_work[0], integer(1));
        assert_eq!(defect.defect_positive, integer(1));
        let supplied = read(&[(0, 1, 0, 1)]);
        assert_eq!(supplied.charging_work[0], Rat::zero());
        // A false balance refuses before changing even the aggregate receipt.
        let mut before = defect.clone();
        assert!(before.record(tick(1, 3, 0, 1)).is_err());
        assert_eq!(before, defect);
    }
}
