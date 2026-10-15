//! Admission of a receiving-map mesh change at its actual local publication.
//!
//! The numerical owner checks the complete carried map, its derived finer mesh,
//! and the actual endpoint in the original prepared metric. This consumer binds
//! that endpoint to the reached receiver, its original comparison and clock.
//! `map + carry` conservation does not make the representative's Faces invariant.
//! The ordinary publisher still admits the complete budget and held continuation;
//! any requested same-target observation occurs after its one publication.

use super::*;
use crate::hnn::constitution::response::ConstitutiveResponseReading;

fn refuse<T>(reason: &'static str) -> Result<T, HnnError> {
    Err(HnnError::Unadmitted { reason })
}

pub(in crate::hnn::reference) fn admit(
    field: &Field,
    before: &Constitution,
    after: &Constitution,
    deposit: &Deposit,
    retained: &BTreeSet<Locus>,
    reading: &ConstitutiveResponseReading,
) -> Result<(), HnnError> {
    for ring in 0..field.rings().len() {
        let old = before.receiving_precision_mesh(ring);
        let new = after.receiving_precision_mesh(ring);
        let (Some((old_mesh, old_grain)), Some((new_mesh, new_grain))) = (old, new) else {
            if old != new {
                return refuse(
                    "local mesh refinement neither installs nor removes a receiving codec",
                );
            }
            continue;
        };
        if new_grain != old_grain || new_mesh.exponent() < old_mesh.exponent() {
            return refuse("local receiving refinement keeps its grain and only refines its mesh");
        }
        let locus = Locus::ReceivingMap(ring);
        let reached = deposit
            .linear()
            .iter()
            .any(|step| step.locus == crate::hnn::constitution::LinearLocus::Receiving(ring));
        if reached {
            let core = deposit
                .comparison_witness()
                .ok_or(HnnError::Unadmitted {
                    reason: "a receiving mesh belongs to its original issued comparison",
                })?
                .payload();
            if core.ratio.phases().ring() != ring || core.ratio.phases().grain() != new_grain {
                return refuse("the receiving codec keeps its actual comparison ring and grain");
            }
        }
        if new_mesh == old_mesh {
            continue;
        }
        if !reached || !retained.contains(&locus) {
            return refuse("a receiving mesh changes only at its reached retained locus");
        }
        let old_law = before
            .receiving_law(ring)
            .ok_or(HnnError::MissingReceivingMap { ring })?;
        let new_law = after
            .receiving_law(ring)
            .ok_or(HnnError::MissingReceivingMap { ring })?;
        if old_law.carrier() != new_law.carrier()
            || (old_law.map().rows(), old_law.map().columns())
                != (new_law.map().rows(), new_law.map().columns())
        {
            return refuse("a receiving mesh keeps its actual carrier and complete map shape");
        }
        if before.clock(locus).checked_add(1) != Some(after.clock(locus)) {
            return refuse("receiving mesh landing shares the response's sole material clock");
        }
        let family = reading
            .families
            .iter()
            .find(|family| {
                family.locus == locus && family.family == crate::hnn::constitution::Family::Map
            })
            .ok_or(HnnError::Unadmitted {
                reason: "a refined receiving mesh has its actual map response",
            })?;
        if !family.applied_step.is_positive()
            || !family.quadrance.is_positive()
            || family.actual_delta.len() != old_law.map().entries().len()
            || old_law
                .map()
                .entries()
                .iter()
                .zip(new_law.map().entries())
                .zip(&family.actual_delta)
                .any(|((old, new), delta)| new - old != *delta)
        {
            return refuse(
                "receiving landing reports its positive applied response and exact raw endpoint",
            );
        }
        let refinement = reading
            .map_refinements
            .iter()
            .find(|refinement| refinement.ring == ring && refinement.withheld.is_none())
            .ok_or(HnnError::Unadmitted {
                reason: "a changed receiving mesh has its accepted actual endpoint reading",
            })?;
        let extent = family.actual_delta.len();
        if refinement.from != old_mesh
            || refinement.to != new_mesh
            || old_mesh.exponent().checked_add(refinement.levels) != Some(new_mesh.exponent())
            || refinement.excursion_squared != *reading.law.excursion_squared()
            || refinement.quadrance.is_negative()
            || refinement.quadrance > refinement.excursion_squared
            || refinement.native_delta.len() != extent
            || refinement.native_carry.len() != extent
            || refinement.proposed_carry.len() != extent
        {
            return refuse(
                "receiving refinement binds its mesh and admitted whole metric endpoint",
            );
        }
        let carry = new_law.map_remainder();
        let mut landed = BTreeSet::new();
        for (entry, delta) in &refinement.landed {
            if *entry >= extent
                || delta.is_zero()
                || !landed.insert(*entry)
                || &family.actual_delta[*entry] - &refinement.native_delta[*entry] != *delta
            {
                return refuse("receiving landing is its complete sparse raw map change");
            }
        }
        if landed.is_empty()
            || (0..extent).any(|entry| {
                refinement.proposed_carry[entry] != carry.entries()[entry]
                    || &refinement.native_delta[entry] + &refinement.native_carry[entry]
                        != &family.actual_delta[entry] + &refinement.proposed_carry[entry]
                    || (!(&family.actual_delta[entry] - &refinement.native_delta[entry]).is_zero()
                        != landed.contains(&entry))
            })
        {
            return refuse(
                "receiving refinement retains its whole post-native map and signed carry",
            );
        }
    }
    Ok(())
}
