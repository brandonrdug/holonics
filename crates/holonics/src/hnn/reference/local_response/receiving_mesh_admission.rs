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
    let mut starts = BTreeMap::new();
    for &(ring, mesh) in &reading.map_precision_started {
        if ring >= field.rings().len() || starts.insert(ring, mesh).is_some() {
            return refuse("a native receiving decoder starts once at an actual Field ring");
        }
    }
    for ring in 0..field.rings().len() {
        let locus = Locus::ReceivingMap(ring);
        let old = before.receiving_precision_mesh(ring);
        let new = after.receiving_precision_mesh(ring);
        let started = starts.get(&ring).copied();
        let ((old_mesh, old_grain), (new_mesh, new_grain)) = match (old, new) {
            (Some(old), Some(new)) if started.is_none() => (old, new),
            (None, Some(new)) => {
                let rule = before.chart_rule(locus)?;
                let grain = u64::try_from(rule.grain()).map_err(|_| HnnError::CountOverflow)?;
                if started != Some(rule.lattice()) || grain != new.1 {
                    return refuse("native receiving precision starts at its own actual rule and grain");
                }
                ((rule.lattice(), grain), new)
            }
            (None, None) if started.is_none() => continue,
            _ => return refuse("local receiving precision never removes or reissues an installed decoder"),
        };
        if new_grain != old_grain || new_mesh.exponent() < old_mesh.exponent() {
            return refuse("local receiving refinement keeps its grain and only refines its mesh");
        }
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
        if new_mesh == old_mesh && started.is_none() {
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
        if started.is_some() {
            let half = old_mesh.unit() / crate::ratio::integer(2);
            if old_law.carrier() != crate::hnn::receiving::ReceivingCarrier::Anchor
                || old_law.map().entries().iter().any(|x| !old_mesh.contains(x))
                || old_law.map_remainder().entries().iter().any(|r| r < &(-&half) || r >= &half)
            {
                return refuse("a native receiving decoder preserves its original complete point and signed cell");
            }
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
        // A prospective admission may keep the coarse mesh (including a withheld optional
        // remesh). It still owed the original issued comparison, positive actual direction,
        // exact raw endpoint, full shape/clock and current signed cell checks above.
        if new_mesh == old_mesh {
            continue;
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
