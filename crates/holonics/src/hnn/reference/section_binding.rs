//! Preparation of an entering section's complete source chart and clock square.
//!
//! [definition; agent-inferred] The receiving phase is a restriction of the full source
//! clock. Equal classes and receiving phases alone do not bind the decoder, its unresolved
//! fibre, the other source clocks, or the source transport at a later actual ingress.
//! This owner keeps one empty chart and one acknowledged Current, never a step history.
//! It supplies no release or comparison authority; the native section consumer must enter
//! the actual source and acknowledge that ingress before consuming the comparison.

use super::*;

/// Source-chart preparation for one resident-issued deciding slot. All constructors and
/// updates stay inside the native consumer; an exterior cannot certify its own ingress.
#[derive(Clone, Debug)]
pub(crate) struct SectionSourceBinding {
    pub(super) pending: PendingId,
    pub(super) chart: Encoded,
    pub(super) cut: Current,
    pub(super) actual_opening: Current,
    pub(super) actual_at: Current,
    pub(super) total: usize,
    pub(super) extent: usize,
}

impl SectionSourceBinding {
    /// Prepare before any source entry. Both the producing and the actual source clocks
    /// traverse the full target through Current::step, including Encoded::check_step's
    /// D E = rho and E T = U E squares at each reached lift. Unit-affine support is still
    /// refused by the resident's fixed-digit address law, not silently approximated.
    pub(crate) fn prepare(
        resident: &Resident,
        pending: PendingId,
        actual: &Encoded,
    ) -> Result<Self, HnnError> {
        resident.issuer.admit(&pending)?;
        let slot = resident
            .pending
            .get(&pending)
            .ok_or(HnnError::UnknownHandle {
                handle: Handle::Pending(pending),
            })?;
        if slot.recorded.is_some() || slot.returned.is_some() {
            return Err(HnnError::Unadmitted {
                reason: "a source-chart binding prepares one ordinary deciding slot before its actual return",
            });
        }
        if !actual.is_translation() {
            return Err(HnnError::Unadmitted {
                reason: "an entering section uses the resident's supported translation chart",
            });
        }
        if actual.located().is_none() {
            actual.admit_native_driven_chart(&resident.field)?;
        }
        if actual.is_empty() || actual.len() != slot.ratio.phases().aperture() {
            return Err(HnnError::Unadmitted {
                reason: "a source-chart binding spans the deciding slot's whole nonempty aperture",
            });
        }
        Self::admit_source(resident, slot, actual)?;
        let cut = slot.ratio.current(&resident.field)?;
        Self::reached(&resident.field, &cut, actual, 0..actual.len())?;
        Self::reached(&resident.field, &resident.current, actual, 0..actual.len())?;
        Ok(Self {
            pending,
            chart: actual.part(0..0)?,
            cut,
            actual_opening: resident.current.clone(),
            actual_at: resident.current.clone(),
            total: actual.len(),
            extent: 0,
        })
    }

    fn admit_source(
        resident: &Resident,
        slot: &PendingSlot,
        actual: &Encoded,
    ) -> Result<(), HnnError> {
        resident.field.admit(actual)?;
        Reference::admit_arrival(resident, slot.moment.or(slot.founded).as_ref(), actual)
    }

    fn reached(
        field: &Field,
        opening: &Current,
        actual: &Encoded,
        range: Range<usize>,
    ) -> Result<Current, HnnError> {
        let mut at = opening.clone();
        for occurrence in range {
            // This is the existing source-clock owner. It checks the full located transport
            // at the actual lift; no decoder row or source digit is reconstructed here.
            at.step(field, actual, occurrence)?;
        }
        Ok(at)
    }

    /// Admission before the next actual prefix. A close that leaves the current unchanged
    /// is allowed; an intervening source entry or phase rekey must acquire a fresh binding.
    pub(crate) fn admit(
        &self,
        resident: &Resident,
        pending: PendingId,
        actual: &Encoded,
        owner_extent: usize,
    ) -> Result<(), HnnError> {
        resident.issuer.admit(&pending)?;
        let slot = resident
            .pending
            .get(&pending)
            .ok_or(HnnError::UnknownHandle {
                handle: Handle::Pending(pending),
            })?;
        if pending != self.pending
            || self.extent >= self.total
            || actual.len() != self.total
            || actual.part(0..0)? != self.chart
            || resident.current != self.actual_at
            || slot.ratio.current(&resident.field)? != self.cut
        {
            return Err(HnnError::Unadmitted {
                reason: "a located return resumes its own full source chart and acknowledged full clock",
            });
        }
        if self.extent != owner_extent {
            return Err(HnnError::Unadmitted {
                reason: "the source-chart and native section owner's actual extents agree",
            });
        }
        // The native emission/return owner separately supplies its complete operand equality.
        // Recheck the complete square as well, rather than admitting only the receiver's row.
        Self::admit_source(resident, slot, actual)?;
        Self::reached(&resident.field, &self.cut, actual, 0..self.total)?;
        Self::reached(
            &resident.field,
            &self.actual_at,
            actual,
            self.extent..self.total,
        )?;
        Ok(())
    }

    /// Update only after the actual native ingress. The complete source clock has to equal
    /// the reached prefix, including all source windings, before the acknowledgement is read.
    pub(crate) fn acknowledge(
        &mut self,
        resident: &Resident,
        actual: &Encoded,
        extent: usize,
    ) -> Result<(), HnnError> {
        resident.issuer.admit(&self.pending)?;
        if !resident.pending.contains_key(&self.pending) {
            return Err(HnnError::UnknownHandle {
                handle: Handle::Pending(self.pending),
            });
        }
        if extent <= self.extent
            || extent > self.total
            || actual.len() != self.total
            || actual.part(0..0)? != self.chart
        {
            return Err(HnnError::Unadmitted {
                reason: "a source-chart acknowledgement advances only an actually entered prefix",
            });
        }
        let reached = Self::reached(&resident.field, &self.actual_opening, actual, 0..extent)?;
        if reached != resident.current {
            return Err(HnnError::Unadmitted {
                reason: "the acknowledged ingress has the bound source's complete reached clock",
            });
        }
        self.actual_at = reached;
        self.extent = extent;
        Ok(())
    }

    pub(crate) fn extent(&self) -> usize {
        self.extent
    }

    /// Reissue provenance when the native Resident forks. A cloned clock witness grants
    /// no action or comparison authority under its former occurrence.
    pub(crate) fn reissue(&mut self, issuer: &Issuer) -> Result<(), HnnError> {
        self.pending = issuer.reissued(self.pending)?;
        Ok(())
    }

    /// Retained source chart and full clocks, using the native exact numeric carrier census.
    /// The action/return owner counts its actual class word separately.
    pub(crate) fn bits(&self) -> u64 {
        self.chart.binding_bits()
            + [&self.cut, &self.actual_opening, &self.actual_at]
                .iter()
                .flat_map(|current| current.lift())
                .map(|x| x.bits() + 1)
                .sum::<u64>()
            + [self.total, self.extent]
                .iter()
                .map(|x| u64::from(usize::BITS - x.leading_zeros()) + 1)
                .sum::<u64>()
            + (u64::BITS - self.pending.number().leading_zeros()) as u64
            + 1
    }
}
