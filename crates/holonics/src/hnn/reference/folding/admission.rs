//! Admission of the first actual Resident boundary-memory domain.
//!
//! This is structural admission, not an assertion that an unsplit signed image
//! is the ordinary Word. The consuming builder must also run the actual Word on
//! its generating transient-lattice basis, check every primitive split, compare
//! the signed image, and certify that the successor preserves that lattice.
//! Its initialized state and native clock belong to that same actual opening.
//! A declared lattice is therefore allowed; an unproved codec square is not.
//!
//! The first domain is fixed, ring-only and unloaded, without outstanding
//! readers or material returns. Folding keeps the constitution and its clocks;
//! it grants no structural release, source arrival or deposition authority.
//! A new forcing, reader, material or frame outside the bound law reopens before
//! use. Present nullity is never used as a future-kernel certificate.

use crate::hnn::HnnError;
use crate::hnn::field::FieldMaterial;
use crate::hnn::propagation::Operands;
use crate::hnn::reference::Resident;
use crate::hnn::retention::Opens;

fn refuse(reason: &'static str) -> Result<(), HnnError> {
    Err(HnnError::Unadmitted { reason })
}

/// Check the actual Resident's supported domain before constructing a fold.
/// The parent owns the additional actual primal/lattice/realization square;
/// this return alone is not a numerical or publication certificate.
pub(super) fn admit(resident: &Resident, operands: &Operands) -> Result<(), HnnError> {
    resident.admit_exact_current()?;
    if resident.opens != Opens::OnMotion {
        return refuse("boundary memory preserves the continuing-current reception domain");
    }
    if resident.participating_world.is_some() || resident.world_model.is_some() {
        return refuse("boundary memory has no participating World or World-model continuation");
    }
    if resident.recording.is_some() || resident.recorded_source.is_some() {
        return refuse("boundary memory has no recorded or imposed-source continuation");
    }
    if resident.held_contact_variation.is_some() || resident.receiving_chart.is_some() {
        return refuse(
            "boundary memory has no CKD-heard variation or receiving-codec continuation",
        );
    }
    if !resident.pending.is_empty() || !resident.staged.is_empty() {
        return refuse(
            "boundary memory opens without pending station readers or staged material returns",
        );
    }

    let field = &resident.field;
    if operands.step() != field.step()
        || operands.rings().len() != field.rings().len()
        || operands.resonators().len() != field.rings().len()
        || resident.current.lift().len() != field.rings().len()
        || operands
            .rings()
            .iter()
            .zip(field.rings())
            .any(|(actual, declared)| {
                actual.width() != declared.width() || actual.admittance() != declared.admittance()
            })
    {
        return refuse("boundary memory keeps the actual ring layout, admittance and native step");
    }
    if !field.contacts().is_empty()
        || !operands.contacts().is_empty()
        || operands.surfaces().iter().any(Option::is_some)
    {
        return refuse("boundary memory has no contact, surface or feedback-codec realization");
    }
    if operands.resonators().iter().any(Option::is_some)
        || (0..field.rings().len()).any(|ring| resident.constitution.ring_resonator(ring).is_some())
    {
        return refuse("boundary memory has no loaded or pumped resonator realization");
    }
    if let Some(carry) = &resident.carried {
        if !carry.fits(field)
            || carry.contact_feedback.is_some()
            || !carry.change.arrivals.is_empty()
            || !carry.change.states.is_empty()
            || carry.change.resonators.iter().any(Option::is_some)
            || carry.change.resonator_phases.iter().any(Option::is_some)
            || carry.resonator_momenta.iter().any(Option::is_some)
        {
            return refuse("boundary memory keeps only its complete supported ring-current shape");
        }
    }
    Ok(())
}
