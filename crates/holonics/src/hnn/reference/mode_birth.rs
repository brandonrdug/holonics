//! Actual reached old ports, and their prospective pullback through a declared
//! native mode. This prepares a candidate; it does not infer C/K/D, choose a
//! growth policy, publish new material, or consume the original ordinary deposit.

use super::*;
use crate::hnn::ring::{Floquet, ResonatorMaterial, ResonatorOperands};
use crate::receiver::population::birth::Closure;

/// A bounded covector that actually reached a ring's opening port in one own
/// issued comparison. It is not a parameter-gradient reconstruction or a target.
/// It grants no material publication authority and expires with its staged handle.
#[derive(Clone, Debug)]
pub struct ReachedModePort {
    staged: StagedId,
    occurrence: Occurrence,
    commit: u64,
    ring: usize,
    opened_at: usize,
    covector: Vec<Rat>,
}

/// The existing native loaded step's transpose applied to an actually reached
/// port. Its closure uses the candidate's already declared native Floquet maps.
/// There is no assertion that the predecessor lacks sufficient capacity.
#[derive(Debug)]
pub struct ReachedModeClosure {
    port: ReachedModePort,
    candidate: ResonatorMaterial,
    separator: Vec<Rat>,
    transports: Vec<ExactRatMatrix>,
    closure: Closure,
}

fn refuse<T>(reason: &'static str) -> Result<T, HnnError> {
    Err(HnnError::Unadmitted { reason })
}

impl ReachedModePort {
    pub(in crate::hnn::reference) fn staged(&self) -> StagedId { self.staged }
    pub fn ring(&self) -> usize {
        self.ring
    }
    pub fn opened_at(&self) -> usize {
        self.opened_at
    }
    pub fn covector(&self) -> &[Rat] {
        &self.covector
    }

    pub(in crate::hnn::reference) fn admits(&self, resident: &Resident) -> Result<(), HnnError> {
        if resident.issuer.occurrence() != self.occurrence
            || resident.constitution.commit() != self.commit
        {
            return refuse(
                "a reached mode port belongs to its original live occurrence and material commit",
            );
        }
        let admitted = mutual::admit_staged_deposit(resident, self.staged)?;
        if admitted.slot.deposit.producer_material() != &resident.constitution
            || admitted
                .slot
                .deposit
                .reached_opening()
                .and_then(|v| v.get(self.ring))
                .map(Vec::as_slice)
                != Some(self.covector.as_slice())
        {
            return refuse(
                "a reached mode port remains bound to its exact original producer and covector",
            );
        }
        Ok(())
    }
}

impl ReachedModeClosure {
    pub fn port(&self) -> &ReachedModePort {
        &self.port
    }
    pub fn candidate(&self) -> &ResonatorMaterial {
        &self.candidate
    }
    pub fn separator(&self) -> &[Rat] {
        &self.separator
    }
    pub fn transports(&self) -> &[ExactRatMatrix] {
        &self.transports
    }
    pub fn closure(&self) -> &Closure {
        &self.closure
    }
}

impl Reference {
    /// Read the actual native opening coaction retained by the SAME issued
    /// comparison's composition. No Word, predictor or teacher is rerun here.
    pub fn reached_mode_port(
        &self,
        resident: &Resident,
        staged: StagedId,
        ring: usize,
    ) -> Result<ReachedModePort, HnnError> {
        let admitted = mutual::admit_staged_deposit(resident, staged)?;
        if admitted.slot.deposit.producer_material() != &resident.constitution {
            return refuse("a reached mode port is read on its exact producing material");
        }
        let covector = admitted
            .slot
            .deposit
            .reached_opening()
            .and_then(|ports| ports.get(ring))
            .ok_or(HnnError::Unadmitted {
                reason: "the issued comparison carries its actual reached ring port",
            })?;
        let declared = resident
            .field
            .rings()
            .get(ring)
            .ok_or(HnnError::Unadmitted {
                reason: "a reached mode port belongs to the Field",
            })?;
        if covector.len() != declared.width() || covector.iter().all(Zero::is_zero) {
            return refuse(
                "a mode candidate receives a nonzero, correctly framed actual port covector",
            );
        }
        let opened_at = match &admitted.arrived.opening {
            WordOpening::Rest => 0,
            WordOpening::Received { carry, .. } => carry.ticks,
        };
        Ok(ReachedModePort {
            staged,
            occurrence: resident.issuer.occurrence(),
            commit: resident.constitution.commit(),
            ring,
            opened_at,
            covector: covector.clone(),
        })
    }

    /// Form the observable closure of an explicitly declared new loaded mode
    /// through its actual native port transpose. Existing material is untouched.
    /// The declaration, not a nonzero residual, supplies the candidate dynamics.
    /// No description/price criterion or live birth publication is inferred here.
    pub fn prepare_reached_mode(
        &self,
        resident: &Resident,
        port: &ReachedModePort,
        candidate: ResonatorMaterial,
    ) -> Result<ReachedModeClosure, HnnError> {
        port.admits(resident)?;
        if resident.constitution.ring_resonator(port.ring).is_some()
            || resident
                .constitution
                .released()
                .contains(&Locus::Resonator(port.ring))
        {
            return refuse(
                "this mode founding candidate names a presently absent, unreleased resonator slot",
            );
        }
        let ring = resident.field.ring(port.ring);
        if candidate.width() != ring.width() {
            return refuse(
                "a declared new mode uses the actual reached ring port's complete width",
            );
        }
        let operands = ResonatorOperands::at_cut(
            port.ring,
            &candidate,
            ring.admittance(),
            resident.field.step(),
            None,
        )?;
        let zero = vec![Rat::zero(); ring.width()];
        let [_, u, w, _] = operands.step_transpose(port.opened_at, &port.covector, &zero, &zero)?;
        let separator = [u, w].concat();
        let transports = Floquet::of(&operands)?.ticks().to_vec();
        let closure=Closure::found(separator.len(),&transports,&[],&separator)
            .map_err(|_|HnnError::Unadmitted {reason:"the reached port founds a nonzero exact closure under the declared native mode transports"})?;
        Ok(ReachedModeClosure {
            port: port.clone(),
            candidate,
            separator,
            transports,
            closure,
        })
    }
}
