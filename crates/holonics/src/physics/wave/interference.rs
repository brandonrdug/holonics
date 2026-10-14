//! Interference: coherent amplitudes join before the intensity is read.
//!
//! An amplitude at a receiving locus is a Gaussian rational `re + i·im` ([`GaussianRat`], the
//! ratio owner's exact complex scalar). Transport along a connection is multiplication by the unit
//! amplitude of its phase, the parametron carrier read in `ℚ(i)`
//! ([`crate::holon::parametron::Carrier::as_gaussian`]); a joint phase leaves every coherent
//! intensity unchanged (Lean `Physics/Wave/Interference.common_phase_invariant`).

use crate::ratio::{GaussianRat, Rat};

/// [definition] **An interference return**: the coherent join, its intensity, the incoherent
/// reading (intensities first) and the cross terms that separate them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Interference {
    /// `Σ u_j`.
    pub coherent: GaussianRat,
    /// `|Σ u_j|²`: what the receiver reads after the join.
    pub intensity: Rat,
    /// `Σ |u_j|²`: what a receiver reads that takes intensities first.
    pub incoherent: Rat,
    /// `2 Re Σ_(j<k) ū_j u_k`: the cross terms, `intensity − incoherent`.
    pub cross: Rat,
}

/// [proved-derived; implemented-exact] **Join the amplitudes, then read.** Lean
/// `Physics/Wave/Interference.cross_is_the_difference`: the aggregate cross term is
/// `intensity − incoherent`. [agent-inferred] This return has no individual pair readings,
/// so the two exact sums suffice; rational bit growth still belongs to their cost.
pub fn interfere(amplitudes: &[GaussianRat]) -> Interference {
    let coherent = amplitudes
        .iter()
        .fold(GaussianRat::zero(), |sum, amplitude| sum.add(amplitude));
    let incoherent: Rat = amplitudes.iter().map(GaussianRat::norm_sq).sum();
    let intensity = coherent.norm_sq();
    let cross = &intensity - &incoherent;
    Interference {
        intensity,
        coherent,
        incoherent,
        cross,
    }
}
