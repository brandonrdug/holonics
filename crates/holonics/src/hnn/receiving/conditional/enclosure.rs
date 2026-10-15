//! Map release is a controlled change, not a different executed Word. These are
//! numerical enclosures at its actual feature/frame/clock; only the pending owner
//! may bind them to a source, comparison or publication.

use super::*;
use crate::hnn::constitution::{Constitution, Locus};
use crate::hnn::wave::PhysicalReceiving;
use num_traits::Signed;

/// A declared per-coefficient bound `|E_ij| <= radius` at one receiving locus's
/// actual deposit clock. Native material owns its release history and supplies
/// this quantity; constructing it issues no comparison or publication authority.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReceivingMapRelease {
    ring: usize,
    clock: u64,
    radius: Rat,
}

impl ReceivingMapRelease {
    pub fn at(ring: usize, clock: u64, radius: Rat) -> Result<Self, HnnError> {
        if radius.is_negative() {
            return Err(HnnError::Unadmitted {
                reason: "a receiving Map release bound is nonnegative",
            });
        }
        Ok(Self {
            ring,
            clock,
            radius,
        })
    }

    pub fn ring(&self) -> usize {
        self.ring
    }
    pub fn clock(&self) -> u64 {
        self.clock
    }
    pub fn radius(&self) -> &Rat {
        &self.radius
    }
}

/// One station's separately executed `W*x` and reference `(W+r+E)*(x+dx)`.
/// The retained remainder is a centre displacement, never released error.
/// This transient reading keeps its actual feature/frame and material clock.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReceivingWaveEnclosure {
    ring: usize,
    grain: u64,
    commit: u64,
    release: ReceivingMapRelease,
    current: Current,
    feature: Vec<Rat>,
    feature_radius: Vec<Rat>,
    feature_norm: Rat,
    executed: ReceivingRead,
    carried: Vec<Rat>,
    release_radius: Rat,
    reference: Vec<ExactInterval>,
}

impl ReceivingWaveEnclosure {
    pub fn ring(&self) -> usize {
        self.ring
    }
    pub fn grain(&self) -> u64 {
        self.grain
    }
    pub fn commit(&self) -> u64 {
        self.commit
    }
    pub fn release(&self) -> &ReceivingMapRelease {
        &self.release
    }
    pub fn current(&self) -> &Current {
        &self.current
    }
    /// The actual `P^lambda v`, in the map's column frame.
    pub fn feature(&self) -> &[Rat] {
        &self.feature
    }
    pub fn feature_radius(&self) -> &[Rat] {
        &self.feature_radius
    }
    pub fn feature_norm(&self) -> &Rat {
        &self.feature_norm
    }
    pub fn executed(&self) -> &ReceivingRead {
        &self.executed
    }
    /// `r*x`, separate from the release radius.
    pub fn carried(&self) -> &[Rat] {
        &self.carried
    }
    /// `B*||x||_1`; feature uncertainty has its additional terms in `reference`.
    pub fn release_radius(&self) -> &Rat {
        &self.release_radius
    }
    pub fn reference(&self) -> &[ExactInterval] {
        &self.reference
    }

    pub(super) fn combined(
        &self,
        tree: &LandmarkFace,
    ) -> Result<ConditionalReceivingEnclosure, HnnError> {
        if tree.grain != self.grain
            || tree.probabilities.len().checked_mul(2) != Some(self.reference.len())
        {
            return Err(HnnError::Unadmitted {
                reason: "an enclosed wave and prefix tree keep the same complete class domain and grain",
            });
        }
        let logits = self
            .reference
            .iter()
            .zip(grain_logits(tree))
            .map(|(interval, tree)| ExactInterval {
                lower: &interval.lower + &tree,
                upper: &interval.upper + tree,
            })
            .collect();
        ConditionalReceivingEnclosure::of_logits(logits, self.grain)
    }
}

/// The reference family's full logit intervals, real endpoint cells, lifted
/// imaginary/2 phase intervals, and normalized combined class-mass bounds.
/// Endpoint cells describe a range; they are not a chosen cell or an affine
/// identification of distinct discrete cells. Shared coefficient correlations
/// may be forgotten conservatively, never used to assert attainability.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConditionalReceivingEnclosure {
    pub logits: Vec<ExactInterval>,
    pub cells: Vec<(GrainCell, GrainCell)>,
    pub phases: Vec<ExactInterval>,
    pub masses: Vec<ExactInterval>,
}

impl ConditionalReceivingEnclosure {
    fn of_logits(logits: Vec<ExactInterval>, grain: u64) -> Result<Self, HnnError> {
        if grain == 0
            || logits.is_empty()
            || logits.len() % 2 != 0
            || logits
                .iter()
                .any(|interval| interval.lower > interval.upper)
        {
            return Err(HnnError::Unadmitted {
                reason: "a receiving logit enclosure has ordered complete complex classes and a positive grain",
            });
        }
        let cells: Vec<_> = logits
            .chunks_exact(2)
            .map(|pair| {
                (
                    GrainCell::of(&pair[0].lower, grain),
                    GrainCell::of(&pair[0].upper, grain),
                )
            })
            .collect();
        let phases = logits
            .chunks_exact(2)
            .map(|pair| ExactInterval {
                lower: &pair[1].lower / integer(2),
                upper: &pair[1].upper / integer(2),
            })
            .collect();
        let same_cells = cells
            .iter()
            .all(|(lo, hi)| lo.carry == hi.carry && lo.phase == hi.phase);
        let masses = if same_cells {
            // This includes every degenerate point: retain the EXACT existing
            // score/conditional enclosure realization rather than a wider one.
            let point = ReceivingRead::of_logits(
                logits
                    .iter()
                    .map(|interval| interval.lower.clone())
                    .collect(),
                grain,
            );
            let face = Face::of_read(&point, grain)?;
            (0..cells.len())
                .map(|class| face_enclosure(&face, class))
                .collect::<Result<_, _>>()?
        } else {
            let top = cells
                .iter()
                .map(|(_, hi)| &hi.carry)
                .max()
                .expect("nonempty classes");
            let powers = cells
                .iter()
                .map(|(lo, hi)| {
                    let lower = CarriedPower::new(&lo.carry - top, lo.phase, grain)?
                        .value()?
                        .enclosure()?;
                    let upper = CarriedPower::new(&hi.carry - top, hi.phase, grain)?
                        .value()?
                        .enclosure()?;
                    Ok(ExactInterval::new(lower.lower, upper.upper)?)
                })
                .collect::<Result<Vec<_>, HnnError>>()?;
            let lower_sum: Rat = powers.iter().map(|power| &power.lower).sum();
            let upper_sum: Rat = powers.iter().map(|power| &power.upper).sum();
            powers.iter().map(|power| {
                // q_j increases with its own positive power and decreases with
                // every other power. One shared gauge cancels before division.
                let lower_denominator = &power.lower + &upper_sum - &power.upper;
                let upper_denominator = &power.upper + &lower_sum - &power.lower;
                if !lower_denominator.is_positive() || !upper_denominator.is_positive() {
                    return Err(HnnError::Unadmitted { reason: "a normalized receiving enclosure keeps positive denominators without a probability floor" });
                }
                Ok(ExactInterval::new(
                    &power.lower / lower_denominator,
                    (&power.upper / upper_denominator).min(Rat::one()),
                )?)
            }).collect::<Result<_, HnnError>>()?
        };
        Ok(Self {
            logits,
            cells,
            phases,
            masses,
        })
    }
}

impl ReceivingPhases {
    /// Read a declared Map release bound at the actual exact anchor. Native owns
    /// the release law; this owner checks its locus clock and reads contemporary
    /// W/r itself. The same-field/pending/Word binding remains the caller's.
    pub fn enclose_map_release(
        &self,
        field: &Field,
        constitution: &Constitution,
        current: &Current,
        anchor: &[Rat],
        release: &ReceivingMapRelease,
    ) -> Result<ReceivingWaveEnclosure, HnnError> {
        self.enclose_map_release_with_radius(
            field,
            constitution,
            current,
            anchor,
            &vec![Rat::zero(); anchor.len()],
            release,
        )
    }

    /// `A=W+r+E`, `|E_ij|<=B`, `x=x0+dx`, `|dx_j|<=a_j`:
    /// centre `(W+r)x0`, radius `sum |W+r|a + B*(||x0||_1+||a||_1)`.
    /// The cross term `B*||a||_1` is required. Ring rotation is the actual
    /// coordinate permutation, so it transports the feature radius exactly.
    pub fn enclose_map_release_with_radius(
        &self,
        field: &Field,
        constitution: &Constitution,
        current: &Current,
        anchor: &[Rat],
        feature_radius: &[Rat],
        release: &ReceivingMapRelease,
    ) -> Result<ReceivingWaveEnclosure, HnnError> {
        if release.ring != self.ring
            || release.clock != constitution.clock(Locus::ReceivingMap(self.ring))
            || release.radius.is_negative()
        {
            return Err(HnnError::Unadmitted {
                reason: "a Map release enclosure belongs to its actual receiving locus and deposit clock",
            });
        }
        if self.ring >= field.rings().len()
            || current.lift().len() != field.rings().len()
            || feature_radius.len() != anchor.len()
            || feature_radius.iter().any(Signed::is_negative)
        {
            return Err(HnnError::Unadmitted {
                reason: "a receiving enclosure keeps its complete actual frame and nonnegative feature radius",
            });
        }
        let executed = self.read(field, constitution, current, anchor)?;
        let law = constitution
            .receiving_law(self.ring)
            .ok_or(HnnError::MissingReceivingMap { ring: self.ring })?;
        let map = law.map();
        let remainder = law.map_remainder();
        let feature = field
            .ring(self.ring)
            .rotate(anchor, &current.lift()[self.ring]);
        let feature_radius = field
            .ring(self.ring)
            .rotate(feature_radius, &current.lift()[self.ring]);
        let feature_norm = feature.iter().map(Signed::abs).sum();
        let (carried, release_radius) = PhysicalReceiving::enclose_carried_coefficients(
            map.rows(),
            map.columns(),
            &feature,
            &release.radius,
            |index| remainder.entries()[index].clone(),
        )?;
        let uncertain_release: Rat = &release.radius * feature_radius.iter().sum::<Rat>();
        let reference = (0..map.rows())
            .map(|i| {
                let centre = &executed.logits[i] + &carried[i];
                let mut radius = &release_radius + &uncertain_release;
                for (j, error) in feature_radius.iter().enumerate() {
                    let index = i * map.columns() + j;
                    radius += (&map.entries()[index] + &remainder.entries()[index]).abs() * error;
                }
                ExactInterval {
                    lower: &centre - &radius,
                    upper: centre + radius,
                }
            })
            .collect();
        Ok(ReceivingWaveEnclosure {
            ring: self.ring,
            grain: self.grain,
            commit: constitution.commit(),
            release: release.clone(),
            current: current.clone(),
            feature,
            feature_radius,
            feature_norm,
            executed,
            carried,
            release_radius,
            reference,
        })
    }

    /// The same detached output-prefix tree/population law as `conditional_read`,
    /// now covering each station's declared Map reference family. Executed
    /// complex faces remain separate. No interval or output prefix grants native
    /// comparison/publication authority. The pending owner must supply its own
    /// features and frames; matching output values alone is not source binding.
    pub fn conditional_enclosed_read(
        &self,
        constitution: &Constitution,
        address: &ActiveAddress,
        raw_waves: &Faces,
        enclosures: &[ReceivingWaveEnclosure],
        output_prefix: &[usize],
    ) -> Result<ConditionalReceivingRead, HnnError> {
        if enclosures.len() != self.aperture
            || raw_waves.logits.len() != self.aperture
            || enclosures
                .iter()
                .zip(&raw_waves.logits)
                .any(|(enclosure, point)| {
                    enclosure.ring != self.ring
                        || enclosure.grain != self.grain
                        || enclosure.commit != constitution.commit()
                        || enclosure.release.clock
                            != constitution.clock(Locus::ReceivingMap(self.ring))
                        || &enclosure.executed.logits != point
                })
        {
            return Err(HnnError::Unadmitted {
                reason: "every Map enclosure keeps its contemporary material clock and actual complete raw station",
            });
        }
        self.conditional_read_with_enclosures(
            constitution,
            address,
            raw_waves,
            output_prefix,
            Some(enclosures),
        )
    }
}

#[cfg(test)]
mod tests;
