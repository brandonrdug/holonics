//! An explicit current-reference family for a receiving law, not a shadow learner.
//!
//! At declaration the reference is the actual complete W+r. Each ACTUALLY
//! selected additive update satisfies W'+r'+e = W+r+Delta. Actual prior moves
//! transport the staged carry and the reference by their dyadic multiplier x,
//! so E_next=xE+e_next. B bounds this transported series, on dyadic cells.
//! No counterfactual controller, old producing cuts or sequence of e is retained.
//! A reader encloses (W+r+E)x with |E_ij|<=B; executed Wx stays a separate reading.
//! The untransported finite gamma allowance is < half the founding unit
//! (the infinite Kraft sum is one). Expansion can enlarge the PER-READ B;
//! no unqualified forever bound or identical Exact-mode future is asserted.

use super::coarsening::natural;
use super::*;
use crate::ratio::integer;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReceivingReleaseState {
    origin_clock: u64,
    clock: u64,
    /// The last published Map mesh, and the mesh at the declaration origin.
    /// A live adaptive rebase may refine the former; it never resets the latter.
    mesh: Lattice,
    founding_mesh: Lattice,
    rows: usize,
    columns: usize,
    /// Initial conversion of an existing exact carry is a separate controlled
    /// change. It is not charged as a fictitious historical gamma release.
    migration_bound: Rat,
    /// Untransported half-fine release allowances at distinct positive clocks.
    /// Their finite sum is strictly below half the founding unit. The actual
    /// read bound below ALSO includes migration and any affine transport.
    release_budget: Rat,
    map_bound: Rat,
    gram_bound: Rat,
}

impl ReceivingReleaseState {
    pub fn origin_clock(&self) -> u64 {
        self.origin_clock
    }
    pub fn clock(&self) -> u64 {
        self.clock
    }
    pub fn map_bound(&self) -> &Rat {
        &self.map_bound
    }
    pub fn migration_bound(&self) -> &Rat {
        &self.migration_bound
    }
    pub fn release_budget(&self) -> &Rat {
        &self.release_budget
    }
    /// The current native release mesh, distinct from its founding mesh.
    pub fn mesh(&self) -> Lattice {
        self.mesh
    }
    pub fn founding_mesh(&self) -> Lattice {
        self.founding_mesh
    }
    /// This bounds emitted Gram-coordinate errors only. Xhat certifies the
    /// ACTUAL represented H; this is not a never-rounded Gram inverse theorem.
    pub fn gram_bound(&self) -> &Rat {
        &self.gram_bound
    }

    pub(super) fn bits(&self) -> u64 {
        bits(&self.map_bound)
            + bits(&self.gram_bound)
            + bits(&self.migration_bound)
            + bits(&self.release_budget)
            + natural(self.mesh.exponent() as usize)
            + natural(self.founding_mesh.exponent() as usize)
            + natural(self.rows)
            + natural(self.columns)
            + u64::from(u64::BITS - self.clock.leading_zeros()).max(1)
            + u64::from(u64::BITS - self.origin_clock.leading_zeros()).max(1)
            + 1
    }
}

/// Outward upper bound on the largest absolute released coefficient. One
/// scalar per carrier avoids an odd-denominator error accumulator. The origin
/// migration may emit up to ONE fine unit at the positive open cell edge;
/// the ordinary fine split emits at most a HALF. We measure both, not conflate.
fn outward_max<'a>(values: impl Iterator<Item = &'a Rat>, fine: Lattice) -> Rat {
    let _profile = migration_profile::Span::begin("release.outward_bound", None);
    // ceil(max_i |e_i|/u) = max_i ceil(|e_i|/u). Read each canonical
    // numerator/positive denominator once, without comparing the wide odd
    // denominators or forming/reducing a new exact maximum's product.
    let units = values
        .map(|value| {
            let scaled = value.numer().abs() << fine.exponent() as usize;
            if scaled.is_zero() {
                BigInt::zero()
            } else if scaled <= *value.denom() {
                // Every ordinary nonzero fine-split residual (including its
                // legal positive-edge clamp) takes one outward fine unit.
                BigInt::one()
            } else {
                (scaled + value.denom() - BigInt::one()) / value.denom()
            }
        })
        .max()
        .unwrap_or_else(BigInt::zero);
    Rat::new(units, fine.scale())
}

impl NormalLaw {
    pub(super) fn observe_precision_forgetting(
        &mut self,
        released: &[(Carrier, usize, Rat)],
        gram_mesh: Lattice,
        clock: u64,
    ) -> Result<(), HnnError> {
        let Some(state) = self.receiving_release.as_mut() else {
            return Ok(());
        };
        // A bounded Map was admitted on the current gamma grid BEFORE this
        // operation. It cannot acquire a fresh unaccounted Map release here.
        if released
            .iter()
            .any(|(c, _, e)| *c == Carrier::Map && !e.is_zero())
        {
            return Err(HnnError::Unadmitted {
                reason: "bounded Map precision forgetting preserves its already admitted fine carry",
            });
        }
        if !released.is_empty() {
            let fine = gram_mesh
                .finer(gamma_length(clock))
                .ok_or(HnnError::CountOverflow)?;
            state.gram_bound += outward_max(
                released
                    .iter()
                    .filter_map(|(c, _, e)| (*c == Carrier::Gram).then_some(e)),
                fine,
            );
            state.clock = clock;
        }
        Ok(())
    }
    pub fn receiving_release(&self) -> Option<&ReceivingReleaseState> {
        self.receiving_release.as_ref()
    }
}

impl ReceivingReleaseState {
    /// The prior owner transports the CURRENT staged e with its value before
    /// reinjection. Thus E_next=xE+e_next, with no spurious (x-1)e term.
    pub(super) fn transport(&mut self, x: &Rat) -> Result<(), HnnError> {
        if !x.is_positive()
            || x.numer().trailing_zeros() != Some(x.numer().bits() - 1)
            || x.denom().trailing_zeros() != Some(x.denom().bits() - 1)
        {
            return Err(HnnError::Unadmitted {
                reason: "a receiving prior transports its release through its actual positive power-of-two multiplier",
            });
        }
        self.map_bound = x * &self.map_bound;
        Ok(())
    }
}

impl NormalLaw {
    pub(super) fn begin_receiving_release(
        &mut self,
        mesh: Lattice,
        clock: u64,
        gram_mesh: Lattice,
    ) -> Result<Vec<(Carrier, usize, Rat)>, HnnError> {
        if self.receiving_release.is_some() {
            return Err(HnnError::Unadmitted {
                reason: "a receiving release origin is declared once, never reset",
            });
        }
        let precision = gamma_length(clock.checked_add(1).ok_or(HnnError::CountOverflow)?);
        let fine = mesh.finer(precision).ok_or(HnnError::CountOverflow)?;
        let gram_fine = gram_mesh.finer(precision).ok_or(HnnError::CountOverflow)?;
        // Whole contemporary carries, INCLUDING zero-update coordinates. No
        // point, Gram, chart, recording, feature or receiver tolerance changes.
        let map_profile = migration_profile::Span::begin("release.map_split", None);
        let map = self.map_carry.released_below(&mesh, precision);
        drop(map_profile);
        let gram_profile = migration_profile::Span::begin("release.gram_split", None);
        let gram = self.gram_carry.released_below(&gram_mesh, precision);
        drop(gram_profile);
        let map_bound = outward_max(map.iter().map(|(_, e)| e), fine);
        let gram_bound = outward_max(gram.iter().map(|(_, e)| e), gram_fine);
        self.receiving_release = Some(ReceivingReleaseState {
            origin_clock: clock,
            clock,
            mesh,
            founding_mesh: mesh,
            rows: self.map.rows(),
            columns: self.map.columns(),
            migration_bound: map_bound.clone(),
            release_budget: Rat::zero(),
            map_bound,
            gram_bound,
        });
        Ok(map
            .into_iter()
            .map(|(i, e)| (Carrier::Map, i, e))
            .chain(gram.into_iter().map(|(i, e)| (Carrier::Gram, i, e)))
            .collect())
    }

    fn finalize_receiving_release(
        &mut self,
        stroke: Option<&BudgetedCarry>,
        clock: u64,
    ) -> Result<(), HnnError> {
        let Some(state) = &self.receiving_release else {
            return Ok(());
        };
        if clock < state.clock || stroke.is_some_and(|at| at.clock() < state.clock) {
            return Err(HnnError::Unadmitted {
                reason: "a receiving release keeps its actual monotone locus clock",
            });
        }
        if let Some(at) = stroke
            && clock > state.clock
        {
            let published_mesh = self
                .map_codec
                .ok_or(HnnError::Unadmitted {
                    reason: "a bounded receiving release retains its own Map decoder",
                })?
                .mesh();
            // The staged residual was made BEFORE an optional exact adaptive
            // rebase. Charge its producing mesh, never the new finer mesh.
            let fine = state
                .mesh
                .finer(at.precision())
                .ok_or(HnnError::CountOverflow)?;
            let gram_fine = at
                .lattice
                .finer(at.precision())
                .ok_or(HnnError::CountOverflow)?;
            // FINAL staged residual only. Repeated prox/prior writes reinject the
            // old e; adding intermediate e here would double count a release.
            let half_fine = fine.finer(1).ok_or(HnnError::CountOverflow)?;
            let bound = outward_max(
                at.staged
                    .iter()
                    .filter_map(|((c, _), (e, _))| (*c == Carrier::Map).then_some(e)),
                half_fine,
            );
            let gram_bound = outward_max(
                at.staged
                    .iter()
                    .filter_map(|((c, _), (e, _))| (*c == Carrier::Gram).then_some(e)),
                gram_fine.finer(1).ok_or(HnnError::CountOverflow)?,
            );
            let state = self
                .receiving_release
                .as_mut()
                .expect("admitted release owner");
            if bound > fine.unit() / integer(2) {
                return Err(HnnError::Unadmitted {
                    reason: "one Map publication emits at most its producing half-fine cell",
                });
            }
            state.map_bound += bound;
            state.release_budget += fine.unit() / integer(2);
            if state.release_budget >= state.founding_mesh.unit() / integer(2) {
                return Err(HnnError::Unadmitted {
                    reason: "the finite gamma release budget is strictly below its founding half unit",
                });
            }
            state.gram_bound += gram_bound;
            state.mesh = published_mesh;
        }
        self.receiving_release
            .as_mut()
            .expect("admitted release owner")
            .clock = clock;
        if let Some(state) = &self.receiving_release {
            state.admit(self)?;
        }
        Ok(())
    }
}

impl Constitution {
    /// Declare a controlled change of representation at the actual current.
    /// The exact Map mode remains a separate control. This returns a candidate
    /// constitution, no source/comparison/publication authority. Its consumer
    /// must retain its own actual state and rekey through the existing owner.
    pub fn with_receiving_map_release(
        &self,
        ring: usize,
        retained: &BTreeSet<Locus>,
    ) -> Result<Self, HnnError> {
        self.with_receiving_map_release_reading(ring, retained)
            .map(|(next, _)| next)
    }

    /// The existing declaration and its SAME exact split parts. The native
    /// consumer carries them once to its transient receipt; it does not rebuild
    /// each old-minus-new difference after discarding the wide carry.
    pub(crate) fn with_receiving_map_release_reading(
        &self,
        ring: usize,
        retained: &BTreeSet<Locus>,
    ) -> Result<(Self, Vec<(Carrier, usize, Rat)>), HnnError> {
        let locus = Locus::ReceivingMap(ring);
        if self.receiving_law(ring).is_none() {
            return Err(HnnError::MissingReceivingMap { ring });
        }
        if self.released.contains(&locus) {
            return Err(HnnError::ReleasedLocus { locus });
        }
        if !retained.contains(&locus) {
            return Err(HnnError::Unadmitted {
                reason: "a bounded Map remains in its actual admitted receiving future",
            });
        }
        let rule = self.chart_rule(locus)?;
        let clock = self.clock(locus);
        let clone_profile = migration_profile::Span::begin("constitution.clone", None);
        let mut next = self.clone();
        drop(clone_profile);
        let normal = next
            .rings
            .get_mut(ring)
            .and_then(|r| r.receiving.as_mut())
            .ok_or(HnnError::MissingReceivingMap { ring })?;
        if normal.map_codec.is_none() {
            let stroke = BudgetedCarry::new(
                rule.lattice(),
                clock.checked_add(1).ok_or(HnnError::CountOverflow)?,
            );
            if !coarsening::start_native_map(normal, &stroke, &rule)? {
                return Err(HnnError::Unadmitted {
                    reason: "bounded Map release has the ordinary Anchor receiving domain",
                });
            }
        }
        let codec_profile = migration_profile::Span::begin("constitution.codec_admission", None);
        coarsening::admit_restored_map_codec(normal)?;
        drop(codec_profile);
        let mesh = normal.map_codec.expect("admitted Map decoder").mesh();
        let migration = normal.begin_receiving_release(mesh, clock, rule.lattice())?;
        let gram_profile = migration_profile::Span::begin("constitution.gram_positive", None);
        if !normal.carried_gram_positive(&normal.gram) {
            return Err(HnnError::Unadmitted {
                reason: "the migrated full carried Gram remains positive definite",
            });
        }
        drop(gram_profile);
        next.commit = self.commit.checked_add(1).ok_or(HnnError::CountOverflow)?;
        let mut counted = retained.clone();
        counted.insert(locus);
        let bits_profile = migration_profile::Span::begin("constitution.capacity", None);
        let bits = next.bits_within(&counted);
        drop(bits_profile);
        if bits > self.budget {
            return Err(HnnError::ConstitutionBudget {
                bits,
                budget: self.budget,
                commit: self.commit,
                loci: self.grown(&next, &counted),
            });
        }
        Ok((next, migration))
    }

    /// Native-owned B and actual receiving clock for the existing interval and
    /// plural-support reader. None means no such prospective release declaration.
    pub fn receiving_map_release(
        &self,
        ring: usize,
    ) -> Result<Option<crate::hnn::receiving::ReceivingMapRelease>, HnnError> {
        let law = self
            .rings
            .get(ring)
            .and_then(|r| r.receiving.as_ref())
            .ok_or(HnnError::MissingReceivingMap { ring })?;
        let Some(state) = &law.receiving_release else {
            return Ok(None);
        };
        if state.clock != self.clock(Locus::ReceivingMap(ring)) {
            return Err(HnnError::Unadmitted {
                reason: "a certified Map release is read at its own actual locus clock",
            });
        }
        state.admit(law)?;
        Ok(Some(crate::hnn::receiving::ReceivingMapRelease::at(
            ring,
            state.clock,
            state.map_bound.clone(),
        )?))
    }

    pub(super) fn finalize_receiving_releases(
        &mut self,
        strokes: &BTreeMap<Locus, BudgetedCarry>,
    ) -> Result<(), HnnError> {
        for (ring, material) in self.rings.iter_mut().enumerate() {
            let locus = Locus::ReceivingMap(ring);
            let clock = self.clocks.get(&locus).copied().unwrap_or(0);
            if let Some(law) = material.receiving.as_mut() {
                law.finalize_receiving_release(strokes.get(&locus), clock)?;
            }
        }
        Ok(())
    }
}

pub(super) fn write(text: &mut String, state: Option<&ReceivingReleaseState>) {
    if let Some(state) = state {
        *text += &format!(
            "receiving-release {} {} {} {} {} {} {} {} {} {}\n",
            state.origin_clock,
            state.clock,
            state.mesh.exponent(),
            state.founding_mesh.exponent(),
            state.rows,
            state.columns,
            state.migration_bound,
            state.release_budget,
            state.map_bound,
            state.gram_bound
        );
    }
}

pub(super) fn read(
    lines: &mut std::str::Lines<'_>,
) -> Result<Option<ReceivingReleaseState>, HnnError> {
    // Exact-mode saved points have no release declaration. Its absence does not
    // silently infer a zero error certificate for a previously released family.
    if !lines
        .clone()
        .next()
        .is_some_and(|s| s.starts_with("receiving-release "))
    {
        return Ok(None);
    }
    let words = next(lines, "the receiving release declaration")?
        .split_whitespace()
        .collect::<Vec<_>>();
    let bad = || HnnError::ContinuingState {
        what: "the receiving release declaration",
    };
    if words.len() != 11 {
        return Err(bad());
    }
    let state = ReceivingReleaseState {
        origin_clock: words[1].parse().map_err(|_| bad())?,
        clock: words[2].parse().map_err(|_| bad())?,
        mesh: Lattice::new(words[3].parse().map_err(|_| bad())?),
        founding_mesh: Lattice::new(words[4].parse().map_err(|_| bad())?),
        rows: words[5].parse().map_err(|_| bad())?,
        columns: words[6].parse().map_err(|_| bad())?,
        migration_bound: words[7].parse().map_err(|_| bad())?,
        release_budget: words[8].parse().map_err(|_| bad())?,
        map_bound: words[9].parse().map_err(|_| bad())?,
        gram_bound: words[10].parse().map_err(|_| bad())?,
    };
    if state.origin_clock > state.clock
        || state.rows == 0
        || state.columns == 0
        || state.mesh.exponent() < state.founding_mesh.exponent()
        || [
            &state.map_bound,
            &state.gram_bound,
            &state.migration_bound,
            &state.release_budget,
        ]
        .iter()
        .any(|b| b.is_negative() || b.denom().trailing_zeros() != Some(b.denom().bits() - 1))
    {
        return Err(bad());
    }
    Ok(Some(state))
}

impl ReceivingReleaseState {
    pub(super) fn admit(&self, law: &NormalLaw) -> Result<(), HnnError> {
        let fine = self
            .mesh
            .finer(gamma_length(
                self.clock.checked_add(1).ok_or(HnnError::CountOverflow)?,
            ))
            .ok_or(HnnError::CountOverflow)?;
        let valid = law.map_codec.is_some_and(|c| c.mesh() == self.mesh)
            && (self.rows, self.columns) == (law.map.rows(), law.map.columns())
            && self.founding_mesh.exponent() <= self.mesh.exponent()
            && self.release_budget < self.founding_mesh.unit() / integer(2)
            && law
                .map_carry
                .0
                .values()
                .all(|r| dyadic_coordinate(r, fine.exponent()).is_some());
        if !valid {
            return Err(HnnError::Unadmitted {
                reason: "a receiving release retains its actual shape, published mesh and finite founding budget",
            });
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests;
