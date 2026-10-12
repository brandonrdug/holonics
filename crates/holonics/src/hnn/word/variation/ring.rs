//! The ring element material's first variation as live columns (Refs #73 #62).
//!
//! [agent-inferred, October 12; the ring columns record §1–§2] The element step
//! `(I − ½K)s′ = (I + ½K)b + W_c c`, `K = −ffᵀ + Σ_ρ σ_ρ A_ρ`, `A_ρ = u_ρv_ρᵀ − v_ρu_ρᵀ`, varied in
//! its raw factors (the passive factor `f`, the contrast port `W_c`, the slices `(u_ρ, v_ρ)`) and its
//! sheet gains `σ_ρ`, at the tick's executed midpoint `x̄` and contrast `c` with zero state
//! variation: `δs′ = X̂(δK x̄ + δW_c c)` ([`crate::hnn::propagation::element_variation`]), added at
//! the element's output in the Word's own signed tick
//! ([`crate::hnn::prediction::physical_signed_tick_driven`]) so later ticks carry it to every ring.
//! It is the ring analogue of the contact's columns ([`super::ContactColumns`]), one more law of the
//! same owner ([`TickColumns`]). The reverse reading pairs the same forcing with `u_t = X̂ᵀs̄_(t+1)`
//! (`HNN/Word.reaction_stage_adjoint`): `K̄ = Σ_t u_t x̄_tᵀ`, the contrast port's `Σ_t u_t c_tᵀ`, the
//! slices' gradients and the sheet classes (`reference::compose_ring`).

use super::*;

/// A raw ring element-material family.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RingFamily {
    /// An entry `(i, j)` of the passive factor `f` (`W_s = −ffᵀ`).
    Passive,
    /// An entry `(i, j)` of the contrast port `W_c`.
    Contrast,
    /// An entry `i` of slice `ρ`'s first vector `u_ρ` (row `ρ`, column `i`).
    SliceU,
    /// An entry `i` of slice `ρ`'s second vector `v_ρ` (row `ρ`, column `i`).
    SliceV,
    /// Slice `ρ`'s sheet gain `σ_ρ` (row `ρ`, column `0`): its class covector `⟨u, A_ρ x̄⟩`.
    Sheet,
}

/// A raw ring element-material coordinate.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RingCoordinate {
    pub ring: usize,
    pub family: RingFamily,
    pub row: usize,
    pub column: usize,
}

impl RingCoordinate {
    /// [definition; agent-inferred, October 12] **Every raw element coordinate of ring `g`**, in
    /// family order (passive, contrast, slices' `u`, slices' `v`, sheets), each in row-major order.
    pub fn of_ring(theta: &Constitution, ring: usize) -> Vec<Self> {
        let passive = theta.passive_factor(ring);
        let port = theta.contrast_port(ring);
        let slices = theta.slices(ring);
        let mut coordinates = Vec::new();
        let mut push = |family, rows: usize, columns: usize| {
            for row in 0..rows {
                for column in 0..columns {
                    coordinates.push(Self {
                        ring,
                        family,
                        row,
                        column,
                    });
                }
            }
        };
        push(RingFamily::Passive, passive.rows(), passive.columns());
        push(RingFamily::Contrast, port.rows(), port.columns());
        let width = slices.first().map_or(0, |(u, _)| u.len());
        push(RingFamily::SliceU, slices.len(), width);
        push(RingFamily::SliceV, slices.len(), width);
        push(RingFamily::Sheet, slices.len(), 1);
        coordinates
    }
}

/// [definition; agent-inferred, October 12; the ring columns record §1] **A coordinate's element
/// forcing** `δK x̄ + δW_c c` at the executed midpoint `x̄` and contrast `c`, from the producing raw
/// factors and the tick's executed sheets `σ`, as a vector (each direction moves `K` by rank at most
/// two, so no matrix is formed):
/// - passive `(i, j)`: `δK = −(E fᵀ + f Eᵀ)`, `δK x̄ = −(e_i ⟨f_j, x̄⟩ + f_j x̄_i)`, `f_j` column `j`;
/// - contrast `(i, j)`: `δW_c c = e_i c_j`;
/// - slice `u_ρ[i]`: `σ_ρ(e_i ⟨v_ρ, x̄⟩ − v_ρ x̄_i)`; slice `v_ρ[i]`: `σ_ρ(u_ρ x̄_i − e_i ⟨u_ρ, x̄⟩)`;
/// - sheet `σ_ρ`: `A_ρ x̄ = u_ρ⟨v_ρ, x̄⟩ − v_ρ⟨u_ρ, x̄⟩`.
pub(crate) fn element_forcing(
    theta: &Constitution,
    sheets: &[bool],
    coordinate: &RingCoordinate,
    midpoint: &[Rat],
    contrast: &[Rat],
) -> Result<Vec<Rat>, HnnError> {
    let g = coordinate.ring;
    let n = midpoint.len();
    let (row, column) = (coordinate.row, coordinate.column);
    let passive = theta.passive_factor(g);
    let slices = theta.slices(g);
    let admitted = contrast.len() == n
        && sheets.len() == slices.len()
        && match coordinate.family {
            RingFamily::Passive => {
                passive.rows() == n && row < n && column < passive.columns()
            }
            RingFamily::Contrast => row < n && column < n,
            RingFamily::SliceU | RingFamily::SliceV => {
                row < slices.len() && column < n && slices[row].0.len() == n
            }
            RingFamily::Sheet => row < slices.len() && column == 0 && slices[row].0.len() == n,
        };
    if !admitted {
        return refuse("a ring coordinate names an entry of its ring's element material at its width");
    }
    let mut forcing = vec![Rat::zero(); n];
    let signed = |value: Rat, sheet: bool| if sheet { value } else { -value };
    match coordinate.family {
        RingFamily::Passive => {
            let f_j = (0..n)
                .map(|k| passive.get(k, column).cloned())
                .collect::<Result<Vec<Rat>, _>>()?;
            forcing[row] -= dot(&f_j, midpoint);
            for (entry, fk) in forcing.iter_mut().zip(&f_j) {
                *entry -= fk * &midpoint[row];
            }
        }
        RingFamily::Contrast => forcing[row] = contrast[column].clone(),
        RingFamily::SliceU => {
            let (_, v) = &slices[row];
            forcing[column] += dot(v, midpoint);
            for (entry, vk) in forcing.iter_mut().zip(v) {
                *entry -= vk * &midpoint[column];
            }
            forcing = forcing.into_iter().map(|x| signed(x, sheets[row])).collect();
        }
        RingFamily::SliceV => {
            let (u, _) = &slices[row];
            for (entry, uk) in forcing.iter_mut().zip(u) {
                *entry += uk * &midpoint[column];
            }
            forcing[column] -= dot(u, midpoint);
            forcing = forcing.into_iter().map(|x| signed(x, sheets[row])).collect();
        }
        RingFamily::Sheet => {
            let (u, v) = &slices[row];
            let (vx, ux) = (dot(v, midpoint), dot(u, midpoint));
            for ((entry, uk), vk) in forcing.iter_mut().zip(u).zip(v) {
                *entry = uk * &vx - vk * &ux;
            }
        }
    }
    Ok(forcing)
}

/// [definition; agent-inferred, October 12; the ring columns record §1] **The HNN's ring element
/// column law**: the executed tick as the map on one ring coordinate's column, the Word's own signed
/// tick with the element's material variation `X̂(δK x̄ + δW_c c)` added at that ring's element output
/// ([`ExecutedTick::element_variation`]). `J_(t+1) = T_t J_t + b_t(d)` for the ring coordinate `d`.
pub(crate) struct RingColumns<'a> {
    pub(crate) theta: &'a Constitution,
}

impl ColumnLaw<ExecutedTick<'_>> for RingColumns<'_> {
    type Direction = RingCoordinate;
    type Column = EndChange;
    type Error = HnnError;

    fn transport(
        &self,
        tick: &ExecutedTick<'_>,
        coordinate: &RingCoordinate,
        chi: &EndChange,
    ) -> Result<EndChange, HnnError> {
        let g = coordinate.ring;
        let (Some(ring), Some(midpoint), Some(contrast)) = (
            tick.operands.rings().get(g),
            tick.element_midpoints.get(g),
            tick.element_contrasts.get(g),
        ) else {
            return refuse("a ring column reads its ring's executed element midpoint and contrast");
        };
        let forcing = element_forcing(self.theta, ring.sheets(), coordinate, midpoint, contrast)?;
        tick.element_variation(chi, g, &forcing)
    }
}

impl ExecutedTick<'_> {
    /// [definition; agent-inferred, October 12] **One tick of a ring element material's first
    /// variation** at the forcing `δK x̄ + δW_c c` of ring `g`: the Word's own signed tick with
    /// `X̂(δK x̄ + δW_c c)` added at ring `g`'s element output, before its loaded resonator reads it
    /// ([`crate::hnn::prediction::physical_signed_tick_driven`]). `chi ↦ T_t chi + b_t`.
    pub(crate) fn element_variation(
        &self,
        chi: &EndChange,
        g: usize,
        forcing: &[Rat],
    ) -> Result<EndChange, HnnError> {
        let ring = self.operands.rings().get(g).ok_or(HnnError::Unadmitted {
            reason: "an element variation names a ring of the field",
        })?;
        let forced = crate::hnn::propagation::element_variation(ring, forcing)?;
        crate::hnn::prediction::physical_signed_tick_driven(
            self.operands,
            chi,
            self.clock,
            Some((g, &forced)),
        )
    }
}

#[cfg(test)]
mod tests {
    use super::super::gain::{station_read, tests::fixture};
    use super::*;
    use crate::hnn::field::FieldMaterial;
    use crate::hnn::ratio::{Faces, TargetPhases};
    use crate::ratio::rat;
    use num_bigint::BigInt;
    use std::sync::Arc;

    /// The gain fixture (two pumped, loaded rings and one contact) with a nonzero element material on
    /// every ring: a passive factor, a contrast port and slices, so that every family's forcing is
    /// nonzero. A physical-law fixture, not an acquired task solution.
    fn element_fixture() -> (Field, Constitution, Current) {
        let (field, mut theta, current) = fixture();
        for g in 0..field.rings().len() {
            let n = ConstitutionRead::passive_factor(&theta, g).rows();
            let matrix = |entry: &dyn Fn(usize, usize) -> Rat| {
                ExactRatMatrix::shaped(
                    n,
                    n,
                    (0..n).map(|i| (0..n).map(|j| entry(i, j)).collect()).collect(),
                )
                .unwrap()
            };
            let passive = matrix(&|i, j| match (j + n - i) % n {
                0 => rat(1, 2),
                1 => rat(1, 4),
                _ => Rat::zero(),
            });
            let contrast = matrix(&|i, j| match (j + n - i) % n {
                0 => rat(-1, 8),
                1 => rat(1, 4),
                _ => Rat::zero(),
            });
            let unit = |k: usize, value: Rat| {
                let mut v = vec![Rat::zero(); n];
                v[k % n] = value;
                v
            };
            let slices = (0..n)
                .map(|rho| {
                    (
                        unit(rho, rat(1, 2)),
                        add(&unit(rho + 1, rat(1, 4)), &unit(rho + 2, rat(1, 8))),
                    )
                })
                .collect();
            theta = theta.with_element(g, passive, contrast, slices).unwrap();
        }
        (field, theta, current)
    }

    /// **The within-Word ring return is the forward response from zero element columns, entry by
    /// entry** (the ring columns record, pin 1). At each actual opening of the fixture (Rest, then the
    /// first Word's carry received under no absorption and under complete absorption, the pumped
    /// resonators at their carried phases), every raw element coordinate of every ring (passive,
    /// contrast, slices' `u` and `v`, sheet gains) has a zero column at the opening, advanced in the
    /// Word's live tick by the ring column law ([`RingColumns`]) and read at every station through the
    /// one station read. Transposed onto the comparison's covector, `A(U)ᵀg` must equal the reverse
    /// law's ring pullback (`reference::compose_ring` over [`Word::pull_back_full`]: `−(K̄ + K̄ᵀ)f`,
    /// `Σ_t u_t c_tᵀ`, the slices' gradients and the sheet classes) as exact rationals, under each
    /// nonempty compared partition of the stations. Nonzero entries are counted per family so that the
    /// equality is not between zero returns.
    #[test]
    fn zero_element_columns_return_the_within_word_ring_pullback_entry_by_entry() {
        let (field, theta, current) = element_fixture();
        let phases =
            ReceivingPhases::declare(&field, &theta, &current, &field.receivers()[0]).unwrap();
        let source = Arc::new(
            SourceMoment::open(&field, &current)
                .continued(&field, &current, 0, &[Some(0)])
                .unwrap(),
        );
        let map = FieldMaterial::receiving_map(&theta, phases.ring()).unwrap();
        let coordinates: Vec<RingCoordinate> = (0..field.rings().len())
            .flat_map(|g| RingCoordinate::of_ring(&theta, g))
            .collect();
        let parameters = coordinates.len();
        let law = RingColumns { theta: &theta };
        let check = |opening: WordOpening, compared: [bool; 2]| {
            let mut word =
                Word::open_source_exact_received(&field, &theta, &current, source.clone(), &opening)
                    .unwrap()
                    .0;
            let zero = zeroed(&word.change().unwrap());
            let mut columns =
                TickColumns::new(coordinates.clone(), vec![zero; parameters]).unwrap();
            let rows_per_station = map.rows();
            let mut matrix = vec![vec![Rat::zero(); parameters]; phases.aperture() * rows_per_station];
            word.run_live(phases.junction_steps(), &mut |tick| {
                let t = tick.index;
                if t >= phases.first_epoch() && t <= phases.last_epoch() {
                    let offset = (t - phases.first_epoch()) * rows_per_station;
                    for (j, chi) in columns.columns().iter().enumerate() {
                        let read = station_read(tick, phases.ring(), map, &current, chi)?;
                        for (i, value) in read.into_iter().enumerate() {
                            matrix[offset + i][j] = value;
                        }
                    }
                }
                columns.advance(&law, tick)
            })
            .unwrap();
            let reads = phases
                .epochs()
                .map(|t| {
                    phases
                        .read(&field, &theta, &current, word.anchor(t, phases.ring()).unwrap())
                        .unwrap()
                })
                .collect::<Vec<_>>();
            let ratio = HolonRatio::compare_partition(
                Faces::of_reads(&reads, phases.grain()).unwrap(),
                &[0, 1],
                &TargetPhases {
                    branch: BigInt::from(0),
                    phases: vec![Rat::zero(), rat(1, 2)],
                },
                &compared,
            )
            .unwrap();
            let covector = ratio.covector().unwrap();
            let g_all = covector.logits().concat();
            let forward: Vec<Rat> = (0..parameters)
                .map(|j| matrix.iter().zip(&g_all).map(|(row, gi)| &row[j] * gi).sum())
                .collect();
            let support = word.native_source.as_ref().unwrap().3.clone();
            let diamond = Diamond::opened(&field, &phases, &support);
            let carry_out = word.reception_end().unwrap();
            let (back, _) = word
                .pull_back_full(&covector, map, &current.lift()[phases.ring()], &phases)
                .unwrap();
            let pulls = (0..field.rings().len())
                .map(|g| {
                    crate::hnn::reference::compose_ring(
                        &field,
                        &theta,
                        &back,
                        &diamond,
                        &|locus| diamond.retains(&field, locus),
                        g,
                    )
                    .unwrap()
                    .pullback
                })
                .collect::<Vec<_>>();
            let mut nonzero = std::collections::BTreeMap::<RingFamily, usize>::new();
            for (j, c) in coordinates.iter().enumerate() {
                let pull = &pulls[c.ring];
                let reverse = match c.family {
                    RingFamily::Passive => pull.passive.get(c.row, c.column).unwrap(),
                    RingFamily::Contrast => pull.contrast.get(c.row, c.column).unwrap(),
                    RingFamily::SliceU => &pull.slices[c.row].0[c.column],
                    RingFamily::SliceV => &pull.slices[c.row].1[c.column],
                    RingFamily::Sheet => &pull.classes[c.row],
                };
                assert_eq!(&forward[j], reverse, "coordinate {c:?} at {opening:?} under {compared:?}");
                if !forward[j].is_zero() {
                    *nonzero.entry(c.family).or_default() += 1;
                }
            }
            let kind = match &opening {
                WordOpening::Rest => "Rest".to_string(),
                WordOpening::Received { absorption, .. } => format!("Received ({absorption:?})"),
            };
            println!(
                "within-Word ring return at {kind} under {compared:?}: nonzero per family {nonzero:?} of {parameters}"
            );
            (carry_out, nonzero)
        };
        let masks = [[true, false], [false, true], [true, true]];
        let carry = check(WordOpening::Rest, [true, true]).0;
        let families = [
            RingFamily::Passive,
            RingFamily::Contrast,
            RingFamily::SliceU,
            RingFamily::SliceV,
            RingFamily::Sheet,
        ];
        // Every family returns nonzero wherever the second station is compared. From Rest the first
        // station precedes any element tick that reaches the receiver (the receiving ring is at rest
        // and the source ring's elements reach it through the contact only later), so there both
        // returns are zero and only their equality is asserted.
        let returns = |nonzero: &std::collections::BTreeMap<RingFamily, usize>| {
            families.iter().all(|family| nonzero.get(family).is_some_and(|&k| k > 0))
        };
        for compared in masks {
            let (_, rest) = check(WordOpening::Rest, compared);
            if compared[1] {
                assert!(returns(&rest), "every family returns at Rest under {compared:?}");
            } else {
                assert!(rest.is_empty(), "no element tick reaches the first station from Rest");
            }
            for absorption in [Absorption::Nothing, Absorption::Complete] {
                let opening = WordOpening::Received {
                    carry: carry.clone(),
                    absorption,
                };
                let (_, received) = check(opening, compared);
                if compared[1] {
                    assert!(returns(&received), "every family returns at {absorption:?} under {compared:?}");
                }
            }
        }
    }
}
