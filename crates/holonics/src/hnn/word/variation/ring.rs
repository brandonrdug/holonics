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
use crate::hnn::field::FieldMaterial;
use crate::hnn::receiving::ReceivingPhases;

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

/// [definition; agent-inferred, October 12] **A ring's raw element factors**, read from its producing
/// constitution: the passive factor `f` (`W_s = −ffᵀ`), the contrast port's shape and the slices
/// `(u_ρ, v_ρ)`. The executed operands do not determine them (`f` and `−f` give the same `W_s`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct RingFactors {
    pub(crate) passive: ExactRatMatrix,
    pub(crate) port: (usize, usize),
    pub(crate) slices: Vec<(Vec<Rat>, Vec<Rat>)>,
}

impl RingFactors {
    pub(crate) fn of(theta: &impl ConstitutionRead, ring: usize) -> Self {
        let port = theta.contrast_port(ring);
        Self {
            passive: theta.passive_factor(ring).clone(),
            port: (port.rows(), port.columns()),
            slices: theta.slices(ring).to_vec(),
        }
    }
}

impl RingCoordinate {
    /// [definition; agent-inferred, October 12] **Every raw element coordinate of ring `g`**, in
    /// family order (passive, contrast, slices' `u`, slices' `v`, sheets), each in row-major order. An
    /// enumeration under a valid ring index (the constitution's getters index it), not an admission.
    #[cfg(test)]
    pub(crate) fn of_ring(theta: &impl ConstitutionRead, ring: usize) -> Vec<Self> {
        Self::of_factors(&RingFactors::of(theta, ring), ring)
    }

    pub(crate) fn of_factors(factors: &RingFactors, ring: usize) -> Vec<Self> {
        let passive = &factors.passive;
        let port = factors.port;
        let slices = &factors.slices;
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
        push(RingFamily::Contrast, port.0, port.1);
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
    factors: &RingFactors,
    sheets: &[bool],
    coordinate: &RingCoordinate,
    midpoint: &[Rat],
    contrast: &[Rat],
) -> Result<Vec<Rat>, HnnError> {
    let n = midpoint.len();
    let (row, column) = (coordinate.row, coordinate.column);
    let passive = &factors.passive;
    let slices = &factors.slices;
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
    /// Each ring's raw element factors, indexed by ring.
    pub(crate) factors: &'a [RingFactors],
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
        let (Some(ring), Some(factors), Some(midpoint), Some(contrast)) = (
            tick.operands.rings().get(g),
            self.factors.get(g),
            tick.element_midpoints.get(g),
            tick.element_contrasts.get(g),
        ) else {
            return refuse("a ring column reads its ring's executed element midpoint and contrast");
        };
        let forcing = element_forcing(factors, ring.sheets(), coordinate, midpoint, contrast)?;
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

/// [definition; agent-inferred, October 12; the ring columns record §5] **One ring's forward return**:
/// what `reference::compose_ring` reads from the reverse sweep's element ticks, read from the ring
/// columns instead. The pullback's passive, contrast, slice and class entries are `A(U)ᵀg`; the
/// energy is the live sum `Σ_(t∈W)|x̄_t|²` over the element window; the covector is the element
/// stream's ceiling `c′_g = ⌈√(κ²_g ‖g‖²)⌉ ≥ max_(t∈W)|u_t|_∞` (a ceiling, not the reverse maximum).
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct RingReturn {
    pub(crate) passive: ExactRatMatrix,
    pub(crate) contrast: ExactRatMatrix,
    pub(crate) slices: Vec<(Vec<Rat>, Vec<Rat>)>,
    pub(crate) classes: Vec<Rat>,
    pub(crate) energy: Rat,
    pub(crate) covector: Rat,
    /// The stream's gain `κ²_g` and the comparison covector's `‖g‖²`, the ceiling's operands.
    pub(crate) stream_gain: Rat,
    pub(crate) covector_squared: Rat,
}

/// [definition; agent-inferred, October 12; the ring columns record §5] **The rings' forward returns
/// with their producing context**: the constitution's commit and every ring's raw factors, the
/// current, the receiver and its receiving map the population was opened on. A composition admits
/// them only on that same material, current and receiving map ([`Self::binds`]): the executed operands
/// do not determine the raw factors (`f` and `−f`), and the map is no operand.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct RingReturns {
    pub(crate) commit: u64,
    pub(crate) current: Current,
    pub(crate) receiver: usize,
    pub(crate) map: ExactRatMatrix,
    pub(crate) factors: Vec<RingFactors>,
    pub(crate) rings: Vec<RingReturn>,
}

impl RingReturns {
    /// Refused unless the composition's material, current and receiver are the producing ones.
    pub(crate) fn binds(
        &self,
        theta: &crate::hnn::constitution::Constitution,
        current: &Current,
        receiver: usize,
    ) -> Result<(), HnnError> {
        let same = self.commit == theta.commit()
            && &self.current == current
            && self.receiver == receiver
            && FieldMaterial::receiving_map(theta, receiver) == Some(&self.map)
            && self.factors.len() == self.rings.len()
            && self
                .factors
                .iter()
                .enumerate()
                .all(|(g, factors)| &RingFactors::of(theta, g) == factors);
        if !same {
            return refuse(
                "a ring return composes only on the material, current and receiving map that produced it",
            );
        }
        Ok(())
    }
}

/// [definition; agent-inferred, October 12; the ring columns record §5] **The ring population riding
/// one Word's run**: every raw element coordinate of every ring with a zero column at the Word's
/// opening (the within-Word return: the opening is held, and no delayed ring sensitivity is carried),
/// advanced in the Word's own tick ([`RingColumns`]) and read at every station through the producing
/// receiving map ([`super::gain::station_read`]), with each ring's element-window energy summed live.
/// It is opened by the Word's reader on exact unsplit operands only and travels with the Word (kept and
/// resumed with it); its Word's return transposes it onto the comparison's covector
/// ([`Self::returns`]). It holds no tick's record: the columns are replaced at every tick.
#[derive(Debug)]
pub(crate) struct RingRun {
    factors: Vec<RingFactors>,
    columns: TickColumns<RingCoordinate, EndChange>,
    receiving: usize,
    map: ExactRatMatrix,
    current: Current,
    first_epoch: usize,
    last_epoch: usize,
    /// Station rows (stations × receiving coordinates) by coordinate: `A(U)`.
    rows: Vec<Vec<Rat>>,
    diamond: Diamond,
    energies: Vec<Option<Rat>>,
    readout_squared: Rat,
    forms: Vec<(Rat, Rat)>,
    stations: Vec<u64>,
    producing_commit: u64,
}

impl RingRun {
    /// **Open the ring population at an unrun Word** read on `theta` (its producing constitution):
    /// refused unless the Word's operands are exact and unsplit (the lattice Word's straight-through
    /// return is its own scope) and the Word has not ticked.
    pub(crate) fn open(
        word: &Word<'_>,
        theta: &crate::hnn::constitution::Constitution,
        phases: &ReceivingPhases,
        current: &Current,
        support: &[usize],
    ) -> Result<Self, HnnError> {
        admit(&word.operands)?;
        if word.ticks() != 0 || !word.passage.is_empty() {
            return refuse("the ring population opens at its Word's unrun opening");
        }
        let field = word.field;
        let factors: Vec<RingFactors> = (0..field.rings().len())
            .map(|g| RingFactors::of(theta, g))
            .collect();
        let coordinates: Vec<RingCoordinate> = factors
            .iter()
            .enumerate()
            .flat_map(|(g, f)| RingCoordinate::of_factors(f, g))
            .collect();
        let map = FieldMaterial::receiving_map(theta, phases.ring())
            .ok_or(HnnError::MissingReceivingMap { ring: phases.ring() })?
            .clone();
        let readout = theta.readout_base(phases.ring())?;
        let zero = zeroed(&word.end_change());
        let parameters = coordinates.len();
        Ok(Self {
            factors,
            columns: TickColumns::new(coordinates, vec![zero; parameters])?,
            receiving: phases.ring(),
            current: current.clone(),
            first_epoch: phases.first_epoch(),
            last_epoch: phases.last_epoch(),
            rows: vec![Vec::new(); parameters],
            diamond: Diamond::opened(field, phases, support),
            energies: vec![None; field.rings().len()],
            readout_squared: &readout * &readout,
            forms: theta
                .channel_bases()
                .iter()
                .map(|(c, k)| (&c.0 * &c.1, &k.0 * &k.1))
                .collect(),
            stations: phases.epochs().map(|t| t as u64).collect(),
            producing_commit: theta.commit(),
            map,
        })
    }

    /// Whether a ring population can ride `word`: its operands exact and unsplit.
    pub(crate) fn admits(word: &Word<'_>) -> bool {
        admit(&word.operands).is_ok()
    }

    /// **Read the station at junction step `t`** from the columns entering it, when `t` is a
    /// receiving epoch: one row block per coordinate, appended in epoch order.
    pub(crate) fn station(
        &mut self,
        field: &Field,
        operands: &Operands,
        t: usize,
    ) -> Result<(), HnnError> {
        if t < self.first_epoch || t > self.last_epoch {
            return Ok(());
        }
        for (row, chi) in self.rows.iter_mut().zip(self.columns.columns()) {
            row.extend(super::gain::station_read(
                field,
                operands,
                self.receiving,
                &self.map,
                &self.current,
                chi,
            )?);
        }
        Ok(())
    }

    /// **Follow one executed full tick**: its station (the columns entering it), each ring's
    /// element-window energy from the tick's executed midpoint, then every column through the tick.
    pub(crate) fn advance(&mut self, tick: &ExecutedTick<'_>) -> Result<(), HnnError> {
        self.station(tick.field, tick.operands, tick.index)?;
        for (g, energy) in self.energies.iter_mut().enumerate() {
            if self.diamond.element_window(g, tick.index) {
                let midpoint = tick.element_midpoints.get(g).ok_or(HnnError::Unadmitted {
                    reason: "a ring population reads every ring's executed midpoint",
                })?;
                *energy.get_or_insert_with(Rat::zero) += dot(midpoint, midpoint);
            }
        }
        let law = RingColumns {
            factors: &self.factors,
        };
        self.columns.advance(&law, tick)
    }

    /// **The rings' forward returns** for the comparison's covector `g` on the Word's operands
    /// opened at `opened_at`: `A(U)ᵀg` by coordinate, gathered per ring, with each ring's live energy
    /// (zero where no tick lies in its window) and its element stream ceiling. Refused unless every
    /// station was read.
    pub(crate) fn returns(
        &self,
        covector: &crate::hnn::ratio::RatioCovector,
        operands: &Operands,
        opened_at: usize,
    ) -> Result<RingReturns, HnnError> {
        let logits = covector.logits().concat();
        if self.rows.iter().any(|row| row.len() != logits.len()) {
            return refuse("the ring population read every station its comparison covector reads");
        }
        let forward: Vec<Rat> = self
            .rows
            .iter()
            .map(|row| row.iter().zip(&logits).map(|(a, g)| a * g).sum())
            .collect();
        let covector_squared: Rat = logits.iter().map(|x| x * x).sum();
        let reach = Reach {
            receiver: self.receiving,
            stations: self.stations.clone(),
            entries: vec![0],
            phases: 0,
            loci: BTreeSet::new(),
        };
        let loaded = super::super::finite_gain::FiniteContactSpans::of(operands, opened_at, &reach)?
            .read(&self.forms)?;
        let mut returns: Vec<RingReturn> = self
            .factors
            .iter()
            .enumerate()
            .map(|(g, f)| {
                let n = f.passive.rows();
                let stream_gain = loaded.element_gain(g, &self.readout_squared);
                Ok(RingReturn {
                    passive: ExactRatMatrix::zero(n, f.passive.columns())?,
                    contrast: ExactRatMatrix::zero(f.port.0, f.port.1)?,
                    slices: f
                        .slices
                        .iter()
                        .map(|(u, v)| (vec![Rat::zero(); u.len()], vec![Rat::zero(); v.len()]))
                        .collect(),
                    classes: vec![Rat::zero(); f.slices.len()],
                    energy: self.energies[g].clone().unwrap_or_else(Rat::zero),
                    // No tick in the element window: the reverse reading's scale is zero there too.
                    covector: match self.energies[g] {
                        Some(_) => root_ceiling(&(&stream_gain * &covector_squared)),
                        None => Rat::zero(),
                    },
                    stream_gain,
                    covector_squared: covector_squared.clone(),
                })
            })
            .collect::<Result<_, HnnError>>()?;
        let mut passive: Vec<Vec<Vec<Rat>>> = self
            .factors
            .iter()
            .map(|f| vec![vec![Rat::zero(); f.passive.columns()]; f.passive.rows()])
            .collect();
        let mut contrast: Vec<Vec<Vec<Rat>>> = self
            .factors
            .iter()
            .map(|f| vec![vec![Rat::zero(); f.port.1]; f.port.0])
            .collect();
        for (c, value) in self.columns.directions().iter().zip(forward) {
            let part = &mut returns[c.ring];
            match c.family {
                RingFamily::Passive => passive[c.ring][c.row][c.column] = value,
                RingFamily::Contrast => contrast[c.ring][c.row][c.column] = value,
                RingFamily::SliceU => part.slices[c.row].0[c.column] = value,
                RingFamily::SliceV => part.slices[c.row].1[c.column] = value,
                RingFamily::Sheet => part.classes[c.row] = value,
            }
        }
        for ((part, p), w) in returns.iter_mut().zip(passive).zip(contrast) {
            part.passive = ExactRatMatrix::shaped(p.len(), p.first().map_or(0, Vec::len), p)?;
            part.contrast = ExactRatMatrix::shaped(w.len(), w.first().map_or(0, Vec::len), w)?;
        }
        Ok(RingReturns {
            commit: self.producing_commit,
            current: self.current.clone(),
            receiver: self.receiving,
            map: self.map.clone(),
            factors: self.factors.clone(),
            rings: returns,
        })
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
        let factors: Vec<RingFactors> = (0..field.rings().len())
            .map(|g| RingFactors::of(&theta, g))
            .collect();
        let law = RingColumns { factors: &factors };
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
                        let read = station_read(
                            tick.field,
                            tick.operands,
                            phases.ring(),
                            map,
                            &current,
                            chi,
                        )?;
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

    /// One reading of a ring-family step in a deposit: its locus, family, certified step `η` and
    /// covector scale `c`.
    fn ring_steps(
        deposit: &crate::hnn::port::Deposit,
    ) -> Vec<(crate::hnn::constitution::Locus, String, Rat, Rat, Rat)> {
        deposit
            .factors()
            .iter()
            .filter(|step| {
                matches!(
                    step.gradient,
                    crate::hnn::constitution::FactorGradient::Passive { .. }
                        | crate::hnn::constitution::FactorGradient::Slices { .. }
                )
            })
            .map(|step| {
                let family = match &step.gradient {
                    crate::hnn::constitution::FactorGradient::Passive { .. } => "passive",
                    _ => "slices",
                };
                (
                    step.gradient.locus(),
                    family.to_string(),
                    step.energy.clone(),
                    step.covector.clone(),
                    Rat::zero(),
                )
            })
            .collect()
    }

    /// **The exact Reference chain publishes through the ring columns** (the ring columns record §5,
    /// pin 2a: the exact control). Two residents on the element fixture with its field on the exact
    /// law: `A` lets the ring population ride every read Word, `B` is the reverse control. Each runs
    /// the same three ingest → refine → compare → deposit cycles (the first opens at rest, the later
    /// ones on the carried change), through the library's own chain (issuer, staged deposit,
    /// `Successors`, actual reread, publication). At every compare of `A` the test oracle composes the
    /// reverse reading of the same Word beside the forward return: every passive, contrast, slice and
    /// sheet entry and every window energy equal, and the ceiling is at least the reverse covector
    /// scale (both read as exact ratios). At the first compare the two residents hold equal states, so
    /// their staged ring steps have equal gradients and energies. The landings, the published element
    /// material, the carried change and the later faces are read for both and reported, not assumed
    /// equal: the ceiling certifies a step no larger than the reverse scale's.
    #[test]
    fn the_exact_reference_chain_publishes_through_the_ring_columns() {
        use crate::hnn::port::ExecutionPort;
        use crate::hnn::reference::{Reference, ring_parity};
        use crate::hnn::tests::support::encoded;
        let (field, theta, current) = element_fixture();
        let field = field.with_exact_word();
        let reference = Reference::campaign_one();
        let mut a = reference.mount_with(&field, &current, theta.clone()).unwrap();
        let mut b = reference
            .mount_with(&field, &current, theta)
            .unwrap()
            .with_reverse_ring_control();
        let sources: [&[usize]; 3] = [&[1, 0, 1, 1], &[0, 1, 1, 0], &[1, 1, 0, 1]];
        let targets: [&[usize]; 3] = [&[1, 0], &[0, 1], &[1, 1]];
        for (cycle, (source, target)) in sources.iter().zip(targets).enumerate() {
            let mut staged_steps = Vec::new();
            let mut readings = Vec::new();
            for (name, resident) in [("A", &mut a), ("B", &mut b)] {
                // A boundary the previous cycle's carry-out left open is closed first.
                if resident.awaiting_boundary() {
                    let admitted = resident.admitted().to_vec();
                    reference.close_aeon(resident, &admitted).unwrap();
                }
                let (moment, _) = reference
                    .ingest(resident, None, &encoded(&field, source))
                    .unwrap();
                if resident.awaiting_boundary() {
                    let admitted = resident.admitted().to_vec();
                    reference.close_aeon(resident, &admitted).unwrap();
                }
                let phases = resident.admitted()[0].clone();
                let (pending, _) = reference.refine(resident, &moment, &phases).unwrap();
                ring_parity::take();
                let (staged, compared) = reference
                    .compare(resident, pending, &encoded(&field, target))
                    .unwrap();
                let parity = ring_parity::take();
                if name == "A" {
                    assert!(!parity.is_empty(), "the forward ring return composes at every compare of A");
                    for (ring, reverse, ceiling) in &parity {
                        assert!(ceiling >= reverse);
                        println!(
                            "cycle {cycle} ring {ring}: reverse covector scale {reverse}, ceiling {ceiling}"
                        );
                    }
                } else {
                    assert!(parity.is_empty(), "the reverse control composes no forward ring return");
                }
                staged_steps.push(ring_steps(&compared.deposit));
                let logits = compared.forward.covector().unwrap().logits().to_vec();
                let deposited = reference.deposit(resident, staged).unwrap();
                let landed: Vec<String> = deposited
                    .deposit
                    .steps
                    .iter()
                    .map(|(locus, step)| format!("{locus:?}/{:?} η={}", step.family, step.step.step))
                    .collect();
                let vanished = deposited.deposit.vanished.clone();
                println!("cycle {cycle} {name}: stepped {landed:?}; vanished {vanished:?}");
                readings.push((
                    logits,
                    deposited.deposit.steps.iter().map(|(l, s)| (*l, s.family)).collect::<Vec<_>>(),
                    vanished,
                    (0..field.rings().len())
                        .map(|g| {
                            let theta = resident.constitution();
                            (
                                ConstitutionRead::passive_factor(theta, g).clone(),
                                ConstitutionRead::slices(theta, g).to_vec(),
                                ConstitutionRead::contrast_port(theta, g).clone(),
                            )
                        })
                        .collect::<Vec<_>>(),
                    resident.carried().cloned(),
                ));
            }
            // The staged ring steps: equal gradients' loci and energies at the first, equal-state
            // compare; the forward scale at least the reverse.
            let (fa, fb) = (&staged_steps[0], &staged_steps[1]);
            if cycle == 0 {
                assert_eq!(fa.len(), fb.len());
                for (x, y) in fa.iter().zip(fb) {
                    assert_eq!((&x.0, &x.1, &x.2), (&y.0, &y.1, &y.2), "equal loci, families and energies");
                    assert!(x.3 >= y.3, "the ceiling is at least the reverse scale");
                }
            }
            let (ra, rb) = (&readings[0], &readings[1]);
            println!(
                "cycle {cycle}: faces' covector equal {}; stepped families equal {}; vanished equal {}; element material equal {}; carried change equal {}",
                ra.0 == rb.0,
                ra.1 == rb.1,
                ra.2 == rb.2,
                ra.3 == rb.3,
                ra.4 == rb.4
            );
        }
    }
}
