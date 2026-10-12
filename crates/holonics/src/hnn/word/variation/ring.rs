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
    /// A loaded resonator's declared gain amplitude `g_k` (row `k`, column `0`: `C`, `K`, `D`, pump), whose
    /// variation enters its step's right side as the gain's feature (record §5h).
    Gain,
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
///
/// [agent-inferred, October 12; record §5h] A loaded ring also carries its resonator's material, whose
/// declared gain amplitudes are the ring's `Gain` coordinates.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct RingFactors {
    pub(crate) passive: ExactRatMatrix,
    pub(crate) port: (usize, usize),
    pub(crate) slices: Vec<(Vec<Rat>, Vec<Rat>)>,
    pub(crate) resonator: Option<crate::hnn::ring::ResonatorMaterial>,
}

impl RingFactors {
    pub(crate) fn of(theta: &impl ConstitutionRead, ring: usize) -> Self {
        let port = theta.contrast_port(ring);
        Self {
            passive: theta.passive_factor(ring).clone(),
            port: (port.rows(), port.columns()),
            slices: theta.slices(ring).to_vec(),
            resonator: ConstitutionRead::ring_resonator(theta, ring).cloned(),
        }
    }

    /// The declared gains of the ring's resonator (none for an unloaded ring).
    pub(crate) fn gains(&self) -> usize {
        self.resonator.as_ref().map_or(0, crate::hnn::ring::ResonatorMaterial::gain_count)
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
        push(RingFamily::Gain, factors.gains(), 1);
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
            RingFamily::Gain => false,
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
        RingFamily::Gain => unreachable!("refused above: a gain is not an element coordinate"),
    }
    Ok(forcing)
}

/// [definition; agent-inferred, October 12; the ring columns record §5h] **A loaded ring's gain
/// features at an executed tick**: each declared gain's right-side variation at the tick's executed
/// point ([`crate::hnn::ring::ResonatorMaterial::gain_features`]), on the hop its step executes.
pub(crate) fn gain_features(
    factors: &RingFactors,
    operands: &Operands,
    ring: usize,
    point: Option<&crate::hnn::word::ResonatorPoint>,
) -> Result<Vec<Vec<Rat>>, HnnError> {
    let (Some(material), Some(Some(resonator)), Some(point)) =
        (factors.resonator.as_ref(), operands.resonators().get(ring), point)
    else {
        return refuse("a gain coordinate reads its loaded ring's executed resonator point");
    };
    material.gain_features(
        point.phase,
        resonator.hop(),
        &point.displacement,
        &point.velocity,
        &point.rate,
    )
}

/// A raw coordinate's entry in a ring's pullback (passive, contrast, slices, classes). Tests only.
#[cfg(test)]
pub(crate) fn entry_of(
    passive: &ExactRatMatrix,
    contrast: &ExactRatMatrix,
    slices: &[(Vec<Rat>, Vec<Rat>)],
    classes: &[Rat],
    d: &RingCoordinate,
) -> Result<Rat, HnnError> {
    Ok(match d.family {
        RingFamily::Passive => passive.get(d.row, d.column)?.clone(),
        RingFamily::Contrast => contrast.get(d.row, d.column)?.clone(),
        RingFamily::SliceU => slices[d.row].0[d.column].clone(),
        RingFamily::SliceV => slices[d.row].1[d.column].clone(),
        RingFamily::Sheet => classes[d.row].clone(),
        RingFamily::Gain => return refuse("a gain is read from the ring's resonator return"),
    })
}

/// [definition; agent-inferred, October 12; the ring columns record §1] **The HNN's ring element
/// column law**: the executed tick as the map on one ring coordinate's column, the Word's own signed
/// tick with the element's material variation `X̂(δK x̄ + δW_c c)` added at that ring's element output
/// ([`ExecutedTick::element_variation`]). `J_(t+1) = T_t J_t + b_t(d)` for the ring coordinate `d`.
pub(crate) struct RingColumns<'a> {
    /// Each ring's raw element factors, indexed by ring.
    pub(crate) factors: &'a [RingFactors],
    /// The executed operands the columns transport through: the tick's own, or, on a lattice Word,
    /// the same maps with each chart read as its exact matrix ([`Operands::unsplit`]).
    pub(crate) operands: Option<&'a Operands>,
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
        let operands = self.operands.unwrap_or(tick.operands);
        if coordinate.family == RingFamily::Gain {
            let factors = self.factors.get(g).ok_or(HnnError::Unadmitted {
                reason: "a gain coordinate names a ring of the field",
            })?;
            let features =
                gain_features(factors, operands, g, tick.resonators.get(g).and_then(Option::as_ref))?;
            let feature = features.get(coordinate.row).ok_or(HnnError::Unadmitted {
                reason: "a gain coordinate names a declared gain of its ring's resonator",
            })?;
            return crate::hnn::prediction::physical_signed_tick_driven(
                operands,
                chi,
                tick.clock,
                Some(crate::hnn::prediction::TickForcing::Resonator(g, feature)),
                tick.recorded,
            );
        }
        let (Some(ring), Some(factors), Some(midpoint), Some(contrast)) = (
            operands.rings().get(g),
            self.factors.get(g),
            tick.element_midpoints.get(g),
            tick.element_contrasts.get(g),
        ) else {
            return refuse("a ring column reads its ring's executed element midpoint and contrast");
        };
        let forcing = element_forcing(factors, ring.sheets(), coordinate, midpoint, contrast)?;
        element_transport(operands, tick.clock, chi, g, &forcing, tick.recorded)
    }
}

/// One tick of the ring column law on `operands` at the tick's clock: the signed tick with
/// `X̂(δK x̄ + δW_c c)` added at ring `g`'s element output.
fn element_transport(
    operands: &Operands,
    clock: usize,
    chi: &EndChange,
    g: usize,
    forcing: &[Rat],
    absorbed: Option<usize>,
) -> Result<EndChange, HnnError> {
    if absorbed == Some(g) {
        return refuse("a recorded ring's own material is excluded from its Word's variation");
    }
    let ring = operands.rings().get(g).ok_or(HnnError::Unadmitted {
        reason: "an element variation names a ring of the field",
    })?;
    let forced = crate::hnn::propagation::element_variation(ring, forcing)?;
    crate::hnn::prediction::physical_signed_tick_driven(
        operands,
        chi,
        clock,
        Some(crate::hnn::prediction::TickForcing::Element(g, &forced)),
        absorbed,
    )
}

/// [definition; agent-inferred, October 12; the ring columns record §5] **One ring's forward return**:
/// what `reference::compose_ring` reads from the reverse sweep's element ticks, read forward instead.
/// The pullback's passive, contrast, slice and class entries are `A(U)ᵀg`; the energy is the live sum
/// `Σ_(t∈W)|x̄_t|²` over the element window; the covector is `max_(t∈W)|u_t|_∞`, each `u_t = X̂ᵀs̄_(t+1)`
/// read from the adjoint-only sweep ([`RingRun::returns`]): the per-return covector the certified
/// step's lattice scale reads, exactly.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct RingReturn {
    pub(crate) passive: ExactRatMatrix,
    pub(crate) contrast: ExactRatMatrix,
    pub(crate) slices: Vec<(Vec<Rat>, Vec<Rat>)>,
    pub(crate) classes: Vec<Rat>,
    pub(crate) energy: Rat,
    pub(crate) covector: Rat,
    /// The contrast port's samples `(c_t, −u_t)` at every tick of the element window, in tick order:
    /// the feature its junction handed the element, read live, and the exact per-return covector from
    /// the adjoint-only sweep.
    pub(crate) contrast_samples: Vec<crate::hnn::constitution::Sample>,
    /// A loaded ring's gains, returned forward (record §5h); `None` for an unloaded or excluded ring.
    pub(crate) resonator: Option<GainReturn>,
}

/// [definition; agent-inferred, October 12; the ring columns record §5h] **A loaded ring's gains, returned
/// forward**: per declared gain `A(U)ᵀg = Σ_t ⟨r̄_t, φ_k(t)⟩`, its live window energy `Σ_(t∈W)|φ_k(t)|²`,
/// the per-return covector `max_(t∈W)|r̄_t|_∞` with `r̄_t` the resolvent's right-hand covector from the
/// adjoint-only sweep, and whether any window tick reached the ring. What `reference::compose_return`
/// reads from the reverse sweep's resonator ticks, read forward.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct GainReturn {
    pub(crate) gradients: Vec<Rat>,
    pub(crate) energies: Vec<Rat>,
    pub(crate) covector: Rat,
    pub(crate) reached: bool,
}

/// [definition; agent-inferred, October 12; the ring columns record §5] **The rings' forward returns
/// with their producing context**: the constitution's commit and every ring's raw factors, the
/// current, the receiver and its receiving map the population was opened on. A composition admits
/// them only on that same material, current and receiving map ([`Self::binds`]): the executed operands
/// do not determine the raw factors (`f` and `−f`), and the map is no operand.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct RingReturns {
    /// The population's work, read beside its returns.
    pub(crate) reading: RingReading,
    pub(crate) commit: u64,
    pub(crate) current: Current,
    pub(crate) receiver: usize,
    pub(crate) map: ExactRatMatrix,
    pub(crate) factors: Vec<RingFactors>,
    pub(crate) rings: Vec<RingReturn>,
    /// The recorded ring, whose material its Word's variation excluded: it composes no step.
    pub(crate) excluded: Option<usize>,
    /// The covector on every ring's opening storage: the adjoint-only sweep's covector at the Word's
    /// opening, which the source ports and the moment read (record §5m).
    pub(crate) opening: Vec<Vec<Rat>>,
    /// Per contact, each tick that could reach a station with its transit's executed point read live and
    /// the transit's covector `r̄_t` from the sweep, in tick order: what the contact's channel families
    /// pull (`reference::compose_contact`).
    pub(crate) transits: Vec<Vec<crate::hnn::port::TransitTick>>,
    /// Per contact, its conductance's covector: at each end's junction `⟨v̄_r(t), a_p(t) − v̂_r(t)⟩ / S_r`,
    /// the executed drop read live and paired with the sweep's anchor covector, and at its transit
    /// `(2h/G²)⟨r̄_t, ω_t⟩ − (2/G²)⟨ā_to − ā_from, ω_t⟩`
    /// ([`crate::hnn::propagation::transit_conductance_covector`]).
    pub(crate) conductance: Vec<Rat>,
    /// Per ring, each window tick before the last station with its exact element covector `u_t` from
    /// the adjoint-only sweep; zero at every other tick by causality. Read by the test oracle's residual
    /// identity.
    #[cfg(test)]
    pub(crate) element_covectors: Vec<Vec<(usize, Vec<Rat>)>>,
    /// Per loaded ring, each window tick before the last station with its resolvent's covector `r̄_t`
    /// from the sweep. Read by the test oracle's residual identity.
    #[cfg(test)]
    pub(crate) resonator_covectors: Vec<Vec<(usize, Vec<Rat>)>>,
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

/// [definition; agent-inferred, October 12; the ring columns record §5, §5q] **The ring population's work**:
/// the live parameter columns `P` (the loaded rings' gains), the element coordinates the sweep returns, the
/// column-ticks `P × steps` admitted before the Word advanced, the column-ticks actually followed, the ticks
/// the return's adjoint-only sweep carried its one covector through (§5g), the largest exact bits the live
/// columns held at once, and the station readings' exact bits at the return. Readings of the population,
/// not of the physical field.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct RingReading {
    pub(crate) parameters: usize,
    pub(crate) swept_parameters: usize,
    pub(crate) swept_ticks: usize,
    pub(crate) admitted_column_ticks: usize,
    pub(crate) column_ticks: usize,
    pub(crate) peak_column_bits: u64,
    pub(crate) station_bits: u64,
}

/// The exact bits of every value a column holds.
fn column_bits(chi: &EndChange) -> Result<u64, HnnError> {
    values(chi).try_fold(0u64, |bits, value| {
        bits.checked_add(value.numer().bits())
            .and_then(|n| n.checked_add(value.denom().bits()))
            .ok_or(HnnError::CountOverflow)
    })
}

/// [definition; agent-inferred, October 12; the ring columns record §5, §5q] **The ring population riding
/// one Word's run** (the within-Word return: the opening is held, and no delayed ring sensitivity is
/// carried). Every raw element coordinate `d` of every free ring returns through the adjoint-only sweep:
/// `A(U)ᵀg[d] = Σ_(t∈W) ⟨u_t, φ_t(d)⟩`, with `φ_t(d) = δK x̄_t + δW_c c_t` the column law's own forcing
/// ([`element_forcing`]) at the window tick's executed midpoint and contrast, read live and dropped with
/// the Word, and `u_t = X̂ᵀs̄_(t+1)` from the sweep. That is the forward column's station pairing by
/// linearity, and it costs one sweep instead of one live column per coordinate per tick (§5q: on the
/// joined text field's 58-wide ring the columns took about 9 s a region). A loaded ring's declared gains
/// keep their zero columns at the Word's opening, advanced in the Word's own tick ([`RingColumns`]) and
/// read at every station through the producing receiving map ([`super::gain::station_read`]); each
/// ring's element-window energy is summed live.
/// The per-return covectors `u_t = X̂ᵀs̄_(t+1)` the certified step's lattice scale reads are not
/// carried here: the return reads them by the adjoint-only sweep (§5g), one covector carried backward
/// through the transposed signed ticks at their clocks. The population is opened by the Word's reader
/// on the executed operands with every chart read as its exact matrix ([`Operands::unsplit`]), travels
/// with the Word (kept and resumed with it), and its Word's return transposes it onto the comparison's
/// covector ([`Self::returns`]).
#[derive(Debug)]
pub(crate) struct RingRun {
    factors: Vec<RingFactors>,
    columns: TickColumns<RingCoordinate, EndChange>,
    receiving: usize,
    map: ExactRatMatrix,
    current: Current,
    first_epoch: usize,
    last_epoch: usize,
    /// Station rows (stations × receiving coordinates) by gain coordinate: `A(U)`.
    rows: Vec<Vec<Rat>>,
    /// The stations read so far: the sweep injects every one.
    stations: usize,
    diamond: Diamond,
    energies: Vec<Option<Rat>>,
    /// Per ring, each element-window tick and the contrast its junction handed the element: the
    /// contrast port's features, read live.
    contrasts: Vec<Vec<(usize, Vec<Rat>)>>,
    /// Per free ring, every tick before the last station with the element's executed midpoint `x̄_t` and
    /// contrast `c_t`, read live: what the element coordinates' forcing `φ_t(d)` is read from and paired
    /// with the sweep's `u_t`. Every such tick, not only the element window: the forcing's definition
    /// (the forward column) reads every tick's actual midpoint, and `u_t` vanishes where no station is
    /// reached.
    forcings: Vec<Vec<(usize, [Vec<Rat>; 2])>>,
    /// Per loaded ring, each declared gain's window energy `Σ_(t∈W)|φ_k(t)|²`, read live (`None` until
    /// a window tick reaches the ring).
    gain_energies: Vec<Option<Vec<Rat>>>,
    /// A zero change of the Word's shape: the sweep's covector template.
    zero: EndChange,
    /// The refinement clock at the Word's opening: the sweep's pump phases read `opened_at + t`.
    opened_at: usize,
    /// The executed operands with every chart read as its exact matrix: the maps the columns follow.
    operands: Operands,
    producing_commit: u64,
    reading: RingReading,
    /// The recorded ring, whose material its Word's variation excludes.
    excluded: Option<usize>,
    /// Per contact, each tick whose transit could reach a station (`t + 1 + min(o_g, o_h) ≤ e_last`) with
    /// its executed point `[u, w, ω]`: its state at the tick's start and its midpoint rate, read live.
    transit_points: Vec<Vec<(usize, [Vec<Rat>; 3])>>,
    /// Per ring, each junction step that could reach a station (`t + o_r ≤ e_last`) with, per incident
    /// contact in incidence order, the executed drop `a_p − v̂` across it, read live.
    junction_drops: Vec<Vec<(usize, Vec<Vec<Rat>>)>>,
}

impl RingRun {
    /// **Open the ring population at an unrun Word** read on `theta` (its producing constitution):
    /// refused unless the Word's tick is linear in its state ([`Self::admits`]) and the Word has not
    /// ticked. A lattice Word is admitted in the declared straight-through chart; on a recorded Word the
    /// recorded ring's material is excluded and its element output absorbed (the Word's own recording
    /// admission binds the port).
    pub(crate) fn open(
        word: &Word<'_>,
        theta: &crate::hnn::constitution::Constitution,
        phases: &ReceivingPhases,
        current: &Current,
        support: &[usize],
    ) -> Result<Self, HnnError> {
        if !Self::admits(word) {
            return refuse("a ring population rides a Word whose tick is linear: no saturating resonator");
        }
        if word.ticks() != 0 || !word.passage.is_empty() {
            return refuse("the ring population opens at its Word's unrun opening");
        }
        let field = word.field;
        let factors: Vec<RingFactors> = (0..field.rings().len())
            .map(|g| RingFactors::of(theta, g))
            .collect();
        // A recorded ring's material is excluded (R6's `Π_int′`): its coordinates are not opened.
        let excluded = word.recording.as_ref().map(|recording| recording.ring);
        // Only the gains ride as live columns; the element coordinates return through the sweep.
        let (coordinates, elements): (Vec<RingCoordinate>, Vec<RingCoordinate>) = factors
            .iter()
            .enumerate()
            .filter(|(g, _)| excluded != Some(*g))
            .flat_map(|(g, f)| RingCoordinate::of_factors(f, g))
            .partition(|c| c.family == RingFamily::Gain);
        let map = FieldMaterial::receiving_map(theta, phases.ring())
            .ok_or(HnnError::MissingReceivingMap { ring: phases.ring() })?
            .clone();
        let zero = zeroed(&word.end_change());
        let parameters = coordinates.len();
        // The whole population is counted before the Word advances: the parameter columns, each
        // followed for at most the Word's junction steps.
        let diamond = Diamond::opened(field, phases, support);
        let admitted_column_ticks = parameters
            .checked_mul(phases.junction_steps())
            .ok_or(HnnError::CountOverflow)?;
        Ok(Self {
            factors,
            columns: TickColumns::new(coordinates, vec![zero.clone(); parameters])?,
            receiving: phases.ring(),
            current: current.clone(),
            first_epoch: phases.first_epoch(),
            last_epoch: phases.last_epoch(),
            rows: vec![Vec::new(); parameters],
            stations: 0,
            diamond,
            energies: vec![None; field.rings().len()],
            contrasts: vec![Vec::new(); field.rings().len()],
            forcings: vec![Vec::new(); field.rings().len()],
            gain_energies: vec![None; field.rings().len()],
            zero,
            opened_at: word.opened_at(),
            operands: word.operands.clone().unsplit()?,
            producing_commit: theta.commit(),
            excluded,
            transit_points: vec![Vec::new(); field.contacts().len()],
            junction_drops: vec![Vec::new(); field.rings().len()],
            reading: RingReading {
                parameters,
                swept_parameters: elements.len(),
                swept_ticks: 0,
                admitted_column_ticks,
                column_ticks: 0,
                peak_column_bits: 0,
                station_bits: 0,
            },
            map,
        })
    }

    /// [definition; agent-inferred, October 12; the ring columns record §5c] **Whether a ring
    /// population can ride `word`**: its executed tick is linear in its state (no saturating
    /// resonator). On a lattice Word the population follows the executed straight-through map, the
    /// executed charts with the splits read as the identity, which is the map the reverse reading
    /// transposes; it is not a derivative of a split or of a recalculated chart. A recorded Word is
    /// admitted with its recorded ring excluded and that ring's element output absorbed (§5e).
    pub(crate) fn admits(word: &Word<'_>) -> bool {
        word.operands
            .resonators()
            .iter()
            .flatten()
            .all(|r| r.material().saturation().is_none())
    }

    /// **Read the station at junction step `t`** from the columns entering it, when `t` is a
    /// receiving epoch: one row block per coordinate, appended in epoch order.
    pub(crate) fn station(&mut self, field: &Field, t: usize) -> Result<(), HnnError> {
        if t < self.first_epoch || t > self.last_epoch {
            return Ok(());
        }
        let read = |chi: &EndChange| {
            super::gain::station_read(field, &self.operands, self.receiving, &self.map, &self.current, chi)
        };
        for (row, chi) in self.rows.iter_mut().zip(self.columns.columns()) {
            row.extend(read(chi)?);
        }
        self.stations += 1;
        Ok(())
    }

    /// [definition; agent-inferred, October 12; the ring columns record §5m] **Read junction step `t`'s
    /// executed drops**: per ring whose junction at `t` could reach a station (`t + o_r ≤ e_last`), the
    /// drop `a_p − v̂` across each incident contact, the primal a conductance's covector pairs with the
    /// sweep's anchor covector ([`crate::hnn::propagation::conductance_covector`]).
    pub(crate) fn junction(&mut self, t: usize, anchors: &[Vec<Rat>], arrivals: &[[Vec<Rat>; 2]]) {
        for (r, drops) in self.junction_drops.iter_mut().enumerate() {
            if !self.diamond.observe(r).is_some_and(|o| t + o <= self.last_epoch) {
                continue;
            }
            let (Some(anchor), incident) = (anchors.get(r), self.operands.incident(r)) else {
                continue;
            };
            let drop = incident
                .iter()
                .map(|&a| crate::ratio::linear::vector::sub(&arrivals[a][self.operands.end_slot(a, r)], anchor))
                .collect();
            drops.push((t, drop));
        }
    }

    /// **Follow one executed full tick**: its station (the columns entering it), each ring's
    /// element-window energy from the tick's executed midpoint, then every column through the tick.
    pub(crate) fn advance(&mut self, tick: &ExecutedTick<'_>) -> Result<(), HnnError> {
        self.station(tick.field, tick.index)?;
        self.junction(tick.index, tick.anchors, tick.arrivals);
        for (a, points) in self.transit_points.iter_mut().enumerate() {
            let (g, h) = tick.field.contact(a).ends();
            let observed = match (self.diamond.observe(g), self.diamond.observe(h)) {
                (Some(x), Some(y)) => Some(x.min(y)),
                (x, None) | (None, x) => x,
            };
            if !observed.is_some_and(|o| tick.index + 1 + o <= self.last_epoch) {
                continue;
            }
            let (Some([displacement, rate]), Some(midpoint)) =
                (tick.contact_states.get(a), tick.contact_midpoints.get(a))
            else {
                return refuse("a ring population reads every contact's executed state and midpoint");
            };
            points.push((tick.index, [displacement.clone(), rate.clone(), midpoint.clone()]));
        }
        if tick.index < self.last_epoch {
            for (g, forcings) in self.forcings.iter_mut().enumerate() {
                if self.excluded == Some(g) {
                    continue;
                }
                let (Some(midpoint), Some(contrast)) =
                    (tick.element_midpoints.get(g), tick.element_contrasts.get(g))
                else {
                    return refuse("a ring population reads every ring's executed midpoint and contrast");
                };
                forcings.push((tick.index, [midpoint.clone(), contrast.clone()]));
            }
        }
        for (g, energy) in self.energies.iter_mut().enumerate() {
            if self.excluded != Some(g) && self.diamond.element_window(g, tick.index) {
                let (Some(midpoint), Some(contrast)) =
                    (tick.element_midpoints.get(g), tick.element_contrasts.get(g))
                else {
                    return refuse("a ring population reads every ring's executed midpoint and contrast");
                };
                *energy.get_or_insert_with(Rat::zero) += dot(midpoint, midpoint);
                self.contrasts[g].push((tick.index, contrast.clone()));
                let gains = self.factors[g].gains();
                if gains > 0 {
                    let features = gain_features(
                        &self.factors[g],
                        &self.operands,
                        g,
                        tick.resonators.get(g).and_then(Option::as_ref),
                    )?;
                    let energies = self.gain_energies[g].get_or_insert_with(|| vec![Rat::zero(); gains]);
                    for (energy, feature) in energies.iter_mut().zip(&features) {
                        *energy += dot(feature, feature);
                    }
                }
            }
        }
        let law = RingColumns {
            factors: &self.factors,
            operands: Some(&self.operands),
        };
        // Every column this tick transports is charged before any moves.
        let moved = self
            .columns
            .directions()
            .len()
            .checked_add(self.reading.column_ticks)
            .ok_or(HnnError::CountOverflow)?;
        if moved > self.reading.admitted_column_ticks {
            return refuse("the ring population stays within the column-ticks admitted at its opening");
        }
        self.columns.advance(&law, tick)?;
        self.reading.column_ticks = moved;
        self.read_bits()
    }

    /// The live columns' exact bits, their largest so far kept.
    fn read_bits(&mut self) -> Result<(), HnnError> {
        let mut bits = 0u64;
        for chi in self.columns.columns() {
            bits = bits
                .checked_add(column_bits(chi)?)
                .ok_or(HnnError::CountOverflow)?;
        }
        self.reading.peak_column_bits = self.reading.peak_column_bits.max(bits);
        Ok(())
    }

    /// **The rings' forward returns** for the comparison's covector `g`: `A(U)ᵀg` by coordinate,
    /// gathered per ring, with each ring's live energy (zero where no tick lies in its window), and its
    /// per-return covectors `u_t` from the adjoint-only sweep (§5g). Refused unless every station was
    /// read.
    pub(crate) fn returns(
        &self,
        field: &Field,
        covector: &crate::hnn::ratio::RatioCovector,
    ) -> Result<RingReturns, HnnError> {
        let logits = covector.logits().concat();
        if self.stations != self.last_epoch + 1 - self.first_epoch
            || logits.len() != self.stations * self.map.rows()
            || self.rows.iter().any(|row| row.len() != logits.len())
        {
            return refuse("the ring population read every station its comparison covector reads");
        }
        let forward: Vec<Rat> = self
            .rows
            .iter()
            .map(|row| row.iter().zip(&logits).map(|(a, g)| a * g).sum())
            .collect();
        // [definition; agent-inferred, October 12; the ring columns record §5g] **The adjoint-only
        // sweep.** One covector is carried backward through the transposed signed ticks at their clocks
        // (the operands and the pump phase only, never the past primal), each station's covector
        // `P^(−τ)Rᵀg_j` injected at its junction. Every window tick's exact element covector
        // `u_t = X̂ᵀs̄_(t+1)` is read off it, with no record of the passage and no inverse of a tick.
        let rows_per_station = self.map.rows();
        let map_t = self.map.transpose()?;
        let lift = &self.current.lift()[self.receiving];
        let station = |t: usize| -> Result<Vec<Rat>, HnnError> {
            let j = t - self.first_epoch;
            let g = &logits[j * rows_per_station..(j + 1) * rows_per_station];
            Ok(field.ring(self.receiving).rotate(&map_t.apply(g)?, &-lift.clone()))
        };
        let zero_waves: Vec<Vec<Rat>> = self.zero.storage.clone();
        let zero_outgoing: Vec<Vec<Vec<Rat>>> = (0..self.operands.rings().len())
            .map(|ring| {
                self.operands
                    .incident(ring)
                    .iter()
                    .map(|_| vec![Rat::zero(); self.zero.storage[ring].len()])
                    .collect()
            })
            .collect();
        let last = station(self.last_epoch)?;
        let (storage, arrivals, anchors) = crate::hnn::prediction::physical_junctions_transpose(
            &self.operands,
            &zero_waves,
            &zero_waves,
            &zero_outgoing,
            Some((self.receiving, &last)),
        )?;
        // [definition; agent-inferred, October 12; record §5m] Each contact's conductance covector,
        // `Σ ⟨v̄_r(t), a_p(t) − v̂_r(t)⟩ / S_r` over its two ends' junctions, and each contact's transit
        // ticks: the executed point read live, the covector `r̄_t` from this sweep.
        let mut conductance = vec![Rat::zero(); self.transit_points.len()];
        let pair_junction = |conductance: &mut [Rat], t: usize, anchors: &[Vec<Rat>]| {
            for (r, drops) in self.junction_drops.iter().enumerate() {
                let Ok(at) = drops.binary_search_by_key(&t, |(tick, _)| *tick) else {
                    continue;
                };
                let total = crate::hnn::word::admittance_total(&self.operands, r);
                for (&a, drop) in self.operands.incident(r).iter().zip(&drops[at].1) {
                    conductance[a] += dot(&anchors[r], drop) / &total;
                }
            }
        };
        pair_junction(&mut conductance, self.last_epoch, &anchors);
        let mut transits: Vec<Vec<crate::hnn::port::TransitTick>> = vec![Vec::new(); self.transit_points.len()];
        let mut after = EndChange {
            storage,
            arrivals,
            ..self.zero.clone()
        };
        let mut scales = vec![Rat::zero(); self.factors.len()];
        let mut element_covectors: Vec<Vec<(usize, Vec<Rat>)>> = vec![Vec::new(); self.factors.len()];
        // Every tick's element covector on every free ring, for the element coordinates' returns.
        let mut swept: Vec<Vec<(usize, Vec<Rat>)>> = vec![Vec::new(); self.factors.len()];
        let mut gain_scales = vec![Rat::zero(); self.factors.len()];
        #[cfg(test)]
        let mut resonator_covectors: Vec<Vec<(usize, Vec<Rat>)>> = vec![Vec::new(); self.factors.len()];
        for t in (0..self.last_epoch).rev() {
            let injected = if t >= self.first_epoch { Some(station(t)?) } else { None };
            let (before, adjoint) = crate::hnn::prediction::physical_signed_tick_transpose(
                &self.operands,
                &after,
                self.opened_at + t,
                self.excluded,
                injected.as_deref().map(|covector| (self.receiving, covector)),
            )?;
            pair_junction(&mut conductance, t, &adjoint.anchors);
            for (a, (points, solved)) in self.transit_points.iter().zip(&adjoint.transits).enumerate() {
                if let Ok(at) = points.binary_search_by_key(&t, |(tick, _)| *tick) {
                    let [displacement, rate, midpoint] = &points[at].1;
                    // The transit's own conductance term, at the covector on its arrivals after the tick.
                    let contact = &self.operands.contacts()[a];
                    let (select_from, select_to) = contact.selection();
                    let exchange: Vec<Rat> = select_from
                        .iter()
                        .zip(select_to)
                        .map(|(&i, &j)| &after.arrivals[a][1][j] - &after.arrivals[a][0][i])
                        .collect();
                    conductance[a] += crate::hnn::propagation::transit_conductance_covector(
                        contact.conductance(),
                        self.operands.step(),
                        solved,
                        &exchange,
                        midpoint,
                    );
                    transits[a].push(crate::hnn::port::TransitTick {
                        tick: t,
                        solved: solved.clone(),
                        displacement: displacement.clone(),
                        rate: rate.clone(),
                        midpoint: midpoint.clone(),
                    });
                }
            }
            for (g, r) in adjoint.resonators.into_iter().enumerate() {
                let Some(r) = r else { continue };
                if self.excluded == Some(g) || self.factors[g].gains() == 0 || !self.diamond.element_window(g, t)
                {
                    continue;
                }
                for x in &r {
                    if x.abs() > gain_scales[g] {
                        gain_scales[g] = x.abs();
                    }
                }
                // Only the test oracle reads the per-tick covectors; production keeps their scale alone.
                #[cfg(test)]
                resonator_covectors[g].push((t, r));
            }
            for (g, u) in adjoint.elements.into_iter().enumerate() {
                if self.excluded == Some(g) {
                    continue;
                }
                swept[g].push((t, u.clone()));
                if !self.diamond.element_window(g, t) {
                    continue;
                }
                for x in &u {
                    if x.abs() > scales[g] {
                        scales[g] = x.abs();
                    }
                }
                element_covectors[g].push((t, u));
            }
            after = before;
        }
        for ticks in &mut element_covectors {
            ticks.reverse();
        }
        for ticks in &mut transits {
            ticks.reverse();
        }
        // The sweep's covector at the Word's opening: on every ring's opening storage.
        let opening = after.storage.clone();
        #[cfg(test)]
        for ticks in &mut resonator_covectors {
            ticks.reverse();
        }
        // The contrast port's samples at every window tick: `(c_t, −u_t)`, the feature read live and the
        // covector from the sweep (every window tick precedes the last station).
        let mut contrast_samples: Vec<Vec<crate::hnn::constitution::Sample>> = Vec::new();
        for (g, ticks) in self.contrasts.iter().enumerate() {
            let covectors: std::collections::BTreeMap<usize, &Vec<Rat>> = element_covectors[g]
                .iter()
                .map(|(t, u)| (*t, u))
                .collect();
            let zero = vec![Rat::zero(); self.factors[g].passive.rows()];
            contrast_samples.push(
                ticks
                    .iter()
                    .map(|(t, contrast)| crate::hnn::constitution::Sample {
                        weight: integer(1),
                        feature: contrast.clone(),
                        covector: covectors
                            .get(t)
                            .copied()
                            .unwrap_or(&zero)
                            .iter()
                            .map(|x| -x.clone())
                            .collect(),
                        masses: None,
                    })
                    .collect(),
            );
        }
        // [definition; agent-inferred, October 12; record §5q] Every element coordinate's return from the sweep:
        // `Σ_t ⟨u_t, φ_t(d)⟩` over every tick before the last station, the column law's forcing at the tick's live
        // midpoint and contrast paired with the tick's exact element covector.
        let mut elements: Vec<(RingCoordinate, Rat)> = Vec::new();
        for (g, f) in self.factors.iter().enumerate() {
            if self.excluded == Some(g) {
                continue;
            }
            let sheets = self.operands.rings()[g].sheets();
            let live: std::collections::BTreeMap<usize, &[Vec<Rat>; 2]> =
                self.forcings[g].iter().map(|(t, forcing)| (*t, forcing)).collect();
            let ticks = swept[g]
                .iter()
                .filter(|(_, u)| u.iter().any(|x| !x.is_zero()))
                .map(|(t, u)| {
                    live.get(t).map(|[x, c]| (u, x, c)).ok_or(HnnError::Unadmitted {
                        reason: "every swept element tick has its live midpoint and contrast",
                    })
                })
                .collect::<Result<Vec<_>, HnnError>>()?;
            for coordinate in RingCoordinate::of_factors(f, g) {
                if coordinate.family == RingFamily::Gain {
                    continue;
                }
                let mut value = Rat::zero();
                for (u, midpoint, contrast) in &ticks {
                    value += dot(u, &element_forcing(f, sheets, &coordinate, midpoint, contrast)?);
                }
                elements.push((coordinate, value));
            }
        }
        let mut returns: Vec<RingReturn> = self
            .factors
            .iter()
            .enumerate()
            .map(|(g, f)| {
                let n = f.passive.rows();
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
                    covector: scales[g].clone(),
                    contrast_samples: std::mem::take(&mut contrast_samples[g]),
                    resonator: (self.excluded != Some(g) && f.gains() > 0).then(|| GainReturn {
                        gradients: vec![Rat::zero(); f.gains()],
                        energies: self.gain_energies[g]
                            .clone()
                            .unwrap_or_else(|| vec![Rat::zero(); f.gains()]),
                        covector: gain_scales[g].clone(),
                        reached: self.gain_energies[g].is_some(),
                    }),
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
        for (c, value) in self.columns.directions().iter().cloned().zip(forward).chain(elements) {
            let part = &mut returns[c.ring];
            match c.family {
                RingFamily::Passive => passive[c.ring][c.row][c.column] = value,
                RingFamily::Contrast => contrast[c.ring][c.row][c.column] = value,
                RingFamily::SliceU => part.slices[c.row].0[c.column] = value,
                RingFamily::SliceV => part.slices[c.row].1[c.column] = value,
                RingFamily::Sheet => part.classes[c.row] = value,
                RingFamily::Gain => {
                    let gains = part.resonator.as_mut().ok_or(HnnError::Unadmitted {
                        reason: "a gain coordinate's ring returns its gains",
                    })?;
                    gains.gradients[c.row] = value;
                }
            }
        }
        for ((part, p), w) in returns.iter_mut().zip(passive).zip(contrast) {
            part.passive = ExactRatMatrix::shaped(p.len(), p.first().map_or(0, Vec::len), p)?;
            part.contrast = ExactRatMatrix::shaped(w.len(), w.first().map_or(0, Vec::len), w)?;
        }
        let mut reading = self.reading.clone();
        reading.swept_ticks = self.last_epoch;
        for value in self.rows.iter().flatten() {
            reading.station_bits = reading
                .station_bits
                .checked_add(value.numer().bits())
                .and_then(|n| n.checked_add(value.denom().bits()))
                .ok_or(HnnError::CountOverflow)?;
        }
        Ok(RingReturns {
            reading,
            excluded: self.excluded,
            opening,
            transits,
            conductance,
            commit: self.producing_commit,
            current: self.current.clone(),
            receiver: self.receiving,
            map: self.map.clone(),
            factors: self.factors.clone(),
            rings: returns,
            #[cfg(test)]
            element_covectors,
            #[cfg(test)]
            resonator_covectors,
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
        let law = RingColumns {
            factors: &factors,
            operands: None,
        };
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
            let gains = (0..field.rings().len())
                .map(|g| {
                    crate::hnn::reference::reverse_gains(&theta, &back, &diamond, field.step(), g)
                        .unwrap()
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
                    RingFamily::Gain => &gains[c.ring].as_ref().unwrap().gradients[c.row],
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

    /// **The exact Reference chain publishes through the ring columns** (the ring columns record §5,
    /// pin 2a: the exact control). Two residents on the element fixture with its field on the exact
    /// law: `A` lets the ring population ride every read Word, `B` is the reverse control. Each runs
    /// the same three ingest → refine → compare → deposit cycles (the first opens at rest, the later
    /// ones on the carried change), through the library's own chain (issuer, staged deposit,
    /// `Successors`, actual reread, publication). At every compare of `A` the test oracle composes the
    /// reverse reading of the same Word beside the forward return, and every passive, contrast, slice
    /// and sheet entry, every window energy and every per-return covector scale equal it exactly. The
    /// two residents' staged deposits are then equal at every cycle, and so are what each publishes:
    /// the deposit's reading (its steps, landings and vanished families), the constitution, the carried
    /// change and the next compare's faces. The landings are printed per cycle.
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
        let mut ring_landings = [0usize; 2];
        for (cycle, (source, target)) in sources.iter().zip(targets).enumerate() {
            let mut cycles = Vec::new();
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
                ring_parity::take_gains();
                ring_parity::take_contacts();
                let (staged, compared) = reference
                    .compare(resident, pending, &encoded(&field, target))
                    .unwrap();
                let parity = ring_parity::take();
                let gains = ring_parity::take_gains();
                let contacts = ring_parity::take_contacts();
                let work = ring_parity::work();
                // Record §5m: the population's opening covector, transit covectors and conductance
                // covectors are the reverse reading's on an exact Word.
                if name == "A" {
                    assert_eq!(contacts.len(), 1, "A's return reads its contacts and opening forward beside the reverse");
                    let c = &contacts[0];
                    assert!(c.compared > 0, "the two readings share transit ticks");
                    assert_eq!(c.residual, 0, "on an exact Word every shared transit covector is equal");
                    assert_eq!(c.conductance[0], c.conductance[1], "the conductance covectors are equal");
                    assert_eq!(c.opening[0], c.opening[1], "the opening covectors are equal");
                    assert!(c.opening[1].iter().flatten().any(|x| !x.is_zero()), "the opening covector is nonzero");
                    println!("cycle {cycle} A contacts: {} shared transit ticks, conductance {:?}", c.compared, c.conductance[1]);
                } else {
                    assert!(contacts.is_empty(), "the reverse control reads no forward contacts");
                }
                let loaded = (0..field.rings().len())
                    .filter(|&g| FieldMaterial::ring_resonator(resident.constitution(), g).is_some())
                    .count();
                if name == "A" {
                    assert_eq!(gains.len(), loaded, "every loaded ring's gains compose forward at A");
                    for (ring, reverse, forward, explained) in &gains {
                        assert_eq!(forward, reverse);
                        assert_eq!(*explained, 0, "on an exact Word no residual moves a gain");
                        println!("cycle {cycle} ring {ring}: gains' per-return covector scale {forward}");
                    }
                } else {
                    assert!(gains.is_empty(), "the reverse control composes no forward gain return");
                }
                if name == "A" {
                    assert_eq!(work.len(), 1, "one ring population rode A's compared Word");
                    let w = &work[0];
                    assert!(w.column_ticks <= w.admitted_column_ticks);
                    println!(
                        "cycle {cycle} A population: {} parameter columns, {} swept ticks, {} of {} admitted column-ticks, peak column bits {}, station bits {}",
                        w.parameters,
                        w.swept_ticks,
                        w.column_ticks,
                        w.admitted_column_ticks,
                        w.peak_column_bits,
                        w.station_bits
                    );
                    assert_eq!(parity.len(), field.rings().len(), "every ring composes forward at A");
                    for (ring, reverse, forward, explained) in &parity {
                        assert_eq!(forward, reverse);
                        assert_eq!(*explained, 0, "on an exact Word no residual moves an entry");
                        println!("cycle {cycle} ring {ring}: per-return covector scale {forward}");
                    }
                } else {
                    assert!(parity.is_empty(), "the reverse control composes no forward ring return");
                }
                let deposit = compared.deposit.clone();
                let faces = compared.forward.clone();
                let deposited = reference.deposit(resident, staged).unwrap();
                let landed: Vec<String> = deposited
                    .deposit
                    .steps
                    .iter()
                    .filter(|(locus, step)| {
                        !deposited.deposit.vanished.contains(&(*locus, step.family))
                    })
                    .map(|(locus, step)| format!("{locus:?}/{:?} η={}", step.family, step.step.step))
                    .collect();
                println!("cycle {cycle} {name}: landed {landed:?}");
                if name == "A" {
                    ring_landings[0] += landed
                        .iter()
                        .filter(|l| l.contains("/Passive") || l.contains("/Slices"))
                        .count();
                } else {
                    ring_landings[1] += landed
                        .iter()
                        .filter(|l| l.contains("/Passive") || l.contains("/Slices"))
                        .count();
                }
                cycles.push((
                    deposit,
                    faces,
                    deposited.deposit,
                    resident.constitution().clone(),
                    resident.carried().cloned(),
                ));
            }
            let (ra, rb) = (&cycles[0], &cycles[1]);
            assert_eq!(ra.0, rb.0, "cycle {cycle}: the staged deposits are equal");
            assert_eq!(ra.1, rb.1, "cycle {cycle}: the compared faces are equal");
            assert_eq!(ra.2, rb.2, "cycle {cycle}: the deposit readings are equal");
            assert_eq!(ra.3, rb.3, "cycle {cycle}: the published constitutions are equal");
            assert_eq!(ra.4, rb.4, "cycle {cycle}: the carried changes are equal");
        }
        println!(
            "ring factor families landed over three cycles: forward {} and reverse control {}",
            ring_landings[0], ring_landings[1]
        );
        assert!(ring_landings[0] > 0, "the ring factor families land through the forward return");
    }

    /// **The lattice Reference chain reads its ring return beside the split reverse** (the ring columns
    /// record §5c, pin 2c). The element fixture on its declared lattices: charted solves, split primal
    /// transients and a reverse reading that splits its own adjoints. `A` lets the ring population ride
    /// (the executed straight-through map, exact); `B` is the reverse control. At every compare of `A`
    /// the test oracle checks, for every raw coordinate, that the reverse entry less the forward entry is
    /// exactly `Σ_t ⟨û_t − u_t, forcing_t(d)⟩` (the split element adjoints' residual paired with the
    /// forcing), and that the window energies are equal. At every cycle the two residents land the same
    /// families at the same steps, publish equal ring material (passive factor, slices, contrast port),
    /// carry equal changes and compare equal faces; the staged deposits, the deposit readings and the
    /// contrast laws' sub-lattice state are read and reported (they differ by the split).
    #[test]
    fn the_lattice_reference_chain_reads_its_ring_return_beside_the_split_reverse() {
        use crate::hnn::port::ExecutionPort;
        use crate::hnn::reference::{Reference, ring_parity};
        use crate::hnn::tests::support::encoded;
        let (field, theta, current) = element_fixture();
        assert!(field.word_lattice().is_some(), "the declared field carries its lattices");
        let reference = Reference::campaign_one();
        let mut a = reference.mount_with(&field, &current, theta.clone()).unwrap();
        let mut b = reference
            .mount_with(&field, &current, theta)
            .unwrap()
            .with_reverse_ring_control();
        let sources: [&[usize]; 3] = [&[1, 0, 1, 1], &[0, 1, 1, 0], &[1, 1, 0, 1]];
        let targets: [&[usize]; 3] = [&[1, 0], &[0, 1], &[1, 1]];
        let mut ring_landings = [0usize; 2];
        let mut moved_entries = 0usize;
        for (cycle, (source, target)) in sources.iter().zip(targets).enumerate() {
            let mut cycles = Vec::new();
            for (name, resident) in [("B", &mut b), ("A", &mut a)] {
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
                ring_parity::take_gains();
                ring_parity::take_contacts();
                ring_parity::work();
                let (staged, compared) = reference
                    .compare(resident, pending, &encoded(&field, target))
                    .unwrap();
                let parity = ring_parity::take();
                let gains = ring_parity::take_gains();
                let contacts = ring_parity::take_contacts();
                let work = ring_parity::work();
                // Record §5m: on a lattice Word the shared transit ticks read the same executed point (the
                // oracle refuses otherwise) and their covectors differ by the split's residual.
                if name == "A" {
                    assert_eq!(contacts.len(), 1, "A's return reads its contacts and opening forward beside the reverse");
                    let c = &contacts[0];
                    println!(
                        "cycle {cycle} A contacts: {} shared transit ticks, {} moved by the split residual; conductance equal {}, opening equal {}",
                        c.compared,
                        c.residual,
                        c.conductance[0] == c.conductance[1],
                        c.opening[0] == c.opening[1]
                    );
                }
                let loaded = (0..field.rings().len())
                    .filter(|&g| FieldMaterial::ring_resonator(resident.constitution(), g).is_some())
                    .count();
                if name == "A" {
                    assert_eq!(gains.len(), loaded, "every loaded ring's gains compose forward at A");
                    for (ring, reverse, forward, explained) in &gains {
                        println!(
                            "cycle {cycle} ring {ring}: gains' covector scale reverse {reverse}, forward {forward}; gains moved by the split residual {explained}"
                        );
                    }
                } else {
                    assert!(gains.is_empty(), "the reverse control composes no forward gain return");
                }
                if name == "A" {
                    assert_eq!(work.len(), 1, "one ring population rode A's compared Word");
                    let w = &work[0];
                    println!(
                        "cycle {cycle} A population: {} parameter columns, {} swept ticks, {} of {} admitted column-ticks, peak column bits {}, station bits {}",
                        w.parameters, w.swept_ticks, w.column_ticks, w.admitted_column_ticks, w.peak_column_bits, w.station_bits
                    );
                    assert_eq!(parity.len(), field.rings().len(), "every ring composes forward at A");
                    for (ring, reverse, forward, explained) in &parity {
                        moved_entries += explained;
                        println!(
                            "cycle {cycle} ring {ring}: reverse covector scale {reverse}, forward {forward}; entries moved by the split residual {explained}"
                        );
                    }
                } else {
                    assert!(parity.is_empty(), "the reverse control composes no forward ring return");
                }
                let deposit = compared.deposit.clone();
                let faces = compared.forward.clone();
                let deposited = reference.deposit(resident, staged).unwrap();
                let landed: Vec<String> = deposited
                    .deposit
                    .steps
                    .iter()
                    .filter(|(locus, step)| {
                        !deposited.deposit.vanished.contains(&(*locus, step.family))
                    })
                    .map(|(locus, step)| format!("{locus:?}/{:?} η={}", step.family, step.step.step))
                    .collect();
                println!("cycle {cycle} {name}: landed {landed:?}");
                let ring = landed
                    .iter()
                    .filter(|l| l.contains("/Passive") || l.contains("/Slices"))
                    .count();
                ring_landings[usize::from(name == "B")] += ring;
                cycles.push((
                    deposit,
                    deposited.deposit,
                    resident.constitution().clone(),
                    resident.carried().cloned(),
                    faces,
                    landed,
                ));
            }
            let (ra, rb) = (&cycles[0], &cycles[1]);
            println!(
                "cycle {cycle}: staged deposits equal {}; deposit readings equal {}; constitutions equal {}; carried changes equal {}",
                ra.0 == rb.0,
                ra.1 == rb.1,
                ra.2 == rb.2,
                ra.3 == rb.3
            );
            for g in 0..field.rings().len() {
                let (x, y) = (&ra.2, &rb.2);
                println!(
                    "cycle {cycle} ring {g}: passive equal {}; slices equal {}; contrast port equal {}",
                    ConstitutionRead::passive_factor(x, g) == ConstitutionRead::passive_factor(y, g),
                    ConstitutionRead::slices(x, g) == ConstitutionRead::slices(y, g),
                    ConstitutionRead::contrast_port(x, g) == ConstitutionRead::contrast_port(y, g)
                );
                println!(
                    "cycle {cycle} ring {g}: contrast law equal {}",
                    x.contrast_law(g) == y.contrast_law(g)
                );
            }
            let (x, y) = (ra.2.carried_remainders(), rb.2.carried_remainders());
            let differing: Vec<_> = x
                .iter()
                .filter(|entry| !y.contains(entry))
                .map(|(locus, carrier, index, _)| format!("{locus:?}/{carrier:?}/{index}"))
                .collect();
            println!("cycle {cycle}: carried remainders differing {} {:?}", differing.len(), differing.iter().take(6).collect::<Vec<_>>());
            // The fixed acceptance on this fixture: the same families land at the same steps, every
            // published ring material is equal, and the carried change and the compared faces are equal.
            assert_eq!(ra.5, rb.5, "cycle {cycle}: the same families land at the same steps");
            for g in 0..field.rings().len() {
                let (x, y) = (&ra.2, &rb.2);
                assert!(
                    ConstitutionRead::passive_factor(x, g) == ConstitutionRead::passive_factor(y, g)
                        && ConstitutionRead::slices(x, g) == ConstitutionRead::slices(y, g)
                        && ConstitutionRead::contrast_port(x, g) == ConstitutionRead::contrast_port(y, g),
                    "cycle {cycle} ring {g}: the published ring material is equal"
                );
            }
            assert_eq!(ra.3, rb.3, "cycle {cycle}: the carried changes are equal");
            assert_eq!(ra.4, rb.4, "cycle {cycle}: the compared faces are equal");
        }
        println!(
            "lattice: ring factor families landed forward {} and reverse control {}; entries moved by split residuals {}",
            ring_landings[0], ring_landings[1], moved_entries
        );
        assert!(ring_landings[0] > 0 && ring_landings[0] == ring_landings[1]);
        assert!(moved_entries > 0, "the split residual moves entries: the identity is not vacuous");
    }

    /// **A recorded Word's ring columns follow the recording's scatter law** (the ring columns record
    /// §5e; R6's M2, read forward). On the element fixture's exact Word with a recording at the loaded
    /// source ring, the ring population rides with the recorded ring's material excluded. At that ring the
    /// circulator absorbs the element output, and the resonator hears only the exterior pressure. With
    /// no reverse reading to compare (a recorded Word refuses its return), the oracle is the exact finite
    /// difference of the Word's own station reads. For coordinates of the free ring in every family
    /// (passive, contrast, slice `u`, slice `v`), the difference quotient converges to the forward column:
    /// shrinking the step by `2^10` shrinks the error by at least `2^9`, and the forward column is nonzero.
    /// No recorded-ring coordinate is opened, and perturbing the recorded ring's element material moves no
    /// station read: its output is absorbed.
    /// **A recorded resident's compare returns and deposits a free loaded ring's gains** (record §5h): on
    /// the element fixture's exact law, the recorded source ring unpumped, the free ring's storage, stiffness,
    /// dissipation and pump gains return forward through a recorded compare, stage resonator factor steps,
    /// and the deposit publishes through the recorded successor re-read with the recorded ring's resonator
    /// unmoved.
    #[test]
    fn a_recorded_resident_deposits_a_free_rings_gains() {
        use crate::hnn::constitution::{FactorGradient, Locus};
        use crate::hnn::port::ExecutionPort;
        use crate::hnn::reference::{Reception, RecordingDeclaration, Reference};
        use crate::hnn::tests::support::encoded;
        use crate::hnn::wave::MatchedWave;
        use crate::hnn::word::Absorption;
        let (field, theta, current) = element_fixture();
        let field = field.with_exact_word();
        let recorded = field.sources()[0];
        let width = ConstitutionRead::passive_factor(&theta, recorded).rows();
        let theta = theta
            .with_ring_resonator(
                &field,
                recorded,
                crate::hnn::ring::ResonatorMaterial::new(
                    ExactRatMatrix::identity(width).unwrap(),
                    ExactRatMatrix::identity(width).unwrap().scaled(&rat(1, 8)),
                    ExactRatMatrix::identity(width).unwrap().scaled(&rat(1, 16)),
                    None,
                )
                .unwrap(),
            )
            .unwrap();
        let free = (0..field.rings().len()).find(|g| *g != recorded).unwrap();
        let reference = Reference::campaign_one().with_reception(Reception::Carry(Absorption::Nothing));
        let mut resident = reference.mount_with(&field, &current, theta).unwrap();
        let phases = resident.admitted()[0].clone();
        let operands = crate::hnn::propagation::Operands::at_cut(&field, resident.constitution(), &current).unwrap();
        let port = operands.resonators()[recorded].clone().unwrap();
        let pressures: Vec<Rat> = (0..64i64).map(|n| rat((n * 7919 % 4001) - 2000, 1 << 12)).collect();
        let wave = MatchedWave::new(port.admittance().clone(), port.hop().clone(), pressures).unwrap();
        let bind = RecordingDeclaration { ring: recorded, coordinate: 0, lattice: None };
        // From rest the free ring's resonator is still at rest within the first Word; the second slot
        // opens on the carried motion.
        let per_slot = phases.junction_steps() - 1;
        let (first, _) = reference.refine_recorded(&mut resident, &phases, &wave, 0, Some(bind)).unwrap();
        let (id, _) = reference.refine_recorded(&mut resident, &phases, &wave, per_slot, None).unwrap();
        let (_, at_rest) = reference.compare(&mut resident, first, &encoded(&field, &[1, 0])).unwrap();
        println!(
            "recorded resident from rest: the free ring's gain gradients {:?}",
            at_rest.pullback.resonators.iter().find(|pull| pull.ring == free).map(|pull| &pull.gains)
        );
        let (staged, compared) = reference.compare(&mut resident, id, &encoded(&field, &[1, 0])).unwrap();
        let pulls = &compared.pullback.resonators;
        assert!(pulls.iter().all(|pull| pull.ring != recorded), "the recorded ring's resonator returns nothing");
        let gains = &pulls.iter().find(|pull| pull.ring == free).expect("the free ring's gains return").gains;
        println!("recorded resident: the free ring's gain gradients {gains:?}");
        assert!(gains.iter().any(|gain| !gain.is_zero()), "the free ring's gains are reached");
        assert!(!compared.deposit.loci().contains(&Locus::Resonator(recorded)));
        let staged_gains = compared
            .deposit
            .factors()
            .iter()
            .filter(|step| matches!(step.gradient, FactorGradient::Resonator { ring, .. } if ring == free))
            .count();
        assert!(staged_gains > 0, "the free ring's gains stage factor steps");
        let recorded_before = FieldMaterial::ring_resonator(resident.constitution(), recorded).cloned();
        let free_before = FieldMaterial::ring_resonator(resident.constitution(), free).unwrap().gains().clone();
        let deposited = reference.deposit(&mut resident, staged).unwrap();
        let landed: Vec<String> = deposited
            .deposit
            .steps
            .iter()
            .filter(|(locus, step)| !deposited.deposit.vanished.contains(&(*locus, step.family)))
            .map(|(locus, step)| format!("{locus:?}/{:?} η={}", step.family, step.step.step))
            .collect();
        let free_after = FieldMaterial::ring_resonator(resident.constitution(), free).unwrap().gains().clone();
        println!("recorded resident: {staged_gains} gain steps staged; landed {landed:?}");
        println!("recorded resident: the free ring's gains {free_before:?} -> {free_after:?}");
        assert_eq!(FieldMaterial::ring_resonator(resident.constitution(), recorded).cloned(), recorded_before);
        let gain_landed = landed.iter().any(|step| step.starts_with(&format!("Resonator({free})")));
        assert_eq!(gain_landed, free_after != free_before, "a landed gain step is the published gain movement");
        // The free ring is pumped: the pumped medium's reach holds its gain families, since its pumped
        // stiffness has no certified storage growth along a gain's ray (the certificate's own law).
        let held = &deposited.deposit.pumped.as_ref().expect("a pumped ring's reach is read").held;
        println!("recorded resident: held {held:?}");
        assert!(
            (0..4).all(|k| held.contains(&(Locus::Resonator(free), crate::hnn::constitution::Family::Resonator(k)))),
            "the pumped ring's gains are held, not stepped"
        );
        assert!(!gain_landed);
    }

    /// **A recorded resident lands an unpumped free ring's gains and its later perception moves** (record
    /// §5h): the element fixture with both rings' resonators declared unpumped (certified passive, so no
    /// pumped reach holds them). The second recorded slot's compare stages the free ring's gains; the
    /// deposit, read through the recorded successor, publishes a gain movement; and the next recorded
    /// slot's face differs from the same three slots read without the deposit, at the same recording point.
    #[test]
    fn a_recorded_resident_lands_an_unpumped_free_rings_gains() {
        use crate::hnn::constitution::{Constitution, FactorGradient, Locus};
        use crate::hnn::port::ExecutionPort;
        use crate::hnn::reference::{Reception, RecordingDeclaration, Reference};
        use crate::hnn::tests::support::encoded;
        use crate::hnn::wave::MatchedWave;
        use crate::hnn::word::Absorption;
        let (field, theta, current) = element_fixture();
        let field = field.with_exact_word();
        let recorded = field.sources()[0];
        let free = (0..field.rings().len()).find(|g| *g != recorded).unwrap();
        let unpumped = |width: usize, d: Rat| {
            crate::hnn::ring::ResonatorMaterial::new(
                ExactRatMatrix::identity(width).unwrap(),
                ExactRatMatrix::identity(width).unwrap().scaled(&rat(1, 8)),
                ExactRatMatrix::identity(width).unwrap().scaled(&d),
                None,
            )
            .unwrap()
        };
        let mut theta = theta;
        for (g, d) in [(recorded, rat(1, 16)), (free, rat(1, 32))] {
            let width = ConstitutionRead::passive_factor(&theta, g).rows();
            theta = theta.with_ring_resonator(&field, g, unpumped(width, d)).unwrap();
        }
        let reference = Reference::campaign_one().with_reception(Reception::Carry(Absorption::Nothing));
        let operands = crate::hnn::propagation::Operands::at_cut(&field, &theta, &current).unwrap();
        let port = operands.resonators()[recorded].clone().unwrap();
        let pressures: Vec<Rat> = (0..64i64).map(|n| rat((n * 7919 % 4001) - 2000, 1 << 12)).collect();
        let wave = MatchedWave::new(port.admittance().clone(), port.hop().clone(), pressures).unwrap();
        let bind = RecordingDeclaration { ring: recorded, coordinate: 0, lattice: None };
        let mount = |theta: Constitution| reference.mount_with(&field, &current, theta).unwrap();
        let mut resident = mount(theta.clone());
        let phases = resident.admitted()[0].clone();
        let per_slot = phases.junction_steps() - 1;
        reference.refine_recorded(&mut resident, &phases, &wave, 0, Some(bind)).unwrap();
        let (id, _) = reference.refine_recorded(&mut resident, &phases, &wave, per_slot, None).unwrap();
        let (staged, compared) = reference.compare(&mut resident, id, &encoded(&field, &[1, 0])).unwrap();
        let staged_gains = compared
            .deposit
            .factors()
            .iter()
            .filter(|step| matches!(step.gradient, FactorGradient::Resonator { ring, .. } if ring == free))
            .count();
        assert!(staged_gains > 0, "the free ring's gains stage factor steps");
        let before = FieldMaterial::ring_resonator(resident.constitution(), free).unwrap().gains().clone();
        let deposited = reference.deposit(&mut resident, staged).unwrap();
        let after = FieldMaterial::ring_resonator(resident.constitution(), free).unwrap().gains().clone();
        let landed: Vec<String> = deposited
            .deposit
            .steps
            .iter()
            .filter(|(locus, step)| !deposited.deposit.vanished.contains(&(*locus, step.family)))
            .map(|(locus, step)| format!("{locus:?}/{:?} η={}", step.family, step.step.step))
            .collect();
        println!("unpumped free ring: landed {landed:?}; vanished {:?}", deposited.deposit.vanished);
        println!("unpumped free ring: gains {before:?} -> {after:?}");
        assert!(
            landed.iter().any(|step| step.starts_with(&format!("Resonator({free})"))),
            "a free ring's gain step lands"
        );
        assert_ne!(after, before, "the published gains move");
        assert!(!deposited.deposit.loci.contains(&Locus::Resonator(recorded)));
        // The later perception: the next recorded slot, against the same three slots without the deposit.
        let (_, later) = reference.refine_recorded(&mut resident, &phases, &wave, 2 * per_slot, None).unwrap();
        let mut held = mount(theta);
        reference.refine_recorded(&mut held, &phases, &wave, 0, Some(bind)).unwrap();
        reference.refine_recorded(&mut held, &phases, &wave, per_slot, None).unwrap();
        let (_, held_later) = reference.refine_recorded(&mut held, &phases, &wave, 2 * per_slot, None).unwrap();
        assert_eq!(held.recording(), resident.recording(), "the same recording point");
        assert_ne!(later.forward.present(), held_later.forward.present(), "the later recorded face reflects the deposit");
    }

    #[test]
    fn a_recorded_words_ring_columns_converge_to_its_finite_differences() {
        use crate::hnn::constitution::Constitution;
        use crate::hnn::wave::MatchedWave;
        let (field, theta, current) = element_fixture();
        let field = field.with_exact_word();
        // A recording drives an unpumped loaded ring: the source ring's resonator, unpumped; the free
        // ring keeps its pump.
        let recorded = field.sources()[0];
        let width = ConstitutionRead::passive_factor(&theta, recorded).rows();
        let theta = theta
            .with_ring_resonator(
                &field,
                recorded,
                crate::hnn::ring::ResonatorMaterial::new(
                    ExactRatMatrix::identity(width).unwrap(),
                    ExactRatMatrix::identity(width).unwrap().scaled(&rat(1, 8)),
                    ExactRatMatrix::identity(width).unwrap().scaled(&rat(1, 16)),
                    None,
                )
                .unwrap(),
            )
            .unwrap();
        let phases =
            ReceivingPhases::declare(&field, &theta, &current, &field.receivers()[0]).unwrap();
        let free = (0..field.rings().len()).find(|g| *g != recorded).unwrap();
        let steps = phases.last_epoch() + 1;
        let pressures: Vec<Rat> = (0..steps as i64)
            .map(|n| rat((n * 7919 % 4001) - 2000, 1 << 15))
            .collect();
        let rows_per_station = FieldMaterial::receiving_map(&theta, phases.ring()).unwrap().rows();
        let covector = crate::hnn::ratio::RatioCovector::declared(
            phases
                .epochs()
                .enumerate()
                .map(|(j, _)| (0..rows_per_station).map(|i| rat(((j * 7 + i * 3) % 5) as i64 - 2, 3)).collect())
                .collect(),
        );
        // One recorded Word on `material`: the pairing `⟨g, reads⟩` of its station reads, and the riding
        // population's returns for `g`.
        let run = |material: &Constitution, ride: bool| {
            // A declared storage injection at every ring, so the free ring moves before its stations.
            let storage = field
                .rings()
                .iter()
                .map(|ring| {
                    (0..ring.width())
                        .map(|k| rat(if k % 2 == 0 { 1 } else { -1 }, 2 + k as i64))
                        .collect()
                })
                .collect();
            let mut word = Word::open_on(&field, material, &current, storage).unwrap();
            word.admit_recording(recorded, 0, None).unwrap();
            if ride {
                let population = RingRun::open(&word, material, &phases, &current, &[]).unwrap();
                word.with_ring_run(population).unwrap();
            }
            let resonator = word.operands().resonators()[recorded].clone().unwrap();
            let wave = MatchedWave::new(
                resonator.admittance().clone(),
                resonator.hop().clone(),
                pressures.clone(),
            )
            .unwrap();
            for n in 0..steps {
                word.receive_recorded(&wave, n).unwrap();
            }
            let map = FieldMaterial::receiving_map(material, phases.ring()).unwrap();
            let pairing: Rat = phases
                .epochs()
                .enumerate()
                .map(|(j, t)| {
                    let anchor = word.anchor(t, phases.ring()).unwrap();
                    let read = map
                        .apply(&field.ring(phases.ring()).rotate(anchor, &current.lift()[phases.ring()]))
                        .unwrap();
                    read.iter().zip(&covector.logits()[j]).map(|(x, g)| x * g).sum::<Rat>()
                })
                .sum();
            let returns = word.ring_run().map(|population| population.returns(&field, &covector).unwrap());
            (pairing, returns)
        };
        let bumped = |m: &ExactRatMatrix, row: usize, column: usize, eps: &Rat| {
            ExactRatMatrix::shaped(
                m.rows(),
                m.columns(),
                (0..m.rows())
                    .map(|i| {
                        (0..m.columns())
                            .map(|j| {
                                let x = m.get(i, j).unwrap().clone();
                                if (i, j) == (row, column) { x + eps } else { x }
                            })
                            .collect()
                    })
                    .collect(),
            )
            .unwrap()
        };
        let perturbed = |c: &RingCoordinate, eps: &Rat| {
            let g = c.ring;
            if c.family == RingFamily::Gain {
                let material = ConstitutionRead::ring_resonator(&theta, g).unwrap();
                let mut gains = material.gains().clone();
                gains[c.row] += eps;
                return theta
                    .clone()
                    .with_ring_resonator(&field, g, material.with_gains(gains).unwrap())
                    .unwrap();
            }
            let mut passive = ConstitutionRead::passive_factor(&theta, g).clone();
            let mut contrast = ConstitutionRead::contrast_port(&theta, g).clone();
            let mut slices = ConstitutionRead::slices(&theta, g).to_vec();
            match c.family {
                RingFamily::Passive => passive = bumped(&passive, c.row, c.column, eps),
                RingFamily::Contrast => contrast = bumped(&contrast, c.row, c.column, eps),
                RingFamily::SliceU => slices[c.row].0[c.column] += eps,
                RingFamily::SliceV => slices[c.row].1[c.column] += eps,
                RingFamily::Sheet => unreachable!("a sheet gain is a sign, not a material entry"),
                RingFamily::Gain => unreachable!("returned above"),
            }
            theta.clone().with_element(g, passive, contrast, slices).unwrap()
        };
        let (base, returns) = run(&theta, true);
        let returns = returns.unwrap();
        assert_eq!(returns.excluded, Some(recorded), "no recorded-ring coordinate is opened");
        assert!(returns.reading.swept_parameters > 0 && returns.reading.parameters > 0, "both readings are exercised");
        // Perturbing the recorded ring's own element material moves no station read: it is absorbed.
        let absorbed = RingCoordinate { ring: recorded, family: RingFamily::Passive, row: 0, column: 0 };
        assert_eq!(run(&perturbed(&absorbed, &rat(1, 4)), false).0, base);
        let checked = [
            RingCoordinate { ring: free, family: RingFamily::Passive, row: 0, column: 0 },
            RingCoordinate { ring: free, family: RingFamily::Passive, row: 1, column: 2 },
            RingCoordinate { ring: free, family: RingFamily::Contrast, row: 0, column: 1 },
            RingCoordinate { ring: free, family: RingFamily::SliceU, row: 1, column: 0 },
            RingCoordinate { ring: free, family: RingFamily::SliceV, row: 2, column: 3 },
            // The free ring's loaded resonator: its storage, stiffness, dissipation and pump amplitudes.
            RingCoordinate { ring: free, family: RingFamily::Gain, row: 0, column: 0 },
            RingCoordinate { ring: free, family: RingFamily::Gain, row: 1, column: 0 },
            RingCoordinate { ring: free, family: RingFamily::Gain, row: 2, column: 0 },
            RingCoordinate { ring: free, family: RingFamily::Gain, row: 3, column: 0 },
        ];
        let (eps1, eps2) = (rat(1, 1 << 10), rat(1, 1 << 20));
        for c in &checked {
            // The element coordinates return through the sweep, the gains through their live columns.
            let part = &returns.rings[c.ring];
            let forward = match c.family {
                RingFamily::Passive => part.passive.get(c.row, c.column).unwrap().clone(),
                RingFamily::Contrast => part.contrast.get(c.row, c.column).unwrap().clone(),
                RingFamily::SliceU => part.slices[c.row].0[c.column].clone(),
                RingFamily::SliceV => part.slices[c.row].1[c.column].clone(),
                RingFamily::Sheet => part.classes[c.row].clone(),
                RingFamily::Gain => part.resonator.as_ref().unwrap().gradients[c.row].clone(),
            };
            assert!(!forward.is_zero(), "{c:?}: a nonzero return");
            let error = |eps: &Rat| -> Rat {
                let (pairing, _) = run(&perturbed(c, eps), false);
                ((pairing - &base) / eps - &forward).abs()
            };
            let (e1, e2) = (error(&eps1), error(&eps2));
            println!("recorded Word, {c:?}: finite-difference error {e1} at 2^-10, {e2} at 2^-20");
            assert!(e2 <= e1 * (&eps2 / &eps1) * integer(2), "{c:?}: the error shrinks with the step");
        }
    }

    /// **A recorded Word's opening covector and contact returns are its finite differences** (record
    /// §5m). On the element fixture's exact Word with the source ring recorded (its resonator unpumped),
    /// the riding population's sweep returns, for a declared covector `g` on the stations' logits:
    /// - the covector on every free ring's opening storage: the Word is linear in its state, so a change
    ///   `ε` of one opening coordinate moves the pairing `⟨g, reads⟩` by exactly `ε` times it;
    /// - the contact's transit ticks, which `reference::compose_contact` pulls onto its storage,
    ///   stiffness and dissipation factors: each entry is the limit of the pairing's difference quotient,
    ///   whose error shrinks with the step.
    #[test]
    fn a_recorded_words_opening_and_contacts_return_their_finite_differences() {
        use crate::hnn::constitution::Constitution;
        use crate::hnn::ratio::RatioCovector;
        use crate::hnn::wave::MatchedWave;
        let (field, theta, current) = element_fixture();
        let field = field.with_exact_word();
        let recorded = field.sources()[0];
        let width = ConstitutionRead::passive_factor(&theta, recorded).rows();
        let theta = theta
            .with_ring_resonator(
                &field,
                recorded,
                crate::hnn::ring::ResonatorMaterial::new(
                    ExactRatMatrix::identity(width).unwrap(),
                    ExactRatMatrix::identity(width).unwrap().scaled(&rat(1, 8)),
                    ExactRatMatrix::identity(width).unwrap().scaled(&rat(1, 16)),
                    None,
                )
                .unwrap(),
            )
            .unwrap();
        let phases = ReceivingPhases::declare(&field, &theta, &current, &field.receivers()[0]).unwrap();
        let steps = phases.last_epoch() + 1;
        let pressures: Vec<Rat> = (0..steps as i64).map(|n| rat((n * 7919 % 4001) - 2000, 1 << 15)).collect();
        let map = FieldMaterial::receiving_map(&theta, phases.ring()).unwrap().clone();
        let covector = RatioCovector::declared(
            phases
                .epochs()
                .enumerate()
                .map(|(j, _)| (0..map.rows()).map(|i| rat(((j * 7 + i * 3) % 5) as i64 - 2, 3)).collect())
                .collect(),
        );
        let opening: Vec<Vec<Rat>> = field
            .rings()
            .iter()
            .map(|ring| (0..ring.width()).map(|k| rat(if k % 2 == 0 { 1 } else { -1 }, 2 + k as i64)).collect())
            .collect();
        // One recorded Word on `material` from `storage`: the pairing `⟨g, reads⟩`, and the riding
        // population's returns.
        let run = |material: &Constitution, storage: Vec<Vec<Rat>>, ride: bool| {
            let mut word = Word::open_on(&field, material, &current, storage).unwrap();
            word.admit_recording(recorded, 0, None).unwrap();
            if ride {
                let population = RingRun::open(&word, material, &phases, &current, &[]).unwrap();
                word.with_ring_run(population).unwrap();
            }
            let resonator = word.operands().resonators()[recorded].clone().unwrap();
            let wave =
                MatchedWave::new(resonator.admittance().clone(), resonator.hop().clone(), pressures.clone()).unwrap();
            for n in 0..steps {
                word.receive_recorded(&wave, n).unwrap();
            }
            let map = FieldMaterial::receiving_map(material, phases.ring()).unwrap();
            let pairing: Rat = phases
                .epochs()
                .enumerate()
                .map(|(j, t)| {
                    let anchor = word.anchor(t, phases.ring()).unwrap();
                    let read = map
                        .apply(&field.ring(phases.ring()).rotate(anchor, &current.lift()[phases.ring()]))
                        .unwrap();
                    read.iter().zip(&covector.logits()[j]).map(|(x, g)| x * g).sum::<Rat>()
                })
                .sum();
            let returns = word.ring_run().map(|population| population.returns(&field, &covector).unwrap());
            (pairing, returns)
        };
        let (base, returns) = run(&theta, opening.clone(), true);
        let returns = returns.unwrap();
        // The opening covector: exact on every free ring's opening coordinate.
        let eps = rat(1, 3);
        let mut nonzero = 0;
        for g in (0..field.rings().len()).filter(|g| *g != recorded) {
            for k in 0..field.ring(g).width() {
                let mut bumped = opening.clone();
                bumped[g][k] += &eps;
                let (moved, _) = run(&theta, bumped, false);
                assert_eq!(&moved - &base, &eps * &returns.opening[g][k], "ring {g} coordinate {k}: exact opening covector");
                nonzero += usize::from(!returns.opening[g][k].is_zero());
            }
        }
        assert!(nonzero > 0, "a free ring's opening covector is nonzero");
        // The contact's factor families, through the composition the compare reads.
        let back = crate::hnn::port::WordReturn {
            opening: returns.opening.clone(),
            elements: vec![Vec::new(); field.rings().len()],
            transits: returns.transits.clone(),
            resonators: vec![Vec::new(); field.rings().len()],
            conductance: returns.conductance.clone(),
            reads: Vec::new(),
            released: crate::hnn::chart::Remainders::of(std::iter::empty()),
            binding: None,
            rings: None,
        };
        let diamond = crate::hnn::retention::Diamond::opened(&field, &phases, &[]);
        let (_, pullback) = crate::hnn::reference::compose_contact(
            &field,
            &theta,
            &back,
            &diamond,
            &|_| true,
            current.lift(),
            field.step(),
            0,
        )
        .unwrap();
        let factors = [
            ConstitutionRead::contact_storage(&theta, 0).clone(),
            ConstitutionRead::contact_stiffness(&theta, 0).clone(),
            ConstitutionRead::contact_dissipation(&theta, 0).clone(),
        ];
        let gradients = [&pullback.storage, &pullback.stiffness, &pullback.dissipation];
        let (eps1, eps2) = (rat(1, 1 << 10), rat(1, 1 << 20));
        for family in 0..3 {
            let (i, j) = (0, factors[family].columns() - 1);
            let forward = gradients[family].get(i, j).unwrap().clone();
            assert!(!forward.is_zero(), "family {family}: a nonzero contact return");
            let error = |eps: &Rat| -> Rat {
                let mut moved = factors.clone();
                let entry = moved[family].get(i, j).unwrap() + eps;
                let rows = (0..moved[family].rows())
                    .map(|r| {
                        (0..moved[family].columns())
                            .map(|c| if (r, c) == (i, j) { entry.clone() } else { moved[family].get(r, c).unwrap().clone() })
                            .collect()
                    })
                    .collect();
                moved[family] = ExactRatMatrix::shaped(factors[family].rows(), factors[family].columns(), rows).unwrap();
                let [storage, stiffness, dissipation] = moved;
                let material = theta.clone().with_channel(0, storage, stiffness, dissipation).unwrap();
                let (pairing, _) = run(&material, opening.clone(), false);
                ((pairing - &base) / eps - &forward).abs()
            };
            let (e1, e2) = (error(&eps1), error(&eps2));
            println!("recorded Word, contact family {family} ({i}, {j}): return {forward}; error {e1} at 2^-10, {e2} at 2^-20");
            assert!(e2 <= e1 * (&eps2 / &eps1) * integer(2), "family {family}: the error shrinks with the step");
        }
    }

    /// **The transposed signed tick pairs with the signed tick** (the ring columns record §5g): for
    /// pseudo-random exact states `χ`, covectors `λ` and an anchor covector `v̄₀`, on the element
    /// fixture's exact operands and on its lattice operands read unsplit, at two pump phases, with no
    /// absorbed ring and with the source ring absorbed,
    /// `⟨λ, T_t χ⟩ + ⟨v̄₀, v_R(χ)⟩ = ⟨T_tᵀ(λ; v̄₀), χ⟩` exactly, `v_R` the receiving ring's anchor.
    #[test]
    fn the_transposed_signed_tick_pairs_with_the_signed_tick() {
        use crate::hnn::prediction::{physical_signed_tick_driven, physical_signed_tick_transpose};
        let (field, theta, current) = element_fixture();
        let filled = |shape: &EndChange, seed: i64| {
            let mut out = shape.clone();
            let mut k = 0i64;
            let mut next = |x: &mut Rat| {
                k += 1;
                *x = rat(((k * 7919 + seed * 104729) % 97) - 48, 1 + (k % 5));
            };
            out.storage.iter_mut().flatten().for_each(&mut next);
            out.arrivals.iter_mut().flatten().flatten().for_each(&mut next);
            out.states.iter_mut().flatten().flatten().for_each(&mut next);
            out.resonators.iter_mut().flatten().flatten().flatten().for_each(&mut next);
            out
        };
        let pair = |a: &EndChange, b: &EndChange| -> Rat {
            values(a).zip(values(b)).map(|(x, y)| x * y).sum()
        };
        let receiving = field.receivers()[0].ring;
        let lattice_field = field.clone();
        let exact_field = field.clone().with_exact_word();
        let cases = [
            Operands::exact_at_cut(&exact_field, &theta, &current).unwrap(),
            Operands::at_cut(&lattice_field, &theta, &current).unwrap().unsplit().unwrap(),
        ];
        let mut checked = 0;
        for operands in &cases {
            let shape = EndChange::rest(&field, operands);
            let chi = filled(&shape, 3);
            let lambda = filled(&shape, 11);
            let injected: Vec<Rat> = (0..operands.rings()[receiving].width())
                .map(|k| rat(k as i64 - 2, 3))
                .collect();
            for tick in [0usize, 1] {
                for absorbed in [None, Some(field.sources()[0])] {
                    let forward = physical_signed_tick_driven(operands, &chi, tick, None, absorbed).unwrap();
                    let incoming: Vec<_> = operands
                        .incident(receiving)
                        .iter()
                        .map(|&a| chi.arrivals[a][operands.end_slot(a, receiving)].as_slice())
                        .collect();
                    let anchor = crate::hnn::propagation::participation(
                        operands.weights(receiving),
                        &chi.storage[receiving],
                        &incoming,
                    )
                    .unwrap();
                    let left = pair(&lambda, &forward) + dot(&injected, &anchor);
                    let (back, _) = physical_signed_tick_transpose(
                        operands,
                        &lambda,
                        tick,
                        absorbed,
                        Some((receiving, &injected)),
                    )
                    .unwrap();
                    assert_eq!(left, pair(&back, &chi), "tick {tick}, absorbed {absorbed:?}");
                    checked += 1;
                }
            }
        }
        assert_eq!(checked, 8);
    }
}
