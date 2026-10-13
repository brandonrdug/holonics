//! **The local tick: the junction Swing, the ring element and the contact's midpoint two-port.**
//!
//! [definition] One tick is one contact hop (design (a), "The law of one passage", `tick`). Every
//! operand is fixed at the cut ([`Operands::at_cut`]): the pair quadrance and so each contact's
//! conductance from the rings' phases, the admittances from the declaration, the element's `K_r`
//! from the sheet classes of the standing contrast. Within a word each tick is therefore one fixed
//! map of the change: the medium's Green's function.
//!
//! ```text
//! junction  G_a = κ_a Y_a,  κ_a = 2^(s_a),  s_a = −β_a Q_a / 2 = n_a + φ_a/L          one exponent per contact
//!           v_r = (Y_r s_r + Σ_a G_a a_(r←a)) / (Y_r + Σ_a G_a)                       participation is the anchor
//!           o_(r→a) = 2 v_r − a_(r←a),  b_r = 2 v_r − s_r,  c_r = v_r − s_r            the junction Swing
//! element   (I − ½K_r) s_r′ = (I + ½K_r) b_r + W_c,r c_r,   K_r = W_s,r + Σ_ρ σ_ρ,r A_ρ,r
//!           s_r′ = (I − ½K_r)⁻¹ (2b_r + W_c,r c_r) − b_r                               one solve
//! transit   m_a ζ_a = h(α_g − α_h) + 2C_a w_a − h K_a u_a,
//!           m_a = 1 + (G_a/2h)(2C_a + h D_a + (h²/2) K_a),   ω_a = (G_a/2h) ζ_a           one solve
//!           w ← 2ω − w,  u ← u + hω,  a_(g←a) = o_(g→a) − ι_g ζ_a/h,  a_(h←a) = o_(h→a) + ι_h ζ_a/h
//! power     P = (h/4)[Σ_r Y_r |s_r|² + Σ_(r,a) G_a |a_(r←a)|²] + Σ_a (½ w*C w + ½ u*K u)
//!           P(t+1) = P(t) − h Σ_a ω*D ω + (h/2) Σ_r Y_r ⟨x̄_r, W_s x̄_r⟩ + Π_c,
//!           Π_c = (h/2) Σ_r Y_r ⟨x̄_r, W_c c_r⟩,   x̄_r = ½(b_r + s_r′)
//! ```
//!
//! The contact's solve is `M_a ω_a = h(α_g − α_h) + 2C_a w_a − h K_a u_a` with
//! `M_a = 2C_a + (2h/G_a)I + hD_a + (h²/2)K_a = (2h/G_a) m_a`, written through the normalized
//! `m_a ⪰ 1`, whose inverse has `‖m_a⁻¹‖₂ ≤ 1` whatever the conductance: the exchange `(2/G_a)ω_a`
//! is `ζ_a/h`, and a shielded contact (`G_a` far below one) carries its small rate `ω_a` exactly as
//! the product `(G_a/2h)ζ_a`, never as a chart of `M_a⁻¹` below the lattice.
//!
//! [definition] **The Swing is local** (guard 14): every solve here is a junction's own admittance
//! sum, a ring's own `I − ½K_r` (bijective for passive `K_r`, `Holon/Cayley.cayley_bijective`), or a
//! contact's own `k_a × k_a` `m_a` (positive definite for PSD squared carriers and `G_a > 0`). No
//! global solve over the contact graph exists; the cone test checks the support exactly.
//!
//! [definition; agent-inferred] **The executed tick on declared lattices** (the lattice word;
//! [`crate::hnn::chart`]). A field's word carries each inverse as a certified lattice chart and each
//! transient on `2^(−L_w)ℤ` with error feedback:
//! - the junction's inverse `(Y_r + Σ G_a)⁻¹` is its weights' chart ([`junction_weights`]):
//!   `ŵ_a` at the nearest point of `2^(−L_c)ℤ` to `G_a/(Y_r + Σ G)`, and `ŵ_s = 1 − Σ ŵ_a`, so the
//!   weights sum to one exactly and the executed Swing is an exact involution about the executed
//!   anchor; its certificate is `‖ŵ − w‖₁`;
//! - the element's and the contact's solves are the charts of `(I − ½K_r)⁻¹` and `m_a⁻¹`
//!   ([`crate::hnn::chart::refine`]), each certified `‖1 − A X̂‖∞ ≤ δ`;
//! - the word carries the anchor `v_r`, the storage `s_r′`, the contact's solved `ζ_a` and every
//!   state (`a`, `u`, `w`) on the transients' lattice ([`crate::hnn::word`]).
//!
//! The tick's power balance then holds up to its residual, which [`TickBalance`] reports with a
//! bound read from the certificates and the transients' cells ([`TickBalance::closes`]):
//!
//! ```text
//! residual = Σ_r h W_r ⟨v_r, v_r − v_r*⟩                      the executed anchor against the participation mean
//!          + Σ_r (h/2) Y_r ⟨x̄_r, e_r⟩,  e_r = −R_r(2b_r + W_c c_r)      the element's chart
//!          + Σ_r (h/4) Y_r (|s_r′|² − |ŝ_r′|²)                  the storage's split
//!          + Σ_a ⟨ω_a, m_a ζ_a − right_a⟩                       the contact's chart and split
//!          + Σ_a [E_a(u′, w′) − E_a(û′, ŵ′) + (hG_a/4)(|a′|² − |â′|²)]   the contact's states' split
//! ```
//!
//! each term an exact identity of the executed tick (the hat marks an image before its split), and
//! zero for the exact law. The element's term is Lean `HNN/LatticeWord.cayley_chart_energy` read on
//! the full element (its skew part is the Cayley element's; the passive part and the contrast port
//! enter through `W_s` and `W_c`, the full element's balance at an executed chart being owed in #62).
//!
//! [definition; agent-inferred, October 11] **The tick's stages implement the Holon law**
//! (design (a), "Reception is composed", item 1; L5, the first part). The element step is the
//! advance of [`RingElementLaw`], the implicit-midpoint word (`h = 1`) of the medium
//! `ẋ = (Ω − R)x + W_c c` with `Q = I`, `Ω = Σ σ_ρ A_ρ`, `R = −W_s`; the transit on its channel is the
//! advance of [`ContactTransitLaw`], the implicit-midpoint word of the descriptor medium on `(u, w)`
//! with mass `diag(1, C_a)`, storage `diag(K_a, 1)`, resistance `diag(0, D_a + (2/G_a)1)` and the
//! channel waves as sources, for every `C_a ⪰ 0`, singular included (where `C_a ≻ 0` it is the
//! momentum chart `(u, p = C_a w)` with storage `(K_a, C_a⁻¹)`). Both declare the midpoint scheme
//! and their solve, and run through `holon::conformance::check_declared_advance`; under the exact
//! law each is the reference law's advance (`check_reference_agreement`; `tests/propagation.rs`).
//! The two reasons the tick once gave for not being a Holon law are now terms of the law: (i) a
//! singular `C_a` is the descriptor mass the law states ([`crate::holon::Holon::with_mass`]); (ii) a
//! solve charted once at the cut and applied every tick is the law's charted solve, whose
//! storage-equation residual the balance reports as its residual within the chart's certified
//! bound ([`crate::holon::law::DeclaredAdvance`]). The word keeps executing its cached rows and
//! charts: the laws call the same [`element_step`] and channel transit, so the word's numbers are
//! unchanged. The descriptor forms and normalized operator have the library owner
//! `holon::element::ContactConstitution`.
//!
//! [definition; agent-inferred, October 11] **The junction is a Holon law too, and the tick is not
//! the midpoint of the join** (L5, the second part; the
//! [record](../../../../research/records/2026-10-11_THE_TICK_IS_A_WAVE_DIGITAL_NETWORK_OF_HOLON_WORDS_AND_NOT_THE_MIDPOINT_OF_ITS_HOLARCHY.md)).
//! [`JunctionLaw`] is the ring's Kirchhoff node: the stub is a capacitor `hY_r/2`, each contact end a
//! Thevenin port (the arriving wave behind `G_a`), and the scattering `o = 2v − a` is that node's
//! Dirac structure read in its ports' waves ([`kirchhoff_node`], [`node_bond`]). The tick's next
//! anchor is the law's midpoint word at the average of the arrivals over the step (Fettweis's
//! trapezoidal half), and the tick is the ordered composition of the Holons' own midpoint words:
//! contacts on the held outgoing waves, then the nodes. It is therefore a scheme of its own, whose
//! links are unit delays and whose conserved form is the wave power `P`; it is not the midpoint of
//! the field's Holarchy (support one hop per tick, the eigenvalue `−1` of the common channel waves,
//! a strictly slower oscillation: `hnn::tests::wave_digital`).
//!
//! [definition; agent-inferred] **The exponent's carry and phase.** `s_a = n_a + φ_a/L` is read by
//! floor into its carry `n_a` (an exact shift `2^(n_a)`) and its phase class `φ_a ∈ ℤ/L`
//! ([`ExponentReading`]); nothing is rounded. Campaign 1 declares `L = 1`, so `φ_a = 0` and
//! `κ_a = 2^(n_a)` is rational; a nonzero phase class would carry the current in `ℚ(θ)`,
//! `θ^L = 2`, which campaign 1 does not, so it is refused with its class (the `CarriedPower`
//! owner, addition 4, is the ratio module's).
//!
//! | Lean | Rust |
//! |---|---|
//! | `HNN/Propagation.anchor_is_participation`, `junctionScattering_involutive`, `junctionScattering_isometry`; `Geometry/AffineSwing.swing` | [`junction_scattering`], [`participation`], [`scattering_about`] |
//! | `HNN/Word.{anchor_secant, anchor_hasDerivAt, executed_conductance_return, executed_conductance_return_bound, executed_potential_deviation}` (the return's conductance covector at the executed node potential) | [`conductance_covector`] |
//! | `HNN/Word.reaction_stage_isometry`, `reaction_stage_balance`, `contrastPort_active`; `Holon/Cayley.drive_balance`; `HNN/LatticeWord.cayley_chart_energy` | [`element_step`] |
//! | `HNN/Propagation.partialIsometry_transit`, `transit_balance`, `tick_well_defined` | [`transit`], [`transit_solve`], [`transit_update`], [`ContactOperands`] |
//! | `HNN/Word.word_tick_balance`; `HNN/LatticeWord.{chart_energy_identity, feedback_tick}` | [`global_power`], [`TickBalance`] |
//! | `Holon/Law.advance_law` (the midpoint scheme the element and the transit realize); the descriptor midpoint balance and the charted balance, owed in #62 | [`RingElementLaw`], [`ContactTransitLaw`] (checked by `holon::conformance::{check_declared_advance, check_reference_agreement}`) |
//! | the Potter correspondence of the junction with the Kirchhoff node, and the node's midpoint word at the averaged arrivals, owed in #62 beside `HNN/Propagation.junctionScattering_involutive` | [`JunctionLaw`], [`kirchhoff_node`], [`node_bond`] |
//! | `HNN/Contact.contact_boost_solve_or_singular_direction` (a declared boost's solve, certified at the cut or refused with its direction) | [`ContactOperands`] through `hnn::contact::certify_boost` |
//! | `HNN/Ring.two_port_reference_balance` | [`Operands::port_scatterings`] |
//!
//! [definition; agent-inferred] **The path attenuation** ([`path_attenuation`], review C2) reads, at
//! a cut, the least `Σ_a β_a Q_a / 2` over the source-to-receiver walks within the receiver's last
//! epoch, and calls the path open when `2^(−x)` is at least the receiver's grain `1/L_R`. The refine
//! receipt reports it, so a shielded receiver is a located cause, not a silent uniform face.

mod law;
pub use law::{
    ContactTransitLaw, JunctionLaw, RingElementLaw, kirchhoff_node, node_bond,
};

use num_bigint::BigInt;
use num_traits::{One, Signed, ToPrimitive, Zero};

use crate::geometry::swing::half_turn;
use crate::holon::element::ContactConstitution;
use crate::hnn::HnnError;
use crate::hnn::chart::{ChartKey, ChartReading, ChartWords, Charts, WordLattice, refine};
use crate::hnn::constitution::Lattice;
use crate::hnn::field::{Current, End, Field, FieldMaterial};
use crate::hnn::realization::{entries, indexed};
use crate::hnn::ring::ResonatorOperands;
#[cfg(test)]
use crate::hnn::ring::{PortScattering, port_scattering};
use crate::ratio::exponentiated::power_of_two;
use crate::ratio::linear::ExactRatMatrix;
use crate::ratio::linear::vector::{add, dot, integer_dot, integral, lcm, scale, sub};
use crate::ratio::{Rat, integer, rat};

// -------------------------------------------------------------------------------------------
// the exponent

/// [definition] **A contact's exponent at the cut**: its pair quadrance `Q_a`, `s_a = −β_a Q_a / 2`,
/// and that exponent's carry `n_a = ⌊s_a⌋` and phase class `φ_a = L(s_a − n_a) ∈ ℤ/L`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExponentReading {
    pub quadrance: Rat,
    pub exponent: Rat,
    pub carry: BigInt,
    pub phase: u64,
}

/// The exponent of one contact at a lift point, read from the two rings' screws.
pub fn contact_exponent(
    field: &Field,
    contact: usize,
    lift: &[BigInt],
) -> Result<ExponentReading, HnnError> {
    let declared = field.contact(contact);
    let quadrance = declared.pair(field, lift).quadrance().clone();
    let exponent = -(declared.exponent() * &quadrance) / integer(2);
    let carry = exponent.floor().to_integer();
    let grain = BigInt::from(field.exponent_grain());
    let class = (&exponent - Rat::from_integer(carry.clone())) * Rat::from_integer(grain.clone());
    if !class.is_integer() {
        // The declared lattice makes `s_a ∈ (1/L)ℤ`; a reading off it is a declaration defect.
        return Err(HnnError::ExponentLattice {
            contact,
            exponent: Box::new(declared.exponent().clone()),
            lattice: Box::new(
                Rat::from_integer(BigInt::from(2) * field.quadrance_denominator())
                    / Rat::from_integer(grain),
            ),
        });
    }
    let phase = class
        .to_integer()
        .to_u64()
        .expect("a phase class lies in ℤ/L");
    Ok(ExponentReading {
        quadrance,
        exponent,
        carry,
        phase,
    })
}

/// [definition] **The source-to-receiver path attenuation at a lift point** (review C2): the least
/// `x = Σ_a β_a Q_a / 2 = −Σ_a s_a` over the walks of at most `hops` contacts from a source ring
/// to the receiving ring, in bits (the walk's product of participation factors is `2^(−x)`), and
/// whether the path is **open**: `2^(−x) ≥ 1/L_R`, the receiver's grain, so that a unit change at
/// the source still moves the receiver's logits by at least one grain cell. A reading of the
/// medium at the cut; it enters no law.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PathAttenuation {
    pub exponent: Rat,
    pub open: bool,
}

/// **The least path attenuation** from the source rings to `ring` within `hops` contacts, read at
/// the lift point against the receiver's grain `L_R` (open when `2^x ≤ L_R`, compared exactly as
/// `2^(p) ≤ L_R^q` for `x = p/q`). Refused when no walk of that length reaches the ring.
pub fn path_attenuation(
    field: &Field,
    lift: &[BigInt],
    ring: usize,
    hops: usize,
    grain: u64,
) -> Result<PathAttenuation, HnnError> {
    if ring >= field.rings().len() {
        return Err(HnnError::RingOutside {
            ring,
            rings: field.rings().len(),
        });
    }
    let costs = (0..field.contacts().len())
        .map(|contact| contact_exponent(field, contact, lift).map(|reading| -reading.exponent))
        .collect::<Result<Vec<Rat>, HnnError>>()?;
    let mut least: Vec<Option<Rat>> = vec![None; field.rings().len()];
    for &source in field.sources() {
        least[source] = Some(Rat::zero());
    }
    for _ in 0..hops {
        let mut next = least.clone();
        for (contact, cost) in field.contacts().iter().zip(&costs) {
            let (g, h) = contact.ends();
            for (here, there) in [(g, h), (h, g)] {
                if let Some(reached) = &least[here] {
                    let through = reached + cost;
                    if next[there].as_ref().is_none_or(|known| &through < known) {
                        next[there] = Some(through);
                    }
                }
            }
        }
        least = next;
    }
    let exponent = least[ring].clone().ok_or(HnnError::Unreached { ring })?;
    let open = if exponent.is_positive() {
        let power = BigInt::one() << exponent.numer().to_usize().ok_or(HnnError::CountOverflow)?;
        let bound = num_traits::pow(
            BigInt::from(grain),
            exponent.denom().to_usize().ok_or(HnnError::CountOverflow)?,
        );
        power <= bound
    } else {
        true
    };
    Ok(PathAttenuation { exponent, open })
}

// -------------------------------------------------------------------------------------------
// the executed solve

/// [definition] **An executed solve**: the exact inverse (the law), or a certified lattice chart
/// (the lattice word). The word applies it forward and its return applies its transpose, so the paired
/// adjoint keeps the operands the forward executed (Lean `HNN/LatticeWord.executed_adjoint_unique`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Solve {
    Exact { rows: Rows, transposed: Rows },
    Chart(ChartWords),
}

impl Solve {
    fn exact(inverse: &ExactRatMatrix) -> Result<Self, HnnError> {
        Ok(Self::Exact {
            rows: Rows::of(inverse),
            transposed: Rows::of(&inverse.transpose()?),
        })
    }

    /// `X̂ y`.
    pub(crate) fn apply(&self, vector: &[Rat]) -> Result<Vec<Rat>, HnnError> {
        match self {
            Self::Exact { rows, .. } => Ok(rows.apply(vector)),
            Self::Chart(chart) => chart.apply_factored(vector),
        }
    }

    /// `X̂ᵀ λ`: the executed adjoint.
    pub(crate) fn apply_transpose(&self, vector: &[Rat]) -> Result<Vec<Rat>, HnnError> {
        match self {
            Self::Exact { transposed, .. } => Ok(transposed.apply(vector)),
            Self::Chart(chart) => chart.apply_transpose_factored(vector),
        }
    }

    /// The executed map, as an exact matrix.
    pub(crate) fn matrix(&self) -> Result<ExactRatMatrix, HnnError> {
        match self {
            Self::Exact { rows, .. } => rows.matrix(),
            Self::Chart(chart) => chart.to_matrix(),
        }
    }
}

/// **The executed solve of an operator**: the chart refined from the start (lattice), or the exact
/// inverse (the law).
fn solve_of(
    operator: &ExactRatMatrix,
    lattice: Option<(&WordLattice, ChartKey, Option<&ChartWords>)>,
) -> Result<(Solve, Option<ChartReading>), HnnError> {
    match lattice {
        Some((lattice, key, start)) => {
            let (chart, reading) = refine(key, operator, start, lattice)?;
            Ok((Solve::Chart(chart), Some(reading)))
        }
        None => Ok((Solve::exact(&operator.inverse()?)?, None)),
    }
}

// -------------------------------------------------------------------------------------------
// the operands at the cut

/// [definition] **A ring's operands at the cut**: its admittance, the sheet classes of its standing
/// contrast, its element `K_r = W_s + Σ σ_ρ A_ρ`, the contrast port `W_c`, and the executed solve of
/// `I − ½K_r` (the exact inverse, or its certified chart with its reading).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RingOperands {
    admittance: Rat,
    sheets: Vec<bool>,
    element: ExactRatMatrix,
    passive: ExactRatMatrix,
    contrast: ExactRatMatrix,
    solve: Solve,
    chart: Option<ChartReading>,
    element_rows: Rows,
    passive_rows: Option<Rows>,
    contrast_rows: Option<Rows>,
    contrast_transposed: Option<Rows>,
}

/// **The element material read from the constitution**: the sheet classes, `W_s = −ffᵀ` and
/// `K = W_s + Σ σ_ρ A_ρ`. Public for a realization that forms the ring's operator
/// ([`ring_operator`]) and its balance's operands off the host (`holonics-cuda::hnn::port`).
pub fn element_material(
    contrast_reading: &[Rat],
    passive_factor: &ExactRatMatrix,
    contrast_port: &ExactRatMatrix,
    slices: &[(Vec<Rat>, Vec<Rat>)],
) -> Result<(Vec<bool>, ExactRatMatrix, ExactRatMatrix), HnnError> {
    let n = contrast_reading.len();
    if slices.len() != n || slices.iter().any(|(u, v)| u.len() != n || v.len() != n) {
        return Err(HnnError::Shape {
            what: "skew slices (one per realified coordinate)",
            expected: n,
            found: slices.len(),
        });
    }
    if passive_factor.rows() != n || contrast_port.rows() != n || contrast_port.columns() != n {
        return Err(HnnError::Shape {
            what: "ring element material",
            expected: n,
            found: passive_factor.rows(),
        });
    }
    let sheets: Vec<bool> = contrast_reading.iter().map(|x| !x.is_negative()).collect();
    let passive = gram(passive_factor)?.scaled(&-Rat::one());
    // Σ_ρ σ_ρ (u_ρ v_ρᵀ − v_ρ u_ρᵀ), accumulated as integers over one common denominator.
    let charted: Vec<(Vec<BigInt>, BigInt, Vec<BigInt>, BigInt)> = slices
        .iter()
        .map(|(u, v)| {
            let (u, du) = integral(u);
            let (v, dv) = integral(v);
            (u, du, v, dv)
        })
        .collect();
    let denominator = charted
        .iter()
        .fold(BigInt::one(), |d, (_, du, _, dv)| lcm(&d, &(du * dv)));
    let mut skew = vec![vec![BigInt::zero(); n]; n];
    for ((u, du, v, dv), sheet) in charted.iter().zip(&sheets) {
        let mut weight = &denominator / (du * dv);
        if !*sheet {
            weight = -weight;
        }
        for i in 0..n {
            if u[i].is_zero() && v[i].is_zero() {
                continue;
            }
            for j in 0..n {
                let term = &u[i] * &v[j] - &v[i] * &u[j];
                if !term.is_zero() {
                    skew[i][j] += &weight * term;
                }
            }
        }
    }
    let element = ExactRatMatrix::shaped(
        n,
        n,
        (0..n)
            .map(|i| {
                (0..n)
                    .map(|j| {
                        passive.get(i, j).expect("in range")
                            + Rat::new(skew[i][j].clone(), denominator.clone())
                    })
                    .collect()
            })
            .collect(),
    )?;
    Ok((sheets, passive, element))
}

/// **The ring element's operator** `I − ½K_r`, whose inverse (exact, or its certified chart) is the
/// element's solve. Public for a realization that charts it off the host.
pub fn ring_operator(element: &ExactRatMatrix) -> Result<ExactRatMatrix, HnnError> {
    Ok(ExactRatMatrix::identity(element.rows())?.subtract(&element.scaled(&rat(1, 2)))?)
}

impl RingOperands {
    /// **A ring's operands under the exact law**, from its declared admittance and its element
    /// material, at the sheet classes of the standing contrast `Δ_r` (`σ_ρ = sign Δ_r[ρ]`,
    /// `sign 0 = +1`, the half-open sheet): the solve is the exact `(I − ½K_r)⁻¹`.
    pub fn new(
        admittance: Rat,
        contrast_reading: &[Rat],
        passive_factor: &ExactRatMatrix,
        contrast_port: &ExactRatMatrix,
        slices: &[(Vec<Rat>, Vec<Rat>)],
    ) -> Result<Self, HnnError> {
        Self::build(
            admittance,
            contrast_reading,
            passive_factor,
            contrast_port,
            slices,
            None,
        )
    }

    /// **A ring's operands on the word's lattices**: the solve is the chart of `(I − ½K_r)⁻¹`
    /// refined from `start` ([`crate::hnn::chart::refine`]), with its reading.
    #[allow(clippy::too_many_arguments)]
    pub fn charted(
        admittance: Rat,
        contrast_reading: &[Rat],
        passive_factor: &ExactRatMatrix,
        contrast_port: &ExactRatMatrix,
        slices: &[(Vec<Rat>, Vec<Rat>)],
        key: ChartKey,
        lattice: &WordLattice,
        start: Option<&ChartWords>,
    ) -> Result<Self, HnnError> {
        Self::build(
            admittance,
            contrast_reading,
            passive_factor,
            contrast_port,
            slices,
            Some((lattice, key, start)),
        )
    }

    fn build(
        admittance: Rat,
        contrast_reading: &[Rat],
        passive_factor: &ExactRatMatrix,
        contrast_port: &ExactRatMatrix,
        slices: &[(Vec<Rat>, Vec<Rat>)],
        lattice: Option<(&WordLattice, ChartKey, Option<&ChartWords>)>,
    ) -> Result<Self, HnnError> {
        let (sheets, passive, element) =
            element_material(contrast_reading, passive_factor, contrast_port, slices)?;
        let left = ring_operator(&element)?;
        let (solve, chart) = solve_of(&left, lattice)?;
        let contrast = !is_zero_matrix(contrast_port);
        Ok(Self {
            admittance,
            sheets,
            solve,
            chart,
            element_rows: Rows::of(&element),
            passive_rows: (!is_zero_matrix(&passive)).then(|| Rows::of(&passive)),
            contrast_rows: contrast.then(|| Rows::of(contrast_port)),
            contrast_transposed: contrast
                .then(|| contrast_port.transpose().map(|t| Rows::of(&t)))
                .transpose()?,
            element,
            passive,
            contrast: contrast_port.clone(),
        })
    }

    pub fn admittance(&self) -> &Rat {
        &self.admittance
    }

    /// The sheet classes `σ_ρ` (`true` for `+1`).
    pub fn sheets(&self) -> &[bool] {
        &self.sheets
    }

    /// `K_r`.
    pub fn element(&self) -> &ExactRatMatrix {
        &self.element
    }

    /// `W_s,r = −f fᵀ`.
    pub fn passive(&self) -> &ExactRatMatrix {
        &self.passive
    }

    /// `W_c,r`.
    pub fn contrast(&self) -> &ExactRatMatrix {
        &self.contrast
    }

    pub fn width(&self) -> usize {
        self.element.rows()
    }

    /// The executed solve of `I − ½K_r`, as an exact matrix (the exact inverse, or the chart).
    pub fn solve(&self) -> Result<ExactRatMatrix, HnnError> {
        self.solve.matrix()
    }

    /// The chart's reading (certificate, steps, seed); `None` under the exact law.
    pub fn chart(&self) -> Option<&ChartReading> {
        self.chart.as_ref()
    }

    /// The executed solve's chart, when the word is on its lattices.
    pub(crate) fn chart_words(&self) -> Option<&ChartWords> {
        match &self.solve {
            Solve::Chart(chart) => Some(chart),
            Solve::Exact { .. } => None,
        }
    }

    /// `X̂ᵀ s̄`: the element's executed adjoint.
    pub(crate) fn solve_transpose(&self, covector: &[Rat]) -> Result<Vec<Rat>, HnnError> {
        self.solve.apply_transpose(covector)
    }

    /// `W_cᵀ u`, or zero for an absent port.
    pub(crate) fn contrast_transpose(&self, covector: &[Rat]) -> Vec<Rat> {
        match &self.contrast_transposed {
            Some(rows) => rows.apply(covector),
            None => vec![Rat::zero(); covector.len()],
        }
    }
}

/// [definition] **A contact's operands at the cut**: its ends and channel selections, its exponent
/// reading and conductance `G_a = 2^(n_a) Y_a`, its squared forms `C_a`, `K_a`, `D_a`, its normalized
/// operator `m_a = 1 + (G_a/2h)(2C_a + hD_a + (h²/2)K_a)` and that operator's executed solve (the
/// exact inverse, or its certified chart with its reading).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ContactOperands {
    ends: (usize, usize),
    selection: (Vec<usize>, Vec<usize>),
    exponent: ExponentReading,
    conductance: Rat,
    material: ContactConstitution,
    storage_rows: Option<Rows>,
    stiffness_rows: Option<Rows>,
    dissipation_rows: Option<Rows>,
    operator: ExactRatMatrix,
    operator_rows: Rows,
    operator_norm: Rat,
    solve: Solve,
    chart: Option<ChartReading>,
}

impl ContactOperands {
    /// **A contact's operands under the exact law**, from its geometry reading, its conductance,
    /// the hop `h` and its three square factors (`C = c cᵀ`, `K = b bᵀ`, `D = F Fᵀ`, each `k_a × m`).
    /// `m_a ⪰ 1` for `G_a > 0`, so its inverse exists (`tick_well_defined`).
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        ends: (usize, usize),
        selection: (Vec<usize>, Vec<usize>),
        exponent: ExponentReading,
        conductance: Rat,
        step: &Rat,
        storage_factor: &ExactRatMatrix,
        stiffness_factor: &ExactRatMatrix,
        dissipation_factor: &ExactRatMatrix,
    ) -> Result<Self, HnnError> {
        Self::build(
            ends,
            selection,
            exponent,
            conductance,
            step,
            [storage_factor, stiffness_factor, dissipation_factor],
            None,
            None,
        )
    }

    /// **A contact's operands on the word's lattices**: the solve is the chart of `m_a⁻¹` refined
    /// from `start`, with its reading.
    #[allow(clippy::too_many_arguments)]
    pub fn charted(
        ends: (usize, usize),
        selection: (Vec<usize>, Vec<usize>),
        exponent: ExponentReading,
        conductance: Rat,
        step: &Rat,
        factors: [&ExactRatMatrix; 3],
        key: ChartKey,
        lattice: &WordLattice,
        start: Option<&ChartWords>,
    ) -> Result<Self, HnnError> {
        Self::build(
            ends,
            selection,
            exponent,
            conductance,
            step,
            factors,
            None,
            Some((lattice, key, start)),
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn build(
        ends: (usize, usize),
        selection: (Vec<usize>, Vec<usize>),
        exponent: ExponentReading,
        conductance: Rat,
        step: &Rat,
        [storage_factor, stiffness_factor, dissipation_factor]: [&ExactRatMatrix; 3],
        signature: Option<(usize, &[bool])>,
        lattice: Option<(&WordLattice, ChartKey, Option<&ChartWords>)>,
    ) -> Result<Self, HnnError> {
        let k = selection.0.len();
        let square = |factor: &ExactRatMatrix| -> Result<ExactRatMatrix, HnnError> {
            if factor.rows() != k {
                return Err(HnnError::Shape {
                    what: "contact factor rows (the channel width)",
                    expected: k,
                    found: factor.rows(),
                });
            }
            gram(factor)
        };
        let storage = square(storage_factor)?;
        // A declared signature makes the stiffness `b diag(σ) bᵀ` (a boost where a column is
        // negative, `hnn::contact`); it is certified at this cut's conductance before its solve.
        let stiffness = match signature {
            Some((_, signs)) => {
                if stiffness_factor.rows() != k {
                    return Err(HnnError::Shape {
                        what: "contact factor rows (the channel width)",
                        expected: k,
                        found: stiffness_factor.rows(),
                    });
                }
                crate::hnn::contact::signed_stiffness(stiffness_factor, Some(signs))?
            }
            None => square(stiffness_factor)?,
        };
        let dissipation = square(dissipation_factor)?;
        if !conductance.is_positive() || !step.is_positive() {
            return Err(HnnError::NonpositiveDeclaration);
        }
        if let Some((contact, signs)) = signature
            && signs.iter().any(|positive| !positive)
        {
            crate::hnn::contact::certify_boost(
                contact,
                [&storage, &stiffness, &dissipation],
                &conductance,
                step,
            )?;
        }
        // One library element relation owns the physical forms. Native rows/charts below realize
        // m = I + (G/(2h))(2C + hD + (h²/2)K) on that same relation, including singular C.
        let material = ContactConstitution::new(storage, stiffness, dissipation)?;
        let (storage, stiffness, dissipation) = material.forms();
        let operator = material.operator(&conductance, step)?;
        let operator_norm = (0..k)
            .map(|i| {
                operator
                    .row(i)
                    .expect("in range")
                    .iter()
                    .map(|x| x.abs())
                    .sum::<Rat>()
            })
            .max()
            .unwrap_or_else(Rat::zero);
        let (solve, chart) = solve_of(&operator, lattice)?;
        let rows = |form: &ExactRatMatrix| (!is_zero_matrix(form)).then(|| Rows::of(form));
        Ok(Self {
            ends,
            selection,
            exponent,
            conductance,
            storage_rows: rows(storage),
            stiffness_rows: rows(stiffness),
            dissipation_rows: rows(dissipation),
            material,
            operator_rows: Rows::of(&operator),
            operator,
            operator_norm,
            solve,
            chart,
        })
    }

    pub fn ends(&self) -> (usize, usize) {
        self.ends
    }

    /// `G_a`, the port conductance at both ends.
    pub fn conductance(&self) -> &Rat {
        &self.conductance
    }

    /// The decoders of the contact's wave coordinates `(zeta/h, u/(hG), w/G)`.
    /// The common wave grain is encoded before splitting and decoded afterwards;
    /// these exact scales depend on the actual clock and reference, never material.
    pub fn wave_scales(&self, step: &Rat) -> [Rat; 3] {
        [step.clone(), step * &self.conductance, self.conductance.clone()]
    }

    pub fn exponent(&self) -> &ExponentReading {
        &self.exponent
    }

    /// `C_a`, `K_a`, `D_a`.
    pub fn forms(&self) -> (&ExactRatMatrix, &ExactRatMatrix, &ExactRatMatrix) {
        self.material.forms()
    }

    /// `m_a = 1 + (G_a/2h)(2C_a + hD_a + (h²/2)K_a)`.
    pub fn operator(&self) -> &ExactRatMatrix {
        &self.operator
    }

    /// The executed solve of `m_a`, as an exact matrix (the exact inverse, or the chart).
    pub fn solve(&self) -> Result<ExactRatMatrix, HnnError> {
        self.solve.matrix()
    }

    /// The chart's reading; `None` under the exact law.
    pub fn chart(&self) -> Option<&ChartReading> {
        self.chart.as_ref()
    }

    /// The executed solve's chart, when the word is on its lattices.
    pub(crate) fn chart_words(&self) -> Option<&ChartWords> {
        match &self.solve {
            Solve::Chart(chart) => Some(chart),
            Solve::Exact { .. } => None,
        }
    }

    /// `m̂ᵀ ζ̄`: the transit's executed adjoint.
    pub(crate) fn solve_transpose(&self, covector: &[Rat]) -> Result<Vec<Rat>, HnnError> {
        self.solve.apply_transpose(covector)
    }

    pub fn width(&self) -> usize {
        self.selection.0.len()
    }

    /// The channel's selections at the two ends.
    pub(crate) fn selection(&self) -> (&[usize], &[usize]) {
        (&self.selection.0, &self.selection.1)
    }

    /// `E_a = ½ w*C w + ½ u*K u`.
    pub fn energy(&self, displacement: &[Rat], rate: &[Rat]) -> Result<Rat, HnnError> {
        Ok(
            (quadratic(&self.storage_rows, rate) + quadratic(&self.stiffness_rows, displacement))
                / integer(2),
        )
    }

    /// `C w` and `K u` (zero for an absent form).
    fn forms_applied(&self, displacement: &[Rat], rate: &[Rat]) -> (Vec<Rat>, Vec<Rat>) {
        let apply = |form: &Option<Rows>, vector: &[Rat]| match form {
            Some(rows) => rows.apply(vector),
            None => vec![Rat::zero(); vector.len()],
        };
        (
            apply(&self.storage_rows, rate),
            apply(&self.stiffness_rows, displacement),
        )
    }
}

/// [definition] **Every operand of a word, fixed at the cut**, with the junctions' executed weights
/// (and their exact ones, which the balance's residual reads), the word's declared precisions
/// (`None` under the exact law) and every chart's reading.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Operands {
    step: Rat,
    rings: Vec<RingOperands>,
    contacts: Vec<ContactOperands>,
    /// Each ring's loaded resonator (campaign 2, `hnn::ring`), where the constitution declares one.
    /// Its charts stay apart from [`Operands::charts`]; the word composes its returned storage wave
    /// after the ring element and carries the resonator's own word-local state.
    resonators: Vec<Option<ResonatorOperands>>,
    /// Each contact's declared surface-storage density `γ` (#31), where the constitution declares
    /// its break law (`hnn::contact::BreakReceipt`).
    surfaces: Vec<Option<Rat>>,
    incident: Vec<Vec<usize>>,
    weights: Vec<Vec<Rat>>,
    exact_weights: Vec<Vec<Rat>>,
    junction_certificates: Vec<Rat>,
    lattice: Option<WordLattice>,
}

/// The recording declaration that selects a prepared cut's exact port solve. It carries
/// no incident pressure, clock, state or remainder: those remain the actual Word's inputs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PreparedRecording {
    pub ring: usize,
    pub coordinate: usize,
    pub lattice: Option<Lattice>,
}

/// The coefficient preparation performed at this use, not a motion or learning receipt.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PreparationRead {
    /// The ordinary native constructor built and certified this cut's operands.
    Built,
    /// The exact producing inputs and solved charts agreed with the one kept cut.
    Reused,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct PreparedRingMaterial {
    standing: Vec<Rat>,
    passive: ExactRatMatrix,
    contrast: ExactRatMatrix,
    slices: Vec<(Vec<Rat>, Vec<Rat>)>,
    resonator: Option<crate::hnn::ring::ResonatorMaterial>,
    source: Option<ExactRatMatrix>,
    symmetry: Option<crate::hnn::paired::PortSymmetry>,
    pairs: Vec<Option<crate::hnn::moment::PairPort>>,
    receiving: Option<ExactRatMatrix>,
    carrier: crate::hnn::receiving::ReceivingCarrier,
    transport: Rat,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct PreparedContactMaterial {
    storage: ExactRatMatrix,
    stiffness: ExactRatMatrix,
    dissipation: ExactRatMatrix,
    signature: Option<Vec<bool>>,
    surface: Option<Rat>,
}

/// Inputs of the native material read, with the source and receiving relations included
/// conservatively. No publication label stands in for equality. Statistical tree/population
/// state is absent from `FieldMaterial` and from this operand constructor.
#[derive(Clone, Debug, PartialEq, Eq)]
struct PreparedMaterial {
    rings: Vec<PreparedRingMaterial>,
    contacts: Vec<PreparedContactMaterial>,
}

impl PreparedMaterial {
    fn read(field: &Field, material: &dyn FieldMaterial) -> Self {
        Self {
            rings: (0..field.rings().len())
                .map(|g| PreparedRingMaterial {
                    standing: material.standing(g).to_vec(),
                    passive: material.passive_factor(g).clone(),
                    contrast: material.contrast_port(g).clone(),
                    slices: material.slices(g).to_vec(),
                    resonator: material.ring_resonator(g).cloned(),
                    source: material.source_port(g).cloned(),
                    symmetry: material.source_symmetry(g).cloned(),
                    pairs: field.offsets().iter().map(|&o| material.pair_port(g, o).cloned()).collect(),
                    receiving: material.receiving_map(g).cloned(),
                    carrier: material.receiving_carrier(g),
                    transport: material.transport(g),
                })
                .collect(),
            contacts: (0..field.contacts().len())
                .map(|a| PreparedContactMaterial {
                    storage: material.contact_storage(a).clone(),
                    stiffness: material.contact_stiffness(a).clone(),
                    dissipation: material.contact_dissipation(a).clone(),
                    signature: material.contact_stiffness_signature(a).map(<[bool]>::to_vec),
                    surface: material.contact_surface_storage(a).cloned(),
                })
                .collect(),
        }
    }

    fn matches(&self, field: &Field, material: &dyn FieldMaterial) -> bool {
        self.rings.iter().enumerate().all(|(g, r)| {
            r.standing == material.standing(g)
                && r.passive == *material.passive_factor(g)
                && r.contrast == *material.contrast_port(g)
                && r.slices == material.slices(g)
                && r.resonator.as_ref() == material.ring_resonator(g)
                && r.source.as_ref() == material.source_port(g)
                && r.symmetry.as_ref() == material.source_symmetry(g)
                && r.pairs.iter().zip(field.offsets()).all(|(p, &o)| p.as_ref() == material.pair_port(g, o))
                && r.receiving.as_ref() == material.receiving_map(g)
                && r.carrier == material.receiving_carrier(g)
                && r.transport == material.transport(g)
        }) && self.contacts.iter().enumerate().all(|(a, c)| {
            c.storage == *material.contact_storage(a)
                && c.stiffness == *material.contact_stiffness(a)
                && c.dissipation == *material.contact_dissipation(a)
                && c.signature.as_deref() == material.contact_stiffness_signature(a)
                && c.surface.as_ref() == material.contact_surface_storage(a)
        })
    }
}

#[derive(Clone, Debug)]
struct PreparedCut {
    field: Field,
    material: PreparedMaterial,
    current: Current,
    recording: Option<PreparedRecording>,
    // Only the solved entries this cut actually consumed, not every historical key in Charts.
    solved: Vec<(ChartKey, ChartWords)>,
    operands: Operands,
}

/// One prepared, certified native cut. An unchanged cut reuses its actual solved matrices
/// and rows; a changed field, material, lift, recording declaration or consumed chart evicts
/// it before the ordinary constructor runs. This is a derived coefficient representation,
/// not a retained passage, a fixed model, or a collection of previous cuts. It holds at most
/// one entry and no current, pressure or recording trajectory beyond the producing lift key.
///
/// [agent-inferred] `prepare` preserves each logical Word boundary. In particular it does
/// not keep a Word's transient remainders alive past their existing release, fuse file-fetch
/// chunks into receiver sections, or select a pump phase: the actual Word reads its clock.
/// Charted free resonators currently rebuild, because their chart receipt has no reuse arm;
/// exact recorded ports and cuts without those resonators can reuse the complete operands.
#[derive(Clone, Debug, Default)]
pub struct PreparedOperands {
    cut: Option<PreparedCut>,
}

impl PreparedOperands {
    pub fn new() -> Self {
        Self::default()
    }

    /// Release this derived representation at a publication/rekey boundary. Exact input
    /// comparison is still mandatory even when a caller already invalidated by an event.
    pub fn invalidate(&mut self) {
        self.cut = None;
    }

    /// The number of prepared cuts, bounded by one; this is not a whole-heap byte bound.
    pub fn len(&self) -> usize {
        usize::from(self.cut.is_some())
    }

    pub fn is_empty(&self) -> bool {
        self.cut.is_none()
    }

    /// The native charted cut, optionally followed by the recording port's exact re-cut.
    /// On a hit only exact input equality is read: reused chart certificates report
    /// `ChartStart::Reused` and zero new steps, never the original cold construction.
    /// On a miss a failed construction leaves no cached cut and publishes no new Charts.
    pub fn prepare(
        &mut self,
        field: &Field,
        material: &dyn FieldMaterial,
        current: &Current,
        charts: &mut Charts,
        recording: Option<PreparedRecording>,
    ) -> Result<(Operands, PreparationRead), HnnError> {
        if let Some(cut) = &self.cut
            && cut.field == *field
            && cut.current == *current
            && cut.recording == recording
            && cut.material.matches(field, material)
            && cut.solved.iter().all(|(key, words)| charts.get(key) == Some(words))
            && cut.operands.resonators.iter().flatten().all(|r| r.charts().is_empty())
        {
            let mut operands = cut.operands.clone();
            for ring in &mut operands.rings {
                ring.chart = ring.chart.as_ref().map(ChartReading::reused);
            }
            for contact in &mut operands.contacts {
                contact.chart = contact.chart.as_ref().map(ChartReading::reused);
            }
            return Ok((operands, PreparationRead::Reused));
        }
        self.invalidate();
        let mut staged = charts.clone();
        let mut operands = Operands::at_cut_charted(field, material, current, &mut staged)?;
        if let Some(recording) = recording {
            operands.exact_resonator(recording.ring)?;
        }
        let solved = operands.rings.iter()
            .filter_map(|r| Some((r.chart.as_ref()?.key.clone(), r.chart_words()?.clone())))
            .chain(operands.contacts.iter()
                .filter_map(|c| Some((c.chart.as_ref()?.key.clone(), c.chart_words()?.clone()))))
            .collect();
        self.cut = Some(PreparedCut {
            field: field.clone(),
            material: PreparedMaterial::read(field, material),
            current: current.clone(),
            recording,
            solved,
            operands: operands.clone(),
        });
        *charts = staged;
        Ok((operands, PreparationRead::Built))
    }
}

/// **One ring's operands from the constitution**: its admittance and element material at the sheet
/// classes of its standing contrast `Δ_r = Σ_(a∋r) U_(r←a) q_(other end) − q_r`
/// ([`Field::standing_contrast`], read from the connection incidence's blocks), under the exact law.
/// They read no lift point; the contacts' conductances do.
pub fn ring_operands(
    field: &Field,
    constitution: &dyn FieldMaterial,
    index: usize,
) -> Result<RingOperands, HnnError> {
    ring_operands_on(field, constitution, index, None)
}

fn ring_operands_on(
    field: &Field,
    constitution: &dyn FieldMaterial,
    index: usize,
    lattice: Option<(&WordLattice, Option<&ChartWords>)>,
) -> Result<RingOperands, HnnError> {
    let ring = field.rings().get(index).ok_or(HnnError::RingOutside {
        ring: index,
        rings: field.rings().len(),
    })?;
    let contrast = field.standing_contrast(constitution, index)?;
    RingOperands::build(
        ring.admittance().clone(),
        &contrast,
        constitution.passive_factor(index),
        constitution.contrast_port(index),
        constitution.slices(index),
        lattice.map(|(lattice, start)| (lattice, ChartKey::Ring(index), start)),
    )
}

/// **The junction's weights**: the exact participation weights `w_p = W_p/(Y_r + Σ G_a)` (storage
/// port first, then the incident contacts in order) and, on the word's lattices, their chart:
/// `ŵ_a` at the nearest point of `2^(−L_c)ℤ` to `w_a`, ties upward, and `ŵ_s = 1 − Σ ŵ_a`, so the
/// executed weights sum to one exactly. Returns the executed weights, the exact ones and the
/// chart's certificate `‖ŵ − w‖₁` (zero under the exact law).
pub fn junction_weights(
    admittance: &Rat,
    conductances: &[&Rat],
    lattice: Option<&Lattice>,
) -> Result<(Vec<Rat>, Vec<Rat>, Rat), HnnError> {
    let total = conductances
        .iter()
        .fold(admittance.clone(), |sum, g| sum + *g);
    if !total.is_positive() {
        return Err(HnnError::NonpositiveDeclaration);
    }
    let exact: Vec<Rat> = std::iter::once(admittance)
        .chain(conductances.iter().copied())
        .map(|w| w / &total)
        .collect();
    let Some(lattice) = lattice else {
        return Ok((exact.clone(), exact, Rat::zero()));
    };
    let unit = lattice.unit();
    let contacts: Vec<Rat> = exact[1..]
        .iter()
        .map(|w| Rat::from_integer(lattice.div_rem(w).0) * &unit)
        .collect();
    let own = Rat::one() - contacts.iter().sum::<Rat>();
    let executed: Vec<Rat> = std::iter::once(own).chain(contacts).collect();
    let certificate = executed
        .iter()
        .zip(&exact)
        .map(|(a, b)| (a - b).abs())
        .sum();
    Ok((executed, exact, certificate))
}

impl Operands {
    /// **The operands at the cut** `(Θ, λ)` on the field's declared word: each contact's exponent
    /// from the pair quadrance of its rings' screws at `λ`, each ring's sheet classes from the
    /// standing contrast `Δ_r = Σ_(a∋r) U_(r←a) q_(other end) − q_r`, the constitution's factors,
    /// and every solve seeded afresh ([`crate::hnn::chart::refine`] from no start); under the exact
    /// law, every solve exact.
    pub fn at_cut(
        field: &Field,
        constitution: &dyn FieldMaterial,
        current: &Current,
    ) -> Result<Self, HnnError> {
        Self::at_cut_charted(field, constitution, current, &mut Charts::new())
    }

    /// **The operands at the cut, warm-started from a resident's charts**: each solve refines the
    /// chart its key last left, and the refined charts replace them.
    pub fn at_cut_charted(
        field: &Field,
        constitution: &dyn FieldMaterial,
        current: &Current,
        charts: &mut Charts,
    ) -> Result<Self, HnnError> {
        let operands = Self::build(
            field,
            constitution,
            current,
            field.word_lattice().copied(),
            charts,
        )?;
        for ring in &operands.rings {
            if let (Some(reading), Some(chart)) = (&ring.chart, ring.chart_words()) {
                charts.insert(reading.key.clone(), chart.clone());
            }
        }
        for contact in &operands.contacts {
            if let (Some(reading), Some(chart)) = (&contact.chart, contact.chart_words()) {
                charts.insert(reading.key.clone(), chart.clone());
            }
        }
        Ok(operands)
    }

    /// **The operands at the cut under the exact law**: every solve the exact inverse and every
    /// junction weight exact (the observability rank's map, and the law the certificates are read
    /// against).
    pub fn exact_at_cut(
        field: &Field,
        constitution: &dyn FieldMaterial,
        current: &Current,
    ) -> Result<Self, HnnError> {
        Self::build(field, constitution, current, None, &Charts::new())
    }

    fn build(
        field: &Field,
        constitution: &dyn FieldMaterial,
        current: &Current,
        lattice: Option<WordLattice>,
        charts: &Charts,
    ) -> Result<Self, HnnError> {
        crate::hnn::word::work::reached(crate::hnn::word::work::Event::MaterialCutAttempt);
        // Each ring's operands read only its own material, the standings and its own chart; each
        // contact's only its own factors, its two rings' screws and its own chart: the rings, then
        // the contacts, run together.
        let rings = indexed(field.rings().len(), |index| {
            ring_operands_on(
                field,
                constitution,
                index,
                lattice
                    .as_ref()
                    .map(|lattice| (lattice, charts.get(&ChartKey::Ring(index)))),
            )
        })?;
        let contacts = indexed(field.contacts().len(), |index| {
            let contact = field.contact(index);
            let exponent = contact_exponent(field, index, current.lift())?;
            if exponent.phase != 0 {
                return Err(HnnError::ExponentPhase {
                    contact: index,
                    phase: exponent.phase,
                    grain: field.exponent_grain(),
                });
            }
            let conductance = power_of_two(&exponent.carry)? * contact.admittance();
            let key = ChartKey::Contact {
                contact: index,
                carry: exponent.carry.clone(),
            };
            let start = charts.get(&key);
            ContactOperands::build(
                contact.ends(),
                (contact.selection(End::From), contact.selection(End::To)),
                exponent,
                conductance,
                field.step(),
                [
                    constitution.contact_storage(index),
                    constitution.contact_stiffness(index),
                    constitution.contact_dissipation(index),
                ],
                constitution
                    .contact_stiffness_signature(index)
                    .map(|signs| (index, signs)),
                lattice.as_ref().map(|lattice| (lattice, key, start)),
            )
        })?;
        let resonators = indexed(field.rings().len(), |index| {
            constitution
                .ring_resonator(index)
                .map(|material| {
                    ResonatorOperands::at_cut(
                        index,
                        material,
                        field.ring(index).admittance(),
                        field.step(),
                        lattice.as_ref(),
                    )
                })
                .transpose()
        })?;
        let surfaces: Vec<Option<Rat>> = (0..field.contacts().len())
            .map(|contact| constitution.contact_surface_storage(contact).cloned())
            .collect();
        let incident: Vec<Vec<usize>> = (0..field.rings().len())
            .map(|ring| field.incident(ring).to_vec())
            .collect();
        let chart_lattice = lattice.as_ref().map(WordLattice::chart);
        let mut weights = Vec::with_capacity(rings.len());
        let mut exact_weights = Vec::with_capacity(rings.len());
        let mut junction_certificates = Vec::with_capacity(rings.len());
        for (ring, operands) in rings.iter().enumerate() {
            let conductances: Vec<&Rat> = incident[ring]
                .iter()
                .map(|&a| contacts[a].conductance())
                .collect();
            let (executed, exact, certificate) =
                junction_weights(operands.admittance(), &conductances, chart_lattice.as_ref())?;
            weights.push(executed);
            exact_weights.push(exact);
            junction_certificates.push(certificate);
        }
        crate::hnn::word::work::reached(crate::hnn::word::work::Event::MaterialCut);
        Ok(Self {
            step: field.step().clone(),
            rings,
            contacts,
            resonators,
            surfaces,
            incident,
            weights,
            exact_weights,
            junction_certificates,
            lattice,
        })
    }

    /// `h`.
    pub fn step(&self) -> &Rat {
        &self.step
    }

    pub fn rings(&self) -> &[RingOperands] {
        &self.rings
    }

    pub fn contacts(&self) -> &[ContactOperands] {
        &self.contacts
    }

    /// Each ring's resonator operands, where one is declared.
    pub fn resonators(&self) -> &[Option<ResonatorOperands>] {
        &self.resonators
    }

    /// Each ring's resonator operands, mutable: the wrong solve of the resonator bound's own test.
    #[cfg(test)]
    pub(crate) fn resonators_mut(&mut self) -> &mut [Option<ResonatorOperands>] {
        &mut self.resonators
    }

    /// [definition; agent-inferred, October 10] **A recording's ring on the port's exact solve**
    /// (`hnn::word::recording`): the declared resonator at `ring` re-cut on the exact law, its state
    /// still split at the Word's transients' lattice by the step, as `WavePort::on_lattice` runs it.
    /// Refused where no resonator is declared.
    pub(crate) fn exact_resonator(&mut self, ring: usize) -> Result<&ResonatorOperands, HnnError> {
        let declared = self
            .resonators
            .get(ring)
            .and_then(Option::as_ref)
            .ok_or(HnnError::Unadmitted {
                reason: "a recording drives a source ring's declared resonator",
            })?;
        // Prepared recorded operands already carry this exact, unscheduled solve. Its
        // material and all phase operators are unchanged; keep the same executed matrix
        // instead of calculating its inverse again at the recording's admission.
        if declared.schedule().is_none() && declared.charts().is_empty() {
            return Ok(self.resonators[ring].as_ref().expect("admitted above"));
        }
        let exact = ResonatorOperands::at_cut(
            ring,
            declared.material(),
            declared.admittance(),
            declared.hop(),
            None,
        )?;
        self.resonators[ring] = Some(exact);
        Ok(self.resonators[ring].as_ref().expect("just set"))
    }

    /// Each contact's declared surface-storage density, where its break law is declared.
    pub fn surfaces(&self) -> &[Option<Rat>] {
        &self.surfaces
    }

    /// **The reference change at every port of ring `r`'s junction** (Lean
    /// `HNN/Ring.two_port_reference_balance`; [`crate::hnn::ring::port_scattering`]): the storage
    /// port's first, then each incident contact's, each with `Γ² + T = 1`.
    #[cfg(test)]
    pub(crate) fn port_scatterings(&self, ring: usize) -> Result<Vec<PortScattering>, HnnError> {
        let conductances: Vec<&Rat> = self.incident[ring]
            .iter()
            .map(|&a| self.contacts[a].conductance())
            .collect();
        (0..=conductances.len())
            .map(|port| port_scattering(self.rings[ring].admittance(), &conductances, port))
            .collect()
    }

    /// The contacts meeting a ring.
    pub fn incident(&self, ring: usize) -> &[usize] {
        &self.incident[ring]
    }

    /// The wave slot of contact `a` at ring `r`: `0` at its `from` end, `1` at its `to` end.
    pub fn end_slot(&self, contact: usize, ring: usize) -> usize {
        usize::from(self.contacts[contact].ends.0 != ring)
    }

    /// Ring `r`'s executed junction weights: its storage port's, then its incident contacts' in
    /// order.
    pub fn weights(&self, ring: usize) -> &[Rat] {
        &self.weights[ring]
    }

    /// Ring `r`'s exact participation weights.
    pub fn exact_weights(&self, ring: usize) -> &[Rat] {
        &self.exact_weights[ring]
    }

    /// The certificate `‖ŵ − w‖₁` of ring `r`'s junction weights.
    pub fn junction_certificate(&self, ring: usize) -> &Rat {
        &self.junction_certificates[ring]
    }

    /// The word's declared precisions; `None` under the exact law.
    pub fn lattice(&self) -> Option<&WordLattice> {
        self.lattice.as_ref()
    }

    /// **The executed charts with no transient split**: every solve the executed chart's exact
    /// values and every junction weight the executed one, the word unsplit. The executed word's
    /// linear map, on which its return pairs exactly (Lean `HNN/LatticeWord.executed_adjoint_unique`,
    /// the law's own tests). The charted source-return certificate consumes this representation
    /// when its unsplit response coordinates outgrow the hardware input carrier; the same
    /// chart values, weights and certificates remain, not the exact inverse of the operator.
    pub(crate) fn unsplit(mut self) -> Result<Self, HnnError> {
        let exact = |solve: &Solve| -> Result<Solve, HnnError> { Solve::exact(&solve.matrix()?) };
        for ring in &mut self.rings {
            ring.solve = exact(&ring.solve)?;
        }
        for contact in &mut self.contacts {
            contact.solve = exact(&contact.solve)?;
        }
        for resonator in &mut self.resonators {
            if let Some(operands) = resonator.take() {
                *resonator = Some(operands.unsplit()?);
            }
        }
        self.lattice = None;
        Ok(self)
    }

    /// Every chart's reading, the rings' then the contacts'.
    pub fn charts(&self) -> Vec<ChartReading> {
        self.rings
            .iter()
            .filter_map(|ring| ring.chart.clone())
            .chain(
                self.contacts
                    .iter()
                    .filter_map(|contact| contact.chart.clone()),
            )
            .collect()
    }
}

// -------------------------------------------------------------------------------------------
// the junction Swing

/// [definition] **What the junction Swing returns**: the anchor `v_r` (the `G`-weighted mean of
/// the arrivals, the ring's own storage port included), the storage wave `b = 2v − s`, the
/// contrast `c = v − s`, and one outgoing wave `o = 2v − a` per arrival.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Junction {
    pub anchor: Vec<Rat>,
    pub storage_wave: Vec<Rat>,
    pub contrast: Vec<Rat>,
    pub outgoing: Vec<Vec<Rat>>,
}

/// **The participation anchor** `v = ŵ_s s + Σ_a ŵ_a a_a` at declared weights (the storage port's
/// first).
pub fn participation(
    weights: &[Rat],
    storage: &[Rat],
    arrivals: &[&[Rat]],
) -> Result<Vec<Rat>, HnnError> {
    let width = storage.len();
    if weights.len() != arrivals.len() + 1 {
        return Err(HnnError::Shape {
            what: "junction weights (the storage port and each arrival)",
            expected: arrivals.len() + 1,
            found: weights.len(),
        });
    }
    let mut anchor = scale(&weights[0], storage);
    for (weight, wave) in weights[1..].iter().zip(arrivals) {
        if wave.len() != width {
            return Err(HnnError::Shape {
                what: "arriving wave",
                expected: width,
                found: wave.len(),
            });
        }
        anchor = add(&anchor, &scale(weight, wave));
    }
    Ok(anchor)
}

/// [proved-derived; formal-checked] **A conductance's covector at the executed node potential**
/// `⟨ā, a_p − v̂⟩/S`, `S = Y_r + Σ_a G_a` (Lean `HNN/Word.{anchor_hasDerivAt,
/// executed_conductance_return, executed_conductance_return_bound, executed_potential_deviation}`):
/// the potential drop `a_p − v̂` across the contact paired with the adjoint node potential `ā/S`.
/// At the smooth node potential `v*` it is the exact derivative `∂⟨ā, v*⟩/∂G_p`; the word carries
/// `v̂`, read from rounded weights split on the transients' lattice, which moves with a conductance
/// only by jumps, so the return reads the smooth derivative at `v̂`. For a finite change `ΔG` the
/// executed potential's pairing moves by
/// `⟨ā, v̂′ − v̂⟩ = Σ_p ΔG_p ⟨ā, a_p − v̂⟩/S + ⟨ā, e′ − e⟩ + (Σ ΔG/S)⟨ā, v̂ − v*′⟩`,
/// `e = v̂ − v*`, each deviation within the bound the forward junction reports
/// (`‖ŵ − w‖₁ max_k ‖x_k‖∞` plus the split; `hnn::word`'s junction residual).
pub fn conductance_covector(covector: &[Rat], wave: &[Rat], potential: &[Rat], total: &Rat) -> Rat {
    dot(covector, &sub(wave, potential)) / total
}

/// [definition; agent-inferred, October 12; the ring columns record §5m] **A conductance's covector at
/// its contact's transit**, the transpose of the exchange `w′ = (G/h)ζ − w`, `u′ = u + (G/2)ζ`,
/// `a′ = α ∓ ζ/h` in `G` at the executed midpoint `ω`, through the solved `r̄` and the exchange covector
/// `ā_to − ā_from` on the channel: `(2h/G²)⟨r̄, ω⟩ − (2/G²)⟨ā_to − ā_from, ω⟩`. The reverse sweep's and
/// the adjoint-only sweep's one term; the junctions add theirs ([`conductance_covector`]).
pub fn transit_conductance_covector(
    conductance: &Rat,
    step: &Rat,
    solved: &[Rat],
    exchange: &[Rat],
    midpoint: &[Rat],
) -> Rat {
    let square = conductance * conductance;
    integer(2) * step / &square * dot(solved, midpoint) - integer(2) / &square * dot(exchange, midpoint)
}

/// **The junction's scattering about an anchor**: each wave leaves as the owner's half-turn about it
/// ([`crate::geometry::swing::half_turn`] on `ℚ^(2d_r)`, Lean `Geometry/AffineSwing.swing`).
pub fn scattering_about(anchor: Vec<Rat>, storage: &[Rat], arrivals: &[&[Rat]]) -> Junction {
    Junction {
        storage_wave: half_turn(&anchor, &storage.to_vec()),
        contrast: sub(&anchor, storage),
        outgoing: arrivals
            .iter()
            .map(|wave| half_turn(&anchor, &wave.to_vec()))
            .collect(),
        anchor,
    }
}

/// **The junction's scattering** about the participation anchor (Lean
/// `HNN/Propagation.{anchor_is_participation, junctionScattering_involutive, junctionScattering_isometry}`):
/// the reflection `2P_D − I` onto the common-potential subspace, `W = diag(Y_r, G_a)`, under the
/// exact law. It divides by its own positive admittance sum only.
#[cfg(test)]
pub(crate) fn junction_scattering(
    admittance: &Rat,
    storage: &[Rat],
    arrivals: &[(&Rat, &[Rat])],
) -> Result<Junction, HnnError> {
    let conductances: Vec<&Rat> = arrivals.iter().map(|(g, _)| *g).collect();
    let (weights, _, _) = junction_weights(admittance, &conductances, None)?;
    let waves: Vec<&[Rat]> = arrivals.iter().map(|(_, wave)| *wave).collect();
    let anchor = participation(&weights, storage, &waves)?;
    Ok(scattering_about(anchor, storage, &waves))
}

// -------------------------------------------------------------------------------------------
// the ring element

/// [definition] **One element step**: the next storage's image `s′ = X̂(2b + W_c c) − b` (before the
/// word splits it), the midpoint `x̄ = ½(b + s′)`, the two unscaled balance terms `⟨x̄, W_s x̄⟩ ≤ 0`
/// and `⟨x̄, W_c c⟩` (no sign), and on a chart the unscaled chart term `⟨x̄, e⟩` of the equation
/// residual `e = (I − ½K)s′ − (I + ½K)b − W_c c = −R(2b + W_c c)` with its certified bound
/// `‖x̄‖₁ δ ‖2b + W_c c‖∞` (both zero under the exact law).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ElementStep {
    pub next: Vec<Rat>,
    pub midpoint: Vec<Rat>,
    pub resist: Rat,
    pub drive: Rat,
    pub defect: Rat,
    pub bound: Rat,
}

fn l1(vector: &[Rat]) -> Rat {
    vector.iter().map(|x| x.abs()).sum()
}

fn sup(vector: &[Rat]) -> Rat {
    vector
        .iter()
        .map(|x| x.abs())
        .max()
        .unwrap_or_else(Rat::zero)
}

struct ElementImage {
    next: Vec<Rat>,
    driven: Option<Vec<Rat>>,
    operand: Vec<Rat>,
}

/// **The ring element's Cayley step with the contrast port inside the midpoint**:
/// `(I − ½K)s′ = (I + ½K)b + W_c c`, solved as `s′ = (I − ½K)⁻¹(2b + W_c c) − b` through the
/// executed solve, so `½|s′|² − ½|b|² = ⟨x̄, W_s x̄⟩ + ⟨x̄, W_c c⟩ + ⟨x̄, e⟩` exactly (Lean
/// `HNN/Word.reaction_stage_balance` over `Holon/Cayley.drive_balance`, with `e = 0` for the exact
/// law); with `W_s = W_c = 0` the exact law is an isometry (`reaction_stage_isometry`) and a chart
/// moves the energy by at most its certificate's bound (`HNN/LatticeWord.cayley_chart_energy`).
/// The shared executed linear image and its borrowed balance operands. Computing an image
/// does not compute a quadratic reading of the image: the physical receipt below does that
/// when consumed. Material directions use this same image, not a second state law.
fn element_image_parts(
    ring: &RingOperands,
    wave: &[Rat],
    contrast: &[Rat],
) -> Result<ElementImage, HnnError> {
    if wave.len() != ring.width() || contrast.len() != ring.width() {
        return Err(HnnError::Shape {
            what: "element waves",
            expected: ring.width(),
            found: wave.len().min(contrast.len()),
        });
    }
    let driven = ring.contrast_rows.as_ref().map(|port| port.apply(contrast));
    let operand = match &driven {
        Some(drive) => add(&scale(&integer(2), wave), drive),
        None => scale(&integer(2), wave),
    };
    let next = sub(&ring.solve.apply(&operand)?, wave);
    Ok(ElementImage { next, driven, operand })
}

/// `s′ = X̂(2b + W_c c) − b` through the actual executed solve, with the same shape
/// admission as [`element_step`]. A tangent or coordinate-box reader consumes only this
/// image; the ordinary physical Word still consumes the full balance below.
pub(crate) fn element_image(
    ring: &RingOperands,
    wave: &[Rat],
    contrast: &[Rat],
) -> Result<Vec<Rat>, HnnError> {
    Ok(element_image_parts(ring, wave, contrast)?.next)
}

/// The shared executed element image with its midpoint power, chart defect and bound.
/// `½|s′|² − ½|b|² = resist + drive + defect` remains the physical Word's receipt.
pub fn element_step(
    ring: &RingOperands,
    wave: &[Rat],
    contrast: &[Rat],
) -> Result<ElementStep, HnnError> {
    let ElementImage { next, driven, operand } = element_image_parts(ring, wave, contrast)?;
    let midpoint = scale(&rat(1, 2), &add(wave, &next));
    let resist = quadratic(&ring.passive_rows, &midpoint);
    let drive = match &driven {
        Some(drive) => dot(&midpoint, drive),
        None => Rat::zero(),
    };
    let (defect, bound) = match &ring.chart {
        Some(chart) => {
            // e = s′ − b − K x̄ − W_c c.
            let mut residual = sub(&sub(&next, wave), &ring.element_rows.apply(&midpoint));
            if let Some(drive) = &driven {
                residual = sub(&residual, drive);
            }
            (
                dot(&midpoint, &residual),
                l1(&midpoint) * &chart.certificate * sup(&operand),
            )
        }
        None => (Rat::zero(), Rat::zero()),
    };
    Ok(ElementStep {
        next,
        midpoint,
        resist,
        drive,
        defect,
        bound,
    })
}

/// [definition; agent-inferred, October 12; the ring columns record §1] **The element step's first
/// variation in its material**, at the tick's executed midpoint `x̄` and contrast `c` with zero state
/// variation. Differentiating `(I − ½K)s′ = (I + ½K)b + W_c c` at fixed `b` and `c` gives
/// `(I − ½K)δs′ = ½δK(b + s′) + δW_c c = δK x̄ + δW_c c`, so `δs′ = X̂(δK x̄ + δW_c c)` through the
/// executed solve `X̂` of [`element_step`], which also owns the homogeneous part
/// (`δs′ = X̂(2δb + W_c δc) − δb`): no inverse is rebuilt. `forcing = δK x̄ + δW_c c` is the
/// material direction's forcing, formed by its owner from the raw factors (the passive factor, the
/// contrast port and the slices: `ElementForcing` in the HNN's variation). Paired with a covector
/// `s̄` on the output it is `⟨X̂ᵀs̄, δK x̄ + δW_c c⟩`, the term `u x̄ᵀ` (and `u cᵀ`) that the reverse
/// reading's element tick sums (`ElementTick`, `u = X̂ᵀ s̄`), so the two agree exactly through the
/// same executed solve (Lean `HNN/Word.reaction_stage_material_adjoint`). On a chart the executed `X̂` is not `(I − ½K)⁻¹`, and this is the variation
/// of the exact law read through the executed solve, as the reverse reading declares; the chart's
/// equation residual stays the step's own explicit term ([`ElementStep::defect`]).
pub fn element_variation(ring: &RingOperands, forcing: &[Rat]) -> Result<Vec<Rat>, HnnError> {
    if forcing.len() != ring.width() {
        return Err(HnnError::Shape {
            what: "the element's material forcing",
            expected: ring.width(),
            found: forcing.len(),
        });
    }
    ring.solve.apply(forcing)
}

// -------------------------------------------------------------------------------------------
// the contact transit

/// [definition] **One transit**: the waves arriving back at the two ends, the next contact state
/// (each an image before the word splits it), the midpoint rate `ω = (G/2h)ζ`, the dissipation
/// `h ω*D ω`, and the channel waves in and out.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Transit {
    pub arrive_from: Vec<Rat>,
    pub arrive_to: Vec<Rat>,
    pub displacement: Vec<Rat>,
    pub rate: Vec<Rat>,
    pub midpoint: Vec<Rat>,
    pub dissipation: Rat,
    pub channel_in: (Vec<Rat>, Vec<Rat>),
    pub channel_out: (Vec<Rat>, Vec<Rat>),
}

/// The same executed transit's image, before any physical quadratic reading. This is
/// consumed by the conditional material tick and by the balanced transit wrappers.
pub(crate) struct TransitImage {
    pub(crate) arrive_from: Vec<Rat>,
    pub(crate) arrive_to: Vec<Rat>,
    pub(crate) displacement: Vec<Rat>,
    pub(crate) rate: Vec<Rat>,
    pub(crate) midpoint: Vec<Rat>,
    channel_in: (Vec<Rat>, Vec<Rat>),
    channel_out: (Vec<Rat>, Vec<Rat>),
}

impl TransitImage {
    fn balanced(self, contact: &ContactOperands, step: &Rat) -> Transit {
        let dissipation = step * quadratic(&contact.dissipation_rows, &self.midpoint);
        Transit {
            arrive_from: self.arrive_from, arrive_to: self.arrive_to,
            displacement: self.displacement, rate: self.rate, midpoint: self.midpoint,
            dissipation, channel_in: self.channel_in, channel_out: self.channel_out,
        }
    }
}

/// The channel's waves `α_g = ι_gᵀ o_(g→a)`, `α_h = ι_hᵀ o_(h→a)`.
fn channel_waves(
    contact: &ContactOperands,
    outgoing_from: &[Rat],
    outgoing_to: &[Rat],
) -> (Vec<Rat>, Vec<Rat>) {
    let (select_from, select_to) = &contact.selection;
    (
        select_from
            .iter()
            .map(|i| outgoing_from[*i].clone())
            .collect(),
        select_to.iter().map(|i| outgoing_to[*i].clone()).collect(),
    )
}

/// **The transit's solve** from its two ends' outgoing waves and its state: the right side
/// `h(α_g − α_h) + 2C w − h K u` and the executed solve's image `ζ = m̂⁻¹(…)` before the word splits
/// it.
pub fn transit_solve(
    contact: &ContactOperands,
    step: &Rat,
    outgoing_from: &[Rat],
    outgoing_to: &[Rat],
    displacement: &[Rat],
    rate: &[Rat],
) -> Result<(Vec<Rat>, Vec<Rat>), HnnError> {
    let right = transit_right(contact,step,outgoing_from,outgoing_to,displacement,rate);
    let image = contact.solve.apply(&right)?;
    Ok((right, image))
}

fn transit_right(
    contact: &ContactOperands,
    step: &Rat,
    outgoing_from: &[Rat],
    outgoing_to: &[Rat],
    displacement: &[Rat],
    rate: &[Rat],
) -> Vec<Rat> {
    let (alpha_from, alpha_to) = channel_waves(contact, outgoing_from, outgoing_to);
    channel_right(contact, step, &alpha_from, &alpha_to, displacement, rate)
}

/// The transit's right side on its channel, `h(α_g − α_h) + 2C w − h K u`.
fn channel_right(
    contact: &ContactOperands,
    step: &Rat,
    alpha_from: &[Rat],
    alpha_to: &[Rat],
    displacement: &[Rat],
    rate: &[Rat],
) -> Vec<Rat> {
    let h = step;
    let mut right = scale(h, &sub(alpha_from, alpha_to));
    let (stored, stiffened) = contact.forms_applied(displacement, rate);
    if contact.storage_rows.is_some() {
        right = add(&right, &scale(&integer(2), &stored));
    }
    if contact.stiffness_rows.is_some() {
        right = sub(&right, &scale(h, &stiffened));
    }
    right
}

/// **The transit's update at a solved `ζ`**: `ω = (G/2h)ζ`, `w′ = 2ω − w`, `u′ = u + hω`, and the
/// channel's outgoing waves `α_g − ζ/h`, `α_h + ζ/h`; off the channel each wave reflects straight
/// back to its own ring (Lean `HNN/Propagation.{partialIsometry_transit, transit_balance}`):
/// `E_a′ − E_a + h ω*D ω = (hG_a/4)(|α|² − |α_out|²) + ⟨ω, M_a ω − right⟩`.
pub fn transit_update(
    contact: &ContactOperands,
    step: &Rat,
    solved: &[Rat],
    outgoing_from: &[Rat],
    outgoing_to: &[Rat],
    displacement: &[Rat],
    rate: &[Rat],
) -> Transit {
    transit_update_image(contact, step, solved, outgoing_from, outgoing_to, displacement, rate)
        .balanced(contact, step)
}

fn transit_update_image(
    contact: &ContactOperands,
    step: &Rat,
    solved: &[Rat],
    outgoing_from: &[Rat],
    outgoing_to: &[Rat],
    displacement: &[Rat],
    rate: &[Rat],
) -> TransitImage {
    let (alpha_from, alpha_to) = channel_waves(contact, outgoing_from, outgoing_to);
    let (select_from, select_to) = &contact.selection;
    let mut passed = channel_update_image(
        contact,
        step,
        solved,
        alpha_from,
        alpha_to,
        displacement,
        rate,
    );
    let mut arrive_from = outgoing_from.to_vec();
    for (index, coordinate) in select_from.iter().enumerate() {
        arrive_from[*coordinate] = passed.channel_out.0[index].clone();
    }
    let mut arrive_to = outgoing_to.to_vec();
    for (index, coordinate) in select_to.iter().enumerate() {
        arrive_to[*coordinate] = passed.channel_out.1[index].clone();
    }
    passed.arrive_from = arrive_from;
    passed.arrive_to = arrive_to;
    passed
}

/// [definition; agent-inferred, October 11] **The transit on its own channel**: the update at a
/// solved `ζ` from the channel waves `(α_g, α_h)`, the waves arriving back being the channel's own
/// outgoing ones (the identity selection). The junction's selections `ι` embed it in the rings'
/// waves ([`transit_update`]); the contact's law ([`ContactTransitLaw`]) is this two-port.
fn channel_update(
    contact: &ContactOperands,
    step: &Rat,
    solved: &[Rat],
    alpha_from: Vec<Rat>,
    alpha_to: Vec<Rat>,
    displacement: &[Rat],
    rate: &[Rat],
) -> Transit {
    channel_update_image(contact, step, solved, alpha_from, alpha_to, displacement, rate)
        .balanced(contact, step)
}

fn channel_update_image(
    contact: &ContactOperands,
    step: &Rat,
    solved: &[Rat],
    alpha_from: Vec<Rat>,
    alpha_to: Vec<Rat>,
    displacement: &[Rat],
    rate: &[Rat],
) -> TransitImage {
    let h = step;
    let midpoint = scale(&(&contact.conductance / (integer(2) * h)), solved);
    let next_rate = sub(&scale(&integer(2), &midpoint), rate);
    let next_displacement = add(displacement, &scale(h, &midpoint));
    let exchange = scale(&h.recip(), solved);
    let out_from = sub(&alpha_from, &exchange);
    let out_to = add(&alpha_to, &exchange);
    TransitImage {
        arrive_from: out_from.clone(),
        arrive_to: out_to.clone(),
        displacement: next_displacement,
        rate: next_rate,
        midpoint,
        channel_in: (alpha_from, alpha_to),
        channel_out: (out_from, out_to),
    }
}

/// Exact first variation of the existing transit at fixed port conductance. The forms are
/// first variations, not finite form differences; the primal midpoint and state belong to the
/// producing tick. This promotes the contact equation of the independent tangent control.
/// `M dω = h(dα_g-dα_h)+2C dw-hK du+2dC(w-ω)-h dD ω-h dK(u+hω/2)`.
/// The same executed solve/update owns the homogeneous and forced parts. No inverse is rebuilt.
/// Its consumers read the material-direction image, not that direction's unconsumed dissipation.
#[allow(clippy::too_many_arguments)]
pub(crate) fn transit_variation(
    contact: &ContactOperands,
    step: &Rat,
    outgoing_from: &[Rat],
    outgoing_to: &[Rat],
    displacement: &[Rat],
    rate: &[Rat],
    primal_displacement: &[Rat],
    primal_rate: &[Rat],
    primal_midpoint: &[Rat],
    forms: &[ExactRatMatrix; 3],
) -> Result<TransitImage, HnnError> {
    let mut right = transit_right(contact, step, outgoing_from, outgoing_to,
        displacement, rate);
    let [dc, dk, dd] = forms;
    right = add(&right, &scale(&integer(2), &dc.apply(&sub(primal_rate, primal_midpoint))?));
    right = sub(&right, &scale(step, &dd.apply(primal_midpoint)?));
    right = sub(&right, &scale(step, &dk.apply(&add(primal_displacement,
        &scale(&(step / integer(2)), primal_midpoint)))?));
    let solved = contact.solve.apply(&right)?;
    Ok(transit_update_image(contact, step, &solved, outgoing_from, outgoing_to, displacement, rate))
}

/// [definition; agent-inferred, October 12; the ring columns record §5g] **The covectors a transit
/// returns**: on the two ends' outgoing waves, on its state `(u, w)`, and on its solve's right side
/// (`r̄ = m̂⁻ᵀ ζ̄`, the covector one return carries at the transit's right-hand side).
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct TransitAdjoint {
    pub(crate) outgoing_from: Vec<Rat>,
    pub(crate) outgoing_to: Vec<Rat>,
    pub(crate) displacement: Vec<Rat>,
    pub(crate) rate: Vec<Rat>,
    pub(crate) right: Vec<Rat>,
}

/// [definition; agent-inferred, October 12; the ring columns record §5g] **The transit's transpose**,
/// with no split: the transpose of [`transit_solve`] then [`transit_update`] on the executed solve, from
/// the covectors on its outputs, the waves arriving back at the two ends (`ā_g`, `ā_h`) and the next
/// state (`ū′`, `w̄′`). With `ω̄ = hū′ + 2w̄′`:
/// - off the channel, the arriving covector passes straight to the outgoing wave;
/// - `ζ̄ = (G/2h)ω̄ − ā_g[ι]/h + ā_h[ι]/h` and `r̄ = m̂⁻ᵀζ̄`;
/// - `ᾱ_g = ā_g[ι] + h r̄`, `ᾱ_h = ā_h[ι] − h r̄`, `ū = ū′ − hKᵀr̄`, `w̄ = −w̄′ + 2Cᵀr̄`.
pub(crate) fn transit_transpose(
    contact: &ContactOperands,
    step: &Rat,
    arrive_from: &[Rat],
    arrive_to: &[Rat],
    displacement_next: &[Rat],
    rate_next: &[Rat],
) -> Result<TransitAdjoint, HnnError> {
    let h = step;
    let (select_from, select_to) = &contact.selection;
    let out_from: Vec<Rat> = select_from.iter().map(|i| arrive_from[*i].clone()).collect();
    let out_to: Vec<Rat> = select_to.iter().map(|i| arrive_to[*i].clone()).collect();
    let mut outgoing_from = arrive_from.to_vec();
    for i in select_from {
        outgoing_from[*i] = Rat::zero();
    }
    let mut outgoing_to = arrive_to.to_vec();
    for i in select_to {
        outgoing_to[*i] = Rat::zero();
    }
    let omega = add(&scale(h, displacement_next), &scale(&integer(2), rate_next));
    let zeta = add(
        &scale(&(&contact.conductance / (integer(2) * h)), &omega),
        &scale(&h.recip(), &sub(&out_to, &out_from)),
    );
    let right = contact.solve.apply_transpose(&zeta)?;
    let alpha_from = add(&out_from, &scale(h, &right));
    let alpha_to = sub(&out_to, &scale(h, &right));
    let (storage, stiffness, _) = contact.forms();
    let mut displacement = displacement_next.to_vec();
    let mut rate: Vec<Rat> = rate_next.iter().map(|x| -x.clone()).collect();
    if contact.storage_rows.is_some() {
        rate = add(&rate, &scale(&integer(2), &storage.transpose()?.apply(&right)?));
    }
    if contact.stiffness_rows.is_some() {
        displacement = sub(&displacement, &scale(h, &stiffness.transpose()?.apply(&right)?));
    }
    for (index, i) in select_from.iter().enumerate() {
        outgoing_from[*i] += &alpha_from[index];
    }
    for (index, i) in select_to.iter().enumerate() {
        outgoing_to[*i] += &alpha_to[index];
    }
    Ok(TransitAdjoint {
        outgoing_from,
        outgoing_to,
        displacement,
        rate,
        right,
    })
}

/// **The transit's chart term** `⟨ω, m ζ − right⟩` at the solved `ζ` the word carried (the chart's
/// residual `−R·right` and the split's `m(ζ − ζ̂)`), with its certified bound
/// `‖ω‖₁(δ‖right‖∞ + ‖m‖∞ u)`, `u` the unit of the split; both zero under the exact law.
pub fn transit_defect(
    contact: &ContactOperands,
    solved: &[Rat],
    midpoint: &[Rat],
    right: &[Rat],
    unit: &Rat,
) -> (Rat, Rat) {
    match &contact.chart {
        Some(chart) => {
            let residual = sub(&contact.operator_rows.apply(solved), right);
            (
                dot(midpoint, &residual),
                l1(midpoint) * (&chart.certificate * sup(right) + &contact.operator_norm * unit),
            )
        }
        None => (Rat::zero(), Rat::zero()),
    }
}

/// **The contact's midpoint two-port** under one solve and no split (Lean
/// `HNN/Propagation.{partialIsometry_transit, transit_balance}`): [`transit_solve`], then
/// [`transit_update`] at the solve's image. Under the exact law it is the law's transit; on a chart
/// it is the executed map before the word's splits.
pub fn transit(
    contact: &ContactOperands,
    step: &Rat,
    outgoing_from: &[Rat],
    outgoing_to: &[Rat],
    displacement: &[Rat],
    rate: &[Rat],
) -> Result<Transit, HnnError> {
    Ok(transit_image(contact, step, outgoing_from, outgoing_to, displacement, rate)?
        .balanced(contact, step))
}

/// The same native solve/update as [`transit`], without an unconsumed quadratic receipt.
/// The caller's producing shapes, selections, conductance and hop remain unchanged.
pub(crate) fn transit_image(
    contact: &ContactOperands,
    step: &Rat,
    outgoing_from: &[Rat],
    outgoing_to: &[Rat],
    displacement: &[Rat],
    rate: &[Rat],
) -> Result<TransitImage, HnnError> {
    let (_, solved) = transit_solve(
        contact,
        step,
        outgoing_from,
        outgoing_to,
        displacement,
        rate,
    )?;
    Ok(transit_update_image(
        contact,
        step,
        &solved,
        outgoing_from,
        outgoing_to,
        displacement,
        rate,
    ))
}

// -------------------------------------------------------------------------------------------
// the global power

/// **The global power** `P = (h/4)[Σ_r Y_r|s_r|² + Σ_(r,a) G_a|a_(r←a)|²] + Σ_a E_a` of a change:
/// the storage waves per ring, the arriving waves per contact (`[at from, at to]`) and the contact
/// states `[u, w]`.
pub fn global_power(
    operands: &Operands,
    storage: &[Vec<Rat>],
    arrivals: &[[Vec<Rat>; 2]],
    states: &[[Vec<Rat>; 2]],
) -> Result<Rat, HnnError> {
    // Each ring's and each contact's term reads only its own waves and state: they are formed
    // together and summed afterwards in ring, then contact, order.
    let rings = operands.rings.len().min(storage.len());
    let contacts = operands
        .contacts
        .len()
        .min(arrivals.len())
        .min(states.len());
    let ring_terms = indexed(rings, |r| {
        Ok::<_, HnnError>(&operands.rings[r].admittance * dot(&storage[r], &storage[r]))
    })?;
    let contact_terms = indexed(contacts, |a| {
        let (contact, pair, state) = (&operands.contacts[a], &arrivals[a], &states[a]);
        Ok::<_, HnnError>((
            &contact.conductance * (dot(&pair[0], &pair[0]) + dot(&pair[1], &pair[1])),
            contact.energy(&state[0], &state[1])?,
        ))
    })?;
    let mut waves = Rat::zero();
    for term in ring_terms {
        waves += term;
    }
    let mut stored = Rat::zero();
    for (wave, energy) in contact_terms {
        waves += wave;
        stored += energy;
    }
    Ok(&operands.step / integer(4) * waves + stored)
}

/// [definition] **One tick's balance** (Lean `HNN/Word.word_tick_balance`): the power before and
/// after, the contacts' dissipation `h Σ ω*D ω ≥ 0`, the element's passive term
/// `(h/2) Σ Y_r ⟨x̄, W_s x̄⟩ ≤ 0`, the contrast ports' power `Π_c` (no sign), and the executed
/// word's residual (module header: the executed anchors, charts and splits, each term an exact
/// identity) with its bound from the certificates and the transients' cells. Under the exact law
/// the residual and its bound are zero.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TickBalance {
    pub before: Rat,
    pub after: Rat,
    pub dissipation: Rat,
    pub resist: Rat,
    pub contrast: Rat,
    /// The signed power the loaded resonator returns to the ring storage port (negative when it
    /// receives positive port work).
    pub loaded_port: Rat,
    /// The loaded return's lattice split contribution to the field power balance.
    pub loaded_split: Rat,
    /// Work supplied by a matched exterior wave return; not a solve or chart residual.
    pub boundary: Rat,
    pub residual: Rat,
    pub bound: Rat,
}

impl TickBalance {
    /// `P(t+1) = P(t) − dissipation + resist + Π_c + residual + loaded_port + loaded_split`,
    /// exactly. The certified bound covers the execution defects plus the loaded split.
    pub fn closes(&self) -> bool {
        self.after
            == &self.before - &self.dissipation
                + &self.resist
                + &self.contrast
                + &self.residual
                + &self.loaded_port
                + &self.loaded_split
                + &self.boundary
            && (&self.residual + &self.loaded_split).abs() <= self.bound
    }
}

// -------------------------------------------------------------------------------------------
// the exact chart of a fixed operand

/// [definition; agent-inferred] **A fixed operand as integer rows over one denominator per row**:
/// the same exact map, applied with one normalization per output entry rather than one per term.
/// A word's operands are fixed at the cut, so each is charted once and applied every tick.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Rows {
    numerators: Vec<Vec<BigInt>>,
    denominators: Vec<BigInt>,
}

impl Rows {
    pub(crate) fn of(matrix: &ExactRatMatrix) -> Self {
        let (numerators, denominators) = (0..matrix.rows())
            .map(|row| integral(matrix.row(row).expect("in range")))
            .unzip();
        Self {
            numerators,
            denominators,
        }
    }

    /// `M v`, exactly.
    pub(crate) fn apply(&self, vector: &[Rat]) -> Vec<Rat> {
        let (values, denominator) = integral(vector);
        // Each row reads only itself and the shared vector: the rows run together.
        let rows = self.numerators.len().min(self.denominators.len());
        entries(rows, |row| {
            Rat::new(
                integer_dot(&self.numerators[row], &values),
                &self.denominators[row] * &denominator,
            )
        })
    }

    /// The rows as an exact matrix.
    fn matrix(&self) -> Result<ExactRatMatrix, HnnError> {
        let columns = self.numerators.first().map_or(0, Vec::len);
        Ok(ExactRatMatrix::shaped(
            self.numerators.len(),
            columns,
            self.numerators
                .iter()
                .zip(&self.denominators)
                .map(|(row, d)| row.iter().map(|n| Rat::new(n.clone(), d.clone())).collect())
                .collect(),
        )?)
    }
}

/// `⟨v, M v⟩`, or zero for an absent (zero) form.
fn quadratic(form: &Option<Rows>, vector: &[Rat]) -> Rat {
    match form {
        Some(rows) => dot(vector, &rows.apply(vector)),
        None => Rat::zero(),
    }
}

fn is_zero_matrix(matrix: &ExactRatMatrix) -> bool {
    matrix.entries().iter().all(Zero::is_zero)
}

/// `F Fᵀ`, entry by entry over each row's common denominator. Public for a realization that forms
/// the contact's squared forms off the host.
pub fn gram(factor: &ExactRatMatrix) -> Result<ExactRatMatrix, HnnError> {
    let rows = Rows::of(factor);
    let n = factor.rows();
    // Each row of the upper triangle reads only the shared factor: the rows run together.
    let upper = entries(n, |i| {
        (i..n)
            .map(|j| {
                Rat::new(
                    integer_dot(&rows.numerators[i], &rows.numerators[j]),
                    &rows.denominators[i] * &rows.denominators[j],
                )
            })
            .collect::<Vec<Rat>>()
    });
    let mut values = vec![vec![Rat::zero(); n]; n];
    for (i, row) in upper.into_iter().enumerate() {
        for (offset, value) in row.into_iter().enumerate() {
            let j = i + offset;
            values[j][i] = value.clone();
            values[i][j] = value;
        }
    }
    Ok(ExactRatMatrix::shaped(n, n, values)?)
}

#[cfg(test)]
mod prepared_tests {
    use super::*;
    use crate::hnn::constitution::{CAMPAIGN_ONE_BUDGET, Constitution};
    use crate::hnn::field::ConstitutionRead;
    use crate::hnn::ratio::{Faces, HolonRatio, target_phases};
    use crate::hnn::receiving::ReceivingPhases;
    use crate::hnn::ring::ResonatorMaterial;
    use crate::hnn::tests::support::{contact, encoded, small_field};
    use crate::hnn::wave::MatchedWave;
    use crate::hnn::word::{ReceptionCarry, RecordingCarry, Word};

    fn recorded_material(field: &Field) -> Constitution {
        let n = field.ring(0).width();
        let identity = ExactRatMatrix::identity(n).unwrap();
        let resonator = ResonatorMaterial::new(
            identity.clone(),
            identity.scaled(&rat(3, 2)),
            ExactRatMatrix::zero(n, n).unwrap(),
            None,
        ).unwrap();
        let width = field.ring(1).width();
        let map = ExactRatMatrix::shaped(2 * field.alphabet(), width,
            (0..2 * field.alphabet()).map(|i| (0..width)
                .map(|j| if i == j { integer(1) } else { integer(0) }).collect()).collect()
        ).unwrap();
        Constitution::initial(field, CAMPAIGN_ONE_BUDGET).unwrap()
            .with_ring_resonator(field, 0, resonator).unwrap()
            .with_ports(1, None, None, Some(map)).unwrap()
    }

    fn opened<'f>(
        field: &'f Field,
        operands: Operands,
        declaration: PreparedRecording,
        previous: Option<&(ReceptionCarry, RecordingCarry)>,
    ) -> Word<'f> {
        let imposed = field.rings().iter().map(|r| vec![Rat::zero(); r.width()]).collect::<Vec<_>>();
        if let Some((carry, recording)) = previous {
            let conductances = operands.contacts().iter().map(|c| c.conductance().clone()).collect::<Vec<_>>();
            let forms = operands.contacts().iter().map(|c| c.forms().0).collect::<Vec<_>>();
            let resonators = operands.resonators().iter().map(|r| r.as_ref().map(|r| r.material().forms().0)).collect::<Vec<_>>();
            let change = carry.crossed(&conductances, &forms, &resonators).unwrap();
            Word::continuing_recorded(field, operands, &change, &imposed, recording).unwrap()
        } else {
            let mut word = Word::on_operands(field, operands, imposed).unwrap();
            word.admit_recording(declaration.ring, declaration.coordinate, declaration.lattice).unwrap();
            word
        }
    }

    /// Same logical Words and actual pressure arrivals, including zero-inflow free evolution,
    /// produce equal whole readings, ratios, ended motion and recording remainders. Only the
    /// coefficient-work receipt differs: a hit performs no chart refinement.
    #[test]
    fn prepared_recorded_words_preserve_the_native_motion_ratio_and_remainders() {
        let field = small_field(&[2, 3], vec![contact(0, 1, 2, 0)], 1);
        let material = recorded_material(&field);
        let current = Current::at_rest(&field);
        let phases = ReceivingPhases::declare(&field, &material, &current, &field.receivers()[0]).unwrap();
        let declaration = PreparedRecording { ring: 0, coordinate: 0, lattice: Some(Lattice::new(32)) };
        let wave = MatchedWave::new(integer(2), integer(1),
            (0..16).map(|n| if n % 3 == 0 { integer(0) } else { rat(2 * n - 9, 32) }).collect()
        ).unwrap();
        let mut cache = PreparedOperands::new();
        let (mut cached_charts, mut native_charts) = (Charts::new(), Charts::new());
        let (mut cached_end, mut native_end) = (None, None);
        let mut nonzero_remainder = false;
        for n in 0..wave.len() {
            let (operands, read) = cache.prepare(&field, &material, &current, &mut cached_charts, Some(declaration)).unwrap();
            assert_eq!(read, if n == 0 { PreparationRead::Built } else { PreparationRead::Reused });
            assert_eq!(cache.len(), 1);
            if n > 0 {
                assert!(operands.charts().iter().all(|r| r.start == crate::hnn::chart::ChartStart::Reused && r.steps == 0 && r.lattice_steps == 0));
            }
            let mut native = Operands::at_cut_charted(&field, &material, &current, &mut native_charts).unwrap();
            native.exact_resonator(0).unwrap();
            assert_eq!(cached_charts, native_charts);
            let mut cached = opened(&field, operands, declaration, cached_end.as_ref());
            let mut fresh = opened(&field, native, declaration, native_end.as_ref());
            let cached_anchors = cached.forward_recorded(&phases, &wave, n).unwrap();
            let fresh_anchors = fresh.forward_recorded(&phases, &wave, n).unwrap();
            assert_eq!(cached_anchors, fresh_anchors);
            let faces = |anchors: &[Vec<Rat>]| Faces::of_reads(&anchors.iter()
                .map(|a| phases.read(&field, &material, &current, a).unwrap()).collect::<Vec<_>>(), phases.grain()).unwrap();
            let targets = vec![0; cached_anchors.len()];
            let target = target_phases(&field, current.lift(), phases.ring(), &encoded(&field, &targets)).unwrap();
            assert_eq!(
                HolonRatio::compare(faces(&cached_anchors), &targets, &target).unwrap(),
                HolonRatio::compare(faces(&fresh_anchors), &targets, &target).unwrap(),
            );
            let (mut cached_release, native_release) = (cached.released().unwrap(), fresh.released().unwrap());
            // New/reused coefficient readings explicitly differ; every numerical release agrees.
            cached_release.charts = native_release.charts.clone();
            assert_eq!(cached_release, native_release);
            cached_end = Some((cached.reception_end().unwrap(), cached.recording_carry().unwrap()));
            native_end = Some((fresh.reception_end().unwrap(), fresh.recording_carry().unwrap()));
            assert_eq!(cached_end, native_end);
            nonzero_remainder |= cached_end.as_ref().unwrap().1.remainders().rate.iter().any(|r| !r.is_zero());
        }
        assert!(nonzero_remainder, "recording remainder equality is not vacuous");
        assert!(cached_end.unwrap().1.state().into_iter().flatten().any(|x| !x.is_zero()));
    }

    /// Equal stamps are not coefficient identity. Each actual parameter, lift, field,
    /// recording declaration and solved-chart change evicts before native reconstruction.
    #[test]
    fn prepared_cut_rebuilds_on_actual_dependencies_and_holds_only_one_entry() {
        let field = small_field(&[2, 3], vec![contact(0, 1, 2, 0)], 1);
        let material = recorded_material(&field);
        let current = Current::at_rest(&field);
        let declaration = PreparedRecording { ring: 0, coordinate: 0, lattice: Some(Lattice::new(32)) };
        let mut cache = PreparedOperands::new();
        let mut charts = Charts::new();
        assert!(cache.is_empty());
        assert_eq!(cache.prepare(&field, &material, &current, &mut charts, Some(declaration)).unwrap().1, PreparationRead::Built);
        assert_eq!(cache.prepare(&field, &material, &current, &mut charts, Some(declaration)).unwrap().1, PreparationRead::Reused);
        let changed = material.clone().with_channel(0,
            ConstitutionRead::contact_storage(&material, 0).scaled(&integer(2)),
            ConstitutionRead::contact_stiffness(&material, 0).clone(),
            ConstitutionRead::contact_dissipation(&material, 0).clone(),
        ).unwrap();
        assert_eq!(changed.commit(), material.commit());
        assert_eq!(cache.prepare(&field, &changed, &current, &mut charts, Some(declaration)).unwrap().1, PreparationRead::Built);
        let lifted = Current::at(&field, vec![0.into(), 1.into()]).unwrap();
        assert_eq!(cache.prepare(&field, &changed, &lifted, &mut charts, Some(declaration)).unwrap().1, PreparationRead::Built);
        let chart = charts.get(&ChartKey::Ring(1)).unwrap();
        let replacement = ChartWords::of_matrix(&ExactRatMatrix::identity(chart.rows()).unwrap(), chart.exponent()).unwrap();
        charts.insert(ChartKey::Ring(1), replacement);
        assert_eq!(cache.prepare(&field, &changed, &lifted, &mut charts, Some(declaration)).unwrap().1, PreparationRead::Built);
        let source_changed = changed.clone().with_ports(0, None,
            Some(ConstitutionRead::source_port(&changed, 0).unwrap().scaled(&integer(2))), None).unwrap();
        assert_eq!(cache.prepare(&field, &source_changed, &lifted, &mut charts, Some(declaration)).unwrap().1, PreparationRead::Built);
        let receiving_changed = source_changed.clone().with_ports(1, None, None,
            Some(ConstitutionRead::receiving_map(&source_changed, 1).unwrap().scaled(&integer(2)))).unwrap();
        assert_eq!(cache.prepare(&field, &receiving_changed, &lifted, &mut charts, Some(declaration)).unwrap().1, PreparationRead::Built);
        let transported = receiving_changed.with_transport(0, rat(1, 2)).unwrap();
        assert_eq!(cache.prepare(&field, &transported, &lifted, &mut charts, Some(declaration)).unwrap().1, PreparationRead::Built);
        let other_declaration = PreparedRecording { coordinate: 1, ..declaration };
        assert_eq!(cache.prepare(&field, &transported, &lifted, &mut charts, Some(other_declaration)).unwrap().1, PreparationRead::Built);
        let other_field = small_field(&[2, 3], vec![contact(0, 1, 1, 0)], 1);
        let other_material = recorded_material(&other_field);
        let other_current = Current::at_rest(&other_field);
        assert_eq!(cache.prepare(&other_field, &other_material, &other_current, &mut charts, Some(declaration)).unwrap().1, PreparationRead::Built);
        assert_eq!(cache.len(), 1);
        cache.invalidate();
        assert!(cache.is_empty());
        assert_eq!(cache.prepare(&field, &material, &current, &mut charts, Some(declaration)).unwrap().1, PreparationRead::Built);
        let before = charts.clone();
        let wrong = PreparedRecording { ring: field.rings().len(), ..declaration };
        assert!(cache.prepare(&field, &material, &current, &mut charts, Some(wrong)).is_err());
        assert_eq!(charts, before);
        assert!(cache.is_empty());
    }

    #[test]
    fn charted_free_resonators_rebuild_their_own_receipts() {
        let field = small_field(&[2, 3], vec![contact(0, 1, 2, 0)], 1);
        let material = recorded_material(&field);
        let current = Current::at_rest(&field);
        let mut cache = PreparedOperands::new();
        let mut charts = Charts::new();
        for _ in 0..2 {
            assert_eq!(cache.prepare(&field, &material, &current, &mut charts, None).unwrap().1, PreparationRead::Built);
        }
        assert_eq!(cache.len(), 1);
    }
}
