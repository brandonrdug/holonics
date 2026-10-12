//! **The located transport: each occurrence steps the rings by its located advance** (THE_REBUILD
//! U6, lanes E and B: the helical encoding's missing operation; the
//! [record](../../../../../research/records/2026-10-05_THE_LOCATED_TRANSPORT_EACH_OCCURRENCE_STEPS_THE_RINGS_BY_ITS_LOCATED_ADVANCE.md)).
//!
//! [proved-derived] An occurrence `k` of a source enters at the navigators' phases after its
//! admitted steps, `m_g = Σ_k Ĝ_g(τ_g(k))⁻¹ E(u_k)` (`Transport/SourceMoment`). The phases are one
//! lift `ℓ ∈ ℤ/D`, `D = ∏ d_g`, of the rings' joint clock, and the cell's **located transport**
//! `A(u) ∈ ℤ/D` steps it:
//!
//! ```text
//! ℓ(k+1) = ℓ(k) + A(u_k)                       the address: ℓ(k) = ℓ(0) + Σ_(j<k) A(u_j)
//! odometer chart: τ_g(k+1) = τ_g(k) + a_g(u_k) + carry_g(k) (mod d_g),
//!                 carry_(g+1)(k) = ⌊(τ_g(k) + a_g(u_k) + carry_g(k)) / d_g⌋,  A(u) = Σ_g a_g(u) ∏_(h<g) d_h
//! CRT chart (pairwise coprime d_g): r_g(k+1) = r_g(k) + (A(u_k) mod d_g), no carry
//! ```
//!
//! The two charts are one lift ([`CarryHelix::digits`], [`CarryHelix::residues`]; the odometer is
//! `geometry::winding::Odometer`, whose carry is the defect of additivity, Lean
//! `Geometry/PhaseCarry.winding_add`). The occurrence count's residues `k mod d_g` carry order only
//! at the identity advance; under a located transport the lift is the source word's address.
//!
//! [definition; agent-inferred, October 5] **The receiving chart** reads the last ring's digit, the
//! lift at the grain `D_low = ∏_(g<last) d_g`: `c(ℓ) = ⌊ℓ / D_low⌋`, through injective labels
//! `λ` (cell to class). The hidden rings below it reach the reading only through their joint winding,
//! the carry word into the receiving ring (the winding is the carry), so what a receiver locates is
//! `A(u) ∈ ℤ/D`, each digit `a_g(u)` following from the mixed-radix bijection.
//!
//! [proved-derived; checked by the owner's brute-force test] **The gauge is dihedral.** Every passage
//! is read alike under the receiving ring's rotation `ℓ ↦ ℓ + j D_low`, `λ ↦ λ∘ρ^(−j)`, and under the
//! reflection `ℓ ↦ D_low − 1 − ℓ`, `A ↦ −A`, `λ ↦ λ∘(c ↦ −c)`: the digits of `D − 1 − ℓ` are
//! `d_g − 1 − τ_g`, so the receiving digit reflects and the step negates, and the turn by one cell
//! returns the read set's first cell to `0`. The rotation is fixed by the convention that the read
//! set's first emission reads the receiving digit `0`; the reflection is kept, and a fibre is read in
//! its classes, each class's representative chosen in the classes' first-occurrence order, so the
//! choice reads no label (the relabelling law, below).
//!
//! [definition; agent-inferred] **Location by loop closure** ([`TransportLocation`]). The machine's
//! own family: rings of the declared periods with carry, every transport, every injective label map,
//! every key. A survivor is a partial transport, a partial label map and the lifts it still admits.
//! Each emission closes the loop since its class's last visit: the lift must lie in the cell its
//! class is labelled with, so a recurrence `u_k = u_k′` declares
//! `c(ℓ(0) + Σ_(j<k) A(u_j)) = c(ℓ(0) + Σ_(j<k′) A(u_j))`, and two different classes declare
//! different cells. A class's first step branches its advance over `ℤ/D`; nothing is set by a
//! class's code. Adding an emission only removes survivors (a failed survivor stays failed, Lean
//! `Keys.fibre_cons`), apart from the branching of an advance or a label read for the first time.
//! The survivors are the future-sufficient quotient of the key fibre: a survivor keeps the lifts it
//! admits now, not the history that produced them.
//!
//! [definition; agent-inferred, October 11; the LibriSpeech record §17, R3.1] **The declared move family**
//! ([`MoveFamily`]). A class's move may be unit-affine on the lift residues, `F_u(ℓ) = a_u ℓ + A(u) mod D` with
//! `a_u ∈ (ℤ/D)^×`; the translation `a_u = 1` is the family above, candidate for candidate. A translation carries a
//! cell's `h = D_low` lifts onto `h` consecutive lifts, so at most two receiving cells follow a class; a unit
//! multiplier lets the retained phase choose among up to `h`. Location branches a class's first step over the
//! family's moves, the dihedral gauge acts by conjugation (`R F R`, `R(ℓ) = D_low − 1 − ℓ`), and a move is restricted
//! only where the orbit visits it: a class seen at one lift keeps every multiplier that reproduces that transition,
//! so its fibre stays plural there, and the enumeration is bounded to read sets that pin every move. Its consumer is
//! the field's located step at the actual lift (`hnn::field::Field::step_occurrence`, through
//! [`LocatedTransport::advance_at`]).
//!
//! [proved-derived] **The relabelling law.** Location reads only the equality of occurrences, so for
//! every permutation `π` of the classes the survivors on `π∘x` are those on `x` with each advance
//! and label carried by `π`: the located transport on `π∘x` is `A∘π⁻¹`, and the navigator's code
//! length (below) is unchanged, `L(π∘x) = L(x)`. A transport chosen by a class's code (the residue
//! chart `[u mod d_g ∈ N_g]`) is not carried by `π`, and its code length changes.
//!
//! [definition] **The navigator's code** ([`located_code`], [`residual_code`], an actual prefix code
//! over the declared `D`, `|A|`, passage count and lengths): the transport per receiving cell in
//! `⌈log₂ D⌉` bits each, then the residual: the labels as a permutation index in `⌈log₂ |A|!⌉` bits,
//! each passage's key in `⌈log₂ D⌉` bits, a patch count in `⌈log₂(n + 1)⌉` bits, and each patch as
//! its position in `⌈log₂ n⌉` bits and its class among the other `|A| − 1` in `⌈log₂(|A| − 1)⌉`
//! bits. The decoder steps the lift by the decoded cell's advance (the source steps the rings) and
//! reads each next cell through the labels ([`read_residual`]).
//!
//! [definition; agent-inferred] **Repair through the located navigator** ([`LocatedTransport::restrict`]).
//! With the transport and labels located, a damaged passage's lift families are restricted from
//! both sides through `F(ℓ) = ℓ + A(λ(c(ℓ)))`: an intact cell admits its cell's lifts, an erased one
//! every lift, and
//!
//! ```text
//! L_(t+1) ← L_(t+1) ∩ F(L_t),     L_t ← L_t ∩ F⁻¹(L_(t+1))       to the fixed point
//! ```
//!
//! The edges `(t, t + 1)` are one chain, so the fixed point is the joint fibre's projection
//! (arc consistency on an acyclic constraint graph is global consistency, the repair owner's law);
//! the owner checks it exactly against the joint fibre, the keys whose orbit meets every intact cell.
//! An erased cell is released through `receiver::release` at tolerance zero when its class family is
//! one certified class, held otherwise ([`LiftRestriction::release`]). A plural fibre restricts
//! through every member ([`restrict_fibre`]): a member the passage refuses leaves, and a cell's
//! family is the union of the members' families, so a cell is released only where every member
//! agrees. The residual is the repair owner's, the truth's index in the first held family, pinned
//! and re-run ([`lift_residual`], [`lift_reopen`]).
//!
//! | Law | Lean | Rust |
//! |---|---|---|
//! | the odometer and CRT charts are one lift; the carry is the defect of additivity | `Geometry/PhaseCarry.winding_add`, `odometer_iterate`; the CRT chart owed (#62) | [`CarryHelix`] |
//! | the dihedral gauge of the receiving chart | owed (#62) | [`LocatedTransport::reflected`], the owner's brute-force test |
//! | a failed survivor stays failed | `Keys.fibre_cons` | [`TransportLocation::locate`] |
//! | the unit-affine moves, their dihedral conjugation and the state-dependent located step | owed (#62) | [`MoveFamily`], [`LocatedTransport::reflected`], [`TransportLocation::locate_in`] |
//! | the relabelling law `L(π∘x) = L(x)` | owed (#62) | the owner's relabelling test |
//! | the restriction's fixed point is the joint fibre's projection on a chain | owed (#62, the repair owner's item) | [`LiftRestriction::certified`] |
//! | the residual reopens the source | `Transport/Fold.reopen_apply_fold`, `residual_injective_on_fibre` | [`lift_reopen`], [`read_residual`] |
//! | a located navigator's closed cycle: first return of the lift, `Σ A = winding · D` (a period read from a located transport, `keys::frames`) | owed (#62) | [`LocatedTransport::cycle`], [`Cycle`] |

use num_bigint::BigUint;
use num_traits::{One, Zero};

use crate::compression::CompressionError;
use crate::compression::cost::{ceil_log2, read_index, write_index};
use crate::holarchy::terrain::Draw;
use crate::ratio::Rat;
use crate::ratio::linear::ExactRatMatrix;

use super::repair::{CellRelease, decide};

/// The ceiling on a helix's joint period `D`: every location branches an advance over `ℤ/D`, and
/// the encoding consumer's chart is `ℚ^D`.
///
/// \[definition; agent-inferred\] A declared-size guard at the order of the image family's
/// ceiling (`super::IMAGE_FAMILY_CEILING`), refused before any allocation.
pub const HELIX_PERIOD_CEILING: u64 = 1 << 12;

/// The ceiling on the classes a navigator's code ranks as one permutation index (`|A|!` within a
/// machine word).
pub const LABEL_CEILING: usize = 12;

fn helix_refusal(reason: &'static str) -> CompressionError {
    CompressionError::Helix { reason }
}

fn gcd(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}

fn bits(population: u64) -> u64 {
    ceil_log2(&BigUint::from(population))
}

/// [definition; agent-inferred, October 11; the LibriSpeech record §17, R3.1] **The declared move family** of a
/// location: each class's move on the lift residues is `F_u(ℓ) = a_u ℓ + b_u mod D`, `a_u` one of the family's
/// multipliers and `b_u ∈ ℤ/D` the class's advance. Both families are phase maps (permutations of `ℤ/D`); neither is
/// graded as energetic without a declared metric and its power law.
///
/// [proved-derived; verified on the first prepared transcript] **Why the unit group.** A translation (`a_u = 1`)
/// moves a cell's `h = D_low` consecutive lifts onto `h` consecutive lifts, so at most two receiving cells follow a
/// class (Codex's two-successor obstruction); a unit multiplier spreads the carried lift across the receiving
/// cells, so the next reading depends on the retained phase. Every class-indexed map still gives a class at most `h`
/// successor classes, and an autonomous orbit repeats within `D` steps: the family is a representation repair for
/// producers of this kind, never a corpus relation (the record's capacity and autonomy bounds).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MoveFamily {
    /// `a_u = 1`: the translations `ℓ ↦ ℓ + A(u)` (the module header's located transport).
    Translation,
    /// `a_u ∈ (ℤ/D)^×`: the whole unit group, declared before any passage; no multiplier is chosen by hand.
    UnitAffine,
}

impl MoveFamily {
    /// The family's multipliers on a joint period, ascending (`1` first).
    pub fn multipliers(self, period: u64) -> Vec<u64> {
        match self {
            Self::Translation => vec![1],
            Self::UnitAffine => (1..period).filter(|&a| gcd(a, period) == 1).collect(),
        }
    }
}

/// **A class's move on a lift residue**, `F(ℓ) = a ℓ + b mod D`.
fn apply_move(period: u64, multiplier: u64, advance: u64, lift: u64) -> u64 {
    let image = (u128::from(multiplier) * u128::from(lift % period) + u128::from(advance)) % u128::from(period);
    u64::try_from(image).expect("a residue below the period fits")
}

/// **The move's advance at a lift**: the least nonnegative residue `δ = F(ℓ) − ℓ mod D`, so that
/// `ℓ + δ ≡ F(ℓ)` and each ring's carry stays a clock jump in `{0, 1}` (the record's declared winding branch).
fn advance_at(period: u64, multiplier: u64, advance: u64, lift: u64) -> u64 {
    let lift = lift % period;
    let image = apply_move(period, multiplier, advance, lift);
    (image + period - lift) % period
}

/// **The reflection gauge on one move**: `R F R` with `R(ℓ) = D_low − 1 − ℓ` is `ℓ ↦ a ℓ + (1 − a)(D_low − 1) − b`
/// (for `a = 1`, `b ↦ −b`).
fn reflect_move(period: u64, grain: u64, multiplier: u64, advance: u64) -> u64 {
    let one_minus = (period + 1 - multiplier % period) % period;
    let shift = (u128::from(one_minus) * u128::from(grain - 1)) % u128::from(period);
    let shift = u64::try_from(shift).expect("a residue below the period fits");
    (shift + period - advance % period) % period
}

/// The multipliers' refusal: each is a unit below the period.
fn check_multipliers(period: u64, multipliers: &[u64]) -> Result<(), CompressionError> {
    if multipliers.iter().any(|&a| a == 0 || a >= period || gcd(a, period) != 1) {
        return Err(helix_refusal("a unit-affine move's multiplier is a unit of ℤ/D"));
    }
    Ok(())
}

// -------------------------------------------------------------------------------------------
// the helix

/// [definition] **The carry helix** (module header): closing rings of pairwise coprime periods
/// cascaded as an odometer, ring 0 least significant; the last ring is the receiving ring.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CarryHelix {
    periods: Vec<u64>,
    period: u64,
    grain: u64,
}

impl CarryHelix {
    /// A helix; refused unless it has at least two rings, each of period at least two, the periods
    /// pairwise coprime, and the joint period within [`HELIX_PERIOD_CEILING`].
    pub fn new(periods: Vec<u64>) -> Result<Self, CompressionError> {
        if periods.len() < 2 || periods.iter().any(|&d| d < 2) {
            return Err(helix_refusal(
                "a helix has a hidden ring and a receiving ring, each of period at least two",
            ));
        }
        for (g, &d) in periods.iter().enumerate() {
            if periods[..g].iter().any(|&e| gcd(d, e) != 1) {
                return Err(helix_refusal("the rings' periods are pairwise coprime"));
            }
        }
        let period = periods
            .iter()
            .try_fold(1u64, |product, &d| product.checked_mul(d))
            .filter(|&product| product <= HELIX_PERIOD_CEILING)
            .ok_or_else(|| helix_refusal("the joint period lies within the helix ceiling"))?;
        let grain = period / periods[periods.len() - 1];
        Ok(Self {
            periods,
            period,
            grain,
        })
    }

    /// The rings' periods `d_g`, ring 0 least significant.
    pub fn periods(&self) -> &[u64] {
        &self.periods
    }

    /// The joint period `D = ∏ d_g`.
    pub fn period(&self) -> u64 {
        self.period
    }

    /// The receiving grain `D_low = ∏_(g<last) d_g`.
    pub fn grain(&self) -> u64 {
        self.grain
    }

    /// The receiving ring's period, its cell count.
    pub fn cells(&self) -> u64 {
        self.periods[self.periods.len() - 1]
    }

    /// The receiving cell `c(ℓ) = ⌊ℓ / D_low⌋`.
    pub fn cell(&self, lift: u64) -> u64 {
        (lift % self.period) / self.grain
    }

    /// The lifts of one receiving cell, `[c D_low, (c + 1) D_low)`.
    pub fn cell_lifts(&self, cell: u64) -> impl Iterator<Item = u64> {
        cell * self.grain..(cell + 1) * self.grain
    }

    /// **The odometer chart**: the lift's digits `τ_g`, ring 0 first.
    pub fn digits(&self, lift: u64) -> Vec<u64> {
        let mut rest = lift % self.period;
        self.periods
            .iter()
            .map(|&d| {
                let digit = rest % d;
                rest /= d;
                digit
            })
            .collect()
    }

    /// **The CRT chart**: the lift's residues `ℓ mod d_g`.
    pub fn residues(&self, lift: u64) -> Vec<u64> {
        self.periods.iter().map(|&d| lift % d).collect()
    }

    /// **The lift of a residue tuple**: the unique `ℓ ∈ [0, D)` with `residues(ℓ) = r`, the inverse
    /// of [`CarryHelix::residues`] on the declared fundamental domain.
    ///
    /// [proved-derived] The periods are pairwise coprime, so two addresses below the product with
    /// equal residues are equal and every tuple below the periods is attained (`D` addresses, `D`
    /// tuples): Lean `HNN/Prediction.joint_residue_determines_position`, the Chinese remainder
    /// theorem. The lift is rebuilt ring by ring, `ℓ_g = ℓ_(g−1) + (d_0⋯d_(g−1)) t_g` with the one
    /// digit `t_g < d_g` that matches `r_g` (Garner's recurrence, a scan of at most `d_g`
    /// candidates a ring). The residues fix the lift only modulo the product: the absolute position
    /// needs the whole winding `ℓ div D` (kept by [`LocatedTransport::lifts`]) or a declared
    /// fundamental domain, here `[0, D)`. Refused with a wrong length or a residue `r_g ≥ d_g`.
    pub fn of_residues(&self, residues: &[u64]) -> Result<u64, CompressionError> {
        if residues.len() != self.periods.len()
            || residues.iter().zip(&self.periods).any(|(&r, &d)| r >= d)
        {
            return Err(helix_refusal(
                "a residue chart has one residue below each ring's period",
            ));
        }
        let mut lift = residues[0];
        let mut modulus = self.periods[0];
        for (&r, &d) in residues.iter().zip(&self.periods).skip(1) {
            let turns = (0..d)
                .find(|&t| (lift + modulus * t) % d == r)
                .ok_or_else(|| helix_refusal("pairwise coprime rings determine a lift"))?;
            lift += modulus * turns;
            modulus *= d;
        }
        Ok(lift)
    }

    /// The lift of digits, `Σ_g τ_g ∏_(h<g) d_h`.
    pub fn of_digits(&self, digits: &[u64]) -> u64 {
        digits
            .iter()
            .zip(&self.periods)
            .rev()
            .fold(0, |lift, (&digit, &d)| lift * d + digit)
    }

    /// **The odometer's step with its carries**: `τ_g + a_g + carry_g`, each ring's carry out into
    /// the next, and the last ring's carry out (the joint clock's turn).
    pub fn step_digits(&self, digits: &[u64], advance: &[u64]) -> (Vec<u64>, Vec<u64>) {
        let mut carry = 0;
        let mut carries = Vec::with_capacity(self.periods.len());
        let stepped = digits
            .iter()
            .zip(advance)
            .zip(&self.periods)
            .map(|((&tau, &a), &d)| {
                let sum = tau + a + carry;
                carry = sum / d;
                carries.push(carry);
                sum % d
            })
            .collect();
        (stepped, carries)
    }
}

// -------------------------------------------------------------------------------------------
// the known-truth terrain

/// [definition; agent-inferred] **A stepped terrain**, known truth generated by an exact routine:
/// the helix, the move `F_u(ℓ) = a_u ℓ + A(u)` of each class (`a_u = 1` unless the terrain is drawn unit-affine,
/// [`MoveFamily`]) and the receiving chart's labels (cell to class, a bijection). Its passage from the key `ℓ(0)` is
/// autonomous: `u_k = λ(c(ℓ(k)))`, `ℓ(k+1) = F_(u_k)(ℓ(k))`. The machine reads only the emitted classes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SteppedTerrain {
    helix: CarryHelix,
    multipliers: Vec<u64>,
    advances: Vec<u64>,
    labels: Vec<usize>,
}

impl SteppedTerrain {
    /// A terrain; refused unless the labels are a bijection of the receiving cells and every
    /// advance lies in `ℤ/D`.
    pub fn new(
        helix: CarryHelix,
        advances: Vec<u64>,
        labels: Vec<usize>,
    ) -> Result<Self, CompressionError> {
        let cells = usize::try_from(helix.cells()).expect("a cell count fits");
        let mut seen = vec![false; cells];
        if labels.len() != cells
            || advances.len() != cells
            || advances.iter().any(|&a| a >= helix.period())
        {
            return Err(helix_refusal(
                "a terrain labels every receiving cell with one class and steps each class in ℤ/D",
            ));
        }
        for &class in &labels {
            if class >= cells || std::mem::replace(&mut seen[class], true) {
                return Err(helix_refusal("the terrain's labels are a bijection"));
            }
        }
        Ok(Self {
            multipliers: vec![1; cells],
            helix,
            advances,
            labels,
        })
    }

    /// A unit-affine terrain ([`MoveFamily::UnitAffine`]): [`SteppedTerrain::new`] with each class's multiplier,
    /// refused unless every multiplier is a unit of `ℤ/D`.
    pub fn affine(
        helix: CarryHelix,
        multipliers: Vec<u64>,
        advances: Vec<u64>,
        labels: Vec<usize>,
    ) -> Result<Self, CompressionError> {
        check_multipliers(helix.period(), &multipliers)?;
        if multipliers.len() != advances.len() {
            return Err(helix_refusal("a terrain moves every class once"));
        }
        let mut terrain = Self::new(helix, advances, labels)?;
        terrain.multipliers = multipliers;
        Ok(terrain)
    }

    /// **The terrain's draw** (the order the record pins): each class's advance below `D`, then the
    /// labels by a uniform shuffle of the cells (each cell, in order, takes a uniform class among
    /// those left).
    pub fn draw(helix: CarryHelix, draw: &mut Draw) -> Self {
        Self::draw_in(helix, MoveFamily::Translation, draw)
    }

    /// **The terrain's draw in a family**: [`SteppedTerrain::draw`]'s advances and labels, in that order, then (unit-
    /// affine only) each class's multiplier uniform over the family's units; a translation draw is
    /// [`SteppedTerrain::draw`]'s, draw for draw.
    pub fn draw_in(helix: CarryHelix, family: MoveFamily, draw: &mut Draw) -> Self {
        let cells = usize::try_from(helix.cells()).expect("a cell count fits");
        let period = usize::try_from(helix.period()).expect("a period fits");
        let advances = (0..cells).map(|_| draw.below(period) as u64).collect();
        let mut left: Vec<usize> = (0..cells).collect();
        let labels = (0..cells)
            .map(|_| left.remove(draw.below(left.len())))
            .collect();
        let units = family.multipliers(helix.period());
        let multipliers = match family {
            MoveFamily::Translation => vec![1; cells],
            MoveFamily::UnitAffine => (0..cells).map(|_| units[draw.below(units.len())]).collect(),
        };
        Self {
            helix,
            multipliers,
            advances,
            labels,
        }
    }

    /// The helix.
    pub fn helix(&self) -> &CarryHelix {
        &self.helix
    }

    /// `A(u)` of each class.
    pub fn advances(&self) -> &[u64] {
        &self.advances
    }

    /// `a_u` of each class (`1` on a translation terrain).
    pub fn multipliers(&self) -> &[u64] {
        &self.multipliers
    }

    /// The labels, cell to class.
    pub fn labels(&self) -> &[usize] {
        &self.labels
    }

    /// **The passage** of `length` cells from the key `ℓ(0)`.
    pub fn passage(&self, key: u64, length: usize) -> Vec<usize> {
        let period = self.helix.period();
        let mut lift = key % period;
        (0..length)
            .map(|_| {
                let class = self.labels[self.helix.cell(lift) as usize];
                lift = apply_move(period, self.multipliers[class], self.advances[class], lift);
                class
            })
            .collect()
    }
}

// -------------------------------------------------------------------------------------------
// the located transport

/// [definition; agent-inferred, October 9] **A located navigator's closed cycle**
/// ([`LocatedTransport::cycle`]): the lift's first return to its key under the located step
/// `F(ℓ) = ℓ + A(λ(c(ℓ)))`, and the whole windings the joint clock turns over it.
///
/// ```text
/// ℓ_0 = key,  ℓ_(k+1) = ℓ_k + A(λ(c(ℓ_k))),   length = min { n ≥ 1 : ℓ_n ≡ ℓ_0 (mod D) }
/// Σ_(k<length) A(λ(c(ℓ_k))) = winding · D                    the helix is circle plus carry
/// ```
///
/// `F` is a map of the finite `ℤ/D`, so a key on a cycle returns within `D` steps; a key on a
/// transient, or an orbit that meets an unlabelled cell, has no cycle and is refused (`None`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Cycle {
    /// The steps to the first return, `n ≥ 1`.
    pub length: u64,
    /// The whole windings of the joint clock over the cycle, `Σ A = winding · D`.
    pub winding: u64,
}

/// [definition] **A located transport** (module header): the helix, each class's move (its multiplier `a_u`, `1`
/// on the translation family, and its advance `A(u)`; [`MoveFamily`]) and the labels (cell to class, injective).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LocatedTransport {
    helix: CarryHelix,
    multipliers: Vec<u64>,
    advances: Vec<u64>,
    labels: Vec<Option<usize>>,
}

impl LocatedTransport {
    /// A located transport; refused unless each advance lies in `ℤ/D`, the labels read every cell
    /// and are injective onto the classes.
    pub fn new(
        helix: CarryHelix,
        advances: Vec<u64>,
        labels: Vec<Option<usize>>,
    ) -> Result<Self, CompressionError> {
        let mut seen = vec![false; advances.len()];
        if labels.len() as u64 != helix.cells() || advances.iter().any(|&a| a >= helix.period())
        {
            return Err(helix_refusal(
                "a located transport reads every receiving cell and steps in ℤ/D",
            ));
        }
        for &class in labels.iter().flatten() {
            if class >= advances.len() || std::mem::replace(&mut seen[class], true) {
                return Err(helix_refusal("the located labels are injective onto the classes"));
            }
        }
        Ok(Self {
            multipliers: vec![1; advances.len()],
            helix,
            advances,
            labels,
        })
    }

    /// A unit-affine located transport ([`MoveFamily::UnitAffine`]): [`LocatedTransport::new`] with each class's
    /// multiplier, refused unless every multiplier is a unit of `ℤ/D`, one per class.
    pub fn affine(
        helix: CarryHelix,
        multipliers: Vec<u64>,
        advances: Vec<u64>,
        labels: Vec<Option<usize>>,
    ) -> Result<Self, CompressionError> {
        check_multipliers(helix.period(), &multipliers)?;
        if multipliers.len() != advances.len() {
            return Err(helix_refusal("a located transport moves every class once"));
        }
        let mut transport = Self::new(helix, advances, labels)?;
        transport.multipliers = multipliers;
        Ok(transport)
    }

    /// The located transport of a terrain's own truth (for the terrain's checks and the harness's
    /// scoring; never read by the location).
    pub fn of_terrain(terrain: &SteppedTerrain) -> Self {
        Self {
            helix: terrain.helix.clone(),
            multipliers: terrain.multipliers.clone(),
            advances: terrain.advances.clone(),
            labels: terrain.labels.iter().map(|&class| Some(class)).collect(),
        }
    }

    /// The helix.
    pub fn helix(&self) -> &CarryHelix {
        &self.helix
    }

    /// `A(u)` of each class: the whole step of a translation, the offset `b_u` of a unit-affine move.
    pub fn advances(&self) -> &[u64] {
        &self.advances
    }

    /// `a_u` of each class (`1` throughout on the translation family).
    pub fn multipliers(&self) -> &[u64] {
        &self.multipliers
    }

    /// Whether every move is a translation (`a_u = 1`): then each class's advance is the same at every lift.
    pub fn is_translation(&self) -> bool {
        self.multipliers.iter().all(|&a| a == 1)
    }

    /// The labels, cell to class.
    pub fn labels(&self) -> &[Option<usize>] {
        &self.labels
    }

    /// The class count `|A|`.
    pub fn classes(&self) -> usize {
        self.advances.len()
    }

    /// `A(u)` in the odometer chart: the digits `a_g(u)` (a unit-affine class's offset; its advance at a lift is
    /// [`LocatedTransport::digits_at`]).
    pub fn digits(&self, class: usize) -> Vec<u64> {
        self.helix.digits(self.advances[class])
    }

    /// `A(u)` in the CRT chart: `A(u) mod d_g`.
    pub fn residues(&self, class: usize) -> Vec<u64> {
        self.helix.residues(self.advances[class])
    }

    /// **A class's move at a lift**, `F_u(ℓ) = a_u ℓ + A(u) mod D`.
    pub fn move_at(&self, class: usize, lift: u64) -> u64 {
        apply_move(self.helix.period(), self.multipliers[class], self.advances[class], lift)
    }

    /// **A class's advance at a lift**: the least nonnegative residue `δ_u(ℓ) = F_u(ℓ) − ℓ mod D` (on a
    /// translation, `A(u)` at every lift).
    pub fn advance_at(&self, class: usize, lift: u64) -> u64 {
        advance_at(self.helix.period(), self.multipliers[class], self.advances[class], lift)
    }

    /// `δ_u(ℓ)` in the odometer chart: the digits the rings step by at that lift.
    pub fn digits_at(&self, class: usize, lift: u64) -> Vec<u64> {
        self.helix.digits(self.advance_at(class, lift))
    }

    /// **The reflection gauge** (module header): `F_u ↦ R F_u R` with `R(ℓ) = D_low − 1 − ℓ` (`A ↦ −A` on a
    /// translation), `λ ↦ λ∘(c ↦ −c)`.
    pub fn reflected(&self) -> Self {
        let period = self.helix.period();
        let grain = self.helix.grain();
        let cells = self.labels.len();
        Self {
            helix: self.helix.clone(),
            multipliers: self.multipliers.clone(),
            advances: self
                .multipliers
                .iter()
                .zip(&self.advances)
                .map(|(&a, &b)| reflect_move(period, grain, a, b))
                .collect(),
            labels: (0..cells).map(|c| self.labels[(cells - c) % cells]).collect(),
        }
    }

    /// The key's image under the reflection gauge, `ℓ ↦ D_low − 1 − ℓ`.
    pub fn reflect_key(&self, key: u64) -> u64 {
        let period = self.helix.period();
        (self.helix.grain() + period - 1 - key % period) % period
    }

    /// The class the receiving chart reads at a lift, when its cell is labelled.
    pub fn emit(&self, lift: u64) -> Option<usize> {
        self.labels[self.helix.cell(lift) as usize]
    }

    /// The cell a class is labelled at.
    pub fn cell_of(&self, class: usize) -> Option<u64> {
        self.labels
            .iter()
            .position(|&label| label == Some(class))
            .map(|cell| cell as u64)
    }

    /// **The navigator's step** `F(ℓ) = F_(λ(c(ℓ)))(ℓ)` (`ℓ + A(λ(c(ℓ)))` on a translation), when the lift's cell is
    /// labelled.
    pub fn step(&self, lift: u64) -> Option<u64> {
        self.emit(lift).map(|class| self.move_at(class, lift))
    }

    /// **The regenerated passage** of `length` cells from a key, or `None` past an unlabelled cell.
    pub fn regenerate(&self, key: u64, length: usize) -> Option<Vec<usize>> {
        let mut lift = key % self.helix.period();
        (0..length)
            .map(|_| {
                let class = self.emit(lift)?;
                lift = self.move_at(class, lift);
                Some(class)
            })
            .collect()
    }

    /// **The absolute lifts of a word from a key**: the `n + 1` lifts
    /// `ℓ_0 = key mod D`, `ℓ_(k+1) = ℓ_k + δ_(u_k)(ℓ_k)` with no reduction (`δ = A(u_k)` on a translation, the least
    /// nonnegative advance of a unit-affine move otherwise). It reads no label.
    ///
    /// [definition] Helix = circle + carry: each lift is its phase `ℓ mod D` (what the receiving
    /// chart reads) and its whole winding `ℓ div D` (the carry), `ℓ = (ℓ div D) D + ℓ mod D`
    /// (Lean `Geometry/PhaseCarry.winding_add`). The driven reading's private stepping
    /// (`driven_patches`) takes the same steps modulo `D`; this keeps the winding it discards, and a
    /// consumer takes the quotient to `ℤ/D` only after the terminal carry probe is read. Refused
    /// with a class outside the advances and with an overflow of the machine word.
    pub fn lifts(&self, key: u64, word: &[usize]) -> Result<Vec<u64>, CompressionError> {
        let mut lift = key % self.helix.period();
        let mut lifts = Vec::with_capacity(word.len() + 1);
        lifts.push(lift);
        for &class in word {
            if class >= self.advances.len() {
                return Err(CompressionError::IndexOutside {
                    index: class,
                    population: self.advances.len(),
                });
            }
            let advance = self.advance_at(class, lift);
            lift = lift
                .checked_add(advance)
                .ok_or_else(|| helix_refusal("an absolute lift stays within the machine word"))?;
            lifts.push(lift);
        }
        Ok(lifts)
    }

    /// **A passage's key fibre**: every key whose regenerated passage is the passage.
    pub fn keys(&self, passage: &[usize]) -> Vec<u64> {
        (0..self.helix.period())
            .filter(|&key| self.regenerate(key, passage.len()).as_deref() == Some(passage))
            .collect()
    }

    /// **The closed cycle of a key** ([`Cycle`]): the lift from `key` stepped by the located
    /// transport until it first returns to `key mod D`, with the whole windings the sum of the
    /// advances turns. It reads the located transport and its labels only, never a sample: an
    /// orbit that meets an unlabelled cell, or a key on a transient (no return within `D` steps),
    /// has no cycle and returns `None`.
    pub fn cycle(&self, key: u64) -> Option<Cycle> {
        let period = self.helix.period();
        let start = key % period;
        let mut lift = start;
        let mut total: u64 = 0;
        for step in 1..=period {
            let advance = self.advance_at(self.emit(lift)?, lift);
            total = total.checked_add(advance)?;
            lift = (lift + advance) % period;
            if lift == start {
                return Some(Cycle {
                    length: step,
                    winding: total / period,
                });
            }
        }
        None
    }

    /// **The driven reading's patches** (module header, the code): stepping the lift by each actual
    /// class, the cells where the labelled reading differs from the passage (an unlabelled cell is a
    /// patch).
    pub fn patches(&self, passage: &[usize], key: u64) -> usize {
        driven_patches(&self.helix, &self.multipliers, &self.advances, &self.labels, passage, key).len()
    }

    /// **The encoding consumer's chart** on the helix `ℚ^D`, read in the receiving cells and never
    /// in the labels: each labelled cell's transport `T_c e_ℓ = e_(F_(λ(c))(ℓ))` (`e_(ℓ + A(λ(c)))` on a
    /// translation; a permutation either way), in cell order; the
    /// receiving forms `ρ_c = Σ_(ℓ: c(ℓ) = c) e_ℓ*`, one per cell of the receiving ring; and an
    /// opening `e_k` per key. `hnn::encoding::PassageChart::located` reads them.
    ///
    /// [proved-derived; agent-inferred, October 5] The labels `λ` enter nowhere, so under the
    /// relabelling law (module header) the chart of `π∘x` is the chart of `x`: the transport of cell
    /// `c` is `A_(π∘x)(π λ(c)) = A_x(λ(c))`, and the founded encoding is equal, not only isomorphic
    /// (`transport::tests`, the located route). Its classes are the receiving ring's ports; the labels
    /// stay the boundary's decoder (`hnn::encoding::Encoded::label`).
    #[allow(clippy::type_complexity)]
    pub fn chart(
        &self,
        keys: &[u64],
    ) -> Result<(usize, Vec<ExactRatMatrix>, Vec<Vec<Rat>>, Vec<Vec<Rat>>), CompressionError> {
        let n = usize::try_from(self.helix.period()).expect("a period fits");
        let unit = |i: usize| {
            let mut vector = vec![Rat::zero(); n];
            vector[i] = Rat::one();
            vector
        };
        let transports = self
            .labels
            .iter()
            .flatten()
            .map(|&class| {
                // Row `F(ℓ)` reads column `ℓ`: the inverse permutation names each row's one column.
                let mut source = vec![0; n];
                for (lift, slot) in (0..n).zip(0u64..) {
                    let image = usize::try_from(self.move_at(class, slot)).expect("a residue fits");
                    source[image] = lift;
                }
                ExactRatMatrix::new(source.into_iter().map(unit).collect())
            })
            .collect::<Result<Vec<_>, _>>()?;
        let coupling = (0..self.helix.cells())
            .map(|cell| {
                (0..n)
                    .map(|lift| {
                        if self.helix.cell(lift as u64) == cell {
                            Rat::one()
                        } else {
                            Rat::zero()
                        }
                    })
                    .collect()
            })
            .collect();
        let openings = keys
            .iter()
            .map(|&key| unit(usize::try_from(key % self.helix.period()).expect("a key fits")))
            .collect();
        Ok((n, transports, coupling, openings))
    }
}

/// The driven reading's patches: positions where `λ(c(ℓ(k)))` differs from `x_k`, the lift stepped
/// by each actual class's move; each patch with its class and the reading it replaces.
fn driven_patches(
    helix: &CarryHelix,
    multipliers: &[u64],
    advances: &[u64],
    labels: &[Option<usize>],
    passage: &[usize],
    key: u64,
) -> Vec<(usize, usize, Option<usize>)> {
    let period = helix.period();
    let mut lift = key % period;
    let mut patches = Vec::new();
    for (k, &class) in passage.iter().enumerate() {
        let predicted = labels[helix.cell(lift) as usize];
        if predicted != Some(class) {
            patches.push((k, class, predicted));
        }
        lift = apply_move(period, multipliers[class], advances[class], lift);
    }
    patches
}

// -------------------------------------------------------------------------------------------
// location by loop closure

/// One survivor: a partial transport, a partial label map (cell to class) and the lifts it admits
/// at the current emission.
/// [definition; agent-inferred, October 11; Codex's bounded-location contract] **A bounded location's work**:
/// the ceiling, the units charged (each candidate's stepped and scanned lifts, charged before it is formed), the
/// candidates checked with how many were accepted or rejected, the survivors expanded, the frontier's peak and
/// what remained on it at a stop, and whether the stop fell inside a parent's candidates. Every counter is checked:
/// an overflow stops the search as unresolved.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct LocationWork {
    pub ceiling: u64,
    pub charged: u64,
    pub candidates: u64,
    pub accepted: u64,
    pub rejected: u64,
    pub popped: u64,
    pub peak_frontier: usize,
    pub remaining_frontier: usize,
    pub stopped_inside_parent: bool,
}

/// [definition] **A survivor's located coordinates** as a location's consumers read them: each class's advance and
/// multiplier (`None` unread) and the labels (cell to class). On the translation family every read multiplier is `1`,
/// and the ordering is the advances', then the labels'.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Coordinates {
    pub advances: Vec<Option<u64>>,
    pub labels: Vec<Option<usize>>,
    pub multipliers: Vec<Option<u64>>,
}

/// [definition; Codex's contract] **A bounded location's outcome** ([`TransportLocation::locate_bounded`]).
#[derive(Clone, Debug)]
pub enum BoundedLocation {
    /// No branch remained: the exact location and its work.
    Complete { location: TransportLocation, work: LocationWork },
    /// The ceiling (or a counter) stopped the search: lower-bound counts and the complete models found so far, each
    /// in the exhaustive fibre and none unique. Never empty, one or a refusal.
    Unresolved {
        work: LocationWork,
        partial: Vec<SurvivorCount>,
        witnesses: Vec<Coordinates>,
    },
}

/// The search's budget: unbounded for [`TransportLocation::locate`], a ceiling for the bounded entry.
struct Budget {
    ceiling: Option<u64>,
    work: LocationWork,
}

impl Budget {
    fn unbounded() -> Self {
        Self { ceiling: None, work: LocationWork { ceiling: u64::MAX, ..LocationWork::default() } }
    }

    fn within(ceiling: u64) -> Self {
        Self { ceiling: Some(ceiling), work: LocationWork { ceiling, ..LocationWork::default() } }
    }

    /// Charge `units` before the work is done: false when it would pass the ceiling or overflow (bounded), and
    /// always true when unbounded (saturating).
    fn charge(&mut self, units: u64) -> bool {
        match self.ceiling {
            None => {
                self.work.charged = self.work.charged.saturating_add(units);
                true
            }
            Some(ceiling) => match self.work.charged.checked_add(units) {
                Some(next) if next <= ceiling => {
                    self.work.charged = next;
                    true
                }
                _ => false,
            },
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Survivor {
    advances: Vec<Option<u64>>,
    multipliers: Vec<Option<u64>>,
    labels: Vec<Option<usize>>,
    lifts: Vec<u64>,
}

impl Survivor {
    fn cell_of(&self, class: usize) -> Option<u64> {
        self.labels
            .iter()
            .position(|&label| label == Some(class))
            .map(|cell| cell as u64)
    }

    fn complete(&self, classes: usize) -> bool {
        self.advances.iter().all(Option::is_some) && self.labels.iter().flatten().count() == classes
    }

    fn coordinates(&self) -> Coordinates {
        Coordinates {
            advances: self.advances.clone(),
            labels: self.labels.clone(),
            multipliers: self.multipliers.clone(),
        }
    }
}

/// [definition] **The survivors at one observation**: survivors (each a transport-and-label class
/// with its admitted lifts), their lifts summed, and whether every survivor has read every class's
/// advance and label.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SurvivorCount {
    pub survivors: u64,
    pub lifts: u64,
    pub complete: bool,
}

/// [definition; agent-inferred, October 10] **The station join's fibre** over the classes seen so far:
/// the advance tuples of the new classes under which the joint lift and a physical station stay joined
/// ([`StationJoinState`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StationFibre {
    /// No survivor keeps the potential single-valued: the two clocks cannot be joined.
    Empty,
    /// One survivor: each new class's advance in `ℤ/D`, in the order the new classes first arrived.
    One(Vec<u64>),
    /// Several survivors (their count): the reached closures do not yet separate them.
    Plural { solutions: usize },
}

/// [definition; agent-inferred, October 10] **The station join's reading** at a boundary: the classes it
/// covers (the new classes in first-arrival order), the fibre, and, for one survivor, the potential `ψ`
/// on every visited phase and the defect of every edge `r → r + A(u)` between visited phases (`Some(0)`
/// certified, `Some(d ≠ 0)` an obstruction, `None` unresolved: its exact defect exceeds the carrier).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StationJoin {
    pub domain: Vec<usize>,
    pub fibre: StationFibre,
    pub branched: u64,
    pub profile: std::collections::BTreeMap<u64, i128>,
    pub defects: Vec<(u64, usize, Option<i128>)>,
}

/// One surviving hypothesis: its new classes' advances, its current phase and potential, and its
/// potential on the phases visited. Nothing of the emissions that produced it is kept.
#[derive(Clone, Debug)]
struct StationSurvivor {
    tuple: Vec<u64>,
    phase: u64,
    psi: i128,
    profile: std::collections::BTreeMap<u64, i128>,
    digits: Vec<u64>,
    ticks: Vec<u128>,
}

/// [definition; agent-inferred, October 10] **A survivor as its consumer reads it**: its new classes'
/// advances, its current joint phase and potential, and each ring's current digit and absolute elapsed
/// ticks (`a_g` plus the carry in, from the opening), carried step by step and never recovered from the
/// phase at publication.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StationSurvivorView {
    pub tuple: Vec<u64>,
    pub phase: u64,
    pub psi: i128,
    pub digits: Vec<u64>,
    pub ticks: Vec<u128>,
}

/// [definition; agent-inferred, October 10] **One step's transitions**, transactional with the state:
/// for each survivor after the step, the index of its parent before it (a new class's first arrival
/// branches a parent into `D` children); the parents with no surviving child were eliminated. A consumer
/// carrying one continuing field per survivor copies the parent's current field for each child, advances it
/// by this one arrival under the child's own advance, and drops the eliminated parents' fields.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StationStep {
    pub parents: Vec<usize>,
    pub eliminated: Vec<usize>,
}

/// [definition; agent-inferred, October 10] **The station join, carried incrementally** (the departure
/// record §13b–§14; Codex's derivation, adopted). With `L = lcm(D, q)` the potential is the integer
/// `ψ = (L/D) ℓ − (L/q) P` of the absolute joint lift `ℓ` and station lift `P` (`q` station units a turn).
///
/// [definition; agent-inferred] **The hypotheses**, explicit: every class has one advance (the known
/// classes the located transport's; each new class one unknown in `ℤ/D`) and one station advance (refused
/// otherwise). The state is the future-sufficient quotient of the hypotheses: each survivor keeps its
/// tuple, its current phase and `ψ`, and `ψ` on the phases it visited, never the emissions. An emission
/// steps every survivor; a new class's first arrival branches the survivors over `ℤ/D` (refused past the
/// declared `bound` on survivors); a survivor whose `ψ` disagrees at a visited phase is dropped (the two
/// clocks joined on the phase graph's cycles, `Physics/Information/ClockJoin.join_iff_silent`). It infers no
/// forcing, change point or field state; a publication covers only the classes seen.
#[derive(Clone, Debug)]
pub struct StationJoinState {
    helix: CarryHelix,
    advances: Vec<u64>,
    period: u64,
    weights: (i128, i128),
    bound: u64,
    new_codes: Vec<usize>,
    station_of: std::collections::BTreeMap<usize, i64>,
    survivors: Vec<StationSurvivor>,
    branched: u64,
}

impl StationJoinState {
    /// **One emission**: its class code (at or past the transport's classes is new) and its station advance.
    /// Atomic: the next state is staged and committed only when the whole step is admitted, so a refusal
    /// leaves the carrier as it was. Every sum and product is checked; an overflow is a typed refusal.
    pub fn push(&mut self, code: usize, station_advance: i64) -> Result<StationStep, CompressionError> {
        if self.station_of.get(&code).is_some_and(|&s| s != station_advance) {
            return Err(helix_refusal("each class has one station advance"));
        }
        let known = self.advances.len();
        let first_arrival = code >= known && !self.new_codes.contains(&code);
        let overflow = || helix_refusal("the station join's exact arithmetic exceeds its carriers");
        let branches = if first_arrival {
            (self.survivors.len() as u64).checked_mul(self.period).ok_or_else(overflow)?
        } else {
            0
        };
        let mut staged: Vec<(usize, StationSurvivor)> = if first_arrival {
            if branches > self.bound {
                return Err(helix_refusal("the station join's survivors exceed the declared bound"));
            }
            self.survivors
                .iter()
                .enumerate()
                .flat_map(|(parent, survivor)| {
                    (0..self.period).map(move |a| {
                        let mut branch = survivor.clone();
                        branch.tuple.push(a);
                        (parent, branch)
                    })
                })
                .collect()
        } else {
            self.survivors.iter().cloned().enumerate().collect()
        };
        let slot = if first_arrival { Some(self.new_codes.len()) } else { self.new_codes.iter().position(|&c| c == code) };
        let (wj, ws) = self.weights;
        let s = i128::from(station_advance);
        let mut kept = Vec::with_capacity(staged.len());
        let mut parents = Vec::with_capacity(staged.len());
        for (parent, mut survivor) in staged.drain(..) {
            let a = if code < known { self.advances[code] } else { survivor.tuple[slot.expect("a new code")] };
            // Each ring ticks its digit of `A` plus the carry in from the ring below.
            let (stepped, carries) = self.helix.step_digits(&survivor.digits, &self.helix.digits(a));
            let digits_a = self.helix.digits(a);
            for g in 0..survivor.ticks.len() {
                let carry_in = if g == 0 { 0 } else { carries[g - 1] };
                survivor.ticks[g] = survivor.ticks[g]
                    .checked_add(u128::from(digits_a[g]) + u128::from(carry_in))
                    .ok_or_else(overflow)?;
            }
            survivor.digits = stepped;
            // a < D and phase < D: the modular sum without leaving u64.
            survivor.phase = if survivor.phase >= self.period - a { survivor.phase - (self.period - a) } else { survivor.phase + a };
            let step = wj
                .checked_mul(i128::from(a))
                .and_then(|x| ws.checked_mul(s).and_then(|y| x.checked_sub(y)))
                .ok_or_else(overflow)?;
            survivor.psi = survivor.psi.checked_add(step).ok_or_else(overflow)?;
            let joined = match survivor.profile.get(&survivor.phase) {
                Some(&seen) => seen == survivor.psi,
                None => {
                    survivor.profile.insert(survivor.phase, survivor.psi);
                    true
                }
            };
            if joined {
                kept.push(survivor);
                parents.push(parent);
            }
        }
        let branched = self.branched.checked_add(branches).ok_or_else(overflow)?;
        // Commit the whole step.
        self.station_of.entry(code).or_insert(station_advance);
        if first_arrival {
            self.new_codes.push(code);
        }
        let eliminated = (0..self.survivors.len()).filter(|p| !parents.contains(p)).collect();
        self.survivors = kept;
        self.branched = branched;
        Ok(StationStep { parents, eliminated })
    }

    /// **The survivors as their consumer reads them**, in the order a [`StationStep`]'s indices name.
    pub fn survivors(&self) -> Vec<StationSurvivorView> {
        self.survivors
            .iter()
            .map(|s| StationSurvivorView {
                tuple: s.tuple.clone(),
                phase: s.phase,
                psi: s.psi,
                digits: s.digits.clone(),
                ticks: s.ticks.clone(),
            })
            .collect()
    }

    /// **The reading at this boundary** over the classes seen so far.
    pub fn reading(&self) -> StationJoin {
        let fibre = match self.survivors.len() {
            0 => StationFibre::Empty,
            1 => StationFibre::One(self.survivors[0].tuple.clone()),
            n => StationFibre::Plural { solutions: n },
        };
        let mut profile = std::collections::BTreeMap::new();
        let mut defects = Vec::new();
        if let [survivor] = self.survivors.as_slice() {
            profile = survivor.profile.clone();
            let (wj, ws) = self.weights;
            let known = self.advances.len();
            for (&r, &psi) in &profile {
                for (&code, &s) in &self.station_of {
                    let a = if code < known {
                        self.advances[code]
                    } else {
                        survivor.tuple[self.new_codes.iter().position(|&c| c == code).expect("a seen code")]
                    };
                    let next = if r >= self.period - a { r - (self.period - a) } else { r + a };
                    if let Some(&target) = profile.get(&next) {
                        // ψ is a function of the phase alone on a survivor: the edge's defect is
                        // ψ(r + A) − ψ(r) against its own increment (L/D)A − (L/q)s; an edge whose
                        // exact defect exceeds the carrier is reported unresolved (`None`).
                        let defect = wj
                            .checked_mul(i128::from(a))
                            .and_then(|x| ws.checked_mul(i128::from(s)).and_then(|y| x.checked_sub(y)))
                            .and_then(|increment| target.checked_sub(psi).and_then(|d| d.checked_sub(increment)));
                        defects.push((r, code, defect));
                    }
                }
            }
        }
        StationJoin { domain: self.new_codes.clone(), fibre, branched: self.branched, profile, defects }
    }
}

impl LocatedTransport {
    /// **Open the station join** at `key`, with `station_period` station units a turn and a declared
    /// `bound` on the survivors a branching may produce ([`StationJoinState`]).
    pub fn open_station_join(&self, key: u64, station_period: u64, bound: u64) -> Result<StationJoinState, CompressionError> {
        if !self.is_translation() {
            return Err(helix_refusal("a station join reads each class's advance as one translation"));
        }
        if station_period == 0 {
            return Err(helix_refusal("a station join reads a turning station"));
        }
        if bound == 0 {
            return Err(helix_refusal("a station join's bound admits its one opening survivor"));
        }
        let period = self.helix.period();
        let gcd = |mut a: u64, mut b: u64| {
            while b != 0 {
                (a, b) = (b, a % b);
            }
            a
        };
        // L/D = q/g and L/q = D/g with g = gcd(D, q): the weights without forming L.
        let g = gcd(period, station_period);
        let weights = (i128::from(station_period / g), i128::from(period / g));
        let phase = key % period;
        let psi = weights
            .0
            .checked_mul(i128::from(key))
            .ok_or_else(|| helix_refusal("the station join's exact arithmetic exceeds its carriers"))?;
        Ok(StationJoinState {
            helix: self.helix.clone(),
            advances: self.advances.clone(),
            period,
            weights,
            bound,
            new_codes: Vec::new(),
            station_of: std::collections::BTreeMap::new(),
            survivors: vec![StationSurvivor {
                tuple: Vec::new(),
                phase,
                psi,
                profile: std::collections::BTreeMap::from([(phase, psi)]),
                digits: self.helix.digits(key),
                ticks: vec![0; self.helix.periods().len()],
            }],
            branched: 0,
        })
    }

    /// **The station join over a whole passage**: the incremental state fed the passage's emissions in
    /// order. A read over a passage that includes the future of a boundary is a retrospective check; a
    /// consumer publishes from the state it carries, at the boundary it has reached.
    pub fn station_join(
        &self,
        key: u64,
        passage: &[usize],
        station: &[i64],
        station_period: u64,
        bound: u64,
    ) -> Result<StationJoin, CompressionError> {
        if passage.len() != station.len() {
            return Err(helix_refusal("a station join reads one station advance per emission"));
        }
        let mut state = self.open_station_join(key, station_period, bound)?;
        for (&code, &s) in passage.iter().zip(station) {
            state.push(code, s)?;
        }
        Ok(state.reading())
    }
}

/// [definition] **The fibre's outcome** at the read set's end: no survivor, one gauge class with
/// every class's advance and label read, or more (a plural fibre, or one class with an advance or
/// label never read, whose fibre is plural in that coordinate).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TransportFibre {
    Empty,
    One(LocatedTransport),
    Plural { classes: usize },
}

/// [definition] **Location by loop closure** (module header): the survivors at the read set's
/// end, the curve of their counts at every observation, and the classes' first-occurrence order.
///
/// [definition; agent-inferred] The survivors are explored depth first along the read set's
/// emissions: each survivor at observation `k` has its successors at `k + 1` (one when its
/// previous class's advance and the class's label are read; a branch over the advance's `ℤ/D` or
/// the label's free cells otherwise). The count at each observation is the number of survivors
/// there, the same count a breadth-first sweep holds, but only one path of the exploration is held
/// at a time.
#[derive(Clone, Debug)]
pub struct TransportLocation {
    helix: CarryHelix,
    family: MoveFamily,
    classes: usize,
    survivors: Vec<Survivor>,
    order: Vec<usize>,
    curve: Vec<SurvivorCount>,
}

impl TransportLocation {
    /// **Locate** over a read set of passages on the helix, `classes` classes; refused unless the
    /// classes fit the receiving cells injectively and every emission is a declared class.
    pub fn locate(
        helix: CarryHelix,
        classes: usize,
        passages: &[Vec<usize>],
    ) -> Result<Self, CompressionError> {
        Self::locate_in(helix, MoveFamily::Translation, classes, passages)
    }

    /// **Locate in a declared move family** ([`MoveFamily`]): [`TransportLocation::locate`] with each class's first
    /// step branching over the family's moves, every multiplier (ascending) and, under each, every advance of
    /// `ℤ/D`. The translation family is [`TransportLocation::locate`] itself, candidate for candidate. A move is
    /// restricted only where the orbit visits it: a class seen at one lift keeps every multiplier whose move
    /// reproduces that transition, so a unit-affine fibre is plural there (the record's `24⁵` count).
    pub fn locate_in(
        helix: CarryHelix,
        family: MoveFamily,
        classes: usize,
        passages: &[Vec<usize>],
    ) -> Result<Self, CompressionError> {
        let mut budget = Budget::unbounded();
        let (location, _) = Self::search(helix, family, classes, passages, &mut budget)?;
        Ok(location)
    }

    /// [definition; agent-inferred, October 11; Codex's bounded-location contract] **Locate within a declared
    /// work ceiling.** The same loop closure as [`TransportLocation::locate`], in the same deterministic order
    /// (the stack's depth-first order, each parent's advances ascending, then its cells ascending), with every
    /// candidate charged before it is formed. A candidate costs the parent's lifts it steps (once per advance) and
    /// `1 +` the stepped lifts it scans for its cell (once per cell); a charge that would pass the ceiling stops the
    /// search, inside a parent's candidates if that is where it falls.
    /// - [`BoundedLocation::Complete`]: no branch remained. Its location equals the unbounded owner's on the same
    ///   read set (survivors, curve, gauge classes, fibre), and its work is exact.
    /// - [`BoundedLocation::Unresolved`]: the ceiling stopped the search, or a counter would overflow. Its counts
    ///   are lower bounds only (an unvisited observation's zero is not an empty prefix), and its witnesses are the
    ///   complete models found so far: each is in the exhaustive fibre, but none is unique, and no first empty
    ///   observation, gauge uniqueness or refusal is asserted.
    ///
    /// A read that needs no candidate (a single emission) is complete under any ceiling, zero included.
    pub fn locate_bounded(
        helix: CarryHelix,
        classes: usize,
        passages: &[Vec<usize>],
        ceiling: u64,
    ) -> Result<BoundedLocation, CompressionError> {
        Self::locate_bounded_in(helix, MoveFamily::Translation, classes, passages, ceiling)
    }

    /// **Locate in a declared move family within a declared work ceiling** ([`TransportLocation::locate_in`],
    /// [`TransportLocation::locate_bounded`]); a move candidate is charged as an advance candidate is.
    pub fn locate_bounded_in(
        helix: CarryHelix,
        family: MoveFamily,
        classes: usize,
        passages: &[Vec<usize>],
        ceiling: u64,
    ) -> Result<BoundedLocation, CompressionError> {
        let mut budget = Budget::within(ceiling);
        let (location, complete) = Self::search(helix, family, classes, passages, &mut budget)?;
        Ok(if complete {
            BoundedLocation::Complete { location, work: budget.work }
        } else {
            let witnesses = location.survivors.iter().map(Survivor::coordinates).collect();
            BoundedLocation::Unresolved { work: budget.work, partial: location.curve, witnesses }
        })
    }

    /// The loop closure under a budget: the location and whether the search completed.
    fn search(
        helix: CarryHelix,
        family: MoveFamily,
        classes: usize,
        passages: &[Vec<usize>],
        budget: &mut Budget,
    ) -> Result<(Self, bool), CompressionError> {
        if classes == 0 || classes as u64 > helix.cells() {
            return Err(helix_refusal(
                "the classes are injective labels of the receiving cells",
            ));
        }
        if let Some(&class) = passages.iter().flatten().find(|&&class| class >= classes) {
            return Err(CompressionError::IndexOutside {
                index: class,
                population: classes,
            });
        }
        let emissions: Vec<(usize, bool)> = passages
            .iter()
            .flat_map(|passage| {
                passage
                    .iter()
                    .enumerate()
                    .map(|(k, &class)| (class, k == 0))
            })
            .collect();
        let mut order = Vec::new();
        for &(class, _) in &emissions {
            if !order.contains(&class) {
                order.push(class);
            }
        }
        let mut location = Self {
            helix,
            family,
            classes,
            survivors: Vec::new(),
            order,
            curve: vec![
                SurvivorCount {
                    survivors: 0,
                    lifts: 0,
                    complete: true,
                };
                emissions.len()
            ],
        };
        let Some(&(first, _)) = emissions.first() else {
            return Ok((location, true));
        };
        // The rotation gauge: the read set's first emission reads the receiving digit 0.
        let cells = location.helix.cells() as usize;
        let mut labels = vec![None; cells];
        labels[0] = Some(first);
        let mut stack = vec![(
            0usize,
            Survivor {
                advances: vec![None; classes],
                multipliers: vec![None; classes],
                labels,
                lifts: location.helix.cell_lifts(0).collect(),
            },
        )];
        budget.work.peak_frontier = 1;
        let mut complete = true;
        while let Some((k, survivor)) = stack.pop() {
            budget.work.popped = budget.work.popped.saturating_add(1);
            let count = &mut location.curve[k];
            count.survivors += 1;
            count.lifts += survivor.lifts.len() as u64;
            count.complete &= survivor.complete(classes);
            if k + 1 == emissions.len() {
                location.survivors.push(survivor);
                continue;
            }
            let (class, starts) = emissions[k + 1];
            let previous = (!starts).then_some(emissions[k].0);
            let finished = location.successors(&survivor, previous, class, budget, |child| stack.push((k + 1, child)));
            budget.work.peak_frontier = budget.work.peak_frontier.max(stack.len());
            if !finished {
                budget.work.stopped_inside_parent = true;
                complete = false;
                break;
            }
        }
        budget.work.remaining_frontier = stack.len();
        if complete {
            location.survivors.sort_by(|a, b| {
                (&a.advances, &a.labels, &a.multipliers).cmp(&(&b.advances, &b.labels, &b.multipliers))
            });
        }
        Ok((location, complete))
    }

    /// **A survivor's successors at the next emission** (module header): its lifts stepped by the
    /// previous class's move (each of the family's moves when unread: every multiplier, ascending, and under it
    /// every advance of `ℤ/D`; every lift at a passage's start), kept in the cell the class is labelled with, or
    /// else in each unlabelled cell with the label read there.
    fn successors(
        &self,
        parent: &Survivor,
        previous: Option<usize>,
        class: usize,
        budget: &mut Budget,
        mut emit: impl FnMut(Survivor),
    ) -> bool {
        let helix = &self.helix;
        let period = helix.period();
        // Each cell candidate is charged `1 +` the lifts it scans before it is formed; false stops the parent.
        let mut place = |advances: &Vec<Option<u64>>, multipliers: &Vec<Option<u64>>, moved: &[u64], budget: &mut Budget| -> bool {
            let mut keep = |cell: u64, labels: Vec<Option<usize>>, budget: &mut Budget| -> bool {
                if !budget.charge(1 + moved.len() as u64) {
                    return false;
                }
                budget.work.candidates = budget.work.candidates.saturating_add(1);
                let lifts: Vec<u64> = moved
                    .iter()
                    .copied()
                    .filter(|&lift| helix.cell(lift) == cell)
                    .collect();
                if lifts.is_empty() {
                    budget.work.rejected = budget.work.rejected.saturating_add(1);
                } else {
                    budget.work.accepted = budget.work.accepted.saturating_add(1);
                    emit(Survivor {
                        advances: advances.clone(),
                        multipliers: multipliers.clone(),
                        labels,
                        lifts,
                    });
                }
                true
            };
            match parent.cell_of(class) {
                Some(cell) => keep(cell, parent.labels.clone(), budget),
                None => {
                    for cell in 0..helix.cells() {
                        if parent.labels[cell as usize].is_none() {
                            let mut labels = parent.labels.clone();
                            labels[cell as usize] = Some(class);
                            if !keep(cell, labels, budget) {
                                return false;
                            }
                        }
                    }
                    true
                }
            }
        };
        match previous {
            None => {
                if !budget.charge(period) {
                    return false;
                }
                let every: Vec<u64> = (0..period).collect();
                place(&parent.advances, &parent.multipliers, &every, budget)
            }
            Some(previous) => {
                let candidates: Vec<(u64, u64)> = match (parent.multipliers[previous], parent.advances[previous]) {
                    (Some(m), Some(a)) => vec![(m, a)],
                    _ => self
                        .family
                        .multipliers(period)
                        .into_iter()
                        .flat_map(|m| (0..period).map(move |a| (m, a)))
                        .collect(),
                };
                for (m, a) in candidates {
                    // Stepping the parent's lifts by the move is charged before it is done.
                    if !budget.charge(parent.lifts.len() as u64) {
                        return false;
                    }
                    let mut moved: Vec<u64> =
                        parent.lifts.iter().map(|&lift| apply_move(period, m, a, lift)).collect();
                    moved.sort_unstable();
                    let mut advances = parent.advances.clone();
                    advances[previous] = Some(a);
                    let mut multipliers = parent.multipliers.clone();
                    multipliers[previous] = Some(m);
                    if !place(&advances, &multipliers, &moved, budget) {
                        return false;
                    }
                }
                true
            }
        }
    }

    /// The observations read.
    pub fn observations(&self) -> u64 {
        self.curve.len() as u64
    }

    /// The survivors at each observation.
    pub fn curve(&self) -> &[SurvivorCount] {
        &self.curve
    }

    /// The classes in their first-occurrence order (the gauge convention's order, label-free).
    pub fn order(&self) -> &[usize] {
        &self.order
    }

    /// **`n*_machine`**: the least observation count from which the survivors are the read set's
    /// final fibre (every survivor complete, and none removed after it); `None` on an empty fibre
    /// or one never complete.
    pub fn located_from(&self) -> Option<u64> {
        let last = self.curve.last()?;
        if !last.complete || last.survivors == 0 {
            return None;
        }
        let unsettled = self
            .curve
            .iter()
            .rposition(|count| !count.complete || count.survivors != last.survivors);
        Some(unsettled.map_or(1, |k| k as u64 + 2))
    }

    /// A survivor's ordering key in the classes' first-occurrence order: each advance (`D` unread),
    /// then each cell's label as its class's first-occurrence rank (`|A|` unread), then each multiplier in the
    /// advances' order (all `1` on the translation family, so its order is the advances' and labels').
    fn ordering(&self, coordinates: &Coordinates) -> (Vec<u64>, Vec<usize>, Vec<u64>) {
        let rank = |class: usize| self.order.iter().position(|&c| c == class).unwrap_or(self.classes);
        let classes: Vec<usize> = self
            .order
            .iter()
            .copied()
            .chain((0..self.classes).filter(|class| !self.order.contains(class)))
            .collect();
        let period = self.helix.period();
        (
            classes.iter().map(|&class| coordinates.advances[class].unwrap_or(period)).collect(),
            coordinates
                .labels
                .iter()
                .map(|label| label.map_or(self.classes, rank))
                .collect(),
            classes.iter().map(|&class| coordinates.multipliers[class].unwrap_or(period)).collect(),
        )
    }

    /// A survivor's gauge class representative: itself or its reflection ([`LocatedTransport::reflected`]'s law on
    /// each read move), whichever orders first.
    fn representative(&self, survivor: &Survivor) -> Coordinates {
        let period = self.helix.period();
        let grain = self.helix.grain();
        let cells = survivor.labels.len();
        let reflected = Coordinates {
            advances: survivor
                .advances
                .iter()
                .zip(&survivor.multipliers)
                .map(|(a, m)| a.map(|a| reflect_move(period, grain, m.unwrap_or(1), a)))
                .collect(),
            labels: (0..cells).map(|c| survivor.labels[(cells - c) % cells]).collect(),
            multipliers: survivor.multipliers.clone(),
        };
        let itself = survivor.coordinates();
        if self.ordering(&reflected) < self.ordering(&itself) {
            reflected
        } else {
            itself
        }
    }

    /// The survivors' distinct gauge classes, each its representative.
    pub fn gauge_classes(&self) -> Vec<Coordinates> {
        let mut classes: Vec<_> = self
            .survivors
            .iter()
            .map(|survivor| self.representative(survivor))
            .collect();
        classes.sort();
        classes.dedup();
        classes
    }

    /// **The fibre's members**: each complete gauge class's representative as a located transport.
    pub fn members(&self) -> Vec<LocatedTransport> {
        self.gauge_classes()
            .into_iter()
            .filter(|class| {
                class.advances.iter().all(Option::is_some)
                    && class.labels.iter().flatten().count() == self.classes
            })
            .filter_map(|class| {
                LocatedTransport::affine(
                    self.helix.clone(),
                    class.multipliers.into_iter().map(|m| m.expect("every move read")).collect(),
                    class.advances.into_iter().map(|a| a.expect("every advance read")).collect(),
                    class.labels,
                )
                .ok()
            })
            .collect()
    }

    /// The declared move family.
    pub fn family(&self) -> MoveFamily {
        self.family
    }

    /// The survivors themselves (each move and the labels, unreduced by the reflection).
    pub fn survivors(&self) -> Vec<Coordinates> {
        self.survivors.iter().map(Survivor::coordinates).collect()
    }

    /// **The fibre at the read set's end** (module header).
    pub fn fibre(&self) -> TransportFibre {
        if self.survivors.is_empty() {
            return TransportFibre::Empty;
        }
        let classes = self.gauge_classes();
        let mut members = self.members();
        if classes.len() == 1 && members.len() == 1 {
            TransportFibre::One(members.remove(0))
        } else {
            TransportFibre::Plural {
                classes: classes.len(),
            }
        }
    }
}

/// **The located transport's ordering in a location's first-occurrence order**, for comparing two
/// located transports up to the reflection gauge: the representative a location would choose.
pub fn gauge_representative(
    location: &TransportLocation,
    transport: &LocatedTransport,
) -> LocatedTransport {
    let survivor = Survivor {
        advances: transport.advances.iter().map(|&a| Some(a)).collect(),
        multipliers: transport.multipliers.iter().map(|&m| Some(m)).collect(),
        labels: transport.labels.clone(),
        lifts: Vec::new(),
    };
    let class = location.representative(&survivor);
    LocatedTransport {
        helix: transport.helix.clone(),
        multipliers: class.multipliers.into_iter().map(|m| m.expect("every move read")).collect(),
        advances: class.advances.into_iter().map(|a| a.expect("every advance read")).collect(),
        labels: class.labels,
    }
}

/// [definition] **The terrain's unicity count** `n_U` (the record's §0.4): the least `n` with
/// `|A|^(n−1) ≥ ⌈D^|A| · d!/(d − |A|)! / (2d)⌉`, `d` the receiving cells: the transport-and-label
/// classes under the dihedral gauge (orbits of at most `2d`) need distinct emission words after the
/// gauge-fixed first emission.
pub fn unicity_count(helix: &CarryHelix, classes: usize) -> u64 {
    let d = helix.cells();
    let mut keys = BigUint::from(helix.period()).pow(classes as u32);
    for taken in 0..classes as u64 {
        keys *= d - taken;
    }
    let orbit = BigUint::from(2 * d);
    let gauge_classes = (&keys + &orbit - BigUint::one()) / orbit;
    let base = BigUint::from(classes as u64);
    let mut words = BigUint::one();
    let mut n = 1;
    while words < gauge_classes {
        words *= &base;
        n += 1;
    }
    n
}

// -------------------------------------------------------------------------------------------
// the navigator's code

/// The permutation index (Lehmer rank) of labels that are a bijection of the classes.
fn label_rank(labels: &[Option<usize>]) -> Option<usize> {
    let m = labels.len();
    let mut left: Vec<usize> = (0..m).collect();
    let mut rank = 0usize;
    for (c, label) in labels.iter().enumerate() {
        let class = (*label)?;
        let digit = left.iter().position(|&l| l == class)?;
        left.remove(digit);
        rank = rank * (m - c) + digit;
    }
    Some(rank)
}

/// The labels of a permutation index.
fn label_unrank(mut rank: usize, m: usize) -> Vec<Option<usize>> {
    let mut digits = vec![0usize; m];
    for c in (0..m).rev() {
        digits[c] = rank % (m - c);
        rank /= m - c;
    }
    let mut left: Vec<usize> = (0..m).collect();
    digits.into_iter().map(|digit| Some(left.remove(digit))).collect()
}

fn factorial(m: usize) -> usize {
    (1..=m).product()
}

/// [definition] **The navigator's code's widths** (module header) over the declared shape.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CodeWidths {
    pub description: u64,
    pub labels: u64,
    pub key: u64,
    pub count: u64,
    pub position: u64,
    pub class: u64,
}

impl CodeWidths {
    /// The widths for a helix, `|A|` classes and `n` cells in all.
    pub fn of(helix: &CarryHelix, classes: usize, cells: usize) -> Self {
        Self {
            description: helix.cells() * bits(helix.period()),
            labels: bits(factorial(classes) as u64),
            key: bits(helix.period()),
            count: bits(cells as u64 + 1),
            position: bits(cells as u64),
            class: bits(classes.saturating_sub(1) as u64),
        }
    }
}

fn shape_refusal(passages: &[Vec<usize>], classes: usize, cells: u64) -> Result<(), CompressionError> {
    if classes as u64 != cells || classes > LABEL_CEILING || classes < 2 {
        return Err(helix_refusal(
            "the navigator's code ranks a bijection of at least two classes within the label ceiling",
        ));
    }
    if passages.iter().flatten().any(|&class| class >= classes) {
        return Err(CompressionError::SymbolOutside);
    }
    Ok(())
}

/// **The residual** (module header): the labels, each passage's key, the patch count and the
/// patches, for any fixed moves (`multipliers` and `advances`, one each per class).
pub fn residual_code(
    helix: &CarryHelix,
    multipliers: &[u64],
    advances: &[u64],
    labels: &[Option<usize>],
    keys: &[u64],
    passages: &[Vec<usize>],
) -> Result<Vec<bool>, CompressionError> {
    let classes = advances.len();
    shape_refusal(passages, classes, helix.cells())?;
    if multipliers.len() != classes {
        return Err(helix_refusal("the residual moves every class once"));
    }
    if keys.len() != passages.len() {
        return Err(CompressionError::Extent {
            what: "a key per passage",
            expected: passages.len(),
            found: keys.len(),
        });
    }
    let rank = label_rank(labels).ok_or(helix_refusal("the code's labels are a bijection"))?;
    let total: usize = passages.iter().map(Vec::len).sum();
    let widths = CodeWidths::of(helix, classes, total);
    let mut code = Vec::new();
    write_index(&mut code, rank, widths.labels);
    for &key in keys {
        write_index(&mut code, (key % helix.period()) as usize, widths.key);
    }
    let mut patches = Vec::new();
    let mut offset = 0;
    for (passage, &key) in passages.iter().zip(keys) {
        for (k, class, predicted) in driven_patches(helix, multipliers, advances, labels, passage, key) {
            let predicted = predicted.expect("a bijection labels every cell");
            let index = if class < predicted { class } else { class - 1 };
            patches.push((offset + k, index));
        }
        offset += passage.len();
    }
    write_index(&mut code, patches.len(), widths.count);
    for (position, index) in patches {
        write_index(&mut code, position, widths.position);
        write_index(&mut code, index, widths.class);
    }
    Ok(code)
}

/// **Read the residual back**: the passages of the declared lengths regenerated by stepping the
/// lift by each decoded class's move. Refused on a truncated or trailing code.
pub fn read_residual(
    helix: &CarryHelix,
    multipliers: &[u64],
    advances: &[u64],
    code: &mut impl Iterator<Item = bool>,
    lengths: &[usize],
) -> Result<Vec<Vec<usize>>, CompressionError> {
    let classes = advances.len();
    let total: usize = lengths.iter().sum();
    let widths = CodeWidths::of(helix, classes, total);
    let labels = label_unrank(read_index(code, widths.labels, factorial(classes))?, classes);
    let period = usize::try_from(helix.period()).expect("a period fits");
    let keys = lengths
        .iter()
        .map(|_| read_index(code, widths.key, period).map(|key| key as u64))
        .collect::<Result<Vec<_>, _>>()?;
    let count = read_index(code, widths.count, total + 1)?;
    let mut patches = Vec::with_capacity(count);
    for _ in 0..count {
        let position = read_index(code, widths.position, total.max(1))?;
        let index = read_index(code, widths.class, classes - 1)?;
        patches.push((position, index));
    }
    let mut patches = patches.into_iter().peekable();
    let mut offset = 0;
    let passages = lengths
        .iter()
        .zip(&keys)
        .map(|(&length, &key)| {
            let mut lift = key;
            let passage = (0..length)
                .map(|k| {
                    let predicted =
                        labels[helix.cell(lift) as usize].expect("a bijection labels every cell");
                    let class = match patches.peek() {
                        Some(&(position, index)) if position == offset + k => {
                            patches.next();
                            if index < predicted { index } else { index + 1 }
                        }
                        _ => predicted,
                    };
                    lift = apply_move(helix.period(), multipliers[class], advances[class], lift);
                    class
                })
                .collect();
            offset += length;
            passage
        })
        .collect();
    if code.next().is_some() {
        return Err(CompressionError::TrailingCode);
    }
    Ok(passages)
}

/// **The located navigator's code** (module header): the transport per receiving cell, then the
/// residual; keys are each passage's least key with the fewest patches.
pub fn located_code(
    located: &LocatedTransport,
    passages: &[Vec<usize>],
) -> Result<Vec<bool>, CompressionError> {
    located_code_in(located, MoveFamily::Translation, passages)
}

/// **The located navigator's code in a declared move family**: [`located_code`], each cell's move written as its
/// advance in `⌈log₂ D⌉` bits and then, on the unit-affine family, its multiplier's index among the units (ascending)
/// in `⌈log₂ φ(D)⌉` bits. Refused when a move lies outside the family.
pub fn located_code_in(
    located: &LocatedTransport,
    family: MoveFamily,
    passages: &[Vec<usize>],
) -> Result<Vec<bool>, CompressionError> {
    let helix = &located.helix;
    shape_refusal(passages, located.classes(), helix.cells())?;
    let widths = CodeWidths::of(helix, located.classes(), 1);
    let units = family.multipliers(helix.period());
    let mut code = Vec::new();
    for label in &located.labels {
        let class = label.ok_or(helix_refusal("the code's labels are a bijection"))?;
        write_index(&mut code, located.advances[class] as usize, widths.key);
        let index = units
            .iter()
            .position(|&m| m == located.multipliers[class])
            .ok_or(helix_refusal("the code's moves lie in its declared family"))?;
        if family == MoveFamily::UnitAffine {
            write_index(&mut code, index, bits(units.len() as u64));
        }
    }
    let keys: Vec<u64> = passages
        .iter()
        .map(|passage| {
            (0..helix.period())
                .min_by_key(|&key| located.patches(passage, key))
                .expect("a helix has a lift")
        })
        .collect();
    code.extend(residual_code(helix, &located.multipliers, &located.advances, &located.labels, &keys, passages)?);
    Ok(code)
}

/// **Read the located navigator's code back** over the declared classes and passage lengths.
pub fn read_located(
    helix: &CarryHelix,
    classes: usize,
    code: &[bool],
    lengths: &[usize],
) -> Result<Vec<Vec<usize>>, CompressionError> {
    read_located_in(helix, MoveFamily::Translation, classes, code, lengths)
}

/// **Read the located navigator's code back in a declared move family** ([`located_code_in`]).
pub fn read_located_in(
    helix: &CarryHelix,
    family: MoveFamily,
    classes: usize,
    code: &[bool],
    lengths: &[usize],
) -> Result<Vec<Vec<usize>>, CompressionError> {
    let widths = CodeWidths::of(helix, classes, 1);
    let mut bits_read = code.iter().copied();
    let period = usize::try_from(helix.period()).expect("a period fits");
    let units = family.multipliers(helix.period());
    let per_cell = (0..helix.cells())
        .map(|_| {
            let advance = read_index(&mut bits_read, widths.key, period)? as u64;
            let multiplier = match family {
                MoveFamily::Translation => 1,
                MoveFamily::UnitAffine => units[read_index(&mut bits_read, bits(units.len() as u64), units.len())?],
            };
            Ok((multiplier, advance))
        })
        .collect::<Result<Vec<_>, CompressionError>>()?;
    // The residual's labels come next; the transport per class is read through them.
    let label_bits = CodeWidths::of(helix, classes, 1).labels;
    let rest: Vec<bool> = bits_read.collect();
    let labels = label_unrank(
        read_index(&mut rest.iter().copied(), label_bits, factorial(classes))?,
        classes,
    );
    let mut advances = vec![0; classes];
    let mut multipliers = vec![1; classes];
    for (cell, label) in labels.iter().enumerate() {
        let class = label.expect("a bijection");
        (multipliers[class], advances[class]) = per_cell[cell];
    }
    read_residual(helix, &multipliers, &advances, &mut rest.into_iter(), lengths)
}

// -------------------------------------------------------------------------------------------
// repair through the located navigator

/// [definition] **A lift restriction** (module header): each cell's lift family at the fixed
/// point, the joint fibre (the keys whose orbit meets every intact cell), and each cell's class
/// family with its certificate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LiftRestriction {
    families: Vec<Vec<u64>>,
    keys: Vec<u64>,
    classes: Vec<Vec<usize>>,
    certified: Vec<bool>,
    damaged: Vec<Option<usize>>,
    sweeps: usize,
}

impl LocatedTransport {
    /// **Restrict a damaged passage's lift families from both sides** (module header). Refused
    /// when a family empties (the navigator does not fit the passage) or a class lies outside the
    /// declared classes.
    pub fn restrict(&self, damaged: &[Option<usize>]) -> Result<LiftRestriction, CompressionError> {
        let period = self.helix.period();
        if let Some(&class) = damaged.iter().flatten().find(|&&c| c >= self.classes()) {
            return Err(CompressionError::IndexOutside {
                index: class,
                population: self.classes(),
            });
        }
        let admits = |t: usize, lift: u64| match damaged[t] {
            Some(class) => self.emit(lift) == Some(class),
            None => self.emit(lift).is_some(),
        };
        let mut families: Vec<Vec<u64>> = (0..damaged.len())
            .map(|t| (0..period).filter(|&l| admits(t, l)).collect())
            .collect();
        let mut sweeps = 0;
        loop {
            sweeps += 1;
            let mut changed = false;
            for t in 0..damaged.len().saturating_sub(1) {
                let image: Vec<u64> = families[t].iter().filter_map(|&l| self.step(l)).collect();
                let before = families[t + 1].len();
                families[t + 1].retain(|l| image.contains(l));
                changed |= families[t + 1].len() != before;
            }
            for t in (0..damaged.len().saturating_sub(1)).rev() {
                let (here, after) = families.split_at_mut(t + 1);
                let before = here[t].len();
                here[t].retain(|&l| self.step(l).is_some_and(|next| after[0].contains(&next)));
                changed |= here[t].len() != before;
            }
            if let Some(cell) = families.iter().position(Vec::is_empty) {
                return Err(CompressionError::Contradicted { cell });
            }
            if !changed {
                break;
            }
        }
        // The joint fibre: the keys whose orbit meets every intact cell.
        let orbit = |key: u64| -> Option<Vec<u64>> {
            let mut lift = key;
            let mut lifts = Vec::with_capacity(damaged.len());
            for t in 0..damaged.len() {
                if !admits(t, lift) {
                    return None;
                }
                lifts.push(lift);
                if t + 1 < damaged.len() {
                    lift = self.step(lift)?;
                }
            }
            Some(lifts)
        };
        let orbits: Vec<(u64, Vec<u64>)> = (0..period)
            .filter_map(|key| orbit(key).map(|lifts| (key, lifts)))
            .collect();
        let keys = orbits.iter().map(|(key, _)| *key).collect();
        let certified = (0..damaged.len())
            .map(|t| {
                let mut support: Vec<u64> = orbits.iter().map(|(_, lifts)| lifts[t]).collect();
                support.sort_unstable();
                support.dedup();
                support == families[t]
            })
            .collect();
        let classes = families
            .iter()
            .map(|family| {
                let mut classes: Vec<usize> = family.iter().filter_map(|&l| self.emit(l)).collect();
                classes.sort_unstable();
                classes.dedup();
                classes
            })
            .collect();
        Ok(LiftRestriction {
            families,
            keys,
            classes,
            certified,
            damaged: damaged.to_vec(),
            sweeps,
        })
    }
}

impl LiftRestriction {
    /// Each cell's lift family at the fixed point.
    pub fn families(&self) -> &[Vec<u64>] {
        &self.families
    }

    /// The joint fibre: the keys whose orbit meets every intact cell.
    pub fn keys(&self) -> &[u64] {
        &self.keys
    }

    /// Each cell's class family.
    pub fn classes(&self) -> &[Vec<usize>] {
        &self.classes
    }

    /// Whether each cell's family is the joint fibre's projection.
    pub fn certified(&self) -> &[bool] {
        &self.certified
    }

    /// The sweeps run to the fixed point.
    pub fn sweeps(&self) -> usize {
        self.sweeps
    }

    /// **The release** (module header): each erased cell decided at tolerance zero.
    pub fn release(&self) -> Result<Vec<CellRelease>, CompressionError> {
        (0..self.families.len())
            .map(|t| match self.damaged[t] {
                Some(class) => Ok(CellRelease::Intact(class)),
                None => decide(t, &self.classes[t], self.certified[t]),
            })
            .collect()
    }
}

/// [definition; agent-inferred] **A restriction through a fibre** (module header): every member
/// of a plural fibre restricts the passage; a member whose restriction empties a family is refused
/// by the passage and leaves; each cell's class family is the union of the members' families (the
/// joint fibre over the members and their keys), certified when every member's is.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FibreRestriction {
    kept: usize,
    refused: usize,
    classes: Vec<Vec<usize>>,
    certified: Vec<bool>,
    damaged: Vec<Option<usize>>,
}

/// **Restrict a damaged passage through every member of a fibre** (the type's header). Refused when
/// the fibre is empty or every member is refused by the passage.
pub fn restrict_fibre(
    members: &[LocatedTransport],
    damaged: &[Option<usize>],
) -> Result<FibreRestriction, CompressionError> {
    let mut classes: Vec<Vec<usize>> = vec![Vec::new(); damaged.len()];
    let mut certified = vec![true; damaged.len()];
    let (mut kept, mut refused, mut refusal) = (0, 0, None);
    for member in members {
        match member.restrict(damaged) {
            Ok(restriction) => {
                kept += 1;
                for t in 0..damaged.len() {
                    classes[t].extend(&restriction.classes[t]);
                    certified[t] &= restriction.certified[t];
                }
            }
            Err(error @ CompressionError::Contradicted { .. }) => {
                refused += 1;
                refusal.get_or_insert(error);
            }
            Err(other) => return Err(other),
        }
    }
    if kept == 0 {
        return Err(refusal.unwrap_or(CompressionError::EmptyFamily { what: "fibre" }));
    }
    for family in &mut classes {
        family.sort_unstable();
        family.dedup();
    }
    Ok(FibreRestriction {
        kept,
        refused,
        classes,
        certified,
        damaged: damaged.to_vec(),
    })
}

impl FibreRestriction {
    /// The members kept and the members the passage refused.
    pub fn members(&self) -> (usize, usize) {
        (self.kept, self.refused)
    }

    /// Each cell's class family over the fibre.
    pub fn classes(&self) -> &[Vec<usize>] {
        &self.classes
    }

    /// Whether every kept member's family is its joint fibre's projection at each cell.
    pub fn certified(&self) -> &[bool] {
        &self.certified
    }

    /// **The release** (module header): each erased cell decided at tolerance zero on its class
    /// family over the fibre.
    pub fn release(&self) -> Result<Vec<CellRelease>, CompressionError> {
        (0..self.classes.len())
            .map(|t| match self.damaged[t] {
                Some(class) => Ok(CellRelease::Intact(class)),
                None => decide(t, &self.classes[t], self.certified[t]),
            })
            .collect()
    }
}

fn first_held(releases: &[CellRelease]) -> Option<(usize, Vec<usize>)> {
    releases.iter().enumerate().find_map(|(t, release)| match release {
        CellRelease::Held(family) => Some((t, family.clone())),
        _ => None,
    })
}

/// **The repair's residual** (module header): while a cell is held, the truth's index in the first
/// held family over the fibre in `⌈log₂ |F_t|⌉` bits, that cell pinned and the restriction re-run.
pub fn lift_residual(
    members: &[LocatedTransport],
    damaged: &[Option<usize>],
    truth: &[usize],
) -> Result<Vec<bool>, CompressionError> {
    let mut cells = damaged.to_vec();
    let mut code = Vec::new();
    while let Some((t, family)) = first_held(&restrict_fibre(members, &cells)?.release()?) {
        let index = family
            .iter()
            .position(|&class| class == truth[t])
            .ok_or(CompressionError::Contradicted { cell: t })?;
        write_index(&mut code, index, bits(family.len() as u64));
        cells[t] = Some(truth[t]);
    }
    Ok(code)
}

/// **Reopen a damaged passage** from its residual, by the same restriction through the fibre.
pub fn lift_reopen(
    members: &[LocatedTransport],
    damaged: &[Option<usize>],
    code: &[bool],
) -> Result<Vec<usize>, CompressionError> {
    let mut cells = damaged.to_vec();
    let mut bits_read = code.iter().copied();
    loop {
        let releases = restrict_fibre(members, &cells)?.release()?;
        match first_held(&releases) {
            Some((t, family)) => {
                let index = read_index(&mut bits_read, bits(family.len() as u64), family.len())?;
                cells[t] = Some(family[index]);
            }
            None => {
                if bits_read.next().is_some() {
                    return Err(CompressionError::TrailingCode);
                }
                return Ok(releases
                    .iter()
                    .map(|release| release.class().expect("no cell is held"))
                    .collect());
            }
        }
    }
}

#[cfg(test)]
mod tests;
