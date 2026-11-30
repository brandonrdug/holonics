//! [definition; the lead, November 29 (its interface of 23:29 UTC); the gate's law of the division record §10 (Lean `HNN/CarryRenewal`);
//! the asker's weight of November 30 (Lean `HNN/AskerWeight`); the gate's read of the charge it holds, November 30 (Lean
//! `HNN/HeldCharge`); `agent-inferred` in its grains, its founding's scale, its held tick and its refusals] **The unit bank: circles
//! charged by the level's closed units through a gate set by their content and by the charges the bank holds, read into her face at
//! the weight each place asks with**. Each closed epoch of the level's cut drives a few circles with its own rows, read at its word's
//! residues on the unit store's two rings whether the store holds it as a unit or not; a circle keeps the share `g` of its charge that
//! the closing unit's content and the circles' charges set together, and the charge after the epoch before a place's own joins her
//! face there by a product, each circle at the weight the place's own density sets.
//!
//! ```text
//! drive    w(u_e) = D₀[r₀(e)] + D₁[r₁(e)]                     the closed epoch's rows at its word's residues, on 2^(−24); ŵ its read on 2^(−16)
//! gate     ℓ_c(e) = release(A_c · ŵ(u_e) + H_c · Q̂(e − 1), 24) + ℓ_b,c   on 2^(−16) bits, Q̂ every circle's charge;  d = d₀ 2^ℓ, the carry's leak chart;  g = 1/(1 + d) on 2^(−30)
//! charge   Q_c(e) = g_c(e) Q_c(e − 1) + (1 − g_c(e)) w(u_e)   on 2^(−24), Q_c(−1) = 0; an epoch that spells no word is a held tick (g = 1)
//! asker    m_c(t) = release(a_c · p̂_her(t, ·), 24) + b_c      on 2^(−16) bits, p̂ her own density at the place on 2^(−16);  φ_c(t) = 2^m_c(t) on 2^(−30)
//! read     Q̂ = Q on 2^(−16);  z(t, x) = release(Σ_c φ_c(t) · R_c[x] · Q̂_c(e − 1), 54)   at a place t of epoch e, on 2^(−16) bits; zero in the first epoch
//! join     p(x) = p_her(x) 2^z(t, x) / Z
//! covector the joined face p − q at each compared place;  R_c's Σ_t φ_c(t) (p − q)_t ⊗ Q̂_c(e − 1);  the charge's
//!          U_c(e) = R_cᵀ Σ_t φ_c(t) (p − q)_t + g_c(e + 1) U_c(e + 1) + release(Σ_c′ δℓ_c′(e + 1) H_c′[c], 24), the last what the
//!          next epoch's gates read of it;
//!          the asker's δm_c(t) = ln 2 · φ_c(t) · Σ_x (p − q)_t(x) z_c(e, x), z_c the circle's own part of the exponent, into b_c and,
//!          with p̂_her(t, ·), into a_c;
//!          the gate's δℓ_c(e) = ln 2 · g (1 − g) · ⟨U_c(e), ŵ(u_e) − Q̂_c(e − 1)⟩ into ℓ_b,c, with ŵ into A_c and with Q̂(e − 1) into H_c;
//!          the drive's δw(e) = Σ_c ((1 − g_c) U_c(e) + δℓ_c A_c) into both rings' rows at the epoch's residues
//! ```
//!
//! Unrolled, a circle's charge is `Q(T) = Σ_h (1 − g_h) Π_(h<s≤T) g_s · w(u_h)` (Lean `charge_closed`, `stick_breaking`): a share of every
//! closed unit behind it, set by each unit's own content, the most recent setter first. A unit that sets (`g` near zero) is held whole
//! until the next that sets; a unit that passes (`g` near one) leaves the charge and its covector as they stood (`held_tick`).
//!
//! Why each epoch's own residues, held or not: on the sentence world 37 in 100 closed epochs were held by no unit and read as one row
//! (the lead's rulers of November 29, on 1,600 records whose binding stood at 4.16 bits). Why the gate reads the unit's content: on
//! those records a fixed hazard removed at most 1.70 bits whatever rows it was handed, a gate that sets at the head noun 3.24, and a
//! gate on the clock of her news no more than a fixed hazard's (1.32 and 1.49 bits against 1.43 and 1.45).
//! Why the asker's weight: without it the exponent `R[x] · Q̂(e − 1)` is one vector for every place of an epoch, and an epoch is a
//! word with its closing space, so the readout holds the next unit's bag of symbols and nothing says which place asks. Read on 400
//! held sentence records at two states of one arm (November 30), the bank removed 90 and 39 bits at the verbs' 8,674 places and added
//! 894 and 611 at the subjects' 46,226, at a word's first symbol, its closing space and the equals sign; one strength for both kinds
//! of place keeps the share `f b/(f b + (1 − f) c)` of what a weight a place takes (Lean `one_strength_keeps_a_share`).
//! Why the gate reads the charges the bank holds: a gate of the unit's content alone takes a word alike wherever it stands, so the
//! last taken unit before a place is what the place reads, and of two units taken alike the first holds no more than a quarter of
//! the charge (Lean `first_le_quarter`). Read on 1,600 sentence records at four states of two arms (November 30; receipts
//! `2026-11-30_gate_by_word`): the third circle took seven words whole (every whole-word form of the four nouns whose verb her own
//! face missed) at the same share as a sentence's head and as a later noun, and on the 247 records whose head it had shut and where
//! one of the seven stood between, the bank moved the written letter's log odds by −0.43 bits, and by −0.59 under the asker's
//! weight; the weight lowered the seven's take from 0.64 to 0.49, because a reading twice as strong costs twice as much where the
//! wrong unit set it. What tells the two places apart stands in the charges: a least-squares read of whether a noun's epoch is its
//! sentence's head or a later noun, fitted on the even records and read on the odd, places 51 in 100 from the noun's own word, 68 to
//! 75 with the charge of the gate's own circle and 93 with every circle's (872 epochs at each of two states). With `H`, what the
//! bank holds is an operand of whether a circle takes: a circle can keep its first setter against the next and take again at a unit
//! that ends the span. Nothing here says which: `H` is founded at zero and located by its covector.
//! Why the founding: `R = 0`, so every face is hers and the join costs nothing; `D` is drawn, so `R`'s covector is live at once;
//! `A = 0`, so the circles open at fixed hazards an octave apart, `1 − g = 2^(−(c + 1))` a closed unit; `a = b = 0`, so every place
//! asks with the weight one and the bank is the bank without the weight, bit for bit; `H = 0`, so a gate reads its unit alone and the
//! bank is the bank without it, bit for bit.
//!
//! Her density enters the asker's read as an operand: no covector returns to her face through it (`agent-inferred`: her face's own
//! covector is the joined row, and the term left out is of the second order in the readout).
//!
//! The covector's grains are the deposit's ([`on_step_grain`]): the material's blocks (`D`, `A`, `R`, `a`, `H`) on `2^(−40)`, as a matrix's
//! `Σ δz x`, and the biases `ℓ_b` and `b` on `2^(−24)`. `D` enters `w` with the coefficient one, so its covector is `δw` raised to that
//! grain.

use super::unit_face::{dot, sums_narrow};
use super::unit_join::pow2;
use super::units::Units;
use super::*;
use crate::carry::{GAMMA_BITS, carry_friction};

/// The bank's circles: four (the lead, November 29), their founded hazards `1/2`, `1/4`, `1/8` and `1/16` a closed unit
/// ([`bank_founding`]), so the founded reaches run from two closed units to sixteen, an octave a circle. The count's reason is
/// `agent-inferred`: the lead's interface gives the four hazards and no read that sized them.
pub const BANK_CIRCLES: usize = 4;

/// The residues of a closed epoch that spells no word (a class outside the alphabet, or no symbol): its tick is held
/// ([`strand_bank`]).
pub const UNSPELLED: [usize; 2] = [usize::MAX; 2];

/// The founding draws' seed: the octets of the level's word for the bank, `unitbank`.
const BANK_DRAW: u64 = u64::from_be_bytes(*b"unitbank");

/// The bank's blocks in the level's glue: the drive rows `D₀`, `D₁` (`p_i × w`, on the material's grain), the gate's weights `A`
/// (`C × w`, the material's), its biases `ℓ_b` (`C`, on the faces'), the readout `R` (`alphabet × C·w`, the material's) and the
/// asker's weights `a` (`C × alphabet`, the material's) with their biases `b` (`C`, on the faces'), and last the gate's weights on
/// the charges the bank holds, `H` (`C × C·w`, the material's: a gate's row, a circle's charge after a circle's).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BankOffsets {
    pub drive: [usize; 2],
    pub gate_w: usize,
    pub gate_b: usize,
    pub read: usize,
    pub ask_w: usize,
    pub ask_b: usize,
    pub gate_q: usize,
    pub end: usize,
}

/// The bank's length in the glue for rings `periods`, a drive of `w` words and an alphabet of `alphabet` symbols.
pub fn bank_len(periods: [usize; 2], w: usize, alphabet: usize) -> usize {
    (periods[0] + periods[1]) * w + BANK_CIRCLES * w + BANK_CIRCLES + alphabet * BANK_CIRCLES * w + BANK_CIRCLES * alphabet + BANK_CIRCLES + BANK_CIRCLES * BANK_CIRCLES * w
}

/// Each family's fan-in, in the order of [`BankOffsets::families`]: a drive row's entry and a bias enter one sum alone, a gate's
/// weight a sum of `w` terms and a readout's a sum of `C·w`; an asker's weight enters a mean under her density, whose shares sum to
/// one, so it stands as one term; a gate's weight on the charges enters a sum of `C·w` terms, as a readout's does.
pub fn bank_fan_ins(w: usize) -> Vec<u64> {
    vec![1, 1, w as u64, 1, (BANK_CIRCLES * w) as u64, 1, 1, (BANK_CIRCLES * w) as u64]
}

impl BankOffsets {
    /// The blocks laid from `base`.
    pub fn at(base: usize, periods: [usize; 2], w: usize, alphabet: usize) -> Self {
        let d1 = base + periods[0] * w;
        let gate_w = d1 + periods[1] * w;
        let gate_b = gate_w + BANK_CIRCLES * w;
        let read = gate_b + BANK_CIRCLES;
        let ask_w = read + alphabet * BANK_CIRCLES * w;
        let ask_b = ask_w + BANK_CIRCLES * alphabet;
        let gate_q = ask_b + BANK_CIRCLES;
        Self { drive: [base, d1], gate_w, gate_b, read, ask_w, ask_b, gate_q, end: gate_q + BANK_CIRCLES * BANK_CIRCLES * w }
    }

    /// Its families, `(start, len, grain)`, for the deposit: `D₀`, `D₁`, `A`, `ℓ_b`, `R`, `a`, `b`, `H`.
    pub fn families(&self, periods: [usize; 2], w: usize, alphabet: usize, glue_at: usize) -> Vec<(usize, usize, u32)> {
        vec![
            (glue_at + self.drive[0], periods[0] * w, MATERIAL_BITS),
            (glue_at + self.drive[1], periods[1] * w, MATERIAL_BITS),
            (glue_at + self.gate_w, BANK_CIRCLES * w, MATERIAL_BITS),
            (glue_at + self.gate_b, BANK_CIRCLES, FACE_BITS),
            (glue_at + self.read, alphabet * BANK_CIRCLES * w, MATERIAL_BITS),
            (glue_at + self.ask_w, BANK_CIRCLES * alphabet, MATERIAL_BITS),
            (glue_at + self.ask_b, BANK_CIRCLES, FACE_BITS),
            (glue_at + self.gate_q, BANK_CIRCLES * BANK_CIRCLES * w, MATERIAL_BITS),
        ]
    }
}

/// One round of the draws' mixing: a fold of the word's high half into its low, then a product by an odd word, twice, then a fold
/// (the finalizer of a multiplicative hash; its two odd words are that finalizer's). A word that differs in one bit differs in about
/// half its bits after it, so the draws of neighbouring columns share no progression.
fn mix(mut h: u64) -> u64 {
    let fold = u32::BITS + 1;
    for odd in [0xff51_afd7_ed55_8ccdu64, 0xc4ce_b9fe_1a85_ec53] {
        h ^= h >> fold;
        h = h.wrapping_mul(odd);
    }
    h ^ (h >> fold)
}

/// A founded drive entry's draw: a 32-bit word mixed from its ring, its residue and its column under the bank's seed.
fn drive_draw(ring: usize, residue: usize, column: usize) -> i32 {
    let h = [ring, residue, column].iter().fold(BANK_DRAW, |h, &v| mix(h ^ v as u64));
    (h >> u32::BITS) as u32 as i32
}

/// A circle's founded leak read on `2^(−16)` bits: on the carry's leak chart `d = d₀ 2^ℓ` with `g = 1/(1 + d)`, the hazard
/// `1 − g = 2^(−(c + 1))` is `d = 1/(2^(c + 1) − 1)`, so `ℓ_b,c = log₂ (1/d₀) − log₂ (2^(c + 1) − 1)` with `1/d₀ = NEAR − 2`
/// ([`CARRY_LEAK_FOUNDING`]), each logarithm read as a share's code and their difference released once to the faces' grain.
fn founded_leak(c: usize) -> i32 {
    let code = face_code(1, (NEAR - 2) as u128) - face_code(1, (1u128 << (c + 1)) - 1);
    release(code as i128, READ_BITS - FACE_BITS) as i32
}

/// [definition; the lead, November 29; its scale `agent-inferred`] **The bank at its founding**, [`bank_len`] words from its own base:
/// `D` drawn uniform on `±√(3/2)` at the material's grain from a seeded mix of each entry's ring, residue and column
/// ([`drive_draw`]), as the carry's turn rows are drawn from their keys, so each coordinate of `w(u) = D₀[r₀] + D₁[r₁]` opens at unit
/// power; `A = 0`; `ℓ_b` at the hazards `2^(−(c + 1))` ([`founded_leak`]); `R = 0`; `a = b = 0`, the weight one at every place;
/// `H = 0`, a gate that reads its unit alone.
pub fn bank_founding(periods: [usize; 2], w: usize, alphabet: usize) -> Vec<i32> {
    let off = BankOffsets::at(0, periods, w, alphabet);
    let mut out = vec![0i32; off.end];
    let root = ((3u128 << (2 * MATERIAL_BITS)) / 2).isqrt() as i128;
    for (i, &p) in periods.iter().enumerate() {
        for (n, v) in out[off.drive[i]..off.drive[i] + p * w].iter_mut().enumerate() {
            // a draw under 2^31 in magnitude by a root under 2^25, released 31 bits: under 2^25
            *v = ((drive_draw(i, n / w, n % w) as i128 * root) >> (i32::BITS - 1)) as i32;
        }
    }
    for (c, v) in out[off.gate_b..off.read].iter_mut().enumerate() {
        *v = founded_leak(c);
    }
    out
}

/// [definition] **Each closed epoch's residues on the store's two rings** ([module](self)): the epochs of `known` cut at `anchors`
/// (epoch `e` the symbols `anchors[e]..anchors[e + 1]`; the last run, open at the row's end, is not closed), each spelled by the
/// store's own word (`w ← w A + a`, oldest symbol first, wrapping as the store's does) and read at `w mod p_i`, whether the store
/// holds the run as a unit or not. [`UNSPELLED`] where the run holds a class outside the alphabet or no symbol. The alphabet is the
/// word's base, which the store does not hold.
pub fn epoch_residues(units: &Units, known: &[usize], anchors: &[usize], alphabet: usize) -> Vec<[usize; 2]> {
    anchors
        .windows(2)
        .map(|a| {
            let Some(run) = known.get(a[0]..a[1]).filter(|run| !run.is_empty() && run.iter().all(|&c| c < alphabet)) else { return UNSPELLED };
            let word = run.iter().fold(0u128, |w, &c| w.wrapping_mul(alphabet as u128).wrapping_add(c as u128));
            units.periods.map(|p| (word % p as u128) as usize)
        })
        .collect()
}

/// A strand's bank ([module](self)), one entry a known place, each `None` where her own face stands (the first epoch's places, a
/// place that carries no face, and every place whose exponents are the same at every letter, as they are at the founding): the
/// joined face, the joined face's covector against the target (`p − q` on `2^(−24)`, where a target is compared) and that target's
/// joined share `(mass, total)`; and the bank block's covector `g` ([`BankCovector`]; empty where the strand's was summed into a
/// caller's, [`strand_bank_into`]), each family on its deposit's grain (the material's on `2^(−40)`, the biases' on `2^(−24)`).
#[derive(Clone, Debug, Default)]
pub struct StrandBank {
    pub faces: Vec<Option<TowerFace>>,
    pub rows: Vec<Option<Vec<i64>>>,
    pub share: Vec<Option<(u128, u128)>>,
    pub g: BankCovector,
}

/// [realization; the run-time thread, November 30] **The bank's covector over a strand, or over a sum of strands, held as what a
/// strand writes**: the drive's part as the rows its spelled epochs return to (`rows`, each a row's first entry from the bank's own
/// base, and `drive`, `w` words a row; a row stands once for each epoch that returned to it) and the blocks after the drive whole
/// (`rest`, from `rest_at`). [`Self::dense`] is the vector [`bank_len`] long, `g[k]` the glue's entry `off.drive[0] + k`. The sums
/// are of integers on one grain with no release between them, so a sum of strands' covectors is the same in any order and in either
/// form. Reason (the line's bank, November 30): the drive's rows on two rings of 4,093 and 4,091 residues are 523,776 of the bank's
/// 591,884 entries, and a strand of a dozen epochs writes 1,536 of them; a section's 400 strands each returned a vector of 9.5 MB,
/// summed entry by entry on one thread into the run's covector (receipts `2026-11-30_bank_rows`).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct BankCovector {
    pub rows: Vec<usize>,
    pub drive: Vec<i128>,
    pub rest: Vec<i128>,
    pub rest_at: usize,
    pub w: usize,
}

impl BankCovector {
    /// The covector of the bank laid at `off` with a drive of `w` words, at zero.
    pub fn of(off: &BankOffsets, w: usize) -> Self {
        Self { rows: Vec::new(), drive: Vec::new(), rest: vec![0; off.end.saturating_sub(off.gate_w)], rest_at: off.gate_w.saturating_sub(off.drive[0]), w }
    }

    /// The bank's entries: the drive's and the rest's.
    pub fn len(&self) -> usize {
        self.rest_at + self.rest.len()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// The covector added into `g`, whose first entry is the bank's own base.
    pub fn add_into(&self, g: &mut [i128]) {
        for (&row, vals) in self.rows.iter().zip(self.drive.chunks_exact(self.w.max(1))) {
            for (gv, &v) in g[row..row + self.w].iter_mut().zip(vals) {
                *gv += v;
            }
        }
        for (gv, &v) in g[self.rest_at..].iter_mut().zip(&self.rest) {
            *gv += v;
        }
    }

    /// The covector whole, [`bank_len`] long from the bank's own base.
    pub fn dense(&self) -> Vec<i128> {
        let mut g = vec![0i128; self.len()];
        self.add_into(&mut g);
        g
    }
}

/// [definition] **A circle's kept share** `g = 1/(1 + d)` on `2^(−30)` from its leak read `ℓ` on `2^(−16)` bits, `d = d₀ 2^ℓ` on the
/// carry's leak chart ([`carry_friction`], which refuses, typed, a read past its carrier): `2^16 2^30 / (2^16 + d)` by one division to
/// the nearest. The chart keeps a grain of friction, so `1 − g` is at least `2^(−16)`: no circle holds without loss.
pub(crate) fn bank_keep(field: &Constitution, l: i64) -> Result<i64> {
    let (d, _, _) = carry_friction(&field.exponential, i128::from(l))?;
    let one = 1i128 << FACE_BITS;
    fit64(div_nearest(one << GAMMA_BITS, one + d))
}

/// The bank's forward over a strand's closed epochs: whether each spells a word, its drive's read `ŵ` (`w` words on `2^(−16)`), each
/// circle's kept share there (on `2^(−30)`) and the charges' read `Q̂` after it (`C·w` words on `2^(−16)`, a circle after a circle).
pub(crate) struct BankCharges {
    pub(crate) spelled: Vec<bool>,
    pub(crate) drive: Vec<i32>,
    pub(crate) keep: Vec<i64>,
    pub(crate) read: Vec<i32>,
}

/// [definition] **The charges along a strand** ([module](self)): the drive, the gate and the charge at each closed epoch, from the
/// epochs' `residues`. A gate reads its unit's drive and the read of the charges every circle holds before the unit (nothing before
/// the first), the two sums released once. A charge is a mean of the drives behind it, so it stands within the largest drive, and a
/// drive within two rows' words (`2^32` on `2^(−24)`): each read fits its 32-bit word, which is checked and never assumed.
pub(crate) fn bank_charges(field: &Constitution, glue: &[i32], off: &BankOffsets, w: usize, residues: &[[usize; 2]]) -> Result<BankCharges> {
    let cw = BANK_CIRCLES * w;
    let periods = [(off.drive[1] - off.drive[0]) / w.max(1), (off.gate_w - off.drive[1]) / w.max(1)];
    let epochs = residues.len();
    let mut out = BankCharges { spelled: vec![false; epochs], drive: vec![0; epochs * w], keep: vec![0; epochs * BANK_CIRCLES], read: vec![0; epochs * cw] };
    let (one, down) = (1i128 << GAMMA_BITS, MATERIAL_BITS - FACE_BITS);
    let read_of = |v: i64, what: &'static str| fit32(release(v as i128, down), what);
    let mut q = vec![0i64; cw];
    for (e, r) in residues.iter().enumerate() {
        if *r != UNSPELLED {
            if r[0] >= periods[0] || r[1] >= periods[1] {
                return refuse("a unit bank's residue past its ring");
            }
            let rows = [&glue[off.drive[0] + r[0] * w..][..w], &glue[off.drive[1] + r[1] * w..][..w]];
            let drive: Vec<i64> = rows[0].iter().zip(rows[1]).map(|(&a, &b)| a as i64 + b as i64).collect();
            let hat = &mut out.drive[e * w..(e + 1) * w];
            for (h, &v) in hat.iter_mut().zip(&drive) {
                *h = read_of(v, "a unit bank's drive outgrew its 32-bit read")?;
            }
            let narrow = sums_narrow(hat);
            // the charges the circles hold, as the places of this epoch read them: the read after the epoch before
            let held: &[i32] = if e == 0 { &[] } else { &out.read[(e - 1) * cw..e * cw] };
            let held_narrow = sums_narrow(held);
            for c in 0..BANK_CIRCLES {
                let of_charges = dot(&glue[off.gate_q + c * cw..][..held.len()], held, held_narrow);
                let l = release(dot(&glue[off.gate_w + c * w..][..w], hat, narrow) + of_charges, MATERIAL_BITS) + glue[off.gate_b + c] as i128;
                let g = bank_keep(field, fit64(l)?)?;
                out.keep[e * BANK_CIRCLES + c] = g;
                for (qk, &v) in q[c * w..(c + 1) * w].iter_mut().zip(&drive) {
                    *qk = fit64(release(g as i128 * *qk as i128 + (one - g as i128) * v as i128, GAMMA_BITS))?;
                }
            }
            out.spelled[e] = true;
        }
        for (h, &v) in out.read[e * cw..(e + 1) * cw].iter_mut().zip(&q) {
            *h = read_of(v, "a unit bank's charge outgrew its 32-bit read")?;
        }
    }
    Ok(out)
}

const BANK_CARRIER: &str = "a unit bank's covector past its carrier";

/// [definition] **An asker's weight** `φ = 2^m` on `2^(−30)` from its read `m` on `2^(−16)` bits: the exponential's face below one
/// read at `m` less its whole bits over zero, and those bits put back as places. One at `m = 0`, a place's whole share of the bank's
/// reading; refused, typed, where it outgrows its 64-bit word, and never saturated.
pub(crate) fn ask_weight(field: &Constitution, m: i64) -> Result<i64> {
    let whole = if m > 0 { (m + (1i64 << FACE_BITS) - 1) >> FACE_BITS } else { 0 };
    if whole >= i64::BITS as i64 {
        return refuse("an asker's weight past its word");
    }
    let below = release(pow2(field, m - (whole << FACE_BITS)) as i128, UNIT_BITS - GAMMA_BITS);
    fit64(below << whole)
}

/// An exponent's face over the alphabet: whether it is the same at every letter (her face then stands), its largest's letter, and
/// each letter's `2^(z − top)` on `2^(−62)`.
struct Tilt {
    z: Vec<i64>,
    flat: bool,
    lead: usize,
    weights: Vec<u128>,
}

impl Tilt {
    fn of(field: &Constitution, z: Vec<i64>) -> Self {
        // the same exponent at every letter is a factor the face's total takes back: her face stands, and nothing is set over it
        let flat = z.iter().all(|&v| v == z[0]);
        let top = z.iter().copied().max().unwrap_or(0);
        let lead = z.iter().position(|&v| v == top).unwrap_or(0);
        let weights = if flat { Vec::new() } else { z.iter().map(|&v| pow2(field, v - top)).collect() };
        Self { z, flat, lead, weights }
    }

    /// Her masses `hers` (of `total`, `shares` each on `2^(−62)` of it) under the exponent: the joined masses and their total.
    fn join(&self, field: &Constitution, hers: Vec<u128>, shares: &[u128], total: u128) -> (Vec<u128>, u128) {
        if self.flat {
            return (hers, total.max(1));
        }
        // the exponents are read against the largest among her letters: the face's own where she gives its letter a mass
        let own: Vec<u128>;
        let weight = if hers[self.lead] > 0 {
            &self.weights
        } else {
            let top = hers.iter().zip(&self.z).filter(|(m, _)| **m > 0).map(|(_, &v)| v).max().unwrap_or(0);
            own = self.z.iter().map(|&v| if v <= top { pow2(field, v - top) } else { 0 }).collect();
            &own
        };
        let masses: Vec<u128> = shares.iter().zip(weight).map(|(&m, &p)| (m * p) >> UNIT_BITS).collect();
        let joined = masses.iter().sum::<u128>().max(1);
        (masses, joined)
    }
}

/// [definition] **The bank over one strand** ([module](self)): `glue` holds the bank at `off` with a drive of `w` words, `anchors` the
/// strand's cut over its `n` known places (epoch `e` from `anchors[e]`, the last open to `n`), `residues` each closed epoch's
/// ([`epoch_residues`], one an anchor but the last), `targets` what each place is compared with ([`UNCOMPARED`] where it is not),
/// `her(t, x)` her own face's mass at place `t` and letter `x` with `totals[t]` its total (`None` at the first place and where a place
/// carries no face). A place of epoch `e` reads the charges after epoch `e − 1`, each circle at the weight the place's own density
/// sets; the first epoch's places read none and are hers.
/// Refused, typed, where the strand's parts do not fit each other, where a gate's read passes its chart, where an asker's weight
/// passes its word or where a covector passes its carrier; nothing is saturated.
#[allow(clippy::too_many_arguments)]
pub fn strand_bank(
    field: &Constitution,
    glue: &[i32],
    off: &BankOffsets,
    w: usize,
    anchors: &[usize],
    residues: &[[usize; 2]],
    targets: &[usize],
    her: &dyn Fn(usize, usize) -> u128,
    totals: &[Option<u128>],
    alphabet: usize,
) -> Result<StrandBank> {
    let mut g = BankCovector::of(off, w);
    let mut out = strand_bank_carried(field, glue, off, w, anchors, residues, targets, her, totals, alphabet, true, &mut g)?;
    out.g = g;
    Ok(out)
}

/// [`strand_bank`] with the strand's covector added into `sum` ([`BankCovector::of`] the same bank, or the sum of other strands'),
/// the strand's own left empty: many strands' covectors are then one set of rows and one dense rest, never a vector a strand.
#[allow(clippy::too_many_arguments)]
pub fn strand_bank_into(
    field: &Constitution,
    glue: &[i32],
    off: &BankOffsets,
    w: usize,
    anchors: &[usize],
    residues: &[[usize; 2]],
    targets: &[usize],
    her: &dyn Fn(usize, usize) -> u128,
    totals: &[Option<u128>],
    alphabet: usize,
    sum: &mut BankCovector,
) -> Result<StrandBank> {
    strand_bank_carried(field, glue, off, w, anchors, residues, targets, her, totals, alphabet, true, sum)
}

/// [`strand_bank`] with its sums' carrier named: where `narrow`, a sum is carried in 64 bits wherever its own operands prove it fits
/// ([`sums_narrow`]'s reason), and in 128 otherwise; without it every sum is carried in 128. The same value either way. The
/// blocks' covector is added into `cov`.
#[allow(clippy::too_many_arguments)]
fn strand_bank_carried(
    field: &Constitution,
    glue: &[i32],
    off: &BankOffsets,
    w: usize,
    anchors: &[usize],
    residues: &[[usize; 2]],
    targets: &[usize],
    her: &dyn Fn(usize, usize) -> u128,
    totals: &[Option<u128>],
    alphabet: usize,
    narrow: bool,
    cov: &mut BankCovector,
) -> Result<StrandBank> {
    let n = totals.len();
    let cw = BANK_CIRCLES * w;
    let ca = BANK_CIRCLES * alphabet;
    let closed = anchors.len().saturating_sub(1);
    let laid = off.ask_w.checked_sub(off.read) == Some(alphabet * cw)
        && off.ask_b.checked_sub(off.ask_w) == Some(ca)
        && off.gate_q.checked_sub(off.ask_b) == Some(BANK_CIRCLES)
        && off.end.checked_sub(off.gate_q) == Some(BANK_CIRCLES * cw);
    if targets.len() != n || residues.len() != closed || glue.len() < off.end || !laid || alphabet == 0 || w == 0 {
        return refuse("a strand's bank whose parts do not fit each other");
    }
    if cov.w != w || cov.rest_at != off.gate_w - off.drive[0] || cov.rest.len() != off.end - off.gate_w {
        return refuse("a strand's bank whose covector is not its bank's");
    }
    let mut out = StrandBank { faces: vec![None; n], rows: vec![None; n], share: vec![None; n], g: BankCovector::default() };
    // the blocks after the drive, from the gate's weights: where their covector stands in `cov.rest`
    let rb = off.gate_w;
    let ch = bank_charges(field, glue, off, w, residues)?;
    let readout = &glue[off.read..off.ask_w];
    let (ask_w, ask_b) = (&glue[off.ask_w..off.ask_b], &glue[off.ask_b..off.gate_q]);
    // a readout at zero (the founding's) gives every letter the exponent zero: no product is formed
    let silent = readout.iter().all(|&v| v == 0);
    // an asker's block at zero (the founding's) is the weight one at every place: an epoch's exponents are then the same at each of
    // its places, and they are formed once an epoch
    let even = ask_w.iter().chain(ask_b).all(|&v| v == 0);
    let one = 1i64 << COVECTOR_BITS;
    let (unit, ln2) = (1i128 << GAMMA_BITS, ln2_face());
    let base = off.drive[0];

    // Forward over the places. Each circle's part of an epoch's exponents is formed once an epoch (the places of an epoch read the
    // charges after the epoch before it); a place weighs the circles' parts by what its own density asks. The compared places' rows
    // are summed a circle and a letter at that weight, `s_(e,c)(x) = Σ_t φ_c(t) (p − q)_t(x)`.
    let mut sums = vec![0i64; closed * ca];
    let mut met = vec![false; closed];
    for e in 1..anchors.len() {
        let (from, to) = (anchors[e], anchors.get(e + 1).copied().unwrap_or(n).min(n));
        if from >= to {
            continue;
        }
        let charge = &ch.read[(e - 1) * cw..e * cw];
        // `R_c[x] · Q̂_c(e − 1)` whole, on 2^(−40): a circle after a circle, a letter after a letter
        let mut parts = vec![0i128; if silent { 0 } else { ca }];
        if !silent {
            for c in 0..BANK_CIRCLES {
                let q = &charge[c * w..(c + 1) * w];
                let fits = narrow && sums_narrow(q);
                for (part, row) in parts[c * alphabet..(c + 1) * alphabet].iter_mut().zip(readout.chunks_exact(cw)) {
                    *part = dot(&row[c * w..(c + 1) * w], q, fits);
                }
            }
        }
        // each circle's own exponents on 2^(−16) bits, the asker's covector's operand
        let own: Vec<i64> = parts.iter().map(|&d| fit64(release(d, MATERIAL_BITS))).collect::<Result<_>>()?;
        let whole = |x: usize| (0..BANK_CIRCLES).map(|c| parts[c * alphabet + x]).sum::<i128>();
        let level = if !even {
            None
        } else if silent {
            Some(Tilt::of(field, vec![0; alphabet]))
        } else {
            Some(Tilt::of(field, (0..alphabet).map(|x| fit64(release(whole(x), MATERIAL_BITS))).collect::<Result<_>>()?))
        };
        let sum = &mut sums[(e - 1) * ca..e * ca];
        for t in from..to {
            let Some(total) = totals[t] else { continue };
            let hers: Vec<u128> = (0..alphabet).map(|x| her(t, x)).collect();
            let target = targets[t];
            // her shares of her own total on 2^(−62), one division a letter a place: the join's operand and, read on 2^(−16), the
            // asker's (her density). Formed wherever a readout is live
            let shares: Vec<u128> = if silent { Vec::new() } else { hers.iter().map(|&m| (m << UNIT_BITS) / total.max(1)).collect() };
            let density: Vec<i64> = shares.iter().map(|&m| (m >> (UNIT_BITS - FACE_BITS)) as i64).collect();
            let mut phi = [unit as i64; BANK_CIRCLES];
            let placed;
            let tilt = match &level {
                Some(tilt) => tilt,
                None => {
                    for (c, f) in phi.iter_mut().enumerate() {
                        let read: i128 = ask_w[c * alphabet..(c + 1) * alphabet].iter().zip(&density).map(|(&a, &p)| a as i128 * p as i128).sum();
                        *f = ask_weight(field, fit64(release(read, MATERIAL_BITS) + ask_b[c] as i128)?)?;
                    }
                    let z = (0..alphabet)
                        .map(|x| {
                            let mut s = 0i128;
                            for (c, &f) in phi.iter().enumerate() {
                                s = parts.get(c * alphabet + x).map_or(Some(0), |&d| d.checked_mul(f as i128)).and_then(|v| s.checked_add(v)).ok_or(TowerError::Refused(BANK_CARRIER))?;
                            }
                            fit64(release(s, MATERIAL_BITS + GAMMA_BITS))
                        })
                        .collect::<Result<Vec<i64>>>()?;
                    placed = Tilt::of(field, z);
                    &placed
                }
            };
            let flat = tilt.flat;
            let (masses, joined) = tilt.join(field, hers, &shares, total);
            if target < alphabet {
                let row: Vec<i64> = masses.iter().enumerate().map(|(x, &m)| (((m << COVECTOR_BITS) + joined / 2) / joined) as i64 - if x == target { one } else { 0 }).collect();
                for (c, &f) in phi.iter().enumerate() {
                    for (s, &r) in sum[c * alphabet..(c + 1) * alphabet].iter_mut().zip(&row) {
                        let weighed = if f as i128 == unit { r } else { fit64(release(f as i128 * r as i128, GAMMA_BITS))? };
                        *s = s.checked_add(weighed).ok_or(TowerError::Refused(BANK_CARRIER))?;
                    }
                    if !silent {
                        // ⟨(p − q)_t, z_c⟩ on 2^(−40), and ∂φ/∂m = ln 2 · φ: the asker's read's covector on 2^(−24)
                        let mut s = 0i128;
                        for (&r, &z) in row.iter().zip(&own[c * alphabet..(c + 1) * alphabet]) {
                            s = s.checked_add(r as i128 * z as i128).ok_or(TowerError::Refused(BANK_CARRIER))?;
                        }
                        let sens = release(ln2 * f as i128, LN2_FACE_BITS);
                        let dm = fit64(release(s.checked_mul(sens).ok_or(TowerError::Refused(BANK_CARRIER))?, GAMMA_BITS + FACE_BITS))? as i128;
                        if dm != 0 {
                            cov.rest[off.ask_b - rb + c] += dm;
                            for (gv, &p) in cov.rest[off.ask_w - rb + c * alphabet..][..alphabet].iter_mut().zip(&density) {
                                *gv += dm * p as i128;
                            }
                        }
                    }
                }
                met[e - 1] = true;
                if !flat {
                    out.share[t] = Some((masses[target], joined));
                    out.rows[t] = Some(row);
                }
            }
            if !flat {
                out.faces[t] = Some(TowerFace { masses, total: joined });
            }
        }
    }

    // The readout's covector, `Σ_t φ_c (p − q) ⊗ Q̂_c`: each compared epoch's row sums against the charges its places read. A sum of
    // the epochs' products is at most `(Σ_e max |s_e|) · max |Q̂|` in magnitude; where that stands within a 64-bit word the block is
    // carried in one.
    let top_q = ch.read.iter().map(|v| v.unsigned_abs()).max().unwrap_or(0) as u128;
    let load: u128 = (0..closed).filter(|&e| met[e]).map(|e| sums[e * ca..(e + 1) * ca].iter().map(|s| s.unsigned_abs()).max().unwrap_or(0) as u128).sum();
    let block = &mut cov.rest[off.read - rb..off.ask_w - rb];
    if narrow && load.checked_mul(top_q).is_some_and(|s| s <= i64::MAX as u128) {
        let mut acc = vec![0i64; alphabet * cw];
        for e in (0..closed).filter(|&e| met[e]) {
            let charge = &ch.read[e * cw..(e + 1) * cw];
            for c in 0..BANK_CIRCLES {
                let q = &charge[c * w..(c + 1) * w];
                for (row, &s) in acc.chunks_exact_mut(cw).zip(&sums[e * ca + c * alphabet..][..alphabet]) {
                    if s != 0 {
                        for (a, &q) in row[c * w..(c + 1) * w].iter_mut().zip(q) {
                            *a += s * q as i64;
                        }
                    }
                }
            }
        }
        for (gv, &a) in block.iter_mut().zip(&acc) {
            *gv += a as i128;
        }
    } else {
        for e in (0..closed).filter(|&e| met[e]) {
            let charge = &ch.read[e * cw..(e + 1) * cw];
            for c in 0..BANK_CIRCLES {
                let q = &charge[c * w..(c + 1) * w];
                for (row, &s) in block.chunks_exact_mut(cw).zip(&sums[e * ca + c * alphabet..][..alphabet]) {
                    if s != 0 {
                        for (gv, &q) in row[c * w..(c + 1) * w].iter_mut().zip(q) {
                            *gv = gv.checked_add(s as i128 * q as i128).ok_or(TowerError::Refused(BANK_CARRIER))?;
                        }
                    }
                }
            }
        }
    }
    if silent {
        // a readout at zero returns nothing to the charges or the askers: the drive's, the gate's and the asker's blocks keep their zero
        return Ok(out);
    }

    // The reverse over the closed epochs. `u` is the charges' covector `U(e)` on `2^(−24)`: what the places of epoch `e + 1` return
    // through the readout, and what the epochs after carry back through their gates.
    let reach_r = reach(readout) as u128;
    let held_w = &glue[off.gate_q..off.end];
    let mut u = vec![0i64; cw];
    // what the gates of the epoch after read of this epoch's charges, `Σ_c′ δℓ_c′(e + 1) H_c′` whole on `2^(−48)`: released once and
    // joined when those gates' shares have carried `U` back
    let mut through_gate = vec![0i128; cw];
    let mut live = false;
    for e in (0..closed).rev() {
        if live && e + 1 < closed && ch.spelled[e + 1] {
            for (c, uc) in u.chunks_exact_mut(w).enumerate() {
                let g = ch.keep[(e + 1) * BANK_CIRCLES + c] as i128;
                for (v, t) in uc.iter_mut().zip(&mut through_gate[c * w..(c + 1) * w]) {
                    *v = fit64(release(g * *v as i128, GAMMA_BITS))?.checked_add(fit64(release(*t, MATERIAL_BITS))?).ok_or(TowerError::Refused(BANK_CARRIER))?;
                    *t = 0;
                }
            }
        }
        if met[e] {
            // `R_cᵀ s_(e+1,c)`, released once to the covector's grain; at most `(Σ_x |s_c(x)|) · max |R|` in magnitude
            let s = &sums[e * ca..(e + 1) * ca];
            let l1: u128 = s.chunks_exact(alphabet).map(|sc| sc.iter().map(|v| v.unsigned_abs() as u128).sum::<u128>()).max().unwrap_or(0);
            let back: Vec<i128> = if narrow && l1.checked_mul(reach_r).is_some_and(|b| b <= i64::MAX as u128) {
                let mut acc = vec![0i64; cw];
                for (c, sc) in s.chunks_exact(alphabet).enumerate() {
                    for (row, &sx) in readout.chunks_exact(cw).zip(sc) {
                        if sx != 0 {
                            for (a, &r) in acc[c * w..(c + 1) * w].iter_mut().zip(&row[c * w..(c + 1) * w]) {
                                *a += sx * r as i64;
                            }
                        }
                    }
                }
                acc.into_iter().map(|a| a as i128).collect()
            } else {
                let mut acc = vec![0i128; cw];
                for (c, sc) in s.chunks_exact(alphabet).enumerate() {
                    for (row, &sx) in readout.chunks_exact(cw).zip(sc) {
                        if sx != 0 {
                            for (a, &r) in acc[c * w..(c + 1) * w].iter_mut().zip(&row[c * w..(c + 1) * w]) {
                                *a = a.checked_add(sx as i128 * r as i128).ok_or(TowerError::Refused(BANK_CARRIER))?;
                            }
                        }
                    }
                }
                acc
            };
            for (v, b) in u.iter_mut().zip(back) {
                *v = v.checked_add(fit64(release(b, MATERIAL_BITS))?).ok_or(TowerError::Refused(BANK_CARRIER))?;
            }
            live = true;
        }
        if !live || !ch.spelled[e] {
            continue;
        }
        let hat = &ch.drive[e * w..(e + 1) * w];
        let mut dw = vec![0i128; w];
        for (c, uc) in u.chunks_exact(w).enumerate() {
            let g = ch.keep[e * BANK_CIRCLES + c] as i128;
            // ⟨U, ŵ − Q̂(e − 1)⟩ on 2^(−40): the charge the gate's share trades, against its covector
            let mut s = 0i128;
            for (k, (&uk, &hk)) in uc.iter().zip(hat).enumerate() {
                let before = if e == 0 { 0 } else { ch.read[(e - 1) * cw + c * w + k] as i64 };
                s = s.checked_add(uk as i128 * (hk as i64 - before) as i128).ok_or(TowerError::Refused(BANK_CARRIER))?;
            }
            // ∂g/∂ℓ = −ln 2 · g (1 − g) and ∂Q/∂g = Q(e − 1) − w: the leak read's covector on 2^(−24), the junction return's form
            let sens = release(ln2 * release(g * (unit - g), GAMMA_BITS), LN2_FACE_BITS);
            let dl = fit64(release(s.checked_mul(sens).ok_or(TowerError::Refused(BANK_CARRIER))?, GAMMA_BITS + FACE_BITS))? as i128;
            cov.rest[off.gate_b - rb + c] += dl;
            let weights = &glue[off.gate_w + c * w..][..w];
            let ga = &mut cov.rest[off.gate_w - rb + c * w..][..w];
            for (k, (&uk, &hk)) in uc.iter().zip(hat).enumerate() {
                ga[k] += dl * hk as i128;
                dw[k] += release((unit - g) * uk as i128, GAMMA_BITS) + release(dl * weights[k] as i128, MATERIAL_BITS);
            }
            // the gate's read of the charges the bank held: its weights' covector against that read, and the read's own back to
            // every circle's charge of the epoch before (nothing stands before the first)
            if e > 0 {
                let held = &ch.read[(e - 1) * cw..e * cw];
                let gh = &mut cov.rest[off.gate_q - rb + c * cw..][..cw];
                for (k, &qk) in held.iter().enumerate() {
                    gh[k] += dl * qk as i128;
                    through_gate[k] += dl * held_w[c * cw + k] as i128;
                }
            }
        }
        // D enters w with the coefficient one: its covector is δw on the material blocks' grain, at the epoch's row on each ring
        for (i, &r) in residues[e].iter().enumerate() {
            cov.rows.push(off.drive[i] - base + r * w);
            cov.drive.extend(dw.iter().map(|&d| d << FACE_BITS));
        }
    }
    Ok(out)
}

#[cfg(test)]
mod unit_bank_tests {
    use super::*;

    fn tiny() -> Constitution {
        let d = Declaration {
            alphabet: 5,
            width: 8,
            heads: 2,
            modes: 3,
            still: 0,
            contacts: 4,
            ticks: 2,
            frames: 2,
            reach: 16,
            lanes: 1,
            depth: 0,
            carry: 0,
            triads: 0,
            opening: false,
            junction: false,
            mark: false,
            loud: false,
            crossing: false,
            closed: 0,
            pump: false,
            lane_leak: false,
            friction: false,
            friction_gate: false,
            fade: false,
            fade_rate: false,
            twin: false,
        };
        // one key octet a draw, a multiplicative hash's top octet
        let keys: Vec<u8> = (0..1u32 << (FACE_BITS - 1)).map(|i| i.wrapping_mul(2654435761).to_be_bytes()[0]).collect();
        Constitution::found(d, &keys).unwrap()
    }

    /// A word stream for the tests: a linear congruence's high half.
    fn draw(i: &mut u64) -> u64 {
        *i = i.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        *i >> u32::BITS
    }

    /// A signed word under `top` in magnitude.
    fn signed(i: &mut u64, top: i64) -> i32 {
        (draw(i) as i64 % (2 * top) - top) as i32
    }

    const A: usize = 5;
    const W: usize = 4;

    /// The toy strand: 24 known places cut into six closed epochs and an open one, every place but the first carrying a face of her
    /// own that leans by place and letter, compared with its own symbol.
    struct Toy {
        units: Units,
        off: BankOffsets,
        anchors: Vec<usize>,
        classes: Vec<usize>,
        residues: Vec<[usize; 2]>,
        totals: Vec<Option<u128>>,
    }

    fn her(t: usize, x: usize) -> u128 {
        1 + ((t * 7 + x * 3) % 5) as u128
    }

    fn toy() -> Toy {
        let units = Units::new(64, 4).unwrap();
        assert_eq!(units.periods, [61, 59]);
        let off = BankOffsets::at(0, units.periods, W, A);
        let anchors = vec![0usize, 3, 5, 9, 12, 16, 20];
        let mut seed = 20261129u64;
        let classes: Vec<usize> = (0..24).map(|_| (draw(&mut seed) % A as u64) as usize).collect();
        let residues = epoch_residues(&units, &classes, &anchors, A);
        let totals = (0..24).map(|t| (t > 0).then(|| (0..A).map(|x| her(t, x)).sum())).collect();
        Toy { units, off, anchors, classes, residues, totals }
    }

    impl Toy {
        fn run(&self, field: &Constitution, glue: &[i32]) -> StrandBank {
            strand_bank(field, glue, &self.off, W, &self.anchors, &self.residues, &self.classes, &her, &self.totals, A).unwrap()
        }

        /// The compared places' summed code on `2^(−20)` bits: the joined share's where the bank sets one, her own elsewhere.
        fn code(&self, field: &Constitution, glue: &[i32]) -> i64 {
            let b = self.run(field, glue);
            (0..24).filter_map(|t| self.totals[t].map(|tot| b.share[t].map_or_else(|| face_code(her(t, self.classes[t]), tot), |(m, j)| face_code(m.max(1), j)))).sum()
        }
    }

    /// A bank with every block live: the founded drive and biases, a gate's weights and a readout drawn small.
    fn live(t: &Toy) -> Vec<i32> {
        let mut glue = bank_founding(t.units.periods, W, A);
        let mut seed = 7u64;
        for v in glue[t.off.gate_w..t.off.gate_b].iter_mut() {
            *v = signed(&mut seed, 1 << (MATERIAL_BITS - 1));
        }
        for v in glue[t.off.read..t.off.ask_w].iter_mut() {
            *v = signed(&mut seed, 1 << (MATERIAL_BITS - 2));
        }
        glue
    }

    /// [`live`] with the askers live too: weights drawn within a bit and biases within half a bit, so the places of an epoch ask
    /// with weights from about a third to three.
    fn asked(t: &Toy) -> Vec<i32> {
        let mut glue = live(t);
        let mut seed = 13u64;
        for v in glue[t.off.ask_w..t.off.ask_b].iter_mut() {
            *v = signed(&mut seed, 1 << MATERIAL_BITS);
        }
        for v in glue[t.off.ask_b..t.off.gate_q].iter_mut() {
            *v = signed(&mut seed, 1 << (FACE_BITS - 1));
        }
        glue
    }

    /// [`asked`] with the gates reading the charges the bank holds: weights drawn within a quarter of a bit a coordinate, so the
    /// charges move a gate's read by about a bit.
    fn held(t: &Toy) -> Vec<i32> {
        let mut glue = asked(t);
        let mut seed = 17u64;
        for v in glue[t.off.gate_q..t.off.end].iter_mut() {
            *v = signed(&mut seed, 1 << (MATERIAL_BITS - 2));
        }
        glue
    }

    /// A digest of a strand's bank, its covector read to `upto` entries: a fold of every word by an odd multiplier.
    fn digest(b: &StrandBank, upto: usize) -> u64 {
        let mut h = 0xcbf2_9ce4_8422_2325u64;
        let mut eat = |v: u128| {
            for k in 0..2 {
                h ^= (v >> (64 * k)) as u64;
                h = h.wrapping_mul(0x100_0000_01b3);
            }
        };
        for f in &b.faces {
            match f {
                Some(f) => {
                    eat(1);
                    f.masses.iter().for_each(|&m| eat(m));
                    eat(f.total)
                }
                None => eat(0),
            }
        }
        for r in &b.rows {
            match r {
                Some(r) => {
                    eat(1);
                    r.iter().for_each(|&v| eat(v as i128 as u128))
                }
                None => eat(0),
            }
        }
        for s in &b.share {
            match s {
                Some((m, j)) => {
                    eat(1);
                    eat(*m);
                    eat(*j)
                }
                None => eat(0),
            }
        }
        b.g.dense()[..upto].iter().for_each(|&v| eat(v as u128));
        h
    }

    /// The layout, the families and their fan-ins are one order, and the founding fills it: a drawn drive of about unit power a
    /// coordinate, a gate (its weights on the drive and on the charges the bank holds), a readout and the askers at zero, the biases
    /// at hazards an octave apart.
    #[test]
    fn the_blocks_are_laid_in_the_families_order_and_founded() {
        let (periods, alphabet, w) = ([4093usize, 4091], 256usize, 64usize);
        let off = BankOffsets::at(10, periods, w, alphabet);
        let families = off.families(periods, w, alphabet, 100);
        assert_eq!(off.end - 10, bank_len(periods, w, alphabet));
        assert_eq!(families.iter().map(|f| f.1).sum::<usize>(), bank_len(periods, w, alphabet));
        assert_eq!(families.iter().map(|f| f.0).collect::<Vec<_>>(), vec![110, 100 + off.drive[1], 100 + off.gate_w, 100 + off.gate_b, 100 + off.read, 100 + off.ask_w, 100 + off.ask_b, 100 + off.gate_q]);
        assert_eq!(bank_fan_ins(w).len(), families.len());
        assert_eq!(bank_fan_ins(w), vec![1, 1, w as u64, 1, (BANK_CIRCLES * w) as u64, 1, 1, (BANK_CIRCLES * w) as u64]);
        assert_eq!((off.ask_b - off.ask_w, off.gate_q - off.ask_b, off.end - off.gate_q), (BANK_CIRCLES * alphabet, BANK_CIRCLES, BANK_CIRCLES * BANK_CIRCLES * w));
        let off = BankOffsets::at(0, periods, w, alphabet);
        let glue = bank_founding(periods, w, alphabet);
        assert_eq!(glue.len(), bank_len(periods, w, alphabet));
        assert!(glue[off.gate_w..off.gate_b].iter().chain(&glue[off.read..off.end]).all(|&v| v == 0));
        // a drive's coordinate is two rows' entries, each uniform on ±√(3/2): its mean square is one, read over the first ring's rows
        // with the second's at the same place, within a twentieth
        let unit = 1i128 << MATERIAL_BITS;
        let n = (periods[1] * w) as i128;
        let power: i128 = (0..periods[1] * w).map(|k| (glue[off.drive[0] + k] as i128 + glue[off.drive[1] + k] as i128).pow(2)).sum::<i128>() / n;
        assert!((power - unit * unit).abs() < unit * unit / 20, "a coordinate's power {power} against {}", unit * unit);
        let mean: i128 = glue[off.drive[0]..off.gate_w].iter().map(|&v| v as i128).sum::<i128>() / (2 * n);
        assert!(mean.abs() < unit / 100, "the draws' mean {mean}");
    }

    /// The founded hazards: each circle's `1 − g` at its founded bias stands within a thousandth of `2^(−(c + 1))`.
    #[test]
    fn the_founded_hazards_are_an_octave_apart() {
        let field = tiny();
        let glue = bank_founding([61, 59], W, A);
        let off = BankOffsets::at(0, [61, 59], W, A);
        for c in 0..BANK_CIRCLES {
            let hazard = (1i64 << GAMMA_BITS) - bank_keep(&field, glue[off.gate_b + c] as i64).unwrap();
            let founded = 1i64 << (GAMMA_BITS as usize - c - 1);
            assert!((hazard - founded).abs() <= founded / 1000, "circle {c}: {hazard} against {founded}");
        }
    }

    /// At its founding the bank sets nothing over her face, its readout's covector is live, and nothing returns to the drive or the gate.
    #[test]
    fn the_bank_opens_at_her_face_with_a_live_readout() {
        let field = tiny();
        let t = toy();
        let glue = bank_founding(t.units.periods, W, A);
        let b = t.run(&field, &glue);
        assert!(b.faces.iter().all(Option::is_none) && b.rows.iter().all(Option::is_none) && b.share.iter().all(Option::is_none), "the opening sets nothing over her face");
        let g = b.g.dense();
        assert_eq!((g.len(), b.g.len()), (bank_len(t.units.periods, W, A), bank_len(t.units.periods, W, A)));
        assert!(g[t.off.read..t.off.ask_w].iter().any(|&v| v != 0), "the readout's covector is live at the founding");
        assert!(g[..t.off.read].iter().chain(&g[t.off.ask_w..]).all(|&v| v == 0) && b.g.rows.is_empty(), "nothing returns through a readout at zero");
        // her face stands too where the readout is live and the charges are not yet: no closed epoch stands before the first's places
        let live = live(&t);
        let b = t.run(&field, &live);
        assert!((0..3).all(|p| b.faces[p].is_none()) && b.faces[3].is_some());
        let f = b.faces[3].as_ref().unwrap();
        assert_eq!(b.share[3], Some((f.masses[t.classes[3]], f.total)));
        assert!(b.rows[3].as_ref().unwrap().iter().sum::<i64>().abs() <= A as i64, "a joined row sums to nothing");
    }

    /// Each block's covector moves the compared places' code as a small step of its entry does: the code's change over a step up and
    /// a step down against the covector's prediction, both on `2^(−20)` bits, for entries of the drive, the gate's weights, its biases,
    /// the readout, the askers' weights and biases and the gate's weights on the held charges, with the askers at their founding (the
    /// weight one), with them live, and with the gates reading the charges the bank holds (where a charge's covector carries what the
    /// next epoch's gates read of it).
    #[test]
    fn each_blocks_covector_moves_the_code_as_its_step_does() {
        let field = tiny();
        let t = toy();
        // live askers read a circle up to three times over, and a step's curvature grows with the exponent: an eighth there
        for (glue, least, curve, askers) in [(live(&t), 48, 16, "at their founding"), (asked(&t), 48, 8, "live"), (held(&t), 48, 8, "live, the gates reading the charges")] {
            let g = t.run(&field, &glue).g.dense();
            // a material entry's covector on 2^(−40) a unit of its 2^(−24); a bias's on 2^(−24) a unit of its 2^(−16)
            let material = COVECTOR_BITS + FACE_BITS + MATERIAL_BITS - READ_BITS;
            let bias = COVECTOR_BITS + FACE_BITS - READ_BITS;
            let spelled: Vec<[usize; 2]> = t.residues.iter().copied().filter(|r| *r != UNSPELLED).collect();
            let mut entries: Vec<(usize, i32, u32, &str)> = Vec::new();
            for r in spelled.iter().take(3) {
                for k in 0..W {
                    entries.push((t.off.drive[0] + r[0] * W + k, 1 << (MATERIAL_BITS - 3), material, "drive, first ring"));
                    entries.push((t.off.drive[1] + r[1] * W + k, 1 << (MATERIAL_BITS - 3), material, "drive, second ring"));
                }
            }
            for n in t.off.gate_w..t.off.gate_b {
                entries.push((n, 1 << (MATERIAL_BITS - 3), material, "gate weight"));
            }
            for n in t.off.gate_b..t.off.read {
                entries.push((n, 1 << (FACE_BITS - 3), bias, "gate bias"));
            }
            for n in (t.off.read..t.off.ask_w).step_by(3) {
                entries.push((n, 1 << (MATERIAL_BITS - 5), material, "readout"));
            }
            let mut asks = 0usize;
            let (mut read, mut read_asks) = (0usize, 0usize);
            for n in t.off.ask_w..t.off.ask_b {
                entries.push((n, 1 << (MATERIAL_BITS - 2), material, "asker's weight"));
                asks += 1;
            }
            for n in t.off.ask_b..t.off.gate_q {
                entries.push((n, 1 << (FACE_BITS - 4), bias, "asker's bias"));
                asks += 1;
            }
            let (mut helds, mut read_helds) = (0usize, 0usize);
            for n in t.off.gate_q..t.off.end {
                entries.push((n, 1 << (MATERIAL_BITS - 3), material, "gate weight on a charge"));
                helds += 1;
            }
            for (n, step, grain, what) in entries {
                let (mut up, mut down) = (glue.clone(), glue.clone());
                up[n] += step;
                down[n] -= step;
                let moved = (t.code(&field, &up) - t.code(&field, &down)) as i128;
                let predicted = release(g[n] * 2 * step as i128, grain);
                // a place's exponent stands on 2^(−16) bits, sixteen grains of the code: four such grains of slack, and a share of
                // the prediction for the step's own curvature (the widest read at the founding: a gate's weight, 551 grains on a
                // prediction of 24,795).
                // An asker's read moves the exponents of every compared place, each released on its own: a grain a place there
                let asker = what.starts_with("asker");
                let grains = if asker { t.totals.iter().flatten().count() as i128 } else { 4 };
                let slack = grains * (1i128 << (READ_BITS - FACE_BITS));
                assert!((moved - predicted).abs() <= slack + predicted.abs() / curve, "askers {askers}, {what} at {n}: moved {moved} against {predicted}");
                if asker {
                    read_asks += usize::from(predicted.abs() > 8 * slack);
                } else if what.ends_with("a charge") {
                    read_helds += usize::from(predicted.abs() > 8 * slack);
                } else {
                    read += usize::from(predicted.abs() > 32 * slack);
                }
            }
            assert!(read >= least, "askers {askers}: {read} entries' predictions stand well over the slack");
            assert!(read_helds >= helds / 2, "askers {askers}: {read_helds} of the {helds} predictions of a gate's weights on the charges stand well over the slack");
            assert!(read_asks >= asks / 2, "askers {askers}: {read_asks} of the askers' {asks} predictions stand well over the slack");
        }
    }

    /// The asker's mechanics. Its weight is one at a read of zero, doubles a bit up and halves a bit down. With the askers at their
    /// founding the bank is the bank before it held them, bit for bit (the digest is the toy's, read from the build of November 29
    /// over its faces, rows, shares and the covector of the blocks it then held). A weight of two at every place is a readout twice
    /// as large; a weight shut at every place leaves her face and returns nothing to the charges.
    #[test]
    fn an_asker_at_its_founding_is_the_bank_and_a_weight_scales_the_readout() {
        let field = tiny();
        let t = toy();
        let unit = 1i64 << GAMMA_BITS;
        let bit = 1i64 << FACE_BITS;
        assert_eq!([ask_weight(&field, 0).unwrap(), ask_weight(&field, bit).unwrap(), ask_weight(&field, -bit).unwrap(), ask_weight(&field, 3 * bit).unwrap()], [unit, 2 * unit, unit / 2, 8 * unit]);
        let (half_up, half_down) = (ask_weight(&field, bit / 2).unwrap() as i128, ask_weight(&field, -bit / 2).unwrap() as i128);
        assert!((half_up * half_down - (unit as i128).pow(2)).abs() < (unit as i128).pow(2) >> (FACE_BITS - 1), "half a bit up times half a bit down is one");
        assert!(half_up > unit as i128 && half_up < 2 * unit as i128);
        assert!(ask_weight(&field, 64 * bit).is_err(), "a weight past its word is refused");
        let glue = live(&t);
        let b = t.run(&field, &glue);
        assert_eq!(digest(&b, t.off.ask_w), 0x6c9d_23d5_4611_3492, "the bank with its askers at zero is the bank before it held them");
        assert!(b.g.dense()[t.off.ask_w..].iter().any(|&v| v != 0), "the askers' covector is live at their founding");
        // every place asks with two: the exponents of a readout twice as large, and the same faces
        let mut twice = glue.clone();
        twice[t.off.ask_b..t.off.gate_q].fill(bit as i32);
        let mut doubled = glue.clone();
        for v in doubled[t.off.read..t.off.ask_w].iter_mut() {
            *v *= 2;
        }
        let (two, big) = (t.run(&field, &twice), t.run(&field, &doubled));
        assert_eq!((&two.faces, &two.rows, &two.share), (&big.faces, &big.rows, &big.share));
        assert!(two.faces.iter().any(Option::is_some) && two.faces != b.faces);
        // every place shut: her face stands everywhere, and nothing returns to the drive or the gate
        let mut shut = glue.clone();
        shut[t.off.ask_b..t.off.gate_q].fill(-(200 * bit as i32));
        let s = t.run(&field, &shut);
        assert!(s.faces.iter().all(Option::is_none) && s.share.iter().all(Option::is_none));
        assert!(s.g.dense()[..t.off.read].iter().all(|&v| v == 0), "a shut asker returns nothing to the charges");
    }

    /// The gate's mechanics. A circle whose gate reads the content sets at one unit and passes the next ones: its charge is that unit's
    /// drive until another sets. A circle at a fixed hazard under one unit's drive follows the closed form `Q(T) = (1 − g^T) w`. An
    /// epoch that spells no word leaves every charge and every covector as they stood.
    #[test]
    fn a_circle_sets_at_a_unit_passes_the_next_and_holds_through_an_unspelled_epoch() {
        let field = tiny();
        let periods = [61usize, 59];
        let off = BankOffsets::at(0, periods, W, A);
        let unit = 1i32 << MATERIAL_BITS;
        let mut glue = vec![0i32; off.end];
        glue[off.gate_b..off.read].copy_from_slice(&bank_founding(periods, W, A)[off.gate_b..off.read]);
        // two units' drives on the first ring alone: the unit at residues (1, 1) along the first coordinate, at (2, 2) along the second
        let (ua, ub) = ([1usize, 1], [2usize, 2]);
        glue[off.drive[0] + ua[0] * W] = unit;
        glue[off.drive[0] + ub[0] * W + 1] = unit;
        // the first circle's gate reads twenty bits up at the first unit and twenty down at the second, over a bias of zero
        glue[off.gate_w] = 20 * unit;
        glue[off.gate_w + 1] = -20 * unit;
        glue[off.gate_b] = 0;
        let ch = bank_charges(&field, &glue, &off, W, &[ua, ub, ub, UNSPELLED, ub, ua]).unwrap();
        let one = 1i32 << FACE_BITS;
        let charge = |e: usize, c: usize| ch.read[e * BANK_CIRCLES * W + c * W..][..W].to_vec();
        assert_eq!(ch.spelled, vec![true, true, true, false, true, true]);
        // set at the first unit, kept within a grain an epoch through the three that pass, set again at the last
        for e in 0..5 {
            let q = charge(e, 0);
            assert!((q[0] - one).abs() <= 1 + e as i32 && q[1].abs() <= 1 + e as i32, "epoch {e}: {q:?}");
        }
        assert_eq!(charge(5, 0), vec![one, 0, 0, 0]);
        assert_eq!(charge(3, 0), charge(2, 0), "an unspelled epoch leaves the charge");
        // a fixed hazard under one unit's drive: Q(T) = (1 − g^T) w, the share kept T times over, within T grains
        let same = bank_charges(&field, &glue, &off, W, &[ua; 6]).unwrap();
        for c in 1..BANK_CIRCLES {
            let g = same.keep[c] as i128;
            let mut kept = 1i128 << GAMMA_BITS;
            for e in 0..6 {
                kept = release(kept * g, GAMMA_BITS);
                let closed = release(((1i128 << GAMMA_BITS) - kept) * one as i128, GAMMA_BITS);
                let q = same.read[e * BANK_CIRCLES * W + c * W] as i128;
                assert!((q - closed).abs() <= e as i128 + 1, "circle {c}, epoch {e}: {q} against {closed}");
            }
        }
        // a strand with an unspelled epoch between its last closed unit and its compared places, against the same strand without it
        let mut seed = 11u64;
        for v in glue[off.read..off.ask_w].iter_mut() {
            *v = signed(&mut seed, 1 << (MATERIAL_BITS - 2));
        }
        let targets = [0usize, 1, 2, 3, UNCOMPARED, UNCOMPARED, 4, 0];
        let totals: Vec<Option<u128>> = (0..8).map(|t| (t > 0 && targets[t] != UNCOMPARED).then(|| (0..A).map(|x| her(t, x)).sum())).collect();
        let with = strand_bank(&field, &glue, &off, W, &[0, 2, 4, 6], &[ua, ub, UNSPELLED], &targets, &her, &totals, A).unwrap();
        let without = strand_bank(&field, &glue, &off, W, &[0, 2, 4], &[ua, ub], &targets, &her, &totals, A).unwrap();
        assert!(with.faces[6].is_some() && with.g.dense()[..off.gate_w].iter().any(|&v| v != 0));
        assert_eq!((&with.faces, &with.rows, &with.share, with.g.dense()), (&without.faces, &without.rows, &without.share, without.g.dense()));
    }

    /// The held charges' mechanics. A gate that reads its unit alone takes a unit alike wherever it stands, so its circle holds the
    /// last such unit. With a weight against the charge it holds, the circle keeps the first of two units its gate takes alike and
    /// passes the ones after it; a third unit, read strongly enough, is taken over the held one, and the circle then takes the next
    /// unit again. A gate reads another circle's charge as it reads its own: a second circle shut by what the first holds passes
    /// every unit while the first holds it. Where no weight stands on a held charge, the bank is the bank without it.
    #[test]
    fn a_circle_that_reads_its_charge_keeps_its_first_setter_until_a_unit_that_ends_the_span() {
        let field = tiny();
        let periods = [61usize, 59];
        let off = BankOffsets::at(0, periods, W, A);
        let unit = 1i32 << MATERIAL_BITS;
        let mut glue = vec![0i32; off.end];
        // three units' drives on the first ring alone, a coordinate each
        let (ua, ub, uc) = ([1usize, 1], [2usize, 2], [3usize, 3]);
        for (k, u) in [ua, ub, uc].iter().enumerate() {
            glue[off.drive[0] + u[0] * W + k] = unit;
        }
        // the first circle's gate reads ten bits up at the first two units and twenty-eight at the third, over a bias of zero: each
        // is taken, at a kept share of 1/257 or less (the founded friction is a quarter)
        glue[off.gate_w..off.gate_w + 3].copy_from_slice(&[10 * unit, 10 * unit, 28 * unit]);
        let strand = [ua, ub, ub, uc, ub, ua];
        let one = 1i32 << FACE_BITS;
        let charge = |ch: &BankCharges, e: usize| ch.read[e * BANK_CIRCLES * W..][..W].to_vec();
        let near = |q: &[i32], k: usize| (0..W).all(|j| (q[j] - if j == k { one } else { 0 }).abs() <= one / 64);
        // the unit alone: the circle holds whichever unit closed last
        let alone = bank_charges(&field, &glue, &off, W, &strand).unwrap();
        for (e, k) in [0usize, 1, 1, 2, 1, 0].into_iter().enumerate() {
            assert!(near(&charge(&alone, e), k), "the unit alone, epoch {e}: {:?}", charge(&alone, e));
        }
        // eighteen bits down for the charge of either of the first two units: a held one reads the next at eight bits down, a kept
        // share within a thousandth of one, and the third unit at ten bits up
        glue[off.gate_q] = -18 * unit;
        glue[off.gate_q + 1] = -18 * unit;
        let kept = bank_charges(&field, &glue, &off, W, &strand).unwrap();
        for (e, k) in [0usize, 0, 0, 2, 1, 1].into_iter().enumerate() {
            assert!(near(&charge(&kept, e), k), "the charge read, epoch {e}: {:?}", charge(&kept, e));
        }
        assert!(kept.keep[BANK_CIRCLES] > (1i64 << GAMMA_BITS) - (1i64 << (GAMMA_BITS - 9)) && kept.keep[3 * BANK_CIRCLES] < 1i64 << (GAMMA_BITS - 7));
        // the other circles hold no weight on a charge: their shares and charges are the ones of the unit alone
        for e in 0..strand.len() {
            assert_eq!(kept.keep[e * BANK_CIRCLES + 1..(e + 1) * BANK_CIRCLES], alone.keep[e * BANK_CIRCLES + 1..(e + 1) * BANK_CIRCLES]);
            assert_eq!(kept.read[e * BANK_CIRCLES * W + W..(e + 1) * BANK_CIRCLES * W], alone.read[e * BANK_CIRCLES * W + W..(e + 1) * BANK_CIRCLES * W]);
        }
        // the second circle's gate, forty bits down for the first circle's charge of the first unit: it passes every unit that closes
        // on the first circle holding that unit (epochs 1 to 3), and takes as the unit alone does everywhere else
        glue[off.gate_q + BANK_CIRCLES * W] = -40 * unit;
        let across = bank_charges(&field, &glue, &off, W, &strand).unwrap();
        for e in 0..strand.len() {
            let (with, without) = (across.keep[e * BANK_CIRCLES + 1], kept.keep[e * BANK_CIRCLES + 1]);
            if (1..=3).contains(&e) {
                assert!(with > (1i64 << GAMMA_BITS) - (1i64 << (GAMMA_BITS - 15)) && without < (1i64 << GAMMA_BITS) - (1i64 << (GAMMA_BITS - 3)), "epoch {e}: {with} against {without}");
            } else {
                assert!((with - without).abs() <= without / 8, "epoch {e}: {with} against {without}");
            }
            assert_eq!(across.keep[e * BANK_CIRCLES], kept.keep[e * BANK_CIRCLES]);
        }
    }

    /// An epoch's residues are its own word's on the store's rings, whether the store holds it or not, and an epoch with a class
    /// outside the alphabet spells none.
    #[test]
    fn an_epochs_residues_are_its_own_words() {
        let mut u = Units::new(64, 4).unwrap();
        // the held unit "12" over the alphabet of five: the word 1·5 + 2
        u.charge_cells(2, 7, 1, 0, 0);
        u.founded[2] = 1;
        let fu = super::super::unit_face::FaceUnits::of(&u);
        let held = [fu.residues[0][fu.unit[0][0]], fu.residues[1][fu.unit[0][1]]];
        // epochs "12", "344" (3·25 + 4·5 + 4 = 99, held by nothing), "05" (a class outside the alphabet) and an open "1"
        let known = [1usize, 2, 3, 4, 4, 0, 5, 1];
        let r = epoch_residues(&u, &known, &[0, 2, 5, 7], A);
        assert_eq!(r, vec![held, [99 % 61, 99 % 59], UNSPELLED]);
        assert_eq!(r[0], [7, 7]);
        assert!(epoch_residues(&u, &known, &[0], A).is_empty() && epoch_residues(&u, &known, &[], A).is_empty());
    }

    /// A sum carried in 64 bits is the sum carried in 128: the strand's bank with every sum wide is the bank as it runs.
    #[test]
    fn the_narrow_sums_are_the_wide_sums() {
        let field = tiny();
        let t = toy();
        for glue in [live(&t), asked(&t), held(&t)] {
            let mut wide_g = BankCovector::of(&t.off, W);
            let wide = strand_bank_carried(&field, &glue, &t.off, W, &t.anchors, &t.residues, &t.classes, &her, &t.totals, A, false, &mut wide_g).unwrap();
            let b = t.run(&field, &glue);
            assert_eq!((&b.faces, &b.rows, &b.share, &b.g), (&wide.faces, &wide.rows, &wide.share, &wide_g));
            assert!(b.g.dense().iter().any(|&v| v != 0));
        }
    }

    /// Strands' covectors summed into one are the sum of each strand's own, entry by entry, in either order, and a strand whose
    /// covector went into a sum keeps none of its own; a covector that is not its bank's is refused. Three strands here: the toy's
    /// under two glues' worth of targets, and the toy with its epochs' rows on other residues.
    #[test]
    fn strands_covectors_summed_as_rows_are_the_sum_of_their_whole_vectors() {
        let field = tiny();
        let t = toy();
        let glue = held(&t);
        let mut other = t.residues.clone();
        other.reverse();
        let mut fewer = t.classes.clone();
        for c in fewer.iter_mut().step_by(3) {
            *c = UNCOMPARED;
        }
        let strands: [(&[[usize; 2]], &[usize]); 3] = [(&t.residues, &t.classes), (&other, &t.classes), (&t.residues, &fewer)];
        let whole: Vec<StrandBank> = strands.iter().map(|(r, c)| strand_bank(&field, &glue, &t.off, W, &t.anchors, r, c, &her, &t.totals, A).unwrap()).collect();
        let mut dense = vec![0i128; bank_len(t.units.periods, W, A)];
        for b in &whole {
            for (d, v) in dense.iter_mut().zip(b.g.dense()) {
                *d += v;
            }
        }
        for order in [[0usize, 1, 2], [2, 0, 1]] {
            let mut sum = BankCovector::of(&t.off, W);
            for k in order {
                let (r, c) = strands[k];
                let b = strand_bank_into(&field, &glue, &t.off, W, &t.anchors, r, c, &her, &t.totals, A, &mut sum).unwrap();
                assert_eq!((&b.faces, &b.rows, &b.share), (&whole[k].faces, &whole[k].rows, &whole[k].share));
                assert!(b.g.is_empty() && b.g.rows.is_empty());
            }
            assert_eq!(sum.dense(), dense);
            // a strand writes its spelled epochs' rows and no more: a row a ring an epoch, far under the drive's entries
            assert!(sum.rows.len() <= 3 * 2 * t.residues.len() && sum.drive.len() == sum.rows.len() * W);
            let mut onto = vec![7i128; dense.len()];
            sum.add_into(&mut onto);
            assert!(onto.iter().zip(&dense).all(|(&o, &d)| o == d + 7));
        }
        assert!(dense[..t.off.gate_w].iter().any(|&v| v != 0) && dense[t.off.gate_q..].iter().any(|&v| v != 0));
        let mut wrong = BankCovector::of(&BankOffsets::at(0, t.units.periods, W + 1, A), W + 1);
        assert!(strand_bank_into(&field, &glue, &t.off, W, &t.anchors, &t.residues, &t.classes, &her, &t.totals, A, &mut wrong).is_err());
    }

    /// A section's strands at the line's sizes (rings of 4,093 and 4,091 residues, 64 words a unit, 257 symbols; 400 strands of
    /// 62 places, 12 epochs each): the strands' covectors summed as rows are the bits of their whole vectors summed entry by
    /// entry, and the test prints both ways' times on its one thread (the receipt
    /// `research/records/receipts/2026-11-30_bank_rows`). Ignored among the host tests for its length:
    /// `cargo test -p holonics-engine --release --lib a_sections_strands_at_the_lines_sizes -- --ignored --nocapture`.
    #[test]
    #[ignore]
    fn a_sections_strands_at_the_lines_sizes_sum_as_rows_to_the_bits_of_their_whole_vectors() {
        const BA: usize = 257;
        let field = tiny();
        let periods = [4093usize, 4091];
        let (bw, strands, n) = (64usize, 400usize, 62usize);
        let off = BankOffsets::at(0, periods, bw, BA);
        let mut glue = bank_founding(periods, bw, BA);
        let mut s2 = 7u64;
        for v in glue[off.gate_w..off.gate_b].iter_mut() {
            *v = signed(&mut s2, 1 << (MATERIAL_BITS - 1));
        }
        for v in glue[off.read..off.ask_w].iter_mut() {
            *v = signed(&mut s2, 1 << (MATERIAL_BITS - 6));
        }
        for v in glue[off.gate_q..off.end].iter_mut() {
            *v = signed(&mut s2, 1 << (MATERIAL_BITS - 2));
        }
        let anchors: Vec<usize> = (0..n).step_by(5).collect();
        let mut seed = 20261130u64;
        let mut inputs = Vec::new();
        for _ in 0..strands {
            let classes: Vec<usize> = (0..n).map(|_| (draw(&mut seed) % BA as u64) as usize).collect();
            let residues: Vec<[usize; 2]> = (0..anchors.len() - 1).map(|_| [(draw(&mut seed) % 4093) as usize, (draw(&mut seed) % 4091) as usize]).collect();
            let masses: Vec<u64> = (0..n * BA)
                .map(|_| {
                    let v = draw(&mut seed);
                    if v % 7 == 0 {
                        0
                    } else {
                        v << (v % 9)
                    }
                })
                .collect();
            let totals: Vec<Option<u128>> = (0..n).map(|t| (t > 0).then(|| masses[t * BA..(t + 1) * BA].iter().map(|&m| m as u128).sum())).collect();
            inputs.push((classes, residues, masses, totals));
        }
        for rep in 0..3 {
            let start = std::time::Instant::now();
            let whole: Vec<Vec<i128>> = inputs
                .iter()
                .map(|(classes, residues, masses, totals)| {
                    let her = |t: usize, x: usize| u128::from(masses[t * BA + x]);
                    strand_bank(&field, &glue, &off, bw, &anchors, residues, classes, &her, totals, BA).unwrap().g.dense()
                })
                .collect();
            let whole_strands = start.elapsed().as_micros();
            let start = std::time::Instant::now();
            let mut dense = vec![0i128; off.end];
            for g in &whole {
                for (d, &v) in dense.iter_mut().zip(g) {
                    *d += v;
                }
            }
            let whole_sum = start.elapsed().as_micros();
            drop(whole);
            let start = std::time::Instant::now();
            let mut sum = BankCovector::of(&off, bw);
            for (classes, residues, masses, totals) in &inputs {
                let her = |t: usize, x: usize| u128::from(masses[t * BA + x]);
                strand_bank_into(&field, &glue, &off, bw, &anchors, residues, classes, &her, totals, BA, &mut sum).unwrap();
            }
            let rows_strands = start.elapsed().as_micros();
            let start = std::time::Instant::now();
            let mut rows = vec![0i128; off.end];
            sum.add_into(&mut rows);
            let rows_sum = start.elapsed().as_micros();
            assert!(rows == dense && dense.iter().any(|&v| v != 0));
            // milliseconds to one decimal from microseconds, nearest, in integers (the guard lints bar a float in this crate)
            let ms = |us: u128| format!("{}.{}", (us + 50) / 1000, (us + 50) % 1000 / 100);
            println!(
                "BANK_ROWS rep={rep} strands={strands} places={} whole: strands_ms={} sum_ms={} | rows: strands_ms={} sum_ms={} rows={} same_bits=true",
                strands * n,
                ms(whole_strands),
                ms(whole_sum),
                ms(rows_strands),
                ms(rows_sum),
                sum.rows.len()
            );
        }
    }

    /// Parts that do not fit each other are refused, typed, and a gate's read past its chart is refused by the chart.
    #[test]
    fn a_strand_whose_parts_do_not_fit_is_refused() {
        let field = tiny();
        let t = toy();
        let mut glue = live(&t);
        let short = &t.residues[1..];
        assert!(strand_bank(&field, &glue, &t.off, W, &t.anchors, short, &t.classes, &her, &t.totals, A).is_err());
        let mut far = t.residues.clone();
        far[0] = [61, 0];
        assert!(strand_bank(&field, &glue, &t.off, W, &t.anchors, &far, &t.classes, &her, &t.totals, A).is_err());
        glue[t.off.gate_b] = i32::MAX;
        assert!(strand_bank(&field, &glue, &t.off, W, &t.anchors, &t.residues, &t.classes, &her, &t.totals, A).is_err());
    }
}
