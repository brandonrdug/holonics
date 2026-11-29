//! [definition; the formal thread's law of November 29 13:07 UTC; `agent-inferred` in its grains] **The face counts the units met in
//! the passage** (`Scale::face_count`): a store charged by each epoch's successor and read at that unit's slot, the October leaky count
//! (atlas `hnn.leaky-count`) with a held unit's address as its slot, on octaves of the level's own clock.
//!
//! ```text
//! count    c_(u,o)(j) = Σ_(j' < j) ρ_o^(j − j') 1[u_(j'+1) = u]     each compared epoch's held successor, every count decayed a closed epoch
//! decay    ρ_o = e^(−1/P_o),  P_o = 2^o epochs, o = 1 … 10 (2 to 1,024: the sixteen long held rows run 3,702 places at 3.86 a epoch,
//!          959 epochs)
//! bias     b_u = log₂ (n_u + Σ_o κ_o⁺ c_(u,o)),   n_u = 2^(b₀(r₀(u)) + b₁(r₁(u))), the face's own bias of the unit
//! logit    z(u) = Σ_i W_i(r_i(u)) x̂ + b_u = the face's logit + log₂ (1 + A_u / n_u),   A_u = Σ_o κ_o⁺ c_(u,o)
//! slopes   κ_o ≥ 0 on the material's grain, founded at zero; ∂z(u)/∂κ_o = c_(u,o) / ((n_u + A_u) ln 2), ∂z(u)/∂b_i = n_u / (n_u + A_u)
//! ```
//!
//! At `κ = 0` every logit is the face's own and its covector is live (the count over the bias's mass). A unit never met keeps its own
//! logit; a unit met earlier in the passage gains as its passage count grows against its own mass. A store and never a cache: each slot
//! is charged by the flux of the passage's units, leaks by its octave's fade, and is read through the face's port at the unit's own
//! logit; its slots are the held vocabulary's, fixed by the units the store founded. Why: on the sixteen long held rows the face coded under
//! her spelling 0.22 to 0.24 of the units last met past her skins against 0.32 to 0.33 of units new to the passage (W140k and W139b's
//! ends), and the slow store read into the face (`Scale::face_bank`) moved that share by 0.02: no part of the level counted a unit's
//! own recurrence in the passage.

use super::unit_face::{FaceOffsets, FaceUnits, compared_epochs};
use super::unit_join::pow2;
use super::*;
use std::collections::BTreeMap;

/// The count's octaves: `P_o = 2^o` epochs for `o = 1 … COUNT_OCTAVES`, from the shortest fade a closed epoch can hold (two) to the
/// long held rows' own length (959 epochs, under `2^10`).
pub const COUNT_OCTAVES: usize = 10;

/// One counted unit at one epoch: its held index, its logit's term `log₂ (1 + A/n)` on `2^(−16)` bits, and each octave's input to its
/// slope `2^16 c / ((n + A) ln 2)`.
pub type CountTerm = (usize, i64, [i64; COUNT_OCTAVES]);

/// Each octave's decay a closed epoch, `ρ_o = e^(−1/P_o)` on `2^(−24)`, read through the exponential's face (`e^(−1/P) = 2^(−1/(P ln 2))`).
pub fn count_decays(field: &Constitution) -> [i64; COUNT_OCTAVES] {
    let ln2 = crate::ratio::ln2_face();
    let mut out = [0i64; COUNT_OCTAVES];
    for (o, slot) in out.iter_mut().enumerate() {
        let period = 1i128 << (o + 1);
        // −1/(P ln 2) bits on 2^(−16)
        let z = -crate::ratio::div_nearest(1i128 << (FACE_BITS + crate::ratio::LN2_BITS), period * ln2) as i64;
        *slot = (pow2(field, z) >> (UNIT_BITS - COVECTOR_BITS)) as i64;
    }
    out
}

/// `log₂ v` on `2^(−16)` bits for a positive count `v`.
fn log2_count(v: u128) -> i64 {
    let w = 128 - v.max(1).leading_zeros();
    let p = if w <= UNIT_BITS { v << (UNIT_BITS - w) } else { v >> (w - UNIT_BITS) };
    (crate::ratio::log2_face(p, FACE_BITS) + ((w as i128) << FACE_BITS)) as i64
}

/// `log₂ (1 + 2^y)` on `2^(−16)` bits for `y` on `2^(−16)` bits.
fn softplus2(field: &Constitution, y: i64) -> i64 {
    let (lift, z) = if y >= 0 { (y, -y) } else { (0, y) };
    // 1 + 2^z lies in (1, 2]: its half's logarithm, less one
    let half = ((1u128 << UNIT_BITS) + pow2(field, z)) >> 1;
    lift + crate::ratio::log2_face(half, FACE_BITS) as i64 + (1i64 << FACE_BITS)
}

/// [definition] **A stream's counts at each epoch** ([module](self)): over `epochs` epochs of one stream and its compared epochs in
/// their order (`(j, successor)`, [`compared_epochs`]), each epoch's counts of the held units met before it, on `2^(−24)` meetings an
/// octave, as that epoch's face reads them (before its own successor charges its slot). Only slots that hold a count are listed.
pub fn strand_counts(field: &Constitution, compared: &[(usize, Option<usize>)], epochs: usize) -> Vec<Vec<(usize, [i64; COUNT_OCTAVES])>> {
    let rho = count_decays(field);
    let one = 1i64 << COVECTOR_BITS;
    let mut store: BTreeMap<usize, [i64; COUNT_OCTAVES]> = BTreeMap::new();
    let mut next = compared.iter().peekable();
    let mut out = Vec::with_capacity(epochs);
    for j in 0..epochs {
        if j > 0 {
            for c in store.values_mut() {
                for (v, &r) in c.iter_mut().zip(&rho) {
                    *v = release(*v as i128 * r as i128, COVECTOR_BITS) as i64;
                }
            }
        }
        out.push(store.iter().filter(|(_, c)| c.iter().any(|&v| v != 0)).map(|(&u, &c)| (u, c)).collect());
        while let Some(&&(k, successor)) = next.peek() {
            if k > j {
                break;
            }
            next.next();
            if let (true, Some(u)) = (k == j, successor) {
                for v in store.entry(u).or_insert([0; COUNT_OCTAVES]).iter_mut() {
                    *v += one;
                }
            }
        }
    }
    out
}

/// [definition] **The counts' terms at one epoch** ([module](self)): for each counted unit its logit's term `log₂ (1 + A/n)` on `2^(−16)`
/// bits and each octave's input to its slope `2^16 c / ((n + A) ln 2)`, with `κ` (`kappa`, on `2^(−24)`, read from the right at zero) and
/// the face's biases at `off`. Where `κ⁺ = 0` the term is zero and the input the count over the bias's mass.
pub fn count_terms(field: &Constitution, glue: &[i32], off: &FaceOffsets, fu: &FaceUnits, kappa: &[i32], counts: &[(usize, [i64; COUNT_OCTAVES])]) -> Vec<CountTerm> {
    let ln2 = crate::ratio::ln2_face();
    let mut out = Vec::with_capacity(counts.len());
    for &(u, c) in counts {
        // log₂ n_u, the unit's own bias, on 2^(−16) bits
        let b = glue[off.b[0] + fu.residues[0][fu.unit[u][0]]] as i64 + glue[off.b[1] + fu.residues[1][fu.unit[u][1]]] as i64;
        // A on 2^(−48) meetings
        let a: i128 = kappa.iter().zip(&c).map(|(&k, &v)| k.max(0) as i128 * v as i128).sum();
        let term = if a > 0 { softplus2(field, log2_count(a as u128) - ((2 * COVECTOR_BITS as i64) << FACE_BITS) - b) } else { 0 };
        // 1/(n + A) = 2^e with e = −(b + term) on 2^(−16) bits; c 2^e on 2^(−24), then 2^16 over ln 2 (on 2^(−30)): × 2^22 / ln 2
        let e = -(b + term);
        let (whole, frac) = (e >> FACE_BITS, e & ((1 << FACE_BITS) - 1));
        let mut inputs = [0i64; COUNT_OCTAVES];
        for (slot, &v) in inputs.iter_mut().zip(&c) {
            let s24: i128 = if e <= 0 {
                ((v as i128) * pow2(field, e) as i128) >> UNIT_BITS
            } else {
                (((v as i128) * pow2(field, frac - (1 << FACE_BITS)) as i128) >> (UNIT_BITS - 1)) << whole.min(60)
            };
            *slot = fit64(crate::ratio::div_nearest(s24 << (crate::ratio::LN2_BITS + FACE_BITS - COVECTOR_BITS), ln2)).unwrap_or(i64::MAX);
        }
        out.push((u, term, inputs));
    }
    out
}

/// [definition] **A stream's count terms at each epoch** ([`strand_counts`] read through [`count_terms`]): the level's `glue` with its
/// face at `off` and `κ` at `at`, the stream's cut `anchors` over its written `classes`.
#[allow(clippy::too_many_arguments)]
pub fn strand_count_terms(field: &Constitution, glue: &[i32], off: &FaceOffsets, at: usize, fu: &FaceUnits, anchors: &[usize], classes: &[usize], alphabet: usize) -> Vec<Vec<CountTerm>> {
    let compared = compared_epochs(anchors, classes, alphabet, fu);
    let kappa = &glue[at..at + COUNT_OCTAVES];
    strand_counts(field, &compared, anchors.len()).iter().map(|c| count_terms(field, glue, off, fu, kappa, c)).collect()
}

/// Each counted unit's logit term, what the face adds to its logit (`face_masses`' `extra`).
pub fn count_extras(terms: &[CountTerm]) -> Vec<(usize, i64)> {
    terms.iter().map(|&(u, t, _)| (u, t)).collect()
}

/// [definition] **The count's covector at one epoch** ([module](self)): with each counted unit's share less its target's (`shares`, on
/// `2^(−24)`, as `face_read_counted` returns them), the slopes' `Σ_u (p_u − q_u) 2^16 c / ((n + A) ln 2)` into `g[at..]` (on `2^(−40)`,
/// a matrix's grain over the material's) and each counted unit's bias's share of its own term, `−(p_u − q_u)(1 − n/(n + A))` into its two
/// residues' biases (on `2^(−24)`: the face's own covector there reads `∂z/∂b = 1`, and the count leaves `n/(n + A)`). `g` is the level's
/// glue's covector.
pub fn count_return(field: &Constitution, terms: &[CountTerm], shares: &[(usize, i64)], off: &FaceOffsets, fu: &FaceUnits, at: usize, g: &mut [i128]) {
    let one = 1i128 << COVECTOR_BITS;
    for (&(u, term, inputs), &(v, d)) in terms.iter().zip(shares) {
        debug_assert_eq!(u, v);
        for (slot, &x) in g[at..at + COUNT_OCTAVES].iter_mut().zip(&inputs) {
            *slot += d as i128 * x as i128;
        }
        if term != 0 {
            let kept = (pow2(field, -term) >> (UNIT_BITS - COVECTOR_BITS)) as i128;
            let corr = release(-(d as i128) * (one - kept), COVECTOR_BITS);
            for i in 0..2 {
                g[off.b[i] + fu.residues[i][fu.unit[u][i]]] += corr;
            }
        }
    }
}

#[cfg(test)]
mod unit_count_tests {
    use super::super::unit_face::{face_len, face_read_counted};
    use super::*;

    /// The counts decay by their octave a closed epoch and are charged by each epoch's held successor after that epoch's face reads them;
    /// a term is zero at `κ = 0` and rises with `κ`; and the slopes' and the biases' covectors move the code as small steps of them do.
    #[test]
    fn a_unit_met_before_is_counted_and_its_slopes_move_the_code_as_their_covector_says() {
        let d = Declaration { alphabet: 5, width: 8, heads: 2, modes: 3, still: 0, contacts: 4, ticks: 2, frames: 2, reach: 16, lanes: 1, depth: 0, carry: 0, triads: 0, opening: false, junction: false, mark: false, loud: false, crossing: false, closed: 0, pump: false, lane_leak: false, friction: false, friction_gate: false, fade: false, fade_rate: false, twin: false };
        // one key octet a draw, a multiplicative hash's top octet
        let keys: Vec<u8> = (0..1u32 << (FACE_BITS - 1)).map(|i| i.wrapping_mul(2654435761).to_be_bytes()[0]).collect();
        let field = Constitution::found(d, &keys).unwrap();
        let rho = count_decays(&field);
        // e^(−1/2) and e^(−1/1024) on 2^(−24), within the exponential's face's grain (its exponent read on 2^(−16) bits)
        for (got, want) in [(rho[0], 10_175_841i64), (rho[COUNT_OCTAVES - 1], 16_760_838)] {
            assert!((got - want).abs() <= want >> FACE_BITS, "{got} against {want}");
        }
        let one = 1i64 << COVECTOR_BITS;
        // epochs 0 and 1 have unit 1 as successor, epoch 2 is not compared, epoch 3 escapes, epoch 4 has unit 0
        let compared = [(0, Some(1)), (1, Some(1)), (3, None), (4, Some(0))];
        let c = strand_counts(&field, &compared, 6);
        assert!(c[0].is_empty());
        // the charge of epoch 0, decayed once by its octave
        assert_eq!(c[1], vec![(1, rho)]);
        assert_eq!(c[2].len(), 1);
        assert!(c[2][0].1[0] < c[2][0].1[COUNT_OCTAVES - 1] && c[2][0].1[COUNT_OCTAVES - 1] < 2 * one);
        assert_eq!(c[5].len(), 2);
        let mut u = super::super::units::Units::new(64, 4).unwrap();
        for w in [171u128, 1000, 2000] {
            u.charge_cells(2, w, 1, 0, 0);
        }
        u.founded[2] = 3;
        let fu = FaceUnits::of(&u);
        let d1 = 4;
        let off = FaceOffsets::at(0, u.periods, d1);
        let at = face_len(u.periods, d1);
        let mut glue = vec![0i32; at + COUNT_OCTAVES];
        let counts = [(0usize, [3 * one; COUNT_OCTAVES])];
        assert_eq!(count_terms(&field, &glue, &off, &fu, &glue[at..], &counts)[0].1, 0);
        // n = 1 (the biases at zero) and A = 10 κ 3 meetings: log₂ 4 at κ = 1/10, log₂ 7 at κ = 1/5 (on 2^(−16) bits)
        let kappa = |k: i32| [k; COUNT_OCTAVES];
        let t1 = count_terms(&field, &glue, &off, &fu, &kappa(1_677_722), &counts)[0].1;
        let t2 = count_terms(&field, &glue, &off, &fu, &kappa(3_355_443), &counts)[0].1;
        assert!((t1 - (2 << FACE_BITS)).abs() < 64 && (t2 - 183_978).abs() < 64, "{t1} {t2}");
        // the covectors against the code's moves, at a live κ and biases off zero
        glue[at..].copy_from_slice(&kappa(1 << (MATERIAL_BITS - 4)));
        glue[off.b[0] + fu.residues[0][fu.unit[0][0]]] = -(1 << (FACE_BITS - 1));
        let x = [1i32 << FACE_BITS, 0, -(1 << (FACE_BITS - 1)), 1 << (FACE_BITS - 2)];
        let code_at = |glue: &[i32], t: usize| {
            let terms = count_terms(&field, glue, &off, &fu, &glue[at..], &counts);
            face_read_counted(&field, glue, &off, d1, &x, &fu, Some(t), None, &count_extras(&terms)).unwrap().0
        };
        for t in [0, 2] {
            let terms = count_terms(&field, &glue, &off, &fu, &glue[at..], &counts);
            let mut g = vec![0i128; glue.len()];
            let (_, shares) = face_read_counted(&field, &glue, &off, d1, &x, &fu, Some(t), Some(&mut g), &count_extras(&terms)).unwrap();
            count_return(&field, &terms, &shares, &off, &fu, at, &mut g);
            // a slope: a step of 2^(−8) on its 2^(−24); its covector on 2^(−40), the code on 2^(−20)
            let step = 1i32 << (COVECTOR_BITS - 8);
            let mut up = glue.clone();
            up[at] += step;
            let mut down = glue.clone();
            down[at] -= step;
            let moved = code_at(&up, t) - code_at(&down, t);
            let predicted = (g[at] * 2 * step as i128) >> (2 * COVECTOR_BITS - READ_BITS + FACE_BITS);
            assert!((moved as i128 - predicted).abs() <= 2 + predicted.abs() / 8, "slope, target {t}: moved {moved} against {predicted}");
            // the counted unit's bias: a step of 2^(−6) on its 2^(−16); its covector on 2^(−24)
            let bi = off.b[0] + fu.residues[0][fu.unit[0][0]];
            let step = 1i32 << (FACE_BITS - 6);
            let mut up = glue.clone();
            up[bi] += step;
            let mut down = glue.clone();
            down[bi] -= step;
            let moved = code_at(&up, t) - code_at(&down, t);
            let predicted = (g[bi] * 2 * step as i128) >> (COVECTOR_BITS + FACE_BITS - READ_BITS);
            assert!((moved as i128 - predicted).abs() <= 2 + predicted.abs() / 8, "bias, target {t}: moved {moved} against {predicted}");
        }
    }
}
