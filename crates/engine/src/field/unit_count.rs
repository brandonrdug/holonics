//! [definition; the formal thread's law of November 29 13:07 UTC and its chart of 18:05 UTC; `agent-inferred` in its grains] **The face
//! counts the units met in the passage** (`Scale::face_count`): a store charged by each epoch's successor and read at that unit's slot,
//! the October leaky count (atlas `hnn.leaky-count`) with a held unit's address as its slot, on octaves of the level's own clock.
//!
//! ```text
//! count    c_(u,o)(j) = Σ_(j' < j) ρ_o^(j − j') 1[u_(j'+1) = u]     each compared epoch's held successor, every count decayed a closed epoch
//! decay    ρ_o = e^(−1/P_o),  P_o = 2^o epochs, o = 1 … 10 (2 to 1,024: the sixteen long held rows run 3,702 places at 3.86 a epoch,
//!          959 epochs)
//! bias     b_u = log₂ (n_u + Σ_o κ_o c_(u,o)),   n_u = 2^(b₀(r₀(u)) + b₁(r₁(u))), the face's own bias of the unit
//! logit    z(u) = Σ_i W_i(r_i(u)) x̂ + b_u = the face's logit + log₂ (1 + A_u / n_u),   A_u = Σ_o κ_o c_(u,o)
//! slopes   κ_o = 2^(η_o), η_o held on the faces' grain (bits); ∂z(u)/∂η_o = κ_o c_(u,o) / (n_u + A_u),  ∂z(u)/∂b_i = n_u / (n_u + A_u)
//! ```
//!
//! The slopes are held as their logarithms so a deposit moves `κ` by a part of itself (the formal thread, 18:05 UTC): a logit chart fixes
//! a bias only up to a shift `s` its partition absorbs, so `n_u` is a count in a unit the chart lets drift while `c` counts meetings, and
//! the count's term keeps one meaning under the shift only when its weight is carried in the slow count's unit, `κ e^s` (Lean
//! `count_bias_shift`). On W141c's lap, `κ` held on the material's grain moved in steps of 1/32 counted from no unit, about 0.19 a lap.
//! An octave the count founds nothing at stands at [`COUNT_OFF`], where the exponential's face reads `κ = 0` and its covector is zero.
//! A unit never met keeps its own logit; a unit met earlier in the passage gains as its passage count grows against its own mass. A store
//! and never a cache: each slot is charged by the flux of the passage's units, leaks by its octave's fade, and is read through the face's
//! port at the unit's own logit; its slots are the held vocabulary's, fixed by the units the store founded. Why: on the sixteen long held
//! rows the face coded under her spelling 0.22 to 0.24 of the units last met past her skins against 0.32 to 0.33 of units new to the
//! passage (W140k and W139b's ends), and the slow store read into the face (`Scale::face_bank`) moved that share by 0.02: no part of the
//! level counted a unit's own recurrence in the passage.

use super::unit_face::{FaceOffsets, FaceUnits, compared_epochs};
use super::unit_join::pow2;
use super::*;
use std::collections::BTreeMap;

/// The count's octaves: `P_o = 2^o` epochs for `o = 1 … COUNT_OCTAVES`, from the shortest fade a closed epoch can hold (two) to the
/// long held rows' own length (959 epochs, under `2^10`).
pub const COUNT_OCTAVES: usize = 10;

/// An octave whose count the tension founds nothing at: its logarithm at the carrier's floor, where the exponential's face reads `κ = 0`
/// (its whole part lies past every place the face holds) and the octave's covector, `κ c / (n + A)`, is zero, so no deposit moves it.
pub const COUNT_OFF: i32 = i32::MIN;

/// One counted unit at one epoch: its held index, its logit's term `log₂ (1 + A/n)` on `2^(−16)` bits, and each octave's count over the
/// unit's mass with the count's, `c / (n + A)`, on `2^(−24)`.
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

/// `v · 2^z` for a count `v` on `2^(−24)` and `z` on `2^(−16)` bits, on `2^(−24)`, through the exponential's face.
fn scaled(field: &Constitution, v: i64, z: i64) -> i64 {
    if z <= 0 {
        ((v as i128 * pow2(field, z) as i128) >> UNIT_BITS) as i64
    } else {
        let (whole, frac) = (z >> FACE_BITS, z & ((1 << FACE_BITS) - 1));
        fit64(((v as i128 * pow2(field, frac - (1 << FACE_BITS)) as i128) >> (UNIT_BITS - 1)) << whole.min(UNIT_BITS as i64)).unwrap_or(i64::MAX)
    }
}

/// The slopes `κ_o = 2^(η_o)` on `2^(−24)`, each `η_o` on `2^(−16)` bits (the level's glue at the count's offset); [`COUNT_OFF`] reads zero.
pub fn count_kappa(field: &Constitution, eta: &[i32]) -> [i64; COUNT_OCTAVES] {
    let mut out = [0i64; COUNT_OCTAVES];
    for (slot, &e) in out.iter_mut().zip(eta) {
        *slot = scaled(field, 1 << COVECTOR_BITS, e as i64);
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
/// bits and each octave's count over the joined mass, `c / (n + A)`, on `2^(−24)`, with the slopes `kappa` on `2^(−24)`
/// ([`count_kappa`]) and the face's biases at `off`. Where `κ = 0` the term is zero and the count stands over the bias's own mass.
pub fn count_terms(field: &Constitution, glue: &[i32], off: &FaceOffsets, fu: &FaceUnits, kappa: &[i64; COUNT_OCTAVES], counts: &[(usize, [i64; COUNT_OCTAVES])]) -> Vec<CountTerm> {
    let mut out = Vec::with_capacity(counts.len());
    for &(u, c) in counts {
        // log₂ n_u, the unit's own bias, on 2^(−16) bits
        let b = glue[off.b[0] + fu.residues[0][fu.unit[u][0]]] as i64 + glue[off.b[1] + fu.residues[1][fu.unit[u][1]]] as i64;
        // A on 2^(−48) meetings
        let a: i128 = kappa.iter().zip(&c).map(|(&k, &v)| k as i128 * v as i128).sum();
        let term = if a > 0 { softplus2(field, log2_count(a as u128) - ((2 * COVECTOR_BITS as i64) << FACE_BITS) - b) } else { 0 };
        // 1/(n + A) = 2^(−(b + term))
        let mut w = [0i64; COUNT_OCTAVES];
        for (slot, &v) in w.iter_mut().zip(&c) {
            *slot = scaled(field, v, -(b + term));
        }
        out.push((u, term, w));
    }
    out
}

/// [definition] **A stream's count terms at each epoch** ([`strand_counts`] read through [`count_terms`]): the level's `glue` with its
/// face at `off` and the slopes' logarithms at `at`, the stream's cut `anchors` over its written `classes`.
#[allow(clippy::too_many_arguments)]
pub fn strand_count_terms(field: &Constitution, glue: &[i32], off: &FaceOffsets, at: usize, fu: &FaceUnits, anchors: &[usize], classes: &[usize], alphabet: usize) -> Vec<Vec<CountTerm>> {
    let compared = compared_epochs(anchors, classes, alphabet, fu);
    let kappa = count_kappa(field, &glue[at..at + COUNT_OCTAVES]);
    strand_counts(field, &compared, anchors.len()).iter().map(|c| count_terms(field, glue, off, fu, &kappa, c)).collect()
}

/// Each counted unit's logit term, what the face adds to its logit (`face_masses`' `extra`).
pub fn count_extras(terms: &[CountTerm]) -> Vec<(usize, i64)> {
    terms.iter().map(|&(u, t, _)| (u, t)).collect()
}

/// [definition] **The count's covector at one epoch** ([module](self)): with each counted unit's share less its target's (`shares`, on
/// `2^(−24)`, as `face_read_counted` returns them), the slopes' logarithms' `Σ_u (p_u − q_u) κ_o c / (n + A)` into `g[at..]` (on
/// `2^(−24)`, a bias's grain: `η` and `z` are both bits), released once an epoch, and each counted unit's bias's share of its own term,
/// `−(p_u − q_u)(1 − n/(n + A))` into its two residues' biases (on `2^(−24)`: the face's own covector there reads `∂z/∂b = 1`, and the
/// count leaves `n/(n + A)`). `g` is the level's glue's covector, `kappa` the slopes on `2^(−24)`.
#[allow(clippy::too_many_arguments)]
pub fn count_return(field: &Constitution, terms: &[CountTerm], shares: &[(usize, i64)], off: &FaceOffsets, fu: &FaceUnits, kappa: &[i64; COUNT_OCTAVES], at: usize, g: &mut [i128]) {
    let one = 1i128 << COVECTOR_BITS;
    let mut slopes = [0i128; COUNT_OCTAVES];
    for (&(u, term, w), &(v, d)) in terms.iter().zip(shares) {
        debug_assert_eq!(u, v);
        for ((slot, &x), &k) in slopes.iter_mut().zip(&w).zip(kappa) {
            *slot += d as i128 * x as i128 * k as i128;
        }
        if term != 0 {
            let kept = (pow2(field, -term) >> (UNIT_BITS - COVECTOR_BITS)) as i128;
            let corr = release(-(d as i128) * (one - kept), COVECTOR_BITS);
            for i in 0..2 {
                g[off.b[i] + fu.residues[i][fu.unit[u][i]]] += corr;
            }
        }
    }
    for (slot, s) in g[at..at + COUNT_OCTAVES].iter_mut().zip(slopes) {
        *slot += release(s, 2 * COVECTOR_BITS);
    }
}

/// [measurement; the founding law of October 24 (atlas `contact.tension-founds-face`) read on the count, the formal thread's chart of
/// November 29 18:05 UTC] **The count's tension at one compared epoch**, at the slopes `terms` were read at: with the face's held masses
/// `m` over `total` (the counted terms in them) and the held target `t`, each counted unit's `x_(u,o) = c_(u,o)/(n_u + A_u)` (the natural
/// logit's slope in `κ`, [`count_terms`]), adds `g_o += x_(t,o) − E_p x_o` (on `2^(−48)`) and `H_(o,o') += E_p[x_o x_o'] − E_p x_o E_p x_o'`
/// (on `2^(−72)`): the code's descent covector in `κ`, in nats, and its curvature (the Fisher information of the face in `κ`), whose
/// steps `κ + H⁺ g` the founding takes while the code falls. A reading.
#[allow(clippy::too_many_arguments)]
pub fn count_tension_at(m: &[u128], total: u128, t: usize, terms: &[CountTerm], g: &mut [i128; COUNT_OCTAVES], h: &mut [[i128; COUNT_OCTAVES]; COUNT_OCTAVES]) {
    let mut ex = [0i128; COUNT_OCTAVES];
    let mut exx = [[0i128; COUNT_OCTAVES]; COUNT_OCTAVES];
    for &(u, _, x) in terms {
        let p = ((m[u] << COVECTOR_BITS) / total.max(1)) as i128;
        for o in 0..COUNT_OCTAVES {
            ex[o] += p * x[o] as i128;
            if u == t {
                g[o] += (x[o] as i128) << COVECTOR_BITS;
            }
            for q in 0..COUNT_OCTAVES {
                exx[o][q] += p * x[o] as i128 * x[q] as i128;
            }
        }
    }
    for o in 0..COUNT_OCTAVES {
        g[o] -= ex[o];
        for q in 0..COUNT_OCTAVES {
            h[o][q] += exx[o][q] - ((ex[o] * ex[q]) >> COVECTOR_BITS);
        }
    }
}

#[cfg(test)]
mod unit_count_tests {
    use super::super::unit_face::{face_len, face_read_counted};
    use super::*;

    /// The counts decay by their octave a closed epoch and are charged by each epoch's held successor after that epoch's face reads them;
    /// a term is zero where every octave is off and rises with `κ`; and the slopes' logarithms' and the biases' covectors move the code as
    /// small steps of them do.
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
        // κ = 2^η: η = 0 reads one, −1 a half, off nothing
        assert_eq!(count_kappa(&field, &[0, -(1 << FACE_BITS), COUNT_OFF]), [one, one / 2, 0, 0, 0, 0, 0, 0, 0, 0]);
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
        glue[at..].copy_from_slice(&[COUNT_OFF; COUNT_OCTAVES]);
        let counts = [(0usize, [3 * one; COUNT_OCTAVES])];
        let kappa_of = |glue: &[i32]| count_kappa(&field, &glue[at..]);
        assert_eq!(count_terms(&field, &glue, &off, &fu, &kappa_of(&glue), &counts)[0].1, 0);
        // n = 1 (the biases at zero) and A = 10 κ 3 meetings: log₂ 4 at κ = 1/10, log₂ 7 at κ = 1/5 (on 2^(−16) bits), each κ
        // as the nearest word on 2^(−24)
        let t1 = count_terms(&field, &glue, &off, &fu, &[1_677_722; COUNT_OCTAVES], &counts)[0].1;
        let t2 = count_terms(&field, &glue, &off, &fu, &[3_355_443; COUNT_OCTAVES], &counts)[0].1;
        assert!((t1 - (2 << FACE_BITS)).abs() < 64 && (t2 - 183_983).abs() < 64, "{t1} {t2}");
        // the covectors against the code's moves, at κ = 1/16 and a counted unit's bias off zero
        glue[at..].copy_from_slice(&[-(4 << FACE_BITS); COUNT_OCTAVES]);
        glue[off.b[0] + fu.residues[0][fu.unit[0][0]]] = -(1 << (FACE_BITS - 1));
        let x = [1i32 << FACE_BITS, 0, -(1 << (FACE_BITS - 1)), 1 << (FACE_BITS - 2)];
        let code_at = |glue: &[i32], t: usize| {
            let terms = count_terms(&field, glue, &off, &fu, &kappa_of(glue), &counts);
            face_read_counted(&field, glue, &off, d1, &x, &fu, Some(t), None, &count_extras(&terms)).unwrap().0
        };
        for t in [0, 2] {
            let kappa = kappa_of(&glue);
            let terms = count_terms(&field, &glue, &off, &fu, &kappa, &counts);
            let mut g = vec![0i128; glue.len()];
            let (_, shares) = face_read_counted(&field, &glue, &off, d1, &x, &fu, Some(t), Some(&mut g), &count_extras(&terms)).unwrap();
            count_return(&field, &terms, &shares, &off, &fu, &kappa, at, &mut g);
            // a slope's logarithm and a counted unit's bias: steps of 2^(−6) bits on their 2^(−16), covectors on 2^(−24), the code on 2^(−20)
            let bi = off.b[0] + fu.residues[0][fu.unit[0][0]];
            for (n, what) in [(at, "slope"), (bi, "bias")] {
                let step = 1i32 << (FACE_BITS - 6);
                let mut up = glue.clone();
                up[n] += step;
                let mut down = glue.clone();
                down[n] -= step;
                let moved = code_at(&up, t) - code_at(&down, t);
                let predicted = (g[n] * 2 * step as i128) >> (COVECTOR_BITS + FACE_BITS - READ_BITS);
                assert!((moved as i128 - predicted).abs() <= 2 + predicted.abs() / 8, "{what}, target {t}: moved {moved} against {predicted}");
            }
        }
        // the tension at κ = 0 (every octave off): its covector is the code's descent in κ, its curvature positive on the counted octaves
        glue[at..].copy_from_slice(&[COUNT_OFF; COUNT_OCTAVES]);
        let fm = super::super::unit_face::face_masses(&field, &glue, &off, d1, &x, &fu, &[]);
        let terms = count_terms(&field, &glue, &off, &fu, &kappa_of(&glue), &counts);
        let (mut g, mut h) = ([0i128; COUNT_OCTAVES], [[0i128; COUNT_OCTAVES]; COUNT_OCTAVES]);
        count_tension_at(&fm.m, fm.total, 0, &terms, &mut g, &mut h);
        assert!(g.iter().all(|&v| v > 0) && h[0][0] > 0, "the target counted: every octave's tension pulls κ up");
        let (mut g2, mut h2) = ([0i128; COUNT_OCTAVES], [[0i128; COUNT_OCTAVES]; COUNT_OCTAVES]);
        count_tension_at(&fm.m, fm.total, 2, &terms, &mut g2, &mut h2);
        assert!(g2.iter().all(|&v| v < 0) && h2 == h, "another target: the tension pushes κ down, the curvature is the face's alone");
    }
}
