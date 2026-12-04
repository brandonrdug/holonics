//! [definition; the review of November 27, its step 3; the formal thread's laws of November 28 18:32 and 18:54 UTC; `agent-inferred` in
//! its grains] **The level joins her face by its news, under a located exponent**: at a known place `t` inside epoch `e`, its prefix `π`
//! the epoch's symbols before `t`, the level's face after epoch `e − 1` either continues `π` by a held unit or does not; its two paths,
//! as a ratio to her face, join her face by a product with an exponent of its own.
//!
//! ```text
//! masses   μ(u) = (1 − p_esc) p(u) over the held units, μ_esc = p_esc     (the face's joint after epoch e − 1, on 2^(−62))
//! sums     S_⊐ = Σ_(u ⊐ π) μ(u),  S_= = μ(u = π),  S_⊐x = Σ_(u ⊒ πx) μ(u),  f(x) = S_⊐x / S_⊐
//! odds     ρ = log₂ S_⊐ − log₂ (S_= + μ_esc · P_her(π)),  α = σ₂(ρ)     P_her(π) her own spelling of the prefix as it ran, held as read
//! news     r(x) = 1 − α + α f(x) / p_her(x)                                 the level's two paths over her face (her face held as read)
//! join     p(x) = p_her(x) · r(x)^λ / Z_λ,  λ = g + a ρ                     g and a on the material's grain, both zero at founding
//! covector her face p − q (the joined face against the written letter);  the exponent (E_p[log₂ r] − log₂ r(x_t)) · (1, ρ)
//! ```
//!
//! At `λ = 0` the join is her face exactly and costs nothing, and the exponent's covector is live there; `λ = 1` is the two paths'
//! mixture, which the exponent reaches only as far as the level's news pays (Lean `flat_factor_normalizes`, `mixture_with_flat_le`: a
//! mixture with a component under the face it mixes with pays its weight's share, as the mixture at `λ = 1` did on W136ef, +0.134 bits a
//! place on 20 rows). Where no held unit continues `π`, `α = 0`, `r ≡ 1` and her face stands. The face keeps its own comparison (step 2):
//! the join's covector reaches her and the exponent alone.

use super::unit_face::{FaceOffsets, FaceUnits, face_masses, mass};
use super::*;
use std::collections::HashMap;

/// The join's entries in the level's glue after the face's blocks: `g` and `a`, both on the material's grain.
pub const JOIN_LEN: usize = 2;

/// The join's families, `(start, len, grain)`, for the deposit: `g` then `a`.
pub fn join_families(at: usize, glue_at: usize) -> [(usize, usize, u32); 2] {
    [(glue_at + at, 1, MATERIAL_BITS), (glue_at + at + 1, 1, MATERIAL_BITS)]
}

/// The held units' prefixes: a node for each prefix of a held unit's spelling, keyed by its length and its word, with the units below it
/// (the node's own unit among them, where one is spelled by it) and that unit.
#[derive(Clone, Debug, Default)]
pub struct UnitTrie {
    pub alphabet: usize,
    node: HashMap<(usize, u128), usize>,
    pub below: Vec<Vec<usize>>,
    pub exact: Vec<Option<usize>>,
}

impl UnitTrie {
    /// The prefixes of `fu`'s held units over an alphabet of `alphabet` symbols (a unit's word is its symbols in that base, the first the
    /// most significant: [`super::unit_face::compared_epochs`]' fold).
    pub fn of(fu: &FaceUnits, alphabet: usize) -> Self {
        let mut t = Self {
            alphabet,
            node: HashMap::new(),
            below: Vec::new(),
            exact: Vec::new(),
        };
        t.at(0, 0);
        let a = alphabet as u128;
        let mut units: Vec<(&(usize, u128), &usize)> = fu.index.iter().collect();
        units.sort_by_key(|(_, n)| **n);
        for (&(k, w), &n) in units {
            for len in 0..=k {
                let v = w / a.pow((k - len) as u32);
                let node = t.at(len, v);
                t.below[node].push(n);
                if len == k {
                    t.exact[node] = Some(n);
                }
            }
        }
        t
    }

    fn at(&mut self, len: usize, v: u128) -> usize {
        let next = self.below.len();
        let id = *self.node.entry((len, v)).or_insert(next);
        if id == next {
            self.below.push(Vec::new());
            self.exact.push(None);
        }
        id
    }

    /// The node spelled by a prefix of `len` symbols whose word is `v`, where a held unit continues it or is it.
    pub fn get(&self, len: usize, v: u128) -> Option<usize> {
        self.node.get(&(len, v)).copied()
    }
}

/// A strand's join ([module](self)), one entry a known place, each `None` where the join does not reach it: the joined face, the
/// joined face's covector against the target (`p − q` on `2^(−24)`, where a target is compared), and that target's joined share
/// `(mass, total)`; and the exponent's covector `(g, a)` on `2^(−40)`.
#[derive(Clone, Debug, Default)]
pub struct StrandJoin {
    pub faces: Vec<Option<TowerFace>>,
    pub rows: Vec<Option<Vec<i64>>>,
    pub share: Vec<Option<(u128, u128)>>,
    pub slopes: [i128; 2],
}

/// `2^z` for `z ≤ 0` on `2^(−16)` bits, on `2^(−62)` ([`mass`] reads it on `2^(−60)`: a face's fraction `2^(f − 1)` on `2^(−62)`,
/// halved).
pub(super) fn pow2(field: &Constitution, z: i64) -> u128 {
    mass(field, z) << (UNIT_BITS - mass(field, 0).ilog2())
}

/// `log₂ (num/den)` on `2^(−20)` bits for positive `num` and `den`.
fn log2_ratio(num: u128, den: u128) -> i64 {
    if num <= den { -face_code(num, den) } else { face_code(den, num) }
}

/// One epoch's face as masses on `2^(−62)`: each held unit's `μ(u)` and the escape's `μ_esc`.
struct EpochMu {
    mu: Vec<u128>,
    esc: u128,
}

fn epoch_mu(field: &Constitution, glue: &[i32], off: &FaceOffsets, d1: usize, x: &[i32], fu: &FaceUnits, extra: &[(usize, i64)]) -> EpochMu {
    let fm = face_masses(field, glue, off, d1, x, fu, extra);
    let both = fm.m_esc + fm.m_hold;
    let hold = (fm.m_hold << UNIT_BITS) / both;
    EpochMu {
        mu: fm.m.iter().map(|&m| hold * m / fm.total).collect(),
        esc: (fm.m_esc << UNIT_BITS) / both,
    }
}

/// [definition] **The join at one place** ([module](self)): her face there (`mass(x)`, `total`), the prefix of `len` symbols spelled
/// `word`, her code of it on `2^(−20)` bits, the epoch's face, the slopes; the joined face over her letters, and `ρ` on `2^(−16)` bits
/// with each letter's `log₂ r` on `2^(−16)` bits and `λ` on `2^(−24)`. `None` where no held unit continues the prefix.
#[allow(clippy::too_many_arguments)]
fn join_at(
    field: &Constitution,
    trie: &UnitTrie,
    m: &EpochMu,
    her: &dyn Fn(usize) -> u128,
    total: u128,
    letters: usize,
    len: usize,
    word: u128,
    prefix: i64,
    g: i64,
    a_slope: i64,
) -> Option<(TowerFace, i64, Vec<i64>, i128)> {
    let node = trie.get(len, word)?;
    let exact = trie.exact[node].map_or(0, |u| m.mu[u]);
    let sum = |n: usize| -> u128 { trie.below[n].iter().map(|&v| m.mu[v]).sum() };
    let s_cont = sum(node) - exact;
    if s_cont == 0 {
        return None;
    }
    let p_her = pow2(field, -(release(prefix as i128, READ_BITS - FACE_BITS) as i64));
    let d = (exact + ((m.esc * p_her) >> UNIT_BITS)).max(1);
    let rho = release(log2_ratio(s_cont, d) as i128, READ_BITS - FACE_BITS) as i64;
    let one = 1u128 << COVECTOR_BITS;
    // α = S_⊐ / (S_⊐ + D) on 2^(−24)
    let alpha = ((s_cont << COVECTOR_BITS) + (s_cont + d) / 2) / (s_cont + d);
    // λ on 2^(−24): g + a ρ
    let lambda = g as i128 + release(a_slope as i128 * rho as i128, FACE_BITS);
    let a = trie.alphabet;
    let mut lr = vec![0i64; letters];
    let mut e = vec![0i64; letters];
    for x in 0..letters {
        let h = her(x);
        if h == 0 {
            continue;
        }
        let h62 = (h << UNIT_BITS) / total.max(1);
        let s_x = if x < a { trie.get(len + 1, word * a as u128 + x as u128).map_or(0, sum) } else { 0 };
        let f62 = (s_x << UNIT_BITS) / s_cont;
        let mix = (((one - alpha) * h62 + alpha * f62 + one / 2) >> COVECTOR_BITS).max(1);
        lr[x] = release(log2_ratio(mix, h62.max(1)) as i128, READ_BITS - FACE_BITS) as i64;
        e[x] = release(lambda * lr[x] as i128, MATERIAL_BITS) as i64;
    }
    let top = (0..letters).filter(|&x| her(x) > 0).map(|x| e[x]).max().unwrap_or(0);
    let masses: Vec<u128> = (0..letters)
        .map(|x| {
            if her(x) == 0 {
                0
            } else {
                (((her(x) << UNIT_BITS) / total.max(1)) * pow2(field, e[x] - top)) >> UNIT_BITS
            }
        })
        .collect();
    let joined = masses.iter().sum::<u128>().max(1);
    Some((TowerFace { masses, total: joined }, rho, lr, lambda))
}

/// [definition] **The join over one strand** ([module](self)): `classes` its known stream (`n` places), which spells each epoch's prefix,
/// `targets` what each place is compared with ([`UNCOMPARED`] where it is not), `anchors` its level's cut (epoch `e` from `anchors[e]`),
/// `her(t, x)` her own face's mass at place `t` and letter `x` with `totals[t]` its total (`None` at the first place and where a place
/// carries no face), and the level's read after epoch `e`'s ticks at `base + e` in `read` (`D₁` words on `2^(−16)`). `glue` holds the face
/// at `off` and the join's slopes at `at`. Her code of each prefix is read at its targets (in training, the passage's own symbols).
/// `extras[e]` is what the face adds to its counted units' logits after epoch `e` (`Scale::face_count`; empty where it counts nothing).
#[allow(clippy::too_many_arguments)]
pub fn strand_join(
    field: &Constitution,
    glue: &[i32],
    off: &FaceOffsets,
    at: usize,
    d1: usize,
    fu: &FaceUnits,
    trie: &UnitTrie,
    anchors: &[usize],
    classes: &[usize],
    targets: &[usize],
    her: &(dyn Fn(usize, usize) -> u128 + Sync),
    totals: &[Option<u128>],
    letters: usize,
    read: &[i32],
    base: usize,
    extras: &[Vec<(usize, i64)>],
) -> StrandJoin {
    let n = totals.len();
    let one = 1i64 << COVECTOR_BITS;
    let (g, a_slope) = (glue[at] as i64, glue[at + 1] as i64);
    let a = trie.alphabet;
    let mut out = StrandJoin {
        faces: vec![None; n],
        rows: vec![None; n],
        share: vec![None; n],
        slopes: [0, 0],
    };
    for e in 1..anchors.len() {
        let (from, to) = (anchors[e], anchors.get(e + 1).copied().unwrap_or(n).min(n));
        if from >= to {
            continue;
        }
        // [`Scale::face_count`] the epoch's counted units, where the face counts them
        let m = epoch_mu(field, glue, off, d1, &read[(base + e - 1) * d1..(base + e) * d1], fu, extras.get(e - 1).map_or(&[][..], |v| &v[..]));
        let (mut word, mut spelled, mut prefix) = (0u128, true, 0i64);
        for t in from..to {
            let len = t - from;
            if let (true, Some(total)) = (spelled, totals[t])
                && let Some((face, rho, lr, lambda)) = join_at(field, trie, &m, &|x| her(t, x), total, letters, len, word, prefix, g, a_slope)
            {
                let target = targets[t];
                // at λ = 0 the joined face is hers, read as she reads it: her own covector stands and nothing is set over it
                let (mass_of, tot) = if lambda == 0 { (None, total) } else { (Some(&face.masses), face.total) };
                let share_at = |x: usize| mass_of.map_or_else(|| her(t, x), |ms| ms[x]);
                if target < letters {
                    let row: Vec<i64> = (0..letters)
                        .map(|x| (((share_at(x) << COVECTOR_BITS) + tot / 2) / tot) as i64 - if x == target { one } else { 0 })
                        .collect();
                    // the exponent's covector: Σ_x (p − q)(x) · log₂ r(x), and through λ = g + a ρ its share on a
                    let c: i128 = row.iter().zip(&lr).map(|(&d, &l)| d as i128 * l as i128).sum();
                    out.slopes[0] += c;
                    out.slopes[1] += release(c * rho as i128, FACE_BITS);
                    if lambda != 0 {
                        out.share[t] = Some((face.masses[target], face.total));
                        out.rows[t] = Some(row);
                    }
                }
                if lambda != 0 {
                    out.faces[t] = Some(face);
                }
            }
            let letter = classes[t];
            let tg = targets[t];
            if letter < a && spelled {
                word = word * a as u128 + letter as u128;
                spelled = len < 64;
            } else {
                spelled = false;
            }
            prefix += totals[t].filter(|_| tg < letters).map_or(0, |tot| face_code(her(t, tg).max(1), tot.max(1)));
        }
    }
    out
}

#[cfg(test)]
mod unit_join_tests {
    use super::super::unit_face::face_len;
    use super::*;

    fn tiny() -> (Constitution, super::super::units::Units) {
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
            triad_key: false,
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
        let field = Constitution::found(d, &keys).unwrap();
        let mut u = super::super::units::Units::new(64, 4).unwrap();
        // held units of length two and three over the alphabet of five: "12", "13", "123" (words 1·5 + 2, 1·5 + 3, (1·5 + 2)·5 + 3)
        for (k, w) in [(2usize, 7u128), (2, 8), (3, 38)] {
            u.charge_cells(k, w, 1, 0, 0);
            u.founded[k] += 1;
        }
        (field, u)
    }

    /// At its opening (`λ = 0`) the join leaves her face as it is and its exponent's covector is live; at `λ = 1` it is the level's two
    /// paths' mixture, which gives a first letter every held unit starts with more than her fifth, its shares summing to one, and none
    /// where no held unit continues the prefix.
    #[test]
    fn the_join_opens_at_her_face_and_reaches_the_two_paths_at_one() {
        let (field, u) = tiny();
        let fu = FaceUnits::of(&u);
        assert_eq!(fu.unit.len(), 3);
        let trie = UnitTrie::of(&fu, 5);
        let d1 = 4;
        let off = FaceOffsets::at(0, u.periods, d1);
        let at = face_len(u.periods, d1);
        let mut glue = vec![0i32; at + JOIN_LEN];
        // her face: a fifth at every letter, at every place but the first
        let her = |_: usize, _: usize| 1u128;
        let totals: Vec<Option<u128>> = (0..8).map(|t| (t > 0).then_some(5u128)).collect();
        // two epochs, [0, 3) and [3, 8): the second spells 1 2 3 then 4 4
        let anchors = [0usize, 3];
        let classes = [0usize, 0, 0, 1, 2, 3, 4, 4];
        let read = vec![0i32; 2 * d1];
        let opening = strand_join(&field, &glue, &off, at, d1, &fu, &trie, &anchors, &classes, &classes, &her, &totals, 5, &read, 0, &[]);
        assert!(
            opening.faces.iter().chain(opening.share.iter().map(|_| &None)).all(Option::is_none),
            "the opening sets nothing over her face"
        );
        assert!(opening.slopes[0] != 0, "the exponent's covector is live at its opening");
        glue[at] = 1 << MATERIAL_BITS;
        let j = strand_join(&field, &glue, &off, at, d1, &fu, &trie, &anchors, &classes, &classes, &her, &totals, 5, &read, 0, &[]);
        // the first epoch has no face before it, and the second's last two places continue no held unit
        for t in [0, 1, 2, 6, 7] {
            assert!(j.faces[t].is_none(), "place {t}");
        }
        let f3 = j.faces[3].as_ref().unwrap();
        assert!(f3.masses[1] * 5 > f3.total, "the first letter takes more than her fifth: {} of {}", f3.masses[1], f3.total);
        // after "1" the letters 2 and 3 continue held units: the joined face gives them more than her fifth, and the others less
        let f4 = j.faces[4].as_ref().unwrap();
        assert!(f4.masses[2] * 5 > f4.total && f4.masses[3] * 5 > f4.total && f4.masses[0] * 5 < f4.total);
        let (m, tot) = j.share[4].unwrap();
        assert_eq!((m, tot), (f4.masses[2], f4.total));
        // its covector is the joined face against the letter that came
        let row = j.rows[4].as_ref().unwrap();
        assert!(row[2] < 0 && row.iter().sum::<i64>().abs() <= 5, "{row:?}");
    }
}
