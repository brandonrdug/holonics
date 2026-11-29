//! [definition; the review of November 27, its build step 2; the formal thread's laws of November 28 10:58 and 17:13 UTC; `agent-inferred`
//! in its grains and layout] **The level's face over the next unit**: after a closed epoch the level's read after its ticks reads a
//! lane on each of the unit store's rings, and the held units' joint over those lanes, with an escape of its own, codes the next epoch.
//!
//! ```text
//! lanes    L_i(r) = release(Σ_c W_i(r, c) x̂¹_c, 24) + b_i(r)       over the residues r of p_i, on 2^(−16) bits (W on the material's grain)
//! joint    z(u) = L₀(w_u mod p₀) + L₁(w_u mod p₁),  p(u) = 2^z(u) / Σ_(v held) 2^z(v)     over the held units (`Units::held_units`)
//! escape   e = release(Σ_c w_esc(c) x̂¹_c, 24) + b_esc,  p_esc = 2^e / (1 + 2^e)
//! code     a held successor u: −log₂ (1 − p_esc) − log₂ p(u);  any other: −log₂ p_esc (her spelling is coded where it stands)
//! covector each lane π_i − q_i at its residues (π_i the joint's marginal on ring i, q_i the target's), nothing where the target
//!          escapes; the escape's p_esc − 1[esc]; both on 2^(−24), into the face's own blocks alone: x̂¹ is read as it stands
//! ```
//!
//! Why the covector stops at the face's blocks: the premise read the face from `x̂¹` as it stands (the record of November 28 §14), and a
//! second comparison's covector through the level's restriction into her fine states cost every register on W101r (the formal thread,
//! 17:13 UTC: her fine loci take the level's comparison only through the join of step 3). Why the escape is a lane: its class has its own
//! mean read from `x̂¹` (the ruler's escape part, +0.08 bits an epoch of W136eq's +0.33).

use super::*;
use std::collections::HashMap;

/// The face's blocks in the level's glue, after its slow store: `W₀`, `W₁` (`p_i × D₁` on the material's grain), `b₀`, `b₁` (on the
/// faces'), `w_esc` (`D₁` on the material's) and `b_esc` (on the faces').
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FaceOffsets {
    pub w: [usize; 2],
    pub b: [usize; 2],
    pub we: usize,
    pub be: usize,
    pub end: usize,
}

/// The face's length in the glue for rings `periods` over a level of width `d1`.
pub fn face_len(periods: [usize; 2], d1: usize) -> usize {
    (periods[0] + periods[1]) * d1 + periods[0] + periods[1] + d1 + 1
}

impl FaceOffsets {
    /// The blocks laid from `base`.
    pub fn at(base: usize, periods: [usize; 2], d1: usize) -> Self {
        let w0 = base;
        let w1 = w0 + periods[0] * d1;
        let b0 = w1 + periods[1] * d1;
        let b1 = b0 + periods[0];
        let we = b1 + periods[1];
        let be = we + d1;
        Self { w: [w0, w1], b: [b0, b1], we, be, end: be + 1 }
    }

    /// Its families, `(start, len, grain)`, for the deposit.
    pub fn families(&self, periods: [usize; 2], d1: usize, glue_at: usize) -> [(usize, usize, u32); 6] {
        [
            (glue_at + self.w[0], periods[0] * d1, MATERIAL_BITS),
            (glue_at + self.w[1], periods[1] * d1, MATERIAL_BITS),
            (glue_at + self.b[0], periods[0], FACE_BITS),
            (glue_at + self.b[1], periods[1], FACE_BITS),
            (glue_at + self.we, d1, MATERIAL_BITS),
            (glue_at + self.be, 1, FACE_BITS),
        ]
    }
}

/// The held units the face is normalized over, by their residues: each ring's distinct residues, each unit's place in them, and each
/// held word's index.
#[derive(Clone, Debug, Default)]
pub struct FaceUnits {
    pub periods: [usize; 2],
    pub residues: [Vec<usize>; 2],
    pub unit: Vec<[usize; 2]>,
    pub index: HashMap<(usize, u128), usize>,
}

impl FaceUnits {
    /// The held units of a store, listed by peeling its cells.
    pub fn of(units: &super::units::Units) -> Self {
        let (held, _) = units.held_units();
        let periods = units.periods;
        let mut residues: [Vec<usize>; 2] = [Vec::new(), Vec::new()];
        let mut at: [HashMap<usize, usize>; 2] = [HashMap::new(), HashMap::new()];
        let mut unit = Vec::with_capacity(held.len());
        let mut index = HashMap::new();
        for (n, &(k, w)) in held.iter().enumerate() {
            let mut slot = [0usize; 2];
            for i in 0..2 {
                let r = (w % periods[i] as u128) as usize;
                slot[i] = *at[i].entry(r).or_insert_with(|| {
                    residues[i].push(r);
                    residues[i].len() - 1
                });
            }
            unit.push(slot);
            index.insert((k, w), n);
        }
        Self { periods, residues, unit, index }
    }
}

/// `2^z` for `z ≤ 0` on `2^(−16)` bits as a mass on `2^(−62)` (the engine's exponential face, [`Constitution::face`]).
pub(crate) fn mass(field: &Constitution, z: i64) -> u128 {
    let (whole, frac) = field.face(z);
    let down = (-whole) as u32;
    if down >= 120 {
        0
    } else {
        (frac >> 1) >> down.min(127)
    }
}

/// One compared epoch's face: its code on `2^(−20)` bits, and where asked its covector's parts: the escape's `p_esc − 1[esc]` and, where
/// the successor is held, each ring's `π_i − q_i` at its held residues (in the order of [`FaceUnits::residues`]), all on `2^(−24)`.
struct EpochFace {
    code: i64,
    escape: i128,
    rings: Option<[Vec<i64>; 2]>,
    counted: Vec<(usize, i64)>,
}

/// [`epoch_face`]'s masses: each held unit's mass, their total, the escape's and the held path's (the two summing to the escape's total).
pub(crate) struct FaceMasses {
    pub(crate) m: Vec<u128>,
    pub(crate) total: u128,
    pub(crate) m_esc: u128,
    pub(crate) m_hold: u128,
}

/// The face's masses after one epoch.
pub(crate) fn face_masses(field: &Constitution, glue: &[i32], off: &FaceOffsets, d1: usize, x: &[i32], fu: &FaceUnits, extra: &[(usize, i64)]) -> FaceMasses {
    let mut lanes: [Vec<i64>; 2] = [Vec::new(), Vec::new()];
    for i in 0..2 {
        lanes[i] = fu.residues[i]
            .iter()
            .map(|&r| {
                let row = &glue[off.w[i] + r * d1..off.w[i] + (r + 1) * d1];
                let s: i128 = row.iter().zip(x).map(|(&w, &v)| (w as i64 * v as i64) as i128).sum();
                release(s, MATERIAL_BITS) as i64 + glue[off.b[i] + r] as i64
            })
            .collect();
    }
    let mut z: Vec<i64> = fu.unit.iter().map(|s| lanes[0][s[0]] + lanes[1][s[1]]).collect();
    // [`Scale::face_count`] each unit met earlier in the passage, its count's term on 2^(−16) bits
    for &(u, e) in extra {
        z[u] += e;
    }
    let zmax = z.iter().copied().max().unwrap_or(0);
    let m: Vec<u128> = z.iter().map(|&v| mass(field, v - zmax)).collect();
    let total: u128 = m.iter().sum::<u128>().max(1);
    let es: i128 = glue[off.we..off.we + d1].iter().zip(x).map(|(&w, &v)| (w as i64 * v as i64) as i128).sum();
    let e = release(es, MATERIAL_BITS) as i64 + glue[off.be] as i64;
    let top = e.max(0);
    let (m_esc, m_hold) = (mass(field, e - top).max(1), mass(field, -top).max(1));
    FaceMasses { m, total, m_esc, m_hold }
}

#[allow(clippy::too_many_arguments)]
fn epoch_face(field: &Constitution, glue: &[i32], off: &FaceOffsets, d1: usize, x: &[i32], fu: &FaceUnits, target: Option<usize>, returning: bool, extra: &[(usize, i64)]) -> EpochFace {
    // the lanes at the held units' residues (a product of two 32-bit words fits 64 bits whole, summed in 128), the joint and the escape
    let FaceMasses { m, total, m_esc, m_hold } = face_masses(field, glue, off, d1, x, fu, extra);
    let both = m_esc + m_hold;
    let code = match target {
        Some(u) => face_code(m_hold, both) + face_code(m[u].max(1), total),
        None => face_code(m_esc, both),
    };
    if !returning {
        return EpochFace { code, escape: 0, rings: None, counted: Vec::new() };
    }
    let one = 1i128 << COVECTOR_BITS;
    let p_esc = ((m_esc << COVECTOR_BITS) + both / 2) / both;
    let escape = p_esc as i128 - if target.is_none() { one } else { 0 };
    let rings = target.map(|u| {
        // each held unit's share on 2^(−24), once for both rings; a ring's difference at a residue is at most one on 2^(−24)
        let share: Vec<i64> = m.iter().map(|&mn| (((mn << COVECTOR_BITS) + total / 2) / total) as i64).collect();
        let mut pi = [vec![0i64; fu.residues[0].len()], vec![0i64; fu.residues[1].len()]];
        for (i, p) in pi.iter_mut().enumerate() {
            for (s, &sh) in fu.unit.iter().zip(&share) {
                p[s[i]] += sh;
            }
            p[fu.unit[u][i]] -= one as i64;
        }
        pi
    });
    // [`Scale::face_count`] each counted unit's share less its target's, on 2^(−24): its count term's covector (none where the target
    // escapes, whose code no held unit's logit reaches)
    let counted = match target {
        Some(u) => extra.iter().map(|&(v, _)| (v, (((m[v] << COVECTOR_BITS) + total / 2) / total) as i64 - if v == u { one as i64 } else { 0 })).collect(),
        None => Vec::new(),
    };
    EpochFace { code, escape, rings, counted }
}

/// [definition; Fable's check and the formal thread's order of November 28 20:43 UTC, its step (a)] **The face's covector on the level's
/// read** (`Scale::face_through`): one compared epoch's `δx̂¹_c = release(Σ_i Σ_r (π_i − q_i)(r) W_i(r, c) + (p_esc − 1[esc]) w_esc(c), 24)`
/// on `2^(−24)`, what the level's lane chart's adjoint carries into its ticks and restriction.
#[allow(clippy::too_many_arguments)]
pub fn face_back(field: &Constitution, glue: &[i32], off: &FaceOffsets, d1: usize, x: &[i32], fu: &FaceUnits, target: Option<usize>, extra: &[(usize, i64)]) -> Vec<i64> {
    let f = epoch_face(field, glue, off, d1, x, fu, target, true, extra);
    let mut dr = vec![0i128; d1];
    for (c, slot) in dr.iter_mut().enumerate() {
        *slot += f.escape * glue[off.we + c] as i128;
    }
    if let Some(pi) = f.rings.as_ref() {
        for i in 0..2 {
            for (slot, &gr) in pi[i].iter().enumerate() {
                if gr == 0 {
                    continue;
                }
                let r = fu.residues[i][slot];
                for (d, &w) in dr.iter_mut().zip(&glue[off.w[i] + r * d1..off.w[i] + (r + 1) * d1]) {
                    *d += gr as i128 * w as i128;
                }
            }
        }
    }
    dr.into_iter().map(|v| release(v, MATERIAL_BITS) as i64).collect()
}

/// [definition] **One compared epoch through the face** ([module](self)): the code of its successor on `2^(−20)` bits, and, where `g`
/// is given (the glue's covector), the face's covector added into its own blocks. `target` is the successor's held index, `None` where
/// it escapes.
#[allow(clippy::too_many_arguments)]
pub fn face_read(field: &Constitution, glue: &[i32], off: &FaceOffsets, d1: usize, x: &[i32], fu: &FaceUnits, target: Option<usize>, g: Option<&mut [i128]>) -> Result<i64> {
    face_read_counted(field, glue, off, d1, x, fu, target, g, &[]).map(|(code, _)| code)
}

/// [`face_read`] with each counted unit's term added to its logit (`Scale::face_count`): also each counted unit's share less its
/// target's (`(unit, share − q)` on `2^(−24)`), where `g` is given.
#[allow(clippy::too_many_arguments, clippy::type_complexity)]
pub fn face_read_counted(field: &Constitution, glue: &[i32], off: &FaceOffsets, d1: usize, x: &[i32], fu: &FaceUnits, target: Option<usize>, g: Option<&mut [i128]>, extra: &[(usize, i64)]) -> Result<(i64, Vec<(usize, i64)>)> {
    let f = epoch_face(field, glue, off, d1, x, fu, target, g.is_some(), extra);
    if let Some(g) = g {
        add_epoch(g, off, d1, x, fu, &f);
    }
    Ok((f.code, f.counted))
}

/// One epoch's covector into the face's blocks.
fn add_epoch(g: &mut [i128], off: &FaceOffsets, d1: usize, x: &[i32], fu: &FaceUnits, f: &EpochFace) {
    for (c, &v) in x.iter().enumerate() {
        g[off.we + c] += f.escape * v as i128;
    }
    g[off.be] += f.escape;
    if let Some(pi) = f.rings.as_ref() {
        for i in 0..2 {
            for (slot, &gr) in pi[i].iter().enumerate() {
                if gr == 0 {
                    continue;
                }
                let r = fu.residues[i][slot];
                // a ring's difference is at most one on 2^(−24) and a read a 32-bit word: their product fits 64 bits whole
                for (gv, &v) in g[off.w[i] + r * d1..off.w[i] + (r + 1) * d1].iter_mut().zip(x) {
                    *gv += (gr * v as i64) as i128;
                }
                g[off.b[i] + r] += gr as i128;
            }
        }
    }
}

/// [the lead, November 28; a realization of [`face_read`] over many epochs] **A batch of compared epochs through the face**: `jobs` are
/// `(e, target)` with `e` an epoch's place in `read` (`D₁` words an epoch). Returns the code summed on `2^(−20)` bits, the epochs and the
/// escapes, and adds the covector into `g`'s face blocks, bit for bit the sum of [`face_read`] over the jobs: the epochs' faces are read
/// on the host's threads, then each residue's row of `W_i` sums its epochs' products on a thread of its own. Integer sums, so any
/// partition gives the same bits.
#[allow(clippy::too_many_arguments)]
pub fn face_batch(field: &Constitution, glue: &[i32], off: &FaceOffsets, d1: usize, read: &[i32], jobs: &[(usize, Option<usize>)], fu: &FaceUnits, g: Option<&mut [i128]>) -> (i64, usize, usize) {
    face_batch_counted(field, glue, off, d1, read, jobs, fu, g, &[]).0
}

/// [`face_batch`] with each job's counted units' terms (`extras[k]` the `k`-th job's, empty where none; `Scale::face_count`): also each
/// job's counted units' shares less their targets', in the jobs' order.
#[allow(clippy::too_many_arguments, clippy::type_complexity)]
pub fn face_batch_counted(field: &Constitution, glue: &[i32], off: &FaceOffsets, d1: usize, read: &[i32], jobs: &[(usize, Option<usize>)], fu: &FaceUnits, g: Option<&mut [i128]>, extras: &[Vec<(usize, i64)>]) -> ((i64, usize, usize), Vec<Vec<(usize, i64)>>) {
    use rayon::prelude::*;
    let x = |e: usize| &read[e * d1..(e + 1) * d1];
    let returning = g.is_some();
    let none: Vec<(usize, i64)> = Vec::new();
    let faces: Vec<EpochFace> = jobs.par_iter().enumerate().map(|(k, &(e, t))| epoch_face(field, glue, off, d1, x(e), fu, t, returning, extras.get(k).unwrap_or(&none))).collect();
    let code = faces.iter().map(|f| f.code).sum();
    let escapes = jobs.iter().filter(|(_, t)| t.is_none()).count();
    if let Some(g) = g {
        for ((e, _), f) in jobs.iter().zip(&faces) {
            for (c, &v) in x(*e).iter().enumerate() {
                g[off.we + c] += f.escape * v as i128;
            }
            g[off.be] += f.escape;
        }
        let held: Vec<(&[i32], &[Vec<i64>; 2])> = jobs.iter().zip(&faces).filter_map(|((e, _), f)| f.rings.as_ref().map(|r| (x(*e), r))).collect();
        for i in 0..2 {
            let rows: Vec<(Vec<i128>, i128)> = (0..fu.residues[i].len())
                .into_par_iter()
                .map(|slot| {
                    let mut row = vec![0i128; d1];
                    let mut bias = 0i128;
                    for (xe, pi) in &held {
                        let gr = pi[i][slot];
                        if gr == 0 {
                            continue;
                        }
                        for (a, &v) in row.iter_mut().zip(*xe) {
                            *a += (gr * v as i64) as i128;
                        }
                        bias += gr as i128;
                    }
                    (row, bias)
                })
                .collect();
            for (slot, (row, bias)) in rows.into_iter().enumerate() {
                let r = fu.residues[i][slot];
                for (gv, v) in g[off.w[i] + r * d1..off.w[i] + (r + 1) * d1].iter_mut().zip(row) {
                    *gv += v;
                }
                g[off.b[i] + r] += bias;
            }
        }
    }
    let counted = faces.into_iter().map(|f| f.counted).collect();
    ((code, jobs.len(), escapes), counted)
}

/// The compared epochs of a stream cut at `anchors` over its written `classes`: each closed epoch `j` whose successor `j + 1` is
/// closed too, with the successor's held index or `None` where it escapes. An epoch whose successor holds a class outside the alphabet
/// is not compared.
pub fn compared_epochs(anchors: &[usize], classes: &[usize], alphabet: usize, fu: &FaceUnits) -> Vec<(usize, Option<usize>)> {
    let mut out = Vec::new();
    for j in 0..anchors.len().saturating_sub(2) {
        let run = &classes[anchors[j + 1]..anchors[j + 2]];
        if run.iter().any(|&c| c >= alphabet) {
            continue;
        }
        let mut w = 0u128;
        for &a in run {
            w = w.wrapping_mul(alphabet as u128).wrapping_add(a as u128);
        }
        out.push((j, fu.index.get(&(run.len(), w)).copied()));
    }
    out
}

#[cfg(test)]
mod unit_face_tests {
    use super::*;

    /// A face opened flat codes a held successor at the escape's and the units' uniform share; its covector, stepped against the
    /// target, lowers the target's code.
    #[test]
    fn the_face_learns_the_next_unit_from_its_own_covector() {
        let d = Declaration { alphabet: 5, width: 8, heads: 2, modes: 3, still: 0, contacts: 4, ticks: 2, frames: 2, reach: 16, lanes: 1, depth: 0, carry: 0, triads: 0, opening: false, junction: false, mark: false, loud: false, crossing: false, closed: 0, pump: false, lane_leak: false, friction: false, friction_gate: false, fade: false, fade_rate: false, twin: false };
        // one key octet a draw, a multiplicative hash's top octet
        let keys: Vec<u8> = (0..1u32 << (FACE_BITS - 1)).map(|i| i.wrapping_mul(2654435761).to_be_bytes()[0]).collect();
        let field = Constitution::found(d, &keys).unwrap();
        let mut u = super::super::units::Units::new(64, 4).unwrap();
        // three held units of length two
        for w in [171u128, 1000, 2000] {
            u.charge_cells(2, w, 1, 0, 0);
        }
        u.founded[2] = 3;
        let fu = FaceUnits::of(&u);
        assert_eq!(fu.unit.len(), 3);
        let d1 = 4;
        let off = FaceOffsets::at(0, u.periods, d1);
        let mut glue = vec![0i32; face_len(u.periods, d1)];
        // the level's read on 2^(−16): one, zero, a half against and a quarter
        let x = [1i32 << FACE_BITS, 0, -(1 << (FACE_BITS - 1)), 1 << (FACE_BITS - 2)];
        let target = fu.index[&(2, 1000)];
        let before = face_read(&field, &glue, &off, d1, &x, &fu, Some(target), None).unwrap();
        // flat: one bit for the escape's half and log₂ 3 for the units, on 2^(−20) bits (the engine's own chart of a share's code)
        let flat = face_code(1, 2) + face_code(1, 3);
        // within sixteen grains of the lanes' 2^(−16) bits, read on 2^(−20)
        assert!((before - flat).abs() < 16 << (READ_BITS - FACE_BITS), "{before} against {flat}");
        for _ in 0..50 {
            let mut g = vec![0i128; glue.len()];
            face_read(&field, &glue, &off, d1, &x, &fu, Some(target), Some(&mut g)).unwrap();
            for (n, (w, &gv)) in glue.iter_mut().zip(&g).enumerate() {
                // a plain descent, for the test alone: a matrix's covector on 2^(−40) stepped onto its 2^(−24) at 2^(−4), a bias's on 2^(−24)
                // onto its 2^(−16) at 2^(−2)
                let bias = (off.b[0]..off.we).contains(&n) || n == off.be;
                *w -= (if bias { gv >> (COVECTOR_BITS - FACE_BITS + 2) } else { gv >> (COVECTOR_BITS + FACE_BITS - MATERIAL_BITS + 4) }) as i32;
            }
        }
        let after = face_read(&field, &glue, &off, d1, &x, &fu, Some(target), None).unwrap();
        assert!(after < before - (1 << (READ_BITS - 2)), "the target's code fell by a quarter bit: {before} to {after}");
        // the batch's realization is the single reads' sum bit for bit, held and escaped epochs together
        let read: Vec<i32> = [x, [-(1 << (FACE_BITS - 2)), 1 << (FACE_BITS - 1), 0, -(1 << FACE_BITS)]].concat();
        let jobs = [(0, Some(target)), (1, None), (1, Some(fu.index[&(2, 171)])), (0, None)];
        let mut one = vec![0i128; glue.len()];
        let mut code = 0;
        for &(e, t) in &jobs {
            code += face_read(&field, &glue, &off, d1, &read[e * d1..(e + 1) * d1], &fu, t, Some(&mut one)).unwrap();
        }
        let mut batch = vec![0i128; glue.len()];
        assert_eq!(face_batch(&field, &glue, &off, d1, &read, &jobs, &fu, Some(&mut batch)), (code, 4, 2));
        assert_eq!(batch, one);
        // the covector on the level's read moves the code as a small step of the read does (a held successor and an escape): the code's
        // change over a step of 2^(−10) in one coordinate against the covector's prediction, both on 2^(−20) bits
        for t in [Some(target), None] {
            let dr = face_back(&field, &glue, &off, d1, &x, &fu, t, &[]);
            for c in 0..d1 {
                let step = 1i32 << (FACE_BITS - 10);
                let mut up = x;
                up[c] += step;
                let mut down = x;
                down[c] -= step;
                let moved = face_read(&field, &glue, &off, d1, &up, &fu, t, None).unwrap() - face_read(&field, &glue, &off, d1, &down, &fu, t, None).unwrap();
                // dr on 2^(−24) a unit of the read (2^(−16)): the code moves by dr · 2·step, read on 2^(−20)
                let predicted = (dr[c] as i128 * 2 * step as i128) >> (COVECTOR_BITS + FACE_BITS - READ_BITS);
                assert!((moved as i128 - predicted).abs() <= 1 + predicted.abs() / 8, "coordinate {c}: moved {moved} against {predicted}");
            }
        }
    }
}
