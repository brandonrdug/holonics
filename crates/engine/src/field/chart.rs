//! [definition; the lead, November 30, issue #1314 (the orchestration thread's ranked list, item 1) on GUESS_B3's read] **The circle
//! bank read through the symbols' chart.** A bank of circles ([`crate::carry::bank_periods`]) reaches a symbol through the symbol's own
//! chart `χ(a)` (`[A][J]` on `2^(−16)`): one column a circle's part, shared by every symbol, never a free row a symbol. At a strand's open
//! place the face's logits take
//!
//! ```text
//! z(a) += rel(Σ_j χ_j(a) s_j, 16),     s_j = Σ_(k < B) rel(w_kjr Re Qm_k + w_kji Im Qm_k, 16)
//! ```
//!
//! with `Qm_k` the bank circle `k`'s charge as it stands before the place at the last tick (on `2^(−16)`, the faces' grain, as the contact
//! reads it), and `w`
//! (`[B][2][J]` on `2^(−16)`) the chart's columns, laid last in the material after the heard rows. The chart `χ` is a form handed at
//! founding, a boundary codec fact (for a level stream the level's place on its line, centred; for bytes the word's ring residues as
//! phases): the same for every stream that codec reads. Its return reaches the columns alone, `δw_kjp = Σ_t rel(g_j(t) Qm_k part, 16)` with
//! `g_j = Σ_a δz(a) χ_j(a)`; the bank's charges are read as a held store (`agent-inferred`, November 30: the bank's form is held and its
//! drives learn through its columns of `W`).
//!
//! Why the chart: on GUESS_B3 a face taking up the held bank through the free rows wrote every voice whole and steadier and carried no
//! period; on a synthetic 13-level voice the orchestration thread's ruler lost the period through free rows and held it within 4% through
//! the level's chart, founded by one tension read with no training (#1314).

use crate::field::{refuse, Result};

/// The chart's block: the bank's circles it reads (the field's last `circles`), the chart's width `J`, the symbols' chart and its columns.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ChartRows {
    /// The bank circles read: the field's last `circles` carry circles.
    pub circles: usize,
    /// The chart's width `J`.
    pub width: usize,
    /// The symbols' chart `χ`, `[A][J]` on `2^(−16)`: material, laid after the columns (the lead, December 1, Brandon's message of
    /// 00:58 UTC: a facet she grows keeps folding on both its sides; until then a form handed at founding).
    pub chi: Vec<i32>,
    /// The chart's columns `w`, `[B][2][J]` on `2^(−16)`: material.
    pub w: Vec<i32>,
    /// [definition; the lead, December 1, Brandon's message of 05:43 UTC (stereophonic balance)] **The balance**: each chart circle's
    /// period (`[B]`, empty where the chart reads no balance), at which the chart reads the circle's charge beside its own charge one
    /// period back; their difference `ΔQm_k(t) = Qm_k(t) − Qm_k(t − P_k)` stands at zero in a steady regime and moves where the regime turns.
    pub periods: Vec<u32>,
    /// The balance's columns, `[B][2][J]` on `2^(−16)`: material, laid after the symbols' side (empty where there is no balance).
    pub bal: Vec<i32>,
}

/// [measurement; the lead, December 1] One row's pool read ([`crate::field::Constitution::chart_pool_read`]).
#[derive(Clone, Debug, Default)]
pub struct PoolRow {
    /// The chart's columns' covector over the row's places (`[B][2][J]`).
    pub tension: Vec<i128>,
    /// The face's read bias's covector (`A`).
    pub bias: Vec<i128>,
    /// The circles' charges' sums over the open places (`2B`, real parts then imaginary, on `2^(−16)`).
    pub sums: Vec<i128>,
    /// Their squares' sums.
    pub squares: Vec<u128>,
    /// The open places read.
    pub count: u64,
}

impl ChartRows {
    /// The columns' length.
    pub fn len(circles: usize, width: usize) -> usize {
        circles * 2 * width
    }

    /// The chart's material: its columns, then its symbols' chart, then the balance's columns.
    pub fn material_len(&self) -> usize {
        self.w.len() + self.chi.len() + self.bal.len()
    }

    /// Founded with its columns at zero: every face is the field's before it, bit for bit.
    pub fn founded(circles: usize, width: usize, chi: Vec<i32>) -> Self {
        Self { circles, width, chi, w: vec![0; Self::len(circles, width)], periods: Vec::new(), bal: Vec::new() }
    }

    /// Whether the chart reads the balance.
    pub fn balanced(&self) -> bool {
        !self.periods.is_empty()
    }

    /// [definition; the lead, December 1, the expression record §2] **The chart regrown at a grip**: the facets `keep` marks stay with
    /// their columns and their symbols' side as they stood, the rest go dormant (their body released), and the facets `extra_chi`
    /// (`[A][J₂]` on `2^(−16)`) are founded after them with their columns at zero. Also the map over the chart's material from each
    /// entry to the old entry it keeps (`None` for a founded facet's).
    pub fn regrown(&self, keep: &[bool], extra_chi: &[i32]) -> crate::field::Result<(Self, Vec<Option<usize>>)> {
        let (b, j) = (self.circles, self.width);
        let a = self.chi.len() / j.max(1);
        if keep.len() != j || extra_chi.len() % a.max(1) != 0 {
            return refuse("a chart regrown with a keep list not its width or founded facets not its alphabet's");
        }
        let kept: Vec<usize> = (0..j).filter(|&f| keep[f]).collect();
        let j2 = extra_chi.len() / a.max(1);
        let width = kept.len() + j2;
        if width == 0 {
            return refuse("a chart regrown to no facet");
        }
        let bal_len = if self.balanced() { Self::len(b, width) } else { 0 };
        let mut out = Self { circles: b, width, chi: vec![0; a * width], w: vec![0; Self::len(b, width)], periods: self.periods.clone(), bal: vec![0; bal_len] };
        let mut map = vec![None; out.material_len()];
        for (nf, &of) in kept.iter().enumerate() {
            for kp in 0..2 * b {
                out.w[kp * width + nf] = self.w[kp * j + of];
                map[kp * width + nf] = Some(kp * j + of);
            }
            for x in 0..a {
                out.chi[x * width + nf] = self.chi[x * j + of];
                map[out.w.len() + x * width + nf] = Some(self.w.len() + x * j + of);
            }
            if self.balanced() {
                let (nat, oat) = (out.w.len() + out.chi.len(), self.w.len() + self.chi.len());
                for kp in 0..2 * b {
                    out.bal[kp * width + nf] = self.bal[kp * j + of];
                    map[nat + kp * width + nf] = Some(oat + kp * j + of);
                }
            }
        }
        for f in 0..j2 {
            for x in 0..a {
                out.chi[x * width + kept.len() + f] = extra_chi[x * j2 + f];
            }
        }
        Ok((out, map))
    }

    /// [definition; the lead, December 1] **The chart with its balance founded**: each circle's period read beside it, the balance's
    /// columns at zero (every face kept bit for bit). Refused where the chart reads one or a period is not a circle's.
    pub fn with_balance(&self, periods: Vec<u32>) -> crate::field::Result<Self> {
        if self.balanced() || periods.len() != self.circles || periods.contains(&0) {
            return refuse("a balance on a chart that reads one, or periods that are not one a circle");
        }
        let mut out = self.clone();
        out.bal = vec![0; Self::len(self.circles, self.width)];
        out.periods = periods;
        Ok(out)
    }

    /// The text: `chart CIRCLES WIDTH`, the chart's line, then the columns' line.
    pub fn to_text(&self) -> String {
        let join = |v: &[i32]| v.iter().map(i32::to_string).collect::<Vec<_>>().join(" ");
        let mut out = format!("chart {} {}\n{}\n{}\n", self.circles, self.width, join(&self.chi), join(&self.w));
        if self.balanced() {
            out.push_str(&format!("balance {}\n{}\n", self.periods.iter().map(u32::to_string).collect::<Vec<_>>().join(" "), join(&self.bal)));
        }
        out
    }

    /// The chart's read at one place: `s_j` from the bank's charges there (`[B]` real parts, then `[B]` imaginary, on `2^(−16)`).
    pub fn read(&self, charges: &[i64]) -> Result<Vec<i64>> {
        let b = self.circles;
        if charges.len() != if self.balanced() { 4 * b } else { 2 * b } {
            return refuse("a chart read at a place whose bank charges are not the bank's");
        }
        let term = |cols: &[i32], k: usize, j: usize, at: usize| -> i64 {
            let (wr, wi) = (i128::from(cols[(k * 2) * self.width + j]), i128::from(cols[(k * 2 + 1) * self.width + j]));
            crate::field::release(wr * i128::from(charges[at + k]) + wi * i128::from(charges[at + b + k]), crate::field::FACE_BITS) as i64
        };
        Ok((0..self.width)
            .map(|j| (0..b).map(|k| term(&self.w, k, j, 0) + if self.balanced() { term(&self.bal, k, j, 2 * b) } else { 0 }).sum())
            .collect())
    }

    /// [definition; the lead, December 1] **The chart's covector of the charges it read** at one place, from the logits' covector `δz`
    /// there: `g_j = rel(Σ_a δz(a) χ_j(a), 16)`, then `δQm_k part = Σ_j rel(g_j w_kj part, 16)` (`[B]` real parts, then `[B]` imaginary).
    /// The circles carry it back through their scan, so a facet that drives its circles is returned through its own read of them (until
    /// December 1 the chart's return reached its columns alone and read the charges as a held store).
    pub fn charges_returned(&self, dz: &[i64]) -> Vec<i64> {
        let (b, j) = (self.circles, self.width);
        let g: Vec<i128> = (0..j).map(|f| crate::field::release(dz.iter().enumerate().map(|(a, &d)| i128::from(d) * i128::from(self.chi[a * j + f])).sum(), crate::field::FACE_BITS)).collect();
        let part = |cols: &[i32], k: usize, p: usize| -> i64 { (0..j).map(|f| crate::field::release(g[f] * i128::from(cols[(k * 2 + p) * j + f]), crate::field::FACE_BITS)).sum::<i128>() as i64 };
        let mut out: Vec<i64> = (0..b).map(|k| part(&self.w, k, 0)).chain((0..b).map(|k| part(&self.w, k, 1))).collect();
        // [the lead, December 1] and, with the balance, the differences' covector after them (`[B]` real, `[B]` imaginary)
        if self.balanced() {
            out.extend((0..b).map(|k| part(&self.bal, k, 0)).chain((0..b).map(|k| part(&self.bal, k, 1))));
        }
        out
    }

    /// [definition; the lead, December 1, Brandon's message of 00:58 UTC and the expression record §3] **The facet's inward side**: the
    /// drive a known site's symbol `a` gives the chart's circles, the transpose of its read, `d_k = rel(Σ_j w_kj· χ_j(a), 16)` for each
    /// circle part (`[B]` real parts, then `[B]` imaginary, on `2^(−16)`, the drive's grain). It joins each circle's drive `b` before the
    /// coupling, so the facet both drives the circles it reads and folds from both directions.
    pub fn drive(&self, class: usize) -> Vec<i64> {
        let (b, j) = (self.circles, self.width);
        let chi = &self.chi[class * j..(class + 1) * j];
        let part = |k: usize, p: usize| -> i64 { crate::field::release((0..j).map(|f| i128::from(self.w[(k * 2 + p) * j + f]) * i128::from(chi[f])).sum(), crate::field::FACE_BITS) as i64 };
        (0..b).map(|k| part(k, 0)).chain((0..b).map(|k| part(k, 1))).collect()
    }

    /// The inward side's covector at one known site from its drives' covector `δd` (`[B]` real parts then `[B]` imaginary, on the
    /// covector's grain): `δw_kpj += rel(δd_kp χ_j(a), 16)` and `δχ_j(a) += Σ_kp rel(δd_kp w_kpj, 16)`, into the chart's covector `dw`
    /// (its columns, then its symbols' side).
    pub fn drive_returned(&self, class: usize, dd: &[i64], dw: &mut [i128]) {
        let (b, j) = (self.circles, self.width);
        let at = self.w.len();
        for k in 0..b {
            for p in 0..2 {
                let d = i128::from(dd[p * b + k]);
                if d == 0 {
                    continue;
                }
                for f in 0..j {
                    dw[(k * 2 + p) * j + f] += crate::field::release(d * i128::from(self.chi[class * j + f]), crate::field::FACE_BITS);
                    dw[at + class * j + f] += crate::field::release(d * i128::from(self.w[(k * 2 + p) * j + f]), crate::field::FACE_BITS);
                }
            }
        }
    }

    /// The chart's term on the logits at one place: `rel(Σ_j χ_j(a) s_j, 16)` for every symbol `a`.
    pub fn logits(&self, s: &[i64], alphabet: usize) -> Vec<i64> {
        (0..alphabet).map(|a| crate::field::release((0..self.width).map(|j| i128::from(self.chi[a * self.width + j]) * i128::from(s[j])).sum(), crate::field::FACE_BITS) as i64).collect()
    }

    /// The chart's covector at one place from the logits' covector `δz` there: `g_j = Σ_a δz(a) χ_j(a)` (released at the faces' grain),
    /// then `δw_kjp += rel(g_j Qm_k part, 16)`; and the symbols' side, `δχ_j(a) += rel(δz(a) s_j, 16)` with `s_j` the chart's read at
    /// the place, laid after the columns in `dw`.
    pub fn returned(&self, dz: &[i64], charges: &[i64], dw: &mut [i128]) {
        let b = self.circles;
        // [the lead, December 1] the balance's columns read the charges' differences (`charges[2B..4B]`)
        if self.balanced() {
            let at = self.w.len() + self.chi.len();
            for j in 0..self.width {
                let g: i128 = crate::field::release(dz.iter().enumerate().map(|(a, &d)| i128::from(d) * i128::from(self.chi[a * self.width + j])).sum(), crate::field::FACE_BITS);
                for k in 0..b {
                    dw[at + (k * 2) * self.width + j] += crate::field::release(g * i128::from(charges[2 * b + k]), crate::field::FACE_BITS);
                    dw[at + (k * 2 + 1) * self.width + j] += crate::field::release(g * i128::from(charges[3 * b + k]), crate::field::FACE_BITS);
                }
            }
        }
        if let Ok(s) = self.read(charges) {
            let at = self.w.len();
            for (a, &d) in dz.iter().enumerate() {
                for (j, &sj) in s.iter().enumerate() {
                    dw[at + a * self.width + j] += crate::field::release(i128::from(d) * i128::from(sj), crate::field::FACE_BITS);
                }
            }
        }
        for j in 0..self.width {
            let g: i128 = crate::field::release(dz.iter().enumerate().map(|(a, &d)| i128::from(d) * i128::from(self.chi[a * self.width + j])).sum(), crate::field::FACE_BITS);
            for k in 0..b {
                dw[(k * 2) * self.width + j] += crate::field::release(g * i128::from(charges[k]), crate::field::FACE_BITS);
                dw[(k * 2 + 1) * self.width + j] += crate::field::release(g * i128::from(charges[b + k]), crate::field::FACE_BITS);
            }
        }
    }
}

impl crate::field::Constitution {
    /// [definition; the lead, November 30, #1314] **The tension at the chart's columns**: over each row read by two streams, the
    /// columns' covector from the places before `held_from` (the places from it on read and not compared), summed over the rows. The read
    /// a founding takes its operands from (atlas `contact.tension-founds-face`).
    pub fn chart_tension(&self, rows: &[Vec<usize>], held_from: usize, past: bool, second: bool) -> Result<Vec<i128>> {
        self.chart_tension_between(rows, 0, held_from, past, second)
    }

    /// [measurement; the lead, December 1, Brandon's message of 00:58 UTC] **The tension at the chart's columns over the places
    /// `from..to`** of each row (the rest read and not compared): a facet located on one part of the material is read against the
    /// tension of another part, so a part is grown only where what presses on it on one half presses on the other.
    pub fn chart_tension_between(&self, rows: &[Vec<usize>], from: usize, to: usize, past: bool, second: bool) -> Result<Vec<i128>> {
        let (Some(c), Some(at)) = (self.chart.as_ref(), self.chart_at()) else { return refuse("a chart's tension on a field with no chart") };
        // each row's covector on its own thread, then summed (integer sums: the same bits in any order)
        use rayon::prelude::*;
        let parts: Vec<Vec<i128>> = rows
            .par_iter()
            .map(|classes| -> Result<Vec<i128>> {
                let mut g = vec![0i128; self.material_len()];
                let targets: Vec<usize> = classes.iter().enumerate().map(|(t, &u)| if (from..to).contains(&t) { u } else { crate::field::UNCOMPARED }).collect();
                let pass = self.strand_pass_with(classes, true, past, second)?;
                self.strand_returned(classes, &targets, &pass, &mut g)?;
                Ok(g[at..at + c.material_len()].to_vec())
            })
            .collect::<Result<_>>()?;
        let mut out = vec![0i128; c.material_len()];
        for p in parts {
            for (o, v) in out.iter_mut().zip(p) {
                *o += v;
            }
        }
        Ok(out)
    }

    /// [measurement; the lead, December 1] **Each row's chart tension before `held_from` and from it on**, one pass a row read twice by
    /// the return: the parts a ruler sums by rows or by places. Each is the chart's columns' covector followed by the face's read bias's
    /// (`A` entries).
    pub fn chart_tension_split(&self, rows: &[Vec<usize>], held_from: usize, past: bool, second: bool) -> Result<Vec<(Vec<i128>, Vec<i128>)>> {
        let (Some(c), Some(at)) = (self.chart.as_ref(), self.chart_at()) else { return refuse("a chart's tension on a field with no chart") };
        use rayon::prelude::*;
        rows.par_iter()
            .map(|classes| -> Result<(Vec<i128>, Vec<i128>)> {
                let pass = self.strand_pass_with(classes, true, past, second)?;
                let (rb, alphabet) = (self.layout.read_bias, self.declaration.alphabet);
                let read = |early: bool| -> Result<Vec<i128>> {
                    let mut g = vec![0i128; self.material_len()];
                    let targets: Vec<usize> = classes.iter().enumerate().map(|(t, &u)| if (t < held_from) == early { u } else { crate::field::UNCOMPARED }).collect();
                    self.strand_returned(classes, &targets, &pass, &mut g)?;
                    // the chart's columns' covector, then the face's read bias's (`Σ_t δz_t`, a present face a founding regresses out)
                    Ok(g[at..at + c.w.len()].iter().chain(&g[rb..rb + alphabet]).copied().collect())
                };
                Ok((read(true)?, read(false)?))
            })
            .collect()
    }

    /// [measurement; the lead, December 1] **A pool's read of each row in one pass**: the chart's columns' covector over every place
    /// (the tension), the face's read bias's (`Σ_t δz_t`), and the circles' charges' sums and squares over the open places with their
    /// count (in the charges' order: the bank's real parts, then its imaginary ones): what a founding regresses and whitens with.
    pub fn chart_pool_read(&self, rows: &[Vec<usize>], past: bool, second: bool) -> Result<Vec<PoolRow>> {
        let (Some(c), Some(at)) = (self.chart.as_ref(), self.chart_at()) else { return refuse("a chart's pool read on a field with no chart") };
        use rayon::prelude::*;
        let (rb, alphabet) = (self.layout.read_bias, self.declaration.alphabet);
        rows.par_iter()
            .map(|classes| -> Result<PoolRow> {
                let pass = self.strand_pass_with(classes, true, past, second)?;
                let mut g = vec![0i128; self.material_len()];
                self.strand_returned(classes, classes, &pass, &mut g)?;
                let mut row = PoolRow { tension: g[at..at + c.w.len()].to_vec(), bias: g[rb..rb + alphabet].to_vec(), sums: vec![0; 2 * c.circles], squares: vec![0; 2 * c.circles], count: 0 };
                for q in pass.chart.iter().filter(|q| q.len() == 2 * c.circles) {
                    for ((sk, qk), &v) in row.sums.iter_mut().zip(row.squares.iter_mut()).zip(q) {
                        *sk += i128::from(v);
                        *qk += (i128::from(v) * i128::from(v)) as u128;
                    }
                    row.count += 1;
                }
                Ok(row)
            })
            .collect()
    }

    /// [measurement; the lead, December 1, the expression record §2] **What each candidate facet removes**, read by a forward pass: for a
    /// facet `(χ, v)` (its symbols' side `[A]` on `2^(−16)`, its circles' side `[2B]` in the charges' order) the place's drive is `y_t =
    /// rel(Σ_p v_p Qm_p(t), 16)`, and over the open places `G = Σ_t rel(y_t Σ_a δz_t(a) χ(a), 40)` (the code's slope along the facet,
    /// `δz` the face's covector on `2^(−24)`) and `H' = Σ_t rel(y_t² F_t, 24)` with `F_t = rel(Σ_a p_a χ_a², 32) − rel((Σ_a p_a χ_a)², 56)` on `2^(−24)` (its curvature less `ln 2`,
    /// `p` the face on `2^(−24)`). The facet at its regression's size removes `G² / (2 ln 2 H')` bits (the Gauss–Newton step of the
    /// founding law, `contact.tension-founds-face`), at the column scale `α = −G / (ln 2 H')`. Returns each facet's `(G, H')` and the
    /// open places read.
    pub fn chart_facet_removal(&self, rows: &[Vec<usize>], facets: &[(Vec<i32>, Vec<i64>)], past: bool, second: bool) -> Result<(Vec<(i128, i128)>, u64)> {
        use rayon::prelude::*;
        let fb = crate::field::FACE_BITS;
        let parts: Vec<(Vec<(i128, i128)>, u64)> = rows
            .par_iter()
            .map(|classes| -> Result<(Vec<(i128, i128)>, u64)> {
                let pass = self.strand_pass_with(classes, false, past, second)?;
                let mut out = vec![(0i128, 0i128); facets.len()];
                let mut n = 0u64;
                for (t, (face, &u)) in pass.faces.iter().zip(classes).enumerate().skip(1) {
                    let Some(q) = pass.chart_at(t) else { continue };
                    let dz = face.covector(u);
                    n += 1;
                    for (o, (chi, v)) in out.iter_mut().zip(facets) {
                        let y = crate::field::release(v.iter().zip(q).map(|(&vp, &c)| i128::from(vp) * i128::from(c)).sum(), fb);
                        let (mut gchi, mut pchi, mut pchi2) = (0i128, 0i128, 0i128);
                        for (a, &d) in dz.iter().enumerate() {
                            let (x, p) = (i128::from(chi[a]), i128::from(d) + if a == u { 1 << crate::field::COVECTOR_BITS } else { 0 });
                            gchi += i128::from(d) * x;
                            pchi += p * x;
                            pchi2 += p * x * x;
                        }
                        let f = crate::field::release(pchi2, 2 * fb) - crate::field::release(pchi * pchi, crate::field::COVECTOR_BITS + 2 * fb);
                        o.0 += crate::field::release(y * gchi, crate::field::COVECTOR_BITS + fb);
                        o.1 += crate::field::release(y * y * f, crate::field::COVECTOR_BITS);
                    }
                }
                Ok((out, n))
            })
            .collect::<Result<_>>()?;
        let mut out = vec![(0i128, 0i128); facets.len()];
        let mut n = 0u64;
        for (p, c) in parts {
            for (o, v) in out.iter_mut().zip(p) {
                o.0 += v.0;
                o.1 += v.1;
            }
            n += c;
        }
        Ok((out, n))
    }

    /// [measurement; the lead, December 1] **A row's faces read by two streams** (a ruler's: the faces at every place, the first a blank).
    pub fn strand_faces_of(&self, classes: &[usize], past: bool, second: bool) -> Result<Vec<crate::field::TowerFace>> {
        Ok(self.strand_pass_with(classes, false, past, second)?.faces)
    }

    /// [measurement; the lead, December 2] **Her read at chosen open places** of a passage read by two streams (the lane chart of the state
    /// her face reads, `D` on `2^(−16)`, the read the budget's gate reads), with her acts' spans: a premise read for a part that would read
    /// her state there. A reading: nothing is trained.
    pub fn strand_reads_at(&self, classes: &[usize], past: bool, second: bool, acts: &[(usize, usize, usize)], places: &[usize]) -> Result<Vec<Vec<i32>>> {
        let pass = self.strand_pass_acted(classes, true, past, second, &[], acts)?;
        let (n, dw) = (classes.len(), self.declaration.width);
        places
            .iter()
            .map(|&t| {
                if t >= n {
                    return refuse("a read past the passage");
                }
                let (mut r, mut s) = (Vec::with_capacity(dw), Vec::new());
                crate::contact::lane_chart(&pass.last[(n + t) * dw..(n + t + 1) * dw], self.declaration.lanes, &mut r, &mut s)?;
                Ok(r)
            })
            .collect()
    }

    /// [measurement; the Opus thread's order of December 4, 04:05 UTC (the ring's write-back, its heads on the medium)] **The medium at
    /// chosen open places**: the state the first tick begins from at each place's open site (`x⁰`, its opening as the strand pass forms it),
    /// read as her read is (each lane a ratio to its own power, `lane_chart`), on `2^(−16)`: what the ring's heads read where they read the
    /// medium in place of her read. A ruler.
    pub fn strand_openings_at(&self, classes: &[usize], past: bool, second: bool, acts: &[(usize, usize, usize)], places: &[usize]) -> Result<Vec<Vec<i32>>> {
        let pass = self.strand_pass_acted(classes, true, past, second, &[], acts)?;
        let (n, dw) = (classes.len(), self.declaration.width);
        let opening = &pass.ticks.first().ok_or(crate::field::TowerError::Refused("a pass with no tick"))?.before;
        places
            .iter()
            .map(|&t| {
                if t >= n {
                    return refuse("a read past the passage");
                }
                let (mut r, mut s) = (Vec::with_capacity(dw), Vec::new());
                crate::contact::lane_chart(&opening[(n + t) * dw..(n + t + 1) * dw], self.declaration.lanes, &mut r, &mut s)?;
                Ok(r)
            })
            .collect()
    }

    /// [measurement; the lead, December 2] **What each receiver puts on the written symbol at each open place**, read by two streams with
    /// her acts: `[g, f(x), p(x), q(x)]` on `2^(−16)`, the fovea's budget's gate (zero where no shares join her face), the fovea's share
    /// of the place's symbol, her own face's and the joined face's (place 0 none). A reading of which route codes a place.
    ///
    /// [the lead, December 2] With a fifth entry, the share of the place's symbol under **the two receivers' precision-weighted meet** (the
    /// formal thread's closure law of December 1 20:57 UTC, read here as a ruler before any build): `log₂ m(u) = (H_f log₂ p(u) + H_p log₂
    /// f(u)) / (H_p + H_f)`, normalized, `p` her own face, `f` the fovea's own face (its shares with the no-source share spread over the
    /// alphabet), `H` each one's entropy in bits: each receiver weighed by its precision, the inverse of its spread, with no gate learned.
    pub fn strand_budget_at(&self, classes: &[usize], past: bool, second: bool, acts: &[(usize, usize, usize)]) -> Result<Vec<[i64; 5]>> {
        let pass = self.strand_pass_acted(classes, true, past, second, &[], acts)?;
        let (n, dw) = (classes.len(), self.declaration.width);
        let reaches = self.reaches();
        (1..n)
            .map(|t| {
                let read = self.face_of_heard(&pass.last[(n + t) * dw..(n + t + 1) * dw], &reaches, pass.heard_at(t, dw), pass.chart_at(t), pass.fovea_at(t))?;
                let gate = match pass.shares.get(t).filter(|s| !s.is_empty()) {
                    Some(sh) => self.heard_mix_with(&read.read, sh, pass.fovea_top.get(t).copied().unwrap_or(0))?.gate as i64,
                    None => 0,
                };
                let x = classes[t];
                let fx: i64 = pass.fovea_at(t).map_or(0, |f| f.iter().filter(|&&(c, _)| c == x).map(|&(_, v)| v).sum());
                let own = read.own.as_ref().unwrap_or(&read.face);
                let share = |m: u128, tot: u128| -> i64 { ((m << crate::field::FACE_BITS) / tot.max(1)) as i64 };
                // the meet: each face's log-shares and entropy on the code's grain, the logits on the faces' grain
                let a = own.masses.len();
                let ln_p: Vec<i64> = own.masses.iter().map(|&m| crate::field::ratio_code(m.max(1), own.total)).collect();
                let h_p: i128 = own.masses.iter().zip(&ln_p).map(|(&m, &c)| m as i128 * i128::from(c)).sum::<i128>() / (own.total as i128).max(1);
                let one = 1u128 << crate::field::FACE_BITS;
                let mut fov = vec![0u128; a];
                let mut held = 0u128;
                for &(c, v) in pass.fovea_at(t).unwrap_or(&[]).iter().filter(|&&(c, _)| c < a) {
                    fov[c] += v.max(0) as u128;
                    held += v.max(0) as u128;
                }
                let rest = one.saturating_sub(held);
                let fm: Vec<u128> = fov.iter().map(|&v| v * a as u128 + rest).collect();
                let ft = one * a as u128;
                let ln_f: Vec<i64> = fm.iter().map(|&m| crate::field::ratio_code(m.max(1), ft)).collect();
                let h_f: i128 = fm.iter().zip(&ln_f).map(|(&m, &c)| m as i128 * i128::from(c)).sum::<i128>() / ft as i128;
                let z: Vec<i64> = (0..a)
                    .map(|u| {
                        let mixed = if h_p + h_f == 0 { -i128::from(ln_p[u]) } else { crate::field::div_nearest(-(h_f * i128::from(ln_p[u]) + h_p * i128::from(ln_f[u])), h_p + h_f) };
                        crate::field::release(mixed, crate::field::READ_BITS - crate::field::FACE_BITS) as i64
                    })
                    .collect();
                let meet = self.tempered(&z, 1);
                Ok([gate, fx, share(own.masses[x], own.total), share(read.face.masses[x], read.face.total), share(meet.masses[x], meet.total)])
            })
            .collect()
    }

    /// [measurement; the lead, December 2, the formal thread's G5 and G6 of 05:57 UTC] **The two receivers' parts at each open place**, read
    /// by two streams with her acts: the written symbol, her own face's codes and the fovea's own face's (its shares with the no-source share
    /// spread over the alphabet), each on `2^(−20)` bits, their entropies, and the joined face's code of the symbol (`None` where the fovea's
    /// shares hold no symbol, place 0 none), and the fovea's own face's numerators over `2^16 A`. A ruler's operand for a meet weighed by
    /// calibrated spreads ([`Constitution::meet_code`]).
    #[allow(clippy::type_complexity)]
    pub fn strand_meet_parts(&self, classes: &[usize], past: bool, second: bool, acts: &[(usize, usize, usize)]) -> Result<Vec<Option<(usize, Vec<i64>, Vec<i64>, i128, i128, i64, Vec<u128>)>>> {
        let pass = self.strand_pass_acted(classes, true, past, second, &[], acts)?;
        let (n, dw) = (classes.len(), self.declaration.width);
        let reaches = self.reaches();
        (1..n)
            .map(|t| {
                let read = self.face_of_heard(&pass.last[(n + t) * dw..(n + t + 1) * dw], &reaches, pass.heard_at(t, dw), pass.chart_at(t), pass.fovea_at(t))?;
                let own = read.own.as_ref().unwrap_or(&read.face);
                let x = classes[t];
                let a = own.masses.len();
                let one = 1u128 << crate::field::FACE_BITS;
                let mut fov = vec![0u128; a];
                let mut held = 0u128;
                for &(c, v) in pass.fovea_at(t).unwrap_or(&[]).iter().filter(|&&(c, _)| c < a) {
                    fov[c] += v.max(0) as u128;
                    held += v.max(0) as u128;
                }
                if held == 0 {
                    return Ok(None);
                }
                let rest = one.saturating_sub(held);
                let fm: Vec<u128> = fov.iter().map(|&v| v * a as u128 + rest).collect();
                let ft = one * a as u128;
                let cp: Vec<i64> = own.masses.iter().map(|&m| crate::field::face_code(m, own.total)).collect();
                let cf: Vec<i64> = fm.iter().map(|&m| crate::field::face_code(m, ft)).collect();
                let hp: i128 = own.masses.iter().zip(&cp).map(|(&m, &c)| m as i128 * i128::from(c)).sum::<i128>() / own.total as i128;
                let hf: i128 = fm.iter().zip(&cf).map(|(&m, &c)| m as i128 * i128::from(c)).sum::<i128>() / ft as i128;
                let joined = crate::field::face_code(read.face.masses[x], read.face.total);
                Ok(Some((x, cp, cf, hp, hf, joined, fm)))
            })
            .collect()
    }

    /// [measurement; the lead, December 2] **A meet's code of `x`** from the two receivers' codes, her face weighed `wf` and the fovea's `wp`
    /// in the pool's numerator (`log₂ m = −(wf c_p + wp c_f)/(wp + wf)`, so `wp ∝` her spread and `wf ∝` the fovea's), normalized under the
    /// field's exponential: with `wp = H_p`, `wf = H_f` it is [`Constitution::meet_terms`]'s meet. A ruler.
    pub fn meet_code(&self, cp: &[i64], cf: &[i64], wp: i128, wf: i128, x: usize) -> i64 {
        let both = wp + wf;
        let z: Vec<i64> = (0..cp.len())
            .map(|u| {
                let pooled = if both == 0 { -i128::from(cp[u]) } else { crate::field::div_nearest(-(wf * i128::from(cp[u]) + wp * i128::from(cf[u])), both) };
                crate::field::release(pooled, crate::field::READ_BITS - crate::field::FACE_BITS) as i64
            })
            .collect();
        let face = self.tempered(&z, 1);
        crate::field::face_code(face.masses[x], face.total)
    }

    /// [measurement; the lead, December 2, the formal thread's G21] **The fovea's hypotheses at each open place without the kinds' key**, read
    /// by two streams with her acts: the written symbol, her own face's codes (the face the switched series joins, on `2^(−20)` bits), and
    /// each hypothesis as `(the class it reads, its evidence with no kind's log-weight on the codes' grain, its kind, the place it reads)`
    /// ([`crate::field::fovea::FoveaRows::hypothesis_lags`]), and the kinds' log-weights the field gives the place; place 0 none. A ruler
    /// refits the kinds' key over these.
    #[allow(clippy::type_complexity)]
    pub fn strand_kind_parts(&self, classes: &[usize], past: bool, second: bool, acts: &[(usize, usize, usize)]) -> Result<Vec<(usize, Vec<i64>, Vec<(usize, i64, usize, usize)>, Vec<i64>)>> {
        let Some(f) = self.fovea.as_ref() else { return refuse("the fovea's hypotheses on a field with no fovea") };
        let pass = self.strand_pass_acted(classes, true, past, second, &[], acts)?;
        let (n, dw) = (classes.len(), self.declaration.width);
        let reaches = self.reaches();
        (1..n)
            .map(|t| {
                let read = self.face_of_heard(&pass.last[(n + t) * dw..(n + t + 1) * dw], &reaches, pass.heard_at(t, dw), pass.chart_at(t), pass.fovea_at(t))?;
                let own = read.own.as_ref().unwrap_or(&read.face);
                let cp: Vec<i64> = own.masses.iter().map(|&m| crate::field::face_code(m, own.total)).collect();
                // [the formal thread's G52] where the field reads with its edges, the engine's in-span set, its close and its spent source
                let span = f.edged.then(|| {
                    let k = acts.iter().position(|&(_, a, b)| a <= t && t < b)?;
                    let (q, a, _) = acts[k];
                    let (end, tail) = crate::field::fovea::FoveaRows::span_by_earlier_act(classes, acts, k).unwrap_or_else(|| match self.ruler_edges {
                        Some((h, l)) => ((q + h).min(a), a.saturating_sub(l).max(q + h).min(a)),
                        None => (crate::field::fovea::FoveaRows::head_end(&pass.fovea_codes, q, a), crate::field::fovea::FoveaRows::tail_start(&pass.fovea_codes, q, a)),
                    });
                    Some((q, a, end, tail))
                });
                let lags = crate::field::fovea::FoveaRows::hypothesis_lags_spanned(classes, &pass.fovea_codes, t, f.mirror, crate::field::act_at(acts, t), &f.prior, &[], span.flatten(), f.head_edge, f.opening, f.opening.filter(|_| f.units), f.keyed, f.ground.filter(|_| f.slipped), f.ground.filter(|_| f.figured));
                // and the kinds' log-weights the field itself gives the place (on 2^-16 bits), the ruler's calibration
                let terms = if f.weigh.is_empty() { Vec::new() } else { f.kind_terms(&read.read, pass.kinds_question(f, t)) };
                Ok((classes[t], cp, lags.into_iter().map(|(at, e, k)| (crate::field::fovea::FoveaRows::class_read(classes, f.opening, at), e, k, at)).collect(), terms))
            })
            .collect()
    }

    /// [measurement; the lead, December 2, the formal thread's G28] **The question's head's mean read for an act `(q, a)`** as the engine
    /// reads it ([`crate::field::fovea::FoveaRows::head_end`] over her face's codes before the fovea, then the question's mean read to that
    /// end), the end, and the operand's end read from the act's side ([`crate::field::fovea::FoveaRows::tail_start`]). A ruler's operand.
    pub fn strand_head_mean(&self, classes: &[usize], past: bool, second: bool, acts: &[(usize, usize, usize)], q: usize, a: usize) -> Result<(Vec<i32>, usize, usize)> {
        let pass = self.strand_pass_acted(classes, true, past, second, &[], acts)?;
        let (n, dw) = (classes.len(), self.declaration.width);
        let reads: Vec<Vec<i32>> = (0..n)
            .map(|t| -> Result<Vec<i32>> {
                let (mut r, mut sc) = (Vec::with_capacity(dw), Vec::new());
                crate::contact::lane_chart(&pass.last[(n + t) * dw..(n + t + 1) * dw], self.declaration.lanes, &mut r, &mut sc)?;
                Ok(r)
            })
            .collect::<Result<_>>()?;
        let end = crate::field::fovea::FoveaRows::head_end(&pass.fovea_codes, q, a);
        let tail = crate::field::fovea::FoveaRows::tail_start(&pass.fovea_codes, q, a);
        // [the formal thread's G51] where the keys read the head's strand face, that face, its end the tail law's where an earlier act maps
        if self.fovea.as_ref().is_some_and(|f| f.head_face) {
            let k = acts.iter().position(|&(_, aa, b)| aa <= a && a < b);
            // [the formal thread's G56] the span's one head edge: the tail law's, else a held offset's, else the change point
            let s0 = k.and_then(|k| crate::field::fovea::FoveaRows::span_by_earlier_act(classes, acts, k)).map_or_else(|| self.ruler_edges.map_or(end, |(h, _)| (q + h).min(a)), |(e, _)| e);
            return Ok((self.head_face(classes, q, s0), end, tail));
        }
        Ok((crate::field::fovea::FoveaRows::question_mean(&reads, q, end, dw), end, tail))
    }

    /// [measurement; the lead, December 2, the formal thread's G24] **What the switch outside every act needs at each open place**, read by
    /// two streams with her acts: the written symbol, her own face's code of it, and where the fovea's shares hold a symbol its numerator of
    /// it `fnum(x)` and her mean of its numerators `Σ_u p(u) fnum(u)` (over `2^16 A`, the nearest quotient by her total, as
    /// [`Constitution::switch_evidence`] reads them), and the joined face's code of it as the field reads it (codes on `2^(−20)` bits; place
    /// 0 none). The switched series' code at any `ρ` and the switch's evidence at a place are functions of these alone. A ruler's operand.
    #[allow(clippy::type_complexity)]
    pub fn strand_switch_terms(&self, classes: &[usize], past: bool, second: bool, acts: &[(usize, usize, usize)]) -> Result<Vec<(usize, i64, Option<(u128, u128)>, i64)>> {
        let pass = self.strand_pass_acted(classes, true, past, second, &[], acts)?;
        let (n, dw) = (classes.len(), self.declaration.width);
        let reaches = self.reaches();
        let one = 1u128 << crate::field::FACE_BITS;
        (1..n)
            .map(|t| {
                let read = self.face_of_heard(&pass.last[(n + t) * dw..(n + t + 1) * dw], &reaches, pass.heard_at(t, dw), pass.chart_at(t), pass.fovea_at(t))?;
                let own = read.own.as_ref().unwrap_or(&read.face);
                let x = classes[t];
                let a = own.masses.len();
                let her = crate::field::face_code(own.masses[x], own.total);
                let joined = crate::field::face_code(read.face.masses[x], read.face.total);
                let mut s = vec![0u128; a];
                let mut held = 0u128;
                for &(u, v) in pass.shares.get(t).map_or(&[][..], Vec::as_slice).iter().filter(|&&(u, _)| u < a) {
                    let v16 = v >> (crate::field::SHARE_BITS - crate::field::FACE_BITS);
                    s[u] += v16;
                    held += v16;
                }
                let terms = (held > 0).then(|| {
                    let rest = one.saturating_sub(held);
                    let fnum = |u: usize| s[u] * a as u128 + rest;
                    let sum: u128 = (0..a).map(|u| own.masses[u] * fnum(u)).sum();
                    (fnum(x), crate::field::div_nearest(sum as i128, own.total as i128) as u128)
                });
                Ok((x, her, terms, joined))
            })
            .collect()
    }

    /// [measurement; the lead, December 2, the formal thread's G7 of 06:09 UTC] **A series meet's code of `x`**: the two receivers' evidence
    /// added, `log₂ m = −(c_p np/dp + c_f nf/df)` normalized under the field's exponential (each receiver's codes tempered by `n/d`; at
    /// `1/1` both, `m ∝ p f`). A ruler.
    pub fn series_code(&self, cp: &[i64], cf: &[i64], (np, dp): (i128, i128), (nf, df): (i128, i128), x: usize) -> i64 {
        let z: Vec<i64> = (0..cp.len())
            .map(|u| {
                let sum = crate::field::div_nearest(i128::from(cp[u]) * np, dp.max(1)) + crate::field::div_nearest(i128::from(cf[u]) * nf, df.max(1));
                crate::field::release(-sum, crate::field::READ_BITS - crate::field::FACE_BITS) as i64
            })
            .collect();
        let face = self.tempered(&z, 1);
        crate::field::face_code(face.masses[x], face.total)
    }

    /// [measurement; the lead, December 2, the formal thread's G14] **Each kind's shares at each open place**, read by two streams with her
    /// acts: the held lags' and the mirrors' shares by class and each standing centre's `(h, class, share)`, on `2^(−16)` (empty where the
    /// fovea's hypotheses are not weighed). A ruler's operand.
    #[allow(clippy::type_complexity)]
    pub fn strand_kind_shares(&self, classes: &[usize], past: bool, second: bool, acts: &[(usize, usize, usize)]) -> Result<Vec<(Vec<Vec<(usize, i64)>>, Vec<(usize, usize, i64)>)>> {
        let pass = self.strand_pass_acted(classes, false, past, second, &[], acts)?;
        Ok((0..classes.len()).map(|t| (pass.fovea_kinds.get(t).cloned().unwrap_or_default(), pass.fovea_prior.get(t).cloned().unwrap_or_default())).collect())
    }

    /// [measurement; the lead, December 2, the formal thread's G50 and G60] [`Constitution::strand_faces_acted`] with the switch's `ρ` at every
    /// place (on `2^(−16)`, empty where the fovea holds no switch) and the fovea's shares by class (on `2^(−16)`).
    #[allow(clippy::type_complexity)]
    pub fn strand_faces_rho_acted(&self, classes: &[usize], past: bool, second: bool, acts: &[(usize, usize, usize)]) -> Result<(Vec<crate::field::TowerFace>, Vec<i64>, Vec<Vec<(usize, i64)>>)> {
        let pass = self.strand_pass_acted(classes, false, past, second, &[], acts)?;
        Ok((pass.faces, pass.fovea_rho, pass.fovea))
    }

    /// [measurement; the lead, December 2, the formal thread's V1] [`Constitution::strand_faces_rho_acted`] with each place's kinds' shares
    /// by class (the held lags', the mirrors', the runs begun at an edge and the keys, where they stand) and its centres' (each `(h, class,
    /// share)`, the units' edges among them), on `2^(−16)`: who paid a place's share of the written symbol.
    #[allow(clippy::type_complexity)]
    pub fn strand_reads_acted(&self, classes: &[usize], past: bool, second: bool, acts: &[(usize, usize, usize)]) -> Result<(Vec<crate::field::TowerFace>, Vec<i64>, Vec<Vec<(usize, i64)>>, Vec<Vec<Vec<(usize, i64)>>>, Vec<Vec<(usize, usize, i64)>>)> {
        let pass = self.strand_pass_acted(classes, false, past, second, &[], acts)?;
        Ok((pass.faces, pass.fovea_rho, pass.fovea, pass.fovea_kinds, pass.fovea_prior))
    }

    /// [`Constitution::strand_faces_of`] with the first places of her acts ([`crate::field::Region::acts`]), where the fovea's prior reads.
    pub fn strand_faces_acted(&self, classes: &[usize], past: bool, second: bool, acts: &[(usize, usize, usize)]) -> Result<Vec<crate::field::TowerFace>> {
        Ok(self.strand_pass_acted(classes, false, past, second, &[], acts)?.faces)
    }

    /// [measurement; the lead, December 1] **Each row's code over its own answer**, read by two streams: for each row and its answer's
    /// first place `from` (her act's, [`crate::field::Region::acts`]), `Σ_(t ≥ from) −log₂ p̂_t(u_t)` on the code's grain, with the places counted. The reference answer's own code at
    /// the panel's rows, a read whose scatter is the rows' and not a draw's (a write is a draw at the field's temperature).
    pub fn strand_codes_from(&self, rows: &[(Vec<usize>, usize)], past: bool, second: bool) -> Result<Vec<(i64, usize)>> {
        let acted: Vec<(Vec<usize>, usize, Vec<(usize, usize, usize)>)> = rows.iter().map(|(c, from)| (c.clone(), *from, if *from < c.len() { vec![(0, *from, c.len())] } else { Vec::new() })).collect();
        self.strand_codes_acted(&acted, past, second)
    }

    /// [measurement; the lead, December 2, the formal thread's G34] [`Constitution::strand_codes_from`] with each row's acts given (a lined
    /// row lays its known record and its own as acts, the last one's answer from `from`).
    #[allow(clippy::type_complexity)]
    pub fn strand_codes_acted(&self, rows: &[(Vec<usize>, usize, Vec<(usize, usize, usize)>)], past: bool, second: bool) -> Result<Vec<(i64, usize)>> {
        Ok(self.strand_codes_switched(rows, past, second)?.into_iter().map(|(c, n, _)| (c, n)).collect())
    }

    /// [measurement; the lead, December 2, the formal thread's G40] [`Constitution::strand_codes_acted`] with the switch's `ρ` summed over
    /// each row's answer places (on `2^(−16)`, zero where the fovea holds no switch).
    #[allow(clippy::type_complexity)]
    pub fn strand_codes_switched(&self, rows: &[(Vec<usize>, usize, Vec<(usize, usize, usize)>)], past: bool, second: bool) -> Result<Vec<(i64, usize, i64)>> {
        use rayon::prelude::*;
        rows.par_iter()
            .map(|(classes, from, acts)| -> Result<(i64, usize, i64)> {
                // [the lead, December 2] the reference is her act: the fovea's prior reads from its first place
                let pass = self.strand_pass_acted(classes, false, past, second, &[], acts)?;
                let mut code = 0i64;
                let mut n = 0usize;
                let mut rho = 0i64;
                for (t, (f, &u)) in pass.faces.iter().zip(classes).enumerate().skip((*from).max(1)) {
                    code += crate::field::ratio_code(f.masses[u], f.total);
                    rho += pass.fovea_rho.get(t).copied().unwrap_or(0);
                    n += 1;
                }
                Ok((code, n, rho))
            })
            .collect()
    }

    /// [measurement; the lead, November 30, #1314] **A row's code from `from` on**, read by two streams: `Σ_(t ≥ from) −log₂ p̂_t(u_t)`
    /// on the code's grain, summed over the rows.
    pub fn strand_code_from(&self, rows: &[Vec<usize>], from: usize, past: bool, second: bool) -> Result<i64> {
        use rayon::prelude::*;
        let codes: Vec<i64> = rows
            .par_iter()
            .map(|classes| -> Result<i64> {
                let pass = self.strand_pass_with(classes, false, past, second)?;
                Ok(pass.faces.iter().zip(classes).enumerate().filter(|(t, _)| *t >= from.max(1)).map(|(_, (f, &u))| crate::field::ratio_code(f.masses[u], f.total)).sum::<i64>())
            })
            .collect::<Result<_>>()?;
        Ok(codes.iter().sum())
    }
}

impl crate::field::Constitution {
    /// [measurement; the lead, November 30, #1314] **The bank's largest charge** at any open place of the rows, read by two streams: the
    /// scale a founding's search of the chart's columns is read against.
    pub fn chart_charge_top(&self, rows: &[Vec<usize>], past: bool, second: bool) -> Result<i64> {
        use rayon::prelude::*;
        let tops: Vec<i64> = rows
            .par_iter()
            .map(|classes| -> Result<i64> {
                let pass = self.strand_pass_with(classes, false, past, second)?;
                Ok(pass.chart.iter().flat_map(|q| q.iter()).map(|v| v.abs()).max().unwrap_or(0))
            })
            .collect::<Result<_>>()?;
        Ok(tops.into_iter().max().unwrap_or(0))
    }
}
