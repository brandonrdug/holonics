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
}

impl ChartRows {
    /// The columns' length.
    pub fn len(circles: usize, width: usize) -> usize {
        circles * 2 * width
    }

    /// The chart's material: its columns, then its symbols' chart.
    pub fn material_len(&self) -> usize {
        self.w.len() + self.chi.len()
    }

    /// Founded with its columns at zero: every face is the field's before it, bit for bit.
    pub fn founded(circles: usize, width: usize, chi: Vec<i32>) -> Self {
        Self { circles, width, chi, w: vec![0; Self::len(circles, width)] }
    }

    /// The text: `chart CIRCLES WIDTH`, the chart's line, then the columns' line.
    pub fn to_text(&self) -> String {
        let join = |v: &[i32]| v.iter().map(i32::to_string).collect::<Vec<_>>().join(" ");
        format!("chart {} {}\n{}\n{}\n", self.circles, self.width, join(&self.chi), join(&self.w))
    }

    /// The chart's read at one place: `s_j` from the bank's charges there (`[B]` real parts, then `[B]` imaginary, on `2^(−16)`).
    pub fn read(&self, charges: &[i64]) -> Result<Vec<i64>> {
        let b = self.circles;
        if charges.len() != 2 * b {
            return refuse("a chart read at a place whose bank charges are not the bank's");
        }
        Ok((0..self.width)
            .map(|j| {
                (0..b)
                    .map(|k| {
                        let (wr, wi) = (i128::from(self.w[(k * 2) * self.width + j]), i128::from(self.w[(k * 2 + 1) * self.width + j]));
                        crate::field::release(wr * i128::from(charges[k]) + wi * i128::from(charges[b + k]), crate::field::FACE_BITS) as i64
                    })
                    .sum()
            })
            .collect())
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
    /// [measurement; the lead, December 1] **The power of each circle part the chart reads**, `Σ_t Qm_kp(t)²` over every open place of
    /// the rows, their sums `Σ_t Qm_kp(t)`, and the count of those places: each part's own unit (its charge's mean square about its
    /// mean) is the scale its tension is read in, and its mean is the offset a founding regresses out with the face's read bias.
    pub fn chart_charge_power(&self, rows: &[Vec<usize>], past: bool, second: bool) -> Result<(Vec<u128>, Vec<i128>, u64)> {
        use rayon::prelude::*;
        let parts: Vec<(Vec<u128>, Vec<i128>, u64)> = rows
            .par_iter()
            .map(|classes| -> Result<(Vec<u128>, Vec<i128>, u64)> {
                let pass = self.strand_pass_with(classes, false, past, second)?;
                let (mut p, mut m): (Vec<u128>, Vec<i128>) = (Vec::new(), Vec::new());
                let mut n = 0u64;
                for q in pass.chart.iter().filter(|q| !q.is_empty()) {
                    if p.is_empty() {
                        p = vec![0; q.len()];
                        m = vec![0; q.len()];
                    }
                    for ((pk, mk), &v) in p.iter_mut().zip(m.iter_mut()).zip(q) {
                        *pk += (i128::from(v) * i128::from(v)) as u128;
                        *mk += i128::from(v);
                    }
                    n += 1;
                }
                Ok((p, m, n))
            })
            .collect::<Result<_>>()?;
        let (mut out, mut sums): (Vec<u128>, Vec<i128>) = (Vec::new(), Vec::new());
        let mut count = 0u64;
        for (p, m, n) in parts {
            if out.is_empty() {
                out = vec![0; p.len()];
                sums = vec![0; m.len()];
            }
            for (o, v) in out.iter_mut().zip(p) {
                *o += v;
            }
            for (o, v) in sums.iter_mut().zip(m) {
                *o += v;
            }
            count += n;
        }
        Ok((out, sums, count))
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
