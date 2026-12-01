//! [definition; the lead, December 1, Brandon's message of 05:43 UTC (foveating mechanisms) and the formal thread's record of that
//! morning §4.3] **The fovea: resolution moved to where the news is.** Beside the contact's fixed foveation at the present (its near field
//! whole, its far sources by the octave of their distance), a second read laid at the place of most coincidence evidence: at an open
//! place `i`, each lag `d` gathers the code her own face gave the places that agree back from `i − 1` (`u_(i−k) = u_(i−k−d)` for
//! `k = 1 … R_d`, a disagreement ending it: the fovea's release, its stop), `E_d = Σ_(k ≤ R_d) code_(i−k)`, and takes its weight `2^(E_d)`
//! in the partition with the hypothesis of no source (weight one). The fovea reads what stands one lag back from the place, `u_(i−d)`,
//! as it advances one place per place written; its read at a place is the shares `f_i(c) = Σ_(d: u_(i−d) = c) w_d / Σ w`, on `2^(−16)`.
//! What the read does to her face is learned, through the read symbol's word: the read `r = rel(Σ_c f_i(c) E(c), 16)` (each symbol it
//! reads through the encoding her face reads that symbol with), the lift `y = rel(K r, 16)` with `K` (`[D][D]` on `2^(−16)`) material
//! founded at zero, and her logits take `z(a) += rel(⟨E(a), y⟩, 16)`; its return `δK[x][y] += rel(δy[x] r[y], 16)`, `δy = rel(Σ_a δz(a)
//! E(a), 16)` (the encodings' covector through this path is held). Its placement is her own coincidences weighed by her own codes, and
//! its map is located by deposition, so it serves a copy, a reversal's mirror and a line's earlier word alike, and no copy is authored.
//!
//! [the lead, December 1 12:40 UTC] Why the word: the map was first `M` `[A][A]`, a table of free rows by the symbol it reads and the
//! symbol it lifts, which the guide's rule on symbols bars (a symbol is a word, never a class index with free rows): what a copy of
//! capitals taught, no lowercase letter's row held, and the line's mix holds the lowercase letters out of every move. Through the word,
//! one map `K` takes every copy her mix shows, whatever its set (the afternoon's record §6.5).
//!
//! Why: on December 1 a premise read (`read-fovea`, the line at 3,000 sections) put 0.84 of a fovea's mass on a long copy's reference
//! symbol where her face put 0.44 to 0.48 on it, and the long copies are where her line loses most as it trains on.

use crate::field::{refuse, release, Result, FACE_BITS, READ_BITS};

/// The fovea's map over the read symbol's word, `K` `[D][D]` on `2^(−16)`: row `x` the lift's coordinate, column `y` the read's.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FoveaRows {
    pub alphabet: usize,
    pub width: usize,
    pub k: Vec<i32>,
}

impl FoveaRows {
    /// Founded at zero: every face is the field's before it, bit for bit.
    pub fn founded(alphabet: usize, width: usize) -> Self {
        Self { alphabet, width, k: vec![0; width * width] }
    }

    /// The text: `fovea A D`, then the map's line.
    pub fn to_text(&self) -> String {
        format!("fovea {} {}\n{}\n", self.alphabet, self.width, self.k.iter().map(i32::to_string).collect::<Vec<_>>().join(" "))
    }

    /// The fovea's shares at place `i` from the places' classes and the code her face gave each place's symbol (on `2^(−20)` bits,
    /// `codes[t]` at place `t`): `(class, share on 2^(−16))`, each class once, the classes in order of first meeting.
    pub fn shares(exponential: &crate::field::Exponential, classes: &[usize], codes: &[i64], i: usize) -> Vec<(usize, i64)> {
        Self::shares_and_evidence(exponential, classes, codes, i).0
    }

    /// [`FoveaRows::shares`] with the fovea's own evidence at the place: its top lag's `E_d` on `2^(−16)` bits (zero where no lag
    /// agrees), which the fovea's budget reads ([`crate::field::heard::HeardJoin::Fovea`]).
    pub fn shares_and_evidence(exponential: &crate::field::Exponential, classes: &[usize], codes: &[i64], i: usize) -> (Vec<(usize, i64)>, i64) {
        let mut lags: Vec<(usize, i64)> = Vec::new();
        for d in 1..i {
            let mut e = 0i64;
            let mut k = 1;
            while k + d <= i && classes[i - k] == classes[i - k - d] {
                e += codes[i - k];
                k += 1;
            }
            if k > 1 {
                lags.push((d, e));
            }
        }
        if lags.is_empty() {
            return (Vec::new(), 0);
        }
        // on the faces' grain (the codes' grain released), the weights relative to the largest
        let at_face = |e: i64| -> i128 { release(i128::from(e), READ_BITS - FACE_BITS) };
        let top = lags.iter().map(|&(_, e)| at_face(e)).max().unwrap_or(0).max(0);
        let weight = |x: i128| -> u128 { exponential.below_one(x - top) };
        let none = weight(0);
        let mut by: Vec<(usize, u128)> = Vec::new();
        for &(d, e) in &lags {
            let c = classes[i - d];
            let w = weight(at_face(e));
            match by.iter_mut().find(|(cc, _)| *cc == c) {
                Some(slot) => slot.1 += w,
                None => by.push((c, w)),
            }
        }
        let total = none + by.iter().map(|&(_, w)| w).sum::<u128>();
        let shares = by.into_iter().map(|(c, w)| (c, ((w << FACE_BITS) / total) as i64)).filter(|&(_, s)| s > 0).collect();
        (shares, top as i64)
    }

    /// The fovea's read at a place, `r = rel(Σ_c f(c) E(c), 16)` (`D`), from its shares and the encodings `enc` (`[A][D]` on
    /// `2^(−16)`, the rows her face reads each symbol with).
    pub fn read_of(&self, enc: &[i32], f: &[(usize, i64)]) -> Vec<i64> {
        let dw = self.width;
        (0..dw).map(|y| release(f.iter().map(|&(c, s)| i128::from(enc[c * dw + y]) * i128::from(s)).sum(), FACE_BITS) as i64).collect()
    }

    /// The lift of a read, `y = rel(K r, 16)` (`D`).
    pub fn lift(&self, r: &[i64]) -> Vec<i64> {
        let dw = self.width;
        (0..dw).map(|x| release(self.k[x * dw..(x + 1) * dw].iter().zip(r).map(|(&kv, &rv)| i128::from(kv) * i128::from(rv)).sum(), FACE_BITS) as i64).collect()
    }

    /// The fovea's term on the logits at a place: `rel(⟨E(a), y⟩, 16)` for every symbol `a`, `y` the lift of its read.
    pub fn logits(&self, enc: &[i32], f: &[(usize, i64)]) -> Vec<i64> {
        let dw = self.width;
        let y = self.lift(&self.read_of(enc, f));
        (0..self.alphabet).map(|a| release(enc[a * dw..(a + 1) * dw].iter().zip(&y).map(|(&e, &v)| i128::from(e) * i128::from(v)).sum(), FACE_BITS) as i64).collect()
    }

    /// The map's covector at one place: `δy = rel(Σ_a δz(a) E(a), 16)`, then `δK[x][y] += rel(δy[x] r[y], 16)`.
    pub fn returned(&self, enc: &[i32], dz: &[i64], f: &[(usize, i64)], dk: &mut [i128]) {
        let dw = self.width;
        let r = self.read_of(enc, f);
        let dy: Vec<i128> = (0..dw).map(|x| release(dz.iter().enumerate().map(|(a, &d)| i128::from(d) * i128::from(enc[a * dw + x])).sum(), FACE_BITS)).collect();
        for (x, &d) in dy.iter().enumerate() {
            if d == 0 {
                continue;
            }
            for (yy, &rv) in r.iter().enumerate() {
                dk[x * dw + yy] += release(d * i128::from(rv), FACE_BITS);
            }
        }
    }

    /// Read back from its text.
    pub fn read(alphabet: usize, width: usize, k: Vec<i32>) -> Result<Self> {
        if k.len() != width * width {
            return refuse("a fovea whose map is not the face width's square");
        }
        Ok(Self { alphabet, width, k })
    }
}
