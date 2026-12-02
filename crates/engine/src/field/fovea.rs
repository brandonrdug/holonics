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
    /// [the lead, December 2] Whether the fovea's hypotheses take the lags that grow by two (the mirror) beside the held ones: a declared
    /// part, written `mirror` after the fovea's width, only where set.
    pub mirror: bool,
}

impl FoveaRows {
    /// Founded at zero: every face is the field's before it, bit for bit.
    pub fn founded(alphabet: usize, width: usize) -> Self {
        Self { alphabet, width, k: vec![0; width * width], mirror: false }
    }

    /// The parafovea's map `K₂` laid after `K` at zero: every face as it was, bit for bit. Refused where it previews already.
    pub fn with_preview(&self) -> Result<Self> {
        if self.previews() {
            return refuse("a fovea that previews already");
        }
        let mut out = self.clone();
        out.k.resize(2 * self.width * self.width, 0);
        Ok(out)
    }

    /// The text: `fovea A D`, then the map's line.
    pub fn to_text(&self) -> String {
        format!("fovea {} {}{}\n{}\n", self.alphabet, self.width, if self.mirror { " mirror" } else { "" }, self.k.iter().map(i32::to_string).collect::<Vec<_>>().join(" "))
    }

    /// The fovea's shares at place `i` from the places' classes and the code her face gave each place's symbol (on `2^(−20)` bits,
    /// `codes[t]` at place `t`): `(class, share on 2^(−16))`, each class once, the classes in order of first meeting.
    pub fn shares(exponential: &crate::field::Exponential, classes: &[usize], codes: &[i64], i: usize) -> Vec<(usize, i64)> {
        Self::shares_and_evidence(exponential, classes, codes, i, None, false).0
    }

    /// [`FoveaRows::shares`] with the fovea's own evidence at the place: its top lag's `E_d` on `2^(−16)` bits (zero where no lag
    /// agrees), which the fovea's budget reads ([`crate::field::heard::HeardJoin::Fovea`]).
    ///
    /// [the lead, December 1 18:10 UTC] With `preview` (the alphabet `A`), each lag `d ≥ 2` also reads the source's next place,
    /// `u_(i−d+1)`, at its weight over the same total: the parafovea. Its shares follow the read's, each class offset by `A`. Why: at a
    /// copy's end the fovea's read is the source's space either way, and only the source's next place (an item, or the `=` that closes it)
    /// tells a copy that goes on from one that ends; on the line her long copies' cost stood in the band where her mix's copies end (items
    /// 7 to 12), and her writes closed there even with the fovea's evidence weighed at one bit of logit a bit (GUESS_F15).
    pub fn shares_and_evidence(exponential: &crate::field::Exponential, classes: &[usize], codes: &[i64], i: usize, preview: Option<usize>, mirror: bool) -> (Vec<(usize, i64)>, i64) {
        // each hypothesis: its read place, its evidence on the codes' grain, and (for a held lag) the lag
        let mut lags: Vec<(usize, i64, Option<usize>)> = Vec::new();
        for d in 1..i {
            let mut e = 0i64;
            let mut k = 1;
            while k + d <= i && classes[i - k] == classes[i - k - d] {
                e += codes[i - k];
                k += 1;
            }
            if k > 1 {
                lags.push((i - d, e, Some(d)));
            }
        }
        // [the lead, December 1 23:00 UTC; the formal thread's buildable of 21:41 UTC] **A lag that grows by two a place**: the mirror about a
        // centre `c = 2a`, a place `j` read against `c − j`; its evidence the code of the places that agree back from `i − 1` while their
        // partners stand before them, and its read the place `c − i`, at half the weight of a held lag (one bit: the rate's own choice
        // between the two). Why: a move serving every set of symbols commutes with every change of their chart, so it may choose only
        // the place and never map one symbol's row to another's (Schur); a copy is the fovea at a held lag, a reversal the fovea whose lag
        // grows by two, both located by coincidence, and the symbol rides through whole.
        let one_bit = 1i64 << READ_BITS;
        for c in (i..(2 * i).saturating_sub(2)).filter(|_| mirror) {
            let mut e = 0i64;
            let mut k = 1;
            while k <= i && c >= i - k && c - (i - k) < i - k && classes[i - k] == classes[c - (i - k)] {
                e += codes[i - k];
                k += 1;
            }
            if k > 1 && c - i < i {
                lags.push((c - i, e - one_bit, None));
            }
        }
        if lags.is_empty() {
            return (Vec::new(), 0);
        }
        // on the faces' grain (the codes' grain released), the weights relative to the largest
        let at_face = |e: i64| -> i128 { release(i128::from(e), READ_BITS - FACE_BITS) };
        let top = lags.iter().map(|&(_, e, _)| at_face(e)).max().unwrap_or(0).max(0);
        let weight = |x: i128| -> u128 { exponential.below_one(x - top) };
        let none = weight(0);
        let mut by: Vec<(usize, u128)> = Vec::new();
        for &(at, e, _) in &lags {
            let c = classes[at];
            let w = weight(at_face(e));
            match by.iter_mut().find(|(cc, _)| *cc == c) {
                Some(slot) => slot.1 += w,
                None => by.push((c, w)),
            }
        }
        let total = none + by.iter().map(|&(_, w)| w).sum::<u128>();
        let mut shares: Vec<(usize, i64)> = by.into_iter().map(|(c, w)| (c, ((w << FACE_BITS) / total) as i64)).filter(|&(_, s)| s > 0).collect();
        if let Some(a) = preview {
            let mut next: Vec<(usize, u128)> = Vec::new();
            // the source's next place: a held lag's `i − d + 1` (a lag past one); a mirror's runs the other way, `c − i − 1` (none past its start)
            for &(at, e, held) in &lags {
                let ahead = match held {
                    Some(d) if d >= 2 => i - d + 1,
                    Some(_) => continue,
                    None if at >= 1 => at - 1,
                    None => continue,
                };
                let c = classes[ahead];
                let w = weight(at_face(e));
                match next.iter_mut().find(|(cc, _)| *cc == c) {
                    Some(slot) => slot.1 += w,
                    None => next.push((c, w)),
                }
            }
            next.sort_unstable_by_key(|&(c, _)| c);
            shares.extend(next.into_iter().map(|(c, w)| (a + c, ((w << FACE_BITS) / total) as i64)).filter(|&(_, s)| s > 0));
        }
        (shares, top as i64)
    }

    /// The fovea's read at a place, `r = rel(Σ_c f(c) E(c), 16)` (`D`), from its shares and the encodings `enc` (`[A][D]` on
    /// `2^(−16)`, the rows her face reads each symbol with).
    pub fn read_of(&self, enc: &[i32], f: &[(usize, i64)]) -> Vec<i64> {
        let (dw, a) = (self.width, self.alphabet);
        (0..dw).map(|y| release(f.iter().filter(|&&(c, _)| c < a).map(|&(c, s)| i128::from(enc[c * dw + y]) * i128::from(s)).sum(), FACE_BITS) as i64).collect()
    }

    /// The parafovea's read, `r₂ = rel(Σ_c f₂(c) E(c), 16)` from the shares past the alphabet (the source's next places).
    pub fn preview_of(&self, enc: &[i32], f: &[(usize, i64)]) -> Vec<i64> {
        let (dw, a) = (self.width, self.alphabet);
        (0..dw).map(|y| release(f.iter().filter(|&&(c, _)| c >= a).map(|&(c, s)| i128::from(enc[(c - a) * dw + y]) * i128::from(s)).sum(), FACE_BITS) as i64).collect()
    }

    /// Whether the fovea reads the source's next place too (its map `[K | K₂]`, `2 D²` entries).
    pub fn previews(&self) -> bool {
        self.k.len() == 2 * self.width * self.width
    }

    /// The lift of a read, `y = rel(K r + K₂ r₂, 16)` (`D`; `K₂ r₂` only where the fovea previews), one release over both.
    pub fn lift(&self, r: &[i64], r2: &[i64]) -> Vec<i64> {
        let dw = self.width;
        let second = self.previews();
        (0..dw)
            .map(|x| {
                let mut sum: i128 = self.k[x * dw..(x + 1) * dw].iter().zip(r).map(|(&kv, &rv)| i128::from(kv) * i128::from(rv)).sum();
                if second {
                    sum += self.k[dw * dw + x * dw..dw * dw + (x + 1) * dw].iter().zip(r2).map(|(&kv, &rv)| i128::from(kv) * i128::from(rv)).sum::<i128>();
                }
                release(sum, FACE_BITS) as i64
            })
            .collect()
    }

    /// The fovea's term on the logits at a place: `rel(⟨E(a), y⟩, 16)` for every symbol `a`, `y` the lift of its read.
    pub fn logits(&self, enc: &[i32], f: &[(usize, i64)]) -> Vec<i64> {
        let dw = self.width;
        let y = self.lift(&self.read_of(enc, f), &self.preview_of(enc, f));
        (0..self.alphabet).map(|a| release(enc[a * dw..(a + 1) * dw].iter().zip(&y).map(|(&e, &v)| i128::from(e) * i128::from(v)).sum(), FACE_BITS) as i64).collect()
    }

    /// The map's covector at one place: `δy = rel(Σ_a δz(a) E(a), 16)`, then `δK[x][y] += rel(δy[x] r[y], 16)`.
    pub fn returned(&self, enc: &[i32], dz: &[i64], f: &[(usize, i64)], dk: &mut [i128]) {
        let dw = self.width;
        let r = self.read_of(enc, f);
        let r2 = self.preview_of(enc, f);
        let second = self.previews();
        let dy: Vec<i128> = (0..dw).map(|x| release(dz.iter().enumerate().map(|(a, &d)| i128::from(d) * i128::from(enc[a * dw + x])).sum(), FACE_BITS)).collect();
        for (x, &d) in dy.iter().enumerate() {
            if d == 0 {
                continue;
            }
            for (yy, &rv) in r.iter().enumerate() {
                dk[x * dw + yy] += release(d * i128::from(rv), FACE_BITS);
            }
            if second {
                for (yy, &rv) in r2.iter().enumerate() {
                    dk[dw * dw + x * dw + yy] += release(d * i128::from(rv), FACE_BITS);
                }
            }
        }
    }

    /// Read back from its text.
    pub fn read(alphabet: usize, width: usize, k: Vec<i32>, mirror: bool) -> Result<Self> {
        if k.len() != width * width && k.len() != 2 * width * width {
            return refuse("a fovea whose map is not the face width's square, or two of them");
        }
        Ok(Self { alphabet, width, k, mirror })
    }
}

#[cfg(test)]
mod tests {
    use super::FoveaRows;

    /// [definition; the lead, December 1] **A held lag and a lag that grows by two**: on a strand that copies, the fovea's shares stand on
    /// the copied symbol; on a strand that reverses about a mark, they stand on the mirrored symbol, which no held lag reads.
    #[test]
    fn the_fovea_reads_a_copy_by_a_held_lag_and_a_reversal_by_a_lag_that_grows_by_two() {
        let exponential = crate::field::Exponential::new(crate::field::FACE_BITS);
        let code = 3i64 << crate::field::READ_BITS;
        // a copy: 1 2 3 4 5 9 1 2 3 4 | 5
        let copy = [1usize, 2, 3, 4, 5, 9, 1, 2, 3, 4, 5];
        let codes = vec![code; copy.len()];
        let (shares, _) = FoveaRows::shares_and_evidence(&exponential, &copy, &codes, 10, None, true);
        let on = |s: &[(usize, i64)], c: usize| s.iter().filter(|&&(x, _)| x == c).map(|&(_, v)| v).sum::<i64>();
        assert!(on(&shares, 5) > (1 << crate::field::FACE_BITS) / 2, "a copy's next symbol holds the most of the fovea: {shares:?}");
        // a reversal about the mark 9: 1 2 3 4 5 9 5 4 3 | 2
        let rev = [1usize, 2, 3, 4, 5, 9, 5, 4, 3, 2];
        let codes = vec![code; rev.len()];
        let (shares, _) = FoveaRows::shares_and_evidence(&exponential, &rev, &codes, 9, None, true);
        assert!(on(&shares, 2) > (1 << crate::field::FACE_BITS) / 2, "a reversal's next symbol holds the most of the fovea: {shares:?}");
    }
}
