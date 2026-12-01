//! [definition; the lead, December 1, Brandon's message of 05:43 UTC (foveating mechanisms) and the formal thread's record of that
//! morning §4.3] **The fovea: resolution moved to where the news is.** Beside the contact's fixed foveation at the present (its near field
//! whole, its far sources by the octave of their distance), a second read laid at the place of most coincidence evidence: at an open
//! place `i`, each lag `d` gathers the code her own face gave the places that agree back from `i − 1` (`u_(i−k) = u_(i−k−d)` for
//! `k = 1 … R_d`, a disagreement ending it: the fovea's release, its stop), `E_d = Σ_(k ≤ R_d) code_(i−k)`, and takes its weight `2^(E_d)`
//! in the partition with the hypothesis of no source (weight one). The fovea reads what stands one lag back from the place, `u_(i−d)`,
//! as it advances one place per place written; its read at a place is the shares `f_i(c) = Σ_(d: u_(i−d) = c) w_d / Σ w`, on `2^(−16)`.
//! What the read does to her face is learned: `z(a) += rel(Σ_c M_(a c) f_i(c), 16)`, `M` (`[A][A]` on `2^(−16)`) material, founded at
//! zero; its return `δM_(a c) += rel(δz(a) f_i(c), 16)`. Its placement is her own coincidences weighed by her own codes, and its value
//! map is located by deposition, so it serves a copy, a reversal's mirror and a line's earlier word alike, and no copy is authored.
//!
//! Why: on December 1 a premise read (`read-fovea`, the line at 3,000 sections) put 0.84 of a fovea's mass on a long copy's reference
//! symbol where her face put 0.44 to 0.48 on it, and the long copies are where her line loses most as it trains on.

use crate::field::{refuse, release, Result, FACE_BITS, READ_BITS};

/// The fovea's value map, `M` `[A][A]` on `2^(−16)`: row `a` the logit a symbol takes, column `c` the symbol the fovea reads.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FoveaRows {
    pub alphabet: usize,
    pub m: Vec<i32>,
}

impl FoveaRows {
    /// Founded at zero: every face is the field's before it, bit for bit.
    pub fn founded(alphabet: usize) -> Self {
        Self { alphabet, m: vec![0; alphabet * alphabet] }
    }

    /// The text: `fovea A`, then the map's line.
    pub fn to_text(&self) -> String {
        format!("fovea {}\n{}\n", self.alphabet, self.m.iter().map(i32::to_string).collect::<Vec<_>>().join(" "))
    }

    /// The fovea's shares at place `i` from the places' classes and the code her face gave each place's symbol (on `2^(−20)` bits,
    /// `codes[t]` at place `t`): `(class, share on 2^(−16))`, each class once, the classes in order of first meeting.
    pub fn shares(exponential: &crate::field::Exponential, classes: &[usize], codes: &[i64], i: usize) -> Vec<(usize, i64)> {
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
            return Vec::new();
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
        by.into_iter()
            .map(|(c, w)| (c, ((w << FACE_BITS) / total) as i64))
            .filter(|&(_, s)| s > 0)
            .collect()
    }

    /// The fovea's term on the logits: `rel(Σ_c M_(a c) f(c), 16)` for every symbol `a`.
    pub fn logits(&self, f: &[(usize, i64)]) -> Vec<i64> {
        let a = self.alphabet;
        (0..a).map(|x| release(f.iter().map(|&(c, s)| i128::from(self.m[x * a + c]) * i128::from(s)).sum(), FACE_BITS) as i64).collect()
    }

    /// The map's covector at one place: `δM_(a c) += rel(δz(a) f(c), 16)`.
    pub fn returned(&self, dz: &[i64], f: &[(usize, i64)], dm: &mut [i128]) {
        let a = self.alphabet;
        for (x, &d) in dz.iter().enumerate() {
            for &(c, s) in f {
                dm[x * a + c] += release(i128::from(d) * i128::from(s), FACE_BITS);
            }
        }
    }

    /// Read back from its text.
    pub fn read(alphabet: usize, m: Vec<i32>) -> Result<Self> {
        if m.len() != alphabet * alphabet {
            return refuse("a fovea whose map is not the alphabet's square");
        }
        Ok(Self { alphabet, m })
    }
}
