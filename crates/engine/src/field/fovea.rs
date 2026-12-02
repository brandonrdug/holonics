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
    /// [definition; the lead, December 2, the formal thread's answer on the first item (00:11 UTC)] **The prior relative to her act**: one
    /// log-weight a centre, `π_h` on `2^(−16)` bits, for the mirror centred `(h + 2)/2` places before the first place of her act (`c = 2a − h
    /// − 2`, `a` her act's first place, [`crate::field::Region::acts`]), added to that hypothesis's evidence at every place of the act from
    /// its first, where it stands in the partition with or without agreement. A declared part, written `prior H` after `mirror`, its line
    /// after the map's, founded at zero (the centre at the partition's share of a hypothesis with no agreement, one bit under a held lag's).
    /// Why: at her act's first place no lag and no mirror has agreement yet, the Bayes weighing of the seam's places is right, and nothing
    /// in the coincidences places the fovea on the item a reversal begins with; a place relative to her own act is hers to know (the onset
    /// of her action), and which centre her acts' moves turn about is located by deposition, a store a centre (the afternoon's record
    /// §6.10). The mirror's reading at +1,800 (GUESS_F19): a lowercase reversal's items 4 to 9 cost 0.19 to 1.06 bits a place and its
    /// items 1 to 3 still 3.40, and none of the 96 lowercase moves was written whole, each falling into code text at its first item.
    pub prior: Vec<i32>,
}

/// [the lead, December 2] One place's read by the fovea ([`FoveaRows::hypotheses`]): its shares, its top evidence, and each centre of the
/// prior relative to her act standing at the place, `(h, the class it reads, its share on 2^(−16))`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct FoveaRead {
    pub shares: Vec<(usize, i64)>,
    pub top: i64,
    pub priors: Vec<(usize, usize, i64)>,
}

/// A hypothesis's kind: a held lag (with its lag), a mirror, or a centre of the prior relative to her act.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    Held(usize),
    Mirror,
    Prior(usize),
}

impl FoveaRows {
    /// Founded at zero: every face is the field's before it, bit for bit.
    pub fn founded(alphabet: usize, width: usize) -> Self {
        Self { alphabet, width, k: vec![0; width * width], mirror: false, prior: Vec::new() }
    }

    /// The prior relative to her act laid at zero, `count` centres ([`FoveaRows::prior`]). Refused without the mirror (the prior's
    /// hypotheses are mirrors) or where it holds one already.
    pub fn with_prior(&self, count: usize) -> Result<Self> {
        if !self.mirror || !self.prior.is_empty() || count == 0 {
            return refuse("a prior relative to her act on a fovea with no mirror, one that holds a prior, or of no centre");
        }
        let mut out = self.clone();
        out.prior = vec![0; count];
        Ok(out)
    }

    /// The fovea's entries in the material: its map's, then its prior's.
    pub fn len(&self) -> usize {
        self.k.len() + self.prior.len()
    }

    /// Whether it holds no entry (never, for a founded fovea).
    pub fn is_empty(&self) -> bool {
        self.len() == 0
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

    /// The text: `fovea A D[ mirror][ prior H]`, then the map's line and the prior's.
    pub fn to_text(&self) -> String {
        let prior = if self.prior.is_empty() { String::new() } else { format!(" prior {}", self.prior.len()) };
        let line = |v: &[i32]| v.iter().map(i32::to_string).collect::<Vec<_>>().join(" ");
        let after = if self.prior.is_empty() { String::new() } else { format!("{}\n", line(&self.prior)) };
        format!("fovea {} {}{}{}\n{}\n{}", self.alphabet, self.width, if self.mirror { " mirror" } else { "" }, prior, line(&self.k), after)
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
        let read = Self::hypotheses(exponential, classes, codes, i, preview, mirror, None, &[]);
        (read.shares, read.top)
    }

    /// [`FoveaRows::shares_and_evidence`] with the prior relative to her act ([`FoveaRows::prior`]): `act` the first place of the act the
    /// place stands in (none where the region names none, or before it), `prior` the centres' log-weights. Each centre `c = 2a − h − 2`
    /// standing at the place (`c ≥ i`) is a mirror hypothesis whatever its agreement, its evidence the agreement's less one bit plus `π_h`,
    /// and the plain mirror's loop leaves it to the prior.
    #[allow(clippy::too_many_arguments)]
    pub fn hypotheses(exponential: &crate::field::Exponential, classes: &[usize], codes: &[i64], i: usize, preview: Option<usize>, mirror: bool, act: Option<usize>, prior: &[i32]) -> FoveaRead {
        // each hypothesis: its read place, its evidence on the codes' grain, and (for a held lag) the lag
        let mut lags: Vec<(usize, i64, Kind)> = Vec::new();
        for d in 1..i {
            let mut e = 0i64;
            let mut k = 1;
            while k + d <= i && classes[i - k] == classes[i - k - d] {
                e += codes[i - k];
                k += 1;
            }
            if k > 1 {
                lags.push((i - d, e, Kind::Held(d)));
            }
        }
        // [the lead, December 1 23:00 UTC; the formal thread's buildable of 21:41 UTC] **A lag that grows by two a place**: the mirror about a
        // centre `c = 2a`, a place `j` read against `c − j`; its evidence the code of the places that agree back from `i − 1` while their
        // partners stand before them, and its read the place `c − i`, at half the weight of a held lag (one bit: the rate's own choice
        // between the two). Why: a move serving every set of symbols commutes with every change of their chart, so it may choose only
        // the place and never map one symbol's row to another's (Schur); a copy is the fovea at a held lag, a reversal the fovea whose lag
        // grows by two, both located by coincidence, and the symbol rides through whole.
        let one_bit = 1i64 << READ_BITS;
        // the agreement about a centre `c` back from `i − 1`, while each place's partner stands before it
        let agree = |c: usize| -> (i64, bool) {
            let mut e = 0i64;
            let mut k = 1;
            while k <= i && c >= i - k && c - (i - k) < i - k && classes[i - k] == classes[c - (i - k)] {
                e += codes[i - k];
                k += 1;
            }
            (e, k > 1)
        };
        // [the lead, December 2] the centre of the prior a centre `c` is, where the place stands in an act and the field holds a prior
        let of_prior = |c: usize| -> Option<usize> { act.filter(|&a| mirror && i >= a && c + 2 <= 2 * a).map(|a| 2 * a - c - 2).filter(|&h| h < prior.len()) };
        for c in (i..(2 * i).saturating_sub(2)).filter(|_| mirror) {
            if of_prior(c).is_some() {
                continue;
            }
            let (e, met) = agree(c);
            if met && c - i < i {
                lags.push((c - i, e - one_bit, Kind::Mirror));
            }
        }
        if let Some(a) = act.filter(|&a| mirror && i >= a) {
            for (h, &p) in prior.iter().enumerate() {
                let Some(c) = (2 * a).checked_sub(h + 2).filter(|&c| c >= i) else { continue };
                let (e, _) = agree(c);
                lags.push((c - i, e - one_bit + (i64::from(p) << (READ_BITS - FACE_BITS)), Kind::Prior(h)));
            }
        }
        if lags.is_empty() {
            return FoveaRead::default();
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
                    Kind::Held(d) if d >= 2 => i - d + 1,
                    Kind::Held(_) => continue,
                    Kind::Mirror | Kind::Prior(_) if at >= 1 => at - 1,
                    Kind::Mirror | Kind::Prior(_) => continue,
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
        let priors = lags.iter().filter_map(|&(at, e, kind)| if let Kind::Prior(h) = kind { Some((h, classes[at], ((weight(at_face(e)) << FACE_BITS) / total) as i64)) } else { None }).collect();
        FoveaRead { shares, top: top as i64, priors }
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

    /// [definition; the lead, December 2] **The prior's covector at one place** under the fovea's budget: `shares` the fovea's at the place
    /// (`(class, share on 2^(−16))`, those past the alphabet the parafovea's and unread here), `dpi` the budget's covector of each read
    /// class's share (`δπ[u]`, bits of code a unit of share on `2^(−40)`, [`crate::field::Constitution::heard_second`]'s), and `priors`
    /// the centres standing at the place (`(h, the class it reads, its share w_h/T on 2^(−16))`). A centre's log-weight in bits moves each
    /// class's share by `ln 2 (w_h/T)([u_h = u] − f(u))`, so its covector is `ln 2 (w_h/T)(δπ[u_h] − Σ_u f(u) δπ[u])`, on the covector's
    /// `2^(−24)` bits a bit: `S = Σ_u f(u) δπ[u]` on `2^(−56)`, `D = δπ[u_h] 2^16 − S`, `rel(ln 2 · rel((w_h/T) D, 48), LN2)`. The read's
    /// path through the map `K` and the gate's through the top evidence are held (the budget's shares are where the prior meets her face).
    /// Refused past its carrier.
    pub fn prior_returned(shares: &[(usize, i64)], alphabet: usize, dpi: &[(usize, i128)], priors: &[(usize, usize, i64)], count: usize) -> Result<Vec<i128>> {
        let mut out = vec![0i128; count];
        if priors.is_empty() {
            return Ok(out);
        }
        let of = |u: usize| dpi.iter().find(|&&(c, _)| c == u).map_or(0, |&(_, d)| d);
        let carrier = |x: Option<i128>| x.ok_or(crate::field::TowerError::Refused("the fovea's prior's covector past its 128-bit carrier"));
        let mut sum = 0i128;
        for &(c, f) in shares.iter().filter(|&&(c, _)| c < alphabet) {
            sum = carrier(i128::from(f).checked_mul(of(c)).and_then(|v| sum.checked_add(v)))?;
        }
        let ln2 = crate::field::ln2_face();
        for &(h, u, w) in priors {
            let diff = carrier((of(u)).checked_mul(1 << FACE_BITS).and_then(|v| v.checked_sub(sum)))?;
            let term = release(carrier(i128::from(w).checked_mul(diff))?, 3 * FACE_BITS);
            let Some(slot) = out.get_mut(h) else { return refuse("a centre of the prior past its count") };
            *slot += release(carrier(ln2.checked_mul(term))?, crate::field::LN2_BITS);
        }
        Ok(out)
    }

    /// Read back from its text.
    pub fn read(alphabet: usize, width: usize, k: Vec<i32>, mirror: bool, prior: Vec<i32>) -> Result<Self> {
        if k.len() != width * width && k.len() != 2 * width * width {
            return refuse("a fovea whose map is not the face width's square, or two of them");
        }
        if !prior.is_empty() && !mirror {
            return refuse("a fovea's prior relative to her act without its mirror");
        }
        Ok(Self { alphabet, width, k, mirror, prior })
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
