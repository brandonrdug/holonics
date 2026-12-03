//! **A receiver's face and its code.**
//!
//! `z_t(a) = ⟨E(a), R r̂(x^K_t) + b_R⟩ + c_a`, `p̂_t(a) = 2^(z_a)/Σ_b 2^(z_b)` at the open sites; the loud face's sharpness
//! `β = 2^16 + release(Σ_ℓ κ_ℓ λ_ℓ, 16) + b` where declared; a place's code `−log₂ p̂_t(u_t)` on `2^(−20)`
//!
//! Kind: gate, an open site. Kernels: `field_face*`, `field_tied_face*`, `field_loud_beta`, `field_gather_rows32` (`hnn/resident.rs`).
//! Lean: `HNN/TargetFace`, `HNN/BornFace`.
//! Atlas: `radix.log-chart-carry`, `tower.face-loud-sharpness`, `tower.field-one-end-room`, `tower.field-write-by-the-training-clock`.
//! Records: `2026-11-01_THE_PROBLEM_IS_ONE_FIELD…`, `2026-11-15_THE_FACE_READS…`. The derivations' history is in the records; the items below keep
//! their reasons.

#[allow(unused_imports)]
use crate::field::*;
use num_bigint::BigUint;
#[allow(unused_imports)]
use rayon::prelude::*;

impl Constitution {

    /// [definition; agent-inferred, November 1] **A score's term** (§14.11): `2^z` for `z` on
    /// `2^(−16)` bits, as its whole bits `a = ⌊z⌋` and its fraction's face `2^(f − 1)` on `2^(−62)`
    /// (in `[2^61, 2^62)`), so a term is `face · 2^(a − 61)` and keeps its own exponent.
    pub fn face(&self, z: i64) -> (i64, u128) {
        (z >> FACE_BITS, self.exponential.below_one((z & ((1 << FACE_BITS) - 1)) as i128 - (1i128 << FACE_BITS)))
    }

    /// [§16.44] The face a site's state `x_t` reads through the readout (the chart, the lift `R r̂ + b_R`, the encoding), at
    /// temperature one: what a blank's clock reads its expected duration from.
    pub(crate) fn face_of(&self, x: &[i64], reaches: &Reaches) -> Result<BlankRead> {
        self.face_of_heard(x, reaches, Heard::Nothing, None, None)
    }

    /// [definition; the run-time thread and the lead, November 30] **The heard rows' gate at a place** ([`crate::field::heard`]): `g =
    /// release(Σ_i a_i r̂_i, 24) + b` on `2^(−16)`, `r̂` the lift's own read of the place's state, `a` on the material's grain and `b` on
    /// the faces'; zero on a field that holds no heard rows.
    pub(crate) fn heard_gate(&self, read: &[i32]) -> Result<i64> {
        let Some(h) = &self.heard else { return Ok(0) };
        let dw = self.declaration.width;
        let sum: i128 = h.gate[..dw].iter().zip(read).map(|(&a, &r)| i128::from(a) * i128::from(r)).sum();
        fit64(release(sum, MATERIAL_BITS) + i128::from(h.gate[dw]))
    }

    /// [definition; the lead, November 30, #1314] **The chart's term on her logits** ([`crate::field::chart`]): `z(a) += rel(Σ_j χ_j(a) s_j,
    /// 16)` from the bank's charges at the place; nothing where the field holds no chart or no charges are given.
    pub(crate) fn chart_join(&self, z: &mut [i64], charges: Option<&[i64]>) -> Result<()> {
        if let (Some(c), Some(q)) = (self.chart.as_ref(), charges) {
            let s = c.read(q)?;
            for (zi, li) in z.iter_mut().zip(c.logits(&s, self.declaration.alphabet)) {
                *zi = fit64(i128::from(*zi) + i128::from(li))?;
            }
        }
        Ok(())
    }

    /// [definition; the lead, December 1] **The fovea's term on her logits** ([`crate::field::fovea`]): `z(a) += rel(⟨E(a), K r⟩, 16)`
    /// from the fovea's shares at the place, through the read symbols' words; nothing where the field holds no fovea or no shares are given.
    pub(crate) fn fovea_join(&self, z: &mut [i64], fovea: Option<&[(usize, i64)]>) -> Result<()> {
        if let (Some(f), Some(shares)) = (self.fovea.as_ref(), fovea) {
            let enc = &self.theta[self.layout.enc..self.layout.enc + self.declaration.alphabet * self.declaration.width];
            for (zi, li) in z.iter_mut().zip(f.logits(enc, shares)) {
                *zi = fit64(i128::from(*zi) + i128::from(li))?;
            }
        }
        Ok(())
    }

    /// [definition; the run-time thread and the lead, November 30] [`Constitution::face_of`] at a strand's open place whose row at the
    /// heard tick and head carried `heard` ([`Heard`]; nothing at every other face). Under [`Heard::Rows`] the lift takes the heard rows
    /// under the place's gate, `y_i += release(g v_i, 16)` ([`Constitution::heard_gate`]), before the encoding reads it. Why the lift: the
    /// tied face pairs the lift with every symbol's own row, so a heard symbol's row arrives as itself whatever the moves were shown on
    /// (off the operands it was shown a transport is its founding, `lean/HolonicsResearch/HNN/MoveSpan.lean`). Under [`Heard::Shares`] the
    /// face she forms is joined with the row's shares by symbol under one budget ([`Constitution::heard_joined`]) and her own is kept
    /// beside it for the return. At a gate of zero every bit is [`Constitution::face_of`]'s under either.
    /// [the lead, November 30, #1314] Where the field holds a chart ([`crate::field::chart`]) and `charges` are the bank's charges at the
    /// place (its last tick's), the chart's term joins her logits before her face is formed.
    pub(crate) fn face_of_heard(&self, x: &[i64], reaches: &Reaches, heard: Heard<'_>, charges: Option<&[i64]>, fovea: Option<&[(usize, i64)]>) -> Result<BlankRead> {
        let (d, l) = (&self.declaration, &self.layout);
        let dw = d.width;
        let (mut r, mut s) = (Vec::with_capacity(dw), Vec::with_capacity(d.lanes));
        lane_chart(x, d.lanes, &mut r, &mut s)?;
        let mut y = vec![0i64; dw];
        affine(&self.theta[l.read..l.read + dw * dw], reaches.read, dw, &r, Some(&self.theta[l.lift_bias..l.lift_bias + dw]), MATERIAL_BITS, MATERIAL_BITS, &mut y)?;
        if let (Heard::Rows(v), true) = (heard, self.heard.is_some()) {
            let gate = i128::from(self.heard_gate(&r)?);
            for (slot, &vi) in y.iter_mut().zip(v) {
                *slot = fit64(i128::from(*slot) + release(gate * i128::from(vi), FACE_BITS))?;
            }
        }
        let mut z = vec![0i64; d.alphabet];
        self.tied(&y, &mut z)?;
        self.chart_join(&mut z, charges)?;
        self.fovea_join(&mut z, fovea)?;
        let hers = self.tempered(&z, 1);
        let joined = match heard {
            Heard::Shares(shares, _, rho) if self.heard.is_some() && self.votes() => Self::voted_terms(&hers, shares, rho).map(|m| m.face),
            Heard::Shares(shares, _, rho) if self.heard.is_some() && self.switches() => self.switched_terms(&hers, shares, rho).map(|m| m.face),
            Heard::Shares(shares, _, _) if self.heard.is_some() && self.meets() => self.meet_terms(&hers, shares).map(|m| m.face),
            Heard::Shares(shares, evidence, _) if self.heard.is_some() => self.heard_joined(&hers, &self.heard_mix_with(&r, shares, evidence)?)?,
            _ => None,
        };
        Ok(match joined {
            Some(face) => BlankRead { read: r, scale: s, lift: y, face, own: Some(hers) },
            None => BlankRead { read: r, scale: s, lift: y, face: hers, own: None },
        })
    }

    /// [definition; the run-time thread, November 30] **The second face's terms at one open place** ([`crate::field::heard`]'s second
    /// law), from the lift's own read of the place's state and its row's shares by symbol ([`Constitution::heard_shares`]): the heard
    /// face's share of the budget, `g`, the second mass of the two-receiver face `tempered([0, ℓ], 1)` over its total with `ℓ` the
    /// budget's logit as the place reads it ([`Constitution::heard_gate`]), held a grain under one; each heard symbol's share at the covector's grain, `s[u] =
    /// release(π[u], SHARE_BITS − COVECTOR_BITS)`, and their sum `σ`; and her face's share of the budget, `w = max(2^40 − g σ, 0)` on
    /// `2^(−40)`. Why a face of two receivers: a budget's operand is then a logit and its covector a difference of two shares, within
    /// one at every gate; held as a clamped share the gate's covector had no bound at either end ([`crate::field::heard`]). Why the gate stops a grain under one: with her face out of the budget a place the head does not point at has no mass
    /// on its symbol and its code has no bound; with one grain kept no place codes more than sixteen bits over hers. Why `w` takes `σ`:
    /// what the head holds on far crowds names no symbol, so that part of the budget stays hers and the joined masses sum to her total.
    #[cfg(test)]
    pub(crate) fn heard_mix(&self, read: &[i32], shares: &[(usize, u128)]) -> Result<HeardMix> {
        self.heard_mix_with(read, shares, 0)
    }

    /// [`Constitution::heard_mix`] with the fovea's own evidence at the place, which the fovea's budget's gate reads through its weight
    /// `κ` ([`crate::field::heard::HeardJoin::Fovea`]): `ℓ += rel(κ E, 16)`.
    pub(crate) fn heard_mix_with(&self, read: &[i32], shares: &[(usize, u128)], evidence: i64) -> Result<HeardMix> {
        let one = 1i128 << FACE_BITS;
        let mut raw = self.heard_gate(read)?;
        if let Some(h) = self.heard.as_ref().filter(|h| h.join == crate::field::heard::HeardJoin::Fovea) {
            let dw = self.declaration.width;
            raw = fit64(i128::from(raw) + release(i128::from(h.gate[dw + 1]) * i128::from(evidence), FACE_BITS))?;
        }
        // The budget's own face: two receivers, hers at a logit of zero and the heard face at the place's read, under the field's
        // exponential. Held a grain under one, so her face keeps a share of every place.
        let budget = self.tempered(&[0, raw], 1);
        let gate = div_nearest((budget.masses[1] as i128) << FACE_BITS, budget.total as i128).min(one - 1);
        let shares: Vec<(usize, i128)> = shares.iter().map(|&(u, p)| i128::try_from(p).map(|p| (u, release(p, SHARE_BITS - COVECTOR_BITS))).map_err(|_| TowerError::Refused(HEARD_CARRIER))).collect::<Result<_>>()?;
        let held: i128 = shares.iter().map(|&(_, sh)| sh).sum();
        let hers = ((one << COVECTOR_BITS) - gate * held).max(0);
        Ok(HeardMix { gate, shares, held, hers })
    }

    /// Whether her face and the fovea's join as switched evidence ([`crate::field::fovea::FoveaRows::switch`]).
    pub(crate) fn switches(&self) -> bool {
        self.walkers.is_none() && self.fovea.as_ref().is_some_and(|f| !f.switch.is_empty()) && self.heard.as_ref().is_some_and(|h| h.join == crate::field::heard::HeardJoin::Fovea)
    }

    /// [the formal thread, December 3] Whether her face votes among the walkers ([`Constitution::walkers`], [`Constitution::voted_terms`]):
    /// the walk's shares and mass join her face in place of the fovea's switch, budget or meet.
    pub(crate) fn votes(&self) -> bool {
        self.walkers.is_some() && self.heard.as_ref().is_some_and(|h| h.join == crate::field::heard::HeardJoin::Fovea)
    }

    /// [definition; the lead, December 2] **The switched series** at one place ([`crate::field::fovea::FoveaRows::switch`]): her face `p`
    /// and the fovea's `f′ = (1 − ρ) u + ρ f` (`f` its shares on `2^(−16)` with the no-source share spread over the alphabet, its numerators
    /// `(2^16 − ρ) 2^16 + ρ (s_u A + N)` over `2^32 A`), joined as evidence added: `log₂ m = −(c_p(u) + c_f′(u))` (codes on `2^(−20)` bits,
    /// released to the faces' grain), normalized under the field's exponential. Returns the joined face and the fovea's own numerators;
    /// `None` where the shares hold no symbol (her face stands).
    pub(crate) fn switched_terms(&self, hers: &TowerFace, shares: &[(usize, u128)], rho: i64) -> Option<Meet> {
        let a = hers.masses.len();
        let one = 1u128 << FACE_BITS;
        let mut s = vec![0u128; a];
        let mut held = 0u128;
        for &(u, v) in shares.iter().filter(|&&(u, _)| u < a) {
            let v16 = v >> (SHARE_BITS - FACE_BITS);
            s[u] += v16;
            held += v16;
        }
        if held == 0 {
            return None;
        }
        let rest = one.saturating_sub(held);
        let fnum: Vec<u128> = s.iter().map(|&v| v * a as u128 + rest).collect();
        let r = rho.clamp(0, one as i64) as u128;
        let total = one * one * a as u128;
        let z: Vec<i64> = (0..a)
            .map(|u| {
                let fp = ((one - r) * one + r * fnum[u]).max(1);
                release(-(i128::from(face_code(hers.masses[u], hers.total)) + i128::from(face_code(fp, total))), READ_BITS - FACE_BITS) as i64
            })
            .collect();
        Some(Meet { face: self.tempered(&z, 1), alpha: 1 << FACE_BITS, beta: i128::from(rho), fnum })
    }

    /// [definition; the lead, December 2, the formal thread's G18] **A written place's evidence for the fovea** ([`crate::field::fovea::FoveaRows::running`]):
    /// `log₂ m_s(x)/p(x) = log₂ f(x) − log₂ Σ_u p(u) f(u)` on `2^(−20)` bits, `p` her own face, `f` the fovea's own face (its shares on
    /// `2^(−16)` with the no-source share spread over the alphabet, numerators `s_u A + N` over `2^16 A`), `x` the written symbol: the
    /// mean numerator `Σ_u p(u) fnum(u)` (one nearest quotient of the masses' sum by her total) and `fnum(x)` (a grain where it is none)
    /// each coded over `2^16 A`. Zero where the shares hold no symbol (her face stands there).
    pub(crate) fn switch_evidence(&self, hers: &TowerFace, shares: &[(usize, u128)], x: usize) -> i64 {
        let a = hers.masses.len();
        let one = 1u128 << FACE_BITS;
        let mut s = vec![0u128; a];
        let mut held = 0u128;
        for &(u, v) in shares.iter().filter(|&&(u, _)| u < a) {
            let v16 = v >> (SHARE_BITS - FACE_BITS);
            s[u] += v16;
            held += v16;
        }
        if held == 0 || x >= a {
            return 0;
        }
        let rest = one.saturating_sub(held);
        let fnum = |u: usize| s[u] * a as u128 + rest;
        let sum: u128 = (0..a).map(|u| hers.masses[u] * fnum(u)).sum();
        let mean = div_nearest(sum as i128, hers.total as i128) as u128;
        let den = one * a as u128;
        face_code(mean.max(1), den) - face_code(fnum(x).max(1), den)
    }

    /// The switch's `ρ` on `2^(−16)` at a place from its log-odds in bits (`ρ = 2^ℓ/(1 + 2^ℓ)`, the two-receiver face's second share).
    pub(crate) fn switch_rho(&self, logit: i64) -> i64 {
        let face = self.tempered(&[0, logit], 1);
        div_nearest((face.masses[1] as i128) << FACE_BITS, face.total as i128) as i64
    }

    /// [definition; the formal thread, December 3, the record of that day §8; Lean `HolonicsResearch.HNN.WalkerJoin`] **The voted join**
    /// at one place ([`crate::field::walkers`]): her face `p` votes among what the walkers offer before they are mixed in, `q(u) = p(u)
    /// ((1 − ρ) + ρ f(u)/⟨p, f⟩)`, `f` the walkers' own face (their shares on `2^(−16)` with what they leave unnamed spread over the
    /// alphabet, numerators `s_u A + N` over `2^16 A`, as [`Constitution::switched_terms`] reads the fovea's) and `ρ` their mass on
    /// `2^(−16)`. It is formed as the plain mixture of her face with the meet `m = p f/⟨p, f⟩` (`voted_eq_mixture_meet`): her shares
    /// and the meet's each one floor quotient on `2^(−62)` (the meet's operands rebased to a divisor of 66 bits), a joined mass
    /// `rel((2^16 − ρ) p(u) + ρ m(u), 16)` (a grain where it is none), the face's total their sum. So a reader that says nothing
    /// leaves her face within a grain a symbol (`voted_silent`), a lone walker joins as in the plain mixture bit for bit
    /// (`voted_lone`), and no mass stands under `rel((2^16 − ρ) p(u), 16)` (`voted_floor`): an astray reader costs its mass and no
    /// more. `None` where the shares hold no symbol or her face gives what they offer nothing (her face stands).
    pub(crate) fn voted_terms(hers: &TowerFace, shares: &[(usize, u128)], rho: i64) -> Option<Vote> {
        let a = hers.masses.len();
        let one = 1u128 << FACE_BITS;
        let mut s = vec![0u128; a];
        let mut held = 0u128;
        for &(u, v) in shares.iter().filter(|&&(u, _)| u < a) {
            let v16 = v >> (SHARE_BITS - FACE_BITS);
            s[u] += v16;
            held += v16;
        }
        if held == 0 || hers.total == 0 {
            return None;
        }
        let rest = one.saturating_sub(held);
        let fnum: Vec<u128> = s.iter().map(|&v| v * a as u128 + rest).collect();
        let terms: Vec<u128> = hers.masses.iter().zip(&fnum).map(|(&m, &f)| m * f).collect();
        let pairing: u128 = terms.iter().sum();
        if pairing == 0 {
            return None;
        }
        // one quotient a symbol on 2^(−62): the pairing rebased to 66 bits, so a term over it stands within its 128-bit carrier
        let rebase = (u128::BITS - pairing.leading_zeros()).saturating_sub(u128::BITS - UNIT_BITS);
        let meet: Vec<u128> = terms.iter().map(|&n| ((n >> rebase) << UNIT_BITS) / (pairing >> rebase)).collect();
        let own: Vec<u128> = hers.masses.iter().map(|&m| (m << UNIT_BITS) / hers.total).collect();
        let r = rho.clamp(0, one as i64) as u128;
        let masses: Vec<u128> = own.iter().zip(&meet).map(|(&p, &m)| (release(((one - r) * p + r * m) as i128, FACE_BITS) as u128).max(1)).collect();
        let total = masses.iter().sum();
        Some(Vote { face: TowerFace { masses, total }, hers: own, meet, fnum, rho: r as i128 })
    }

    /// Whether her face and the fovea's meet by their precisions in place of the budget ([`crate::field::fovea::FoveaRows::meet`]).
    pub(crate) fn meets(&self) -> bool {
        self.walkers.is_none() && self.fovea.as_ref().is_some_and(|f| f.meet) && self.heard.as_ref().is_some_and(|h| h.join == crate::field::heard::HeardJoin::Fovea)
    }

    /// [definition; the lead, December 2, the formal thread's closure law of December 1 20:57 UTC] **The two receivers' meet**: her face
    /// `p` and the fovea's own face `f` (its shares `s` on `2^(−16)` with the no-source share `N = 2^16 − Σ s` spread over the alphabet,
    /// `f(u) = (s_u A + N)/(2^16 A)`) pooled in the logarithm, each weighed by its precision, the inverse of its entropy: `log₂ m(u) =
    /// (H_f log₂ p(u) + H_p log₂ f(u))/(H_p + H_f)`, normalized under the field's exponential. The codes and entropies on `2^(−20)` bits
    /// (`face_code`), the pooled logits released to the faces' `2^(−16)`. Returns the meet's face, her weight `α = H_f/(H_p + H_f)` and
    /// the fovea's `β = H_p/(H_p + H_f)` on `2^(−16)`, and `f`'s numerators; `None` where the shares hold no symbol (her face stands).
    /// Why: read on FWA's state (`read-routes`), the fovea holds 0.997 of a lowercase reversal's fourth to sixth items and 0.54 of its
    /// first three while the learned gate passes 0.52 and 0.09 of it; with the meet and no training the reversals' reference code fell
    /// from 12.3 to 4.7 bits a row and the long copies' from 34.7 to 15.0, the code panel level. A precision is each receiver's own
    /// state at the place, so nothing is learned to trust one or the other: a sure face is heard, an unsure one yields.
    pub(crate) fn meet_terms(&self, hers: &TowerFace, shares: &[(usize, u128)]) -> Option<Meet> {
        let a = hers.masses.len();
        let one = 1u128 << FACE_BITS;
        let mut s = vec![0u128; a];
        let mut held = 0u128;
        for &(u, v) in shares.iter().filter(|&&(u, _)| u < a) {
            let v16 = v >> (SHARE_BITS - FACE_BITS);
            s[u] += v16;
            held += v16;
        }
        if held == 0 {
            return None;
        }
        let rest = one.saturating_sub(held);
        let fnum: Vec<u128> = s.iter().map(|&v| v * a as u128 + rest).collect();
        let ftot = one * a as u128;
        let cp: Vec<i64> = hers.masses.iter().map(|&m| face_code(m, hers.total)).collect();
        let cf: Vec<i64> = fnum.iter().map(|&m| face_code(m, ftot)).collect();
        let hp: i128 = hers.masses.iter().zip(&cp).map(|(&m, &c)| m as i128 * i128::from(c)).sum::<i128>() / hers.total as i128;
        let hf: i128 = fnum.iter().zip(&cf).map(|(&m, &c)| m as i128 * i128::from(c)).sum::<i128>() / ftot as i128;
        let both = hp + hf;
        let z: Vec<i64> = (0..a)
            .map(|u| {
                let pooled = if both == 0 { -i128::from(cp[u]) } else { div_nearest(-(hf * i128::from(cp[u]) + hp * i128::from(cf[u])), both) };
                release(pooled, READ_BITS - FACE_BITS) as i64
            })
            .collect();
        let (alpha, beta) = if both == 0 { (one as i128, 0) } else { (div_nearest(hf << FACE_BITS, both), div_nearest(hp << FACE_BITS, both)) };
        Some(Meet { face: self.tempered(&z, 1), alpha, beta, fnum })
    }

    /// [definition; the run-time thread, November 30] **Her face joined with the heard shares under one budget** ([`crate::field::heard`]'s
    /// second law): `J(a) = release(w m(a) + g s[a] T, CONTACT_BITS + ⌈log₂ A⌉)`, `m` her masses and `T` their total, the joined face's
    /// total the sum of its masses. `None` where the gate is held at zero or the row holds no symbol: the face is hers as it stands, bit
    /// for bit. The release takes the alphabet's places beside the budget's forty because her total stands up to `A` times a mass's top
    /// (`2^62`) and the heard term can put all of it on one symbol; with them every joined mass stands within `2^62`, as hers do, so a
    /// reader's carrier ([`face_code`], the card's 64-bit masses) is the same for both. Refused past its 128-bit carrier.
    pub(crate) fn heard_joined(&self, hers: &TowerFace, mix: &HeardMix) -> Result<Option<TowerFace>> {
        if mix.gate == 0 || mix.held == 0 {
            return Ok(None);
        }
        let carrier = |x: Option<i128>| x.ok_or(TowerError::Refused(HEARD_CARRIER));
        let total = i128::try_from(hers.total).map_err(|_| TowerError::Refused(HEARD_CARRIER))?;
        let mut sums: Vec<i128> = hers.masses.iter().map(|&m| carrier(i128::try_from(m).ok().and_then(|m| mix.hers.checked_mul(m)))).collect::<Result<_>>()?;
        for &(u, share) in &mix.shares {
            let Some(slot) = sums.get_mut(u) else { return refuse("a heard symbol outside the face's alphabet") };
            *slot = carrier((mix.gate * share).checked_mul(total).and_then(|v| slot.checked_add(v)))?;
        }
        let room = usize::BITS - hers.masses.len().saturating_sub(1).leading_zeros();
        let masses: Vec<u128> = sums.into_iter().map(|v| release(v, CONTACT_BITS + room) as u128).collect();
        let total = masses.iter().sum();
        Ok(Some(TowerFace { masses, total }))
    }

    /// [Brandon, November 15 02:06Z] **The readout's face of a state** `x_t`: [`Constitution::face_of`]'s face with the sharpness a loud face reads from
    /// the state's lanes' powers ([`Constitution::loud_beta`]); the same face on a field whose face does not read its sites' loudness. The readings of a
    /// place's code at its opening read it (a blank's clock keeps `face_of`).
    pub(crate) fn readout_face(&self, x: &[i64], reaches: &Reaches) -> Result<TowerFace> {
        self.readout_face_heard(x, reaches, Heard::Nothing, None, None)
    }

    /// [`Constitution::readout_face`] at a strand's open place with what it hears of its row ([`Constitution::face_of_heard`]): the heard
    /// rows in the lift, or the heard shares joined with the face the readout forms (the loud one where the face is loud).
    pub(crate) fn readout_face_heard(&self, x: &[i64], reaches: &Reaches, heard: Heard<'_>, charges: Option<&[i64]>, fovea: Option<&[(usize, i64)]>) -> Result<TowerFace> {
        let read = self.face_of_heard(x, reaches, heard, charges, fovea)?;
        if !self.declaration.loud {
            return Ok(read.face);
        }
        let mut z = vec![0i64; self.declaration.alphabet];
        let beta = self.loud_beta(&read.scale)?.map(|(b, _)| b);
        self.tied_sharp(&read.lift, beta, &mut z)?;
        self.chart_join(&mut z, charges)?;
        self.fovea_join(&mut z, fovea)?;
        let hers = self.tempered(&z, 1);
        match heard {
            Heard::Shares(shares, _, rho) if self.heard.is_some() && self.votes() => Ok(Self::voted_terms(&hers, shares, rho).map_or(hers, |m| m.face)),
            Heard::Shares(shares, _, rho) if self.heard.is_some() && self.switches() => Ok(self.switched_terms(&hers, shares, rho).map_or(hers, |m| m.face)),
            Heard::Shares(shares, _, _) if self.heard.is_some() && self.meets() => Ok(self.meet_terms(&hers, shares).map_or(hers, |m| m.face)),
            Heard::Shares(shares, evidence, _) if self.heard.is_some() => Ok(self.heard_joined(&hers, &self.heard_mix_with(&read.read, shares, evidence)?)?.unwrap_or(hers)),
            _ => Ok(hers),
        }
    }

    /// Each unresolved site's face over the region (`None` at a resolved site).
    pub fn faces(&self, region: &Region) -> Result<Vec<Option<TowerFace>>> {
        Ok(self.pass(region, false)?.faces)
    }

    /// Each unresolved site's readout logits over the region, on `2^(−16)` bits (`None` at a
    /// resolved site): the face at `β = 1` is [`Constitution::tempered`] of them.
    pub fn logits(&self, region: &Region) -> Result<Vec<Option<Vec<i64>>>> {
        Ok(self.pass(region, false)?.logits)
    }

    /// [definition; agent-inferred, November 1] **A face tempered at `β`** (the pump, §4):
    /// `p(a) = 2^(β ℓ(a)) / Σ_b 2^(β ℓ(b))` from logits `ℓ` on `2^(−16)` bits, the masses
    /// `2^(β(ℓ(a) − peak))` on the exponential's `2^(−62)`; at `β = 1` it is the field's own face.
    pub fn tempered(&self, logits: &[i64], beta: u64) -> TowerFace {
        let peak = *logits.iter().max().unwrap_or(&0);
        let masses: Vec<u128> = logits.iter().map(|&zc| self.exponential.below_one((zc as i128 - peak as i128) * beta as i128)).collect();
        let total = masses.iter().sum();
        TowerFace { masses, total }
    }

    /// The region's code on `2^(−20)` bits, and the number of sites it read: `Σ −log₂ p̂_t(u_t)` over its unresolved
    /// sites before its port, and its port's coupling code (§16.24) over the port's places.
    pub fn code(&self, region: &Region) -> Result<(i64, usize)> {
        let faces = self.faces(region)?;
        let end = region.port.map_or(region.classes.len(), |p| p.start);
        let mut code = 0i64;
        let mut count = 0usize;
        for (face, &class) in faces.iter().zip(region.classes).take(end) {
            if let Some(face) = face {
                code += face.code(class);
                count += 1;
            }
        }
        if let Some(port) = region.port {
            code += port_code(&faces, &port)?;
            let stop = port.stop.unwrap_or(region.classes.len()).min(region.classes.len());
            count += (port.start..stop).filter(|&t| region.unresolved[t] && port.heard.is_none_or(|h| h[t])).count();
        }
        Ok((code, count))
    }

    /// [definition; agent-inferred, November 3, §16.26] **The face read through the encoding**: `z(a) = release(Σ_i E(a)_i
    /// y_i, 16) + c_a` for every class `a`, `E(a)` its row of the encoding on `2^(−16)` and `y` the lift on `2^(−16)`.
    pub(crate) fn tied(&self, y: &[i64], z: &mut [i64]) -> Result<()> {
        let (dw, l) = (self.declaration.width, &self.layout);
        for (a, slot) in z.iter_mut().enumerate() {
            let row = &self.theta[l.enc + a * dw..l.enc + (a + 1) * dw];
            let sum: i128 = row.iter().zip(y).map(|(&e, &v)| e as i128 * v as i128).sum();
            *slot = fit64(release(sum, STATE_BITS) as i128 + self.theta[l.read_bias + a] as i128)?;
        }
        Ok(())
    }

    /// [definition; Brandon, November 15 02:06Z] **A site's sharpness from its loudness** ([`Declaration::loud`]): `β = 2^16 +
    /// release(Σ_ℓ κ_ℓ λ_ℓ, 16) + b` on `2^(−16)`, `λ_ℓ` the logarithm on the face's grain of lane `ℓ`'s power `s_ℓ` (the scale the chart divided
    /// it by); `None` on a field whose face does not read its sites' loudness. The readout's face is the one receiver that reads it: a blank's
    /// clock and the opening read their faces at temperature one, each its own receiver (`agent-inferred`: the code's comparison is the
    /// readout's, and a clock's duration is not sharpened by the site it times).
    pub(crate) fn loud_beta(&self, scales: &[i128]) -> Result<Option<(i128, Vec<i64>)>> {
        if !self.declaration.loud {
            return Ok(None);
        }
        let l = &self.layout;
        let lambda: Vec<i64> = scales.iter().map(|&s| log2_grain(s.max(1) as u128)).collect();
        let kappa = &self.theta[l.loud..l.loud + lambda.len()];
        let sum: i128 = kappa.iter().zip(&lambda).map(|(&k, &v)| k as i128 * v as i128).sum();
        let beta = (1i128 << FACE_BITS) + release(sum, FACE_BITS) + self.theta[l.loud + lambda.len()] as i128;
        Ok(Some((beta, lambda)))
    }

    /// [definition; Brandon, November 15 02:06Z] **The return through a loud face's sharpness**, given `δβ` (on `β`'s grain): `δκ_ℓ = release(δβ
    /// λ_ℓ, 16)` and `δb = δβ` into the material's covector `g`, and `δλ_ℓ = release(δβ κ_ℓ, 16)` returned radially into the state the face read,
    /// written into `radial` (`D` words): `∂λ_ℓ/∂x_i = r̂_i / (W s_ℓ ln 2)` on the lane, `r̂` the chart on `2^(−16)`, `s_ℓ` the lane's power and `W`
    /// its width. The chart's own adjoint ([`lane_adjoint`]) keeps only the part off the ray; this is the part along it, which a face that reads
    /// the site's power owes.
    pub(crate) fn loud_return(&self, lambda: &[i64], dbeta: i128, read: &[i32], scales: &[i128], g: &mut [i128], radial: &mut Vec<i64>) -> Result<()> {
        let (l, dw, lanes) = (&self.layout, self.declaration.width, self.declaration.lanes);
        let lw = dw / lanes;
        radial.clear();
        radial.resize(dw, 0);
        for (lane, (&lam, &s)) in lambda.iter().zip(scales).enumerate() {
            g[l.loud + lane] += release(dbeta * lam as i128, FACE_BITS);
            if s == 0 {
                continue;
            }
            let dlam = release(dbeta * self.theta[l.loud + lane] as i128, FACE_BITS) as i128;
            let den = lw as i128 * s * ln2_face();
            for i in lane * lw..(lane + 1) * lw {
                radial[i] = fit64(div_nearest((dlam * read[i] as i128) << LN2_FACE_BITS, den))?;
            }
        }
        g[l.loud + lanes] += dbeta;
        Ok(())
    }

    /// The readout's face at a site with sharpness `β` ([`Constitution::loud_beta`]): `z(a) = release(β v_a, 16) + c_a`, `v_a = release(⟨E(a), y⟩, 16)`;
    /// with no sharpness, [`Constitution::tied`].
    pub(crate) fn tied_sharp(&self, y: &[i64], beta: Option<i128>, z: &mut [i64]) -> Result<()> {
        let Some(beta) = beta else { return self.tied(y, z) };
        let (dw, l) = (self.declaration.width, &self.layout);
        for (a, slot) in z.iter_mut().enumerate() {
            let row = &self.theta[l.enc + a * dw..l.enc + (a + 1) * dw];
            let sum: i128 = row.iter().zip(y).map(|(&e, &v)| e as i128 * v as i128).sum();
            let v = release(sum, STATE_BITS) as i128;
            *slot = fit64(release(beta * v, FACE_BITS) as i128 + self.theta[l.read_bias + a] as i128)?;
        }
        Ok(())
    }

    /// Each region's faces, read in parallel.
    pub fn read_faces(&self, regions: &[Region]) -> Result<Vec<Vec<Option<TowerFace>>>> {
        regions.par_iter().map(|r| self.faces(r)).collect()
    }
}

impl Constitution {

    /// [measurement; theory, November 13, P57 item 2 (G132)] **The readout's face from a chart** `r̂` (`D` words on `2^(−16)`): the lift
    /// `R r̂ + b_R`, the encoding and the face at temperature one, as [`Constitution::face_of`] reads a state after its chart. A reading.
    pub fn face_of_read(&self, read: &[i32]) -> Result<TowerFace> {
        if self.declaration.loud {
            return refuse("a face whose sharpness is its site's loudness is read from a chart and its lanes' powers (face_of_chart)");
        }
        self.face_of_chart(read, &[])
    }

    /// [Brandon, November 15 02:06Z] **The readout's face from a chart and its lanes' powers**: as [`Constitution::face_of_read`], with the sharpness the
    /// powers give where the face reads its sites' loudness ([`Constitution::loud_beta`]); the powers are not read on a field whose face does not. A
    /// reading.
    pub fn face_of_chart(&self, read: &[i32], scales: &[i128]) -> Result<TowerFace> {
        let (d, l) = (&self.declaration, &self.layout);
        let dw = d.width;
        if read.len() != dw || (d.loud && scales.len() != d.lanes) {
            return refuse("a chart that is not one word a coordinate, or a loud face's powers that are not one a lane");
        }
        let mut y = vec![0i64; dw];
        affine(&self.theta[l.read..l.read + dw * dw], self.reaches().read, dw, read, Some(&self.theta[l.lift_bias..l.lift_bias + dw]), MATERIAL_BITS, MATERIAL_BITS, &mut y)?;
        let mut z = vec![0i64; d.alphabet];
        let beta = self.loud_beta(scales)?.map(|(b, _)| b);
        self.tied_sharp(&y, beta, &mut z)?;
        Ok(self.tempered(&z, 1))
    }
}

/// A port's coupling code on `2^(−20)` bits from a region's faces (§16.24).
pub(crate) fn port_code(faces: &[Option<TowerFace>], port: &Port) -> Result<i64> {
    Ok(port_reading(&port_faces(faces, port)?, port)?.1)
}

/// A port's places' faces, each `(masses, total)`: every place must carry one, but a port at its boundary or on its letters
/// may hold resolved places, which carry none and are read as `(∅, 0)` (§16.47, [`boundary_reading`], [`letters_reading`]).
pub(crate) fn port_faces<'f>(faces: &'f [Option<TowerFace>], port: &Port) -> Result<Vec<(&'f [u128], u128)>> {
    let stop = port.stop.unwrap_or(faces.len()).min(faces.len());
    faces[port.start..]
        .iter()
        .enumerate()
        .map(|(k, f)| match f {
            _ if port.start + k >= stop || port.heard.is_some_and(|h| !h[port.start + k]) => Ok((&[][..], 0)),
            Some(f) => Ok((f.masses.as_slice(), f.total)),
            None if port.boundary || port.letters => Ok((&[][..], 0)),
            None => refuse("a port's place without a face"),
        })
        .collect()
}

/// The regions' code on `2^(−20)` bits: the weighed code of the sites before the ports (§16.23, [`crate::field::weighed_code`])
/// and the ports' coupling codes (§16.24).
pub(crate) fn code_of(c: &Compared, spans: &[(usize, u64, u64)]) -> i64 {
    weighed_code(&c.pairs, spans) + c.coupled
}

/// [definition; §16.47] The octave of a distance `d ≥ 1` from the question: `⌊log₂ d⌋`, so octave `j` holds `[2^j, 2^(j+1))`.
/// [definition; agent-inferred, November 6, the unified-theory reading of 07:21] **One end, one draw, conditioned on the room**
/// ([`Constitution::sample_runs`] with `one_end`): `room`'s faces at the release's first read, place by place, and `u` on `2^(−32)`; the
/// length is the places before the first whose void mass passes `u M(R)`, `M(R)` the largest void mass over the room (the
/// running maximum's last value), read exactly as `m_∅(t) T_R 2^32 > u m_R T_t` on 256-bit products; the room's extent where
/// none passes (none where no place carries void mass).
pub fn one_end_length(room: &[Option<&TowerFace>], void: usize, u: u128) -> usize {
    let wide = crate::field::wide_mul;
    let Some(top) = room.iter().flatten().copied().reduce(|a, b| if wide(b.masses[void], a.total) > wide(a.masses[void], b.total) { b } else { a }) else { return room.len() };
    room.iter().position(|f| f.is_some_and(|f| wide(f.masses[void] << 32, top.total) > wide(u * top.masses[void], f.total))).unwrap_or(room.len())
}

// The items this object owns that stood in the October tower until C5 (#603), each as it stood.

/// The refusal of a second face's term past its 128-bit carrier ([`Constitution::heard_joined`]).
const HEARD_CARRIER: &str = "a heard share's term past its 128-bit carrier";

/// [definition; the run-time thread, November 30] **What an open place's face hears of its row** at the heard tick and head
/// ([`crate::field::heard`]): nothing (every face off a strand's open places, and every face of a field that holds no heard rows), the
/// row's sources' encodings at their shares for the lift ([`Constitution::heard_rows`]), or the row's shares by symbol for the second
/// face ([`Constitution::heard_shares`]).
#[derive(Clone, Copy, Debug, Default)]
pub(crate) enum Heard<'a> {
    #[default]
    Nothing,
    Rows(&'a [i64]),
    /// The shares by symbol, and the fovea's own evidence at the place where they are the fovea's (zero for a head's row), and the
    /// switch's `ρ` on `2^(−16)` where the fovea's face joins hers as switched evidence ([`crate::field::fovea::FoveaRows::switch`]).
    Shares(&'a [(usize, u128)], i64, i64),
}

/// [definition; the run-time thread, November 30] **The second face's terms at one open place** ([`Constitution::heard_mix`]).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
/// [the lead, December 2] The two receivers' meet at one place ([`Constitution::meet_terms`]).
pub(crate) struct Meet {
    pub(crate) face: TowerFace,
    /// Her face's weight and the fovea's, on `2^(−16)`.
    pub(crate) alpha: i128,
    pub(crate) beta: i128,
    /// The fovea's own face's numerators, `s_u A + N` over `2^16 A`.
    pub(crate) fnum: Vec<u128>,
}

/// [the formal thread, December 3] The voted join at one place ([`Constitution::voted_terms`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Vote {
    pub(crate) face: TowerFace,
    /// Her face's shares, `p(u)` on `2^(−62)`.
    pub(crate) hers: Vec<u128>,
    /// The meet's shares, `p(u) f(u)/⟨p, f⟩` on `2^(−62)`.
    pub(crate) meet: Vec<u128>,
    /// The walkers' own face's numerators, `s_u A + N` over `2^16 A`.
    pub(crate) fnum: Vec<u128>,
    /// The walkers' mass as the join took it, on `2^(−16)`.
    pub(crate) rho: i128,
}

/// [the formal thread, December 3] The voted join's covectors at one written symbol ([`Vote::returned`]).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct VoteBack {
    /// Her logits' covector on `2^(−24)`, bits a bit.
    pub(crate) dz: Vec<i64>,
    /// The covector at the walkers' log-odds, `ρ − β` on `2^(−24)`, bits a bit.
    pub(crate) switch: i64,
    /// The covector at each symbol's share of the walkers' face, `(symbol, T)` on `2^(−24)`, nats of code a unit of share.
    pub(crate) by_share: Vec<(usize, i64)>,
}

impl Vote {
    /// [definition; the formal thread, December 3] **The voted join's return** at the written symbol `x`. With `β = ρ m(x)/q(x)` the
    /// walkers' share of the joined mass on the symbol (the posterior of `posterior_odds`, one nearest quotient on `2^(−24)`): her
    /// logits take `(1 − β) p(u) + β m(u) − [u = x]` (her face and the meet, each at its share of the symbol's mass, against the
    /// symbol); the walkers' log-odds take `ρ − β`, the prior less the posterior; and a symbol's share of the walkers' face takes
    /// `β (m(c) − [c = x])/f(c)`. Nothing where the symbol stands outside the face.
    pub(crate) fn returned(&self, x: usize) -> VoteBack {
        let a = self.hers.len();
        if x >= a {
            return VoteBack { dz: vec![0; a], ..VoteBack::default() };
        }
        let one = 1i128 << FACE_BITS;
        let unit = 1i128 << COVECTOR_BITS;
        let (p, m) = (|u: usize| self.hers[u] as i128, |u: usize| self.meet[u] as i128);
        let theirs = self.rho * m(x);
        let beta = div_nearest(theirs << COVECTOR_BITS, ((one - self.rho) * p(x) + theirs).max(1)).min(unit);
        let dz = (0..a).map(|u| (release((unit - beta) * p(u) + beta * m(u), UNIT_BITS) - if u == x { unit } else { 0 }) as i64).collect();
        let switch = ((self.rho << (COVECTOR_BITS - FACE_BITS)) - beta) as i64;
        let by_share = (0..a)
            .filter(|&c| self.fnum[c] != 0)
            .map(|c| (c, div_nearest(beta * (m(c) - if c == x { 1i128 << UNIT_BITS } else { 0 }) * (one * a as i128), (self.fnum[c] as i128) << UNIT_BITS) as i64))
            .collect();
        VoteBack { dz, switch, by_share }
    }
}


pub(crate) struct HeardMix {
    /// The heard face's share of the budget on `2^(−16)`: the second mass of the two-receiver face `tempered([0, raw], 1)` over its
    /// total, held a grain under one.
    pub(crate) gate: i128,
    /// The row's shares by symbol at the covector's grain, `s[u]` on `2^(−24)`, the symbols ascending.
    pub(crate) shares: Vec<(usize, i128)>,
    /// Their sum `σ`: what the head holds on symbols.
    pub(crate) held: i128,
    /// Her face's share of the budget, `w = max(2^40 − g σ, 0)` on `2^(−40)`.
    pub(crate) hers: i128,
}

impl HeardMix {
    /// The share the row holds on symbol `u` (zero where it holds none).
    pub(crate) fn share(&self, u: usize) -> i128 {
        self.shares.iter().find(|&&(v, _)| v == u).map_or(0, |&(_, sh)| sh)
    }
}

/// One cell's face: each class's mass `2^(z_a − z_max)` on `2^(−62)`, and their sum.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TowerFace {
    pub masses: Vec<u128>,
    pub total: u128,
}

impl TowerFace {
    /// The class's code, `−log₂ p̂(a)`, on `2^(−20)` bits.
    pub fn code(&self, class: usize) -> i64 {
        face_code(self.masses[class], self.total)
    }

    /// The comparison's descent covector against `target`, `p̂ − [· = target]` on `2^(−24)`: the
    /// one law the reverse scan reads ([`covector`]), handed to an exterior reading.
    pub fn covector(&self, target: usize) -> Vec<i64> {
        covector(self, target)
    }
}

/// A class's code read off its mass and the face's total, `−log₂(mass/total)` on `2^(−20)` bits
/// ([`TowerFace::code`]). Its domain is a positive total and a mass no greater than it, which every
/// face the tower forms satisfies; a face a realization returns is admitted to it before it is read
/// ([`realization::PassRead::admitted`]).
pub fn face_code(mass: u128, total: u128) -> i64 {
    let p = (mass << UNIT_BITS) / total;
    -(log2_face(p.max(1), READ_BITS) as i64)
}

impl Default for TowerFace {
    fn default() -> Self {
        Self { masses: Vec::new(), total: 1 }
    }
}

/// The exact comparison of two sections' codes: does `new` code strictly fewer bits than `old`?
/// `Π p_new > Π p_old`, over the products of their faces' numerators and denominators.
///
/// [definition; agent-inferred, October 27] **The certificate decided by partition.** The products
/// are compared through their logarithms first: each numerator and denominator `v` is read on
/// `2^(−CERTIFICATE_DIGITS)` ([`log2_reading`]), whose reading lies within `CERTIFICATE_SLACK`
/// grains of `log₂ v`. When the two sides' summed readings differ by more than every reading's
/// slack together, the sign of the difference is the sign of `log₂ Π p_new − log₂ Π p_old`, and so
/// the answer of the exact comparison; only inside that band are the products formed
/// ([`fewer_bits_exact`]). The answer is always the exact comparison's: the readings partition the
/// sections into those they decide and those the products decide. The readings are an integer sum,
/// so any partition of the faces sums them to the same bits. Measured October 25, the products
/// took 0.5 s a section at 320 streams and bounded the card's pass. The readings hold for positive
/// values only: a zero mass or total (never a face's, whose masses are at least one; Epime's review
/// of October 27 named the witness `[(0, 3)]` against `[(0, 2)]`) is decided by the products.
pub fn fewer_bits(old: &[(u128, u128)], new: &[(u128, u128)]) -> bool {
    if old.iter().chain(new).any(|&(m, t)| m == 0 || t == 0) {
        return fewer_bits_exact(old, new);
    }
    let side = |faces: &[(u128, u128)]| -> i128 { faces.par_iter().map(|&(m, t)| log2_reading(m) - log2_reading(t)).sum() };
    let difference = side(new) - side(old);
    let slack = CERTIFICATE_SLACK * 2 * (old.len() + new.len()) as i128;
    if difference > slack {
        return checked(true, old, new);
    }
    if difference < -slack {
        return checked(false, old, new);
    }
    fewer_bits_exact(old, new)
}

/// [definition; agent-inferred, November 2, the field's §16.23] **The certificate on a weighed code**: does `new` code
/// strictly fewer bits than `old` when each region's code is weighed by its state's `m/K` (the order-averaged joint
/// code)? `spans` gives each region's open sites (its run of consecutive pairs) and its `(m, K)`. Where every weight is
/// one it is [`fewer_bits`], the products. Otherwise the products cannot be formed (a rational power of a product), so
/// it is decided by partition alone: each region's readings are summed exactly, the difference
/// `ΔW = Σ_r (m_r/K_r) Σ_(i∈r) (log₂ p_new − log₂ p_old)` and its slack `Σ_r (m_r/K_r) · CERTIFICATE_SLACK · 2 · 2|r|`
/// are exact rationals of the readings, and the sign of `ΔW` decides once it passes the slack. The readings are read
/// at `CERTIFICATE_DIGITS` and, where the slack holds the difference, again at [`WEIGHED_DIGITS`], the readings' own
/// floor (their mantissa is released at `2^(−62)`); a difference still inside the slack there is a tie at that floor,
/// and a tie codes no fewer bits.
pub fn fewer_bits_weighed(old: &[(u128, u128)], new: &[(u128, u128)], spans: &[(usize, u64, u64)]) -> bool {
    use num_bigint::BigInt;
    use num_rational::BigRational;
    if spans.iter().all(|&(_, m, k)| m == k) {
        return fewer_bits(old, new);
    }
    if old.iter().chain(new).any(|&(m, t)| m == 0 || t == 0) {
        return false;
    }
    for digits in [CERTIFICATE_DIGITS, WEIGHED_DIGITS] {
        let (mut difference, mut slack) = (BigRational::from_integer(BigInt::from(0)), BigRational::from_integer(BigInt::from(0)));
        let mut at = 0usize;
        for &(count, m, k) in spans {
            let range = at..at + count;
            at += count;
            let side = |faces: &[(u128, u128)]| -> i128 { faces[range.clone()].par_iter().map(|&(mm, t)| log2_reading_at(mm, digits) - log2_reading_at(t, digits)).sum() };
            let w = BigRational::new(BigInt::from(m), BigInt::from(k));
            difference += &w * &BigRational::from_integer(BigInt::from(side(new) - side(old)));
            slack += &w * &BigRational::from_integer(BigInt::from(CERTIFICATE_SLACK * 2 * 2 * count as i128));
        }
        if difference > slack {
            return true;
        }
        if difference < -slack {
            return false;
        }
    }
    false
}

/// The weighed certificate's finer readings: the readings' own floor (a mantissa released at `2^(−62)` holds a
/// reading within one grain and `2^(−60)` of `log₂ v`, so three grains at `2^(−60)`).
pub const WEIGHED_DIGITS: u32 = UNIT_BITS - 2;

/// [definition; agent-inferred, November 2, the field's §16.23] **A weighed code** on `2^(−20)` bits: each region's
/// code `Σ_(i∈r) −log₂ p_i` read at `m_r/K_r`, released once a region to the nearest (half away from zero), summed.
pub fn weighed_code(pairs: &[(u128, u128)], spans: &[(usize, u64, u64)]) -> i64 {
    let mut at = 0usize;
    let mut sum = 0i64;
    for &(count, m, k) in spans {
        let code: i64 = pairs[at..at + count].par_iter().map(|&(mm, t)| face_code(mm, t)).sum();
        at += count;
        sum += if m == k { code } else { div_nearest(code as i128 * m as i128, k as i128) as i64 };
    }
    sum
}

/// [measurement; November 30] **The comparison's own code by place** ([`crate::realization::Receipt::final_places`]): each compared pair's
/// code on `2^(−20)` bits ([`face_code`]), in the pairs' order (a region's compared places in place order, the regions in theirs).
pub fn place_codes(pairs: &[(u128, u128)]) -> Vec<i64> {
    pairs.par_iter().map(|&(mm, t)| face_code(mm, t)).collect()
}

/// [measurement; November 30] **The comparison's own code by region** ([`crate::realization::Receipt::finals`]): each span's code over its
/// compared places ([`place_codes`]) and their count, unweighed, in the spans' order; the coupled code stands apart.
pub fn region_codes(places: &[i64], spans: &[(usize, u64, u64)]) -> Vec<(i64, usize)> {
    let mut at = 0usize;
    spans
        .iter()
        .map(|&(count, _, _)| {
            let code: i64 = places[at..at + count].iter().sum();
            at += count;
            (code, count)
        })
        .collect()
}

/// A decision the readings made. Built with the `certificate-check` feature, it is compared with the
/// products and a disagreement stops the run: the acceptance read that the partition decides as the
/// products do on every call of a whole pass. Without the feature it is the decision.
pub fn checked(decided: bool, old: &[(u128, u128)], new: &[(u128, u128)]) -> bool {
    #[cfg(feature = "certificate-check")]
    assert_eq!(decided, fewer_bits_exact(old, new), "the certificate's readings decided against its products");
    let _ = (old, new);
    decided
}

/// The fractional digits of the certificate's logarithmic readings.
pub const CERTIFICATE_DIGITS: u32 = 32;

/// How far a reading may lie from `log₂ v`, in grains of `2^(−CERTIFICATE_DIGITS)`. With `μ` the
/// mantissa, `d_k` the digits and `ε_k ≥ 0` the logarithm each release at `2^(−62)` takes off
/// (`ε_k < 2^(−61)`, the mantissa staying in `[1, 2)`), the squarings unroll to
/// `log₂ μ = Σ_(k≤K) 2^(−k) d_k + 2^(−K) log₂ μ_K + Σ_(k≤K) 2^(−k) ε_k`, so a reading lies below
/// `log₂ v` by less than one grain and `2^(−60)` (the entry release included), never above it;
/// three grains hold that with room.
pub const CERTIFICATE_SLACK: i128 = 3;

/// The products themselves: `Π m_new · Π t_old > Π m_old · Π t_new`.
pub fn fewer_bits_exact(old: &[(u128, u128)], new: &[(u128, u128)]) -> bool {
    // The halves of a long product are formed together: an exact product is the same in any
    // grouping.
    fn product(v: &[u128]) -> BigUint {
        match v.len() {
            0 => BigUint::from(1u8),
            1 => BigUint::from(v[0]),
            n if n < 1 << 12 => product(&v[..n / 2]) * product(&v[n / 2..]),
            n => {
                let (a, b) = rayon::join(|| product(&v[..n / 2]), || product(&v[n / 2..]));
                a * b
            }
        }
    }
    let (om, ot): (Vec<u128>, Vec<u128>) = old.iter().cloned().unzip();
    let (nm, nt): (Vec<u128>, Vec<u128>) = new.iter().cloned().unzip();
    let ((pnm, pot), (pom, pnt)) = rayon::join(|| rayon::join(|| product(&nm), || product(&ot)), || rayon::join(|| product(&om), || product(&nt)));
    pnm * pot > pom * pnt
}

#[cfg(test)]
mod region_code_tests {
    use super::*;

    /// The comparison's own code by region sums to the section's code where no region carries a weight, and each region counts its
    /// span's pairs.
    #[test]
    fn the_codes_by_region_sum_to_the_sections_code() {
        let pairs: Vec<(u128, u128)> = vec![(1, 2), (1, 4), (3, 4), (1, 8), (5, 8)];
        let spans = vec![(2usize, 1u64, 1u64), (3, 1, 1)];
        let places = place_codes(&pairs);
        assert_eq!(places, pairs.iter().map(|&(m, t)| face_code(m, t)).collect::<Vec<_>>(), "a place's code is its pair's");
        let by = region_codes(&places, &spans);
        assert_eq!(by.iter().map(|&(_, n)| n).collect::<Vec<_>>(), vec![2, 3]);
        assert_eq!(by.iter().map(|&(c, _)| c).sum::<i64>(), weighed_code(&pairs, &spans));
        assert_eq!(by[0].0, face_code(1, 2) + face_code(1, 4));
    }
}
