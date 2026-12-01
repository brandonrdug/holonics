//! [definition; the run-time thread's build of November 30 10:29 UTC, its guess GUESS_heard_row.txt, and the lead's read of that day
//! (`read-copy-heads`: at the free-row bank-out state the copied item is held by head 0 at tick 1, 0.29 to 0.49 of the row)] **The heard
//! rows in the lift**: at an open place `t`, one head's rows at one tick, `S_t = {(j, p_j)}`, carry the encodings of the symbols they hear
//! into the lift the tied face reads, under a gate read from the place's own state:
//!
//! ```text
//! v_t[i] = rel(Σ_j p_j E[u_j][i], SHARE_BITS)        E the encoding rows (2^-16), p_j the row's shares
//! g_t    = rel(Σ_i a_i r̂_t[i], MATERIAL_BITS) + b    a on the material's grain, b on the faces', r̂_t the lift's own read of x_t
//! y_t[i] += rel(g_t v_t[i], 16)                       the lift, then the tied face as it stands
//! ```
//!
//! `a` and `b` are founded at zero, so every face reads as before and the gate's covector is live. Why (the run-time thread's read):
//! off the span of the rows a move was shown on, a transport is its founding, so a symbol's identity has to stand in the path from the
//! source it copies to the face that writes it; the head that holds the source carries it there. Where it resembles the copy stage of
//! September 30: that stage's address was an authored longest match; this one is the field's own lock.
//!
//! This module holds the state's block (its tick, head and the gate's entries, laid last in the material after the word); the forward's
//! term and its returns stand in the host's pass and adjoint and in the card's realization.
//!
//! [definition; the run-time thread, November 30, its guess GUESS_lock_shown.txt (LK8) and the lead's ask of 15:16 UTC] **The heard
//! shares as a second face under one budget** ([`HeardJoin::Shares`]): the same head's row at the same tick, read by symbol and never
//! through an encoding row, joins her face at the place by a mixture whose weight is a face of two receivers: the block's gate reads
//! the budget's logit, and the field's own exponential splits the budget between her face and the heard one:
//!
//! ```text
//! π_t[u] = Σ_(j ∈ S_t, u_j = u) p_j                            the row's shares by symbol, on 2^(−63)
//! s_t[u] = rel(π_t[u], 39),  σ_t = Σ_u s_t[u]                  the same at the covector's grain 2^(−24), and what the head holds on symbols
//! ℓ_t    = rel(Σ_i a_i r̂_t[i], 24) + b                         the budget's logit on 2^(−16) bits, the block's own gate
//! g_t    = min(2^(ℓ_t) / (1 + 2^(ℓ_t)), 1 − 2^(−16))           on 2^(−16): the heard face's mass in `tempered([0, ℓ_t], 1)` over its total
//! w_t    = max(2^40 − g_t σ_t, 0)                              her face's share of the budget, on 2^(−40)
//! J_t(a) = rel(w_t m_t(a) + g_t s_t[a] T_t, 40 + ⌈log₂ A⌉)     m_t her face's masses and T_t their total; the joined masses, their sum the total
//! code   = −log₂ (J_t(x_t) / Σ_a J_t(a))                       what every reader of the place's face reads: the comparison, the writer, a ruler
//! ```
//!
//! Where the gate's share reads zero at its grain (a logit seventeen bits or more under zero), and at a place whose row holds no
//! symbol, the face is hers as it stands, bit for bit. The joined share is `q =
//! (1 − g σ) p(x) + g s[x]`: the mass the head holds on symbols moves under the gate, and what it holds on far crowds, which names no
//! symbol, stays hers, so the joined masses sum to her total. Its covector is the joined code's, with `p_t(a)` her face on `2^(−24)`:
//!
//! ```text
//! her logits   δz(a) = rel(ρ_t (p_t(a) − [a = x_t]), 16),  ρ_t = w_t m_t(x_t) / (w_t m_t(x_t) + g_t s_t[x_t] T_t)   her face's share of the joined mass, on 2^(−16)
//! the share    q_t   = max(rel(w_t p_t(x_t) + g_t s_t[x_t] 2^24, 40), 1)                                              the joined share at the covector's grain
//! the logit    δℓ    = g_t (1 − g_t) (σ_t p_t(x_t) − s_t[x_t]) / q_t                                                  into b, with r̂_t into a, with a into δr̂_t
//! the shares   δπ[u] = g_t (p_t(x_t) − [u = x_t]) / (q_t ln 2)                                                        every source of the row, by its symbol
//! ```
//!
//! The budget's operand is a logit, so its covector is a difference of two shares: where the row holds all on symbols it is the heard
//! face's prior share of the budget less its share of the written symbol's joined mass, `g − g s[x] / q`, and at every gate it stands
//! within one bit a bit (Lean `HNN/MoveSpan`, `second_face_logit_bounded`). The form it replaces held the gate itself as the operand,
//! clamped to `[0, 1)`: its covector `(σ p(x) − s[x]) / q` runs to `σ / w` where the head misses under an open gate and to `−s[x] /
//! p(x)` where she misses under a shut one, and through the gate's slopes it entered the place's own read at that size (the lead's arm
//! of November 30 16:16 UTC was refused at its fortieth section by the contact return's carrier; the record of that day, §19). A
//! block founded at zero is the equal budget: each face holds one half, and the comparison deposits the logit from there. The gate's
//! share stops a grain under one: with her face out of the budget a place the head does not point at has no mass on its symbol and its
//! code has no bound; with one grain kept no place codes more than sixteen bits over
//! hers. The forward stands in [`crate::field::Constitution::heard_mix`] and [`crate::field::Constitution::heard_joined`], the return
//! in [`crate::field::Constitution::heard_second`]; a level's join or a unit bank's at a place the shares joined is refused (their
//! covector is a joined face's against her logits, and under the second face her logits take only her share of it).
//!
//! Why a second face and not the rows in the lift: under a symbol's word on shared rings the encodings' own powers stand by set and a
//! row's pairing with another symbol's row passes its own (Lean `HNN/MoveSpan`, `pairing_other_above`), so the tied face does not
//! single a heard symbol out; a share read by symbol pairs nothing, and a second face under one budget gives the written symbol the
//! gate's share of what the head holds on it or more (`budget_floor`). Why the gate reads the place: by hand on a saved state (the
//! record of November 30, §18), fitted on the shown lines alone it shuts at a line's end, where the head points at a space, stands
//! near one half at an answer's items and carries by place to lines of never-shown symbols. Where it resembles the copy stage of
//! September 30: that stage's address was an authored longest match and its weight a count; this address is the field's own lock and
//! its weight a gate the comparison deposits.

/// [definition; the lead, November 30] **A field's heard rows**: the tick and head whose rows carry their sources' encodings into the lift,
/// and the gate's entries `a` (`D`, on the material's grain) then `b` (one, on the faces'), laid last in the material.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HeardRows {
    pub tick: usize,
    pub head: usize,
    pub gate: Vec<i32>,
    /// How the head's row joins the place's face ([`HeardJoin`]).
    pub join: HeardJoin,
    /// [definition; the lead, November 30, Brandon's lens of 18:33 UTC ("You do not play a song with one string")] **The strings woven
    /// with the block's own** (tick, head) under [`HeardJoin::Shares`]: where it holds any, the second face reads the product of the strings'
    /// pointings ([`woven_joint`]), each string's grip a weight laid after the gate (the block's own string first), and the weights' and
    /// every string's covector couple through the product's one normalization. Empty: the block's one string as it stands.
    pub weave: Vec<(usize, usize)>,
}

/// [definition; the lead, November 30] **The woven pointing at one open place**: each string `k`'s shares by symbol `s_k[u]` on `2^(−24)`,
/// floored at the faces' grain (`2^(−16)`, a grain of every symbol, so a string that holds nothing of a symbol votes against it by sixteen
/// bits and no more), its logarithm `ℓ_k[u] = log₂ max(s_k[u], 2^(−16))` on `2^(−16)` bits, and the joint logits `L[u] = Σ_k rel(w_k ℓ_k[u],
/// 16)` with `w_k` the string's grip on `2^(−16)`; the joint is the face of `L` at temperature one under the field's exponential, its shares
/// on `2^(−24)`. Returns the joint's shares (every symbol) and each string's logarithms (for the return). Why a product: a string pins an
/// item only up to its own frame (a head's content, a tick's step), and the item is where the strings cross, their agreement; a sum of
/// strings is a blend, and a blend decoded is a centroid (the record of November 30, 18:25 UTC).
pub fn woven_joint(strings: &[Vec<i128>], weights: &[i32], exponential: &dyn Fn(&[i64]) -> (Vec<u128>, u128)) -> (Vec<i128>, Vec<Vec<i64>>) {
    let alphabet = strings.first().map_or(0, Vec::len);
    let floor = 1i128 << (crate::field::COVECTOR_BITS - crate::field::FACE_BITS);
    let logs: Vec<Vec<i64>> = strings
        .iter()
        .map(|s| s.iter().map(|&v| crate::ruler::log2_grain(v.max(floor) as u128) - (i64::from(crate::field::COVECTOR_BITS) << crate::field::FACE_BITS)).collect())
        .collect();
    let joint: Vec<i64> = (0..alphabet)
        .map(|u| logs.iter().zip(weights).map(|(l, &w)| crate::field::release(i128::from(w) * i128::from(l[u]), crate::field::FACE_BITS) as i64).sum())
        .collect();
    let (masses, total) = exponential(&joint);
    let unit = 1u128 << crate::field::COVECTOR_BITS;
    let shares = masses.iter().map(|&m| (((m * unit) + total / 2) / total.max(1)) as i128).collect();
    (shares, logs)
}

/// [definition; the run-time thread, November 30] **How a heard row joins the place's face**: its sources' encodings added into the
/// lift under the gate ([`HeardJoin::Rows`], the block as it was founded on November 30 10:29 UTC), or its shares by symbol as a second
/// face under one budget of mass, the gate the second face's share ([`HeardJoin::Shares`], the [module](self)'s second law).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum HeardJoin {
    #[default]
    Rows,
    Shares,
    /// [definition; the lead, December 1, the record of that day §6.6] **The fovea's shares as the second face**: the shares joined with
    /// her face under the budget are the fovea's at each open place ([`crate::field::fovea::FoveaRows::shares`], her own coincidences
    /// weighed by her own codes) and no head's row; the gate reads the place's read as the heard gate does, and the shares' covector
    /// returns nowhere (the fovea's placement is held). Why: the fovea's read and her face met as logits added, so its read could tilt
    /// her face and never take a place from it, and her long copies' writes still closed at the eighth item where her face is lost
    /// (GUESS_F11); under one budget the two are two receivers and the place is shared between them. The gate also reads the fovea's
    /// own evidence `E` (its top lag's, on `2^(−16)` bits) through a weight `κ` after the bias: `ℓ += rel(κ E, 16)`. Why: read by the
    /// answer's item, the half-open budget left her face four bits a place from a long copy's tenth item, because a gate that reads her
    /// state alone learns from the line's mix that the fovea's reads mislead wherever a copy is short or a match is chance, and nothing it
    /// reads tells a long run of agreement from a chance one; the evidence grows with the run, so what short copies teach about it carries
    /// to a long copy's larger evidence (GUESS_F13).
    Fovea,
}

impl HeardRows {
    /// The gate's entries for a lift of width `width`: `a` then `b`.
    pub fn len(width: usize) -> usize {
        width + 1
    }

    /// The block's entries with its weave: the gate's, then one grip a string (the block's own first) where it weaves any.
    pub fn len_woven(width: usize, weave: usize) -> usize {
        Self::len(width) + if weave > 0 { weave + 1 } else { 0 }
    }

    /// [the lead, December 1] The block's entries under `join`: under the fovea's budget one more after the bias, the weight `κ` the gate
    /// reads the fovea's own evidence with ([`HeardJoin::Fovea`]).
    pub fn len_for(width: usize, join: HeardJoin, weave: usize) -> usize {
        Self::len_woven(width, weave) + usize::from(join == HeardJoin::Fovea)
    }

    /// Every string the block reads, its own first: (tick, head).
    pub fn strings(&self) -> Vec<(usize, usize)> {
        std::iter::once((self.tick, self.head)).chain(self.weave.iter().copied()).collect()
    }

    /// The strings' grips on `2^(−16)`, where the block weaves (after the gate's `a` and `b`).
    pub fn grips(&self, width: usize) -> &[i32] {
        if self.weave.is_empty() { &[] } else { &self.gate[Self::len(width)..] }
    }

    /// Founded on its own string: the gate at zero (the equal budget), the block's own grip at one and every woven string's at zero, so
    /// the joint is the block's own string's pointing, floored and normalized.
    pub fn founded_woven(tick: usize, head: usize, width: usize, weave: Vec<(usize, usize)>) -> Self {
        let mut gate = vec![0; Self::len_woven(width, weave.len())];
        if !weave.is_empty() {
            gate[Self::len(width)] = 1 << crate::field::FACE_BITS;
        }
        Self { tick, head, gate, join: HeardJoin::Shares, weave }
    }

    /// Founded at zero, the rows in the lift.
    pub fn founded(tick: usize, head: usize, width: usize) -> Self {
        Self::founded_joined(tick, head, width, HeardJoin::Rows)
    }

    /// Founded at zero under `join`: every face is hers bit for bit under either join.
    pub fn founded_joined(tick: usize, head: usize, width: usize, join: HeardJoin) -> Self {
        Self { tick, head, gate: vec![0; Self::len_for(width, join, 0)], join, weave: Vec::new() }
    }

    /// The text: a line `heard TICK HEAD` (the rows in the lift) or `heard TICK HEAD shares` (the second face), and the gate's entries
    /// on the next.
    pub fn to_text(&self) -> String {
        let join = match self.join {
            HeardJoin::Rows => "",
            HeardJoin::Shares => " shares",
            HeardJoin::Fovea => " fovea",
        };
        let weave: String = if self.weave.is_empty() { String::new() } else { format!(" weave {}", self.weave.iter().map(|(t, h)| format!("{t}:{h}")).collect::<Vec<_>>().join(" ")) };
        format!("heard {} {}{join}{weave}\n{}\n", self.tick, self.head, self.gate.iter().map(i32::to_string).collect::<Vec<_>>().join(" "))
    }
}
