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

/// [definition; the lead, November 30] **A field's heard rows**: the tick and head whose rows carry their sources' encodings into the lift,
/// and the gate's entries `a` (`D`, on the material's grain) then `b` (one, on the faces'), laid last in the material.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HeardRows {
    pub tick: usize,
    pub head: usize,
    pub gate: Vec<i32>,
}

impl HeardRows {
    /// The gate's entries for a lift of width `width`: `a` then `b`.
    pub fn len(width: usize) -> usize {
        width + 1
    }

    /// Founded at zero.
    pub fn founded(tick: usize, head: usize, width: usize) -> Self {
        Self { tick, head, gate: vec![0; Self::len(width)] }
    }

    /// The text: a line `heard TICK HEAD` and the gate's entries on the next.
    pub fn to_text(&self) -> String {
        format!("heard {} {}\n{}\n", self.tick, self.head, self.gate.iter().map(i32::to_string).collect::<Vec<_>>().join(" "))
    }
}
