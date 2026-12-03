//! [definition; the formal thread, December 3] **The walkers: a reader as one walk over the written passage** (the record of December 3,
//! "a reader is one walk over the written passage", §2, §6 and §8; the float ruler `n1_walk.py` in the receipts of December 2). A
//! **walker** is a place of the written passage that is read next, with a hand (forward or backward); a walker may also **hold** a place
//! without reading. The reader's state at an open place is a mass over every walker and a remainder on none, on `2^(−62)`, and between two
//! written places three things happen in this order:
//!
//! 1. each walker makes one move at the rates of a face over its menu (a reader: step, skip to the first, second or third ground ahead in
//!    its hand, pass to the next unit, hold, leave, or go to the unit's mark; a holder: stay, read on, read from a ground ahead, leave),
//!    a move whose target is not written being a leaving. A walker that went to the mark stands on no place: it offers the unit's mark,
//!    the class the boundary chart declares, whatever place it came from, and is done once the symbol is read (a walker at its
//!    operand's end closes its unit by it, a fact of where it stands and of no symbol);
//! 2. new walkers enter from the mass on none at an address of landmarks (a unit, a figure counted from the unit's first or last, the
//!    figure's first or last place, and a hand);
//! 3. the written symbol is read and Bayes's rule moves the mass: a reader whose place holds the symbol is kept and advances one place in
//!    its hand, one whose place holds another is gone, and its mass returns to the rest.
//!
//! Each rate's logit is a row over the operand `o_t = (r̂_t, q̄_t)` (her read at the place and the question's read as the fovea's kinds'
//! key takes it, zeros where none) and a bias; a walker's biases are by what its next place is (inside a figure, a figure's last place,
//! the ground, a unit's mark), by whether that place stands in its unit's first or last figure, and by its hand. Before the symbol is
//! read the walk hands the join two things, as the fovea's hypotheses and switch did: the readers' mass by the symbol each would read,
//! over their whole mass (the shares), and that whole mass `ρ` (the switch). The mass is a store by the guide's test: it obeys a balance
//! over the passage (what enters, what moves, what dies), it is read through one port (the joined face), and it is addressed by
//! landmarks of the passage and never by a content key.
//!
//! The arithmetic. Masses and rates are words on `2^(−62)` ([`UNIT_BITS`]); every flow is the floor of a product of two of them, and the
//! mass on none is never held: it is the complement of the walkers' masses, so the masses sum to the unit at every place by
//! construction and each floor's remainder is none's. Logits are in bits on the faces' `2^(−16)` (slopes on the material's `2^(−24)`
//! over an operand on `2^(−16)`, released once a row), and a menu's rates are its masses under the field's exponential over their sum.
//!
//! What it could repeat: an authored copier or parser standing in for learning (the lessons' first failure). What differs: the landmarks
//! are the boundary chart's own marks (the ground and the unit's mark, declared classes), the menus hold no routine for any task, and
//! which move a walker makes and where a walker enters are located by deposition from the covector of the place's own comparison; and an
//! index of contexts (the cache the lessons refuse): a walker is addressed by a place of the passage in front of the reader, its mass
//! obeys the balance above, and nothing is kept by content.

use crate::field::fovea::FoveaRows;
use crate::field::{div_nearest, ln2_face, log2_reading_at, question_at, ratio_code, refuse, release, Exponential, Result, COVECTOR_BITS, FACE_BITS, LN2_BITS, MATERIAL_BITS, READ_BITS, UNIT_BITS};

/// [definition; the formal thread, December 3] How many grounds ahead a walker may skip to: the first, the second or the third.
pub const GROUNDS: usize = 3;
/// How many figures from a unit's first, and from its last, an address counts.
pub const FIGURES: usize = 5;
/// How many units behind her own an address names one by one.
pub const UNITS_BEHIND: usize = 4;
/// What a walker's next place is: inside a figure, a figure's last place, the ground, a unit's mark.
pub const NEXT_KINDS: usize = 4;
/// A walker's hands: forward, backward.
pub const HANDS: usize = 2;
/// A reader's moves: step, skip to a ground ahead (`GROUNDS` of them), pass to the next unit, hold, leave, go to the unit's mark.
pub const READER_MOVES: usize = GROUNDS + 5;
/// A holder's moves: stay, read on, read from a ground ahead (`GROUNDS` of them), leave.
pub const HOLDER_MOVES: usize = GROUNDS + 3;
/// An address's unit: her own, one to `UNITS_BEHIND` behind, any unit behind, any place.
pub const UNIT_CHOICES: usize = UNITS_BEHIND + 3;
/// An address's figure: one to `FIGURES` from the unit's first, one to `FIGURES` from its last, the unit's closing mark.
pub const FIGURE_CHOICES: usize = 2 * FIGURES + 1;
/// The rates' rows: a reader's moves, a holder's, the entering share, the hand, the unit, the figure, the edge.
pub const ROWS: usize = READER_MOVES + HOLDER_MOVES + 2 + UNIT_CHOICES + FIGURE_CHOICES + 1;
/// A reader's menus a hand: by its next place's kind, and whether that place stands in its unit's first figure and in its last.
const READER_MENUS: usize = NEXT_KINDS * 4;
const ENTER_ROW: usize = READER_MOVES + HOLDER_MOVES;
const HAND_ROW: usize = ENTER_ROW + 1;
const UNIT_ROW: usize = HAND_ROW + 1;
const FIGURE_ROW: usize = UNIT_ROW + UNIT_CHOICES;
const EDGE_ROW: usize = FIGURE_ROW + FIGURE_CHOICES;
const FIRST_AT: usize = HANDS * READER_MOVES * NEXT_KINDS;
const LAST_AT: usize = FIRST_AT + HANDS * READER_MOVES;
const HOLDER_AT: usize = LAST_AT + HANDS * READER_MOVES;
const ENTER_AT: usize = HOLDER_AT + HANDS * HOLDER_MOVES * NEXT_KINDS;
const HAND_AT: usize = ENTER_AT + 1;
const UNIT_AT: usize = HAND_AT + 1;
const FIGURE_AT: usize = UNIT_AT + UNIT_CHOICES;
const EDGE_AT: usize = FIGURE_AT + FIGURE_CHOICES;
/// The rates' biases: a reader's `[HANDS][READER_MOVES][NEXT_KINDS]`, its first figure's and its last figure's `[HANDS][READER_MOVES]`
/// each, a holder's `[HANDS][HOLDER_MOVES][NEXT_KINDS]`, then the entering share's, the hand's, the unit's, the figure's and the edge's.
pub const BIASES: usize = EDGE_AT + 1;
const NEXT_UNIT: usize = GROUNDS + 1;
const HOLD: usize = GROUNDS + 2;
const LEAVE: usize = GROUNDS + 3;
/// [the lead, December 3] The reader's last move, to the unit's mark.
const TO_MARK: usize = GROUNDS + 4;
/// A reader's reading moves, the choices the own comparison credits: step, the skips, the next unit and the mark.
const READER_READS: [usize; GROUNDS + 3] = {
    let mut out = [TO_MARK; GROUNDS + 3];
    let mut m = 0;
    while m <= NEXT_UNIT {
        out[m] = m;
        m += 1;
    }
    out
};
/// A holder's reading moves: read on, and from each ground ahead.
const HOLDER_READS: [usize; GROUNDS + 1] = {
    let mut out = [READ_ON; GROUNDS + 1];
    let mut m = 0;
    while m <= GROUNDS {
        out[m] = READ_ON + m;
        m += 1;
    }
    out
};
const READ_ON: usize = 1;
const QUIT: usize = GROUNDS + 2;
const ANY_UNIT: usize = UNITS_BEHIND + 1;
const ANY_PLACE: usize = UNITS_BEHIND + 2;
/// The unit of a mass and of a rate, on `2^(−62)`.
const ONE: u64 = 1 << UNIT_BITS;

/// [definition; the formal thread, December 3] **The walkers' rates**: one row over the operand `(r̂, q̄)` and its biases for each choice
/// of the walk. A declared part of the constitution, written `walkers A D mark M ground G[ agree][ own]` with its slopes' line, its
/// biases' and (under `agree`) the agreement's weight.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WalkerRows {
    pub alphabet: usize,
    /// Her read's width `D`; a row reads the operand `(r̂, q̄)`, `2 D` wide.
    pub width: usize,
    /// The class of the unit's mark, a declared mark of the boundary chart (for text the line end): it parts the passage into units and
    /// belongs to the unit it closes.
    pub mark: usize,
    /// The class of the ground, the boundary chart's other mark (for text the space): with the unit's mark it parts a unit into figures.
    pub ground: usize,
    /// The slopes, `[ROWS][2 D]` on `2^(−24)`: a reader's moves, a holder's, the entering share, the hand, the unit, the figure, the
    /// edge. Shared by both hands.
    pub slopes: Vec<i32>,
    /// The biases, `[BIASES]` on `2^(−16)` bits ([`BIASES`]): a walker's are its hand's own.
    pub biases: Vec<i32>,
    /// [definition; the formal thread, December 3] **The agreement's weight** `κ` on `2^(−16)`, a declared word (`agree`): before the
    /// symbol is read the walkers' odds against the rest take `(A ⟨p, f⟩)^κ`, her face's agreement with what they offer (`A` the
    /// alphabet's count, `f` the walkers' own face). At zero the join is her face's vote, at one the join the fovea was built with
    /// (Lean `HolonicsResearch.HNN.WalkerJoin.built_eq_voted`); founded at zero, where nothing of it is computed.
    pub agree: Option<i32>,
    /// [definition; the formal thread, December 3, the lead's correction of that day] **The walk's own comparison** (`own`): the walk
    /// is a receiver of the passage in its own right, its code of the written symbol `−log₂(h/A + R(x))` (its mass on the symbol, the
    /// mass on none and on holders spread over the alphabet). Its covector reaches only a choice among reading targets, at its own
    /// place, with the incoming masses held: an entry's address, and which reading move a walker makes with the share of its mass that
    /// reads held. The entering share, a hold, a stay and a leaving take the joint return alone. Why: where the walk reads is the
    /// reader's own question and whether it is believed is the join's; an own code that raises the walkers' mass charges every world
    /// with nothing to read.
    pub own: bool,
    /// [definition; the formal thread, December 3, guess N1x] **The close is the walk's own question too** (`closes`, beside `own`):
    /// the own comparison also credits a reading walker's choice between the hold and the move to the unit's mark, the two at their
    /// joint share held, a hold's mass standing in the walk's own code spread over the alphabet as the rest's does. Why: the mark reads
    /// no place of the passage, so no symbol the passage holds by chance credits it (the reason the hold is otherwise the joint's
    /// alone), and where her face already writes the close the joint return credits the walk nothing, so a forward walker at its
    /// operand's end holds and leaves and the close of an unmet operand is never offered (N1s).
    pub closes: bool,
    /// [definition; the lead thread, December 3, guesses N1z and N1za] **The particles' chemical potential** (`potential`): inside an
    /// act, the bits the joined face has gained over her face alone at the act's places so far, over their count (the walk's own
    /// [`Walk::gain`], `log₂ Q` a place, `Q` the factor Bayes's rule gives the written symbol), is added to the entering share's
    /// log-odds and taken from every reader's and holder's leaving: a particle condenses from the vapour with it and evaporates
    /// against it. It is a state of the walk carried from place to place and never trained through, and it stands at zero at an act's
    /// first place and outside every act. Why: the entering share alone is one rate (0.93 under N1x's control), so nine tenths of
    /// the vapour condensed at every place whether the particles had read the act well or wrongly, and on the lined sums, the
    /// differences and the code panel, where the passage holds no source for the answer, they cost her 0.6 to 1.5 bits a row (N1m,
    /// N1y). Read on the ruler beside N1x's control (N1za), the held chains 1.21 nats a step against 1.30, the lowercase copies
    /// 1.76 bits a row against 3.54 with no close, the reversals 0.56 against 0.84, the code panel at her face's own code, the sums
    /// 1.19 against 1.35. A chemical potential is intensive: as a sum over the act (N1z) it grew with the act's length, and the
    /// fit offset it with a lower opening that the chains and the copies paid (2.00 nats a step).
    pub potential: bool,
}

/// [definition; the formal thread, December 3] **A region's landmarks**, from the boundary chart's two marks: each place's unit (a mark
/// belongs to the unit it closes), its figure counted from the unit's first and last (a figure is a run of places between marks and
/// grounds), whether it is a figure's first or last place, and the grounds ahead and behind. Every answer at an open place `t` reads the
/// classes before `t` alone: a figure's last place is known once the place after it is written, and a unit's last figure once its mark
/// is. So tables laid from a strand's written places answer as tables laid from the whole region do, and a writer lays them as it writes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Landmarks {
    pub classes: Vec<usize>,
    sep: Vec<bool>,
    mark: Vec<bool>,
    /// Each place's unit, the count of marks before it; one more entry for the place past the last.
    unit: Vec<usize>,
    /// Each closed unit's mark's place.
    close: Vec<usize>,
    from_first: Vec<usize>,
    from_last: Vec<usize>,
    starts: Vec<bool>,
    ends: Vec<bool>,
    in_first: Vec<bool>,
    /// The unit whose last figure a place stands in (the figure's places and the place before it).
    last_of: Vec<Option<usize>>,
    seps: Vec<usize>,
    /// The count of marks and grounds before each place.
    rank: Vec<usize>,
}

/// [definition; the formal thread, December 3] **The question's unit as it stood when her act began**: the unit of the place before her
/// act's first, its figures read from the places before her act alone. An address in her own unit counts figures from this unit's last
/// while she writes in it, and a walker's last-figure bias reads it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Asked {
    unit: usize,
    /// `(place, figure choice, edge)`: the figures counted from the last.
    labels: Vec<(usize, usize, usize)>,
    last: Option<(usize, usize)>,
}

impl Landmarks {
    pub fn of(classes: &[usize], mark: usize, ground: usize) -> Self {
        let n = classes.len();
        let is_mark: Vec<bool> = classes.iter().map(|&c| c == mark).collect();
        let sep: Vec<bool> = classes.iter().map(|&c| c == mark || c == ground).collect();
        let (mut unit, mut close, mut seps, mut rank) = (Vec::with_capacity(n + 1), Vec::new(), Vec::new(), Vec::with_capacity(n));
        for p in 0..n {
            unit.push(close.len());
            rank.push(seps.len());
            if sep[p] {
                seps.push(p);
            }
            if is_mark[p] {
                close.push(p);
            }
        }
        unit.push(close.len());
        let (mut from_first, mut from_last) = (vec![usize::MAX; n], vec![usize::MAX; n]);
        let (mut starts, mut ends, mut in_first, mut last_of) = (vec![false; n], vec![false; n], vec![false; n], vec![None; n]);
        let mut figures: Vec<(usize, usize)> = Vec::new();
        for p in 0..=n {
            if p == n || is_mark[p] {
                let count = figures.len();
                for (k, &(s, e)) in figures.iter().enumerate() {
                    for q in s..=e {
                        from_first[q] = k;
                        from_last[q] = count - 1 - k;
                    }
                    starts[s] = true;
                    ends[e] = true;
                }
                if let Some(&(s, e)) = figures.first() {
                    in_first[s..(e + 2).min(n)].fill(true);
                }
                if let Some(&(s, e)) = figures.last() {
                    last_of[s.saturating_sub(1)..=e].fill(Some(unit[s]));
                }
                figures.clear();
            } else if !sep[p] {
                match figures.last_mut() {
                    Some(last) if p > 0 && !sep[p - 1] => last.1 = p,
                    _ => figures.push((p, p)),
                }
            }
        }
        Self { classes: classes.to_vec(), sep, mark: is_mark, unit, close, from_first, from_last, starts, ends, in_first, last_of, seps, rank }
    }

    pub fn len(&self) -> usize {
        self.classes.len()
    }

    pub fn is_empty(&self) -> bool {
        self.classes.is_empty()
    }

    /// What place `p` is to a walker about to read it at open place `t`: `0` inside a figure, `1` a figure's last place (known once the
    /// place after it is written), `2` the ground, `3` a unit's mark.
    pub fn next_kind(&self, p: usize, t: usize) -> usize {
        if self.mark[p] {
            3
        } else if self.sep[p] {
            2
        } else {
            usize::from(self.ends[p] && p + 1 < t)
        }
    }

    /// The question's unit of the act whose first place is `a` ([`Asked`]); none where no place stands before the act.
    pub fn asked(&self, a: usize) -> Option<Asked> {
        if a == 0 || a > self.len() {
            return None;
        }
        let unit = self.unit[a - 1];
        let start = if unit == 0 { 0 } else { self.close[unit - 1] + 1 };
        let mut figures: Vec<(usize, usize)> = Vec::new();
        for p in start..a {
            if !self.sep[p] {
                match figures.last_mut() {
                    Some(last) if p > start && !self.sep[p - 1] => last.1 = p,
                    _ => figures.push((p, p)),
                }
            }
        }
        let count = figures.len();
        let mut labels = Vec::new();
        for (k, &(s, e)) in figures.iter().enumerate() {
            if count - 1 - k < FIGURES {
                labels.push((s, FIGURES + count - 1 - k, 0));
                labels.push((e, FIGURES + count - 1 - k, 1));
            }
        }
        Some(Asked { unit, labels, last: figures.last().map(|&(s, e)| (s.saturating_sub(1), e)) })
    }

    /// Whether place `p` stands in its unit's first figure (the figure's places and the place after it).
    pub fn in_first(&self, p: usize) -> bool {
        self.in_first[p]
    }

    /// Whether place `p` stands in its unit's last figure at open place `t` (the figure's places and the place before it): known once
    /// the unit's mark is written, and for the question's unit as it stood when her act began.
    pub fn in_last(&self, p: usize, t: usize, asked: Option<&Asked>) -> bool {
        if asked.and_then(|q| q.last).is_some_and(|(lo, hi)| lo <= p && p <= hi) {
            return true;
        }
        self.last_of[p].is_some_and(|u| asked.is_none_or(|q| q.unit != u) && self.close.get(u).is_some_and(|&m| m < t))
    }

    /// The `k`-th ground (or mark) past place `p` in a hand, counted from zero: ahead for the forward hand, behind for the backward.
    pub fn ground(&self, hand: usize, p: usize, k: usize) -> Option<usize> {
        if hand == 0 { self.seps.get(self.rank[p] + usize::from(self.sep[p]) + k).copied() } else { self.rank[p].checked_sub(k + 1).map(|j| self.seps[j]) }
    }

    /// The first place of the unit after place `p`'s.
    pub fn next_unit(&self, p: usize) -> Option<usize> {
        self.close.get(self.unit[p]).map(|&m| m + 1)
    }

    /// The addresses of written place `s` at open place `t`, `(figure choice, edge)`: in her own unit (`own`) the figures counted from
    /// its first, a last place only once the place after it is written, and from the question's unit's last where she writes in it
    /// (`asked`); in a unit behind, the figures from its first and its last, and its closing mark at either edge.
    fn labels(&self, s: usize, t: usize, own: bool, asked: Option<&Asked>, out: &mut Vec<(usize, usize)>) {
        out.clear();
        if own {
            if !self.sep[s] && self.from_first[s] < FIGURES {
                if self.starts[s] {
                    out.push((self.from_first[s], 0));
                }
                if self.ends[s] && s + 1 < t {
                    out.push((self.from_first[s], 1));
                }
            }
            if let Some(q) = asked {
                out.extend(q.labels.iter().filter(|&&(p, _, _)| p == s).map(|&(_, f, e)| (f, e)));
            }
        } else if self.mark[s] {
            out.push((2 * FIGURES, 0));
            out.push((2 * FIGURES, 1));
        } else if !self.sep[s] {
            for (count, base) in [(self.from_first[s], 0), (self.from_last[s], FIGURES)] {
                if count < FIGURES {
                    if self.starts[s] {
                        out.push((base + count, 0));
                    }
                    if self.ends[s] {
                        out.push((base + count, 1));
                    }
                }
            }
        }
    }
}

/// [definition; the formal thread, December 3] **The carried posterior**: the mass on each reading walker and on each holding walker,
/// by hand and by place, on `2^(−62)`. The mass on none is their complement to the unit.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Walk {
    pub readers: [Vec<u64>; HANDS],
    pub holders: [Vec<u64>; HANDS],
    /// The mass on walkers that went to the unit's mark, between an open place's moves and its symbol: one number, whatever place
    /// and hand each came from. Zero once the symbol is read.
    pub marked: u64,
    /// [definition; the lead thread, December 3] **The phase's gain over the act** (read under [`WalkerRows::potential`]): the act's
    /// first place the walk last offered in (none outside every act), the sum of `log₂ Q` over the act's places settled so far on
    /// `2^(−20)` bits, and their count. It opens at zero with each act.
    pub act: Option<usize>,
    pub gain: i64,
    pub settled: u32,
}

impl Walk {
    /// The mass on no walker: the complement of the walkers' masses.
    pub fn none(&self) -> u64 {
        let held: u128 = self.readers.iter().chain(&self.holders).flat_map(|v| v.iter()).map(|&m| u128::from(m)).sum();
        u128::from(ONE).saturating_sub(held + u128::from(self.marked)) as u64
    }

    fn grown(&mut self, places: usize) {
        for v in self.readers.iter_mut().chain(&mut self.holders) {
            if v.len() < places {
                v.resize(places, 0);
            }
        }
    }
}

/// The rates at one open place, each on `2^(−62)`: a reader's menus `[HANDS · 16]` (by hand, then next kind, first figure, last
/// figure), a holder's `[HANDS · NEXT_KINDS]`, the entering share, the hands (forward, backward), the unit, the figure and the edge
/// (first place, last place).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rates {
    pub reader: Vec<[u64; READER_MOVES]>,
    pub holder: Vec<[u64; HOLDER_MOVES]>,
    pub enter: u64,
    pub hand: [u64; HANDS],
    pub unit: [u64; UNIT_CHOICES],
    pub figure: [u64; FIGURE_CHOICES],
    pub edge: [u64; 2],
}

/// [definition; the formal thread, December 3] **What the walk hands the join at one open place**, before its symbol is read: the
/// readers' mass by the symbol each would read over their whole mass (`shares`, `(class, share on 2^(−16))`, the classes ascending:
/// the layout of [`crate::field::fovea::FoveaRead::shares`]), and that whole mass `ρ` on `2^(−16)`, held a grain under one (with her
/// face out of the join a place no walker reads would have no mass on its symbol). Beside them the same on `2^(−62)`, which Bayes's
/// rule and the return read: the readers' mass, the rest's, the mass by symbol and the pairing `P = Σ_c R(c) p(c)` with her face.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Offer {
    pub shares: Vec<(usize, i64)>,
    pub rho: i64,
    pub mass: u64,
    pub held: u64,
    pub by_symbol: Vec<(usize, u64)>,
    pub pairing: u64,
    /// Whether `ρ` was held under one: the switch then takes no covector.
    pub capped: bool,
}

impl Offer {
    /// The readers' mass on symbol `x`, on `2^(−62)`.
    pub fn on(&self, x: usize) -> u64 {
        self.by_symbol.iter().find(|&&(c, _)| c == x).map_or(0, |&(_, r)| r)
    }
}

/// The masses on walkers of each hand, `(place, mass on 2^(−62))`.
pub type Masses = [Vec<(usize, u64)>; HANDS];

/// [definition; the formal thread, December 3] **What the scan keeps of one open place for the return**: the masses that came in (the
/// posterior the page had settled, read and never trained through), every menu's rates, the pool and the entering mass, and the
/// readers' mass, its parts by symbol and its pairing with her face before the agreement.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Kept {
    pub readers: Masses,
    pub holders: Masses,
    pub rates: Rates,
    pub pool: u64,
    pub entering: u64,
    pub mass: u64,
    pub by_symbol: Vec<(usize, u64)>,
    pub pairing: u64,
    /// `log₂(A P/ρ)` on `2^(−20)` bits where the agreement is weighed (zero elsewhere).
    pub agreement: i64,
}

/// A region's scan: each open place's offer, what was kept of it for the return (where asked), and the walk's own code of its symbol
/// on `2^(−20)` bits.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Scan {
    pub offers: Vec<Offer>,
    pub kept: Vec<Option<Kept>>,
    pub own: Vec<i64>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Target {
    Reads(usize),
    /// To the unit's mark: a reading of the mark's class from no place.
    Marks,
    Holds,
    Pool,
}

/// One walker's flow by one move: the menu it was drawn from, the move, the hand, the walker's place, the mass and where it goes.
struct Flow {
    holder: bool,
    menu: usize,
    mv: usize,
    hand: usize,
    from: usize,
    mass: u64,
    to: Target,
}

/// What reaches the readers by one choice, summed over its flows at one grain and released once: the mass, the mass weighed by its
/// symbol's share covector, the mass weighed by her face's share of its symbol, the mass sent to the pool, and the mass on the
/// written symbol.
#[derive(Clone, Copy, Default)]
struct Reach {
    read: u128,
    share: i128,
    paired: u128,
    pool: u128,
    own: u128,
    /// The mass a hold keeps (read only under [`WalkerRows::closes`]).
    holds: u128,
}

/// The floor of a mass's part at a rate, both on `2^(−62)`.
fn part(mass: u64, rate: u64) -> u64 {
    ((u128::from(mass) * u128::from(rate)) >> UNIT_BITS) as u64
}

/// A menu's rates on `2^(−62)` from its logits on `2^(−16)` bits: each mass `2^(z − peak)` under the field's exponential, over their
/// sum (the floor, so the rates sum to the unit at most).
fn menu<const N: usize>(exponential: &Exponential, logits: [i64; N]) -> [u64; N] {
    let peak = logits.iter().copied().max().unwrap_or(0);
    let masses = logits.map(|z| exponential.below_one(i128::from(z) - i128::from(peak)));
    let total: u128 = masses.iter().sum();
    masses.map(|m| ((m << UNIT_BITS) / total) as u64)
}

/// `m · num / den` on `2^(−62)`, the floor: a mass carried across a renormalization, `m` and `num` on `2^(−62)` and `den` on their
/// product's grain. A divisor past 64 bits is re-based with its remainder rounded up, so no carried mass passes its share.
fn carry(m: u64, num: u64, den: u128) -> u64 {
    if den == 0 {
        return 0;
    }
    let shift = (u128::BITS - den.leading_zeros()).saturating_sub(u64::BITS);
    let d = (den >> shift) + u128::from(den & ((1u128 << shift) - 1) != 0);
    let x = u128::from(m) * u128::from(num);
    let (q, r) = (x / d, x % d);
    let v = if shift <= UNIT_BITS { (q << (UNIT_BITS - shift)).saturating_add((r << (UNIT_BITS - shift)) / d) } else { q >> (shift - UNIT_BITS) };
    v.min(u128::from(ONE)) as u64
}

/// A decimal text (`-0.25`, `3`, `1.5e-3`) on `2^(−bits)`, to the nearest: its digits as one integer over a power of ten. A ruler's
/// rates arrive as text and are converted here, at the boundary; nothing past it holds a float.
fn decimal(text: &str, bits: u32) -> Result<i128> {
    const BAD: &str = "walkers: a rate that is not a decimal number";
    let (body, exponent) = match text.find(['e', 'E']) {
        Some(i) => (&text[..i], text[i + 1..].parse::<i32>().map_err(|_| crate::field::TowerError::Refused(BAD))?),
        None => (text, 0),
    };
    let negative = body.starts_with('-');
    let body = body.strip_prefix(['-', '+']).unwrap_or(body);
    let (whole, fraction) = body.split_once('.').unwrap_or((body, ""));
    if whole.is_empty() && fraction.is_empty() {
        return refuse(BAD);
    }
    // The digits it keeps stand under 10^19, so the word shifted to its grain fits its 128-bit carrier; a digit past them is dropped.
    let limit = 10i128.pow(18);
    let (mut digits, mut power) = (0i128, exponent);
    for (ch, in_fraction) in whole.chars().map(|c| (c, false)).chain(fraction.chars().map(|c| (c, true))) {
        let Some(d) = ch.to_digit(10) else { return refuse(BAD) };
        if digits < limit {
            digits = digits * 10 + i128::from(d);
            power -= i32::from(in_fraction);
        } else {
            power += i32::from(!in_fraction);
        }
    }
    let scaled = digits << bits;
    let value = match power {
        p if p >= 0 => 10i128.checked_pow(p as u32).and_then(|ten| scaled.checked_mul(ten)).ok_or(crate::field::TowerError::Refused("walkers: a rate past its carrier"))?,
        p => 10i128.checked_pow(p.unsigned_abs()).map_or(0, |ten| div_nearest(scaled, ten)),
    };
    Ok(if negative { -value } else { value })
}

impl WalkerRows {
    /// [definition; the formal thread, December 3] **Founded at zero slopes, at the ruler's opening rates**: every slope zero, and the
    /// biases the float ruler's fits began from, in bits: a reader steps at `4` nats over each other move whatever its next place, a
    /// holder stays at `2`, the entering share's log-odds are `−2` and the forward hand's `2`; the unit, the figure and the edge are
    /// flat. Both hands begin from the same biases.
    pub fn founded(alphabet: usize, width: usize, mark: usize, ground: usize) -> Self {
        let nats = |n: i128| div_nearest(n << (FACE_BITS + LN2_BITS), ln2_face()) as i32;
        let mut biases = vec![0i32; BIASES];
        for hand in 0..HANDS {
            for kind in 0..NEXT_KINDS {
                biases[hand * READER_MOVES * NEXT_KINDS + kind] = nats(4);
                biases[HOLDER_AT + hand * HOLDER_MOVES * NEXT_KINDS + kind] = nats(2);
            }
        }
        biases[ENTER_AT] = nats(-2);
        biases[HAND_AT] = nats(2);
        Self { alphabet, width, mark, ground, slopes: vec![0; ROWS * 2 * width], biases, agree: None, own: false, closes: false, potential: false }
    }

    /// The rows as read from a state's text, held to their lengths.
    pub fn read(alphabet: usize, width: usize, mark: usize, ground: usize, slopes: Vec<i32>, biases: Vec<i32>, agree: Option<i32>, own: bool) -> Result<Self> {
        if slopes.len() != ROWS * 2 * width || biases.len() != BIASES {
            return refuse("walkers: the slopes are not a row over the operand a choice, or the biases are not the menus'");
        }
        if mark >= alphabet || ground >= alphabet || mark == ground {
            return refuse("walkers: the unit's mark and the ground are not two classes of the alphabet");
        }
        Ok(Self { alphabet, width, mark, ground, slopes, biases, agree, own, closes: false, potential: false })
    }

    /// The count of the rows' entries as material: the slopes, the biases and (under `agree`) the agreement's weight.
    pub fn len(&self) -> usize {
        self.slopes.len() + self.biases.len() + usize::from(self.agree.is_some())
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// The rows as material, in the order of their covector: the slopes, the biases, the agreement's weight.
    pub fn material(&self) -> Vec<i32> {
        self.slopes.iter().chain(&self.biases).chain(self.agree.iter()).copied().collect()
    }

    /// The rows with their material replaced ([`WalkerRows::material`]'s order). Refused at another length.
    pub fn with_material(&self, material: &[i32]) -> Result<Self> {
        if material.len() != self.len() {
            return refuse("walkers: a material that is not the rows' length");
        }
        let (slopes, rest) = material.split_at(self.slopes.len());
        let (biases, agree) = rest.split_at(BIASES);
        Ok(Self { slopes: slopes.to_vec(), biases: biases.to_vec(), agree: agree.first().copied(), ..self.clone() })
    }

    /// The agreement's weight laid at zero (`agree`). Refused where it stands.
    pub fn with_agree(&self) -> Result<Self> {
        if self.agree.is_some() {
            return refuse("walkers: the agreement is weighed already");
        }
        Ok(Self { agree: Some(0), ..self.clone() })
    }

    /// The text: `walkers A D mark M ground G[ agree][ own][ closes][ potential]`, then the slopes' line, the biases' and the agreement's weight's.
    pub fn to_text(&self) -> String {
        let line = |v: &[i32]| v.iter().map(i32::to_string).collect::<Vec<_>>().join(" ");
        let agree = self.agree.map_or(String::new(), |k| format!("{k}\n"));
        format!("walkers {} {} mark {} ground {}{}{}{}{}\n{}\n{}\n{}", self.alphabet, self.width, self.mark, self.ground, if self.agree.is_some() { " agree" } else { "" }, if self.own { " own" } else { "" }, if self.closes { " closes" } else { "" }, if self.potential { " potential" } else { "" }, line(&self.slopes), line(&self.biases), agree)
    }

    /// The rows from their text ([`WalkerRows::to_text`]): the head's line and the lines after it.
    pub fn from_text(head: &str, lines: &mut dyn Iterator<Item = &str>) -> Result<Self> {
        const BAD: &str = "walkers: a head that is not `walkers A D mark M ground G[ agree][ own][ closes][ potential]`, or a line that is not integers";
        let words: Vec<&str> = head.split_whitespace().collect();
        let number = |w: Option<&&str>| w.and_then(|w| w.parse::<usize>().ok()).ok_or(crate::field::TowerError::Refused(BAD));
        if words.len() < 7 || words[0] != "walkers" || words[3] != "mark" || words[5] != "ground" || words[7..].iter().any(|w| !["agree", "own", "closes", "potential"].contains(w)) {
            return refuse(BAD);
        }
        let (alphabet, width, mark, ground) = (number(words.get(1))?, number(words.get(2))?, number(words.get(4))?, number(words.get(6))?);
        let mut row = || -> Result<Vec<i32>> { lines.next().ok_or(crate::field::TowerError::Refused(BAD))?.split_whitespace().map(|w| w.parse::<i32>().map_err(|_| crate::field::TowerError::Refused(BAD))).collect() };
        let (slopes, biases) = (row()?, row()?);
        let agree = if words[7..].contains(&"agree") { Some(row()?.first().copied().ok_or(crate::field::TowerError::Refused(BAD))?) } else { None };
        let mut out = Self::read(alphabet, width, mark, ground, slopes, biases, agree, words[7..].contains(&"own"))?;
        out.closes = words[7..].contains(&"closes");
        out.potential = words[7..].contains(&"potential");
        if out.closes && !out.own {
            return refuse("walkers: the close credited by the walk's own comparison with no own comparison");
        }
        Ok(out)
    }

    /// [definition; the formal thread, December 3] **Founded from a ruler's fitted rates at a share.** The text (one line a name, the
    /// name then its numbers in decimal, rows in order):
    ///
    /// ```text
    /// walk-rates D <D> scale <s> entries read            (or: entries kinds <K>)
    /// WA  <8·D>     WS  <6·D>                              a reader's and a holder's slopes over her read
    /// cA  <2·8·4>   cAs <2·8>   cAe <2·8>   cS <2·6·4>     their biases by hand (or 8·4, 8, 8, 6·4: one set, laid on both hands)
    /// w_ent <De>  b_ent <1>   w_dir <De>  b_dir <1>        the entering share and the forward hand
    /// W_unit <7·De>  b_unit <7>   W_fig <11·De>  b_fig <11>   w_edge <De>  b_edge <1>
    /// kappa <1>                                            (optional: the agreement's weight, laid under `agree`)
    /// ```
    ///
    /// A reader's moves stand in the ruler's order: step, skip 1 to 3, next unit, hold, leave, to the mark. Rates kept before the
    /// mark's move (`WA <7·D>`, `cA <2·7·4>` or `<7·4>`, `cAs` and `cAe` `<2·7>` or `<7>`) are taken as the ruler takes them: the
    /// mark's bias by the next place a nat under the leaving's, its slopes and its figure biases zero.
    ///
    /// The conversion. The ruler's logits are natural logarithms and the engine's are bits, so a bias is its number over `ln 2`, on
    /// `2^(−16)`. The ruler reads her read over one number, `r̂/s` (`s` the text's `scale`, the spread of her read over its fit rows),
    /// so a slope over her read is `share · W/(s ln 2)` on `2^(−24)`, its half over the question's read zero. Under `entries read` an
    /// entry's slopes are such slopes (`De = D`). Under `entries kinds K` an entry reads the log-weights the fovea's `K` kinds have at
    /// the place, in bits ([`crate::field::fovea::FoveaRows::kind_terms`] over `2^16`), so its row is founded through the kinds' own
    /// trained rows `A_k` (`kinds`, each over `(r̂, q̄)` with its bias `β_k`): the row `Σ_k c_k A_k` and the bias `b/ln 2 + Σ_k c_k
    /// β_k`, `c_k = share · w_k/ln 2` on `2^(−30)`, each sum released once. The share scales every slope and no bias of the ruler's
    /// own, as the ruler's `slopes=` does.
    pub fn founded_from(text: &str, alphabet: usize, mark: usize, ground: usize, share: &str, kinds: Option<&FoveaRows>) -> Result<Self> {
        const BAD: &str = "walkers: a ruler's rates that are not `walk-rates D <D> scale <s> entries read|kinds <K>` and its named lines";
        let bad = || crate::field::TowerError::Refused(BAD);
        let mut lines = text.lines().filter(|l| !l.trim().is_empty());
        let head: Vec<&str> = lines.next().ok_or_else(bad)?.split_whitespace().collect();
        if head.len() < 7 || head[0] != "walk-rates" || head[1] != "D" || head[3] != "scale" || head[5] != "entries" {
            return refuse(BAD);
        }
        let width: usize = head[2].parse().map_err(|_| bad())?;
        let through = match (head[6], head.get(7), kinds) {
            ("read", None, _) => None,
            ("kinds", Some(k), Some(f)) if k.parse() == Ok(f.kinds()) && f.width == width && !f.weigh.is_empty() => Some(f),
            _ => return refuse("walkers: entries through the kinds without the fovea's weighing of that many kinds at this width"),
        };
        let grain = FACE_BITS + LN2_BITS;
        let (scale, share, ln2) = (decimal(head[4], LN2_BITS)?, decimal(share, LN2_BITS)?, ln2_face());
        if scale <= 0 {
            return refuse(BAD);
        }
        let mut named: std::collections::BTreeMap<&str, Vec<i128>> = std::collections::BTreeMap::new();
        for line in lines {
            let mut words = line.split_whitespace();
            let name = words.next().ok_or_else(bad)?;
            named.insert(name, words.map(|w| decimal(w, grain)).collect::<Result<_>>()?);
        }
        let take = |name: &str, counts: &[usize]| -> Result<&Vec<i128>> { named.get(name).filter(|v| counts.contains(&v.len())).ok_or_else(bad) };
        let mut out = Self::founded(alphabet, width, mark, ground);
        if mark >= alphabet || ground >= alphabet || mark == ground {
            return refuse("walkers: the unit's mark and the ground are not two classes of the alphabet");
        }
        let carrier = |v: i128| i32::try_from(v).map_err(|_| crate::field::TowerError::Refused("walkers: a founded rate past its 32-bit carrier"));
        // a bias in bits on 2^(−16): its number on 2^(−46) over ln 2 on 2^(−30)
        let bias = |v: i128| carrier(div_nearest(v, ln2));
        // a slope over her read on 2^(−24): share · W/(s ln 2), the three faces on 2^(−30) and W on 2^(−46)
        let slope = |v: i128| carrier(div_nearest((v * share) << (MATERIAL_BITS + LN2_BITS - grain), scale * ln2));
        let row = 2 * width;
        let de = through.map_or(width, FoveaRows::kinds);
        // the kinds' rows over the operand and their biases (a kind's bias is its log-weight at a read of zero)
        let kind_rows: Vec<(Vec<i128>, i128)> = through.map_or(Vec::new(), |f| {
            let (w, at_zero) = (f.slope_width(), f.kind_terms(&vec![0; f.width], None));
            (0..f.kinds()).map(|k| ((0..row).map(|j| if j < w { i128::from(f.weigh[k * w + j]) } else { 0 }).collect(), i128::from(at_zero[k]))).collect()
        });
        let mut found = |at: usize, slopes: &[i128], direct: bool, biases: &mut i32| -> Result<()> {
            if direct {
                for (j, &v) in slopes.iter().enumerate() {
                    out.slopes[at * row + j] = slope(v)?;
                }
            } else {
                // c_k = share · w_k/ln 2 on 2^(−30)
                let c: Vec<i128> = slopes.iter().map(|&v| div_nearest(v * share, ln2 << FACE_BITS)).collect();
                for j in 0..row {
                    out.slopes[at * row + j] = carrier(release(c.iter().zip(&kind_rows).map(|(&ck, (a, _))| ck * a[j]).sum(), LN2_BITS))?;
                }
                *biases = carrier(i128::from(*biases) + release(c.iter().zip(&kind_rows).map(|(&ck, &(_, b))| ck * b).sum(), LN2_BITS))?;
            }
            Ok(())
        };
        let mut unused = 0i32;
        // (a reader's rows kept before the mark's move leave its row at zero)
        for (name, at, moves) in [("WA", 0, READER_MOVES), ("WS", READER_MOVES, HOLDER_MOVES)] {
            let counts = [moves * width, if at == 0 { TO_MARK * width } else { moves * width }];
            let v = take(name, &counts)?;
            for m in 0..v.len() / width.max(1) {
                found(at + m, &v[m * width..(m + 1) * width], true, &mut unused)?;
            }
        }
        let mut entry_biases = vec![0i32; 3 + UNIT_CHOICES + FIGURE_CHOICES];
        for (name, bias_name, at, bias_at, count) in [("w_ent", "b_ent", ENTER_ROW, 0, 1), ("w_dir", "b_dir", HAND_ROW, 1, 1), ("W_unit", "b_unit", UNIT_ROW, 2, UNIT_CHOICES), ("W_fig", "b_fig", FIGURE_ROW, 2 + UNIT_CHOICES, FIGURE_CHOICES), ("w_edge", "b_edge", EDGE_ROW, 2 + UNIT_CHOICES + FIGURE_CHOICES, 1)] {
            let (v, b) = (take(name, &[count * de])?, take(bias_name, &[count])?);
            for i in 0..count {
                entry_biases[bias_at + i] = bias(b[i])?;
                found(at + i, &v[i * de..(i + 1) * de], through.is_none(), &mut entry_biases[bias_at + i])?;
            }
        }
        out.biases[ENTER_AT..].copy_from_slice(&entry_biases);
        // a walker's biases: one set laid on both hands, or each hand's own; a reader's kept before the mark's move take the mark's
        // by the next place a nat under the leaving's and its figure biases at zero
        let nat = 1i128 << grain;
        for (name, at, moves, per) in [("cA", 0, READER_MOVES, NEXT_KINDS), ("cAs", FIRST_AT, READER_MOVES, 1), ("cAe", LAST_AT, READER_MOVES, 1), ("cS", HOLDER_AT, HOLDER_MOVES, NEXT_KINDS)] {
            let before = if at == HOLDER_AT { moves } else { TO_MARK };
            let v = take(name, &[moves * per, HANDS * moves * per, before * per, HANDS * before * per])?;
            let kept = if v.len() % (moves * per) == 0 { moves } else { before };
            for hand in 0..HANDS {
                let from = (hand * kept * per) % v.len();
                for m in 0..moves {
                    for k in 0..per {
                        let number = if m < kept { v[from + m * per + k] } else if per == NEXT_KINDS { v[from + LEAVE * per + k] - nat } else { 0 };
                        out.biases[at + (hand * moves + m) * per + k] = bias(number)?;
                    }
                }
            }
        }
        if let Some(k) = named.get("kappa") {
            // κ on 2^(−16): its number on 2^(−46) released the face of ln 2
            out.agree = Some(carrier(release(*k.first().ok_or_else(bad)?, LN2_BITS))?);
        }
        Ok(out)
    }

    /// Each row's term from the operand, `rel(⟨a, o⟩, 24)` on `2^(−16)` bits.
    fn terms(&self, operand: &[i32]) -> Vec<i64> {
        let w = 2 * self.width;
        (0..ROWS).map(|row| release(self.slopes[row * w..(row + 1) * w].iter().zip(operand).map(|(&a, &o)| i128::from(a) * i128::from(o)).sum(), MATERIAL_BITS) as i64).collect()
    }

    /// The rates at one open place from the operand `(r̂, q̄)` there ([`Rates`]).
    pub fn rates(&self, exponential: &Exponential, operand: &[i32]) -> Rates {
        self.rates_at(exponential, operand, 0)
    }

    /// The rates at a chemical potential `mu` on `2^(−16)` bits ([`WalkerRows::potential`]): added to the entering share's log-odds
    /// and taken from every leaving's.
    fn rates_at(&self, exponential: &Exponential, operand: &[i32], mu: i64) -> Rates {
        let la = self.terms(operand);
        let b = |i: usize| i64::from(self.biases[i]);
        let mut reader = Vec::with_capacity(HANDS * READER_MENUS);
        let mut holder = Vec::with_capacity(HANDS * NEXT_KINDS);
        for hand in 0..HANDS {
            for combo in 0..READER_MENUS {
                let (kind, first, last) = (combo % NEXT_KINDS, (combo / NEXT_KINDS) % 2 == 1, combo / (2 * NEXT_KINDS) == 1);
                let mut z = [0i64; READER_MOVES];
                for (m, slot) in z.iter_mut().enumerate() {
                    *slot = la[m] + b(hand * READER_MOVES * NEXT_KINDS + m * NEXT_KINDS + kind) + if first { b(FIRST_AT + hand * READER_MOVES + m) } else { 0 } + if last { b(LAST_AT + hand * READER_MOVES + m) } else { 0 } - if m == LEAVE { mu } else { 0 };
                }
                reader.push(menu(exponential, z));
            }
            for kind in 0..NEXT_KINDS {
                let mut z = [0i64; HOLDER_MOVES];
                for (m, slot) in z.iter_mut().enumerate() {
                    *slot = la[READER_MOVES + m] + b(HOLDER_AT + hand * HOLDER_MOVES * NEXT_KINDS + m * NEXT_KINDS + kind) - if m == HOLDER_MOVES - 1 { mu } else { 0 };
                }
                holder.push(menu(exponential, z));
            }
        }
        let (mut unit, mut figure) = ([0i64; UNIT_CHOICES], [0i64; FIGURE_CHOICES]);
        for (u, slot) in unit.iter_mut().enumerate() {
            *slot = la[UNIT_ROW + u] + b(UNIT_AT + u);
        }
        for (f, slot) in figure.iter_mut().enumerate() {
            *slot = la[FIGURE_ROW + f] + b(FIGURE_AT + f);
        }
        Rates { reader, holder, enter: menu(exponential, [0, la[ENTER_ROW] + b(ENTER_AT) + mu])[1], hand: menu(exponential, [la[HAND_ROW] + b(HAND_AT), 0]), unit: menu(exponential, unit), figure: menu(exponential, figure), edge: menu(exponential, [0, la[EDGE_ROW] + b(EDGE_AT)]) }
    }

    /// Each walker's flows by its moves at open place `t`, in the masses' order: a reader's step reads its own place, a skip the
    /// ground ahead in its hand, the next unit its first place (the forward hand alone), and the mark's move the unit's mark from no
    /// place; a holder reads on from its place or from a ground ahead. A target that is not written is the pool's.
    fn moves(&self, marks: &Landmarks, asked: Option<&Asked>, rates: &Rates, t: usize, readers: &Masses, holders: &Masses, sink: &mut dyn FnMut(Flow)) {
        let written = |s: Option<usize>| s.filter(|&s| s < t).map_or(Target::Pool, Target::Reads);
        for hand in 0..HANDS {
            for &(p, mass) in &readers[hand] {
                if p >= t {
                    continue;
                }
                let menu = hand * READER_MENUS + marks.next_kind(p, t) + NEXT_KINDS * (usize::from(marks.in_first(p)) + 2 * usize::from(marks.in_last(p, t, asked)));
                for (mv, &rate) in rates.reader[menu].iter().enumerate() {
                    let to = match mv {
                        0 => written(Some(p)),
                        NEXT_UNIT => written(marks.next_unit(p).filter(|_| hand == 0)),
                        HOLD => Target::Holds,
                        LEAVE => Target::Pool,
                        TO_MARK => Target::Marks,
                        k => written(marks.ground(hand, p, k - 1)),
                    };
                    sink(Flow { holder: false, menu, mv, hand, from: p, mass: part(mass, rate), to });
                }
            }
            for &(p, mass) in &holders[hand] {
                if p >= t {
                    continue;
                }
                let menu = hand * NEXT_KINDS + marks.next_kind(p, t);
                for (mv, &rate) in rates.holder[menu].iter().enumerate() {
                    let to = match mv {
                        0 => Target::Holds,
                        READ_ON => written(Some(p)),
                        QUIT => Target::Pool,
                        k => written(marks.ground(hand, p, k - READ_ON - 1)),
                    };
                    sink(Flow { holder: true, menu, mv, hand, from: p, mass: part(mass, rate), to });
                }
            }
        }
    }

    /// The entering mass's flows at open place `t`, `(written place, unit choice, the figure choice and edge of an address, mass)`:
    /// in her own unit the addresses weigh at her own unit's rate, in a unit one to four behind at that unit's, in any unit behind at
    /// the any-unit rate over the count of units behind, and every written place takes the any-place rate over their count. What no
    /// address places stays on none.
    fn entries(&self, marks: &Landmarks, asked: Option<&Asked>, rates: &Rates, t: usize, entering: u64, sink: &mut dyn FnMut(usize, usize, Option<(usize, usize)>, u64)) {
        let tunit = marks.unit[t];
        let asked = asked.filter(|q| q.unit == tunit);
        let any_unit = rates.unit[ANY_UNIT] / tunit.max(1) as u64;
        let any_place = part(entering, rates.unit[ANY_PLACE] / t.max(1) as u64);
        let mut labels = Vec::new();
        for s in 0..t {
            let behind = tunit - marks.unit[s];
            marks.labels(s, t, behind == 0, asked, &mut labels);
            for &(f, e) in &labels {
                let address = part(rates.figure[f], rates.edge[e]);
                if behind == 0 {
                    sink(s, 0, Some((f, e)), part(entering, part(rates.unit[0], address)));
                } else {
                    if behind <= UNITS_BEHIND {
                        sink(s, behind, Some((f, e)), part(entering, part(rates.unit[behind], address)));
                    }
                    sink(s, ANY_UNIT, Some((f, e)), part(entering, part(any_unit, address)));
                }
            }
            sink(s, ANY_PLACE, None, any_place);
        }
    }

    /// The readers' whole mass, their mass by symbol (the classes ascending) and their pairing with her face `Σ_c R(c) p(c)` on
    /// `2^(−124)`; the walkers that went to the mark read the mark's class.
    fn read_of(&self, marks: &Landmarks, readers: &[Vec<u64>; HANDS], marked: u64, face: &dyn Fn(usize) -> u64) -> (u64, Vec<(usize, u64)>, u128) {
        let mut by = vec![0u64; self.alphabet];
        let mut mass = marked;
        by[self.mark] = marked;
        for v in readers {
            for (p, &m) in v.iter().enumerate().filter(|&(_, &m)| m != 0) {
                mass += m;
                if let Some(slot) = by.get_mut(marks.classes[p]) {
                    *slot += m;
                }
            }
        }
        let by: Vec<(usize, u64)> = by.into_iter().enumerate().filter(|&(_, r)| r != 0).collect();
        let pairing = by.iter().map(|&(c, r)| u128::from(r) * u128::from(face(c))).sum();
        (mass, by, pairing)
    }

    /// [definition; the formal thread, December 3] **One open place before its symbol is read**: the walkers' moves, the entries, and
    /// (where weighed) the agreement; the walk is left holding the masses the symbol will meet. `marks` hold at least the `t` written
    /// places, `operand` is `(r̂_t, q̄_t)`, and `face(c)` her face's share of symbol `c` on `2^(−62)` **before the reader's chart
    /// term**, the face a walker's symbol is weighed by. Returns what the walk hands the join, and what the return reads where `keep`.
    pub fn offer(&self, exponential: &Exponential, marks: &Landmarks, acts: &[(usize, usize, usize)], walk: &mut Walk, t: usize, operand: &[i32], face: &dyn Fn(usize) -> u64, keep: bool) -> (Offer, Option<Kept>) {
        walk.grown(t + 1);
        let act = question_at(acts, t).map(|(_, a)| a);
        let asked = act.and_then(|a| marks.asked(a));
        if walk.act != act {
            (walk.act, walk.gain, walk.settled) = (act, 0, 0);
        }
        // the chemical potential: the phase's gain a place over the act so far, from `2^(−20)` to the logits' `2^(−16)`
        let mu = if self.potential && act.is_some() && walk.settled > 0 { div_nearest(i128::from(walk.gain), i128::from(walk.settled) << (READ_BITS - FACE_BITS)) as i64 } else { 0 };
        let rates = self.rates_at(exponential, operand, mu);
        let sparse = |v: &Vec<u64>| -> Vec<(usize, u64)> { v.iter().enumerate().filter(|&(_, &m)| m != 0).map(|(p, &m)| (p, m)).collect() };
        let readers: Masses = [sparse(&walk.readers[0]), sparse(&walk.readers[1])];
        let holders: Masses = [sparse(&walk.holders[0]), sparse(&walk.holders[1])];
        let mut rd = [vec![0u64; t + 1], vec![0u64; t + 1]];
        let mut sus = [vec![0u64; t + 1], vec![0u64; t + 1]];
        let mut marked = 0u64;
        self.moves(marks, asked.as_ref(), &rates, t, &readers, &holders, &mut |f: Flow| match f.to {
            Target::Reads(s) => rd[f.hand][s] += f.mass,
            Target::Marks => marked += f.mass,
            Target::Holds => sus[f.hand][f.from] += f.mass,
            Target::Pool => {}
        });
        // the pool: the mass on none with what left and what was lost, the complement of what the moves placed
        let placed: u128 = rd.iter().chain(&sus).flat_map(|v| v.iter()).map(|&m| u128::from(m)).sum::<u128>() + u128::from(marked);
        let pool = u128::from(ONE).saturating_sub(placed) as u64;
        let entering = part(pool, rates.enter);
        let mut entry = vec![0u64; t];
        self.entries(marks, asked.as_ref(), &rates, t, entering, &mut |s, _, _, flow| entry[s] += flow);
        for (s, &e) in entry.iter().enumerate() {
            rd[0][s] += part(e, rates.hand[0]);
            rd[1][s] += part(e, rates.hand[1]);
        }
        let (mut mass, mut by_symbol, mut pairing) = self.read_of(marks, &rd, marked, face);
        let kept_read = (mass, by_symbol.clone(), (pairing >> UNIT_BITS) as u64);
        let mut agreement = 0i64;
        // the agreement: the walkers' odds against the rest times (A P/ρ)^κ, renormalized (nothing at κ = 0)
        if self.agree.is_some_and(|k| (k != 0 || keep) && mass != 0) {
            // ℓ = log₂(A P/ρ) on 2^(−20): read for the weight's own return where the weight still stands at zero
            agreement = (log2_reading_at(self.alphabet as u128, READ_BITS) - i128::from(ratio_code((pairing >> UNIT_BITS).max(1), u128::from(mass)))) as i64;
        }
        if let Some(kappa) = self.agree.filter(|&k| k != 0 && mass != 0) {
            let exponent = release(i128::from(kappa) * i128::from(agreement), READ_BITS);
            let (num_r, num_h) = if exponent <= 0 { (exponential.below_one(exponent) as u64, ONE) } else { (ONE, exponential.below_one(-exponent) as u64) };
            let z = u128::from(ONE - mass) * u128::from(num_h) + u128::from(mass) * u128::from(num_r);
            for v in &mut rd {
                v.iter_mut().filter(|m| **m != 0).for_each(|m| *m = carry(*m, num_r, z));
            }
            for v in &mut sus {
                v.iter_mut().filter(|m| **m != 0).for_each(|m| *m = carry(*m, num_h, z));
            }
            marked = carry(marked, num_r, z);
            (mass, by_symbol, pairing) = self.read_of(marks, &rd, marked, face);
        }
        let top = (1i64 << FACE_BITS) - 1;
        let rho = release(i128::from(mass), UNIT_BITS - FACE_BITS) as i64;
        let shares = if mass == 0 { Vec::new() } else { by_symbol.iter().map(|&(c, r)| (c, ((u128::from(r) << FACE_BITS) / u128::from(mass)) as i64)).filter(|&(_, s)| s > 0).collect() };
        let offer = Offer { shares, rho: rho.min(top), mass, held: ONE - mass, by_symbol, pairing: (pairing >> UNIT_BITS) as u64, capped: rho > top };
        walk.readers = rd;
        walk.holders = sus;
        walk.marked = marked;
        let kept = keep.then(|| Kept { readers, holders, rates, pool, entering, mass: kept_read.0, by_symbol: kept_read.1, pairing: kept_read.2, agreement });
        (offer, kept)
    }

    /// [definition; the formal thread, December 3] **Bayes's rule across the written symbol** `x`: with `h` the mass on none and on
    /// holders, `ρ` the readers', `R(x)` theirs on the symbol and `P` their pairing with her face, the joined face gives the symbol
    /// `p(x) Q`, `Q = h + ρ R(x)/P`; the rest is divided by `Q`, a reader on the symbol takes `(ρ/P)/Q` and advances one place in its
    /// hand (off the passage's first place it is none's, and so is a walker that went to the mark), and every other reader is gone.
    /// Formed over one denominator, `h P + ρ R(x)`
    /// (Lean `HolonicsResearch.HNN.WalkerJoin.posterior_odds`); where no reader holds the symbol the holders keep their share of the
    /// rest. The masses sum to the unit by construction, the mass on none their complement.
    pub fn settle(&self, marks: &Landmarks, walk: &mut Walk, offer: &Offer, x: usize) {
        let rx = offer.on(x);
        let (num_r, num_h, den) = if rx == 0 { (0, ONE, u128::from(offer.held) * u128::from(ONE)) } else { (offer.mass, offer.pairing, u128::from(offer.held) * u128::from(offer.pairing) + u128::from(offer.mass) * u128::from(rx)) };
        let places = walk.readers[0].len();
        let mut next = [vec![0u64; places], vec![0u64; places]];
        for hand in 0..HANDS {
            for (p, &m) in walk.readers[hand].iter().enumerate().filter(|&(p, &m)| m != 0 && num_r != 0 && marks.classes.get(p) == Some(&x)) {
                let to = if hand == 0 { Some(p + 1).filter(|&q| q < places) } else { p.checked_sub(1) };
                if let Some(q) = to {
                    next[hand][q] = carry(m, num_r, den);
                }
            }
            walk.holders[hand].iter_mut().filter(|m| **m != 0).for_each(|m| *m = carry(*m, num_h, den));
        }
        walk.readers = next;
        // a walker at the mark is done either way: its share of the symbol's mass, where the symbol is the mark, is none's
        walk.marked = 0;
        // the phase's gain at the symbol: `log₂ Q`, `Q = den / (num_h · 1)` the factor the joined face gives her face's share of it
        if self.potential && walk.act.is_some() {
            let whole = u128::from(num_h.max(1)) * u128::from(ONE);
            walk.gain += if den >= whole { ratio_code(whole, den) } else { -ratio_code(den, whole) };
            walk.settled += 1;
        }
    }

    /// The walk's own code of the written symbol on `2^(−20)` bits, `−log₂(h/A + R(x))`: a reading of the walk as a receiver.
    pub fn own_code(&self, offer: &Offer, x: usize) -> i64 {
        ratio_code(u128::from((offer.held / self.alphabet as u64 + offer.on(x)).max(1)), u128::from(ONE))
    }

    /// [definition; the formal thread, December 3] **One scan of a region**: from place `first` (the mass on none before it), each
    /// open place's offer and then Bayes's rule across its written symbol. `operands[t]` is `(r̂_t, q̄_t)` and `face(t, c)` her face's
    /// share of symbol `c` at place `t` on `2^(−62)`, before the reader's chart term.
    pub fn scan(&self, exponential: &Exponential, marks: &Landmarks, acts: &[(usize, usize, usize)], operands: &[Vec<i32>], face: &dyn Fn(usize, usize) -> u64, first: usize, keep: bool) -> Scan {
        let mut walk = Walk::default();
        let mut out = Scan::default();
        for t in 0..marks.len() {
            if t < first {
                out.offers.push(Offer { held: ONE, ..Offer::default() });
                out.kept.push(None);
                out.own.push(0);
                continue;
            }
            let (offer, kept) = self.offer(exponential, marks, acts, &mut walk, t, &operands[t], &|c| face(t, c), keep);
            out.own.push(self.own_code(&offer, marks.classes[t]));
            self.settle(marks, &mut walk, &offer, marks.classes[t]);
            out.offers.push(offer);
            out.kept.push(kept);
        }
        out
    }

    /// [definition; the formal thread, December 3, the record's §6] **The rates' return at one open place: every rate is credited at
    /// its own place.** The join hands back two covectors of the joined code of the written symbol `x`: `switch`, at the walkers'
    /// log-odds `log₂(ρ/(1 − ρ))` as the join read them (on `2^(−24)`, bits a bit: the prior less the posterior), and `by_share`, at
    /// each offered symbol's share (`(class, T)` on `2^(−24)`, nats of code a unit of share). The incoming masses are the posterior
    /// the page had settled, read and never trained through, so nothing is passed back along the strand.
    ///
    /// A unit of mass moved from the rest to a reader of symbol `c` moves the code by `K(c) = δ_s (1/ρ + 1/h) + δ_s κ (p(c)/P − 1/ρ) +
    /// (T(c) − Σ_c′ f(c′) T(c′))/ρ` nats (the log-odds, the agreement's weight on the pairing, the share), and a unit sent to the pool
    /// by the pool's own gain (the entering share of it enters at this same place). A choice `m` of a menu with rates `a` and flows
    /// `φ_m` takes `δλ_m = φ_m K_m − a_m Σ_k φ_k K_k` on `2^(−24)`, bits a bit: the record's `(A a_m/Q)(g_m − Σ_k a_k g_k)` with the
    /// rest as its origin. Each choice's flows are summed at their own grain and released once. A bias takes its covector and a
    /// slope takes it times the operand (unreleased, as the fovea's kinds' do); the path into her read is held. The hand's row takes
    /// nothing: both hands of an entry read the same place, so at its own place the hand moves no code.
    ///
    /// Under `own` the walk's own code adds its covector to a choice among reading targets alone ([`WalkerRows::own`]): with `S` a
    /// menu's reading moves and `E_k = −φ_k [the target's symbol is x] ρ′/(ρ q_own)`, `δλ_k += E_k − (a_k/Σ_S a) Σ_S E_j` for `k` in
    /// `S`; an address's digits take it whole (each of their choices reads).
    ///
    /// `g` is the rows' covector in their material's order ([`WalkerRows::material`]).
    pub fn returned(&self, marks: &Landmarks, acts: &[(usize, usize, usize)], t: usize, operand: &[i32], face: &dyn Fn(usize) -> u64, kept: &Kept, offer: &Offer, x: usize, switch: i64, by_share: &[(usize, i64)], g: &mut [i128]) {
        let (rho, held) = (i128::from(kept.mass), i128::from(ONE - kept.mass));
        if rho == 0 {
            return;
        }
        let asked = question_at(acts, t).and_then(|(_, a)| marks.asked(a));
        let dsw = if offer.capped { 0 } else { i128::from(switch) };
        let kappa = i128::from(self.agree.unwrap_or(0));
        let mut tc = vec![0i128; self.alphabet];
        for &(c, v) in by_share.iter().filter(|&&(c, _)| c < self.alphabet) {
            tc[c] += i128::from(v);
        }
        let tbar = div_nearest(kept.by_symbol.iter().map(|&(c, r)| tc[c] * i128::from(r)).sum(), rho);
        // the own comparison's gain a unit of mass on the written symbol, ρ′/q_own on 2^(−24) (over ρ at each release)
        // (under `closes` a hold's flat share is credited where no reader holds the symbol too)
        let own_gain = if self.own && (offer.on(x) != 0 || self.closes) { div_nearest(i128::from(offer.mass) << COVECTOR_BITS, i128::from((offer.held / self.alphabet as u64 + offer.on(x)).max(1))) } else { 0 };
        let reach = |acc: &mut Reach, to: Target, mass: u64| match to {
            Target::Reads(_) | Target::Marks => {
                let c = if let Target::Reads(s) = to { marks.classes[s] } else { self.mark };
                acc.read += u128::from(mass);
                if c < self.alphabet {
                    acc.share += i128::from(mass) * tc[c];
                    if kappa != 0 {
                        acc.paired += u128::from(mass) * u128::from(face(c));
                    }
                }
                if c == x {
                    acc.own += u128::from(mass);
                }
            }
            Target::Pool => acc.pool += u128::from(mass),
            Target::Holds => acc.holds += u128::from(mass),
        };
        let mut reader = vec![[Reach::default(); READER_MOVES]; HANDS * READER_MENUS];
        let mut holder = vec![[Reach::default(); HOLDER_MOVES]; HANDS * NEXT_KINDS];
        self.moves(marks, asked.as_ref(), &kept.rates, t, &kept.readers, &kept.holders, &mut |f: Flow| reach(if f.holder { &mut holder[f.menu][f.mv] } else { &mut reader[f.menu][f.mv] }, f.to, f.mass));
        let (mut entered, mut unit, mut figure, mut edge) = (Reach::default(), [Reach::default(); UNIT_CHOICES], [Reach::default(); FIGURE_CHOICES], [Reach::default(); 2]);
        self.entries(marks, asked.as_ref(), &kept.rates, t, kept.entering, &mut |s, u, address, flow| {
            reach(&mut entered, Target::Reads(s), flow);
            reach(&mut unit[u], Target::Reads(s), flow);
            if let Some((f, e)) = address {
                reach(&mut figure[f], Target::Reads(s), flow);
                reach(&mut edge[e], Target::Reads(s), flow);
            }
        });
        // a choice's joint elasticity on 2^(−24): its flows' mass times K, each sum over one denominator
        let joint = |a: &Reach| -> i128 {
            let read = a.read as i128;
            let mut e = div_nearest(read * dsw, rho) + if held > 0 { div_nearest(read * dsw, held) } else { 0 } + div_nearest(a.share - tbar * read, rho);
            if kappa != 0 {
                let lean = (a.paired / u128::from(kept.pairing.max(1))) as i128 - ((a.read << UNIT_BITS) / kept.mass as u128) as i128;
                e += release(dsw * kappa * lean, UNIT_BITS + FACE_BITS);
            }
            e
        };
        let owned = |a: &Reach| -> i128 { -div_nearest(a.own as i128 * own_gain, rho) };
        let entered_gain = joint(&entered);
        let pooled = |a: &Reach| -> i128 { if kept.pool == 0 { 0 } else { div_nearest(a.pool as i128 * entered_gain, i128::from(kept.pool)) } };
        let w = 2 * self.width;
        let at = ROWS * w;
        let mut rows = [0i128; ROWS];
        // a walker's menus: the joint return over every move, the own comparison among the reading moves
        let menu_back = |accs: &[Reach], rates: &[u64], reading: &[usize], out: &mut [i128]| {
            let es: Vec<i128> = accs.iter().map(|a| joint(a) + pooled(a)).collect();
            let total: i128 = es.iter().sum();
            for (m, slot) in out.iter_mut().enumerate() {
                *slot = es[m] - release(i128::from(rates[m]) * total, UNIT_BITS);
            }
            if own_gain != 0 {
                let share: i128 = reading.iter().map(|&k| i128::from(rates[k])).sum();
                let os: Vec<i128> = accs.iter().map(&owned).collect();
                let sum: i128 = reading.iter().map(|&k| os[k]).sum();
                if share > 0 && sum != 0 {
                    for &k in reading {
                        out[k] += os[k] - div_nearest(i128::from(rates[k]) * sum, share);
                    }
                }
            }
        };
        for (i, accs) in reader.iter().enumerate() {
            let (hand, combo) = (i / READER_MENUS, i % READER_MENUS);
            let mut d = [0i128; READER_MOVES];
            menu_back(accs, &kept.rates.reader[i], &READER_READS, &mut d);
            // under `closes`, the pair of the hold and the mark at their joint share: the mark's mass on the symbol, the hold's spread
            // over the alphabet
            if self.closes && own_gain != 0 {
                let rates = &kept.rates.reader[i];
                let es = [-div_nearest((accs[HOLD].holds as i128).saturating_mul(own_gain), rho * self.alphabet as i128), owned(&accs[TO_MARK])];
                let share = i128::from(rates[HOLD]) + i128::from(rates[TO_MARK]);
                let sum = es[0] + es[1];
                if share > 0 && sum != 0 {
                    for (k, e) in [HOLD, TO_MARK].into_iter().zip(es) {
                        d[k] += e - div_nearest(i128::from(rates[k]) * sum, share);
                    }
                }
            }
            for (m, &v) in d.iter().enumerate().filter(|&(_, &v)| v != 0) {
                g[at + hand * READER_MOVES * NEXT_KINDS + m * NEXT_KINDS + combo % NEXT_KINDS] += v;
                if (combo / NEXT_KINDS) % 2 == 1 {
                    g[at + FIRST_AT + hand * READER_MOVES + m] += v;
                }
                if combo / (2 * NEXT_KINDS) == 1 {
                    g[at + LAST_AT + hand * READER_MOVES + m] += v;
                }
                rows[m] += v;
            }
        }
        for (i, accs) in holder.iter().enumerate() {
            let (hand, kind) = (i / NEXT_KINDS, i % NEXT_KINDS);
            let mut d = [0i128; HOLDER_MOVES];
            menu_back(accs, &kept.rates.holder[i], &HOLDER_READS, &mut d);
            for (m, &v) in d.iter().enumerate().filter(|&(_, &v)| v != 0) {
                g[at + HOLDER_AT + hand * HOLDER_MOVES * NEXT_KINDS + m * NEXT_KINDS + kind] += v;
                rows[READER_MOVES + m] += v;
            }
        }
        // the entering share: its mass enters or stays on none
        let enter = entered_gain - release(i128::from(kept.rates.enter) * entered_gain, UNIT_BITS);
        g[at + ENTER_AT] += enter;
        rows[ENTER_ROW] += enter;
        // an address's digits: each a face over its choices, every choice a reading target
        let mut digit = |accs: &[Reach], rates: &[u64], row: usize, bias: usize, g: &mut [i128]| {
            let es: Vec<i128> = accs.iter().map(|a| joint(a) + owned(a)).collect();
            let total: i128 = es.iter().sum();
            for (i, &e) in es.iter().enumerate() {
                let v = e - release(i128::from(rates[i]) * total, UNIT_BITS);
                g[at + bias + i] += v;
                rows[row + i] += v;
            }
        };
        digit(&unit, &kept.rates.unit, UNIT_ROW, UNIT_AT, g);
        digit(&figure, &kept.rates.figure, FIGURE_ROW, FIGURE_AT, g);
        // the edge's one logit is its last place's against its first
        let es = [joint(&edge[0]) + owned(&edge[0]), joint(&edge[1]) + owned(&edge[1])];
        let last = es[1] - release(i128::from(kept.rates.edge[1]) * (es[0] + es[1]), UNIT_BITS);
        g[at + EDGE_AT] += last;
        rows[EDGE_ROW] += last;
        for (row, &v) in rows.iter().enumerate().filter(|&(_, &v)| v != 0) {
            for (slot, &o) in g[row * w..(row + 1) * w].iter_mut().zip(operand) {
                *slot += v * i128::from(o);
            }
        }
        if self.agree.is_some() {
            g[at + BIASES] += release(dsw * i128::from(kept.agreement), READ_BITS);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field::{Constitution, TowerFace, SHARE_BITS};

    /// The ruler's walk on one drawn passage, as `research/records/receipts/2026-12-02_unfolding/n1_walk_vectors.py` printed it
    /// (`python3 n1_walk_vectors.py > crates/engine/src/field/walkers_ruler.txt`).
    const RULER: &str = include_str!("walkers_ruler.txt");

    fn ruler_lines(name: &str) -> Vec<Vec<&'static str>> {
        RULER.lines().filter_map(|l| l.strip_prefix(name).filter(|rest| rest.starts_with(' '))).map(|rest| rest.split_whitespace().collect()).collect()
    }

    fn ruler_ints(name: &str) -> Vec<Vec<i64>> {
        ruler_lines(name).iter().map(|l| l.iter().map(|w| w.parse().unwrap()).collect()).collect()
    }

    /// A face's shares on `2^(−62)` from its logits on `2^(−16)` bits, as the field's own face forms them.
    fn shares(exponential: &Exponential, logits: &[i64]) -> Vec<u64> {
        let peak = *logits.iter().max().unwrap();
        let masses: Vec<u128> = logits.iter().map(|&z| exponential.below_one(i128::from(z) - i128::from(peak))).collect();
        let total: u128 = masses.iter().sum();
        masses.iter().map(|&m| ((m << UNIT_BITS) / total) as u64).collect()
    }

    fn total(walk: &Walk) -> u128 {
        walk.readers.iter().chain(&walk.holders).flat_map(|v| v.iter()).map(|&m| u128::from(m)).sum::<u128>() + u128::from(walk.marked)
    }

    /// Rates set by hand: a walker steps whatever its next place (`slip`: at a figure's last place it skips to the first ground
    /// ahead instead), the mass on none enters one unit behind at the first figure from the unit's first (`from_last`: from its
    /// last), at its first place (`last_place`: its last), in the forward hand (`backward`: the backward).
    fn planted(alphabet: usize, slip: bool, from_last: bool, last_place: bool, backward: bool) -> WalkerRows {
        let mut rows = WalkerRows::founded(alphabet, 1, 1, 0);
        let bits = |n: i32| n * (1 << FACE_BITS);
        rows.biases = vec![0; BIASES];
        for hand in 0..HANDS {
            for kind in 0..NEXT_KINDS {
                rows.biases[hand * READER_MOVES * NEXT_KINDS + kind] = bits(16);
                rows.biases[HOLDER_AT + hand * HOLDER_MOVES * NEXT_KINDS + kind] = bits(16);
            }
            if slip {
                rows.biases[hand * READER_MOVES * NEXT_KINDS + NEXT_KINDS + 1] = bits(32);
            }
        }
        rows.biases[ENTER_AT] = bits(8);
        rows.biases[HAND_AT] = if backward { bits(-16) } else { bits(16) };
        rows.biases[UNIT_AT + 1] = bits(16);
        rows.biases[FIGURE_AT + if from_last { FIGURES } else { 0 }] = bits(16);
        rows.biases[EDGE_AT] = if last_place { bits(16) } else { bits(-16) };
        rows
    }

    /// The share of the readers' mass on each place's written symbol and the readers' mass, both on `2^(−16)`, under a flat face.
    fn planted_scan(rows: &WalkerRows, classes: &[usize]) -> Vec<(i64, i64)> {
        let exponential = Exponential::new(FACE_BITS);
        let marks = Landmarks::of(classes, rows.mark, rows.ground);
        let flat = ONE / rows.alphabet as u64;
        let scan = rows.scan(&exponential, &marks, &[], &vec![vec![0; 2]; classes.len()], &|_, _| flat, 0, false);
        scan.offers.iter().zip(classes).map(|(o, &x)| (o.shares.iter().find(|&&(c, _)| c == x).map_or(0, |&(_, s)| s), o.rho)).collect()
    }

    /// [definition; the formal thread, December 3] **A planted passage read by hand-set rates**: a forward walker entered at the
    /// first place of the unit behind reads a copy's items one by one; a backward walker entered at that unit's last place reads a
    /// reversal's; a walker whose next place is a figure's last place passes it for the ground (the slip), then reads on; and a
    /// backward walker whose next place is the ground after its unit's first figure goes to the mark and closes its unit. From
    /// the copy's second place the readers hold all but a part in a thousand of the mass, on the written symbol.
    #[test]
    fn a_forward_walker_reads_a_copy_a_backward_walker_a_reversal_and_a_walker_passes_a_figures_last_place_for_the_ground() {
        let near = (1i64 << FACE_BITS) - (1i64 << FACE_BITS) / 1000;
        // a b c d ↵ a b c d
        let copy = planted_scan(&planted(8, false, false, false, false), &[2, 3, 4, 5, 1, 2, 3, 4, 5]);
        // a b c d ↵ d c b a
        let reversal = planted_scan(&planted(8, false, true, true, true), &[2, 3, 4, 5, 1, 5, 4, 3, 2]);
        for t in 6..9 {
            assert!(copy[t].0 >= near && copy[t].1 >= near, "the copy's place {t}: {:?}", copy[t]);
            assert!(reversal[t].0 >= near && reversal[t].1 >= near, "the reversal's place {t}: {:?}", reversal[t]);
        }
        // at the first place of her unit the entry stands on the unit behind's first place (the copy) and last place (the reversal)
        assert!(copy[5].0 >= near && reversal[5].0 >= near, "{:?} {:?}", copy[5], reversal[5]);
        // a b c ␣ d e ↵ a b ␣ d : the walker reads a and b, passes c for the ground and reads d
        let slip = planted_scan(&planted(8, true, false, false, false), &[2, 3, 4, 0, 5, 6, 1, 2, 3, 0, 5]);
        for t in 8..11 {
            assert!(slip[t].0 >= near && slip[t].1 >= near, "the slip's place {t}: {:?}", slip[t]);
        }
        // without the slip the same walker offers c where the ground was written
        let held = planted_scan(&planted(8, false, false, false, false), &[2, 3, 4, 0, 5, 6, 1, 2, 3, 0, 5]);
        assert!(held[9].0 < (1i64 << FACE_BITS) / 1000, "{:?}", held[9]);
        // r ␣ a b c ↵ c b a ↵ : a backward walker entered at the unit behind's last place reads c, b and a; at the ground after
        // its unit's first figure it goes to the mark and offers the line's end, where a step offers the ground
        let passage = [7, 0, 2, 3, 4, 1, 4, 3, 2, 1];
        let mut rows = planted(8, false, true, true, true);
        let open = planted_scan(&rows, &passage);
        rows.biases[READER_MOVES * NEXT_KINDS + TO_MARK * NEXT_KINDS + 2] = 32 << FACE_BITS;
        let closed = planted_scan(&rows, &passage);
        // at the first place of her unit the reader's mass is the entering share, so only the share is held there
        assert!(closed[6].0 >= near, "the reversal's first place in a unit with a first figure: {:?}", closed[6]);
        for t in 7..9 {
            assert!(closed[t].0 >= near && closed[t].1 >= near, "the reversal's place {t} in a unit with a first figure: {:?}", closed[t]);
        }
        assert!(closed[9].0 >= near && closed[9].1 >= near, "the walker at its operand's end closes its unit: {:?}", closed[9]);
        assert!(open[9].0 < (1i64 << FACE_BITS) / 1000, "without the mark's move the same walker offers the ground: {:?}", open[9]);
    }

    /// A passage of five units and rows drawn by a fixed rule, for the reads that hold on any rates.
    fn drawn() -> (WalkerRows, Vec<usize>, Vec<Vec<i32>>, Vec<Vec<u64>>) {
        let exponential = Exponential::new(FACE_BITS);
        let mut seed = 0x2026_1203u64;
        let mut next = move |span: i64| -> i64 {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            ((seed >> u64::BITS / 2) as i64).rem_euclid(2 * span + 1) - span
        };
        let text = "ab cde f\nfed ab c\ncd ab e ff\nab ab cd\nf e d c b";
        let classes: Vec<usize> = text.chars().map(|ch| match ch { ' ' => 0, '\n' => 1, c => c as usize - 'a' as usize + 2 }).collect();
        let mut rows = WalkerRows::founded(8, 3, 1, 0);
        rows.slopes.iter_mut().for_each(|a| *a = next(1 << MATERIAL_BITS) as i32);
        rows.biases.iter_mut().for_each(|b| *b += next(2 << FACE_BITS) as i32);
        let operands = (0..classes.len()).map(|_| (0..6).map(|_| next(1 << FACE_BITS) as i32).collect()).collect();
        let faces = (0..classes.len()).map(|_| shares(&exponential, &(0..8).map(|_| next(3 << FACE_BITS)).collect::<Vec<_>>())).collect();
        (rows, classes, operands, faces)
    }

    /// [definition; the formal thread, December 3] **The masses sum to the unit at every place**, before the symbol and after it:
    /// the walkers' masses never pass the unit (the mass on none is their complement and no flow overdraws it), the readers' mass
    /// by symbol sums to their whole, and after Bayes's rule the readers hold the posterior's share `ρ R(x)/(h P + ρ R(x))` within
    /// a grain a walker. With and without the agreement.
    #[test]
    fn the_masses_sum_to_the_unit_at_every_place_and_bayes_rule_carries_the_posteriors_share() {
        let exponential = Exponential::new(FACE_BITS);
        let (mut rows, classes, operands, faces) = drawn();
        let marks = Landmarks::of(&classes, rows.mark, rows.ground);
        let acts = [(18usize, 29usize, classes.len())];
        for agree in [None, Some(1i32 << (FACE_BITS - 1))] {
            rows.agree = agree;
            let mut walk = Walk::default();
            let mut read = 0;
            for t in 0..classes.len() {
                let (offer, _) = rows.offer(&exponential, &marks, &acts, &mut walk, t, &operands[t], &|c| faces[t][c], false);
                assert!(total(&walk) <= u128::from(ONE), "place {t}");
                assert_eq!(u128::from(walk.none()) + total(&walk), u128::from(ONE));
                assert_eq!(offer.mass + offer.held, ONE);
                assert_eq!(offer.by_symbol.iter().map(|&(_, r)| r).sum::<u64>(), offer.mass);
                assert_eq!(u128::from(offer.mass), walk.readers.iter().flat_map(|v| v.iter()).map(|&m| u128::from(m)).sum::<u128>() + u128::from(walk.marked));
                assert!(offer.shares.iter().map(|&(_, s)| s).sum::<i64>() <= 1 << FACE_BITS);
                let x = classes[t];
                let rx = offer.on(x);
                rows.settle(&marks, &mut walk, &offer, x);
                assert!(total(&walk) <= u128::from(ONE), "place {t} after its symbol");
                assert_eq!(walk.marked, 0, "a walker at the mark is done once the symbol is read");
                if rx != 0 {
                    read += 1;
                    // the posterior's share of the unit, ρ R(x)/(h P + ρ R(x)), as one quotient
                    let (num, den) = (u128::from(offer.mass) * u128::from(rx), u128::from(offer.held) * u128::from(offer.pairing) + u128::from(offer.mass) * u128::from(rx));
                    let want = (num / (den >> UNIT_BITS).max(1)) as i128;
                    // a reader off the passage's first place is none's: the backward hand's at place zero
                    let kept: i128 = walk.readers.iter().flat_map(|v| v.iter()).map(|&m| i128::from(m)).sum();
                    let grain = (t as i128 + 2) << (UNIT_BITS - READ_BITS - FACE_BITS);
                    assert!(kept <= want + grain, "place {t}: {kept} against {want}");
                }
            }
            assert!(read > classes.len() / 2, "the walk read {read} places");
        }
    }

    /// [definition; the formal thread, December 3] **Tables laid from the written places answer as tables laid from the whole
    /// region**: at every open place the offer of a walk over the region's landmarks is, bit for bit, the offer of the same walk
    /// over landmarks laid from the places before it. So a writer lays them as it writes.
    #[test]
    fn landmarks_laid_from_the_written_places_answer_as_the_regions() {
        let exponential = Exponential::new(FACE_BITS);
        let (rows, classes, operands, faces) = drawn();
        let whole = Landmarks::of(&classes, rows.mark, rows.ground);
        let acts = [(18usize, 29usize, classes.len())];
        let (mut a, mut b) = (Walk::default(), Walk::default());
        for t in 0..classes.len() {
            let prefix = Landmarks::of(&classes[..t], rows.mark, rows.ground);
            let (oa, ka) = rows.offer(&exponential, &whole, &acts, &mut a, t, &operands[t], &|c| faces[t][c], true);
            let (ob, kb) = rows.offer(&exponential, &prefix, &acts, &mut b, t, &operands[t], &|c| faces[t][c], true);
            assert_eq!(oa, ob, "place {t}");
            assert_eq!(ka, kb, "place {t}");
            rows.settle(&whole, &mut a, &oa, classes[t]);
            rows.settle(&prefix, &mut b, &ob, classes[t]);
            assert_eq!(a, b, "place {t} after its symbol");
        }
    }

    /// The rows' text round-trips, with and without its declared words, and a line of another length is refused.
    #[test]
    fn the_rows_text_round_trips() {
        let (mut rows, ..) = drawn();
        for (agree, own) in [(None, false), (Some(-77), true)] {
            (rows.agree, rows.own) = (agree, own);
            let text = rows.to_text();
            let mut lines = text.lines();
            let head = lines.next().unwrap();
            assert_eq!(WalkerRows::from_text(head, &mut lines).unwrap(), rows);
            assert_eq!(rows.with_material(&rows.material()).unwrap(), rows);
        }
        let text = rows.to_text().replacen(" 0 ", " ", 1);
        let mut lines = text.lines();
        let head = lines.next().unwrap();
        assert!(WalkerRows::from_text(head, &mut lines).is_err());
        (rows.own, rows.closes) = (true, true);
        let text = rows.to_text();
        let mut lines = text.lines();
        assert_eq!(WalkerRows::from_text(lines.next().unwrap(), &mut lines).unwrap(), rows, "the close's word round-trips");
        let text = rows.to_text().replacen(" own", "", 1);
        let mut lines = text.lines();
        assert!(WalkerRows::from_text(lines.next().unwrap(), &mut lines).is_err(), "the close with no own comparison is refused");
    }

    /// [definition; the formal thread, December 3, guess N1x] **The close credits the mark against the hold and nothing else**: with
    /// `closes` beside `own`, the return differs from the return without it only at a reader menu's hold and mark (every other entry
    /// bit for bit, with the two moves' slopes over her read), within each menu the two differences cancel to a grain (the pair's share
    /// is held), and summed over the places where the mark is written the mark's bias takes a descent (a negative covector) and the
    /// hold's the opposite. Against the ruler: `the_scan_and_its_return_stand_within_a_grain_of_the_rulers`.
    #[test]
    fn the_close_credits_the_mark_against_the_hold_at_their_joint_share() {
        let exponential = Exponential::new(FACE_BITS);
        let (mut rows, classes, operands, faces) = drawn();
        rows.own = true;
        let closing = WalkerRows { closes: true, ..rows.clone() };
        let marks = Landmarks::of(&classes, rows.mark, rows.ground);
        let acts = [(18usize, 29usize, classes.len())];
        let (mut walk, mut at_mark) = (Walk::default(), [0i128; 2]);
        let pair = |hand: usize, m: usize, k: usize| hand * READER_MOVES * NEXT_KINDS + m * NEXT_KINDS + k;
        for t in 0..classes.len() {
            let x = classes[t];
            let (offer, kept) = rows.offer(&exponential, &marks, &acts, &mut walk, t, &operands[t], &|c| faces[t][c], true);
            rows.settle(&marks, &mut walk, &offer, x);
            if offer.mass == 0 {
                continue;
            }
            let (_, switch, by_share) = joined(&offer, &faces[t], x);
            let (mut g, mut gc) = (vec![0i128; rows.len()], vec![0i128; rows.len()]);
            rows.returned(&marks, &acts, t, &operands[t], &|c| faces[t][c], kept.as_ref().unwrap(), &offer, x, switch, &by_share, &mut g);
            closing.returned(&marks, &acts, t, &operands[t], &|c| faces[t][c], kept.as_ref().unwrap(), &offer, x, switch, &by_share, &mut gc);
            let at = ROWS * 2 * rows.width;
            let mut touched = vec![false; rows.len()];
            for hand in 0..HANDS {
                for k in 0..NEXT_KINDS {
                    let (h, m) = (at + pair(hand, HOLD, k), at + pair(hand, TO_MARK, k));
                    let (dh, dm) = (gc[h] - g[h], gc[m] - g[m]);
                    assert!((dh + dm).abs() <= 2, "place {t}: the pair's differences cancel ({dh} and {dm})");
                    (touched[h], touched[m]) = (true, true);
                    if x == rows.mark {
                        at_mark[0] += dh;
                        at_mark[1] += dm;
                    }
                }
                for m in [HOLD, TO_MARK] {
                    touched[at + FIRST_AT + hand * READER_MOVES + m] = true;
                    touched[at + LAST_AT + hand * READER_MOVES + m] = true;
                }
            }
            for m in [HOLD, TO_MARK] {
                touched[m * 2 * rows.width..(m + 1) * 2 * rows.width].fill(true);
            }
            for i in (0..rows.len()).filter(|&i| !touched[i]) {
                assert_eq!(gc[i], g[i], "place {t}: entry {i} moves only under the hold or the mark");
            }
        }
        assert!(at_mark[1] < 0 && at_mark[0] > 0, "where the mark is written its move descends against the hold: {at_mark:?}");
    }

    /// The joined code of the written symbol in bits from an offer, `−log₂ p(x) (h + ρ R(x)/P)`, with the covectors the join
    /// hands back: the switch's `ρ − β` and each offered symbol's `β (p(c) R(c)/P − [c = x]) ρ/R(c)`, both on `2^(−24)`.
    #[allow(clippy::disallowed_types, clippy::float_arithmetic, reason = "a ruler's code and covectors, read on the host as floats")]
    fn joined(offer: &Offer, face: &[u64], x: usize) -> (f64, i64, Vec<(usize, i64)>) {
        let unit = |v: u64| v as f64 / ONE as f64;
        let (rho, h, p, rx) = (unit(offer.mass), unit(offer.held), unit(offer.pairing), unit(offer.on(x)));
        if offer.mass == 0 {
            return (-unit(face[x]).log2(), 0, Vec::new());
        }
        let q = h + rho * rx / p;
        let beta = rho * rx / p / q;
        let grain = f64::from(1u32 << COVECTOR_BITS);
        let by_share = offer.by_symbol.iter().map(|&(c, r)| (c, (beta * (unit(face[c]) * unit(r) / p - f64::from(u8::from(c == x))) * rho / unit(r) * grain).round() as i64)).collect();
        (-(unit(face[x]) * q).log2(), ((rho - beta) * grain).round() as i64, by_share)
    }

    /// [measurement; the formal thread, December 3] **The scan and its return against the float ruler** (`n1_walk.py` run by
    /// `n1_walk_vectors.py` on a drawn passage, rates, reads and faces; `handed`, `mark`, `local`, `own given`, and `closes`). The rows are founded from
    /// the ruler's rates' text at a share of one. At each place of her act the readers' mass and its share on the written symbol
    /// stand within `2^(−16)` of the ruler's, and the joined code and the walk's own code within `2^(−16)` bits, with the
    /// agreement's weight at zero and at 0.4 (the own code at zero alone; under the agreement the move to the mark is shut on both
    /// sides, the ruler's agreement not renormalizing the mark's mass). The return summed over the act's places stands within
    /// `2^(−16)` of the ruler's descent's covector (bits a bit) at every bias, at the agreement's weight and at every slope over her
    /// read, with `closes` at the readers' biases and slopes (the ruler's `closed` lines), and with `potential` (the ruler's
    /// `potential intensive`) the reads at each place and the return at every bias and the walkers' and entering share's slopes
    /// (`potential` and `potentiated`). The grain is the conversion's: the ruler's rates arrive in three decimals of a natural logarithm and stand here on
    /// `2^(−16)` bits. As read on December 3 the worst differences were 2.4 millionths at a mass, 7.2 millionths of a bit at a code
    /// and 3.5 millionths at a covector's entry.
    #[test]
    #[allow(clippy::disallowed_types, clippy::float_arithmetic, reason = "a ruler's numbers are read on the host as floats")]
    fn the_scan_and_its_return_stand_within_a_grain_of_the_rulers() {
        let exponential = Exponential::new(FACE_BITS);
        let classes: Vec<usize> = ruler_ints("classes")[0].iter().map(|&c| c as usize).collect();
        let (a, alphabet, width) = (ruler_ints("act")[0][0] as usize, ruler_ints("alphabet")[0][0] as usize, ruler_ints("width")[0][0] as usize);
        let rates = RULER.lines().skip_while(|l| !l.starts_with("walk-rates")).take_while(|l| !l.starts_with("want")).collect::<Vec<_>>().join("\n");
        let mut rows = WalkerRows::founded_from(&rates, alphabet, 1, 0, "1", None).unwrap();
        (rows.agree, rows.own) = (Some(0), true);
        let marks = Landmarks::of(&classes, 1, 0);
        let n = classes.len();
        let mut operands = vec![vec![0i32; 2 * width]; n];
        let mut faces = vec![Vec::new(); n];
        for (j, (r, z)) in ruler_ints("read").iter().zip(ruler_ints("logits")).enumerate() {
            operands[a + j][..width].iter_mut().zip(r).for_each(|(o, &v)| *o = v as i32);
            faces[a + j] = shares(&exponential, &z);
        }
        let acts = [(0usize, a, n)];
        let floats = |name: &str| -> Vec<Vec<f64>> { ruler_lines(name).iter().map(|l| l.iter().map(|w| w.parse().unwrap()).collect()).collect() };
        let unit = |v: u64| v as f64 / ONE as f64;
        let (mass_grain, code_grain) = (1.0 / f64::from(1u32 << FACE_BITS), 1.0 / f64::from(1u32 << FACE_BITS));
        let mut worst = [0f64; 3];
        // the same rates with the move to the mark shut, for the reads under the agreement: the ruler's agreement leaves the mass at
        // the mark out and does not renormalize it (its masses then sum past one, at κ = 0 too), where the walk weighs the mark's
        // walkers with the other readers; with the move shut the two say the same
        let mut shut = rows.clone();
        for hand in 0..HANDS {
            for kind in 0..NEXT_KINDS {
                shut.biases[(hand * READER_MOVES + TO_MARK) * NEXT_KINDS + kind] = -(i32::from(i8::MAX) << FACE_BITS);
            }
        }
        for (name, kappa) in [("want", None), ("agreed", Some((0.4 * f64::from(1u32 << FACE_BITS)).round() as i32))] {
            let rows = if kappa.is_some() { &mut shut } else { &mut rows };
            rows.agree = kappa;
            let scan = rows.scan(&exponential, &marks, &acts, &operands, &|t, c| faces[t][c], a, false);
            for (j, want) in floats(name).iter().enumerate() {
                let (t, offer) = (a + j, &scan.offers[a + j]);
                let got = [unit(offer.mass), unit(offer.on(classes[t])) / unit(offer.mass), joined(offer, &faces[t], classes[t]).0, scan.own[t] as f64 / f64::from(1u32 << READ_BITS)];
                // under the agreement the ruler's own code reads the readers' mass on the symbol before the agreement and the rest
                // after it; the walk's reads both after it, the masses the symbol meets, so the two are held together at κ = 0 alone
                for (i, (g, w)) in got.iter().zip(want).enumerate().filter(|&(i, _)| i < 3 || kappa.is_none()) {
                    worst[i / 2] = worst[i / 2].max((g - w).abs());
                    assert!((g - w).abs() <= if i < 2 { mass_grain } else { code_grain }, "{name} place {t} reading {i}: {g} against the ruler's {w}");
                }
            }
        }
        // the return, summed over her act's places, against the ruler's descent
        let returned = |rows: &WalkerRows| -> Vec<i128> {
            let scan = rows.scan(&exponential, &marks, &acts, &operands, &|t, c| faces[t][c], a, true);
            let mut g = vec![0i128; rows.len()];
            for t in a..n {
                let (_, switch, by_share) = joined(&scan.offers[t], &faces[t], classes[t]);
                rows.returned(&marks, &acts, t, &operands[t], &|c| faces[t][c], scan.kept[t].as_ref().unwrap(), &scan.offers[t], classes[t], switch, &by_share, &mut g);
            }
            g
        };
        rows.agree = None;
        let mut g = returned(&rows);
        // the agreement's weight at zero, read with the move to the mark shut
        shut.agree = Some(0);
        g.push(*returned(&shut).last().unwrap());
        let covector = |name: &str| -> Vec<f64> { RULER.lines().filter_map(|l| l.strip_prefix("covector ")).filter_map(|l| l.strip_prefix(name)).filter(|l| l.starts_with(' ')).flat_map(|l| l.split_whitespace().map(|w| w.parse().unwrap())).collect() };
        let at = ROWS * 2 * width;
        let bias_grain = f64::from(1u32 << COVECTOR_BITS);
        let mut read = 0;
        for (name, first) in [("cA", 0), ("cAs", FIRST_AT), ("cAe", LAST_AT), ("cS", HOLDER_AT), ("b_ent", ENTER_AT), ("b_dir", HAND_AT), ("b_unit", UNIT_AT), ("b_fig", FIGURE_AT), ("b_edge", EDGE_AT), ("kappa", BIASES)] {
            for (i, want) in covector(name).iter().enumerate() {
                let got = g[at + first + i] as f64 / bias_grain;
                worst[2] = worst[2].max((got - want).abs());
                assert!((got - want).abs() <= code_grain, "the covector at {name}[{i}]: {got} against the ruler's {want}");
                read += usize::from(want.abs() > code_grain);
            }
        }
        for (name, row) in [("WA", 0), ("WS", READER_MOVES), ("w_ent", ENTER_ROW), ("w_dir", HAND_ROW), ("W_unit", UNIT_ROW), ("W_fig", FIGURE_ROW), ("w_edge", EDGE_ROW)] {
            for (i, want) in covector(name).iter().enumerate() {
                let got = g[(row + i / width) * 2 * width + i % width] as f64 / bias_grain / f64::from(1u32 << FACE_BITS);
                worst[2] = worst[2].max((got - want).abs());
                assert!((got - want).abs() <= code_grain, "the covector at {name}[{i}]: {got} against the ruler's {want}");
                read += usize::from(want.abs() > code_grain);
            }
        }
        // with the close and the same rates: the own comparison credits the pair of the hold and the mark at their joint share
        let gc = returned(&WalkerRows { closes: true, ..rows.clone() });
        let closed = |name: &str| -> Vec<f64> { RULER.lines().filter_map(|l| l.strip_prefix("closed ")).filter_map(|l| l.strip_prefix(name)).filter(|l| l.starts_with(' ')).flat_map(|l| l.split_whitespace().map(|w| w.parse().unwrap())).collect() };
        let mut moved = 0;
        for (name, first) in [("cA", 0), ("cAs", FIRST_AT), ("cAe", LAST_AT)] {
            for (i, want) in closed(name).iter().enumerate() {
                let got = gc[at + first + i] as f64 / bias_grain;
                worst[2] = worst[2].max((got - want).abs());
                assert!((got - want).abs() <= code_grain, "the closed covector at {name}[{i}]: {got} against the ruler's {want}");
                moved += usize::from((gc[at + first + i] - g[at + first + i]).abs() as f64 / bias_grain > code_grain);
            }
        }
        for (i, want) in closed("WA").iter().enumerate() {
            let got = gc[(i / width) * 2 * width + i % width] as f64 / bias_grain / f64::from(1u32 << FACE_BITS);
            worst[2] = worst[2].max((got - want).abs());
            assert!((got - want).abs() <= code_grain, "the closed covector at WA[{i}]: {got} against the ruler's {want}");
        }
        assert!(moved > 4, "the close moves {moved} of the readers' biases over the grain");
        // with the chemical potential and the same rates: the reads at each place of her act and the return
        let potent = WalkerRows { potential: true, ..rows.clone() };
        let scan = potent.scan(&exponential, &marks, &acts, &operands, &|t, c| faces[t][c], a, false);
        let mut shifted = 0;
        for (j, (want, plain)) in floats("potential").iter().zip(floats("want")).enumerate() {
            let (t, offer) = (a + j, &scan.offers[a + j]);
            let got = [unit(offer.mass), unit(offer.on(classes[t])) / unit(offer.mass), joined(offer, &faces[t], classes[t]).0, scan.own[t] as f64 / f64::from(1u32 << READ_BITS)];
            for (i, (g, w)) in got.iter().zip(want).enumerate() {
                worst[i / 2] = worst[i / 2].max((g - w).abs());
                assert!((g - w).abs() <= if i < 2 { mass_grain } else { code_grain }, "potential place {t} reading {i}: {g} against the ruler's {w}");
            }
            shifted += usize::from((want[0] - plain[0]).abs() > 16.0 * mass_grain);
        }
        assert!(shifted > 6, "the potential moves the readers' mass at {shifted} places over the grain");
        let gp = returned(&potent);
        let potentiated = |name: &str| -> Vec<f64> { RULER.lines().filter_map(|l| l.strip_prefix("potentiated ")).filter_map(|l| l.strip_prefix(name)).filter(|l| l.starts_with(' ')).flat_map(|l| l.split_whitespace().map(|w| w.parse().unwrap())).collect() };
        for (name, first) in [("cA", 0), ("cAs", FIRST_AT), ("cAe", LAST_AT), ("cS", HOLDER_AT), ("b_ent", ENTER_AT)] {
            for (i, want) in potentiated(name).iter().enumerate() {
                let got = gp[at + first + i] as f64 / bias_grain;
                worst[2] = worst[2].max((got - want).abs());
                assert!((got - want).abs() <= code_grain, "the covector under the potential at {name}[{i}]: {got} against the ruler's {want}");
            }
        }
        for (name, row) in [("WA", 0), ("WS", READER_MOVES), ("w_ent", ENTER_ROW)] {
            for (i, want) in potentiated(name).iter().enumerate() {
                let got = gp[(row + i / width) * 2 * width + i % width] as f64 / bias_grain / f64::from(1u32 << FACE_BITS);
                worst[2] = worst[2].max((got - want).abs());
                assert!((got - want).abs() <= code_grain, "the covector under the potential at {name}[{i}]: {got} against the ruler's {want}");
            }
        }
        assert!(read > 60, "{read} entries of the ruler's covector stand over the grain");
        println!("the worst differences from the ruler: masses {:.3e}, codes {:.3e} bits, covectors {:.3e}", worst[0], worst[1], worst[2]);
    }

    /// A face from logits on `2^(−16)` bits, as the field forms its own.
    fn face_of(exponential: &Exponential, logits: &[i64]) -> TowerFace {
        let peak = *logits.iter().max().unwrap();
        let masses: Vec<u128> = logits.iter().map(|&z| exponential.below_one(i128::from(z) - i128::from(peak))).collect();
        let total = masses.iter().sum();
        TowerFace { masses, total }
    }

    /// [definition; the formal thread, December 3; Lean `HolonicsResearch.HNN.WalkerJoin`] **The voted join's identities at the
    /// engine's grains** ([`Constitution::voted_terms`]), at a mass of nothing, a quarter, a half and a grain under one:
    /// - a reader that says nothing (every symbol at one share) leaves her face within a grain a symbol (`voted_silent`), and a
    ///   reader that names no symbol leaves it as it stands;
    /// - a lone walker joins as in the plain mixture, `rel((2^16 − ρ) p(u) + ρ [u = y], 16)`, bit for bit (`voted_lone`);
    /// - no symbol's mass stands under `rel((2^16 − ρ) p(u), 16)` (`voted_floor`), and a symbol the reader does not offer holds
    ///   that mass, so its code is her face's with `−log₂(1 − ρ)` added within a grain a symbol of the face (`voted_astray_code`).
    #[test]
    fn a_silent_reader_leaves_her_face_a_lone_walker_joins_as_the_mixture_and_an_astray_reader_costs_its_mass() {
        let exponential = Exponential::new(FACE_BITS);
        let a = 8usize;
        let one = 1i64 << FACE_BITS;
        let whole = 1u128 << SHARE_BITS;
        let hers = face_of(&exponential, &[0, -70_000, 31_000, -200_000, 12_345, -1, -655_360, 99_999]);
        let own: Vec<u128> = hers.masses.iter().map(|&m| (m << UNIT_BITS) / hers.total).collect();
        let floor = |r: i64, u: usize| release(i128::from(one - r) * own[u] as i128, FACE_BITS) as u128;
        assert!(Constitution::voted_terms(&hers, &[], one / 2).is_none(), "a reader that names no symbol leaves her face as it stands");
        for r in [0, one / 4, one / 2, one - 1] {
            // silent
            let silent: Vec<(usize, u128)> = (0..a).map(|u| (u, whole / a as u128)).collect();
            let vote = Constitution::voted_terms(&hers, &silent, r).unwrap();
            for u in 0..a {
                assert!(vote.face.masses[u].abs_diff(own[u]) <= 1, "a silent reader at ρ = {r}, symbol {u}: {} against her {}", vote.face.masses[u], own[u]);
            }
            // lone
            for y in [0usize, 3, 6] {
                let vote = Constitution::voted_terms(&hers, &[(y, whole)], r).unwrap();
                for u in 0..a {
                    let mixture = (release(i128::from(one - r) * own[u] as i128 + if u == y { i128::from(r) << UNIT_BITS } else { 0 }, FACE_BITS) as u128).max(1);
                    assert_eq!(vote.face.masses[u], mixture, "a lone walker on {y} at ρ = {r}, symbol {u}");
                }
            }
            // a reader of three symbols that names all of its share: the floor everywhere, the astray symbols at it
            let offered = [(1usize, whole / 2), (3, whole / 4), (6, whole / 4)];
            let vote = Constitution::voted_terms(&hers, &offered, r).unwrap();
            for u in 0..a {
                assert!(vote.face.masses[u] >= floor(r, u), "the floor at ρ = {r}, symbol {u}");
                if offered.iter().all(|&(c, _)| c != u) {
                    assert_eq!(vote.face.masses[u], floor(r, u).max(1), "an astray symbol {u} at ρ = {r}");
                    if r < one - 1 {
                        let cost = ratio_code((one - r) as u128, one as u128);
                        assert!((vote.face.code(u) - hers.code(u) - cost).abs() <= a as i64, "an astray symbol {u} at ρ = {r}: {} against {} and {cost}", vote.face.code(u), hers.code(u));
                    }
                }
            }
            // a reader that leaves a part of its share unnamed: the floor still
            let partial = [(1usize, whole / 3), (4, whole / 5)];
            let vote = Constitution::voted_terms(&hers, &partial, r).unwrap();
            assert!((0..a).all(|u| vote.face.masses[u] >= floor(r, u)), "the floor at ρ = {r} under a part unnamed");
        }
    }

    /// [measurement; the formal thread, December 3] **The voted join's return against the differences of its code**
    /// ([`crate::face::Vote::returned`]): a step of `2^(−6)` of a bit at one of her logits or at the walkers' log-odds, or of
    /// `2^(−6)` of the walkers' face moved from one offered symbol to another, moves the written symbol's code by the return's
    /// covector times the step, within a part in fifty and four grains of the code. The symbol is one the walkers offer, then one
    /// they do not.
    #[test]
    fn the_voted_joins_return_is_the_slope_of_its_code() {
        let exponential = Exponential::new(FACE_BITS);
        let places = 6u32;
        let logits = [0i64, -70_000, 31_000, -200_000, 12_345, -1, -155_360, 99_999];
        let whole = 1u128 << SHARE_BITS;
        let offered = vec![(1usize, whole / 2), (3, whole / 4), (6, whole / 8)];
        let rho_of = |l: i64| release(i128::from(shares(&exponential, &[0, l])[1]), UNIT_BITS - FACE_BITS) as i64;
        let odds = -40_000i64;
        let code = |z: &[i64], f: &[(usize, u128)], l: i64, x: usize| Constitution::voted_terms(&face_of(&exponential, z), f, rho_of(l)).unwrap().face.code(x);
        let near = |got: i128, want: i128, what: &str| assert!((got - want).abs() <= want.abs() / 50 + 4, "{what}: the code moved {got} against the return's {want}");
        for x in [3usize, 4] {
            let back = Constitution::voted_terms(&face_of(&exponential, &logits), &offered, rho_of(odds)).unwrap().returned(x);
            // the code's difference across two steps, on 2^(−20) bits, from a covector on 2^(−24) bits a bit
            let across = |d: i64| release(i128::from(d) << (FACE_BITS + 1 - places), COVECTOR_BITS + FACE_BITS - READ_BITS);
            for u in 0..logits.len() {
                let (mut up, mut down) = (logits, logits);
                up[u] += 1 << (FACE_BITS - places);
                down[u] -= 1 << (FACE_BITS - places);
                near(i128::from(code(&up, &offered, odds, x) - code(&down, &offered, odds, x)), across(back.dz[u]), &format!("her logit {u} at the symbol {x}"));
            }
            let step = 1i64 << (FACE_BITS - places);
            near(i128::from(code(&logits, &offered, odds + step, x) - code(&logits, &offered, odds - step, x)), across(back.switch), &format!("the log-odds at the symbol {x}"));
            let t = |c: usize| i128::from(back.by_share.iter().find(|&&(u, _)| u == c).unwrap().1);
            for (from, to) in [(0usize, 1usize), (1, 2), (2, 0)] {
                let moved = |sign: bool| -> Vec<(usize, u128)> {
                    let d = whole >> places;
                    offered.iter().enumerate().map(|(i, &(c, v))| (c, if (i == to) == sign && (i == to || i == from) { v + d } else if i == to || i == from { v - d } else { v })).collect()
                };
                // nats on 2^(−24) a unit of share, across two steps of 2^(−6), read in bits on 2^(−20)
                let want = div_nearest((t(offered[to].0) - t(offered[from].0)) << (LN2_BITS + 1 - places - (COVECTOR_BITS - READ_BITS)), ln2_face());
                near(i128::from(code(&logits, &moved(true), odds, x) - code(&logits, &moved(false), odds, x)), want, &format!("a share moved from {} to {} at the symbol {x}", offered[from].0, offered[to].0));
            }
        }
    }

    /// [measurement; the formal thread, December 3] **The return against a finite difference of the place's joined code**, the
    /// incoming masses held: at places of the drawn passage, a step of one entry of the rows (a bias of each menu and each digit,
    /// a slope, the agreement's weight, which stands at a half here) moves the joined code by the return's covector times the
    /// step, within a part in fifty of the larger and `2^(−11)` bits a bit (the exponential's grain over twice the step).
    #[test]
    #[allow(clippy::disallowed_types, clippy::float_arithmetic, reason = "a finite difference of a code, read on the host as floats")]
    fn the_return_is_the_slope_of_the_places_joined_code_with_the_incoming_masses_held() {
        let exponential = Exponential::new(FACE_BITS);
        let (mut rows, classes, operands, faces) = drawn();
        rows.agree = Some(1 << (FACE_BITS - 1));
        // slopes a sixteenth of the drawn ones: the menus stay open enough for a step to move them
        rows.slopes.iter_mut().for_each(|a| *a /= 16);
        let marks = Landmarks::of(&classes, rows.mark, rows.ground);
        let acts = [(18usize, 29usize, classes.len())];
        let w = 2 * rows.width;
        // a step of 2^(−6) of a bit at a bias and of a slope's unit: the agreement's exponent stands on the exponential's grain,
        // 2^(−16) of a bit, so a code read across two such steps holds its slope to that grain over twice the step
        let places = 6u32;
        let entries = [TO_MARK * NEXT_KINDS, (READER_MOVES + TO_MARK) * NEXT_KINDS + 2, FIRST_AT + TO_MARK, LAST_AT + READER_MOVES + TO_MARK, 0, NEXT_KINDS + 1, 2 * NEXT_KINDS + 2, READER_MOVES * NEXT_KINDS + 3 * NEXT_KINDS, FIRST_AT + 1, LAST_AT + READER_MOVES, HOLDER_AT + NEXT_KINDS, HOLDER_AT + HOLDER_MOVES * NEXT_KINDS + 2 * NEXT_KINDS + 2, ENTER_AT, UNIT_AT, UNIT_AT + 1, UNIT_AT + ANY_UNIT, UNIT_AT + ANY_PLACE, FIGURE_AT, FIGURE_AT + FIGURES, FIGURE_AT + 2 * FIGURES, EDGE_AT, BIASES];
        let mut walk = Walk::default();
        let (mut read, mut moved) = (0, 0);
        for t in 0..classes.len() {
            let x = classes[t];
            let before = walk.clone();
            let (offer, kept) = rows.offer(&exponential, &marks, &acts, &mut walk, t, &operands[t], &|c| faces[t][c], true);
            rows.settle(&marks, &mut walk, &offer, x);
            if t % 5 != 4 || offer.mass == 0 {
                continue;
            }
            let (_, switch, by_share) = joined(&offer, &faces[t], x);
            let mut g = vec![0i128; rows.len()];
            rows.returned(&marks, &acts, t, &operands[t], &|c| faces[t][c], kept.as_ref().unwrap(), &offer, x, switch, &by_share, &mut g);
            let code = |material: &[i32]| -> f64 {
                let stepped = rows.with_material(material).unwrap();
                let mut from = before.clone();
                joined(&stepped.offer(&exponential, &marks, &acts, &mut from, t, &operands[t], &|c| faces[t][c], false).0, &faces[t], x).0
            };
            let material = rows.material();
            // each named bias, the agreement's weight, and one slope a row
            let slopes = (0..ROWS).map(|row| (row * w + (row + t) % w, 1i32 << (MATERIAL_BITS - places), f64::from(1u32 << MATERIAL_BITS)));
            for (i, step, grain) in entries.iter().map(|&e| (ROWS * w + e, 1i32 << (FACE_BITS - places), f64::from(1u32 << FACE_BITS))).chain(slopes) {
                let (mut up, mut down) = (material.clone(), material.clone());
                up[i] += step;
                down[i] -= step;
                let slope = (code(&up) - code(&down)) / (2.0 * f64::from(step) / grain);
                let got = g[i] as f64 / f64::from(1u32 << COVECTOR_BITS) / if i < ROWS * w { f64::from(1u32 << FACE_BITS) } else { 1.0 };
                let grain = slope.abs().max(got.abs()) / 50.0 + 1.0 / f64::from(1u32 << (FACE_BITS + 1 - places));
                assert!((slope - got).abs() <= grain, "place {t} entry {i}: the return {got} against the code's slope {slope}");
                read += 1;
                moved += usize::from(slope.abs() > 1.0 / f64::from(1u32 << (FACE_BITS / 2)));
            }
        }
        assert!(moved > read / 10 && read > 200, "{moved} of {read} steps moved the code");
    }

    /// [definition; the formal thread, December 3, the record's §11.5] **An entry founded through the kinds reads their log-weights**:
    /// founded under `entries kinds K`, an entry's row over her read gives, at any read, the ruler's logit over the kinds' log-weights
    /// in bits, `b/ln 2 + Σ_k share · w_k/ln 2 · ℓ_k(r̂)` with `ℓ_k` the fovea's own ([`FoveaRows::kind_terms`]), within the grains its
    /// two roundings leave (each kind's term released once by the fovea, each coefficient once by the founding).
    #[test]
    #[allow(clippy::disallowed_types, clippy::float_arithmetic, reason = "the ruler's logit, read on the host as a float")]
    fn an_entry_founded_through_the_kinds_reads_their_log_weights() {
        let width = 4;
        let mut seed = 0x2026_1203_0517u64;
        let mut next = move |span: i64| -> i64 {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            ((seed >> (u64::BITS / 2)) as i64).rem_euclid(2 * span + 1) - span
        };
        let mut f = FoveaRows::founded(8, width);
        f.mirror = true;
        let mut f = f.with_prior(2).unwrap().with_weigh().unwrap();
        let (k, w) = (f.kinds(), f.slope_width());
        for (i, v) in f.weigh.iter_mut().enumerate() {
            *v = if i < k * w { next(1 << (MATERIAL_BITS - 2)) as i32 } else { next(1 << FACE_BITS) as i32 };
        }
        let draw = |n: usize, next: &mut dyn FnMut(i64) -> i64| (0..n).map(|_| format!("{:.6}", next(1 << (FACE_BITS + 4)) as f64 / f64::from(1u32 << (FACE_BITS + 4)))).collect::<Vec<_>>().join(" ");
        let zeros = |n: usize| vec!["0"; n].join(" ");
        let (w_ent, b_ent) = (draw(k, &mut next), draw(1, &mut next));
        let text = format!(
            "walk-rates D {width} scale 0.5 entries kinds {k}\nWA {}\nWS {}\ncA {}\ncAs {}\ncAe {}\ncS {}\nw_ent {w_ent}\nb_ent {b_ent}\nw_dir {}\nb_dir 2\nW_unit {}\nb_unit {}\nW_fig {}\nb_fig {}\nw_edge {}\nb_edge 0\n",
            zeros(READER_MOVES * width), zeros(HOLDER_MOVES * width), zeros(READER_MOVES * NEXT_KINDS), zeros(READER_MOVES), zeros(READER_MOVES), zeros(HOLDER_MOVES * NEXT_KINDS),
            draw(k, &mut next), draw(UNIT_CHOICES * k, &mut next), zeros(UNIT_CHOICES), draw(FIGURE_CHOICES * k, &mut next), zeros(FIGURE_CHOICES), draw(k, &mut next),
        );
        let share = "0.75";
        let rows = WalkerRows::founded_from(&text, 8, 1, 0, share, Some(&f)).unwrap();
        let assert_kinds = WalkerRows::founded_from(&text.replace(&format!("kinds {k}"), &format!("kinds {}", k + 1)), 8, 1, 0, share, Some(&f));
        assert!(assert_kinds.is_err(), "entries through another count of kinds than the fovea's are refused");
        let numbers = |line: &str| -> Vec<f64> { line.split_whitespace().map(|v| v.parse().unwrap()).collect() };
        let (wk, b) = (numbers(&w_ent), numbers(&b_ent)[0]);
        let ln2 = std::f64::consts::LN_2;
        let row = 2 * width;
        let one = f64::from(1u32 << FACE_BITS);
        for _ in 0..64 {
            let read: Vec<i32> = (0..width).map(|_| next(1 << FACE_BITS) as i32).collect();
            let mut operand = read.clone();
            operand.resize(row, 0);
            let sum: i128 = rows.slopes[ENTER_ROW * row..(ENTER_ROW + 1) * row].iter().zip(&operand).map(|(&a, &r)| i128::from(a) * i128::from(r)).sum();
            let got = (release(sum, MATERIAL_BITS) + i128::from(rows.biases[ENTER_AT])) as f64;
            let terms = f.kind_terms(&read, None);
            let want = b / ln2 * one + wk.iter().zip(&terms).map(|(&c, &t)| 0.75 * c / ln2 * t as f64).sum::<f64>();
            let grain = 4.0 + wk.iter().map(|c| 0.75 * c.abs() / ln2).sum::<f64>();
            assert!((got - want).abs() <= grain, "an entry's logit {got} against the ruler's {want} at {read:?}");
        }
    }
}
