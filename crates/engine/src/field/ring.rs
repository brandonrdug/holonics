//! [definition; the Opus lead's order of December 3 (R1, `formal/r1/ORDER.md`, fixed 19:36 UTC), the geometry record §9 and §10, the
//! attention record of December 3; `agent-inferred` in its grains and its founding] **The ring: a closure on rings coprime to the radix,
//! over every place of every region.** A figure is a maximal run of places off the boundary chart's ground inside a unit (the scan of
//! the fovea's figures): a numeral in a chain, a word in prose. For each ring `q` of [`RINGS`] the open figure carries a density over
//! `ℤ/q`, reset at a ground place or a unit's mark, and at every other place stepped by the swing `x ↦ b·x + d`:
//!
//! ```text
//! step      M(u) = Σ_b β(b) Σ_s P(s) [u = b s]        P′(r) = Σ_u M(u) K_c(r − u)        (a permutation, then the symbol's kernel)
//! stride    β = softmax₂(⟨a_b, r̂⟩ + c_b) over the units of ℤ/q, read at the figure's first place and held through the figure
//! kernel    K_c = softmax₂(k_c) over ℤ/q, the written symbol's pivot density (no digit's value is handed in)
//! stores    S₁ … S₄: each unit's last four closed figures' densities (the ring's density at a figure's edge), uniform where none
//! address   α, β′, γ = softmax₂(⟨a, r̂⟩ + c) over the four stores, read with the stride: the first operand, the second, the operator
//! predict   Q = Σ_o w_o T_o(A, B),  A = Σ α_i S_i,  B = Σ β′_j S_j,  w_o = Σ_k γ_k π_o(class of S_k's last place),
//!           T_o[x][y] = softmax₂(t_o[x][y]) over ℤ/q,  π = softmax₂(ops_c) over the operator slots (uniform for a missing store)
//! join      at a compared place, z(a) = log₂(1 − g + g 2^L(a)),  L(a) = Σ_q log₂(q ⟨P_a, Q⟩),  g = σ₂(⟨w_g, r̂⟩ + b_g),  P_a after a
//!           (for the ground or the mark, its density as it stands: the close),  her face p′(a) ∝ p(a) 2^z(a)
//! ```
//!
//! [definition; the Opus lead's order of December 4 (R2, `formal/r2/ORDER_R2.md`, fixed 02:43 UTC)] **The check one place ahead.** Where
//! the rows hold the `located` symbols `S` (the menu's pivots) and the `ahead` head, the join weighs a figure that closes one place
//! after the candidate:
//!
//! ```text
//! two       P_ac = K_c ⋆ perm(P_a),  L(ac) = Σ_q log₂(q ⟨P_ac, Q⟩)          (a, c in S: the figure stepped by a, then by c, on each ring)
//! ahead     r1(a) = log₂ mean_(c in S) 2^L(ac) for a in S, zero for every other symbol and for the ground and the mark
//! weights   (open, g0, g1) = softmax₂(0, h0, h1),  h0 the gate's head,  h1 = ⟨w1, r̂⟩ + c1,  open = 1 − g0 − g1 at the density's grain
//! join      z(a) = log₂(open + g0 2^L(a) + g1 2^r1(a))
//! ```
//!
//! Where `g1` reads zero at a place the place takes the join above unchanged (`g = σ₂(h0)`), bit for bit: a shut ahead head is R1d's law.
//!
//! Founded at zero every kernel and every table is uniform, so `⟨P_a, Q⟩ = 1/q` and `z = 0` at every place: the joined face is her
//! face, bit for bit. The ruler's fit is what moves it.
//!
//! The arithmetic. Densities are words on `2^(−30)` ([`DENSITY_BITS`]); a logit is in bits on the faces' `2^(−16)`; a slope over her read
//! `r̂` (on `2^(−16)`) is on the material's `2^(−24)`, released once a head. Every sum of products is carried at the products' grain and
//! released once to its density's. A covector is on `2^(−24)` ([`COVECTOR_BITS`]) a unit of what it is the covector of; a slope's is the
//! row's covector times the operand, on `2^(−40)`, as the walkers' are.
//!
//! What it could repeat: a calculator or a hand-written grammar standing in for learning (the lessons' first failure). What differs:
//! the rings and their periods are the gene, and every quantity that says what a symbol is worth, which radix a figure is read in,
//! which figures are a record's operands and what an operator does is a located row, founded at zero or from a ruler's fit and moved
//! only by deposition from the place's own comparison; and the stores are a balance over the passage (a figure's density enters at
//! its close and leaves four figures later or at its unit's end), read through one port, addressed by place and never by content.

use crate::field::{div_nearest, face_code, ln2_face, log2_face, log2_reading_at, refuse, release, Exponential, Result, TowerError, TowerFace, COVECTOR_BITS, FACE_BITS, LN2_BITS, MATERIAL_BITS, MOVE_BITS, UNIT_BITS};

/// [definition; the Opus lead's order of 19:23 UTC] The rings' periods: pairwise coprime, their lcm 9,009, ring 3 read as ring 9 taken
/// modulo three. Seven and thirteen tell a word's letters apart where ring 9 only translates (`10 ≡ 1`). The gene.
pub const RINGS: [usize; 4] = [7, 9, 11, 13];
/// The longest ring, the carrier of a ring's covector on the stack (the rings stand ascending).
const LONGEST: usize = RINGS[RINGS.len() - 1];
/// The stores a unit keeps: its last four closed figures.
pub const STORES: usize = 4;
/// The operator slots `T_o` stands for, each class's operator a density over them.
pub const SLOTS: usize = 4;
/// The grain of a density, `2^(−30)`: the moves' grain, at which a turn's phasor and a rate are carried.
pub const DENSITY_BITS: u32 = MOVE_BITS;
const ONE: u64 = 1 << DENSITY_BITS;

/// The units of `ℤ/q`, ascending: the strides a ring's face is over.
pub fn units(q: usize) -> Vec<usize> {
    let gcd = |mut a: usize, mut b: usize| {
        while b != 0 {
            (a, b) = (b, a % b);
        }
        a
    };
    (1..q).filter(|&b| gcd(b, q) == 1).collect()
}

/// The heads read over her read: each ring's stride (one a unit), then the three addresses over the stores, then the gate.
pub fn heads() -> usize {
    RINGS.iter().map(|&q| units(q).len()).sum::<usize>() + 3 * STORES + 1
}

fn ring_sum() -> usize {
    RINGS.iter().sum()
}

fn cube_sum() -> usize {
    RINGS.iter().map(|&q| q * q * q).sum()
}

/// [definition; the Opus lead's order of December 3 (R1)] **The ring's rows.** A declared part of the constitution, written
/// `ring A D mark M ground G` then its kernels', its operators', its tables', its slopes' and its biases' lines, laid last in the
/// material in that order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RingRows {
    pub alphabet: usize,
    /// Her read's width `D`.
    pub width: usize,
    /// The unit's mark (for text the line end): it parts the passage into units and empties the stores.
    pub mark: usize,
    /// The ground (for text the space): it parts a unit into figures.
    pub ground: usize,
    /// Each symbol's kernel over each ring, `[A][Σq]` on `2^(−16)` bits.
    pub kernels: Vec<i32>,
    /// Each symbol's operator over the slots, `[A][SLOTS]` on `2^(−16)` bits.
    pub ops: Vec<i32>,
    /// The tables, for each ring and slot `[q][q][q]` (two inputs, then the output) on `2^(−16)` bits, ring by ring.
    pub tables: Vec<i32>,
    /// The heads' slopes over her read, `[heads()][D]` on `2^(−24)`.
    pub slopes: Vec<i32>,
    /// The heads' biases, `[heads()]` on `2^(−16)` bits.
    pub biases: Vec<i32>,
    /// [the Opus lead's order of December 4 (R2)] The symbols the check one place ahead sums its next symbol over (the menu's located
    /// pivots), ascending; empty where the rows hold no ahead head.
    pub located: Vec<usize>,
    /// The ahead head's slopes over her read `[D]` on `2^(−24)`, then its bias on `2^(−16)` bits; empty where none.
    pub ahead: Vec<i32>,
    /// [the Opus thread's order of December 4 (the write-back, arm A)] The encodings that write the ring into the medium: `E_w` then
    /// `E_q`, each `[Σq][D]` on `2^(−24)` (a ring's residues, ring by ring, each a row over the medium's width); empty where the ring
    /// joins her face instead.
    pub write: Vec<i32>,
    /// [the Opus thread's order of December 4, 04:46 UTC (arm A2)] Whether the encodings write each density's news over its flat part,
    /// `q (P − P₀)` a ring (`P₀` flat for a closed figure, the prediction from flat stores for `Q`), in place of the density itself: a
    /// figure that closes flat, or whose prediction is the flat stores', writes zero. The text's line is `news` in place of `write`.
    pub news: bool,
    /// [the Opus thread's order of December 4, 05:13 UTC (arm A3)] Whether the ring's own rows are held at their founding: its return
    /// writes into the two encodings alone, so its kernels, tables, operators and heads stand as founded (a kernel founded flat stays flat,
    /// and only the figures it locates write). The text's line is `news held` or `write held`.
    pub held: bool,
    /// [the Opus thread's order of December 4, 06:38 UTC (arm B′)] Whether `E_w` takes its covector from its consumers alone: at the
    /// places where a figure closes, the medium's covector at the sources is read from a second return of the passage with her face's
    /// comparison withheld at every closing place ([`RingRows::withheld_at_closes`]), so `E_w` takes only what the later places' faces
    /// send back through the medium; `E_q` takes the pass's own. One second return withholds every closing place at once, so a closure's
    /// rows take nothing from a later closing place's own face either (`agent-inferred`: a return a closing place costs a reverse each).
    /// The text's line carries `consumers` after `news` or `write` (and `held`).
    pub consumers: bool,
    /// [the Opus thread's order of December 4, 07:25 UTC (arm B2)] Whether the closures alone write: no figure's prediction goes into the
    /// medium at its open places and `E_q` takes no covector (it stands as founded). Reason (the order's): `E_q`'s deposit is drawn by
    /// the same place's face by construction, and it grew beside `E_w` in every arm whose copies fell. The text's line carries `closes`
    /// after the words before it.
    pub closes_only: bool,
    /// [the Opus thread's order of December 4, 07:45 UTC (arm B3)] Where the rows are held, whether the heads are freed: the stride heads,
    /// the addresses and the gate (the [`heads`] rows' slopes and biases) take their covector through the figures' return while the kernels,
    /// the tables and the operators stand as founded. Under `consumers closes` the only covector reaching them is the closures' from the
    /// second return, so the heads learn to open a figure as the later places need its closure. The text's line carries `heads` after
    /// `held`.
    pub heads_free: bool,
}

/// Where each block stands in the rows' material.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RingOffsets {
    pub kernels: usize,
    pub ops: usize,
    pub tables: usize,
    pub slopes: usize,
    pub biases: usize,
    /// The ahead head's slopes and bias (as long as `write` where the rows hold none).
    pub ahead: usize,
    /// [arm A] The write-back's encodings `E_w` then `E_q` (as long as `end` where the rows hold none).
    pub write: usize,
    pub end: usize,
}

impl RingOffsets {
    pub fn of(alphabet: usize, width: usize, ahead: bool) -> Self {
        Self::with(alphabet, width, ahead, false)
    }

    pub fn with(alphabet: usize, width: usize, ahead: bool, write: bool) -> Self {
        let kernels = 0;
        let ops = kernels + alphabet * ring_sum();
        let tables = ops + alphabet * SLOTS;
        let slopes = tables + SLOTS * cube_sum();
        let biases = slopes + heads() * width;
        let at = biases + heads();
        let wr = at + if ahead { width + 1 } else { 0 };
        Self { kernels, ops, tables, slopes, biases, ahead: at, write: wr, end: wr + if write { 2 * ring_sum() * width } else { 0 } }
    }
}

/// A ring's head indices: where its stride heads begin, and where each ring's kernels and tables begin.
fn ring_starts() -> ([usize; 4], [usize; 4], [usize; 4]) {
    let (mut stride, mut kern, mut table) = ([0; 4], [0; 4], [0; 4]);
    let (mut s, mut k, mut t) = (0, 0, 0);
    for (i, &q) in RINGS.iter().enumerate() {
        (stride[i], kern[i], table[i]) = (s, k, t);
        s += units(q).len();
        k += q;
        t += SLOTS * q * q * q;
    }
    (stride, kern, table)
}

fn address_head(which: usize, store: usize) -> usize {
    RINGS.iter().map(|&q| units(q).len()).sum::<usize>() + which * STORES + store
}

fn gate_head() -> usize {
    heads() - 1
}

/// A density from its logits (on `2^(−16)` bits) by the field's exponential, on `2^(−30)` (the floor; it sums to one at most).
fn softmax2(exp: &Exponential, logits: &[i64]) -> Vec<u64> {
    let peak = logits.iter().copied().max().unwrap_or(0);
    let masses: Vec<u128> = logits.iter().map(|&z| exp.below_one(i128::from(z) - i128::from(peak))).collect();
    let total: u128 = masses.iter().sum::<u128>().max(1);
    masses.iter().map(|&m| ((m << DENSITY_BITS) / total) as u64).collect()
}

/// A density's covector at its logits from its covector at its entries (both on `2^(−24)`): `ln 2 · K(e) (dK(e) − Σ_d K(d) dK(d))`.
fn softmax2_back(dens: &[u64], dk: &[i128], ln2: i128) -> Vec<i128> {
    let mean = release(dens.iter().zip(dk).map(|(&k, &d)| i128::from(k) * d).sum::<i128>(), DENSITY_BITS);
    dens.iter().zip(dk).map(|(&k, &d)| release(ln2 * release(i128::from(k) * (d - mean), DENSITY_BITS), LN2_BITS)).collect()
}

/// `σ₂(ℓ) = 2^ℓ/(1 + 2^ℓ)` on `2^(−30)`, `ℓ` on `2^(−16)` bits.
fn sigmoid2(exp: &Exponential, l: i64) -> u64 {
    let m = exp.below_one(-i128::from(l.unsigned_abs())); // 2^(−|ℓ|) on 2^(−62)
    let one = 1u128 << UNIT_BITS;
    let g = if l <= 0 { (m << DENSITY_BITS) / (one + m) } else { (one << DENSITY_BITS) / (one + m) };
    g as u64
}

/// [definition; the Opus lead's amendment of 20:22 UTC] **The closure against its foil**: with weight `g` the figure is a record's answer
/// whose last symbol `a` closes it (the ratio `2^L`), with `1 − g` it stays open (the ratio one), so `z = log₂(1 − g + g 2^L)` on
/// `2^(−16)` bits, with `r = g 2^L/m` (its slope in `L`) and `s = (2^L − 1)/m` (its slope in `g`) on `2^(−30)`, `m = 1 − g + g 2^L`.
/// For `L > 0` it is read as `L + log₂(g + (1 − g) 2^(−L))`, so the exponential stays under one. At `L = 0` it is zero exactly: a check
/// that reads nothing moves nothing, and a check that reads wrongly costs at most `log₂ 1/(1 − g)`.
fn closure(exp: &Exponential, g: u64, l: i64) -> (i64, i128, i128) {
    let one = 1u128 << UNIT_BITS;
    let g62 = u128::from(g) << (UNIT_BITS - DENSITY_BITS);
    let e = exp.below_one(-i128::from(l.unsigned_abs())); // 2^(−|L|) on 2^(−62)
    let ge = (g62 * e) >> UNIT_BITS;
    let ce = ((one - g62) * e) >> UNIT_BITS;
    let (z, m, num_r, num_s) = if l <= 0 {
        // m = 1 − g + g 2^L, all under one
        let m = (one - g62 + ge).max(1);
        (log2_face(m, FACE_BITS) as i64, m, ge as i128, e as i128 - one as i128)
    } else {
        // m′ = g + (1 − g) 2^(−L) = m 2^(−L): r = g/m′, s = (1 − 2^(−L))/m′
        let m = (g62 + ce).max(1);
        (l + log2_face(m, FACE_BITS) as i64, m, g62 as i128, one as i128 - e as i128)
    };
    let r = (num_r << DENSITY_BITS) / m as i128;
    let s = (num_s << DENSITY_BITS) / m as i128;
    (z, r, s)
}

/// [definition; the Opus lead's order of December 4 (R2)] **The join with the check one place ahead**: `z = log₂(open + g0 2^L0 + g1 2^r1)`
/// on `2^(−16)` bits, read as `M + log₂(open 2^(−M) + g0 2^(L0 − M) + g1 2^(r1 − M))` with `M = max(0, L0, r1)` so every exponential stays
/// under one; with its slopes on `2^(−30)`, `s0 = ∂z/∂L0 = g0 2^L0/m` and `s1 = ∂z/∂r1 = g1 2^r1/m` (`m` the sum), whence in the heads'
/// logits `∂z/∂h0 = s0 − g0` and `∂z/∂h1 = s1 − g1` (a bit of `z` a bit of logit, before the logit's `ln 2`). At `L0 = r1 = 0` it is zero
/// exactly: the three weights sum to one at the density's grain.
fn ahead_closure(exp: &Exponential, open: u64, g0: u64, g1: u64, l0: i64, r1: i64) -> (i64, i128, i128) {
    let top = l0.max(r1).max(0);
    let term = |g: u64, x: i64| {
        let e = if x == top { 1u128 << UNIT_BITS } else { exp.below_one(i128::from(x - top)) }; // 2^(x − M) on 2^(−62)
        ((u128::from(g) << (UNIT_BITS - DENSITY_BITS)) * e) >> UNIT_BITS
    };
    let (t_open, t0, t1) = (term(open, 0), term(g0, l0), term(g1, r1));
    let m = (t_open + t0 + t1).max(1);
    let z = top + log2_face(m, FACE_BITS) as i64;
    (z, ((t0 as i128) << DENSITY_BITS) / m as i128, ((t1 as i128) << DENSITY_BITS) / m as i128)
}

/// A head's logit from her read: `release(⟨slopes, r̂⟩, 24) + bias`, on `2^(−16)` bits.
fn head_logit(slopes: &[i32], bias: i32, read: &[i32]) -> i64 {
    let dot: i128 = slopes.iter().zip(read).map(|(&w, &r)| i128::from(w) * i128::from(r)).sum();
    (release(dot, MATERIAL_BITS) + i128::from(bias)) as i64
}

/// The permutation of a density by a stride's face: `M(u) = Σ_b β(b) Σ_s P(s) [u = b s mod q]`, on `2^(−30)`.
fn permuted(p: &[u64], beta: &[u64], strides: &[usize], q: usize) -> Vec<u64> {
    let mut m = vec![0u128; q];
    for (&b, &w) in strides.iter().zip(beta) {
        for (s, &ps) in p.iter().enumerate() {
            m[(b * s) % q] += u128::from(w) * u128::from(ps);
        }
    }
    m.iter().map(|&v| release(v as i128, DENSITY_BITS) as u64).collect()
}

/// The circular convolution `P′(r) = Σ_u M(u) K(r − u)`, on `2^(−30)`.
fn convolved(m: &[u64], k: &[u64], q: usize) -> Vec<u64> {
    let mut out = vec![0u128; q];
    for (u, &mu) in m.iter().enumerate().filter(|&(_, &v)| v != 0) {
        for (d, &kd) in k.iter().enumerate() {
            out[(u + d) % q] += u128::from(mu) * u128::from(kd);
        }
    }
    out.iter().map(|&v| release(v as i128, DENSITY_BITS) as u64).collect()
}

/// `C(d) = Σ_u M(u) Q(u + d)`, on `2^(−30)`: a candidate's inner product with `Q` after its kernel is `⟨K_a, C⟩`.
fn correlated(m: &[u64], qd: &[u64], q: usize) -> Vec<u64> {
    let mut out = vec![0u128; q];
    for (u, &mu) in m.iter().enumerate().filter(|&(_, &v)| v != 0) {
        for (d, slot) in out.iter_mut().enumerate() {
            *slot += u128::from(mu) * u128::from(qd[(u + d) % q]);
        }
    }
    out.iter().map(|&v| release(v as i128, DENSITY_BITS) as u64).collect()
}

fn inner(a: &[u64], b: &[u64]) -> u128 {
    a.iter().zip(b).map(|(&x, &y)| u128::from(x) * u128::from(y)).sum()
}

fn uniform(q: usize) -> Vec<u64> {
    vec![ONE / q as u64; q]
}

fn delta0(q: usize) -> Vec<u64> {
    let mut v = vec![0u64; q];
    v[0] = ONE;
    v
}

/// The rows read as densities once a scan: each symbol's kernel on each ring, each class's operator, each table row. Every place and
/// figure reads them, so they are formed once (a realization: every bit as the rows give it).
#[derive(Clone, Debug, Default)]
pub struct RingRead {
    /// `[A][ring][q]`.
    kernels: Vec<Vec<Vec<u64>>>,
    /// `[A][SLOTS]`.
    ops: Vec<Vec<u64>>,
    /// `[ring][SLOTS][q·q][q]`.
    tables: Vec<Vec<Vec<Vec<u64>>>>,
    /// Each kernel's sum `[A][ring]`, and whether every entry of it is one value (a uniform kernel reads `L = 0` exactly).
    ksum: Vec<[u128; 4]>,
    kflat: Vec<[bool; 4]>,
}

/// One ring's prediction for a figure: the inputs mixed from the stores, the slots' weights, `Q`.
#[derive(Clone, Debug, Default)]
struct Predicted {
    a: Vec<u64>,
    b: Vec<u64>,
    /// Each slot's output before its weight, `Q_o(r) = Σ_xy A(x) B(y) T_o[x][y](r)`.
    slot_q: Vec<Vec<u64>>,
    q: Vec<u64>,
    /// [A2] The prediction from flat stores (the same weights, every store uniform), where the ring writes news; empty otherwise.
    q0: Vec<u64>,
}

/// A figure: where it opens (and its places), the heads read at its first place, the stores it was read against, and each ring's
/// densities after each of its places.
#[derive(Clone, Debug, Default)]
pub struct Figure {
    pub start: usize,
    /// Its places (none for a figure the reader opened at a compared place where the written symbol closed instead: a phantom).
    pub places: Vec<usize>,
    /// The stride's face per ring, the three addresses, and the slots' weights.
    stride: Vec<Vec<u64>>,
    alpha: Vec<u64>,
    beta2: Vec<u64>,
    gamma: Vec<u64>,
    weights: Vec<u64>,
    /// Each store's slots' density (uniform where the store is missing) and the class indexing it.
    store_pi: Vec<(Option<usize>, Vec<u64>)>,
    /// The stores read: for each store, the figure it is (`None` where missing).
    stores: Vec<Option<usize>>,
    predicted: Vec<Predicted>,
    /// Each ring's density after each place, `[place][ring]`.
    after: Vec<Vec<Vec<u64>>>,
}

impl Figure {
    /// Its density as it closes, per ring (`δ₀` where it has no place).
    fn closed(&self) -> Vec<Vec<u64>> {
        self.after.last().cloned().unwrap_or_else(|| RINGS.iter().map(|&q| delta0(q)).collect())
    }
}

/// A compared place's read: the figure it stands in or opens, her face, the gate, each candidate's term, the joined face.
#[derive(Clone, Debug)]
pub struct Compared {
    pub t: usize,
    /// The figure whose density stands before `t` (open), or the figure that opens at `t` (its first place, or a phantom).
    figure: usize,
    opens: bool,
    gate: u64,
    /// `L(a) = Σ_q log₂(q ⟨P_a, Q⟩)` on `2^(−16)` bits, each candidate's (zero where it reads no figure).
    pub terms: Vec<i64>,
    /// Each candidate's inner product per ring, on `2^(−60)`.
    inners: Vec<[u128; 4]>,
    /// [R2] The check one place ahead, where the rows hold it and its weight is not zero at this place.
    ahead: Option<Ahead>,
    pub joined: TowerFace,
}

/// [the Opus lead's order of December 4 (R2)] A compared place's check one place ahead.
#[derive(Clone, Debug)]
struct Ahead {
    /// The three weights `(open, g0, g1)` on `2^(−30)`, `open = 1 − g0 − g1`.
    open: u64,
    g0: u64,
    g1: u64,
    /// `r1(a)` for every candidate on `2^(−16)` bits (zero off the located symbols).
    r1: Vec<i64>,
    /// `L(ac)` for each located pair (`a` major) on `2^(−16)` bits.
    pair: Vec<i64>,
    /// Each pair's inner product per ring, on `2^(−60)`.
    inners: Vec<[u128; 4]>,
}

/// The scan of one region.
#[derive(Clone, Debug, Default)]
pub struct RingScan {
    pub read: RingRead,
    pub figures: Vec<Figure>,
    pub compared: Vec<Compared>,
    /// Each place's compared read, where it has one.
    by_place: Vec<Option<usize>>,
}

/// [the Opus thread's order of December 4 (the write-back, arm A)] **What the ring writes into the medium** of one region read by two
/// streams: its scan (the figures, their densities, stores and predictions), the read each figure opened with (the medium at the place
/// before its first place, with what the ring wrote there, read as her read is), the places where a figure closed, and each place's
/// source on the known site and on the open site (`D` wide on `2^(−16)`, zero where none).
#[derive(Clone, Debug, Default)]
pub struct Written {
    pub scan: RingScan,
    pub reads: Vec<Vec<i32>>,
    pub closes: Vec<(usize, usize)>,
    pub known: Vec<Option<Vec<i64>>>,
    pub open: Vec<Option<Vec<i64>>>,
}

impl RingScan {
    /// The joined face at place `t`, where it is compared.
    pub fn joined_at(&self, t: usize) -> Option<&TowerFace> {
        self.by_place.get(t).copied().flatten().map(|i| &self.compared[i].joined)
    }
}

impl RingRows {
    /// The rows founded at zero: every kernel, table and operator uniform, every head at zero (her face, bit for bit).
    pub fn founded(alphabet: usize, width: usize, mark: usize, ground: usize) -> Result<Self> {
        if mark >= alphabet || ground >= alphabet || mark == ground || width == 0 {
            return refuse("ring: a mark or a ground that is no class of the alphabet, the two alike, or no read");
        }
        let off = RingOffsets::of(alphabet, width, false);
        Ok(Self {
            alphabet,
            width,
            mark,
            ground,
            kernels: vec![0; off.ops - off.kernels],
            ops: vec![0; off.tables - off.ops],
            tables: vec![0; off.slopes - off.tables],
            slopes: vec![0; off.biases - off.slopes],
            biases: vec![0; off.end - off.biases],
            located: Vec::new(),
            ahead: Vec::new(),
            write: Vec::new(),
            news: false,
            held: false,
            consumers: false,
            closes_only: false,
            heads_free: false,
        })
    }

    /// [arm A] These rows writing the ring into the medium: `E_w` then `E_q`, `2 Σq D` entries. Refused at another length.
    pub fn with_write(mut self, write: Vec<i32>) -> Result<Self> {
        if write.len() != 2 * ring_sum() * self.width {
            return refuse("ring: a write-back that is not two encodings of the rings' residues over her read's width");
        }
        self.write = write;
        Ok(self)
    }

    /// [arm A] Whether the ring writes into the medium (and joins no face).
    pub fn writes(&self) -> bool {
        !self.write.is_empty()
    }

    /// [the Opus lead's order of December 4 (R2)] These rows with the check one place ahead: the located symbols and the ahead head (its
    /// slopes over her read, then its bias). Refused where a located symbol is no class, the ground or the mark, or the head is not her
    /// read's width and one.
    pub fn with_ahead(mut self, located: Vec<usize>, ahead: Vec<i32>) -> Result<Self> {
        let mut sorted = located.clone();
        sorted.sort_unstable();
        sorted.dedup();
        if located.is_empty() || sorted != located || located.iter().any(|&c| c >= self.alphabet || c == self.mark || c == self.ground) || ahead.len() != self.width + 1 {
            return refuse("ring: located symbols that are not ascending classes off the ground and the mark, or an ahead head not her read's width and one");
        }
        self.located = located;
        self.ahead = ahead;
        Ok(self)
    }

    pub fn offsets(&self) -> RingOffsets {
        RingOffsets::with(self.alphabet, self.width, !self.ahead.is_empty(), !self.write.is_empty())
    }

    /// The rows' length in the material.
    pub fn len(&self) -> usize {
        self.offsets().end
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// The rows in the material's order.
    pub fn material(&self) -> Vec<i32> {
        [&self.kernels[..], &self.ops, &self.tables, &self.slopes, &self.biases, &self.ahead, &self.write].concat()
    }

    /// The rows set from the material's order.
    pub fn set_material(&mut self, m: &[i32]) -> Result<()> {
        let off = self.offsets();
        if m.len() != off.end {
            return refuse("ring: a material that is not the rows' length");
        }
        self.kernels.copy_from_slice(&m[off.kernels..off.ops]);
        self.ops.copy_from_slice(&m[off.ops..off.tables]);
        self.tables.copy_from_slice(&m[off.tables..off.slopes]);
        self.slopes.copy_from_slice(&m[off.slopes..off.biases]);
        self.biases.copy_from_slice(&m[off.biases..off.ahead]);
        self.ahead.copy_from_slice(&m[off.ahead..off.write]);
        self.write.copy_from_slice(&m[off.write..off.end]);
        Ok(())
    }

    /// The text: `ring A D mark M ground G`, then the kernels', the operators', the tables', the slopes' and the biases' lines, and where
    /// the rows hold the check one place ahead, `located` and its symbols, then `ahead` and the head's slopes and bias.
    pub fn to_text(&self) -> String {
        let line = |v: &[i32]| v.iter().map(i32::to_string).collect::<Vec<_>>().join(" ");
        let mut out = format!(
            "ring {} {} mark {} ground {}\n{}\n{}\n{}\n{}\n{}",
            self.alphabet,
            self.width,
            self.mark,
            self.ground,
            line(&self.kernels),
            line(&self.ops),
            line(&self.tables),
            line(&self.slopes),
            line(&self.biases)
        );
        if !self.ahead.is_empty() {
            out.push_str(&format!("\nlocated {}\nahead {}", self.located.iter().map(usize::to_string).collect::<Vec<_>>().join(" "), line(&self.ahead)));
        }
        if !self.write.is_empty() {
            out.push_str(&format!("\n{}{}{}{}{} {}", if self.news { "news" } else { "write" }, if self.held { " held" } else { "" }, if self.heads_free { " heads" } else { "" }, if self.consumers { " consumers" } else { "" }, if self.closes_only { " closes" } else { "" }, line(&self.write)));
        }
        out
    }

    /// The rows from their text ([`RingRows::to_text`]).
    pub fn from_text<'a>(head: &str, lines: &mut std::iter::Peekable<impl Iterator<Item = &'a str>>) -> Result<Self> {
        const BAD: &str = "ring: a head that is not `ring A D mark M ground G`, or a line that is not integers of its block's length";
        let words: Vec<&str> = head.split_whitespace().collect();
        let number = |i: usize| words.get(i).and_then(|w| w.parse::<usize>().ok()).ok_or(TowerError::Refused(BAD));
        if words.len() != 7 || words[0] != "ring" || words[3] != "mark" || words[5] != "ground" {
            return refuse(BAD);
        }
        let mut out = Self::founded(number(1)?, number(2)?, number(4)?, number(6)?)?;
        for block in [&mut out.kernels, &mut out.ops, &mut out.tables, &mut out.slopes, &mut out.biases] {
            let row: Vec<i32> = lines.next().ok_or(TowerError::Refused(BAD))?.split_whitespace().map(|w| w.parse::<i32>().map_err(|_| TowerError::Refused(BAD))).collect::<Result<_>>()?;
            if row.len() != block.len() {
                return refuse(BAD);
            }
            *block = row;
        }
        // [R2] the check one place ahead, where its two lines follow
        if let Some(l) = lines.peek().copied().filter(|l| l.starts_with("located ")) {
            lines.next();
            const AHEAD: &str = "ring: a `located` line that is not classes, or no `ahead` line of integers after it";
            let located: Vec<usize> = l.split_whitespace().skip(1).map(|w| w.parse::<usize>().map_err(|_| TowerError::Refused(AHEAD))).collect::<Result<_>>()?;
            let a = lines.next().filter(|l| l.starts_with("ahead ")).ok_or(TowerError::Refused(AHEAD))?;
            let ahead: Vec<i32> = a.split_whitespace().skip(1).map(|w| w.parse::<i32>().map_err(|_| TowerError::Refused(AHEAD))).collect::<Result<_>>()?;
            out = out.with_ahead(located, ahead)?;
        }
        // [arm A] the write-back's encodings, where their line follows
        if let Some(l) = lines.peek().copied().filter(|l| l.starts_with("write ") || l.starts_with("news ")) {
            lines.next();
            let words: Vec<&str> = l.split_whitespace().collect();
            let held = words.get(1) == Some(&"held");
            let heads_free = held && words.get(2) == Some(&"heads");
            let at = 1 + usize::from(held) + usize::from(heads_free);
            let consumers = words.get(at) == Some(&"consumers");
            let closes_only = words.get(at + usize::from(consumers)) == Some(&"closes");
            let write: Vec<i32> = words[at + usize::from(consumers) + usize::from(closes_only)..].iter().map(|w| w.parse::<i32>().map_err(|_| TowerError::Refused("ring: a `write` line that is not integers"))).collect::<Result<_>>()?;
            out = out.with_write(write)?;
            out.news = l.starts_with("news ");
            out.held = held;
            out.consumers = consumers;
            out.closes_only = closes_only;
            out.heads_free = heads_free;
        }
        Ok(out)
    }

    /// The rows as densities ([`RingRead`]).
    pub fn read(&self, exp: &Exponential) -> RingRead {
        let (_, kern, table) = ring_starts();
        let dens = |v: &[i32]| softmax2(exp, &v.iter().map(|&x| i64::from(x)).collect::<Vec<_>>());
        let kernels: Vec<Vec<Vec<u64>>> = (0..self.alphabet).map(|c| RINGS.iter().enumerate().map(|(ring, &q)| dens(&self.kernels[c * ring_sum() + kern[ring]..c * ring_sum() + kern[ring] + q])).collect()).collect();
        let ops = (0..self.alphabet).map(|c| dens(&self.ops[c * SLOTS..(c + 1) * SLOTS])).collect();
        let tables = RINGS
            .iter()
            .enumerate()
            .map(|(ring, &q)| (0..SLOTS).map(|o| (0..q * q).map(|xy| { let b = table[ring] + o * q * q * q + xy * q; dens(&self.tables[b..b + q]) }).collect()).collect())
            .collect();
        let kernels: Vec<Vec<Vec<u64>>> = kernels;
        let ksum = kernels.iter().map(|k| std::array::from_fn(|ring| k[ring].iter().map(|&x| u128::from(x)).sum())).collect();
        let kflat = kernels.iter().map(|k| std::array::from_fn(|ring| k[ring].iter().all(|&x| x == k[ring][0]))).collect();
        RingRead { kernels, ops, tables, ksum, kflat }
    }

    fn head(&self, h: usize, read: &[i32]) -> i64 {
        head_logit(&self.slopes[h * self.width..(h + 1) * self.width], self.biases[h], read)
    }

    /// [R2] The ahead head's logit from her read.
    fn ahead_logit(&self, read: &[i32]) -> i64 {
        head_logit(&self.ahead[..self.width], self.ahead[self.width], read)
    }

    /// [R2] The check one place ahead at a compared place whose figure's permuted densities are `ms`: each located pair's `L(ac)` (the
    /// figure stepped by `a`, then by `c`, on every ring) and each located candidate's `r1(a) = log₂ mean_c 2^L(ac)`.
    fn ahead_read(&self, exp: &Exponential, rd: &RingRead, fig: &Figure, ms: &[Vec<u64>], g0: u64, g1: u64) -> Ahead {
        let located = &self.located;
        let n = located.len();
        let mut pair = vec![0i64; n * n];
        let mut inners = vec![[0u128; 4]; n * n];
        for (ring, &q) in RINGS.iter().enumerate() {
            let us = units(q);
            let qd = &fig.predicted[ring].q;
            let sq: u128 = qd.iter().map(|&x| u128::from(x)).sum();
            for (ia, &a) in located.iter().enumerate() {
                // the step by a, then the second step's permutation, and its correlation with Q kept unreleased
                let pa = convolved(&ms[ring], &rd.kernels[a][ring], q);
                let mp = permuted(&pa, &fig.stride[ring], &us, q);
                let smp: u128 = mp.iter().map(|&x| u128::from(x)).sum();
                let cx: Vec<u128> = (0..q).map(|d| (0..q).map(|u| u128::from(mp[u]) * u128::from(qd[(u + d) % q])).sum()).collect();
                for (ic, &c) in located.iter().enumerate() {
                    let ip90: u128 = rd.kernels[c][ring].iter().zip(&cx).map(|(&kd, &cv)| u128::from(kd) * cv).sum();
                    inners[ia * n + ic][ring] = ip90 >> DENSITY_BITS;
                    let (num, den) = (q as u128 * ip90, smp * rd.ksum[c][ring] * sq);
                    if num != den {
                        pair[ia * n + ic] += (log2_reading_at(num.max(1), FACE_BITS) - log2_reading_at(den.max(1), FACE_BITS)) as i64;
                    }
                }
            }
        }
        let mut r1 = vec![0i64; self.alphabet];
        for (ia, &a) in located.iter().enumerate() {
            let row = &pair[ia * n..(ia + 1) * n];
            let top = row.iter().copied().max().unwrap_or(0);
            let sum: u128 = row.iter().map(|&l| if l == top { 1u128 << UNIT_BITS } else { exp.below_one(i128::from(l - top)) }).sum();
            r1[a] = top + log2_face((sum / n as u128).max(1), FACE_BITS) as i64;
        }
        Ahead { open: ONE - g0 - g1, g0, g1, r1, pair, inners }
    }

    fn pi(&self, rd: &RingRead, c: Option<usize>) -> Vec<u64> {
        match c.filter(|&c| c < self.alphabet) {
            Some(c) => rd.ops[c].clone(),
            None => uniform(SLOTS),
        }
    }

    /// A figure opened at place `t` against the unit's stores: the heads read there and each ring's prediction.
    fn open(&self, exp: &Exponential, rd: &RingRead, t: usize, read: &[i32], stores: &[usize], figures: &[Figure], classes: &[usize]) -> Figure {
        let (stride_at, _, _) = ring_starts();
        let addr = |which: usize| softmax2(exp, &(0..STORES).map(|i| self.head(address_head(which, i), read)).collect::<Vec<_>>());
        let (alpha, beta2, gamma) = (addr(0), addr(1), addr(2));
        // the stores, the most recent first; a missing one reads uniform and indexes no operator
        let held: Vec<Option<usize>> = (0..STORES).map(|i| stores.len().checked_sub(i + 1).map(|k| stores[k])).collect();
        let store_pi: Vec<(Option<usize>, Vec<u64>)> = held
            .iter()
            .map(|s| {
                let class = s.and_then(|f| figures[f].places.last().map(|&p| classes[p]));
                (class, self.pi(rd, class))
            })
            .collect();
        let weights: Vec<u64> = (0..SLOTS).map(|o| release(store_pi.iter().zip(&gamma).map(|((_, pi), &g)| i128::from(g) * i128::from(pi[o])).sum(), DENSITY_BITS) as u64).collect();
        let mut stride = Vec::with_capacity(RINGS.len());
        let mut predicted = Vec::with_capacity(RINGS.len());
        for (ring, &q) in RINGS.iter().enumerate() {
            let us = units(q);
            stride.push(softmax2(exp, &(0..us.len()).map(|i| self.head(stride_at[ring] + i, read)).collect::<Vec<_>>()));
            let densities: Vec<Vec<u64>> = held.iter().map(|s| s.map_or_else(|| uniform(q), |f| figures[f].closed()[ring].clone())).collect();
            // the stores mixed by the addresses, each slot's table at them and the weighed prediction
            let predict = |densities: &[Vec<u64>]| -> (Vec<u64>, Vec<u64>, Vec<Vec<u64>>, Vec<u64>) {
                let mix = |w: &[u64]| -> Vec<u64> { (0..q).map(|x| release(densities.iter().zip(w).map(|(d, &wi)| i128::from(wi) * i128::from(d[x])).sum(), DENSITY_BITS) as u64).collect() };
                let (a, b) = (mix(&alpha), mix(&beta2));
                let mut slot_q = Vec::with_capacity(SLOTS);
                for o in 0..SLOTS {
                    let rows = &rd.tables[ring][o];
                    let mut out = vec![0i128; q];
                    for x in 0..q {
                        for y in 0..q {
                            let w = i128::from(a[x]) * i128::from(b[y]);
                            if w == 0 {
                                continue;
                            }
                            let w = release(w, DENSITY_BITS);
                            for (r, slot) in out.iter_mut().enumerate() {
                                *slot += w * i128::from(rows[x * q + y][r]);
                            }
                        }
                    }
                    slot_q.push(out.iter().map(|&v| release(v, DENSITY_BITS) as u64).collect::<Vec<u64>>());
                }
                let qd: Vec<u64> = (0..q).map(|r| release(slot_q.iter().zip(&weights).map(|(s, &w)| i128::from(w) * i128::from(s[r])).sum(), DENSITY_BITS) as u64).collect();
                (a, b, slot_q, qd)
            };
            let (a, b, slot_q, qd) = predict(&densities);
            let q0 = if self.news { predict(&vec![uniform(q); STORES]).3 } else { Vec::new() };
            predicted.push(Predicted { a, b, slot_q, q: qd, q0 });
        }
        Figure { start: t, places: Vec::new(), stride, alpha, beta2, gamma, weights, store_pi, stores: held, predicted, after: Vec::new() }
    }

    /// The written symbol's step of a figure's densities.
    fn step(&self, rd: &RingRead, fig: &Figure, before: &[Vec<u64>], c: usize) -> Vec<Vec<u64>> {
        RINGS
            .iter()
            .enumerate()
            .map(|(ring, &q)| {
                let m = permuted(&before[ring], &fig.stride[ring], &units(q), q);
                convolved(&m, &rd.kernels[c][ring], q)
            })
            .collect()
    }

    /// [definition; the Opus lead's order of December 3 (R1)] **The scan of a region**: the figures, their densities and stores, and at
    /// each place `her` names (her face there) the joined face `p′(a) ∝ p(a) 2^z(a)`. `reads[t]` is her read at place `t` (`D` wide,
    /// on `2^(−16)`; zeros where none). Every answer at place `t` reads the classes before `t` and her read at `t` alone.
    pub fn scan(&self, exp: &Exponential, classes: &[usize], reads: &[Vec<i32>], her: &[Option<TowerFace>]) -> Result<RingScan> {
        self.scan_with(exp, &self.read(exp), classes, reads, her)
    }

    /// [`RingRows::scan`] with the rows read once for many regions ([`RingRows::read`]).
    pub fn scan_with(&self, exp: &Exponential, rd: &RingRead, classes: &[usize], reads: &[Vec<i32>], her: &[Option<TowerFace>]) -> Result<RingScan> {
        let n = classes.len();
        if reads.len() != n || her.len() != n {
            return refuse("ring: reads or faces that are not one a place");
        }
        let zero = vec![0i32; self.width];
        let read = |t: usize| -> &[i32] { if reads[t].len() == self.width { &reads[t] } else { &zero } };
        let mut scan = RingScan { read: rd.clone(), ..RingScan::default() };
        let mut stores: Vec<usize> = Vec::new();
        let mut open: Option<usize> = None;
        for t in 0..n {
            let c = classes[t];
            // the figure a compared place reads: the open one, or one that would open here
            if let Some(face) = her[t].as_ref() {
                if face.masses.len() != self.alphabet {
                    return refuse("ring: a face that is not over the rows' alphabet");
                }
                let (figure, opens) = match open {
                    Some(f) => (f, false),
                    None => {
                        let f = self.open(exp, &scan.read, t, read(t), &stores, &scan.figures, classes);
                        scan.figures.push(f);
                        (scan.figures.len() - 1, true)
                    }
                };
                let gate = sigmoid2(exp, self.head(gate_head(), read(t)));
                let fig = &scan.figures[figure];
                let before: Vec<Vec<u64>> = if opens { RINGS.iter().map(|&q| delta0(q)).collect() } else { fig.after.last().cloned().unwrap_or_else(|| RINGS.iter().map(|&q| delta0(q)).collect()) };
                // per ring: the permuted density, its correlation with Q kept unreleased, and the masses the ratio is taken over
                let ms: Vec<Vec<u64>> = RINGS.iter().enumerate().map(|(ring, &q)| permuted(&before[ring], &fig.stride[ring], &units(q), q)).collect();
                let cx: Vec<Vec<u128>> = RINGS
                    .iter()
                    .enumerate()
                    .map(|(ring, &q)| (0..q).map(|d| (0..q).map(|u| u128::from(ms[ring][u]) * u128::from(fig.predicted[ring].q[(u + d) % q])).sum()).collect())
                    .collect();
                let sum = |v: &[u64]| v.iter().map(|&x| u128::from(x)).sum::<u128>();
                // each ring's sums at the place: ΣM, ΣQ, ΣC (= ΣM ΣQ) and, for the close, ΣP and ⟨P, Q⟩
                let sm: [u128; 4] = std::array::from_fn(|ring| sum(&ms[ring]));
                let sq: [u128; 4] = std::array::from_fn(|ring| sum(&fig.predicted[ring].q));
                let sc: [u128; 4] = std::array::from_fn(|ring| cx[ring].iter().sum());
                let mut terms = vec![0i64; self.alphabet];
                let mut inners = vec![[0u128; 4]; self.alphabet];
                for a in 0..self.alphabet {
                    let closing = a == self.ground || a == self.mark;
                    if closing && opens {
                        continue; // a close where no figure stands reads nothing
                    }
                    let mut l = 0i64;
                    for (ring, &q) in RINGS.iter().enumerate() {
                        let qd = &fig.predicted[ring].q;
                        // L_q = log₂ q⟨P, Q⟩ − log₂ (ΣP ΣQ): each side an integer, so a uniform P or Q reads zero exactly
                        let (num, den, ip) = if closing {
                            let ip = inner(&before[ring], qd);
                            (q as u128 * ip, sum(&before[ring]) * sq[ring], ip)
                        } else if scan.read.kflat[a][ring] {
                            // a uniform kernel: ⟨K, C⟩ = k ΣC and ΣC = ΣM ΣQ, so its ratio is one exactly and its term zero
                            let ip90 = u128::from(scan.read.kernels[a][ring][0]) * sc[ring];
                            inners[a][ring] = ip90 >> DENSITY_BITS;
                            continue;
                        } else {
                            let k = &scan.read.kernels[a][ring];
                            let ip90: u128 = k.iter().zip(&cx[ring]).map(|(&kd, &c)| u128::from(kd) * c).sum();
                            (q as u128 * ip90, sm[ring] * scan.read.ksum[a][ring] * sq[ring], ip90 >> DENSITY_BITS)
                        };
                        inners[a][ring] = ip;
                        if num != den {
                            l += (log2_reading_at(num.max(1), FACE_BITS) - log2_reading_at(den.max(1), FACE_BITS)) as i64;
                        }
                    }
                    terms[a] = l;
                }
                // [R2] the check one place ahead, where the rows hold it and its weight is not zero here
                let ahead = if self.ahead.is_empty() {
                    None
                } else {
                    let w = softmax2(exp, &[0, self.head(gate_head(), read(t)), self.ahead_logit(read(t))]);
                    (w[2] != 0).then(|| self.ahead_read(exp, &scan.read, fig, &ms, w[1], w[2]))
                };
                // the joined face: her masses times 2^(z − peak), z the closure against its foil
                let z: Vec<i64> = match &ahead {
                    None => terms.iter().map(|&l| closure(exp, gate, l).0).collect(),
                    Some(ah) => terms.iter().zip(&ah.r1).map(|(&l, &r)| ahead_closure(exp, ah.open, ah.g0, ah.g1, l, r).0).collect(),
                };
                let peak = z.iter().copied().max().unwrap_or(0);
                let masses: Vec<u128> = face.masses.iter().zip(&z).map(|(&m, &zz)| (m * exp.below_one(i128::from(zz - peak))) >> UNIT_BITS).collect();
                let total = masses.iter().sum::<u128>().max(1);
                scan.by_place.resize(t + 1, None);
                scan.by_place[t] = Some(scan.compared.len());
                scan.compared.push(Compared { t, figure, opens, gate, terms, inners, ahead, joined: TowerFace { masses, total } });
            }
            // the written symbol: a close, or a step of the open figure (opening one where none stands)
            if c == self.ground || c == self.mark {
                if let Some(f) = open.take() {
                    stores.push(f);
                    if stores.len() > STORES {
                        stores.remove(0);
                    }
                }
                if c == self.mark {
                    stores.clear();
                }
                continue;
            }
            let f = match open {
                Some(f) => f,
                None => {
                    // a compared place that opened a figure here opened it already; else it opens now
                    let opened_here = scan.compared.last().filter(|cp| cp.t == t && cp.opens).map(|cp| cp.figure);
                    let f = match opened_here {
                        Some(f) => f,
                        None => {
                            let fig = self.open(exp, &scan.read, t, read(t), &stores, &scan.figures, classes);
                            scan.figures.push(fig);
                            scan.figures.len() - 1
                        }
                    };
                    open = Some(f);
                    f
                }
            };
            let before: Vec<Vec<u64>> = scan.figures[f].after.last().cloned().unwrap_or_else(|| RINGS.iter().map(|&q| delta0(q)).collect());
            let after = self.step(&scan.read, &scan.figures[f], &before, c);
            scan.figures[f].after.push(after);
            scan.figures[f].places.push(t);
        }
        Ok(scan)
    }

    /// [arm A] A density over the rings' residues written through one of the two encodings (`0` for `E_w`, `1` for `E_q`): `Σ_r E[r] P(r)`,
    /// `D` wide, released once to the medium's `2^(−16)`.
    fn encoded(&self, block: usize, dens: &[Vec<i128>]) -> Vec<i64> {
        let dw = self.width;
        let base = block * ring_sum() * dw;
        let mut out = vec![0i128; dw];
        let mut r = 0;
        for (ring, &q) in RINGS.iter().enumerate() {
            for u in 0..q {
                let p = dens[ring][u];
                if p != 0 {
                    for (slot, &e) in out.iter_mut().zip(&self.write[base + r * dw..base + (r + 1) * dw]) {
                        *slot += i128::from(e) * p;
                    }
                }
                r += 1;
            }
        }
        out.iter().map(|&v| release(v, MATERIAL_BITS + DENSITY_BITS - crate::field::STATE_BITS) as i64).collect()
    }

    /// [A2] What a closed figure writes: its densities, or where the ring writes news, `q P(r) − Σ P` a ring (zero where it closed flat).
    fn closed_written(&self, closed: &[Vec<u64>]) -> Vec<Vec<i128>> {
        closed
            .iter()
            .zip(RINGS)
            .map(|(p, q)| {
                let sum: i128 = p.iter().map(|&v| i128::from(v)).sum();
                p.iter().map(|&v| if self.news { q as i128 * i128::from(v) - sum } else { i128::from(v) }).collect()
            })
            .collect()
    }

    /// [arm B's founding read] A closed figure's news, `q P(r) − Σ P` a ring, whatever the rows write.
    pub fn closed_news(&self, fig: &Figure) -> Vec<Vec<i128>> {
        fig.closed().iter().zip(RINGS).map(|(p, q)| { let sum: i128 = p.iter().map(|&v| i128::from(v)).sum(); p.iter().map(|&v| q as i128 * i128::from(v) - sum).collect() }).collect()
    }

    /// [A2] What a figure's prediction writes: `Q`, or where the ring writes news, `q (Q(r) − Q₀(r))` a ring (zero where the stores are flat).
    fn predicted_written(&self, fig: &Figure) -> Vec<Vec<i128>> {
        fig.predicted
            .iter()
            .zip(RINGS)
            .map(|(p, q)| p.q.iter().enumerate().map(|(r, &v)| if self.news { q as i128 * (i128::from(v) - i128::from(p.q0[r])) } else { i128::from(v) }).collect())
            .collect()
    }

    /// [definition; the Opus thread's order of December 4, 04:09 UTC (the write-back, arm A)] **The ring written into the medium** of one
    /// region read by two streams: the figures as [`RingRows::scan_with`] forms them, with no face joined. Each figure opens on the medium at
    /// the place before its first place (`x0[t − 1]`, the open site's opening, with what the ring wrote there; the passage's first place's
    /// own where none stands before), read as her read is (`lane_chart` over `lanes`), so a later figure's heads read the closures written
    /// before it. Where a figure closes (at the ground or the mark after it) its closed densities go in through `E_w` at that place, on the
    /// known site and the open site; at each of a figure's own places its prediction `Q` goes in through `E_q` on the open site. Founded at
    /// zero both encodings write nothing, and the medium is the ring-free field's, bit for bit.
    pub fn scan_written(&self, exp: &Exponential, rd: &RingRead, classes: &[usize], x0: &[Vec<i64>], lanes: usize) -> Result<Written> {
        let n = classes.len();
        if !self.writes() || x0.len() != n || x0.iter().any(|r| r.len() != self.width) || lanes == 0 {
            return refuse("ring: a write-back without its encodings, or a medium that is not one row of her read's width a place");
        }
        let mut w = Written { scan: RingScan { read: rd.clone(), ..RingScan::default() }, reads: vec![Vec::new(); n], known: vec![None; n], open: vec![None; n], ..Written::default() };
        let add = |slot: &mut Option<Vec<i64>>, v: &[i64]| match slot {
            Some(s) => s.iter_mut().zip(v).for_each(|(a, b)| *a += b),
            None => *slot = Some(v.to_vec()),
        };
        let (mut stores, mut open): (Vec<usize>, Option<usize>) = (Vec::new(), None);
        let mut q_src: Vec<i64> = Vec::new();
        for t in 0..n {
            let c = classes[t];
            if c == self.ground || c == self.mark {
                if let Some(f) = open.take() {
                    let src = self.encoded(0, &self.closed_written(&w.scan.figures[f].closed()));
                    add(&mut w.known[t], &src);
                    add(&mut w.open[t], &src);
                    w.closes.push((t, f));
                    stores.push(f);
                    if stores.len() > STORES {
                        stores.remove(0);
                    }
                }
                if c == self.mark {
                    stores.clear();
                }
                continue;
            }
            let f = match open {
                Some(f) => f,
                None => {
                    // the heads read the medium at the place before, with what the ring wrote there
                    let at = t.saturating_sub(1);
                    let mut row = x0[at].clone();
                    if let Some(sv) = &w.open[at] {
                        row.iter_mut().zip(sv).for_each(|(a, b)| *a += b);
                    }
                    let (mut r, mut sc) = (Vec::with_capacity(self.width), Vec::new());
                    crate::contact::lane_chart(&row, lanes, &mut r, &mut sc)?;
                    w.reads[t] = r;
                    let fig = self.open(exp, &w.scan.read, t, &w.reads[t], &stores, &w.scan.figures, classes);
                    q_src = self.encoded(1, &self.predicted_written(&fig));
                    w.scan.figures.push(fig);
                    open = Some(w.scan.figures.len() - 1);
                    w.scan.figures.len() - 1
                }
            };
            // [B2] where the closures alone write, no prediction goes in
            if !self.closes_only {
                add(&mut w.open[t], &q_src);
            }
            let before: Vec<Vec<u64>> = w.scan.figures[f].after.last().cloned().unwrap_or_else(|| RINGS.iter().map(|&q| delta0(q)).collect());
            let after = self.step(&w.scan.read, &w.scan.figures[f], &before, c);
            w.scan.figures[f].after.push(after);
            w.scan.figures[f].places.push(t);
        }
        Ok(w)
    }

    /// [arm A] **The write-back's return**: from the medium's covector at the sources (`dx_known[t]`, `dx_open[t]`, each `D` wide on
    /// `2^(−24)` a unit of the medium), into `E_w` and `E_q` (a slope's grain, `2^(−40)`), into each closed figure's last densities and
    /// each figure's prediction, and from there through the figures' return ([`RingRows::figures_back`]): the kernels, the stride, the
    /// tables, the operators, the addresses and the heads at each figure's first place, read on the medium as the forward read them. The
    /// heads' read of the written medium takes no covector (the first arm's, `agent-inferred`).
    pub fn returned_written(&self, exp: &Exponential, classes: &[usize], w: &Written, dx_known: &[Vec<i64>], dx_open: &[Vec<i64>], g: &mut [i128]) -> Result<()> {
        self.returned_written_from(exp, classes, w, dx_known, dx_open, dx_known, dx_open, g)
    }

    /// [arm B′] The targets of a second return for `E_w`'s consumers ([`RingRows::consumers`]): `targets` with her face's comparison
    /// withheld ([`crate::field::UNCOMPARED`]) at every place where a figure of `w` closes.
    pub fn withheld_at_closes(w: &Written, targets: &[usize]) -> Vec<usize> {
        let mut out = targets.to_vec();
        for &(t, _) in &w.closes {
            if let Some(slot) = out.get_mut(t) {
                *slot = crate::field::UNCOMPARED;
            }
        }
        out
    }

    /// [arm B′] **The write-back's return with `E_w` read from its consumers** ([`RingRows::returned_written`]): the closures' rows and
    /// what returns through them from the medium's covector `close_known`, `close_open` at the closing places (a second return's, with
    /// her face withheld there), the predictions' from `dx_known`, `dx_open` (the pass's own).
    #[allow(clippy::too_many_arguments)]
    pub fn returned_written_from(&self, exp: &Exponential, classes: &[usize], w: &Written, dx_known: &[Vec<i64>], dx_open: &[Vec<i64>], close_known: &[Vec<i64>], close_open: &[Vec<i64>], g: &mut [i128]) -> Result<()> {
        let off = self.offsets();
        let (n, dw, sq) = (classes.len(), self.width, ring_sum());
        if g.len() < off.end || dx_known.len() != n || dx_open.len() != n || close_known.len() != n || close_open.len() != n || !self.writes() {
            return refuse("ring: a write-back's covector that does not span the rows or the passage");
        }
        let scan = &w.scan;
        let mut d_after: Vec<Vec<Vec<Vec<i128>>>> = scan.figures.iter().map(|f| f.after.iter().map(|a| a.iter().map(|v| vec![0i128; v.len()]).collect()).collect()).collect();
        let mut d_q: Vec<Vec<Vec<i128>>> = scan.figures.iter().map(|_| RINGS.iter().map(|&q| vec![0i128; q]).collect()).collect();
        let d_stride: Vec<Vec<Vec<i128>>> = scan.figures.iter().map(|_| RINGS.iter().map(|&q| vec![0i128; units(q).len()]).collect()).collect();
        let zero = vec![0i64; dw];
        let row = |v: &[Vec<i64>], t: usize| -> Vec<i64> { if v[t].len() == dw { v[t].clone() } else { zero.clone() } };
        // one encoding's return at a density: into the encoding's rows and back to the density, ring by ring
        let through = |g: &mut [i128], block: usize, dens: &[Vec<i128>], dx: &[i64]| -> Vec<Vec<i128>> {
            let base = off.write + block * sq * dw;
            let mut r = 0;
            RINGS
                .iter()
                .enumerate()
                .map(|(ring, &q)| {
                    (0..q)
                        .map(|u| {
                            let p = dens[ring][u];
                            let e = &self.write[(block * sq + r) * dw..(block * sq + r + 1) * dw];
                            let mut back = 0i128;
                            for i in 0..dw {
                                g[base + r * dw + i] += release(i128::from(dx[i]) * p, DENSITY_BITS + COVECTOR_BITS - (MATERIAL_BITS + crate::field::STATE_BITS));
                                back += i128::from(e[i]) * i128::from(dx[i]);
                            }
                            r += 1;
                            release(back, MATERIAL_BITS)
                        })
                        .collect()
                })
                .collect()
        };
        for &(t, f) in &w.closes {
            let dx: Vec<i64> = row(close_known, t).iter().zip(row(close_open, t)).map(|(a, b)| a + b).collect();
            let dn = through(g, 0, &self.closed_written(&scan.figures[f].closed()), &dx);
            // the news `q P(r) − Σ P` back to the densities: `δP(r) = q δn(r) − Σ δn` (the density itself where the ring writes it)
            let dp: Vec<Vec<i128>> = dn.iter().zip(RINGS).map(|(v, q)| { let sum: i128 = v.iter().sum(); v.iter().map(|&d| if self.news { q as i128 * d - sum } else { d }).collect() }).collect();
            if let Some(last) = d_after[f].last_mut() {
                for (slot, v) in last.iter_mut().zip(dp) {
                    slot.iter_mut().zip(v).for_each(|(a, b)| *a += b);
                }
            }
        }
        // [B2] where the closures alone write, the predictions wrote nothing and `E_q` takes nothing
        for (f, fig) in scan.figures.iter().enumerate().filter(|_| !self.closes_only) {
            let mut dx = vec![0i64; dw];
            for &t in &fig.places {
                dx.iter_mut().zip(row(dx_open, t)).for_each(|(a, b)| *a += b);
            }
            if dx.iter().all(|&v| v == 0) {
                continue;
            }
            // the news `q (Q − Q₀)` back to `Q` (`Q₀`, the flat stores' prediction, read as a baseline and taking none; agent-inferred)
            let dn = through(g, 1, &self.predicted_written(fig), &dx);
            let dq: Vec<Vec<i128>> = dn.iter().zip(RINGS).map(|(v, q)| v.iter().map(|&d| if self.news { q as i128 * d } else { d }).collect()).collect();
            for (slot, v) in d_q[f].iter_mut().zip(dq) {
                slot.iter_mut().zip(v).for_each(|(a, b)| *a += b);
            }
        }
        // [A3] the ring's own rows held: the encodings alone take a covector
        if self.held {
            // [B3] the heads freed: the figures' return, kept at the heads' rows alone
            if self.heads_free {
                let mut all = vec![0i128; off.end];
                self.figures_back(exp, classes, &w.reads, scan, d_after, d_q, d_stride, &mut all)?;
                g[off.slopes..off.ahead].iter_mut().zip(&all[off.slopes..off.ahead]).for_each(|(a, b)| *a += b);
            }
            return Ok(());
        }
        self.figures_back(exp, classes, &w.reads, scan, d_after, d_q, d_stride, g)
    }

    /// [definition; the Opus lead's order of December 3 (R1)] **The ring's return.** Each compared place's covector at the join, `p′ −
    /// [· = x]` on `2^(−24)` (`x = targets[t]`, the written class; a place whose target is [`crate::field::UNCOMPARED`] takes none), passed back through the gate, each candidate's inner product, the
    /// figure's steps to its first place (the kernels, the stride), its prediction (the tables, the slots' weights and the operators,
    /// the addresses) and the stores it read, into the figures those stores are; into `g` on the rows' material order (a logit's
    /// covector on `2^(−24)`, a slope's on `2^(−40)`).
    pub fn returned(&self, exp: &Exponential, classes: &[usize], targets: &[usize], reads: &[Vec<i32>], scan: &RingScan, g: &mut [i128]) -> Result<()> {
        let off = self.offsets();
        if g.len() < off.end {
            return refuse("ring: a covector that does not span the rows");
        }
        let ln2 = ln2_face();
        let inv_ln2 = div_nearest(1i128 << (2 * LN2_BITS), ln2); // 1/ln 2 on 2^(−30)
        let (_, kern_at, _) = ring_starts();
        let zero = vec![0i32; self.width];
        let read = |t: usize| -> &[i32] { if reads.get(t).is_some_and(|r| r.len() == self.width) { &reads[t] } else { &zero } };
        // each figure's covector at its density after each place (`[figure][place][ring][r]`) and at its Q (`[figure][ring][r]`)
        let mut d_after: Vec<Vec<Vec<Vec<i128>>>> = scan.figures.iter().map(|f| f.after.iter().map(|a| a.iter().map(|v| vec![0i128; v.len()]).collect()).collect()).collect();
        let mut d_q: Vec<Vec<Vec<i128>>> = scan.figures.iter().map(|_| RINGS.iter().map(|&q| vec![0i128; q]).collect()).collect();
        let mut d_stride: Vec<Vec<Vec<i128>>> = scan.figures.iter().map(|_| RINGS.iter().map(|&q| vec![0i128; units(q).len()]).collect()).collect();
        let rd = &scan.read;
        let kern = |g: &mut [i128], c: usize, ring: usize, dk: &[i128]| {
            let dens = &rd.kernels[c][ring];
            for (d, v) in softmax2_back(dens, dk, ln2).into_iter().enumerate() {
                g[off.kernels + c * ring_sum() + kern_at[ring] + d] += v;
            }
        };
        // the joins
        for cp in &scan.compared {
            let face = &cp.joined;
            let x = match targets.get(cp.t) {
                Some(&x) if x < self.alphabet => x,
                _ => continue,
            };
            let dz: Vec<i128> = (0..self.alphabet)
                .map(|a| {
                    let p = ((face.masses[a] << COVECTOR_BITS) + face.total / 2) / face.total;
                    p as i128 - if a == x { 1i128 << COVECTOR_BITS } else { 0 }
                })
                .collect();
            // the closure's slope in L at each candidate (∂z/∂L on 2^(−30)), the gate head's logit covector and, with the check one
            // place ahead, each candidate's covector at r1 (a bit of r1 on 2^(−24)) and the ahead head's logit covector
            let (dl_dl, dl_gate, ahead_back): (Vec<i128>, i128, Option<(Vec<i128>, i128)>) = match &cp.ahead {
                None => {
                    let gate = i128::from(cp.gate);
                    // r = ∂z/∂L and s = ∂z/∂g; the gate: dg = Σ_a dz(a) s(a)
                    let slopes: Vec<(i128, i128)> = cp.terms.iter().map(|&l| { let (_, r, s) = closure(exp, cp.gate, l); (r, s) }).collect();
                    let dg = release(dz.iter().zip(&slopes).map(|(&d, &(_, sa))| d * sa).sum(), DENSITY_BITS);
                    let gg = release(gate * (i128::from(ONE) - gate), DENSITY_BITS);
                    (slopes.iter().map(|s| s.0).collect(), release(ln2 * release(gg * dg, DENSITY_BITS), LN2_BITS), None)
                }
                Some(ah) => {
                    // s0 = ∂z/∂L0 and s1 = ∂z/∂r1; the heads: ∂z/∂h0 = s0 − g0 and ∂z/∂h1 = s1 − g1
                    let sl: Vec<(i128, i128)> = cp.terms.iter().zip(&ah.r1).map(|(&l, &r)| { let (_, s0, s1) = ahead_closure(exp, ah.open, ah.g0, ah.g1, l, r); (s0, s1) }).collect();
                    let d0 = release(dz.iter().zip(&sl).map(|(&d, &(s0, _))| d * (s0 - i128::from(ah.g0))).sum(), DENSITY_BITS);
                    let d1 = release(dz.iter().zip(&sl).map(|(&d, &(_, s1))| d * (s1 - i128::from(ah.g1))).sum(), DENSITY_BITS);
                    let dr1: Vec<i128> = dz.iter().zip(&sl).map(|(&d, &(_, s1))| release(s1 * d, DENSITY_BITS)).collect();
                    (sl.iter().map(|s| s.0).collect(), release(ln2 * d0, LN2_BITS), Some((dr1, release(ln2 * d1, LN2_BITS))))
                }
            };
            let gh = gate_head();
            g[off.biases + gh] += dl_gate;
            for (slot, &r) in g[off.slopes + gh * self.width..off.slopes + (gh + 1) * self.width].iter_mut().zip(read(cp.t)) {
                *slot += dl_gate * i128::from(r);
            }
            if let Some((_, dl1)) = &ahead_back {
                g[off.ahead + self.width] += dl1;
                for (slot, &r) in g[off.ahead..off.ahead + self.width].iter_mut().zip(read(cp.t)) {
                    *slot += dl1 * i128::from(r);
                }
            }
            let fig = &scan.figures[cp.figure];
            let before: Vec<Vec<u64>> = if cp.opens {
                RINGS.iter().map(|&q| delta0(q)).collect()
            } else {
                let k = fig.places.iter().position(|&p| p >= cp.t).unwrap_or(fig.places.len());
                if k == 0 { RINGS.iter().map(|&q| delta0(q)).collect() } else { fig.after[k - 1].clone() }
            };
            let before_index = if cp.opens { None } else { fig.places.iter().position(|&p| p >= cp.t).unwrap_or(fig.places.len()).checked_sub(1) };
            for (ring, &q) in RINGS.iter().enumerate() {
                let us = units(q);
                let m = permuted(&before[ring], &fig.stride[ring], &us, q);
                let qd = &fig.predicted[ring].q;
                let cs = correlated(&m, qd, q);
                let mut dc = vec![0i128; q];
                let mut dbefore = vec![0i128; q];
                for a in 0..self.alphabet {
                    let ip = cp.inners[a][ring];
                    if ip == 0 && cp.terms[a] == 0 {
                        continue;
                    }
                    let dl = release(dl_dl[a] * dz[a], DENSITY_BITS); // on 2^(−24) a bit of L
                    if dl == 0 {
                        continue;
                    }
                    // d⟨P_a, Q⟩ = dL / (ln 2 ⟨P_a, Q⟩), on 2^(−24) a unit of the inner product
                    let dip = release(div_nearest(dl << (2 * DENSITY_BITS), ip.max(1) as i128) * inv_ln2, LN2_BITS);
                    let closing = a == self.ground || a == self.mark;
                    if closing {
                        for r in 0..q {
                            dbefore[r] += release(dip * i128::from(qd[r]), DENSITY_BITS);
                            d_q[cp.figure][ring][r] += release(dip * i128::from(before[ring][r]), DENSITY_BITS);
                        }
                    } else {
                        // the kernel's covector at its entries, then at its logits (`softmax2_back`, its terms as they stand)
                        let k = &rd.kernels[a][ring];
                        let mut dk = [0i128; LONGEST];
                        for (d, slot) in dk.iter_mut().enumerate().take(q) {
                            *slot = release(dip * i128::from(cs[d]), DENSITY_BITS);
                        }
                        let mean = release((0..q).map(|d| i128::from(k[d]) * dk[d]).sum::<i128>(), DENSITY_BITS);
                        let base = off.kernels + a * ring_sum() + kern_at[ring];
                        for e in 0..q {
                            g[base + e] += release(ln2 * release(i128::from(k[e]) * (dk[e] - mean), DENSITY_BITS), LN2_BITS);
                        }
                        for (d, slot) in dc.iter_mut().enumerate() {
                            *slot += release(dip * i128::from(k[d]), DENSITY_BITS);
                        }
                    }
                }
                // C(d) = Σ_u M(u) Q(u + d): into M and Q
                let mut dm = vec![0i128; q];
                for u in 0..q {
                    for d in 0..q {
                        dm[u] += release(dc[d] * i128::from(qd[(u + d) % q]), DENSITY_BITS);
                        d_q[cp.figure][ring][(u + d) % q] += release(dc[d] * i128::from(m[u]), DENSITY_BITS);
                    }
                }
                // [R2] the check one place ahead: each pair's term back through c's kernel, the second step's correlation with Q and its
                // stride, then a's kernel and the first step, into M (beside the candidates' above), Q, the stride and the two kernels
                if let (Some(ah), Some((dr1, _))) = (&cp.ahead, &ahead_back) {
                    let located = &self.located;
                    let n = located.len();
                    let mut dkc = vec![[0i128; LONGEST]; n];
                    for (ia, &a) in located.iter().enumerate() {
                        if dr1[a] == 0 {
                            continue;
                        }
                        // ∂r1/∂L(ac): each pair's share of the mean, on 2^(−30)
                        let row = &ah.pair[ia * n..(ia + 1) * n];
                        let top = row.iter().copied().max().unwrap_or(0);
                        let es: Vec<u128> = row.iter().map(|&l| if l == top { 1u128 << UNIT_BITS } else { exp.below_one(i128::from(l - top)) }).collect();
                        let total = es.iter().sum::<u128>().max(1);
                        let ka = &rd.kernels[a][ring];
                        let pa = convolved(&m, ka, q);
                        let mp = permuted(&pa, &fig.stride[ring], &us, q);
                        let csa = correlated(&mp, qd, q);
                        let mut dcs = vec![0i128; q];
                        for (ic, &c) in located.iter().enumerate() {
                            let dl = release(dr1[a] * ((es[ic] << DENSITY_BITS) / total) as i128, DENSITY_BITS);
                            if dl == 0 {
                                continue;
                            }
                            let dip = release(div_nearest(dl << (2 * DENSITY_BITS), ah.inners[ia * n + ic][ring].max(1) as i128) * inv_ln2, LN2_BITS);
                            let kc = &rd.kernels[c][ring];
                            for d in 0..q {
                                dkc[ic][d] += release(dip * i128::from(csa[d]), DENSITY_BITS);
                                dcs[d] += release(dip * i128::from(kc[d]), DENSITY_BITS);
                            }
                        }
                        // C′ = corr(M′, Q): into M′ and Q
                        let mut dmp = vec![0i128; q];
                        for u in 0..q {
                            for d in 0..q {
                                dmp[u] += release(dcs[d] * i128::from(qd[(u + d) % q]), DENSITY_BITS);
                                d_q[cp.figure][ring][(u + d) % q] += release(dcs[d] * i128::from(mp[u]), DENSITY_BITS);
                            }
                        }
                        // M′ = perm(P_a): into P_a and the stride
                        let mut dpa = vec![0i128; q];
                        for (i, &b) in us.iter().enumerate() {
                            for s in 0..q {
                                let v = dmp[(b * s) % q];
                                dpa[s] += release(i128::from(fig.stride[ring][i]) * v, DENSITY_BITS);
                                d_stride[cp.figure][ring][i] += release(i128::from(pa[s]) * v, DENSITY_BITS);
                            }
                        }
                        // P_a = M ⊛ K_a: into K_a and M
                        let mut dka = vec![0i128; q];
                        for u in 0..q {
                            for d in 0..q {
                                let v = dpa[(u + d) % q];
                                dka[d] += release(i128::from(m[u]) * v, DENSITY_BITS);
                                dm[u] += release(i128::from(ka[d]) * v, DENSITY_BITS);
                            }
                        }
                        kern(g, a, ring, &dka);
                    }
                    for (ic, &c) in located.iter().enumerate() {
                        kern(g, c, ring, &dkc[ic][..q]);
                    }
                }
                // M(u) = Σ_b β(b) Σ_s P(s) [u = b s]: into the density before and the stride
                for (i, &b) in us.iter().enumerate() {
                    for s in 0..q {
                        let v = dm[(b * s) % q];
                        dbefore[s] += release(i128::from(fig.stride[ring][i]) * v, DENSITY_BITS);
                        d_stride[cp.figure][ring][i] += release(i128::from(before[ring][s]) * v, DENSITY_BITS);
                    }
                }
                if let Some(k) = before_index {
                    for (slot, v) in d_after[cp.figure][k][ring].iter_mut().zip(&dbefore) {
                        *slot += v;
                    }
                }
            }
        }
        self.figures_back(exp, classes, reads, scan, d_after, d_q, d_stride, g)
    }

    /// The figures' return, last first: each figure's steps back to its first place (the kernels, the stride), then its prediction into
    /// its tables, operators and addresses and its heads read at its first place, and the stores it read into the figures they are; from
    /// each figure's covector at its densities after each place (`d_after`), at its `Q` (`d_q`) and at its stride (`d_stride`).
    #[allow(clippy::too_many_arguments)]
    fn figures_back(&self, _exp: &Exponential, classes: &[usize], reads: &[Vec<i32>], scan: &RingScan, mut d_after: Vec<Vec<Vec<Vec<i128>>>>, d_q: Vec<Vec<Vec<i128>>>, mut d_stride: Vec<Vec<Vec<i128>>>, g: &mut [i128]) -> Result<()> {
        let off = self.offsets();
        let ln2 = ln2_face();
        let (stride_at, kern_at, table_at) = ring_starts();
        let zero = vec![0i32; self.width];
        let read = |t: usize| -> &[i32] { if reads.get(t).is_some_and(|r| r.len() == self.width) { &reads[t] } else { &zero } };
        let nf = scan.figures.len();
        let rd = &scan.read;
        let kern = |g: &mut [i128], c: usize, ring: usize, dk: &[i128]| {
            let dens = &rd.kernels[c][ring];
            for (d, v) in softmax2_back(dens, dk, ln2).into_iter().enumerate() {
                g[off.kernels + c * ring_sum() + kern_at[ring] + d] += v;
            }
        };
        // the figures, last first: each figure's steps back to its first place, then its prediction into its heads and its stores
        for f in (0..nf).rev() {
            let fig = &scan.figures[f];
            for (k, &t) in fig.places.iter().enumerate().rev() {
                let c = classes[t];
                for (ring, &q) in RINGS.iter().enumerate() {
                    let us = units(q);
                    let dp = d_after[f][k][ring].clone();
                    if dp.iter().all(|&v| v == 0) {
                        continue;
                    }
                    let before = if k == 0 { delta0(q) } else { fig.after[k - 1][ring].clone() };
                    let m = permuted(&before, &fig.stride[ring], &us, q);
                    let kd = &rd.kernels[c][ring];
                    // P′ = M ⊛ K: into K and M
                    let mut dk = vec![0i128; q];
                    let mut dm = vec![0i128; q];
                    for u in 0..q {
                        for d in 0..q {
                            let v = dp[(u + d) % q];
                            dk[d] += release(i128::from(m[u]) * v, DENSITY_BITS);
                            dm[u] += release(i128::from(kd[d]) * v, DENSITY_BITS);
                        }
                    }
                    kern(g, c, ring, &dk);
                    if k > 0 {
                        let mut db = vec![0i128; q];
                        for (i, &b) in us.iter().enumerate() {
                            for s in 0..q {
                                let v = dm[(b * s) % q];
                                db[s] += release(i128::from(fig.stride[ring][i]) * v, DENSITY_BITS);
                                d_stride[f][ring][i] += release(i128::from(before[s]) * v, DENSITY_BITS);
                            }
                        }
                        for (slot, v) in d_after[f][k - 1][ring].iter_mut().zip(&db) {
                            *slot += v;
                        }
                    }
                }
            }
            let r0 = read(fig.start);
            let head_back = |g: &mut [i128], h: usize, dl: i128| {
                g[off.biases + h] += dl;
                for (slot, &r) in g[off.slopes + h * self.width..off.slopes + (h + 1) * self.width].iter_mut().zip(r0) {
                    *slot += dl * i128::from(r);
                }
            };
            // the stride's heads
            for ring in 0..RINGS.len() {
                for (i, dl) in softmax2_back(&fig.stride[ring], &d_stride[f][ring], ln2).into_iter().enumerate() {
                    head_back(g, stride_at[ring] + i, dl);
                }
            }
            // the prediction: Q = Σ_o w_o Q_o, Q_o = Σ_xy A(x) B(y) T_o[x][y]
            let mut dw = vec![0i128; SLOTS];
            let (mut dalpha, mut dbeta2) = (vec![0i128; STORES], vec![0i128; STORES]);
            let mut dstores: Vec<Vec<Vec<i128>>> = (0..STORES).map(|_| RINGS.iter().map(|&q| vec![0i128; q]).collect()).collect();
            for (ring, &q) in RINGS.iter().enumerate() {
                let pr = &fig.predicted[ring];
                let dq = &d_q[f][ring];
                if dq.iter().all(|&v| v == 0) {
                    continue;
                }
                let (mut da, mut db) = (vec![0i128; q], vec![0i128; q]);
                for o in 0..SLOTS {
                    dw[o] += release(dq.iter().zip(&pr.slot_q[o]).map(|(&d, &s)| d * i128::from(s)).sum(), DENSITY_BITS);
                    let w = i128::from(fig.weights[o]);
                    let base = off.tables + table_at[ring] + o * q * q * q;
                    for x in 0..q {
                        for y in 0..q {
                            let row = &rd.tables[ring][o][x * q + y];
                            // into the table row: w A(x) B(y) dQ(r)
                            let wab = release(release(w * i128::from(pr.a[x]), DENSITY_BITS) * i128::from(pr.b[y]), DENSITY_BITS);
                            if wab != 0 {
                                let dt: Vec<i128> = dq.iter().map(|&d| release(wab * d, DENSITY_BITS)).collect();
                                for (r, v) in softmax2_back(row, &dt, ln2).into_iter().enumerate() {
                                    g[base + (x * q + y) * q + r] += v;
                                }
                            }
                            // into the inputs: w Σ_r T(r) dQ(r)
                            let tq = release(row.iter().zip(dq).map(|(&tr, &d)| i128::from(tr) * d).sum(), DENSITY_BITS);
                            let wt = release(w * tq, DENSITY_BITS);
                            da[x] += release(wt * i128::from(pr.b[y]), DENSITY_BITS);
                            db[y] += release(wt * i128::from(pr.a[x]), DENSITY_BITS);
                        }
                    }
                }
                // A = Σ α_i S_i, B = Σ β′_j S_j
                for i in 0..STORES {
                    let s: Vec<u64> = fig.stores[i].map_or_else(|| uniform(q), |sf| scan.figures[sf].closed()[ring].clone());
                    dalpha[i] += release(s.iter().zip(&da).map(|(&sx, &d)| i128::from(sx) * d).sum(), DENSITY_BITS);
                    dbeta2[i] += release(s.iter().zip(&db).map(|(&sx, &d)| i128::from(sx) * d).sum(), DENSITY_BITS);
                    for x in 0..q {
                        dstores[i][ring][x] += release(i128::from(fig.alpha[i]) * da[x] + i128::from(fig.beta2[i]) * db[x], DENSITY_BITS);
                    }
                }
            }
            // w_o = Σ_k γ_k π_o(c_k): into γ and the operators
            let mut dgamma = vec![0i128; STORES];
            for (k, (class, pi)) in fig.store_pi.iter().enumerate() {
                dgamma[k] = release(pi.iter().zip(&dw).map(|(&p, &d)| i128::from(p) * d).sum(), DENSITY_BITS);
                if let Some(c) = class.filter(|&c| c < self.alphabet) {
                    let dpi: Vec<i128> = dw.iter().map(|&d| release(i128::from(fig.gamma[k]) * d, DENSITY_BITS)).collect();
                    for (o, v) in softmax2_back(pi, &dpi, ln2).into_iter().enumerate() {
                        g[off.ops + c * SLOTS + o] += v;
                    }
                }
            }
            for (which, (dens, dd)) in [(&fig.alpha, &dalpha), (&fig.beta2, &dbeta2), (&fig.gamma, &dgamma)].into_iter().enumerate() {
                for (i, dl) in softmax2_back(dens, dd, ln2).into_iter().enumerate() {
                    head_back(g, address_head(which, i), dl);
                }
            }
            // the stores are earlier figures' closed densities: their covector joins those figures' last place
            for (i, s) in fig.stores.iter().enumerate() {
                if let Some(sf) = *s {
                    if let Some(last) = d_after[sf].last_mut() {
                        for (ring, v) in dstores[i].iter().enumerate() {
                            for (slot, &x) in last[ring].iter_mut().zip(v) {
                                *slot += x;
                            }
                        }
                    }
                }
            }
        }
                Ok(())
    }

    /// The code of the written class at each compared place under the joined face, on `2^(−20)` bits.
    pub fn codes(&self, classes: &[usize], scan: &RingScan) -> Vec<(usize, i64)> {
        scan.compared.iter().map(|cp| (cp.t, face_code(cp.joined.masses[classes[cp.t]].max(1), cp.joined.total))).collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field::READ_BITS;

    fn face_of(masses: Vec<u128>) -> TowerFace {
        let total = masses.iter().sum();
        TowerFace { masses, total }
    }

    /// A small alphabet: digits 0-9 at classes 0-9, `*` 10, `=` 11, the ground 12, the mark 13.
    const A: usize = 14;
    const D: usize = 3;

    fn passage(text: &str) -> Vec<usize> {
        text.bytes()
            .map(|b| match b {
                b'0'..=b'9' => (b - b'0') as usize,
                b'*' => 10,
                b'=' => 11,
                b' ' => 12,
                b'\n' => 13,
                _ => panic!("no class"),
            })
            .collect()
    }

    fn her(n: usize, seed: u64) -> Vec<Option<TowerFace>> {
        let mut z = seed;
        (0..n)
            .map(|t| {
                (t > 0).then(|| {
                    face_of(
                        (0..A)
                            .map(|_| {
                                z = z.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                                u128::from(z.rotate_left(31) % 1000 + 1) << (FACE_BITS + MATERIAL_BITS)
                            })
                            .collect(),
                    )
                })
            })
            .collect()
    }

    fn reads(n: usize, seed: u64) -> Vec<Vec<i32>> {
        let mut z = seed;
        (0..n)
            .map(|_| {
                (0..D)
                    .map(|_| {
                        z = z.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                        (z.rotate_left(24) % (2 << FACE_BITS)) as i32 - (1 << FACE_BITS)
                    })
                    .collect()
            })
            .collect()
    }

    /// [definition] Founded at zero the joined face is her face, bit for bit, at every compared place, and the rows' text reads back.
    #[test]
    fn founded_at_zero_the_ring_leaves_her_face_as_it_stands() {
        let exp = Exponential::new(FACE_BITS);
        let rows = RingRows::founded(A, D, 13, 12).unwrap();
        let classes = passage("12 * 7 = 84\n345 * 6 = 2070\n");
        let (her, reads) = (her(classes.len(), 7), reads(classes.len(), 9));
        let scan = rows.scan(&exp, &classes, &reads, &her).unwrap();
        assert!(!scan.compared.is_empty() && scan.figures.len() >= 8);
        for cp in &scan.compared {
            assert!(cp.terms.iter().all(|&l| l == 0), "place {}: terms {:?}", cp.t, cp.terms);
            assert_eq!(&cp.joined, her[cp.t].as_ref().unwrap(), "place {}: the joined face is hers", cp.t);
        }
        let text = rows.to_text();
        let mut lines = text.lines().peekable();
        let head = lines.next().unwrap();
        assert_eq!(RingRows::from_text(head, &mut lines).unwrap(), rows);
        assert_eq!(rows.material().len(), rows.len());
    }

    /// [definition] Planted rows that read each digit's value on every ring, the stride ten and the record's operands at the fourth and
    /// second figures back (`A * B = C`), with the product's table at the operator `*`, make the joined face favour the answer's true
    /// last digit over every other at its last place, where her own face is flat.
    #[test]
    fn a_planted_ring_predicts_a_products_last_digit() {
        let exp = Exponential::new(FACE_BITS);
        let mut rows = RingRows::founded(A, D, 13, 12).unwrap();
        let big = 40i32 << FACE_BITS; // a sharp density: 2^40 against the rest
        let (stride_at, kern_at, table_at) = ring_starts();
        for (ring, &q) in RINGS.iter().enumerate() {
            for c in 0..10 {
                rows.kernels[c * ring_sum() + kern_at[ring] + c % q] = big;
            }
            let us = units(q);
            let i10 = us.iter().position(|&b| b == 10 % q).unwrap();
            rows.biases[stride_at[ring] + i10] = big;
            for x in 0..q {
                for y in 0..q {
                    rows.tables[table_at[ring] + (x * q + y) * q + (x * y) % q] = big;
                }
            }
        }
        rows.ops[10 * SLOTS] = big; // `*` is slot 0
        rows.biases[address_head(0, 3)] = big; // the first operand: the fourth figure back
        rows.biases[address_head(1, 1)] = big; // the second: the second back
        rows.biases[address_head(2, 2)] = big; // the operator: the third back
        rows.biases[gate_head()] = big; // the gate open
        let text = "345 * 6 = 2070";
        let classes = passage(text);
        let n = classes.len();
        let flat: Vec<Option<TowerFace>> = (0..n).map(|t| (t == n - 1).then(|| face_of(vec![1u128 << (FACE_BITS + MATERIAL_BITS); A]))).collect();
        let scan = rows.scan(&exp, &classes, &vec![vec![0; D]; n], &flat).unwrap();
        let cp = scan.compared.iter().find(|c| c.t == n - 1).unwrap();
        let best = (0..10).max_by_key(|&a| cp.joined.masses[a]).unwrap();
        assert_eq!(best, 0, "the answer's last digit: terms {:?}", &cp.terms[..10]);
        assert!(cp.joined.masses[0] > 64 * cp.joined.masses[1], "the true digit stands far over its neighbours");
    }

    /// [definition] The return is the code's covector: at each of a sample of entries, the code's change under a small move of the
    /// entry matches the covector times the move within the grains' rounding.
    #[test]
    fn the_rings_return_is_the_codes_covector() {
        let exp = Exponential::new(FACE_BITS);
        let mut rows = RingRows::founded(A, D, 13, 12).unwrap();
        let mut z = 0x7269_6e67u64;
        let mut draw = |span: i32| {
            z = z.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            ((z.rotate_left(31) % (2 * span as u64 + 1)) as i64 - i64::from(span)) as i32
        };
        let mut m = rows.material();
        for v in m.iter_mut() {
            *v = draw(3 << FACE_BITS);
        }
        rows.set_material(&m).unwrap();
        let classes = passage("12 * 7 = 84\n345 * 6 = 2070\n");
        let (her, reads) = (her(classes.len(), 3), reads(classes.len(), 5));
        let code = |rows: &RingRows| -> i128 {
            let scan = rows.scan(&exp, &classes, &reads, &her).unwrap();
            rows.codes(&classes, &scan).iter().map(|&(_, c)| i128::from(c)).sum()
        };
        let scan = rows.scan(&exp, &classes, &reads, &her).unwrap();
        let mut g = vec![0i128; rows.len()];
        rows.returned(&exp, &classes, &classes, &reads, &scan, &mut g).unwrap();
        let off = rows.offsets();
                let mut checked = 0;
        let mut agreed = 0;
        for i in (0..rows.len()).step_by(97) {
            let slope = i >= off.slopes && i < off.biases;
            // a table's entry moves its prediction a little at many places, each read through z's grain (2^(−16) bits, sixteen of the
            // code's grains), so it is moved half a bit; a slope by 2^19 material grains; any other logit an eighth of a bit. The code's
            // change is read both ways and halved (the central difference), so the exponential's curvature does not stand in it.
            let table = i >= off.tables && i < off.slopes;
            let step = if slope { 1i32 << (MATERIAL_BITS - 5) } else if table { 1i32 << (FACE_BITS - 1) } else { 1i32 << (FACE_BITS - 3) };
            let moved = |by: i32| {
                let mut moved = rows.clone();
                let mut mm = moved.material();
                mm[i] += by;
                moved.set_material(&mm).unwrap();
                code(&moved)
            };
            // the code on 2^(−20) bits; a logit's covector is a bit a bit on 2^(−24), a slope's that times the read on 2^(−40)
            let seen = (moved(step) - moved(-step)) / 2;
            let want = if slope { (g[i] * i128::from(step)) >> (MATERIAL_BITS + READ_BITS) } else { (g[i] * i128::from(step)) >> READ_BITS };
            if want.abs() > 8 || seen.abs() > 8 {
                checked += 1;
                if (seen - want).abs() <= want.abs() / 8 + if table { 32 } else { 8 } {
                    agreed += 1;
                } else if std::env::var("RING_DEBUG").is_ok() {
                    let block = if i < off.ops { "kernel" } else if i < off.tables { "ops" } else if i < off.slopes { "tables" } else if i < off.biases { "slopes" } else { "biases" };
                    eprintln!("{block} {i}: seen {seen} want {want}");
                }
            }
        }
        assert!(checked >= 20 && agreed * 10 >= checked * 9, "{agreed} of {checked} entries agree");
    }

    /// Rows with every block drawn within `span` bits of zero (a slope within `span` material grains of it).
    fn drawn(seed: u64, span: i32) -> RingRows {
        let mut rows = RingRows::founded(A, D, 13, 12).unwrap();
        let mut z = seed;
        let mut m = rows.material();
        for v in m.iter_mut() {
            z = z.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            *v = ((z.rotate_left(31) % (2 * span as u64 + 1)) as i64 - i64::from(span)) as i32;
        }
        rows.set_material(&m).unwrap();
        rows
    }

    /// [definition; R2] A shut ahead head (its bias at the floor) is the join without it, bit for bit: the scan's faces, the codes and the
    /// return on every other row; its own rows take no covector. The rows' text with the two lines reads back.
    #[test]
    fn a_shut_ahead_head_is_the_join_without_it_bit_for_bit() {
        let exp = Exponential::new(FACE_BITS);
        let rows = drawn(0x5368_7574, 3 << FACE_BITS);
        let mut ahead = vec![1 << FACE_BITS; D];
        ahead.push(i32::MIN);
        let shut = rows.clone().with_ahead((0..10).collect(), ahead).unwrap();
        assert_eq!(shut.len(), rows.len() + D + 1);
        let text = shut.to_text();
        let mut lines = text.lines().peekable();
        let head = lines.next().unwrap();
        assert_eq!(RingRows::from_text(head, &mut lines).unwrap(), shut, "the rows with the check one place ahead read back");
        let classes = passage("12 * 7 = 84\n345 * 6 = 2070\n8 * 6 = 48\n");
        let (her, reads) = (her(classes.len(), 11), reads(classes.len(), 13));
        let (a, b) = (rows.scan(&exp, &classes, &reads, &her).unwrap(), shut.scan(&exp, &classes, &reads, &her).unwrap());
        assert!(b.compared.iter().all(|cp| cp.ahead.is_none()), "a shut head weighs nothing at any place");
        assert_eq!(a.compared.iter().map(|cp| &cp.joined).collect::<Vec<_>>(), b.compared.iter().map(|cp| &cp.joined).collect::<Vec<_>>());
        assert_eq!(rows.codes(&classes, &a), shut.codes(&classes, &b));
        let (mut ga, mut gb) = (vec![0i128; rows.len()], vec![0i128; shut.len()]);
        rows.returned(&exp, &classes, &classes, &reads, &a, &mut ga).unwrap();
        shut.returned(&exp, &classes, &classes, &reads, &b, &mut gb).unwrap();
        assert_eq!(&gb[..rows.len()], &ga[..]);
        assert!(gb[rows.len()..].iter().all(|&v| v == 0));
    }

    /// [definition; R2] Planted rows that read each digit's value on every ring and the product's table, with the gate shut and the ahead
    /// head open, make the joined face favour the true leading digit of `8 * 6 = 48` at its first place, where her face is flat and the
    /// check at the close reads nothing: only `4` has a next digit with which the figure closes on all four rings.
    #[test]
    fn the_check_one_place_ahead_favours_a_products_leading_digit() {
        let exp = Exponential::new(FACE_BITS);
        let mut rows = RingRows::founded(A, D, 13, 12).unwrap();
        let big = 40i32 << FACE_BITS;
        let (stride_at, kern_at, table_at) = ring_starts();
        for (ring, &q) in RINGS.iter().enumerate() {
            for c in 0..10 {
                rows.kernels[c * ring_sum() + kern_at[ring] + c % q] = big;
            }
            let us = units(q);
            rows.biases[stride_at[ring] + us.iter().position(|&b| b == 10 % q).unwrap()] = big;
            for x in 0..q {
                for y in 0..q {
                    rows.tables[table_at[ring] + (x * q + y) * q + (x * y) % q] = big;
                }
            }
        }
        rows.ops[10 * SLOTS] = big;
        rows.biases[address_head(0, 3)] = big;
        rows.biases[address_head(1, 1)] = big;
        rows.biases[address_head(2, 2)] = big;
        rows.biases[gate_head()] = -big; // the check at the close shut
        let mut ahead = vec![0; D];
        ahead.push(big); // the check one place ahead open
        let rows = rows.with_ahead((0..10).collect(), ahead).unwrap();
        let classes = passage("8 * 6 = 48");
        let n = classes.len();
        let at = n - 2;
        let flat: Vec<Option<TowerFace>> = (0..n).map(|t| (t == at).then(|| face_of(vec![1u128 << (FACE_BITS + MATERIAL_BITS); A]))).collect();
        let scan = rows.scan(&exp, &classes, &vec![vec![0; D]; n], &flat).unwrap();
        let cp = scan.compared.iter().find(|c| c.t == at).unwrap();
        let ah = cp.ahead.as_ref().expect("the ahead head weighs the place");
        let best = (0..10).max_by_key(|&a| cp.joined.masses[a]).unwrap();
        assert_eq!(best, 4, "the leading digit: r1 {:?}", &ah.r1[..10]);
        assert!(cp.joined.masses[4] > 64 * (0..10).filter(|&a| a != 4).map(|a| cp.joined.masses[a]).max().unwrap(), "the true digit stands far over every other");
    }

    /// [definition; R2] With the check one place ahead the return is still the code's covector: every entry of the ahead head and a
    /// sample of every block, by the central difference, as for the join without it.
    #[test]
    fn with_the_check_one_place_ahead_the_return_is_the_codes_covector() {
        let exp = Exponential::new(FACE_BITS);
        let mut ahead: Vec<i32> = (0..D as i32).map(|i| (i - 1) << (MATERIAL_BITS - 2)).collect();
        ahead.push(-1 << FACE_BITS);
        let rows = drawn(0x6168_6561, 3 << FACE_BITS).with_ahead((0..10).collect(), ahead).unwrap();
        let classes = passage("12 * 7 = 84\n345 * 6 = 2070\n8 * 6 = 48\n");
        let (her, reads) = (her(classes.len(), 3), reads(classes.len(), 5));
        let code = |rows: &RingRows| -> i128 {
            let scan = rows.scan(&exp, &classes, &reads, &her).unwrap();
            rows.codes(&classes, &scan).iter().map(|&(_, c)| i128::from(c)).sum()
        };
        let scan = rows.scan(&exp, &classes, &reads, &her).unwrap();
        assert!(scan.compared.iter().filter(|cp| cp.ahead.is_some()).count() * 2 > scan.compared.len(), "the ahead head weighs most places");
        let mut g = vec![0i128; rows.len()];
        rows.returned(&exp, &classes, &classes, &reads, &scan, &mut g).unwrap();
        let off = rows.offsets();
        let (mut checked, mut agreed, mut ahead_checked) = (0, 0, 0);
        let sample: Vec<usize> = (0..off.ahead).step_by(53).chain(off.ahead..off.end).collect();
        for i in sample {
            let slope = (i >= off.slopes && i < off.biases) || (i >= off.ahead && i < off.end - 1);
            let table = i >= off.tables && i < off.slopes;
            let step = if slope { 1i32 << (MATERIAL_BITS - 5) } else if table { 1i32 << (FACE_BITS - 1) } else { 1i32 << (FACE_BITS - 3) };
            let moved = |by: i32| {
                let mut moved = rows.clone();
                let mut mm = moved.material();
                mm[i] += by;
                moved.set_material(&mm).unwrap();
                code(&moved)
            };
            let seen = (moved(step) - moved(-step)) / 2;
            let want = if slope { (g[i] * i128::from(step)) >> (MATERIAL_BITS + READ_BITS) } else { (g[i] * i128::from(step)) >> READ_BITS };
            if want.abs() > 8 || seen.abs() > 8 {
                checked += 1;
                ahead_checked += usize::from(i >= off.ahead);
                if (seen - want).abs() <= want.abs() / 8 + if table { 32 } else { 8 } {
                    agreed += 1;
                } else if std::env::var("RING_DEBUG").is_ok() {
                    eprintln!("{i}: seen {seen} want {want}");
                }
            }
        }
        assert!(ahead_checked >= 3, "the ahead head's entries move the code");
        assert!(checked >= 20 && agreed * 10 >= checked * 9, "{agreed} of {checked} entries agree");
    }

    /// A medium of `n` places, `D` wide on `2^(−16)`, drawn from a seed.
    fn medium(n: usize, seed: u64) -> Vec<Vec<i64>> {
        let mut z = seed;
        (0..n)
            .map(|_| {
                (0..D)
                    .map(|_| {
                        z = z.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                        (z.rotate_left(29) % (4 << FACE_BITS)) as i64 - (2 << FACE_BITS)
                    })
                    .collect()
            })
            .collect()
    }

    /// [definition; arm A] Founded at zero the write-back writes nothing at any place, and each figure opens on the medium at the place
    /// before it, read as her read is; the rows' text with the `write` line reads back.
    #[test]
    fn a_write_back_founded_at_zero_writes_nothing() {
        let exp = Exponential::new(FACE_BITS);
        let rows = drawn(0x7772_6974, 3 << FACE_BITS).with_write(vec![0; 2 * ring_sum() * D]).unwrap();
        let text = rows.to_text();
        let mut lines = text.lines().peekable();
        let head = lines.next().unwrap();
        assert_eq!(RingRows::from_text(head, &mut lines).unwrap(), rows);
        let classes = passage("12 * 7 = 84\n345 * 6 = 2070\n");
        let x0 = medium(classes.len(), 17);
        let w = rows.scan_written(&exp, &rows.read(&exp), &classes, &x0, 1).unwrap();
        assert!(w.known.iter().chain(&w.open).all(|s| s.as_ref().is_none_or(|v| v.iter().all(|&x| x == 0))));
        for f in &w.scan.figures {
            let (mut r, mut sc) = (Vec::new(), Vec::new());
            crate::contact::lane_chart(&x0[f.start.saturating_sub(1)], 1, &mut r, &mut sc).unwrap();
            assert_eq!(w.reads[f.start], r, "figure at {}: its heads read the medium at the place before", f.start);
        }
        assert!(!w.closes.is_empty());
    }

    /// [definition; A2] Writing news, a ring whose figures close flat and whose stores are flat writes exactly zero at every place, however
    /// large its encodings: what a bracket's or a word's figure writes under flat kernels.
    #[test]
    fn a_flat_ring_writing_news_writes_nothing() {
        let exp = Exponential::new(FACE_BITS);
        let mut z = 0x6e657773u64;
        let write: Vec<i32> = (0..2 * ring_sum() * D)
            .map(|_| {
                z = z.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                (z.rotate_left(31) % (2 << MATERIAL_BITS)) as i32 - (1 << MATERIAL_BITS)
            })
            .collect();
        let mut rows = RingRows::founded(A, D, 13, 12).unwrap().with_write(write).unwrap();
        rows.news = true;
        let classes = passage("12 * 7 = 84\n345 * 6 = 2070\n");
        let w = rows.scan_written(&exp, &rows.read(&exp), &classes, &medium(classes.len(), 7), 1).unwrap();
        assert!(w.known.iter().chain(&w.open).all(|s| s.as_ref().is_none_or(|v| v.iter().all(|&x| x == 0))), "a flat ring's news is zero");
        let text = rows.to_text();
        let mut lines = text.lines().peekable();
        let head = lines.next().unwrap();
        assert_eq!(RingRows::from_text(head, &mut lines).unwrap(), rows, "the `news` line reads back");
    }

    /// [definition; A3] With the ring's rows held, its return writes into the two encodings alone; the rows read back with `held`.
    #[test]
    fn a_held_ring_returns_into_its_encodings_alone() {
        let exp = Exponential::new(FACE_BITS);
        let mut z = 0x68656c64u64;
        let write: Vec<i32> = (0..2 * ring_sum() * D)
            .map(|_| {
                z = z.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                (z.rotate_left(31) % (2 << MATERIAL_BITS)) as i32 - (1 << MATERIAL_BITS)
            })
            .collect();
        let mut rows = drawn(0x6865_6c64, 3 << FACE_BITS).with_write(write).unwrap();
        (rows.news, rows.held) = (true, true);
        let text = rows.to_text();
        let mut lines = text.lines().peekable();
        let head = lines.next().unwrap();
        assert_eq!(RingRows::from_text(head, &mut lines).unwrap(), rows, "the `news held` line reads back");
        let classes = passage("12 * 7 = 84\n345 * 6 = 2070\n");
        let n = classes.len();
        let w = rows.scan_written(&exp, &rows.read(&exp), &classes, &medium(n, 3), 1).unwrap();
        let mut g = vec![0i128; rows.len()];
        rows.returned_written(&exp, &classes, &w, &medium(n, 5), &medium(n, 7), &mut g).unwrap();
        let off = rows.offsets();
        assert!(g[..off.write].iter().all(|&v| v == 0), "the held rows take no covector");
        assert!(g[off.write..].iter().any(|&v| v != 0), "the encodings take theirs");
    }

    /// [definition; arm B′] Read from its consumers, the closures' encoding `E_w` takes the covector given at the closing places and the
    /// prediction's `E_q` the pass's own: each block equals the plain return's from that covector alone; the rows read back with
    /// `consumers`, and the withheld targets are the closing places'.
    #[test]
    fn read_from_its_consumers_each_encoding_takes_its_own_covector() {
        let exp = Exponential::new(FACE_BITS);
        let mut z = 0x636f6e73u64;
        let write: Vec<i32> = (0..2 * ring_sum() * D)
            .map(|_| {
                z = z.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                (z.rotate_left(31) % (2 << MATERIAL_BITS)) as i32 - (1 << MATERIAL_BITS)
            })
            .collect();
        let mut rows = drawn(0x636f_6e73, 3 << FACE_BITS).with_write(write).unwrap();
        (rows.news, rows.held, rows.consumers) = (true, true, true);
        let text = rows.to_text();
        let mut lines = text.lines().peekable();
        let head = lines.next().unwrap();
        assert_eq!(RingRows::from_text(head, &mut lines).unwrap(), rows, "the `news held consumers` line reads back");
        let classes = passage("12 * 7 = 84\n345 * 6 = 2070\n");
        let n = classes.len();
        let w = rows.scan_written(&exp, &rows.read(&exp), &classes, &medium(n, 3), 1).unwrap();
        assert!(!w.closes.is_empty(), "figures close on the passage");
        let withheld = RingRows::withheld_at_closes(&w, &classes);
        assert!(withheld.iter().enumerate().all(|(t, &c)| (c == crate::field::UNCOMPARED) == w.closes.iter().any(|&(u, _)| u == t)), "withheld exactly at the closing places");
        let (vk, vo, ck, co) = (medium(n, 5), medium(n, 7), medium(n, 11), medium(n, 13));
        let (mut g, mut own, mut closing) = (vec![0i128; rows.len()], vec![0i128; rows.len()], vec![0i128; rows.len()]);
        rows.returned_written_from(&exp, &classes, &w, &vk, &vo, &ck, &co, &mut g).unwrap();
        rows.returned_written(&exp, &classes, &w, &vk, &vo, &mut own).unwrap();
        rows.returned_written(&exp, &classes, &w, &ck, &co, &mut closing).unwrap();
        let off = rows.offsets();
        let half = ring_sum() * D;
        assert_eq!(g[off.write..off.write + half], closing[off.write..off.write + half], "E_w takes the closing places' covector");
        assert_eq!(g[off.write + half..off.end], own[off.write + half..off.end], "E_q takes the pass's own");
        assert_ne!(closing[off.write..off.write + half], own[off.write..off.write + half], "the two covectors differ at the closures");
    }

    /// [definition; arm B3] Held with its heads freed, the ring's heads (the slopes and biases of the stride heads, the addresses and the
    /// gate) take the figures' covector as the unheld rows' return gives it, while the kernels, the operators and the tables take none,
    /// and the encodings take theirs as before; the rows read back with `held heads`.
    #[test]
    fn held_with_its_heads_freed_only_the_heads_and_encodings_take_a_covector() {
        let exp = Exponential::new(FACE_BITS);
        let mut z = 0x68656164u64;
        let write: Vec<i32> = (0..2 * ring_sum() * D)
            .map(|i| {
                z = z.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                if i < ring_sum() * D { (z.rotate_left(31) % (2 << MATERIAL_BITS)) as i32 - (1 << MATERIAL_BITS) } else { 0 }
            })
            .collect();
        let mut rows = drawn(0x6865_6164, 3 << FACE_BITS).with_write(write).unwrap();
        (rows.news, rows.consumers, rows.closes_only) = (true, true, true);
        let free = rows.clone();
        let mut heads = rows.clone();
        (heads.held, heads.heads_free) = (true, true);
        let text = heads.to_text();
        let mut lines = text.lines().peekable();
        let head = lines.next().unwrap();
        assert_eq!(RingRows::from_text(head, &mut lines).unwrap(), heads, "the `news held heads consumers closes` line reads back");
        let classes = passage("12 * 7 = 84\n345 * 6 = 2070\n8 * 6 = 48\n");
        let n = classes.len();
        let w = rows.scan_written(&exp, &rows.read(&exp), &classes, &medium(n, 3), 1).unwrap();
        let (vk, vo) = (medium(n, 5), medium(n, 7));
        let (mut gf, mut gh) = (vec![0i128; rows.len()], vec![0i128; rows.len()]);
        free.returned_written(&exp, &classes, &w, &vk, &vo, &mut gf).unwrap();
        heads.returned_written(&exp, &classes, &w, &vk, &vo, &mut gh).unwrap();
        let off = rows.offsets();
        assert!(gh[off.kernels..off.slopes].iter().all(|&v| v == 0), "the kernels, the operators and the tables take none");
        assert_eq!(gh[off.slopes..off.ahead], gf[off.slopes..off.ahead], "the heads take what the unheld return gives them");
        assert!(gh[off.slopes..off.ahead].iter().any(|&v| v != 0), "the heads take a covector");
        assert_eq!(gh[off.write..], gf[off.write..], "the encodings take theirs");
        assert!(gf[off.kernels..off.slopes].iter().any(|&v| v != 0), "unheld, the kernels, operators or tables take one");
    }

    /// [definition; arm B2] Where the closures alone write, no figure's prediction reaches the medium and `E_q` takes no covector, while
    /// `E_w`'s is the one it takes with the predictions writing; the rows read back with `closes`.
    #[test]
    fn where_the_closures_alone_write_the_prediction_writes_and_takes_nothing() {
        let exp = Exponential::new(FACE_BITS);
        let mut z = 0x636c6f73u64;
        let write: Vec<i32> = (0..2 * ring_sum() * D)
            .map(|i| {
                z = z.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                if i < ring_sum() * D { (z.rotate_left(31) % (2 << MATERIAL_BITS)) as i32 - (1 << MATERIAL_BITS) } else { 0 }
            })
            .collect();
        let mut rows = drawn(0x636c_6f73, 3 << FACE_BITS).with_write(write).unwrap();
        (rows.news, rows.held, rows.consumers) = (true, true, true);
        let mut closes = rows.clone();
        closes.closes_only = true;
        let text = closes.to_text();
        let mut lines = text.lines().peekable();
        let head = lines.next().unwrap();
        assert_eq!(RingRows::from_text(head, &mut lines).unwrap(), closes, "the `news held consumers closes` line reads back");
        let classes = passage("12 * 7 = 84\n345 * 6 = 2070\n");
        let n = classes.len();
        let x0 = medium(n, 3);
        let (w, wc) = (rows.scan_written(&exp, &rows.read(&exp), &classes, &x0, 1).unwrap(), closes.scan_written(&exp, &closes.read(&exp), &classes, &x0, 1).unwrap());
        assert_eq!(w.known, wc.known, "the closures write as before (E_q at zero)");
        let (vk, vo) = (medium(n, 5), medium(n, 7));
        let (mut g, mut gc) = (vec![0i128; rows.len()], vec![0i128; rows.len()]);
        rows.returned_written(&exp, &classes, &w, &vk, &vo, &mut g).unwrap();
        closes.returned_written(&exp, &classes, &wc, &vk, &vo, &mut gc).unwrap();
        let (off, half) = (rows.offsets(), ring_sum() * D);
        assert_eq!(gc[off.write..off.write + half], g[off.write..off.write + half], "E_w takes the same covector");
        assert!(g[off.write + half..off.end].iter().any(|&v| v != 0), "with the predictions writing, E_q takes one");
        assert!(gc[off.write + half..off.end].iter().all(|&v| v == 0), "with the closures alone, E_q takes none");
    }

    /// [definition; A2] Writing news, the write-back's return is still its sources' covector (`Q₀` read as a baseline: the central
    /// difference moves it too, so the sample keeps to the entries that do not reach it: the kernels, the stride and the encodings).
    #[test]
    fn writing_news_the_return_is_its_sources_covector() {
        let exp = Exponential::new(FACE_BITS);
        let half = ring_sum() * D;
        let mut z = 0x6e77u64;
        let write: Vec<i32> = (0..2 * half)
            .map(|i| {
                z = z.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                if i < half { 0 } else { (z.rotate_left(31) % (2 << MATERIAL_BITS)) as i32 - (1 << MATERIAL_BITS) }
            })
            .collect();
        let mut rows = drawn(0x6e62_6163, 3 << FACE_BITS).with_write(write).unwrap();
        rows.news = true;
        let classes = passage("12 * 7 = 84\n345 * 6 = 2070\n8 * 6 = 48\n");
        let n = classes.len();
        let x0 = medium(n, 23);
        let (vk, vo) = (medium(n, 29), medium(n, 31));
        let reading = |rows: &RingRows| -> i128 {
            let w = rows.scan_written(&exp, &rows.read(&exp), &classes, &x0, 1).unwrap();
            let dot = |v: &[Vec<i64>], s: &[Option<Vec<i64>>]| -> i128 { s.iter().zip(v).map(|(s, v)| s.as_ref().map_or(0, |s| s.iter().zip(v).map(|(&a, &b)| i128::from(a) * i128::from(b)).sum())).sum() };
            dot(&vk, &w.known) + dot(&vo, &w.open)
        };
        let w = rows.scan_written(&exp, &rows.read(&exp), &classes, &x0, 1).unwrap();
        let mut g = vec![0i128; rows.len()];
        rows.returned_written(&exp, &classes, &w, &vk, &vo, &mut g).unwrap();
        let off = rows.offsets();
        let (stride_at, _, _) = ring_starts();
        let strides: Vec<usize> = (0..RINGS.iter().map(|&q| units(q).len()).sum::<usize>()).flat_map(|h| [off.biases + stride_at[0] + h]).collect();
        let (mut checked, mut agreed) = (0, 0);
        for i in (off.kernels..off.ops).step_by(37).chain(strides).chain((off.write + half..off.end).step_by(97)) {
            let material = i >= off.write;
            let step = if material { 1i32 << (MATERIAL_BITS - 5) } else { 1i32 << (FACE_BITS - 3) };
            let moved = |by: i32| {
                let mut moved = rows.clone();
                let mut mm = moved.material();
                mm[i] += by;
                moved.set_material(&mm).unwrap();
                reading(&moved)
            };
            let seen = (moved(step) - moved(-step)) / 2;
            let want = if material { (g[i] * i128::from(step)) >> MATERIAL_BITS } else { g[i] * i128::from(step) };
            if want.abs() > (1 << (FACE_BITS + 4)) || seen.abs() > (1 << (FACE_BITS + 4)) {
                checked += 1;
                if (seen - want).abs() <= want.abs() / 8 + (1 << (FACE_BITS + 2)) {
                    agreed += 1;
                } else if std::env::var("RING_DEBUG").is_ok() {
                    eprintln!("{i}: seen {seen} want {want}");
                }
            }
        }
        eprintln!("NEWS_DIFFERENCE {agreed} of {checked} entries agree");
        assert!(checked >= 10 && agreed * 10 >= checked * 9, "{agreed} of {checked} entries agree");
    }

    /// [definition; arm A] The write-back's return is the covector of a reading of its sources: with `L = Σ_t ⟨v_t, s_t⟩` over the known and
    /// open sites' sources and `dx = v`, every sampled entry's central difference matches the return (`E_w` at zero, so no figure's heads read
    /// a written closure and the return's one path is the whole).
    #[test]
    fn the_write_backs_return_is_its_sources_covector() {
        let exp = Exponential::new(FACE_BITS);
        let mut rows = drawn(0x7762_6163, 3 << FACE_BITS);
        let half = ring_sum() * D;
        let mut z = 0x6571u64;
        let write: Vec<i32> = (0..2 * half)
            .map(|i| {
                z = z.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                if i < half { 0 } else { (z.rotate_left(31) % (2 << MATERIAL_BITS)) as i32 - (1 << MATERIAL_BITS) }
            })
            .collect();
        rows = rows.with_write(write).unwrap();
        let classes = passage("12 * 7 = 84\n345 * 6 = 2070\n8 * 6 = 48\n");
        let n = classes.len();
        let x0 = medium(n, 23);
        let (vk, vo) = (medium(n, 29), medium(n, 31));
        let reading = |rows: &RingRows| -> i128 {
            let w = rows.scan_written(&exp, &rows.read(&exp), &classes, &x0, 1).unwrap();
            let dot = |v: &[Vec<i64>], s: &[Option<Vec<i64>>]| -> i128 { s.iter().zip(v).map(|(s, v)| s.as_ref().map_or(0, |s| s.iter().zip(v).map(|(&a, &b)| i128::from(a) * i128::from(b)).sum())).sum() };
            dot(&vk, &w.known) + dot(&vo, &w.open)
        };
        let w = rows.scan_written(&exp, &rows.read(&exp), &classes, &x0, 1).unwrap();
        let mut g = vec![0i128; rows.len()];
        rows.returned_written(&exp, &classes, &w, &vk, &vo, &mut g).unwrap();
        let off = rows.offsets();
        let (mut checked, mut agreed) = (0, 0);
        for i in (0..off.write).step_by(61).chain((off.write + half..off.end).step_by(97)) {
            let material = (i >= off.slopes && i < off.biases) || i >= off.write;
            let table = i >= off.tables && i < off.slopes;
            let step = if material { 1i32 << (MATERIAL_BITS - 5) } else if table { 1i32 << (FACE_BITS - 1) } else { 1i32 << (FACE_BITS - 3) };
            let moved = |by: i32| {
                let mut moved = rows.clone();
                let mut mm = moved.material();
                mm[i] += by;
                moved.set_material(&mm).unwrap();
                reading(&moved)
            };
            let seen = (moved(step) - moved(-step)) / 2;
            let want = if material { (g[i] * i128::from(step)) >> MATERIAL_BITS } else { g[i] * i128::from(step) };
            if want.abs() > (1 << (FACE_BITS + 4)) || seen.abs() > (1 << (FACE_BITS + 4)) {
                checked += 1;
                if (seen - want).abs() <= want.abs() / 8 + (1 << (FACE_BITS + 2)) {
                    agreed += 1;
                } else if std::env::var("RING_DEBUG").is_ok() {
                    eprintln!("{i}: seen {seen} want {want}");
                }
            }
        }
        eprintln!("WRITE_BACK_DIFFERENCE {agreed} of {checked} entries agree");
        assert!(checked >= 20 && agreed * 10 >= checked * 9, "{agreed} of {checked} entries agree");
    }

    /// [measurement] The scan's and the return's time on a passage of the line's alphabet and read (a ruler of the realization, run by
    /// hand: `cargo test --release -p holonics-engine ring::tests::time_ -- --ignored --nocapture`).
    #[test]
    #[ignore]
    fn time_a_scan_and_its_return_at_the_lines_alphabet() {
        let (a, d) = (257usize, 224usize);
        let exp = Exponential::new(FACE_BITS);
        let mut rows = RingRows::founded(a, d, 1, 4).unwrap();
        let mut m = rows.material();
        let mut z = 0x7469_6d65u64;
        for v in m.iter_mut() {
            z = z.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            *v = (z.rotate_left(31) % (2 << FACE_BITS)) as i32 - (1 << FACE_BITS);
        }
        rows.set_material(&m).unwrap();
        let n = 350;
        let classes: Vec<usize> = (0..n).map(|t| match t % 9 { 4 => 4, 8 if t % 27 == 26 => 1, _ => 16 + (t * 7) % 60 }).collect();
        let reads: Vec<Vec<i32>> = (0..n).map(|t| (0..d).map(|i| ((t * 31 + i * 17) % 2001) as i32 * 33 - 33_000).collect()).collect();
        let her: Vec<Option<TowerFace>> = (0..n).map(|t| (t > 0).then(|| face_of((0..a).map(|c| (((c * 13 + t) % 97) as u128 + 1) << (FACE_BITS + MATERIAL_BITS)).collect()))).collect();
        // [R2] with the check one place ahead over ten located symbols, where RING_AHEAD is set
        if std::env::var("RING_AHEAD").is_ok() {
            let mut ahead = vec![0; d];
            ahead.push(0);
            rows = rows.with_ahead((16..26).collect(), ahead).unwrap();
        }
        let t0 = std::time::Instant::now();
        let scan = rows.scan(&exp, &classes, &reads, &her).unwrap();
        let t1 = std::time::Instant::now();
        let mut g = vec![0i128; rows.len()];
        rows.returned(&exp, &classes, &classes, &reads, &scan, &mut g).unwrap();
        let t2 = std::time::Instant::now();
        eprintln!("RING_TIME places={n} figures={} compared={} ahead={} scan_ms={} return_ms={}", scan.figures.len(), scan.compared.len(), scan.compared.iter().filter(|cp| cp.ahead.is_some()).count(), (t1 - t0).as_millis(), (t2 - t1).as_millis());
    }
}
