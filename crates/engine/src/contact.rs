//! **The contact and the tick.**
//!
//! `z_ij = 2^(−β) Σ_m [D_m Re(conj(p̃_im) k̃_jm) − D_m²|k̃_jm|²/2] − ⌊log₂|i−j|⌋`, `e_ij = 2^(z_ij)` over the support `S_i^h`;
//! `y_i = conj(U_i) ⊙ Σ e_ij D ṽ_j / Σ e_ij`, released once; `x ← x + O y + b_o` a tick
//!
//! Kind: gate (the lock) then sum over the sources; sum over the ticks. Kernels: `field_chart`, `field_affine_two_*`, `field_unit*`, `field_frame*`,
//! `field_classes`, `field_sums`, `field_row_currents`, `field_held_rows`, `field_mark_shares`, `field_spread` (`hnn/contact.rs`).
//! Lean: `HNN/Contact`, `HNN/ContactBreak`, `HNN/TickBlocks`, `HNN/TickFamily`.
//! Atlas: `contact.triad-manley-rowe-gauge`, `hnn.field-energy-opening-words`, `tower.field-growth-by-lanes`, `tower.field-matching-lock`,
//! `tower.field-one-region`, `tower.field-open-row-pairs`, `tower.field-reach-on-clock`, `tower.field-read-free-fall`,
//! `tower.field-site-power-unread`, `tower.field-temperature-log`, `tower.field-tick-running-mean`.
//! Records: `2026-11-01_THE_PROBLEM_IS_ONE_FIELD…`, `2026-11-01_THE_FIELD_DISPERSES…`. The derivations' history is in the records; the items below
//! keep their reasons.

#[allow(unused_imports)]
use crate::field::*;
#[allow(unused_imports)]
use rayon::prelude::*;

/// [definition; agent-inferred, November 1] **The near field**: sites closer than the solenoid's
/// finest joint closure, `0 < |i − j| < lcm(2, 3) = 6`, meet through every head whatever their
/// classes (the dispersing field's §2.4: over six sites the finest dyadic and triadic rings resolve
/// place without winding, and four bytes before a site code it at 1.98 bits, so a byte's own
/// spelling context lies inside it).
pub const NEAR: usize = 6;

/// [measurement; theory, November 25] **What a ruler's cut lets across** ([`Constitution::ruler_cut`]), one bit each. Five stores: the
/// rings' moments with the opening's rows of the places before the cut; the carry circles' charges at the cut; the near field's sites
/// and the strand mates across it; the octave crowds before it that the law gives a definite receiver; and the level's epochs before
/// it. Two ways of hearing a site before the cut one by one: by address (`CUT_CLASSES`: every receiver past the cut hears the definite
/// sites before it that stand in its probe's classes, a definite receiver's far field) and wholly (`CUT_SHARP`: an open place hears
/// every definite site before it, the law's open row). One path the law does not hold (`CUT_OPEN_CROWDS`: an open place hears each
/// octave's crowd before the cut). And one state of what stands before the cut (`CUT_UNTENDED`: its sites stay at their opening
/// through every tick and meet no source, so they are heard as the passage's terrain and never as ticked states). The five stores
/// with `CUT_SHARP` are the law, bit for bit.
pub const CUT_MOMENTS: u16 = 1;
pub const CUT_CIRCLES: u16 = 2;
pub const CUT_NEAR: u16 = 4;
pub const CUT_CROWDS: u16 = 8;
pub const CUT_LEVEL: u16 = 16;
pub const CUT_CLASSES: u16 = 32;
pub const CUT_SHARP: u16 = 64;
pub const CUT_OPEN_CROWDS: u16 = 128;
pub const CUT_UNTENDED: u16 = 256;
/// [measurement; the formal pass, November 26, §8.1 of its record] **The class hairs across a ruler's cut**: every receiver past the cut
/// hears, for each class it probes, the definite sites of that class before the cut as one term, their count `M`, their summed framed
/// key word `K` and value word `V`: a hair at `φ = 0`, which no news has faded. It is scored by the lock against `K/M` with `M` as its
/// multiplier, as an octave's crowd is, at no octave of distance (`agent-inferred`: the hair's fade by news stands where the octave of
/// distance stands, and at `φ = 0` it is one), and its value is `V`. A read of what a hair would carry, before a hair is built.
pub const CUT_HAIRS: u16 = 512;
/// [measurement; the lead, November 26, after the hairs' read at `φ = 0`] **The class hairs at the law's own weights**, with
/// [`CUT_HAIRS`]: each source enters its hair weighted as the law weighs it at that receiver, `w_j = 2^(−f_ij)` with `f_ij` the row's
/// falloff (a turned head's octave of distance, a still head's octave of its class's count), so `M = Σ w_j`, `K = Σ w_j k̃_j`,
/// `V = Σ w_j ṽ_j`. The hair is then its members heard as one mean word at their own weights, and the read parts what the mean word
/// blurs from what the weight drowns (`agent-inferred`: the place clock's falloff stands where the news clock's fade stands).
pub const CUT_HAIRS_WEIGHED: u16 = 1024;
/// [measurement; the formal pass, November 26, §8.3 of its record] **The coherent hairs**, with [`CUT_HAIRS`] and [`CUT_CLASSES`]: a
/// receiver past the cut hears a probed class's sites before it by their hair where the hair's value word stands over chance
/// (`|V|² > Σ w_j² |ṽ_j|²`), and one by one, by address, where it does not.
pub const CUT_HAIRS_COHERENT: u16 = 2048;
/// [measurement] The pairs a ruler's cut lets across, counted as they are read: the sites before the cut, past the near field, a
/// receiver past it hears one by one, and the hairs it hears. A ruler's counters, read and reset by `read-reach` between its settings.
pub static CUT_PAIRS_FAR: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
pub static CUT_PAIRS_HAIR: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
/// [definition; the lead, November 25, Fable's construction] **What a stretch's first place lets across** in a passage read as its
/// consecutive stretches ([`Region::stretches`]): the five stores whole, an open place's hearing of the stretches before its own by its
/// probe's classes and each octave's crowd, and no sharp hearing across (the ruler's mask 191).
pub const JOINED_MASK: u16 = CUT_MOMENTS | CUT_CIRCLES | CUT_NEAR | CUT_CROWDS | CUT_LEVEL | CUT_CLASSES | CUT_OPEN_CROWDS;

/// The most shells a head's classes may carry (`3^7 = 2,187` classes, within the card's `2^12`
/// buckets a head and region).
pub const MAX_CLASS_TRITS: usize = 7;

/// A face carried as a site's state: each class with its share on `2^(−16)` ([`shares`]).
pub type Shares = Vec<(u32, u32)>;

/// [definition; agent-inferred, November 1] **A face as a state** (§21): each class's share of
/// the face, `w_a = m_a 2^16 / Σ m` to the nearest numerator on `2^(−16)` ([`STATE_BITS`]), the
/// classes whose share releases to zero left out. A site carried so opens on `Σ_a w_a E(a)`.
pub fn shares(face: &TowerFace) -> Shares {
    if face.total == 0 {
        return Vec::new();
    }
    face.masses
        .iter()
        .enumerate()
        .filter_map(|(c, &m)| {
            let w = ((m << STATE_BITS) + face.total / 2) / face.total;
            (w > 0).then_some((c as u32, w as u32))
        })
        .collect()
}

/// [measurement; the lead, November 21] **A probe of one tick** ([`Constitution::pass_probed`]): at tick `at`, `perturb` reads the tick's opening
/// state and returns the perturbations to run through that tick (each a list of `(entry, change)`); the pass fills the opening state, the
/// state the tick left, and each perturbed state's state after the tick.
pub(crate) struct TickProbe<'a> {
    pub(crate) at: usize,
    pub(crate) perturb: &'a (dyn Fn(&[i64]) -> Vec<Vec<(usize, i64)>> + Sync),
    pub(crate) before: Vec<i64>,
    pub(crate) after: Vec<i64>,
    pub(crate) outputs: Vec<Vec<i64>>,
}

/// [definition; the formal thread, November 21 (the record of the store's leak, §3)] **A lane leak's strength** ([`Declaration::lane_leak`]):
/// `δ = d/(1 + d)` on `2^(−30)` from a lane's store `d` on the face's grain, to the nearest, `d` read at zero where a deposit left it under.
pub(crate) fn lane_leak_delta(d: i32) -> i64 {
    let d = i128::from(d.max(0));
    div_nearest(d << 30, (1i128 << FACE_BITS) + d) as i64
}

/// [definition; the formal thread, November 21 (corrected 02:52Z: the opening is held)] **The lane leak's tick** (the record's law with the
/// opening held, `x^(k+1) = x⁰ + γ (x^k − x⁰) + g^k`, as `x^(k+1) = x_built^(k+1) − release(δ_ℓ (x^k − x⁰), 30)`): `x` the state the built tick
/// left, `from` the state it began from, `opening` the pass's opening `x⁰` where it is held (a ruler's leak may leak it too), `deltas` one a lane.
/// Why the opening is held (the formal thread's correction): the built tick keeps the opening as a term of its sum, and a leak of the whole
/// state forgets it as `γ^k`, so only the moment's per-tick part would stand.
pub(crate) fn lane_leak_tick(x: &mut [i64], from: &[i64], opening: Option<&[i64]>, deltas: &[i64], dw: usize) -> Result<()> {
    let lw = dw / deltas.len();
    for (i, (xv, &f)) in x.iter_mut().zip(from).enumerate() {
        let dl = deltas[(i % dw) / lw];
        if dl != 0 {
            let moved = i128::from(f) - opening.map_or(0, |o| i128::from(o[i]));
            *xv = fit64(i128::from(*xv) - release(i128::from(dl) * moved, 30))?;
        }
    }
    Ok(())
}

/// One tick's forward temporaries over a region.
#[derive(Clone, Debug, Default)]
pub(crate) struct TickCell {
    /// The tick's own clocks (§16.44), `None` where they are the pass's (the first tick, or a region with no blank).
    pub(crate) clock: Option<Box<TickClock>>,
    /// [the lead, December 1] Each site's symbol where the chart's facets drive its circles (a known site's class, `None` at an open
    /// place), empty where the field holds no chart or the pass is no strand's ([`crate::field::chart::ChartRows::drive`]).
    pub(crate) facet_classes: Vec<Option<usize>>,
    /// [theory, November 13, the junction record §7] The tick's return, where the tick has one (past the first): each site's chart read `ℓ`
    /// on `2^(−16)` and reflection `Γ` on `2^(−30)` (`[t]`), and the difference it carried, `v^k − x^(k−1)` (`[t][D]`); empty otherwise.
    pub(crate) jl: Vec<i64>,
    pub(crate) jg: Vec<i64>,
    pub(crate) jd: Vec<i64>,
    /// [measurement; theory, November 13, the junction record §13.8] The state after the tick (`x^(k+1)`, `[t][D]`), kept where the pass keeps
    /// its ticks, for the readings of what a tick left ([`Constitution::mirror_route`], [`Constitution::tick_news`]).
    pub(crate) after: Vec<i64>,
    /// [measurement; theory, November 15 20:38Z] The state the tick began from (`x^k`, `[t][D]`), kept where the pass keeps its ticks, for the
    /// reading of what each site's tick moves ([`Constitution::tick_news`]).
    pub(crate) before: Vec<i64>,
    pub(crate) read: Vec<i32>,
    pub(crate) scale: Vec<i128>,
    /// The unframed key word `[t][2M]`, and the unframed value and probe (the clock's covector reads them, §16).
    pub(crate) word: Vec<i64>,
    pub(crate) vword: Vec<i64>,
    pub(crate) probe: Vec<i64>,
    /// The framed keys and values by head: `[h][t][2n]`, the real parts then the imaginary; the
    /// key as a ratio to its own power within its head (on `2^(−16)`), its powers `[h][t]` beside it.
    pub(crate) q: Vec<i64>,
    pub(crate) v: Vec<i64>,
    pub(crate) qscale: Vec<i128>,
    /// Every receiver's probe, framed and at unit power by head (`[h][t][2n]`), and its powers (§16.19).
    pub(crate) pq: Vec<i64>,
    pub(crate) pscale: Vec<i128>,
    /// Each head's resonance classes and their lists ([`ClassLists`]).
    pub(crate) classes: Vec<ClassLists>,
    /// Each head's and receiving site's support `[h][i]`, each source with its weight and each mode's
    /// share of its row ([`Source`]).
    pub(crate) rows: Vec<Vec<Source>>,
    /// Each head's and receiving site's crowds `[h][i]` and each head's prefix sums of the definite
    /// words and values ([`Sums`], §14.10).
    pub(crate) crowds: Vec<Vec<Crowd>>,
    pub(crate) sums: Vec<Sums>,
    /// The current `[t][2M]`, back in each site's own frame.
    pub(crate) y: Vec<i64>,
    pub(crate) read2: Vec<i32>,
    pub(crate) scale2: Vec<i128>,
    pub(crate) a: Vec<i64>,
    pub(crate) b: Vec<i64>,
    pub(crate) c: Vec<i64>,
    /// [definition; theory, November 11 17:25 and November 12 (G98)] The carry circles' operands (empty without them), what the reverse reads
    /// beside `a`, `b` and `c`, each `[t][2C]`: `qh` the turn and leak charts' reads `q` (`0..C`) and `ℓ` (`C..2C`) on `2^(−16)`, `gam` the gate
    /// `γ` (real parts then imaginary, `2^(−30)`), `kb` the drive coupled through the leak, `κ b` ([`carry_coupling`], real parts then imaginary,
    /// `2^(−16)`), the scan's operand, and `qm` `Q`'s operand `Q(t ∓ 1)` (the scan's value before the site, real parts then imaginary, `2^(−16)`).
    pub(crate) qh: Vec<i64>,
    pub(crate) gam: Vec<i64>,
    pub(crate) kb: Vec<i64>,
    pub(crate) qm: Vec<i64>,
    /// [definition; the lead, November 19] The pump's operands where the circles are pumped ([`Declaration::pump`]; empty otherwise), each
    /// `[t][2C]`, real parts then imaginary: `ph` the pump chart's read `p` on `2^(−16)` and `eta` the pump `η` on `2^(−30)`.
    pub(crate) ph: Vec<i64>,
    pub(crate) eta: Vec<i64>,
    /// [definition; theory, November 12, the triad record §4] The triads' operands (empty without them), what the reverse reads: `abg` the charts'
    /// reads `[t][6J]` on `2^(−16)` (`α`'s real parts, then imaginary, then `β`'s, then `γ`'s), `tp` the product `p = α(t) β(t − 1)` and `ct` the
    /// triad `c^T = p γ(t + 1)`, each `[t][2J]`, real parts then imaginary, on `2^(−16)`, zero at the region's two ends.
    pub(crate) abg: Vec<i64>,
    pub(crate) tp: Vec<i64>,
    pub(crate) ct: Vec<i64>,
    /// [measurement; the lead, November 16 23:00Z] Where an open row carries its lock ([`Constitution::lock_carry`]): what each row carried
    /// from the tick before, `[h][i]` a list of `(j, S)` (the source and the row's carried lock on it at unit gain); empty otherwise.
    pub(crate) lock_prev: Vec<Vec<(u32, i64)>>,
}

/// [§16.34; the strand's two streams; the strand's odd contacts face the past] **A site's mate at plain contact `e`** among `heard` known
/// sites (site `t ≥ heard` is the open place at place `t − heard`). Under the law ([`strand_mate`]) the site before at an even `e` and the
/// one after at an odd. In a one-sided stream the site after has not arrived: an even contact's mate is the known site before the place,
/// and an odd contact's is none, or with `past` the known site two before it (the two nearest places that have arrived).
pub(crate) fn sided_mate(t: usize, e: usize, heard: usize, one_sided: bool, past: bool) -> Option<usize> {
    if !one_sided {
        return if t >= heard { None } else { strand_mate(t, e, heard) };
    }
    let back = match (e % 2 == 0, past) {
        (true, _) => 1,
        (false, true) => 2,
        (false, false) => return None,
    };
    (if t >= heard { t - heard } else { t }).checked_sub(back)
}

/// Which side of a receiver its sources stand on ([`Constitution::tick`]): both (the field's law); before it alone with each site
/// keeping its kind (a ruler's); or the boundary chart's, with the receivers' clocks.
#[derive(Clone, Copy)]
pub(crate) enum Sided<'a> {
    Both,
    /// `past`: the strand's odd contacts and its circles from the right face the past ([`crate::field::Region::past`]).
    Before { past: bool },
    Chart(&'a Paces),
    /// The strand's two streams in one tick ([`Constitution::strand_pass`]): the first `known` sites are the known stream, each hearing
    /// only what stands before it; the sites after them are its open places, site `known + t` at place `t`. `past` as under `Before`.
    /// `stretches`: where a stretch after the first begins ([`crate::field::Region::stretches`]), empty for one stretch.
    Strand { known: usize, past: bool, stretches: &'a [usize] },
}

/// [`Constitution::strand_pass`]'s forward: the open places' faces (one a place), and where kept for the return each tick's cell over
/// the joined sites, the clocks, moments and the open places' clocks it ran on (the same at every tick: an open place's clock is bare),
/// and the last states.
#[derive(Clone, Debug, Default)]
pub(crate) struct StrandForward {
    pub(crate) known: usize,
    pub(crate) faces: Vec<TowerFace>,
    pub(crate) ticks: Vec<TickCell>,
    pub(crate) paces: Vec<Paces>,
    pub(crate) moments: Vec<Vec<i64>>,
    pub(crate) clocks: Vec<Vec<(Vec<i64>, Vec<i64>)>>,
    pub(crate) last: Vec<i64>,
    /// The level as the strand heard it at the split, where the tower carries its one-sided block ([`Constitution::scale_forward_before`]).
    pub(crate) tower: Option<crate::field::scale::ScalePass>,
    /// Whether the openings took the row of the second place before ([`crate::field::Region::second`]).
    pub(crate) second: bool,
    /// [measurement; the lead, November 27] The last tick's carry gates over the joined sites (`[sites][2C]`, the tick cell's `gam`),
    /// kept where the ticks are not, for [`Constitution::strand_carry_gates`].
    pub(crate) gates: Vec<i64>,
    /// [definition; the review's step 3] The level's join at her face ([`crate::field::Scale::join`]), where the level joins it: each
    /// place's weight, joined share and code, the face's covector by epoch and the slopes'. Formed once the open places' faces stand.
    pub(crate) join: Option<crate::field::unit_join::StrandJoin>,
    /// [definition; the run-time thread's build of November 29 23:04 UTC] The unit bank's join at her face ([`crate::field::Scale::unit_bank`]),
    /// where the level holds one: each place's joined face, its covector and share, and the bank's blocks' covector. Formed once the open
    /// places' faces stand.
    pub(crate) bank: Option<crate::field::unit_bank::StrandBank>,
    /// [definition; the run-time thread and the lead, November 30] The heard rows at each open place (`[n][D]` on `2^(−16)`,
    /// [`Constitution::heard_rows`]) where the field holds a gate for them ([`Constitution::heard`]) and joins them in the lift; empty
    /// elsewhere.
    pub(crate) heard: Vec<i64>,
    /// [definition; the run-time thread, November 30] Each open place's row's shares by symbol at the heard tick and head
    /// ([`Constitution::heard_shares`]) where the field joins them as a second face ([`crate::field::heard::HeardJoin::Shares`]); empty
    /// elsewhere.
    pub(crate) shares: Vec<Vec<(usize, u128)>>,
    /// [definition; the lead, November 30] Where the block weaves strings ([`crate::field::heard::HeardRows::weave`]): each string's shares by
    /// symbol at each open place, `s_k[u]` on `2^(−24)` over the whole alphabet (empty where the place's row met no source), the block's own
    /// string first; [`StrandForward::shares`] then holds their woven joint.
    pub(crate) strings: Vec<Vec<Vec<i128>>>,
    /// [definition; the lead, November 30, #1314] Where the field holds a chart ([`crate::field::chart`]): each open place's bank charges
    /// at the last tick (`[B]` real parts, then `[B]` imaginary, on `2^(−16)`); empty elsewhere.
    pub(crate) chart: Vec<Vec<i64>>,
    /// [definition; the lead, December 1] Where the field holds a fovea ([`crate::field::fovea`]): each open place's shares (empty at a
    /// place the fovea reads nothing).
    pub(crate) fovea: Vec<Vec<(usize, i64)>>,
    /// The fovea's own evidence at each open place (its top lag's, on `2^(−16)` bits), read by the fovea's budget's gate.
    pub(crate) fovea_top: Vec<i64>,
    /// [the lead, December 2] Each open place's centres of the prior relative to her act ([`crate::field::fovea::FoveaRead::priors`]),
    /// for their return.
    pub(crate) fovea_prior: Vec<Vec<(usize, usize, i64)>>,
    /// [the lead, December 2] Where her state weighs the hypotheses, each open place's held lags' and mirrors' shares by class
    /// ([`crate::field::fovea::FoveaRead::kinds`]), for their return.
    pub(crate) fovea_kinds: Vec<Vec<Vec<(usize, i64)>>>,
    /// And the kind whose hypothesis carries each open place's top evidence ([`crate::field::fovea::FoveaRead::top_kind`]).
    pub(crate) fovea_top_kind: Vec<Option<usize>>,
    /// And each kind's covector of the fovea's own code at each open place, where it compares its own face
    /// ([`crate::field::fovea::FoveaRead::own`]).
    pub(crate) fovea_own: Vec<Vec<i128>>,
    /// And the fovea's own code of each open place's symbol ([`crate::field::fovea::FoveaRead::own_code`]).
    pub(crate) fovea_own_code: Vec<i64>,
    /// [the lead, December 2] Where the kinds read the question, each open place's question mean (empty outside every act).
    pub(crate) fovea_question: Vec<Vec<i32>>,
    /// [the lead, December 2] Where the fovea's face joins hers as switched evidence, the switch's `ρ` at each open place (on `2^(−16)`).
    pub(crate) fovea_rho: Vec<i64>,
    /// [the lead, December 2, the formal thread's G21] The code her face before the fovea gave each place's symbol, the codes the fovea's
    /// hypotheses read their evidence from (a ruler's operand).
    pub(crate) fovea_codes: Vec<i64>,
    /// [the formal thread's F2] Each open place's addresses standing, `(j, the class it reads, its share)` ([`crate::field::fovea::FoveaRead::figs`]).
    pub(crate) fovea_figs: Vec<Vec<(usize, usize, i64)>>,
    /// [the lead, December 2, the formal thread's G28] Where the kinds' key reads the question's head ([`crate::field::fovea::FoveaRows::head`]),
    /// the mean of her reads over the head of the question each open place stands in (empty outside every act).
    pub(crate) fovea_head: Vec<Vec<i32>>,
    /// [definition; the formal thread, December 3] Where the walkers stand ([`Constitution::walkers`]) and the return is kept: the
    /// region's landmarks, each open place's operand `(r̂, q̄)`, her face before the reader's terms at each open place, and the scan.
    pub(crate) walk: Option<WalkForward>,
    /// [definition; the Opus lead's order of December 3 (R1)] Where the ring stands ([`Constitution::ring`]): her read at each place and the
    /// ring's scan, whose joined faces stand in `faces` at the compared places.
    pub(crate) ring: Option<RingForward>,
    /// [the write-back, arm A] What the ring wrote into the medium, kept for the return where the ring writes.
    pub(crate) ring_written: Option<crate::field::ring::Written>,
}

/// [definition; the Opus lead's order of December 3 (R1)] What the ring's return reads of a strand's forward ([`crate::field::ring`]).
#[derive(Clone, Debug)]
pub(crate) struct RingForward {
    pub(crate) reads: Vec<Vec<i32>>,
    pub(crate) scan: crate::field::ring::RingScan,
}

/// [definition; the formal thread, December 3] What the walk's return reads of a strand's forward ([`crate::field::walkers`]).
#[derive(Clone, Debug)]
pub(crate) struct WalkForward {
    pub(crate) marks: crate::field::walkers::Landmarks,
    /// Her acts' spans as the scan read them (the return reads an act's question at each place).
    pub(crate) acts: Vec<(usize, usize, usize)>,
    pub(crate) operands: Vec<Vec<i32>>,
    /// Her face at each open place before the reader's terms, the face the walkers' symbols were weighed by.
    pub(crate) bare: Vec<TowerFace>,
    pub(crate) scan: crate::field::walkers::Scan,
}

/// Her face's share of symbol `c` on `2^(−62)`, the walk's grain (zero on an empty face).
pub(crate) fn walk_share(face: &TowerFace, c: usize) -> u64 {
    match (face.masses.get(c), face.total) {
        (Some(&m), total) if total != 0 => ((m << UNIT_BITS) / total) as u64,
        _ => 0,
    }
}

impl StrandForward {
    /// What open place `t`'s face hears of its row ([`Heard`]), `dw` the lift's width.
    pub(crate) fn heard_at(&self, t: usize, dw: usize) -> Heard<'_> {
        match (self.shares.get(t), self.heard.get(t * dw..(t + 1) * dw)) {
            (Some(shares), _) => Heard::Shares(shares, self.fovea_top.get(t).copied().unwrap_or(0), self.fovea_rho.get(t).copied().unwrap_or(0)),
            (None, Some(rows)) => Heard::Rows(rows),
            (None, None) => Heard::Nothing,
        }
    }

    /// The bank's charges at open place `t` for the chart, where the field holds one.
    pub(crate) fn chart_at(&self, t: usize) -> Option<&[i64]> {
        self.chart.get(t).map(Vec::as_slice).filter(|q| !q.is_empty())
    }

    /// [the lead, December 2] The question the kinds' key reads at open place `t`: the question's head's mean read where the key reads the
    /// head ([`crate::field::fovea::FoveaRows::head`]), else the question's whole; none outside every act.
    pub(crate) fn kinds_question(&self, f: &crate::field::fovea::FoveaRows, t: usize) -> Option<&[i32]> {
        if f.head { self.fovea_head.get(t) } else { self.fovea_question.get(t) }.filter(|v| !v.is_empty()).map(Vec::as_slice)
    }

    /// [the lead, December 2, the formal thread's G55] The question the switch's key reads at open place `t`: the head's strand face where
    /// the switch reads it ([`crate::field::fovea::FoveaRows::switch_head`]), else the question's whole mean read; none outside every act.
    pub(crate) fn switch_question(&self, f: &crate::field::fovea::FoveaRows, t: usize) -> Option<&[i32]> {
        if f.switch_head { self.fovea_head.get(t) } else { self.fovea_question.get(t) }.filter(|v| !v.is_empty()).map(Vec::as_slice)
    }

    /// The fovea's shares at open place `t`, where the field holds a fovea.
    pub(crate) fn fovea_at(&self, t: usize) -> Option<&[(usize, i64)]> {
        self.fovea.get(t).map(Vec::as_slice).filter(|f| !f.is_empty())
    }
}

/// [definition; agent-inferred, November 1] **A head's resonance classes over a region** (the
/// dispersing field's §2.2, §6 and §12): each site's class `B_h(t) = Σ_l 3^l (s_l + 1)`, `s_l` the
/// shell trit of its unframed word's mode `l` ([`shell`]), and the lists by one stable counting sort:
/// class `c`'s members are the definite sites first (known or locked, §14.1), then the rest, each in
/// ascending place, class `c`'s definite members `members[off[2c]..off[2c + 1]]` and its others
/// `members[off[2c + 1]..off[2c + 2]]`. The card lists them alike.
///
/// [definition; agent-inferred, November 1] **Only the plates radiate far** (the dispersing field's
/// §14.1): past the near field a source is heard only where it is definite, known (the question, or the
/// truth in a training region) or locked (a foil); a soft or unreached site is heard only in its near
/// field. The support is directional: a receiver of any state reads the definite run of its class. No
/// clique can form, since unresolved and soft sources are never met far. (This replaces the build's
/// bipartite rule, under which an open answer site met the question only through the class of the
/// unresolved row or of a near-flat mixture: on GSM8K the class of the space.)
///
/// [measurement, November 1] **The address is sharp and a class member is heard whole** (§15.2's
/// memberships were built, measured and retired): a mode's membership split across its cone within a
/// band `ε` of it, as amplitudes whose squares are a partition of unity, with the far weight their
/// overlap, kept the code continuous across every seam, and its covector matched the code's difference
/// across the far support; but on the learned fixtures (one row a head) it coded the cue's successor
/// at 3.307, 2.935, 3.224 and 0.599 bits and the recall at 2.461, 1.679, 0.862 and under its bar at
/// bands `2^(−3)`, `2^(−5)`, `2^(−8)` and `2^(−12)`, where the sharp address passes both bars; and
/// §15.2's `½(1 ± λ)` everywhere would give every site a share of the all-bridge class (the bridge
/// borders both plates), so every far row would be dense. §14.2's least hold had coded the cue at 2.12
/// bits. A seam is crossed at a jump. Under the law of November 1 to 3 the held step's certificate read the
/// code itself, so a step across a seam was certified or refused on what it did; since November 5 the step
/// fluxes, and what a step across a seam does is priced by the next section's covector like any other. (The
/// cue and recall fixtures these reads used are retired as copy-shaped acceptances, §16.19; the reads stand
/// as history.)
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ClassLists {
    /// Each site's class as a source, read from its key word: the class whose run lists it.
    pub class: Vec<u32>,
    /// Each receiver's own probed class, read from its probe word (§16.19).
    pub probe_class: Vec<u32>,
    pub definite: Vec<bool>,
    /// Each site's key: known, or carrying a face (§16.20). A site that carries neither has no word to be met
    /// by and is no receiver's source, its near field's included.
    pub keyed: Vec<bool>,
    pub off: Vec<u32>,
    pub members: Vec<u32>,
    /// Each receiver's other probed classes (§15.2's multi-probe, [`probes`]), empty where none.
    pub probes: Vec<Vec<u32>>,
    /// What an open receiver hears far where a ruler reads it ([`Constitution::ruler_far`]); `0` is the law.
    pub far: u8,
    /// [definition; the lead, November 17 and 18, the boundary chart] **The lists of a passage read at its boundary**
    /// ([`Constitution::chart_faces`]): every site is a receiver that listens (an open place at its own time) and a source to the sites
    /// after it, and a receiver's support is the sites before it alone, its near field's and, past it, every one sharply; no crowd.
    pub one_sided: bool,
    /// [definition; the lead, November 18, the record of the two streams §9] **The strand's odd contacts face the past** in a one-sided
    /// stream ([`crate::field::Region::past`]): an odd plain contact's mate is the second site before (an even one's the first), and a
    /// circle of odd contact is scanned from the left as an even one's is. Unset, an odd contact has no mate there and its circle stays
    /// at rest. Kept with the lists so a tick's return reads what its forward read.
    pub past: bool,
    /// Whether every site listens as an open place does (the boundary chart). Unset with `one_sided` set, the lists are a ruler's
    /// ([`Constitution::ruler_far`] at `3`): each receiver keeps its kind and hears only what stands before it.
    pub all_listen: bool,
    /// [the strand's two streams, [`Constitution::strand_pass`]] The first site of the strand's open places, where the lists hold them
    /// beside the known stream (the sites before it): site `i ≥ twins_from` stands at place `i − twins_from`, the place of the known
    /// site of that index, hears the known sites before that place and is heard by no one. The count of sites where there are none.
    pub twins_from: usize,
    /// [measurement] A ruler's cut of a strand's two streams ([`Constitution::ruler_cut`]): a receiver whose place is at or past the cut
    /// meets no site before it, but for what the mask lets across. `None` is the law.
    pub cut: Option<(usize, u16)>,
    /// [definition; the lead, November 25] The places where a stretch after the first begins ([`Region::stretches`]), each a cut at
    /// [`JOINED_MASK`] for the receivers of its stretch; empty where the passage is one stretch.
    pub stretches: Vec<usize>,
}

impl ClassLists {
    /// The lists of the classes `class` over `buckets` classes, each class's `definite` sites first.
    pub fn of(class: Vec<u32>, definite: Vec<bool>, buckets: usize) -> Self {
        let key = |t: usize| 2 * class[t] as usize + usize::from(!definite[t]);
        let mut off = vec![0u32; 2 * buckets + 1];
        for t in 0..class.len() {
            off[key(t) + 1] += 1;
        }
        for k in 0..2 * buckets {
            off[k + 1] += off[k];
        }
        let mut filled = off.clone();
        let mut members = vec![0u32; class.len()];
        for t in 0..class.len() {
            members[filled[key(t)] as usize] = t as u32;
            filled[key(t)] += 1;
        }
        let probes = vec![Vec::new(); class.len()];
        let probe_class = class.clone();
        let keyed = vec![true; class.len()];
        let twins_from = class.len();
        Self { class, probe_class, definite, keyed, off, members, probes, far: 0, one_sided: false, past: false, all_listen: false, twins_from, cut: None, stretches: Vec::new() }
    }

    /// The lists with each site's key (§16.20): the sources a near field holds.
    pub fn keyed(mut self, keyed: Vec<bool>) -> Self {
        self.keyed = keyed;
        self
    }

    /// The lists with each receiver's own probed class and its other probed classes.
    pub fn probing(mut self, probe_class: Vec<u32>, probes: Vec<Vec<u32>>) -> Self {
        self.probe_class = probe_class;
        self.probes = probes;
        self
    }

    /// [definition; agent-inferred, November 1] **Site `i`'s support** (§2.5, §14.1, §15.9, §16.20): its near
    /// field's keyed sites (`0 < |i − j| < NEAR`, nearest first, before then after) and, past it, the definite sites
    /// it hears sharply, each site once: a definite receiver the definite members of its probe's class
    /// and of the classes it probes across its seams, an open receiver (not definite) every definite site. The
    /// support is directional: only definite sources are heard far.
    pub fn support(&self, i: usize) -> impl Iterator<Item = usize> + '_ {
        let receiver_listens = self.listens(i);
        let probe_site = i;
        // The sites a receiver can hear are the known ones (every site, where the lists hold no open places of a strand), and it stands at
        // its place among them.
        let (sites, i) = (self.twins_from, self.place(i));
        // A passage read at its boundary hears only what stands before the receiver.
        let before = move |j: usize| !self.one_sided || j < i;
        // [measurement] A ruler's cut ([`Constitution::ruler_cut`]): a receiver at or past it meets a site before it only by what the mask
        // lets across (`lets`), and under `CUT_UNTENDED` a receiver before it meets no site at all.
        // [definition; the lead, November 25] In a passage read as its stretches the receiver's cut is its own stretch's first place.
        let ruled = self.cut_for(i);
        let (c, mask) = ruled.unwrap_or((0, 0));
        let cuts = ruled.is_some() && i >= c;
        let lets = move |j: usize, bits: u16| !cuts || j >= c || mask & bits != 0;
        let tended = ruled.is_none() || i >= c || mask & CUT_UNTENDED == 0;
        let near = (1..NEAR).flat_map(move |d| [i.checked_sub(d), Some(i + d).filter(|&j| j < sites)]).flatten().filter(move |&j| self.keyed[j] && before(j) && lets(j, CUT_NEAR) && tended);
        // The law: an open receiver hears every definite site, a definite one its classes. A ruler's `far` gives an open receiver a
        // definite one's far field (`1`) or none (`2`).
        let open = receiver_listens;
        let ruled = !self.all_listen && (self.far == 1 || self.far == 2);
        let (sharp, classed) = (open && !ruled, !open || (self.far == 1 && !self.all_listen));
        let members = move |c: u32| self.members[self.off[2 * c as usize] as usize..self.off[2 * c as usize + 1] as usize].iter().map(|&j| j as usize);
        let probed = move || std::iter::once(self.probe_class[probe_site]).chain(self.probes.get(probe_site).into_iter().flatten().copied());
        let far = probed().filter(move |_| classed).flat_map(move |c| members(c).filter(move |&j| j.abs_diff(i) >= NEAR && before(j) && lets(j, CUT_CLASSES | CUT_SHARP) && tended));
        let listened = (0..sites).filter(move |&j| sharp && self.definite[j] && j.abs_diff(i) >= NEAR && before(j) && lets(j, CUT_SHARP) && tended);
        // [measurement] By address across the cut: an open place past it hears the sites before it in its probe's classes, where the mask
        // lets those across and not every site.
        let addressed = cuts && sharp && mask & CUT_CLASSES != 0 && mask & CUT_SHARP == 0;
        let across = probed().filter(move |_| addressed).flat_map(move |k| members(k).filter(move |&j| j < c && j.abs_diff(i) >= NEAR));
        near.chain(far).chain(listened).chain(across)
    }

    /// The definite sites of class `class` that stand before place `c`, in their order (a class's definite members are listed first,
    /// ascending).
    pub fn definite_before(&self, class: u32, c: usize) -> &[u32] {
        let all = &self.members[self.off[2 * class as usize] as usize..self.off[2 * class as usize + 1] as usize];
        &all[..all.partition_point(|&m| (m as usize) < c)]
    }

    /// The cut a receiver at place `at` meets: a ruler's ([`ClassLists::cut`]), or in a passage read as its stretches the first place of
    /// the receiver's own stretch at [`JOINED_MASK`] (none in the first stretch).
    pub fn cut_for(&self, at: usize) -> Option<(usize, u16)> {
        self.cut.or_else(|| {
            let k = self.stretches.partition_point(|&s| s <= at);
            (k > 0).then(|| (self.stretches[k - 1], JOINED_MASK))
        })
    }

    /// Whether receiver `i` listens to every definite site (it is open, §15.9; every site of a passage read at its boundary).
    pub fn listens(&self, i: usize) -> bool {
        !self.definite[i] || self.all_listen
    }

    /// Whether receiver `i` hears each octave's crowd of definite sources at its mean word: a definite receiver by the law (§14.10), and
    /// an open one only where a ruler gives it a definite receiver's far field ([`Constitution::ruler_far`] at `1`). None at a boundary.
    pub fn crowded(&self, i: usize) -> bool {
        !self.all_listen && (self.definite[i] || self.far == 1)
    }

    /// The definite sites of `j`'s class a receiver at `i` shares the class's face among (§16.38): all of them, or at a boundary those
    /// before the receiver (a site after it has not arrived, and its count would tell the receiver of it).
    pub fn class_count(&self, j: usize, i: usize) -> usize {
        let c = self.class[j] as usize;
        let all = &self.members[self.off[2 * c] as usize..self.off[2 * c + 1] as usize];
        if self.one_sided {
            let at = self.place(i);
            // [measurement] Past a ruler's cut the face is shared among the class's sites from the cut on, where no site before it is
            // heard one by one past the near field.
            let from = self.cut_for(at).filter(|&(c, mask)| at >= c && mask & (CUT_CLASSES | CUT_SHARP) == 0).map_or(0, |(c, _)| all.partition_point(|&m| (m as usize) < c));
            all.partition_point(|&m| (m as usize) < at) - from
        } else {
            all.len()
        }
    }

    /// Site `i`'s place on the strand: its index, or for an open place of a strand's second stream the place of the known site it
    /// stands at ([`ClassLists::twins_from`]).
    pub fn place(&self, i: usize) -> usize {
        if i >= self.twins_from {
            i - self.twins_from
        } else {
            i
        }
    }
}

/// [definition; agent-inferred, November 1] **A receiver's probes across its seams** (§15.2's
/// multi-probe): for each address mode whose word lies within the band `ε = 2^(−k)` of its light cone,
/// `|re² − im²| 2^k < re² + im²` exactly, the shell across that cone (a plate's is the bridge, the
/// bridge's the plate on its in-phase side), and the classes every combination of those crossings
/// reaches, the receiver's own excluded. Sources stay in their own class alone and enter a probed
/// run at their full score: nothing is weighted by membership, the lock decides. Why (measured
/// November 1): with the sharp address the cue fixture's held successor codes 0.177 bits, 80 % of it in
/// 5 of its 64 problems, where the successor's earlier site shared the reader's class in at most one
/// of its four head and tick rows and was heard only blurred through its octave's crowd; with the
/// probes it codes 0.022 bits, and over six further foundings 0.026 to 0.060 bits (0.021 to 0.212
/// without), every one inside the fixture's bar of 0.0625. (That fixture is retired, a far-copy recall met
/// only through the founding's equal-word concentration; under the honest founding it coded 3.312 bits at
/// 600 sections, §16.19.)
pub fn probes(modes: impl Iterator<Item = (i64, i64)>, band: u32) -> Vec<u32> {
    let mut out = vec![0u32];
    let mut own = 0u32;
    for (l, (re, im)) in modes.enumerate() {
        let place = 3u32.pow(l as u32);
        let s = shell(re, im);
        own += place * s;
        let (rr, ii) = (re as i128 * re as i128, im as i128 * im as i128);
        let near_cone = rr + ii > 0 && ((rr - ii).abs() << band) < rr + ii;
        let across = if s != 1 { 1 } else if re >= 0 { 2 } else { 0 };
        out = out.iter().flat_map(|&c| std::iter::once(c + place * s).chain(near_cone.then_some(c + place * across))).collect();
    }
    out.retain(|&c| c != own);
    out
}

/// [agent-inferred, November 1] **The probes' band** `ε = 2^(−k)`, `k = ⌈log₂ b⌉` over a head's `b`
/// address modes: at the founding's random phases a mode lies within `ε` of its cone with probability
/// `(2/π) arcsin ε ≤ ε`, so over its `b` modes a receiver expects fewer than one crossing (`b ε ≤ 1`)
/// and reads about two runs.
pub fn band_bits(trits: usize) -> u32 {
    usize::BITS - trits.max(1).saturating_sub(1).leading_zeros()
}

/// [definition; agent-inferred, November 1] **A mode's shell** (§12) as its class digit `s + 1`:
/// the sky plate `2` where `Re > |Im|`, the ground plate `0` where `Re < −|Im|`, the bridge `1` where
/// `|Re| ≤ |Im|` (its light cone on the bridge).
pub fn shell(re: i64, im: i64) -> u32 {
    let quadrature = im.unsigned_abs();
    if re > 0 && re.unsigned_abs() > quadrature {
        2
    } else if re < 0 && re.unsigned_abs() > quadrature {
        0
    } else {
        1
    }
}

/// A source's and a crowd's value multiplier, `1` on `2^(−62)`; a crowd's mass multiplier is its count.
pub const WEIGHT_BITS: u32 = 62;

/// [definition; agent-inferred, November 1] **A mode's lock against the source that arrives** (§15.2):
/// with the receiver's mode `a` and a source `b` (a crowd's summed word over its `count`) carried by the
/// skin `(D, g)`, the receiver's power less its slip against the arriving face, `(|a|² − |a − D b|²)/2 =
/// D Re(conj(a) b) − D²|b|²/2` up to the receiver's own `|a|²/2`, which every term of its row shares and
/// so leaves its shares unchanged; returned as the integer `2·count·D·Re(conj(a) b)·2^g − D²|b|²` on
/// `2^(−(2g + 32))` (over `2 count²` for a crowd). It is greatest exactly where the arriving face equals
/// the receiver's: a key fits its lock where the two words agree, mode by mode. Why not the pairing alone
/// (`D Re(conj(a) b)`, §15.2's first statement): a mode's power is not held to one, so a louder key would
/// outscore the equal one in its mode's row, the cause the head's unit power repaired (the module doc,
/// measured November 1: the equal word peaked in 20 of 32 rows), returned mode by mode. The lock is the
/// pair contact's own slip, `Q = ⟨Δ|Δ⟩` with `Δ = a − D b`; summed over a still head's modes at unit power
/// it is the head's pairing less a constant.
pub(crate) fn lock(a: (i128, i128), b: (i128, i128), count: i128, (decay, grain): (i128, u32)) -> Result<i128> {
    let carried = |v: Option<i128>| v.ok_or(TowerError::Refused("a lock past its 128-bit carrier"));
    let pairing = carried((a.0 * b.0).checked_add(a.1 * b.1).and_then(|p| p.checked_mul(2 * count * decay)).and_then(|p| p.checked_mul(1i128 << grain)))?;
    let power = carried((b.0 * b.0).checked_add(b.1 * b.1).and_then(|p| p.checked_mul(decay * decay)))?;
    carried(pairing.checked_sub(power))
}

/// A value carried across a pair by its skin decay `(D, grain)`: `release(D v, grain)` (a still
/// head's `(1, 0)` is the value itself).
pub(crate) fn decayed((decay, grain): (i128, u32), v: i64) -> i128 {
    release(decay * v as i128, grain)
}

/// [definition; agent-inferred, November 1] **An octave's crowd** heard by a receiver (§14.10): the
/// definite sources at places `lo..=hi` (one side, `⌊log₂ |i − j|⌋ = level`, `|i − j| ≥ NEAR`), their
/// count, the crowd's score and its share of the row on `2^(−63)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Crowd {
    pub lo: usize,
    pub hi: usize,
    pub level: u32,
    pub count: u64,
    pub z: i64,
    pub e: u64,
    /// Its lock at unit gain on `2^(−16)` (before the temperature, §15.10).
    pub s: i64,
}

/// A met source of a receiver's row: its place and its share of the row on `2^(−63)`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Source {
    pub j: u32,
    pub p: u64,
    /// Its lock at unit gain on `2^(−16)` (before the temperature, §15.10).
    pub s: i64,
}

/// The crowds' ranges of receiver `i` in a region of `sites`: each octave `level ≥ 2` with
/// `2^level < sites`, on each side, the places `|i − j| ∈ [max(2^level, NEAR), 2^(level+1) − 1]`
/// within the region, the nearer side first.
pub fn crowd_ranges(i: usize, sites: usize) -> Vec<(usize, usize, u32)> {
    let mut out = Vec::new();
    let mut level = 2u32;
    while (1usize << level) < sites {
        let (near, far) = ((1usize << level).max(NEAR), (1usize << (level + 1)) - 1);
        if i >= near {
            out.push((i.saturating_sub(far), i - near, level));
        }
        if i + near < sites {
            out.push((i + near, (i + far).min(sites - 1), level));
        }
        level += 1;
    }
    out
}

/// A wide value carried by a skin decay `(D, grain)`: `release(D v, grain)`.
pub(crate) fn decayed_wide((decay, grain): (i128, u32), v: i128) -> i128 {
    release(decay * v, grain)
}

impl Forward {
    /// The clocks a tick read (§16.44): its own, or the pass's.
    pub(crate) fn paces_at<'a>(&'a self, cell: &'a TickCell) -> &'a Paces {
        cell.clock.as_ref().map_or(&self.paces, |c| &c.paces)
    }
}

/// A region's forward: each tick's temporaries (held when the reverse will read them), the last
/// read, and each unresolved site's face.
#[derive(Clone, Debug, Default)]
pub(crate) struct Forward {
    pub(crate) ticks: Vec<TickCell>,
    pub(crate) read: Vec<i32>,
    pub(crate) scale: Vec<i128>,
    /// Each unresolved site's lift `R r̂ + b_R` on `2^(−16)` (§16.26), which its face reads through the encoding.
    pub(crate) lift: Vec<i64>,
    pub(crate) faces: Vec<Option<TowerFace>>,
    /// [the lead, November 17] Each site's mixture where its face is the closed face ([`crate::closed`]), kept for the reverse; `None` elsewhere.
    pub(crate) mixes: Vec<Option<crate::closed::Mix>>,
    /// Each unresolved site's readout logits `z_t` on `2^(−16)` bits (the face is `2^(z − peak)`).
    pub(crate) logits: Vec<Option<Vec<i64>>>,
    /// The site pairs the contact met, `Σ_(h, tick, i) |S_i^h|`.
    pub(crate) pairs: u64,
    /// Each site's echo on `2^(−63)` ([`ReadLogits`]).
    pub(crate) echo: Vec<u64>,
    /// The turned heads' clocks over the region (§16, Law 1).
    pub(crate) paces: Paces,
    /// The region's moments `[t][2M]` (§15.1), which the opening reads (§16.22).
    pub(crate) moment: Vec<i64>,
    /// [the lead, November 25] The region's moments at the rings' second fades `[t][2M]` ([`Declaration::twin`]), which the opening reads
    /// by its own chart; empty where the rings hold no second fade.
    pub(crate) twin_moment: Vec<i64>,
    /// A tower's forward at its split, for the reverse.
    pub(crate) tower: Option<crate::field::scale::ScalePass>,
    /// [the lead, November 18] The two streams' forward, where the region is a passage read by two streams ([`Region::strand`]): its
    /// faces are the open places', and its return is the strand's ([`Constitution::strand_returned`]).
    pub(crate) strand: Option<Box<StrandForward>>,
    /// [measurement; theory, November 11 04:48, G39] The sites whose face covector a return leaves zero (empty: none), a reading of where the deposit's mass lies.
    pub(crate) skip: Vec<bool>,
    /// [definition; agent-inferred, November 14, the ring record §4] The marks this read opened its silent sites on ([`Declaration::mark`]):
    /// the shares of the faces the field's first read gave them, `None` at every other site; none on a read that is the first.
    pub(crate) marks: Option<Vec<Option<Shares>>>,
    /// [definition; agent-inferred, November 14, G180] The first read's forward, kept for its own return where the field reads twice and the
    /// read keeps its temporaries: both reads are compared ([`Constitution::read_and_return`]).
    pub(crate) first: Option<Box<Forward>>,
}

pub(crate) struct Reaches {
    pub(crate) probe: u64,
    pub(crate) q: u64,
    pub(crate) v: u64,
    pub(crate) out: u64,
    pub(crate) a: u64,
    pub(crate) b: u64,
    pub(crate) w: u64,
    pub(crate) carry: u64,
    pub(crate) triad: u64,
    pub(crate) w_triad: u64,
    pub(crate) read: u64,
    pub(crate) moment_face: u64,
    pub(crate) junction: u64,
    pub(crate) pump: u64,
}

impl Constitution {


    /// [definition; agent-inferred, November 2] **A row's gain bound from its temperatures' octaves** (§16.12): `4n T
    /// + 1` bits with `T ≤ 2^c`, `c` the largest `⌈log₂ T⌉` the material holds, read from `ℓ` alone (no face), so the
    /// card's launch shape needs nothing of the forward; equal to the exact gain at a whole octave (the founding's).
    pub fn row_gain(&self) -> Result<u64> {
        let mut top = i128::MIN;
        for k in 0..2 * self.declaration.heads {
            top = top.max(temper_octave(self.theta[self.layout.temper + k])?);
        }
        let reals = 4 * self.declaration.modes as u64;
        Ok(if top >= 0 { reals << top } else { reals >> -top } + 1)
    }

    /// [definition; agent-inferred, November 2] **A row's bound as the material stands** (§14.11,
    /// §15.10): [`Declaration::row_bits`] with the gain read from the largest temperature the
    /// material holds, since the temperatures are deposited.
    pub fn row_bits(&self) -> Result<u32> {
        let d = &self.declaration;
        let gain = self.row_gain()? as u32;
        let reach_bits = d.reach_bits() as u32;
        let spread = gain + (usize::BITS - 1 - d.reach.leading_zeros()) + 2;
        let terms = (usize::BITS - (d.reach + 2 * reach_bits as usize).leading_zeros()) as u32;
        Ok(62 + WEIGHT_BITS + reach_bits + spread + terms + 64 + reach_bits + 1)
    }

    pub(crate) fn reaches(&self) -> Reaches {
        let (dw, m2, f) = (self.declaration.width, 2 * self.declaration.complex(), self.declaration.contacts);
        let l = &self.layout;
        let r = |start: usize, len: usize| reach(&self.theta[start..start + len]);
        let j = self.declaration.triads;
        Reaches { probe: r(l.probe, m2 * dw), q: r(l.q, m2 * dw), v: r(l.v, m2 * dw), out: r(l.out, dw * m2), a: r(l.a, f * dw), b: r(l.b, f * dw), w: r(l.w, dw * f), carry: r(l.carry, 2 * self.declaration.carry * dw), triad: r(l.triad, 6 * j * dw), w_triad: r(l.w_triad, dw * 2 * j), read: r(l.read, dw * dw), moment_face: r(l.moment_face, dw * m2), junction: r(l.junction, usize::from(self.declaration.junction) * dw), pump: r(l.pump, 2 * self.declaration.carry * usize::from(self.declaration.pump) * dw) }
    }

    /// [the lead, November 17] Each site's written class where it is known (resolved and carried as no face), the alphabet's length elsewhere:
    /// the sources whose keys a row's closed face reads ([`crate::closed`]).
    pub(crate) fn known_classes(region: &Region, alphabet: usize) -> Vec<usize> {
        (0..region.classes.len()).map(|t| if !region.unresolved[t] && Self::carried(region, t).is_none() { region.classes[t] } else { alphabet }).collect()
    }

    /// A site's encoding row: its class, or the unresolved row.
    pub(crate) fn row(&self, region: &Region, t: usize) -> usize {
        if region.unresolved[t] { self.declaration.alphabet } else { region.classes[t] }
    }

    /// One tick of the constitution over the region's faces `x` (`[t][D]`), its temporaries
    /// written to `cell`.
    #[allow(clippy::too_many_arguments)]
    /// [the boundary chart] `sided`: under [`Sided::Chart`] the passage is read at its boundary ([`Constitution::chart_faces`]): each site
    /// receives on the clock it holds before its own symbol arrives (the receivers' clocks given; `paces` are the sources'), hears only
    /// what stands before it, and its strand contacts and circles are the ones that come from before it. Under [`Sided::Before`], a
    /// ruler's ([`Constitution::ruler_far`] at `3`), each site keeps its kind and its clock and hears only what stands before it.
    #[allow(clippy::too_many_arguments, reason = "the tick's declared operands")]
    pub(crate) fn tick(&self, x: &mut [i64], definite: &[bool], keyed: &[bool], paces: &Paces, moment: &[i64], reaches: &Reaches, window: Option<&[bool]>, cell: &mut TickCell, sided: Sided) -> Result<()> {
        let (one_sided, boundary, twins_from) = match sided {
            Sided::Both => (false, None, None),
            Sided::Before { .. } => (true, None, None),
            Sided::Chart(rx) => (true, Some(rx), None),
            Sided::Strand { known, .. } => (true, None, Some(known)),
        };
        let past = matches!(sided, Sided::Before { past: true } | Sided::Strand { past: true, .. });
        // [definition; the lead, November 25] A passage read as its stretches: each stretch's first place a cut for its open places.
        let stretches: Vec<usize> = match sided {
            Sided::Strand { stretches, .. } => stretches.to_vec(),
            _ => Vec::new(),
        };
        let receiving = boundary.unwrap_or(paces);
        let d = &self.declaration;
        let (dw, m, n, f, heads) = (d.width, d.complex(), d.modes, d.contacts, d.heads);
        let m2 = 2 * m;
        let sites = x.len() / dw;
        // [the strand's two streams] The sites that can be heard (the known stream's; every site where there is no second stream) and a
        // site's place among them.
        let heard = twins_from.unwrap_or(sites);
        let place = |t: usize| if t >= heard { t - heard } else { t };
        // [measurement] A ruler's cut, read on a strand's two streams alone ([`Constitution::ruler_cut`]).
        let cut = self.ruler_cut.filter(|_| twins_from.is_some());
        let l = &self.layout;
        let (trits, buckets) = (d.class_trits(), d.classes());
        // The chart, lane by lane.
        cell.read = Vec::with_capacity(sites * dw);
        cell.scale = Vec::with_capacity(sites * d.lanes);
        for xt in x.chunks_exact(dw) {
            lane_chart(xt, d.lanes, &mut cell.read, &mut cell.scale)?;
        }
        // The key word a head, and the value.
        let mut q = vec![0i64; sites * m2];
        let mut v = vec![0i64; sites * m2];
        for t in 0..sites {
            let rt = &cell.read[t * dw..(t + 1) * dw];
            affine(&self.theta[l.q..l.q + m2 * dw], reaches.q, dw, rt, Some(&self.theta[l.q_bias..l.q_bias + m2]), MATERIAL_BITS, MATERIAL_BITS, &mut q[t * m2..(t + 1) * m2])?;
            affine(&self.theta[l.v..l.v + m2 * dw], reaches.v, dw, rt, Some(&self.theta[l.v_bias..l.v_bias + m2]), MATERIAL_BITS, MATERIAL_BITS, &mut v[t * m2..(t + 1) * m2])?;
            // A value is linear in its site's moment (§15.1), never normalized before it.
            for (vv, &mv) in v[t * m2..(t + 1) * m2].iter_mut().zip(&moment[t * m2..(t + 1) * m2]) {
                *vv = fit64(*vv as i128 + mv as i128)?;
            }
        }
        // Every receiver's probe (§16.19): its own chart of the same read.
        let mut pr = vec![0i64; sites * m2];
        for t in 0..sites {
            let rt = &cell.read[t * dw..(t + 1) * dw];
            affine(&self.theta[l.probe..l.probe + m2 * dw], reaches.probe, dw, rt, Some(&self.theta[l.probe_bias..l.probe_bias + m2]), MATERIAL_BITS, MATERIAL_BITS, &mut pr[t * m2..(t + 1) * m2])?;
            // [definition; §16.20] A receiver asks with what has reached its place: its probe reads its moment at the
            // turned modes, the moment its value carries (§15.1), so an open site probes by its strand's sources.
            for (pp, &mv) in pr[t * m2..(t + 1) * m2].iter_mut().zip(&moment[t * m2..(t + 1) * m2]) {
                *pp = fit64(*pp as i128 + mv as i128)?;
            }
        }
        // The resonance classes, head by head (§12, §16.19): a source's the shells of its unframed key word (the
        // class it is met in), a receiver's the shells of its unframed probe word and the classes it probes
        // across their seams (the classes it meets).
        let class_of = |word: &[i64], t: usize, h: usize| (0..trits).rev().fold(0u32, |c, li| 3 * c + shell(word[t * m2 + h * n + li], word[t * m2 + m + h * n + li]));
        cell.classes = (0..heads)
            .map(|h| {
                let class = (0..sites).map(|t| class_of(&q, t, h)).collect();
                let probe_class = (0..sites).map(|t| class_of(&pr, t, h)).collect();
                let probed = (0..sites).map(|t| probes((0..trits).map(|li| (pr[t * m2 + h * n + li], pr[t * m2 + m + h * n + li])), band_bits(trits))).collect();
                ClassLists { far: self.ruler_far, one_sided, past, all_listen: boundary.is_some(), twins_from: heard, cut, stretches: stretches.clone(), ..ClassLists::of(class, definite.to_vec(), buckets).probing(probe_class, probed).keyed(keyed.to_vec()) }
            })
            .collect();
        cell.word = q.clone();
        cell.vword = v.clone();
        cell.probe = pr.clone();
        // The frame, by head: [h][t][2n], real parts then imaginary.
        let span = 2 * n;
        cell.q = vec![0i64; heads * sites * span];
        cell.v = vec![0i64; heads * sites * span];
        for h in 0..heads {
            for t in 0..sites {
                let at = (h * sites + t) * span;
                for li in 0..n {
                    let c = h * n + li;
                    let (ur, ui) = self.frame_placed(paces, t, place(t), h, li);
                    let (ur, ui) = (ur as i128, ui as i128);
                    let (qr, qi) = (q[t * m2 + c] as i128, q[t * m2 + m + c] as i128);
                    let (vr, vi) = (v[t * m2 + c] as i128, v[t * m2 + m + c] as i128);
                    cell.q[at + li] = fit64(release(ur * qr - ui * qi, MOVE_BITS))?;
                    cell.q[at + n + li] = fit64(release(ui * qr + ur * qi, MOVE_BITS))?;
                    cell.v[at + li] = fit64(release(ur * vr - ui * vi, MOVE_BITS))?;
                    cell.v[at + n + li] = fit64(release(ui * vr + ur * vi, MOVE_BITS))?;
                }
            }
        }
        // The contact pairs words at unit power: each head's framed word read as a ratio to its own
        // power (`ratio_to_power` over the head's `2n` reals), so a word's contact with an equal word
        // is `2n`, the most any pair reaches, and a pair's is `2n` times its cosine.
        cell.qscale = vec![0i128; heads * sites];
        for hs in 0..heads * sites {
            let slice = &mut cell.q[hs * span..(hs + 1) * span];
            let (r, s) = ratio_to_power(slice)?;
            for (slot, v) in slice.iter_mut().zip(r) {
                *slot = v as i64;
            }
            cell.qscale[hs] = s;
        }
        // The probe framed and at unit power alike.
        cell.pq = vec![0i64; heads * sites * span];
        cell.pscale = vec![0i128; heads * sites];
        for h in 0..heads {
            for t in 0..sites {
                let at = (h * sites + t) * span;
                for li in 0..n {
                    let c = h * n + li;
                    let (ur, ui) = self.frame_placed(receiving, t, place(t), h, li);
                    let (ur, ui) = (ur as i128, ui as i128);
                    let (qr, qi) = (pr[t * m2 + c] as i128, pr[t * m2 + m + c] as i128);
                    cell.pq[at + li] = fit64(release(ur * qr - ui * qi, MOVE_BITS))?;
                    cell.pq[at + n + li] = fit64(release(ui * qr + ur * qi, MOVE_BITS))?;
                }
                let slice = &mut cell.pq[at..at + span];
                let (r, s) = ratio_to_power(slice)?;
                for (slot, v) in slice.iter_mut().zip(r) {
                    *slot = v as i64;
                }
                cell.pscale[h * sites + t] = s;
            }
        }
        // The contact and the current over each site's support, head by head (§2.5, §14.10, §14.11,
        // §15.2): `z_ij = 2^(−β) Σ_m lock_m(ŵ_i, ŵ_j) − ⌊log₂ |i − j|⌋` on `2^(−16)` bits for a met source
        // (each mode's [`lock`] carried by its skin decay), and for each octave's crowd of definite
        // sources its mean word at the octave's falloff. The row is a series ([`SeriesRow`]): each term
        // `2^z` times its multiplier (a crowd's count) keeps its own exponent, the terms are summed whole,
        // and the current `ỹ_i = Σ_k e_k ṽ_k / Σ_k e_k` is released once; each term's share of the row is
        // formed once for the return. The current returns to the receiving site's own frame,
        // `y_i = conj(U_i) ỹ_i`.
        cell.rows = Vec::with_capacity(heads * sites);
        cell.y = vec![0i64; sites * m2];
        let lock_prev = std::mem::take(&mut cell.lock_prev);
        let one = 1u128 << WEIGHT_BITS;
        let carried = |v: Option<i128>| v.ok_or(TowerError::Refused("a lock past its 128-bit carrier"));
        cell.crowds = Vec::with_capacity(heads * sites);
        cell.sums = Vec::with_capacity(heads);
        for h in 0..heads {
            let lists = &cell.classes[h];
            // [the lead, November 21] The friction read from each receiver's state at this tick, `release(⟨a_h, r̂_i⟩, 24)` on `2^(−16)` bits an
            // octave ([`Declaration::friction_gate`]); zero where the field has no gate.
            let gates: Vec<i128> = if d.friction_gate {
                let a = &self.theta[self.layout.friction_gate + h * dw..self.layout.friction_gate + (h + 1) * dw];
                cell.read.chunks_exact(dw).map(|r| release(a.iter().zip(r).map(|(&w, &x)| i128::from(w) * i128::from(x)).sum::<i128>(), MATERIAL_BITS)).collect()
            } else {
                vec![0; sites]
            };
            let sums = Sums::of(&cell.q[h * sites * span..(h + 1) * sites * span], &cell.v[h * sites * span..(h + 1) * sites * span], definite, span);
            // [definition; agent-inferred, November 3, §16.38] **Conservation of faces**: a still head reads content
            // alone, so the definite sources of one resonance class are one face to it, and that face's mass is shared
            // among them: each source's score is lowered by the octave of its class's definite count, `⌊log₂ c⌋`, as
            // the falloff lowers it by the octave of its distance. A turned head reads place as well, and to it every
            // place is its own face.
            // [definition; agent-inferred, November 3, §16.38] A still head reads content at any distance, so its source is
            // weighed by its face's multiplicity and not by its distance; the octave of distance is a turned head's, which
            // reads place.
            let shared = !d.carries_moment(h);
            let falloff = |gap: usize, j: usize, i: usize| -> i128 {
                if !shared {
                    return octave(gap) as i128;
                }
                octave(lists.class_count(j, i).max(1)) as i128
            };
            for i in 0..sites {
                // [E] A receiver outside every window of a cut room meets no source this tick: its current is zero.
                if window.is_some_and(|w| !w[i]) {
                    cell.rows.push(Vec::new());
                    cell.crowds.push(Vec::new());
                    continue;
                }
                // [the boundary chart] The passage's first site has nothing before it: it meets no source, and its current is zero.
                if one_sided && place(i) == 0 {
                    cell.rows.push(Vec::new());
                    cell.crowds.push(Vec::new());
                    continue;
                }
                // Every receiver probes with its own probe word (§16.19), against each source's key.
                let wi = &cell.pq[(h * sites + i) * span..(h * sites + i + 1) * span];
                // The lock's temperature for this receiver's kind (§15.10).
                let temper = self.temper(h, lists.listens(i))?;
                // The head's friction of distance for this receiver's kind ([`Declaration::friction`]), a ruler's beside it where set.
                let friction = self.friction(h, lists.listens(i)) + gates[i];
                let mut series = SeriesRow::new(span);
                let mut row: Vec<Source> = Vec::new();
                // [measurement] The class hairs across a ruler's cut ([`CUT_HAIRS`]): past the cut, for each class the receiver probes, its
                // definite sites before the cut summed whole at no fade (or at the law's weights, [`CUT_HAIRS_WEIGHED`]): each hair's mass on
                // the weights' grain, its key and value words at that grain, and whether it is heard ([`CUT_HAIRS_COHERENT`]: where its value word's power
                // stands over chance, its sites are not heard one by one).
                let mut hairs: Vec<(i128, Vec<i128>, Vec<i128>, bool, u32)> = Vec::new();
                // The weights' grain: one place past the farthest octave a falloff reaches in the region (an octave of distance or of a
                // class's count, each under the region's sites), so every weight `2^(−f)` stands on it whole.
                let grain = usize::BITS - sites.max(1).leading_zeros();
                let hair_cut = lists.cut.filter(|&(c, mask)| mask & CUT_HAIRS != 0 && place(i) >= c);
                if let Some((c, mask)) = hair_cut {
                    let weighed = mask & CUT_HAIRS_WEIGHED != 0;
                    let coherent = mask & CUT_HAIRS_COHERENT != 0;
                    // The law's falloff here: a turned head's octave of distance, a still head's octave of the class's definite count before the
                    // receiver (the law's shared face, its members past the cut and before it together).
                    let weight = |j: usize, k: u32| -> i128 {
                        let f = if !weighed { 0 } else if shared { octave(lists.definite_before(k, place(i)).len().max(1)) } else { octave(place(i).abs_diff(j)) };
                        (1i128 << grain) >> f
                    };
                    let mut probed: Vec<u32> = std::iter::once(lists.probe_class[i]).chain(lists.probes.get(i).into_iter().flatten().copied()).collect();
                    probed.sort_unstable();
                    probed.dedup();
                    for k in probed {
                        let js = lists.definite_before(k, c);
                        let mut count = 0i128;
                        let mut chance = 0i128;
                        let (mut word, mut value) = (vec![0i128; span], vec![0i128; span]);
                        for &j in js {
                            let w = weight(j as usize, k);
                            count += w;
                            let at = (h * sites + j as usize) * span;
                            let mut power = 0i128;
                            for r in 0..span {
                                word[r] += w * cell.q[at + r] as i128;
                                value[r] += w * cell.v[at + r] as i128;
                                power += (cell.v[at + r] as i128).pow(2);
                            }
                            chance += w * w * power;
                        }
                        if count == 0 {
                            continue;
                        }
                        // A hair is heard where its value word's power stands over chance, `|V|² > Σ w_j² |ṽ_j|²` (unrelated sources give their
                        // sum; at unit weights it is `|V|² > P`, the formal pass's `e^(−Ξ) > 1/M`), or always under the plain hairs.
                        let heard = !coherent || value.iter().map(|&v| v * v).sum::<i128>() > chance;
                        hairs.push((count, word, value, heard, k));
                    }
                    CUT_PAIRS_HAIR.fetch_add(hairs.iter().filter(|h| h.3).count() as u64, std::sync::atomic::Ordering::Relaxed);
                }
                let merged: Vec<u32> = hairs.iter().filter(|h| h.3 && hair_cut.is_some_and(|(_, mask)| mask & CUT_HAIRS_COHERENT != 0)).map(|h| h.4).collect();
                for j in lists.support(i) {
                    // A ruler's cut: a site before it, past the near field, heard one by one is counted; under the coherent hairs a site whose
                    // class's hair is heard is heard in it alone.
                    if lists.cut.is_some_and(|(c, _)| place(i) >= c && j < c && place(i).abs_diff(j) >= NEAR) {
                        if merged.contains(&lists.class[j]) {
                            continue;
                        }
                        CUT_PAIRS_FAR.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    }
                    let wj = &cell.q[(h * sites + j) * span..(h * sites + j + 1) * span];
                    let vj = &cell.v[(h * sites + j) * span..(h * sites + j + 1) * span];
                    // Each mode's lock carried by its skin decay across the pair's distance, summed
                    // whole and released once (a still head's `D = 1` reads the bare lock exactly).
                    let d = place(i).abs_diff(j);
                    let mut s = 0i128;
                    let mut value = vec![0i128; span];
                    for li in 0..n {
                        let decay = match boundary {
                            Some(rx) => self.pair_decay_between(rx, i, paces, j, h, li),
                            None => self.pair_decay_placed(paces, h, li, i, j, d),
                        };
                        s = carried(s.checked_add(lock((wi[li] as i128, wi[n + li] as i128), (wj[li] as i128, wj[n + li] as i128), 1, decay)?))?;
                        (value[li], value[n + li]) = (decayed(decay, vj[li]), decayed(decay, vj[n + li]));
                    }
                    let base = fit64(release(s, FACE_BITS + 2 * self.decay(h, 0, d).1 + 1))?;
                    // [measurement] An open row's carried lock, where read ([`Constitution::lock_carry`]).
                    let base = match (self.lock_carry, lock_prev.get(h * sites + i)) {
                        (Some(g), Some(prev)) if lists.listens(i) => {
                            let carried = prev.iter().find(|&&(pj, _)| pj as usize == j).map_or(0, |&(_, c)| c);
                            fit64(base as i128 + release(g as i128 * carried as i128, GAMMA_BITS))?
                        }
                        _ => base,
                    };
                    let z = fit64(release(temper * base as i128, MATERIAL_BITS) - (falloff(d, j, i) << FACE_BITS) - friction * octave(d) as i128)?;
                    series.push(self.face(z), one, one, &value);
                    row.push(Source { j: j as u32, p: 0, s: base });
                }
                // The far field blurred (§14.10): each octave's crowd of definite sources on each side,
                // heard as `|C|` sources at the mean of their words at the octave's falloff; its value
                // term is its decayed value sum, its mass term `|C|` times its face.
                let mut crowds: Vec<Crowd> = Vec::new();
                // An open receiver hears every definite source sharply (§15.9), so no crowd of them.
                // [measurement] Past a ruler's cut a crowd holds the sites from the cut on, and what stands before the cut is heard as its
                // octave's crowd only where the mask lets it across, by every receiver there (an open place among them).
                let ranges: Vec<(usize, usize, u32)> = match lists.cut_for(place(i)) {
                    None => crowd_ranges(place(i), heard).into_iter().filter(|&(lo, _, _)| lists.crowded(i) && (!one_sided || lo < i)).collect(),
                    // Under `CUT_UNTENDED` a receiver before the cut hears no crowd; the others before it hear the law's.
                    Some((c, mask)) if place(i) < c => crowd_ranges(place(i), heard).into_iter().filter(|&(lo, _, _)| lists.crowded(i) && lo < place(i) && mask & CUT_UNTENDED == 0).collect(),
                    // A definite receiver past the cut: the law's crowds whole where the mask lets them across, else their part from the cut on.
                    Some((c, mask)) if lists.crowded(i) => crowd_ranges(place(i), heard)
                        .into_iter()
                        .filter(|&(lo, hi_, _)| lo < place(i) && (mask & CUT_CROWDS != 0 || hi_ >= c))
                        .map(|(lo, hi_, level)| (if mask & CUT_CROWDS != 0 { lo } else { lo.max(c) }, hi_, level))
                        .collect(),
                    // An open place past the cut: each octave's crowd before the cut, where the mask gives it that path.
                    Some((c, mask)) => crowd_ranges(place(i), heard).into_iter().filter(|&(lo, _, _)| mask & CUT_OPEN_CROWDS != 0 && lo < c).map(|(lo, hi_, level)| (lo, hi_.min(c - 1), level)).collect(),
                };
                for (lo, hi_, level) in ranges {
                    let count = sums.count(lo, hi_);
                    if count == 0 {
                        continue;
                    }
                    let word = sums.words(lo, hi_);
                    let mut score = 0i128;
                    let mut value = vec![0i128; span];
                    for li in 0..n {
                        let decay = self.octave_decay(paces, h, li, i, level, lo > i);
                        score = carried(score.checked_add(lock((wi[li] as i128, wi[n + li] as i128), (word[li], word[n + li]), count as i128, decay)?))?;
                        (value[li], value[n + li]) = (decayed_wide(decay, sums.value(lo, hi_, li)), decayed_wide(decay, sums.value(lo, hi_, n + li)));
                    }
                    let base = fit64(div_nearest(score, ((count * count) as i128) << (FACE_BITS + 2 * self.decay(h, 0, 1 << level).1 + 1)))?;
                    let z = fit64(release(temper * base as i128, MATERIAL_BITS) - ((level as i128) << FACE_BITS) - friction * level as i128)?;
                    series.push(self.face(z), (count as u128) << WEIGHT_BITS, one, &value);
                    crowds.push(Crowd { lo, hi: hi_, level, count, z, e: 0, s: base });
                }
                // [measurement] The class hairs across a ruler's cut ([`CUT_HAIRS`]), after the row's crowds; no share is kept for them (a cut
                // is read forwards only).
                for (count, word, value) in hairs.iter().filter(|h| h.3).map(|h| (h.0, &h.1, &h.2)) {
                    let mut score = 0i128;
                    for li in 0..n {
                        score = carried(score.checked_add(lock((wi[li] as i128, wi[n + li] as i128), (word[li], word[n + li]), count, (1, 0))?))?;
                    }
                    let base = fit64(div_nearest(score, (count * count) << (FACE_BITS + 1)))?;
                    let z = fit64(release(temper * base as i128, MATERIAL_BITS))?;
                    series.push(self.face(z), (count as u128) << (WEIGHT_BITS - grain), one >> grain, value);
                }
                let (framed, shares) = series.release();
                for (src, &share) in row.iter_mut().zip(&shares) {
                    src.p = share;
                }
                for (c, &share) in crowds.iter_mut().zip(&shares[row.len()..]) {
                    c.e = share;
                }
                for li in 0..n {
                    let (ur, ui) = self.frame_placed(receiving, i, place(i), h, li);
                    let (ur, ui) = (ur as i128, ui as i128);
                    let (yr, yi) = (fit64(framed[li])? as i128, fit64(framed[n + li])? as i128);
                    let c = h * n + li;
                    cell.y[i * m2 + c] = fit64(release(ur * yr + ui * yi, MOVE_BITS))?;
                    cell.y[i * m2 + m + c] = fit64(release(ur * yi - ui * yr, MOVE_BITS))?;
                }
                cell.rows.push(row);
                cell.crowds.push(crowds);
            }
            cell.sums.push(sums);
        }
        let mut o = vec![0i64; dw];
        for t in 0..sites {
            affine(&self.theta[l.out..l.out + dw * m2], reaches.out, m2, &cell.y[t * m2..(t + 1) * m2], Some(&self.theta[l.out_bias..l.out_bias + dw]), MATERIAL_BITS, MATERIAL_BITS, &mut o)?;
            for (xv, ov) in x[t * dw..(t + 1) * dw].iter_mut().zip(&o) {
                *xv = fit64(*xv as i128 + *ov as i128)?;
            }
        }
        // The pair contact.
        cell.read2 = Vec::with_capacity(sites * dw);
        cell.scale2 = Vec::with_capacity(sites * d.lanes);
        for xt in x.chunks_exact(dw) {
            lane_chart(xt, d.lanes, &mut cell.read2, &mut cell.scale2)?;
        }
        cell.a = vec![0i64; sites * f];
        cell.b = vec![0i64; sites * f];
        cell.c = vec![0i64; sites * f];
        for t in 0..sites {
            let rt = &cell.read2[t * dw..(t + 1) * dw];
            affine(&self.theta[l.a..l.a + f * dw], reaches.a, dw, rt, Some(&self.theta[l.a_bias..l.a_bias + f]), MATERIAL_BITS, MATERIAL_BITS, &mut cell.a[t * f..(t + 1) * f])?;
            affine(&self.theta[l.b..l.b + f * dw], reaches.b, dw, rt, Some(&self.theta[l.b_bias..l.b_bias + f]), MATERIAL_BITS, MATERIAL_BITS, &mut cell.b[t * f..(t + 1) * f])?;
        }
        let half = f / 2;
        // [definition; the lead, December 1] The chart's facets drive the circles they read: a known site's symbol adds its facets' drive
        // to its circles' `b` ([`crate::field::chart::ChartRows::drive`]), the chart's circles the field's last `B`.
        if let (Some(c), false) = (self.chart.as_ref(), cell.facet_classes.is_empty()) {
            let first = d.carry_first() + d.carry - c.circles;
            for (t, class) in cell.facet_classes.iter().enumerate() {
                if let Some(a) = *class {
                    let drive = c.drive(a);
                    for k in 0..c.circles {
                        cell.b[t * f + first + k] = fit64(i128::from(cell.b[t * f + first + k]) + i128::from(drive[k]))?;
                        cell.b[t * f + half + first + k] = fit64(i128::from(cell.b[t * f + half + first + k]) + i128::from(drive[c.circles + k]))?;
                    }
                }
            }
        }
        // [definition; agent-inferred, November 3, §16.34] The complex product a contact (§15.1) is a pair contact along the strand: contact
        // `e < f/2` is `a_e + i a_(f/2+e)` at the site against its strand neighbour's `b`, the one before it at an even `e` and the one after at
        // an odd ([`strand_mate`]), so two ring faces compose by adding their phases, `q(x + y) = q(x) q(y)`, across the strand's contact; none
        // past the region's ends. The plain contacts are the first `f/2 − C` ([`Declaration::carry`]).
        let plain = d.carry_first();
        for t in 0..sites {
            for e in 0..plain {
                let (ar, ai) = (cell.a[t * f + e] as i128, cell.a[t * f + half + e] as i128);
                // [the boundary chart] At a boundary an odd contact's mate, the site after, has not arrived.
                // [the strand's two streams] An open place's mate is the known site before its place; a known site's is among the known.
                let mate = sided_mate(t, e, heard, one_sided, past);
                // [measurement] A ruler's forward at `8`: no plain contact meets its mate.
                let mate = mate.filter(|_| self.ruler_far != 8);
                // [measurement] Past a ruler's cut a contact meets no mate before the cut, but where the mask lets the near field across.
                let mate = mate.filter(|&s| cut.is_none_or(|(c, mask)| place(t) < c || s >= c || mask & CUT_NEAR != 0));
                let (br, bi) = match mate {
                    Some(s) => (cell.b[s * f + e] as i128, cell.b[s * f + half + e] as i128),
                    None => (0, 0),
                };
                cell.c[t * f + e] = fit64(release(ar * br - ai * bi, FACE_BITS))?;
                cell.c[t * f + half + e] = fit64(release(ar * bi + ai * br, FACE_BITS))?;
            }
        }
        // [definition; theory, November 11 17:25 and November 12 (G98)] **The carry circles' scan** ([`Declaration::carry`]): at each site
        // the circles' charts `q = Q r̂ + q_b`, `ℓ = L r̂ + ℓ_b` (one affine, at the grains `a` and `b` are read at), the gate
        // `γ = γ̂(q)/(1 + d₀ 2^ℓ)` ([`carry_gate`]) and the drive coupled through the same leak, `κ b` with `κ = N₀ d/(1 + d)` ([`carry_coupling`]);
        // then along the strand, one release a step in strand order (never a parallel prefix, which would reorder the releases): circle `k` is
        // contact `e = f/2 − C + k`, even `e` from the left and odd from the right, `p(t) = a(t) Qm(t)` released at the face's grain and
        // `Q(t) = κ(t) b(t) + release(γ(t) Qm(t), 30)` with `Qm(t) = Q(t ∓ 1)`, `Q` zero before the region's first site (past its last, for odd
        // `e`).
        let circles = d.carry;
        if circles > 0 {
            let c2 = 2 * circles;
            cell.qh = vec![0i64; sites * c2];
            cell.gam = vec![0i64; sites * c2];
            cell.kb = vec![0i64; sites * c2];
            cell.qm = vec![0i64; sites * c2];
            // [definition; the lead, November 19] The pump's chart beside the turn's and the leak's, where the circles are pumped
            // ([`Declaration::pump`], [`carry_gate_pumped`]): `p = P r̂ + p_b`, one affine at the same grains.
            let pumped = d.pump;
            if pumped {
                cell.ph = vec![0i64; sites * c2];
                cell.eta = vec![0i64; sites * c2];
            }
            for t in 0..sites {
                let rt = &cell.read2[t * dw..(t + 1) * dw];
                affine(&self.theta[l.carry..l.carry + c2 * dw], reaches.carry, dw, rt, Some(&self.theta[l.carry_bias..l.carry_bias + c2]), MATERIAL_BITS, MATERIAL_BITS, &mut cell.qh[t * c2..(t + 1) * c2])?;
                if pumped {
                    affine(&self.theta[l.pump..l.pump + c2 * dw], reaches.pump, dw, rt, Some(&self.theta[l.pump_bias..l.pump_bias + c2]), MATERIAL_BITS, MATERIAL_BITS, &mut cell.ph[t * c2..(t + 1) * c2])?;
                }
                for k in 0..circles {
                    let (q, lk) = (cell.qh[t * c2 + k] as i128, cell.qh[t * c2 + circles + k] as i128);
                    let ((yr, yi), kappa) = if pumped {
                        let ((yr, yi), (er, ei), _, _, kappa) = carry_gate_pumped(&self.exponential, q, lk, (cell.ph[t * c2 + k] as i128, cell.ph[t * c2 + circles + k] as i128))?;
                        cell.eta[t * c2 + k] = er;
                        cell.eta[t * c2 + circles + k] = ei;
                        ((yr, yi), kappa)
                    } else {
                        let (gate, friction) = carry_gate(&self.exponential, q, lk)?;
                        (gate, carry_coupling(friction))
                    };
                    cell.gam[t * c2 + k] = yr;
                    cell.gam[t * c2 + circles + k] = yi;
                    let e = plain + k;
                    cell.kb[t * c2 + k] = carry_drive(kappa, cell.b[t * f + e])?;
                    cell.kb[t * c2 + circles + k] = carry_drive(kappa, cell.b[t * f + half + e])?;
                }
            }
            // [the boundary chart] At a boundary a circle scanned from the right brings what has not arrived: it stays at rest.
            // [measurement] A ruler's forward at `7`: every circle stays at rest.
            for k in (0..circles).filter(|&k| (!one_sided || past || (plain + k) % 2 == 0) && self.ruler_far != 7) {
                let e = plain + k;
                let (mut qr, mut qi) = (0i128, 0i128);
                // [measurement] The orbit with its residue carried, 48 bits finer, where a ruler reads it ([`Constitution::ruler_scan_carry`]).
                let (mut xr, mut xi) = (0i128, 0i128);
                for step in 0..heard {
                    // [the strand's odd contacts face the past] Every circle of a one-sided stream that is scanned is scanned from the left.
                    let t = if e % 2 == 0 || one_sided { step } else { heard - 1 - step };
                    // [measurement] At a ruler's cut every circle is at rest, but where the mask lets its charge across.
                    if cut.is_some_and(|(c, mask)| t == c && mask & CUT_CIRCLES == 0) {
                        ((qr, qi), (xr, xi)) = ((0, 0), (0, 0));
                    }
                    if self.ruler_scan_carry {
                        (qr, qi) = (release(xr, 48), release(xi, 48));
                    }
                    cell.qm[t * c2 + k] = fit64(qr)?;
                    cell.qm[t * c2 + circles + k] = fit64(qi)?;
                    let (ar, ai) = (cell.a[t * f + e] as i128, cell.a[t * f + half + e] as i128);
                    cell.c[t * f + e] = fit64(release(ar * qr - ai * qi, FACE_BITS))?;
                    cell.c[t * f + half + e] = fit64(release(ar * qi + ai * qr, FACE_BITS))?;
                    let (yr, yi) = (i128::from(cell.gam[t * c2 + k]), i128::from(cell.gam[t * c2 + circles + k]));
                    // [the lead, November 19] The pump's reflection `η conj(Qm)` joins the turn's term in its one release ([`Declaration::pump`]); zero
                    // where the circles are not pumped, so the sum is the unpumped one's.
                    let (er, ei) = if pumped { (i128::from(cell.eta[t * c2 + k]), i128::from(cell.eta[t * c2 + circles + k])) } else { (0, 0) };
                    if self.ruler_scan_carry {
                        let nr = (cell.kb[t * c2 + k] as i128) * (1i128 << 48) + release(yr * xr - yi * xi + er * xr + ei * xi, GAMMA_BITS);
                        let ni = (cell.kb[t * c2 + circles + k] as i128) * (1i128 << 48) + release(yr * xi + yi * xr + ei * xr - er * xi, GAMMA_BITS);
                        (xr, xi) = (nr, ni);
                        continue;
                    }
                    let next_r = cell.kb[t * c2 + k] as i128 + release(yr * qr - yi * qi + er * qr + ei * qi, GAMMA_BITS);
                    let next_i = cell.kb[t * c2 + circles + k] as i128 + release(yr * qi + yi * qr + ei * qr - er * qi, GAMMA_BITS);
                    (qr, qi) = (i128::from(fit64(next_r)?), i128::from(fit64(next_i)?));
                }
                // [the strand's two streams] An open place reads the circle as it stands before its place, and drives nothing.
                for t in heard..sites {
                    let at = place(t);
                    let (qr, qi) = (cell.qm[at * c2 + k] as i128, cell.qm[at * c2 + circles + k] as i128);
                    cell.qm[t * c2 + k] = cell.qm[at * c2 + k];
                    cell.qm[t * c2 + circles + k] = cell.qm[at * c2 + circles + k];
                    let (ar, ai) = (cell.a[t * f + e] as i128, cell.a[t * f + half + e] as i128);
                    cell.c[t * f + e] = fit64(release(ar * qr - ai * qi, FACE_BITS))?;
                    cell.c[t * f + half + e] = fit64(release(ar * qi + ai * qr, FACE_BITS))?;
                }
            }
        }
        // [definition; theory, November 12, the triad record §3 and §4] **The triads** ([`Declaration::triads`]): at each site the charts'
        // reads `α, β, γ` (one affine of the pair chart with the charts' biases, at the grains `a` and `b` are read at, `[t][6J]`), then at each
        // site with both strand mates `p = α(t) β(t − 1)` and `c^T = p γ(t + 1)`, each released at the face's grain ([`triad_products`]); none at
        // the region's two ends. Kept in the cell for the reverse.
        let (triads, j2, j6) = (d.triads, 2 * d.triads, 6 * d.triads);
        if triads > 0 {
            cell.abg = vec![0i64; sites * j6];
            for t in 0..sites {
                let rt = &cell.read2[t * dw..(t + 1) * dw];
                affine(&self.theta[l.triad..l.triad + j6 * dw], reaches.triad, dw, rt, Some(&self.theta[l.triad_bias..l.triad_bias + j6]), MATERIAL_BITS, MATERIAL_BITS, &mut cell.abg[t * j6..(t + 1) * j6])?;
            }
            (cell.tp, cell.ct) = triad_products(triads, sites, &cell.abg, d.crossing)?;
        }
        // The pair's return, `x ← x + release(W c + b_c 2^M, M)`; with triads `W c + W_T c^T + b_c 2^M` is one sum released once
        // ([`affine_joint`]), and at `J = 0` the plain affine is the one called, so every bit is as before.
        for t in 0..sites {
            if triads == 0 {
                affine(&self.theta[l.w..l.w + dw * f], reaches.w, f, &cell.c[t * f..(t + 1) * f], Some(&self.theta[l.w_bias..l.w_bias + dw]), MATERIAL_BITS, MATERIAL_BITS, &mut o)?;
            } else {
                affine_joint(&self.theta[l.w..l.w + dw * f], reaches.w, f, &cell.c[t * f..(t + 1) * f], &self.theta[l.w_triad..l.w_triad + dw * j2], reaches.w_triad, j2, &cell.ct[t * j2..(t + 1) * j2], &self.theta[l.w_bias..l.w_bias + dw], MATERIAL_BITS, MATERIAL_BITS, &mut o)?;
            }
            for (xv, ov) in x[t * dw..(t + 1) * dw].iter_mut().zip(&o) {
                *xv = fit64(*xv as i128 + *ov as i128)?;
            }
        }
        Ok(())
    }

    /// The region's forward: `K` ticks, then each unresolved site's face. `keep` holds each tick's
    /// temporaries for the reverse. [the ring record §4] Where the field reads twice ([`Declaration::mark`]), the first read is this one
    /// with no marks, and the forward returned is the second, each silent site opened on the shares of the face the first gave it.
    pub(crate) fn pass(&self, region: &Region, keep: bool) -> Result<Forward> {
        // [definition; the lead, November 18] A passage read by two streams ([`Region::strand`]): the forward is the strand's, its faces the
        // open places' (none at the first place, which has nothing before it).
        if !region.strand && region.targets.is_some() {
            return refuse("targets on a region not read by two streams");
        }
        if !region.strand && region.stretches.is_some() {
            return refuse("stretches on a region not read by two streams");
        }
        if region.strand {
            if region.unresolved.iter().any(|&u| u) || region.faces.iter().any(Option::is_some) || region.locked.iter().any(|&l| l) || region.echo.iter().any(Option::is_some) || region.port.is_some() {
                return refuse("a passage read by two streams whose sites are not all known, or that has a port");
            }
            if region.targets.is_some_and(|t| t.len() != region.classes.len()) {
                return refuse("a passage read by two streams whose targets are not one a site");
            }
            if region.targets.is_some_and(|t| t.iter().any(|&c| c != UNCOMPARED && c >= self.declaration.alphabet)) {
                return refuse("a target outside the alphabet");
            }
            self.admit_region(region)?;
            let mut strand = self.strand_pass_acted(region.classes, keep, self.past(region), self.second(region), region.stretches.unwrap_or(&[]), region.acts.unwrap_or(&[]))?;
            // [the review's step 3] The level's join at her faces: where it reaches a place (its exponent off zero) the joined face stands
            // for hers in every reading and in the comparison's code, and its covector in her return.
            if let (Some(s), Some(tp)) = (self.scale.as_deref().filter(|s| s.join), strand.tower.as_ref()) {
                strand.join = tp.join(self, s, region.classes, region.targets.unwrap_or(region.classes), &strand.faces);
            }
            // [the run-time thread's build of November 29] The unit bank's join at her faces, on a level that holds one (never beside `join`).
            if let (Some(s), Some(tp)) = (self.scale.as_deref().filter(|s| s.unit_bank.is_some()), strand.tower.as_ref()) {
                strand.bank = tp.bank(self, s, region.classes, region.targets.unwrap_or(region.classes), &strand.faces)?;
            }
            let joined = strand.join.as_ref().map(|j| j.faces.clone()).or_else(|| strand.bank.as_ref().map(|b| b.faces.clone()));
            // [the run-time thread, November 30] A join that reaches a place the heard shares joined is not built: its covector is the
            // joined face's against her logits, and under the second face her logits take only her share of it.
            if !strand.shares.is_empty() && joined.as_ref().is_some_and(|j| j.iter().zip(&strand.shares).any(|(f, sh)| f.is_some() && !sh.is_empty())) {
                return refuse("the level's join or a unit bank's at a place the heard shares joined (the second face under them is not built)");
            }
            let faces: Vec<Option<TowerFace>> = std::mem::take(&mut strand.faces).into_iter().enumerate().map(|(t, f)| (t > 0).then(|| joined.as_ref().and_then(|j| j[t].clone()).unwrap_or(f))).collect();
            return Ok(Forward { faces, strand: Some(Box::new(strand)), ..Forward::default() });
        }
        // [measurement] A ruler's forward at `3` or `4` ([`Constitution::ruler_far`]) is one read, and so is a known stream's ([`Region::before`]).
        if !self.declaration.mark || matches!(self.ruler_far, 3..=5 | 7..=9) || region.before {
            return self.pass_with(region, keep, None);
        }
        let first = self.pass_with(region, keep, None)?;
        let marks: Vec<Option<Shares>> = (0..region.classes.len()).map(|t| if Self::silent(region, t) { first.faces[t].as_ref().map(shares) } else { None }).collect();
        let mut out = self.pass_with(region, keep, Some(&marks))?;
        out.marks = Some(marks);
        if keep {
            out.first = Some(Box::new(first));
        }
        Ok(out)
    }

    /// [measurement; theory, November 15 21:16Z] **The region's forward with chosen site-ticks held** ([`Constitution::pass`] as a reading):
    /// a site whose `hold[k][t]` is set leaves tick `k` in the state it began it from. Both reads where the field reads twice.
    pub(crate) fn pass_held(&self, region: &Region, hold: &[Vec<bool>]) -> Result<Forward> {
        self.pass_held_as(region, hold, false)
    }

    /// [measurement; theory, November 15 22:29Z] **The forward with chosen site-ticks carried one tick**: a site whose `hold[k][t]` is set shows
    /// its readers at tick `k + 1` the state it began tick `k` from, and its skipped move is added once tick `k + 1` has run (a carry past the
    /// last tick reaches no reader). Both reads where the field reads twice.
    pub(crate) fn pass_carried(&self, region: &Region, hold: &[Vec<bool>]) -> Result<Forward> {
        self.pass_held_as(region, hold, true)
    }

    fn pass_held_as(&self, region: &Region, hold: &[Vec<bool>], carry: bool) -> Result<Forward> {
        if !self.declaration.mark {
            return self.pass_with_held(region, false, None, Some((hold, carry)));
        }
        let first = self.pass_with_held(region, false, None, Some((hold, carry)))?;
        let marks: Vec<Option<Shares>> = (0..region.classes.len()).map(|t| if Self::silent(region, t) { first.faces[t].as_ref().map(shares) } else { None }).collect();
        self.pass_with_held(region, false, Some(&marks), Some((hold, carry)))
    }

    /// One read of the region ([`Constitution::pass`]), its silent sites opened on `marks` where given.
    pub(crate) fn pass_with(&self, region: &Region, keep: bool, marks: Option<&[Option<Shares>]>) -> Result<Forward> {
        self.pass_with_held(region, keep, marks, None)
    }


    /// [`Constitution::pass_with`], with the site-ticks of `hold` held where given (a reading: [`Constitution::pass_held`]).
    /// [measurement; the lead, November 21, the lattice record §6.1's read] **The region's forward with one tick probed**: the pass runs as
    /// [`Constitution::pass`] reads it (both reads where the field reads twice, the probe on the second) up to tick `probe.at`, where each state
    /// `probe.perturb` gives from the tick's opening state is run through that one tick with the tick's own operands (its clocks, moments,
    /// carried locks and junction), and its state after the tick is kept; the pass stops there. A ruler for the gains of the tick's
    /// reading-then-writing map by finite differences; the constitution is only read.
    #[cfg_attr(not(test), expect(dead_code, reason = "a ruler that the host tests read (`the_ticks_gains_by_finite_differences`)"))]
    pub(crate) fn pass_probed(&self, region: &Region, probe: &mut TickProbe<'_>) -> Result<()> {
        if region.strand {
            return refuse("a probed pass of a passage read by two streams");
        }
        if !self.declaration.mark || matches!(self.ruler_far, 3..=5 | 7..=9) || region.before {
            self.pass_with_held_probed(region, false, None, None, Some(probe))?;
            return Ok(());
        }
        let first = self.pass_with(region, false, None)?;
        let marks: Vec<Option<Shares>> = (0..region.classes.len()).map(|t| if Self::silent(region, t) { first.faces[t].as_ref().map(shares) } else { None }).collect();
        self.pass_with_held_probed(region, false, Some(&marks), None, Some(probe))?;
        Ok(())
    }

    fn pass_with_held(&self, region: &Region, keep: bool, marks: Option<&[Option<Shares>]>, hold: Option<(&[Vec<bool>], bool)>) -> Result<Forward> {
        self.pass_with_held_probed(region, keep, marks, hold, None)
    }

    fn pass_with_held_probed(&self, region: &Region, keep: bool, marks: Option<&[Option<Shares>]>, hold: Option<(&[Vec<bool>], bool)>, mut probe: Option<&mut TickProbe<'_>>) -> Result<Forward> {
        self.admit_region(region)?;
        let d = &self.declaration;
        let dw = d.width;
        let reaches = self.reaches();
        let paces = self.paces(region)?;
        // [measurement] A ruler's forward ([`Constitution::ruler_far`]): at `3` the moments and the opening read only what stands before a
        // site; at `3` and `4` the level is not heard.
        let (after, levelled) = (!self.sided(region), self.levelled(region));
        let moment = self.moments_sided(region, &paces, after)?;
        let twin_moment = if d.twin { self.moments_with(region, &paces, after, true)? } else { Vec::new() };
        let mut x = self.open_sided(region, &moment, Some(twin_moment.as_slice()).filter(|t| !t.is_empty()), marks, after, self.second(region))?;
        // [the formal thread, November 21 02:52Z] The opening a lane leak holds ([`lane_leak_tick`]).
        let opening_state = (d.lane_leak || (self.ruler_leak.is_some() && self.ruler_leak_hold)).then(|| x.clone());
        let definite: Vec<bool> = (0..region.classes.len()).map(|t| Self::definite(region, t)).collect();
        let keyed: Vec<bool> = (0..region.classes.len()).map(|t| !region.unresolved[t] || Self::carried(region, t).is_some()).collect();
        // [theory, November 13, the design record §4.9] The level reads the opening's news, formed before any tick.
        let news = if levelled { self.level_news(region)? } else { Vec::new() };
        // [the formal thread, November 28 10:58 UTC] her face's expectation of the rise store's mean news, where it is charged
        let expect = if levelled { self.level_rise_expect(region)? } else { None };
        let mut out = Forward::default();
        let sites = region.classes.len();
        let mut trips = vec![0u128; sites];
        let mut before: Option<Vec<Vec<Source>>> = None;
        // [§16.44] The blanks run at the bare rate in the first tick, and each later tick at the faces the tick before
        // gave them, its clocks and moments read again.
        let blanks = !paces.kappa.is_empty() && (0..sites).any(|t| Self::silent(region, t));
        let window = d.room_window(region);
        let mut clock: Option<Box<TickClock>> = None;
        // [theory, November 13, the junction record §7] The state the tick before began from, where the tick has the return.
        let mut prior: Option<Vec<i64>> = None;
        // [measurement] The moves carried from the tick before, added once this tick has run (`pass_carried`).
        let mut carried: Vec<i64> = Vec::new();
        // [measurement] The open rows' locks carried from the tick before, where read ([`Constitution::lock_carry`]).
        let mut locks: Vec<Vec<(u32, i64)>> = Vec::new();
        for k in 0..d.ticks {
            if let Some(s) = self.scale.as_deref().filter(|s| s.split == k && levelled) {
                out.tower = Some(self.scale_forward(s, &mut x, &news, &definite, &keyed, keep, region.classes, region.unresolved, expect.as_deref())?);
            }
            let own = clock.take();
            let (tick_paces, tick_moment) = own.as_ref().map_or((&paces, &moment), |c| (&c.paces, &c.moment));
            let mut cell = TickCell::default();
            let began = d.junction.then(|| x.clone());
            let leak_from = (self.ruler_leak.is_some() || d.lane_leak).then(|| x.clone());
            if keep {
                cell.before = x.clone();
            }
            let held_from = hold.map(|_| x.clone());
            if carried.is_empty() {
                carried = vec![0i64; x.len()];
            }
            if self.lock_carry.is_some() {
                cell.lock_prev = std::mem::take(&mut locks);
            }
            let sided = if self.sided(region) { Sided::Before { past: self.past(region) } } else { Sided::Both };
            if let Some(p) = probe.as_deref_mut().filter(|p| p.at == k) {
                let states: Vec<Vec<i64>> = (p.perturb)(&x).into_iter().map(|delta| {
                    let mut xp = x.clone();
                    for (i, dv) in delta {
                        xp[i] += dv;
                    }
                    xp
                }).collect();
                let lock_prev = cell.lock_prev.clone();
                let outs: Vec<Vec<i64>> = states.into_par_iter().map(|mut xp| -> Result<Vec<i64>> {
                    let mut c = TickCell { lock_prev: lock_prev.clone(), ..TickCell::default() };
                    self.tick(&mut xp, &definite, &keyed, tick_paces, tick_moment, &reaches, window.as_deref(), &mut c, sided)?;
                    if let Some(prev) = prior.as_deref() {
                        self.junction_forward(&mut xp, prev, &reaches, &mut c)?;
                    }
                    Ok(xp)
                }).collect::<Result<Vec<_>>>()?;
                p.before = x.clone();
                p.outputs = outs;
            }
            self.tick(&mut x, &definite, &keyed, tick_paces, tick_moment, &reaches, window.as_deref(), &mut cell, sided)?;
            if self.lock_carry.is_some() {
                locks = cell.rows.iter().map(|row| row.iter().map(|src| (src.j, src.s)).collect()).collect();
            }
            if let Some(prev) = prior.as_deref() {
                self.junction_forward(&mut x, prev, &reaches, &mut cell)?;
            }
            if let (true, Some(from)) = (d.lane_leak, leak_from.as_deref()) {
                let deltas: Vec<i64> = self.theta[self.layout.lane_leak..self.layout.lane_leak + d.lanes].iter().map(|&v| lane_leak_delta(v)).collect();
                lane_leak_tick(&mut x, from, opening_state.as_deref(), &deltas, dw)?;
            }
            if let (Some((n, b)), Some(from)) = (self.ruler_leak, leak_from.as_deref()) {
                let held = opening_state.as_deref().filter(|_| self.ruler_leak_hold);
                for (i, (xv, &f)) in x.iter_mut().zip(from).enumerate() {
                    let moved = i128::from(f) - held.map_or(0, |o| i128::from(o[i]));
                    *xv = fit64(i128::from(*xv) - release(i128::from(n) * moved, b))?;
                }
            }
            if let Some(p) = probe.as_deref_mut().filter(|p| p.at == k) {
                p.after = x.clone();
                return Ok(out);
            }
            if let (Some((h, carry)), Some(from)) = (hold, held_from.as_ref()) {
                let mut next = vec![0i64; if carry { x.len() } else { 0 }];
                for t in (0..h[k].len()).filter(|&t| h[k][t]) {
                    for i in t * dw..(t + 1) * dw {
                        if carry {
                            next[i] = fit64(i128::from(x[i]) - i128::from(from[i]))?;
                        }
                        x[i] = from[i];
                    }
                }
                if carry {
                    for (xv, &c) in x.iter_mut().zip(&carried) {
                        *xv = fit64(i128::from(*xv) + i128::from(c))?;
                    }
                    carried = next;
                }
            }
            prior = began;
            if keep || self.mirror_strength.is_some() {
                cell.after = x.clone();
            }
            // [measurement; G161] The read's mirror at uniform strength, where read: every head's mirror from the state this tick left.
            if let Some(strength) = self.mirror_strength.as_ref().filter(|_| k + 1 < d.ticks) {
                let paces_k = tick_paces;
                let mut step = vec![0i128; x.len()];
                for (h, &sh) in strength.iter().enumerate().filter(|(_, sh)| **sh != 0) {
                    let (mu, _) = self.mirror_route(&cell, paces_k, &definite, h, None)?;
                    for (st, &m) in step.iter_mut().zip(&mu) {
                        *st += release(i128::from(sh) * i128::from(m), FACE_BITS);
                    }
                }
                for (xv, st) in x.iter_mut().zip(&step) {
                    *xv = fit64(i128::from(*xv) - st)?;
                }
            }
            cell.clock = own;
            if blanks && k + 1 < d.ticks {
                // [the unified-theory reading of November 6, 08:16] Only the blanks a clock reads are read: every silent place up
                // to the silent stretch's first, whose rate the stretch past it runs at (every silent place under the per-blank
                // clock); a face past it is read by no clock and returns no covector (`clock_return` folds the stretch there).
                let stretch = if self.per_blank_clock { sites } else { Self::silent_stretch(region) };
                // Under `bare_stretch` no place past the last arrival reads a face, the stretch's first among them.
                let read_to = if self.bare_stretch && !self.per_blank_clock { stretch } else { stretch + 1 };
                let reads = (0..sites).map(|t| (Self::silent(region, t) && t < read_to).then(|| self.face_of(&x[t * dw..(t + 1) * dw], &reaches)).transpose()).collect::<Result<Vec<_>>>()?;
                let blank: Vec<Option<Shares>> = reads.iter().map(|r| r.as_ref().map(|r| shares(&r.face))).collect();
                let next = self.paces_with(region, &blank)?;
                let moment = self.moments_sided(region, &next, after)?;
                clock = Some(Box::new(TickClock { paces: next, moment, blank, reads }));
            }
            out.pairs += cell.rows.iter().map(|r| r.len() as u64).sum::<u64>();
            if let Some(prev) = &before {
                round_trips(prev, &cell.rows, sites, &mut trips);
            }
            before = Some(if keep { cell.rows.clone() } else { std::mem::take(&mut cell.rows) });
            if keep {
                out.ticks.push(cell);
            }
        }
        let read = (d.ticks.saturating_sub(1) * d.heads).max(1) as u128;
        out.echo = trips.iter().map(|&t| ((t + read / 2) / read) as u64).collect();
        out.paces = paces;
        out.moment = moment;
        out.twin_moment = twin_moment;
        out.read = vec![0i32; sites * dw];
        out.lift = vec![0i64; sites * dw];
        out.scale = vec![0i128; sites * d.lanes];
        out.faces = vec![None; sites];
        out.logits = vec![None; sites];
        out.mixes = vec![None; sites];
        let known = Self::known_classes(region, d.alphabet);
        let l = &self.layout;
        let mut z = vec![0i64; d.alphabet];
        let (mut r, mut s) = (Vec::with_capacity(dw), Vec::with_capacity(d.lanes));
        for t in 0..sites {
            if !region.unresolved[t] {
                continue;
            }
            r.clear();
            s.clear();
            lane_chart(&x[t * dw..(t + 1) * dw], d.lanes, &mut r, &mut s)?;
            // The face reads each class through its encoding (§16.26): the lift `y = R r̂ + b_R`, then `z(a) = ⟨E(a), y⟩ + c_a`.
            let mut y = vec![0i64; dw];
            affine(&self.theta[l.read..l.read + dw * dw], reaches.read, dw, &r, Some(&self.theta[l.lift_bias..l.lift_bias + dw]), MATERIAL_BITS, MATERIAL_BITS, &mut y)?;
            // [Brandon, November 15 02:06Z] Where the face reads its site's loudness, its sharpness `β` from the lanes' powers.
            let beta = self.loud_beta(&s)?.map(|(b, _)| b);
            self.tied_sharp(&y, beta, &mut z)?;
            out.lift[t * dw..(t + 1) * dw].copy_from_slice(&y);
            // The cavity field (§15.3): the read less its own echo, data from the read that formed it.
            if let Some(Some(echo)) = region.echo.get(t) {
                for (zc, &lc) in z.iter_mut().zip(&echo.logits) {
                    *zc = fit64(*zc as i128 - release(echo.b as i128 * lc as i128, SHARE_BITS))?;
                }
            }
            let field = self.tempered(&z, 1);
            // [definition; the lead, November 17] The closed face ([`crate::closed`]): the field's own face mixed with what the site's heads'
            // last-tick rows close to; a port's places keep the field's face (their covector is their coupling's).
            let ported = region.port.as_ref().is_some_and(|p| t >= p.start);
            out.faces[t] = Some(match before.as_deref().filter(|_| d.closed > 0 && !ported) {
                Some(last) => {
                    let rows: Vec<&[Source]> = (0..d.heads).map(|h| last[h * sites + t].as_slice()).collect();
                    let (mixed, mix) = self.closed_mix(field, &rows, &known, &r)?;
                    out.mixes[t] = Some(mix);
                    mixed
                }
                None => field,
            });
            out.logits[t] = Some(z.clone());
            out.read[t * dw..(t + 1) * dw].copy_from_slice(&r);
            out.scale[t * d.lanes..(t + 1) * d.lanes].copy_from_slice(&s);
        }
        Ok(out)
    }
}

impl Constitution {
    /// [definition; the lead, November 18, the frontier record §6 and G-1118-7] **A passage read at its boundary by two streams.** The
    /// known stream is the passage with every place's symbol in its own row and every site hearing only what stands before it (the
    /// forward under [`Sided::Before`], one read, the level unheard), so a site's state is a function of the symbols up to its own. The
    /// second stream is an open place at every place: at place `t` the frontier's place of the region `[0, t]`, opened on the retarded
    /// moment with no row of its own symbol, on the clock it holds before its symbol arrives (its stride bare at the first tick, then its
    /// expected duration from its own face, as a blank's is), hearing every known site before it sharply against the known stream's
    /// keys and values of the same tick, its strand contact's mate the known site before it and its circles the known stream's as they
    /// stand before it. Nothing hears an open place, so the places of the second stream do not meet.
    ///
    /// `faces[t]`, `t ≥ 1`, is the same bits as the open last place of the region `[0, t]` read with every known place hearing only
    /// what stands before it (`the_strands_open_place_is_its_frontier_regions`): one forward of the passage reads what a region a place
    /// reads today. Why this form and not the chart's single stream of veiled sources ([`Constitution::chart_faces`]): read on the
    /// line's states, known places that keep their symbols and lose their after side stand half a nat from the state as trained, and
    /// veiled sources two and a half (G-1118-7).
    ///
    /// Refused on a field with triads, a junction, depth rings or a closed face; the level and the second read's mark are not in it.
    /// A reading on the host: no state changes, nothing is returned through it yet, and the card has no realization of it.
    pub fn strand_faces(&self, classes: &[usize]) -> Result<Vec<TowerFace>> {
        let d = &self.declaration;
        if d.triads > 0 || d.junction || d.depth > 0 || d.closed > 0 {
            return refuse("a passage read at its boundary on a field with triads, a junction, depth rings or a closed face");
        }
        // (the heard rows are the joined tick's: this oracle keeps no row of an open place)
        if self.heard.is_some() {
            return refuse("the second tick's oracle on a field whose open places hear their sources' rows in the lift (the joined tick reads them)");
        }
        let sites = classes.len();
        let known = vec![false; sites];
        let region = Region { acts: None, classes, unresolved: &known, faces: &[], locked: &[], echo: &[], domain: None, port: None, before: false, strand: false, past: false, second: false, targets: None, stretches: None };
        // The known stream, its ticks kept: the forward a ruler reads at `3`.
        let mut stream = self.clone();
        stream.ruler_far = 3;
        let fwd = stream.pass_with(&region, true, None)?;
        let dw = d.width;
        let reaches = self.reaches();
        let paces = &fwd.paces;
        let bare: Vec<(Vec<i64>, Vec<i64>)> = (0..d.heads).map(|h| Self::cavity_clocks(paces, h, sites)).collect();
        let on = |clocks: &[(Vec<i64>, Vec<i64>)]| -> Paces {
            let mut rx = paces.clone();
            for h in 0..d.heads {
                if let Some(p) = paces.row.get(h).copied().flatten() {
                    (rx.tau[p], rx.sigma[p]) = clocks[h].clone();
                }
            }
            rx
        };
        let receiving = on(&bare);
        let (mut y, moment) = self.cavity_forward_sided(&region, paces, false, false)?;
        // [definition; the lead, November 18, the readings of 14:30 UTC] An open place runs on the bare clock at every tick: its clock is not
        // read again from its own face (a blank's is, §16.44). Why: on the line's state trained a lap as known streams the re-read is worth
        // 0.011 nats at the frontier (the far ruler's 800 rows), and without it the open places' clocks and moments are the cavity's own
        // at every tick, so the second stream reuses the opening's forward and return whole.
        for k in 0..d.ticks {
            self.twin_tick(&mut y, &fwd.ticks[k], paces, &receiving, &moment, &reaches)?;
        }
        y.chunks_exact(dw).map(|yt| self.readout_face(yt, &reaches)).collect()
    }

    /// [measurement; the lead, November 18, the record of the two streams §14] **A strand's reads, for a ruler on the host**: each known
    /// site's read after the last tick (`[n][D]`, the lane chart of its state on `2^(−16)`), and each open place's read after every tick
    /// (`[ticks][n][D]`), as [`Constitution::strand_pass`] left them. What a place's state carries of the places before it is read
    /// from these outside the machine. A reading: the state is the same with it.
    #[allow(clippy::type_complexity)]
    pub fn strand_reads(&self, classes: &[usize], past: bool) -> Result<(Vec<i32>, Vec<Vec<i32>>)> {
        let pass = self.strand_pass(classes, true, past)?;
        let (dw, n) = (self.declaration.width, classes.len());
        let chart = |x: &[i64]| -> Result<Vec<i32>> {
            let (mut read, mut scale) = (Vec::with_capacity(x.len()), Vec::new());
            for xt in x.chunks_exact(dw) {
                lane_chart(xt, self.declaration.lanes, &mut read, &mut scale)?;
            }
            Ok(read)
        };
        let known = chart(&pass.last[..n * dw])?;
        let open = pass.ticks.iter().map(|cell| chart(&cell.after[n * dw..])).collect::<Result<_>>()?;
        Ok((known, open))
    }

    /// [measurement; the lead, November 23, the level's receipt record §5] **A strand's level cut, for a ruler on the host**: the known
    /// stream's anchors, the epoch each of the `2n` sites reads (the known sites, then the open places; `None` where a site reads none),
    /// and at each site the squared length of the row the prolongation added and of the state it was added to (on the state's grain,
    /// summed over the site's `D` coordinates: the state after tick `split − 1` and the difference of the state before tick `split`
    /// from it), as [`Constitution::strand_pass`] formed them ([`crate::field::scale::strand_level_cut`]). `None` on a field whose level
    /// does not hear a strand. Which epoch an open place at a word's first letter is handed, and how large the handed row stands beside
    /// the state it joins, are read from these outside the machine. A reading: the state is the same with it.
    #[allow(clippy::type_complexity)]
    /// [measurement; the lead, November 27, the review's build step 1] **A strand's epochs and her code over them**, for a crossing's
    /// founding ([`crate::field::units::Units::found`]): the known stream's anchors as the level cut them (its founded units held) and the
    /// code of each place's written symbol at her face (on `2^(−20)` bits), from one pass. `None` on a field without a level. A reading:
    /// the state is the same with it.
    pub fn strand_epochs(&self, classes: &[usize], past: bool) -> Result<Option<(Vec<usize>, Vec<i64>)>> {
        if self.scale.is_none() {
            return Ok(None);
        }
        let pass = self.strand_pass(classes, false, past)?;
        let Some(t) = pass.tower.as_ref() else { return Ok(None) };
        let anchors = t.strand_cut().0.to_vec();
        let codes = pass.faces.iter().zip(classes).map(|(f, &u)| face_code(f.masses[u], f.total)).collect();
        Ok(Some((anchors, codes)))
    }

    /// [measurement; the lead, November 29] **A strand's unit bank gates, for a ruler on the host** ([`crate::field::Scale::unit_bank`]):
    /// the known stream's anchors and each closed epoch's kept share on every circle (`[epoch][BANK_CIRCLES]` on `2^(−30)`; an unspelled
    /// epoch holds its charge and reads its share as the circle's last), from one pass. `None` on a field whose level holds no bank. A
    /// reading: the state is the same with it.
    #[allow(clippy::type_complexity)]
    pub fn strand_bank_gates(&self, classes: &[usize], past: bool) -> Result<Option<(Vec<usize>, Vec<bool>, Vec<i64>)>> {
        let Some(s) = self.scale.as_deref().filter(|s| s.unit_bank.is_some()) else { return Ok(None) };
        let (Some(off), Some(u)) = (s.unit_bank_offsets(), s.units.as_ref()) else { return Ok(None) };
        let pass = self.strand_pass(classes, false, past)?;
        let Some(t) = pass.tower.as_ref() else { return Ok(None) };
        let anchors = t.strand_cut().0.to_vec();
        let residues = crate::field::unit_bank::epoch_residues(u, classes, &anchors, self.declaration.alphabet);
        let ch = crate::field::unit_bank::bank_charges(self, &s.glue, &off, s.coarse.declaration.width, &residues)?;
        Ok(Some((anchors, ch.spelled, ch.keep)))
    }

    /// [measurement; the review's step 2, the lead, November 28] **A strand's face codes, for a reading on the host**: each compared epoch
    /// of the known stream, its successor's held index (`None` where it escapes) and its code at the level's face on `2^(−20)` bits
    /// ([`crate::field::Scale::face`]), from one pass. `None` on a field whose level has no face. A reading: the state is the same with it.
    #[allow(clippy::type_complexity)]
    /// [measurement; the review's step 3] **Her code and the joined code at each place of a passage read by two streams**
    /// ([`crate::field::Scale::join`]): each compared place's own code at its symbol and, where the level's join reaches it, the joined
    /// code, both on `2^(−20)` bits (`None` at the first place; the joined code `None` everywhere where the level does not join). A
    /// reading.
    #[allow(clippy::type_complexity)]
    pub fn strand_join_codes(&self, classes: &[usize], past: bool) -> Result<Vec<Option<(i64, Option<i64>)>>> {
        let pass = self.strand_pass(classes, false, past)?;
        let join = match (self.scale.as_deref().filter(|s| s.join), pass.tower.as_ref()) {
            (Some(s), Some(tp)) => tp.join(self, s, classes, classes, &pass.faces),
            _ => None,
        };
        // [the run-time thread's build of November 29] On a level with a unit bank the joined code is the bank's.
        let bank = match (self.scale.as_deref().filter(|s| s.unit_bank.is_some()), pass.tower.as_ref()) {
            (Some(s), Some(tp)) => tp.bank(self, s, classes, classes, &pass.faces)?,
            _ => None,
        };
        let joined = |t: usize| join.as_ref().and_then(|j| j.share[t]).or_else(|| bank.as_ref().and_then(|b| b.share[t])).map(|(m, tot)| face_code(m.max(1), tot));
        Ok(pass.faces.iter().enumerate().map(|(t, f)| (t > 0 && classes[t] < self.declaration.alphabet).then(|| (face_code(f.masses[classes[t]].max(1), f.total), joined(t)))).collect())
    }

    /// [measurement; the formal thread's chart of November 29 18:05 UTC] **A strand's count tension** (`ScalePass::count_tension`): the
    /// code's descent covector in the count's slopes as the state holds them (on `2^(−48)`), its curvature (on `2^(−72)`), the held epochs
    /// read and their held code (on `2^(−20)` bits), from one pass. `None` on a field whose level has no face. A reading.
    #[allow(clippy::type_complexity)]
    pub fn strand_count_tension(&self, classes: &[usize], past: bool) -> Result<Option<([i128; crate::field::unit_count::COUNT_OCTAVES], [[i128; crate::field::unit_count::COUNT_OCTAVES]; crate::field::unit_count::COUNT_OCTAVES], usize, i64)>> {
        let pass = self.strand_pass(classes, false, past)?;
        Ok(match (self.scale.as_deref(), pass.tower.as_ref()) {
            (Some(s), Some(t)) => t.count_tension(self, s),
            _ => None,
        })
    }

    /// [measurement; the review's step 2] [`Constitution::strand_face_codes`] with each epoch's successor coded from another epoch's state
    /// (`ScalePass::face_codes_shuffled`). A reading.
    #[allow(clippy::type_complexity)]
    pub fn strand_face_codes_shuffled(&self, classes: &[usize], past: bool) -> Result<Option<Vec<(usize, Option<usize>, i64)>>> {
        let pass = self.strand_pass(classes, false, past)?;
        match (self.scale.as_deref(), pass.tower.as_ref()) {
            (Some(s), Some(t)) => Ok(Some(t.face_codes_shuffled(self, s)?)),
            _ => Ok(None),
        }
    }

    /// [measurement; the review's step 2, read at its consumer] [`Constitution::strand_face_codes`] with each compared epoch's successor's
    /// span in the known stream, `[start, end)`. A reading.
    #[allow(clippy::type_complexity)]
    pub fn strand_face_spans(&self, classes: &[usize], past: bool) -> Result<Option<Vec<(usize, Option<usize>, i64, usize, usize)>>> {
        let pass = self.strand_pass(classes, false, past)?;
        Ok(pass.tower.as_ref().map(|t| {
            let a = t.anchors();
            t.face_codes().iter().map(|&(j, u, c)| (j, u, c, a[j + 1], a.get(j + 2).copied().unwrap_or(classes.len()))).collect()
        }))
    }

    pub fn strand_face_codes(&self, classes: &[usize], past: bool) -> Result<Option<Vec<(usize, Option<usize>, i64)>>> {
        if self.scale.as_deref().is_none_or(|s| s.face.is_none()) {
            return Ok(None);
        }
        let pass = self.strand_pass(classes, false, past)?;
        Ok(pass.tower.as_ref().map(|t| t.face_codes().to_vec()))
    }

    pub fn strand_cut_read(&self, classes: &[usize], past: bool) -> Result<Option<(Vec<usize>, Vec<Option<usize>>, Vec<(u128, u128)>)>> {
        let Some(split) = self.scale.as_deref().map(|s| s.split) else { return Ok(None) };
        let pass = self.strand_pass(classes, true, past)?;
        let Some(t) = pass.tower.as_ref() else { return Ok(None) };
        let (anchors, source) = t.strand_cut();
        let dw = self.declaration.width;
        let (Some(at), Some(before)) = (pass.ticks.get(split), split.checked_sub(1).and_then(|k| pass.ticks.get(k))) else {
            return refuse("a level whose split stands outside the ticks");
        };
        let square = |v: &mut dyn Iterator<Item = i128>| v.map(|x| (x * x) as u128).sum::<u128>();
        let powers = at
            .before
            .chunks_exact(dw)
            .zip(before.after.chunks_exact(dw))
            .map(|(a, b)| (square(&mut a.iter().zip(b).map(|(&a, &b)| i128::from(a) - i128::from(b))), square(&mut b.iter().map(|&b| i128::from(b)))))
            .collect();
        Ok(Some((anchors.to_vec(), source.to_vec(), powers)))
    }

    /// [measurement; the lead, November 26, the formal thread's record of nested cycles §9 item 3] **A strand's level read at its own
    /// face, for a ruler on the host**: the known stream's anchors, the epoch each of the `2n` sites reads, and at each open place that
    /// reads an epoch its symbol's code at the prolonged row alone, read through the opening's reader (the level's own face, `D` then `F`
    /// with no fine tick; the receipt's read, [`Scale::receipt`], which the caller sets on its copy of the field). The unit's news under
    /// the level, `C¹_j = Σ ĉ_t`, and the landmarks a second level would cut from it, are read from these outside the machine. Beside
    /// each code, the same symbol's code through the same reader from the row at rest, so a ruler reads the share the join left unsaid,
    /// `R/Z` (the formal thread's law of the second level's cut, November 26 23:50 UTC). A reading: no state changes. `None` where the
    /// field has no level.
    /// `rest` is the row at rest the reader codes each symbol from beside its own row: the level's standing state, the mean of its rows
    /// ([`Constitution::strand_level_rows`]; the formal thread's correction of November 27 04:23 UTC: no store is at rest, so a level with
    /// nothing crossing the join holds the mean of its rows), or a zero row (the reader's bias alone) where none is given.
    #[allow(clippy::type_complexity)]
    pub fn strand_level_face(&self, classes: &[usize], past: bool, rest: Option<&[i64]>) -> Result<Option<(Vec<usize>, Vec<Option<usize>>, Vec<(usize, i64, i64)>)>> {
        if !self.scale.as_deref().is_some_and(|s| s.receipt) {
            return refuse("a level's face is read with its receipt set on the reading's copy");
        }
        let pass = self.strand_pass(classes, true, past)?;
        let Some(t) = pass.tower.as_ref() else { return Ok(None) };
        let (anchors, source) = t.strand_cut();
        let dw = self.declaration.width;
        let reach_o = reach(&self.theta[self.layout.opening..self.layout.opening + dw * dw]);
        let zero = vec![0i64; dw];
        let rest = self.opening_read(rest.unwrap_or(&zero), reach_o)?.face;
        let codes = t.receipt_codes().into_iter().map(|(site, code)| (site, code, rest.code(classes[site - classes.len()]))).collect();
        Ok(Some((anchors.to_vec(), source.to_vec(), codes)))
    }

    /// [measurement; the lead, November 27] **A strand's level rows, for its standing state**: the sum of the prolonged rows of the open
    /// places its receipt compares (`[D₀]`, on the state's grain) and their count, read with the receipt set on the reading's copy. A
    /// ruler sums them over its passages and divides once for the level's mean row. A reading: no state changes.
    pub fn strand_level_rows(&self, classes: &[usize], past: bool) -> Result<Option<(Vec<i128>, usize)>> {
        if !self.scale.as_deref().is_some_and(|s| s.receipt) {
            return refuse("a level's rows are read with its receipt set on the reading's copy");
        }
        let pass = self.strand_pass(classes, true, past)?;
        let Some(t) = pass.tower.as_ref() else { return Ok(None) };
        let dw = self.declaration.width;
        let rows = t.receipt_rows();
        let mut sum = vec![0i128; dw];
        for row in rows.chunks_exact(dw) {
            for (s, &v) in sum.iter_mut().zip(row) {
                *s += i128::from(v);
            }
        }
        Ok(Some((sum, rows.len() / dw.max(1))))
    }

    /// [measurement; the lead, November 27, the record of the class hairs §13] **What a strand's level restricts, for a ruler on the
    /// host**: each known site's read at the split, each epoch's harmonics of its places' reads and each known site's harmonics of its
    /// news phase, beside the known stream's anchors.
    /// A reading: no state changes. `None` where the field has no level.
    #[allow(clippy::type_complexity)]
    #[allow(clippy::type_complexity)]
    pub fn strand_level_moment(&self, classes: &[usize], past: bool) -> Result<Option<(Vec<usize>, Vec<i32>, Vec<i64>, Vec<i64>, Vec<i64>, Vec<i64>)>> {
        let pass = self.strand_pass(classes, true, past)?;
        let Some(t) = pass.tower.as_ref() else { return Ok(None) };
        let (anchors, _) = t.strand_cut();
        let (read, moment, harmonics, tau, open) = t.level_moment();
        Ok(Some((anchors.to_vec(), read.to_vec(), moment.to_vec(), harmonics.to_vec(), tau.to_vec(), open.to_vec())))
    }

    /// [measurement; the lead, November 23, the level's receipt record §5; the formal thread's §19 item 4] **A strand's open places'
    /// moments, ring by ring, for a ruler on the host**: each open place's retarded cavity moment `[n][2M]` on `2^(−16)` (real parts then
    /// imaginary, as [`Constitution::strand_pass`] hands them to every tick), and each of the `M` modes' ring period (zero on a head that
    /// carries no moment). What each ring holds of the places before an open place, by the ring's period, is read from these outside the
    /// machine: the read that tells whether the skin's one fade a radian is where the word before is let go. A reading: the state is the
    /// same with it.
    pub fn strand_open_moments(&self, classes: &[usize]) -> Result<(Vec<i64>, Vec<usize>)> {
        let d = &self.declaration;
        let n = classes.len();
        let known = vec![false; n];
        let region = Region { acts: None, classes, unresolved: &known, faces: &[], locked: &[], echo: &[], domain: None, port: None, before: false, strand: false, past: false, second: false, targets: None, stretches: None };
        self.admit_region(&region)?;
        let paces = self.paces(&region)?;
        let (_, open_moment) = self.cavity_forward_sided(&region, &paces, false, false)?;
        let mut periods = vec![0usize; d.complex()];
        for h in (0..d.heads).filter(|&h| d.carries_moment(h) && !d.is_depth(h)) {
            for li in 0..d.modes {
                periods[h * d.modes + li] = self.rings[self.slot(h, li)].0;
            }
        }
        Ok((open_moment, periods))
    }

    /// [measurement; the lead, November 23, the level's receipt record §5] **A strand's level link by link, for a ruler on the host**:
    /// each epoch's restricted state before the level's ticks (`[j][D₁]` on the state's grain), its read after the last tick (`[j][D₁]`
    /// on `2^(−16)`), at each open place the row the prolongation added and the state it made (`[n][D₀]` each, lane charts on
    /// `2^(−16)`), as [`Constitution::strand_pass`] formed them, and the covector the reverse holds at that state (`[n][D₀]` on the
    /// covector's grain `2^(−24)`, the passage compared with itself), the level's locus. With [`Constitution::strand_reads`]'s reads after every tick, the share
    /// of a quantity present at each link is read outside the machine, and the first link where it slips is where a law enters. `None`
    /// on a field whose level does not hear a strand. A reading: the state is the same with it.
    #[allow(clippy::type_complexity)]
    pub fn strand_level_links(&self, classes: &[usize], past: bool) -> Result<Option<(Vec<i64>, Vec<i32>, Vec<i32>, Vec<i32>, Vec<i64>)>> {
        let Some(split) = self.scale.as_deref().map(|s| s.split) else { return Ok(None) };
        let pass = self.strand_pass(classes, true, past)?;
        // The covector each tick's reverse receives, in tick order: at tick `split − 1` it is the covector of the state the prolongation
        // made (the open places take no restriction's term), the level's locus.
        let mut g = vec![0i128; self.material_len()];
        let mut lambda: Vec<Vec<i64>> = Vec::new();
        self.strand_returned_with(classes, classes, &pass, &mut g, Some(&mut lambda))?;
        lambda.reverse();
        let Some(t) = pass.tower.as_ref() else { return Ok(None) };
        let (restricted, coarse) = t.level_links();
        let (dw, n) = (self.declaration.width, classes.len());
        let (Some(at), Some(before)) = (pass.ticks.get(split), split.checked_sub(1).and_then(|k| pass.ticks.get(k))) else {
            return refuse("a level whose split stands outside the ticks");
        };
        let (mut row_read, mut joined_read, mut scale) = (Vec::with_capacity(n * dw), Vec::with_capacity(n * dw), Vec::new());
        for t in n..2 * n {
            let (a, b) = (&at.before[t * dw..(t + 1) * dw], &before.after[t * dw..(t + 1) * dw]);
            let row: Vec<i64> = a.iter().zip(b).map(|(&a, &b)| fit64(i128::from(a) - i128::from(b))).collect::<Result<_>>()?;
            lane_chart(&row, self.declaration.lanes, &mut row_read, &mut scale)?;
            lane_chart(a, self.declaration.lanes, &mut joined_read, &mut scale)?;
        }
        let dwn = self.declaration.width;
        let at_locus = lambda.get(split - 1).ok_or(TowerError::Refused("a level whose split stands outside the ticks"))?[n * dwn..2 * n * dwn].to_vec();
        Ok(Some((restricted.to_vec(), coarse.to_vec(), row_read, joined_read, at_locus)))
    }

    /// [measurement; the lead, November 22, the second precision pass's G-R4] **Each lane's power in a strand's states, for a ruler on the
    /// host**: after every tick, for each of the `Declaration::lanes` blocks of a site's `D` coordinates, the sum over every site (known and
    /// open) of its coordinates' squares on the state's `2^(−16)`, and the count of coordinates (`[ticks][lanes]`), as
    /// [`Constitution::strand_pass`] formed them. A reading: the state is the same with it.
    pub fn strand_lane_squares(&self, classes: &[usize], past: bool) -> Result<Vec<Vec<(u128, u64)>>> {
        let pass = self.strand_pass(classes, true, past)?;
        let (dw, lanes) = (self.declaration.width, self.declaration.lanes);
        let lw = dw / lanes;
        Ok(pass
            .ticks
            .iter()
            .map(|cell| {
                let mut out = vec![(0u128, 0u64); lanes];
                for site in cell.after.chunks_exact(dw) {
                    for (j, lane) in site.chunks_exact(lw).enumerate() {
                        out[j].0 += lane.iter().map(|&v| (i128::from(v) * i128::from(v)) as u128).sum::<u128>();
                        out[j].1 += lw as u64;
                    }
                }
                out
            })
            .collect())
    }

    /// [measurement; the lead, November 18, the record of the two streams §17] **A strand's carry gates, for a ruler on the host**: each
    /// known site's gate `γ` on every carry circle at every tick (`[ticks][n][2C]`, real parts then imaginary, on `2^(−30)`), as
    /// [`Constitution::strand_pass`] formed them. Whether a circle's turn follows the site's symbol (a stride of its own a symbol,
    /// `navigator.content-stride-moment`) or stands the same at every site (a fixed advance) is read from these outside the machine.
    /// A reading: the state is the same with it.
    /// [measurement; the lead, November 22, the chirality pass's read] **Each site's circle moves by kind, for a ruler on the host**: for a
    /// passage read by two streams, at every tick and on every pumped circle, a site's move `Q ↦ γ Q + η conj(Q) + κ b` is a turn where
    /// `|p| < 4|q|/(4 + q²)` (`p`, `q` the pump's and the turn's charts in units of `2^16`), a shear at equality, a lock between that and
    /// `|p| = 1`, and a hand flip past it (`det = |γ|² − |η|² < 0`); its hand is the circle's scan direction (left where `(first + k)` is
    /// even) times the sign of `q`. Returns for each of the passage's `n` known sites the counts `[turn+, turn−, shear+, shear−, lock+,
    /// lock−, flip+, flip−]` over every tick and circle. Refused on a field whose circles are not pumped. A reading: the state is the same.
    pub fn strand_moves(&self, classes: &[usize], past: bool) -> Result<Vec<[u32; 8]>> {
        let d = &self.declaration;
        if !d.pump || d.carry == 0 {
            return refuse("a circle's moves read on a field whose circles are not pumped");
        }
        let pass = self.strand_pass(classes, true, past)?;
        let (c, n, first) = (d.carry, classes.len(), d.carry_first());
        let c2 = 2 * c;
        let one = 1i128 << FACE_BITS;
        let mut out = vec![[0u32; 8]; n];
        for cell in &pass.ticks {
            for t in 0..n {
                for k in 0..c {
                    let q = i128::from(cell.qh[t * c2 + k]);
                    let (pr, pi) = (i128::from(cell.ph[t * c2 + k]), i128::from(cell.ph[t * c2 + c + k]));
                    // |p| against 4|q| one² / (4 one² + q²), all on the charts' 2^-16 grain, as ⌊√|p|²⌋ (4 one² + q²) against 4 |q| one²
                    // (each under 2^120: |p| under 2^40 and q² under 2^80 by the charts' bounds).
                    let p2 = pr * pr + pi * pi;
                    let lhs = (p2.unsigned_abs()).isqrt() * (4 * one * one + q * q).unsigned_abs();
                    let rhs = 4 * q.unsigned_abs() * (one * one).unsigned_abs();
                    let kind = if lhs < rhs { 0 } else if lhs == rhs { 1 } else if p2 <= one * one { 2 } else { 3 };
                    let left = (first + k) % 2 == 0;
                    let hand = usize::from(!((q >= 0) == left));
                    out[t][2 * kind + hand] += 1;
                }
            }
        }
        Ok(out)
    }

    /// [measurement; the lead, November 22, the chirality pass's second read] **The circles' hands along their scans**, for a passage read by
    /// two streams, summed over its ticks: on each circle, walking its sites in its own scan's order (left to right where `(first + k)` is even,
    /// right to left otherwise) and taking each move's kind as [`Constitution::strand_moves`] does, `s = dir · sign q` on a turn (`dir = −1`
    /// for a circle scanned from the right) and `o` the parity of the flips before the move along the scan: `[pairs, s_agree, os_agree]` over
    /// consecutive turns of a circle (a flip between them counted in `o`); each circle's turns and those with `s > 0`; and at each site the
    /// left-scanned and the right-scanned circles' turns with `s > 0` and in all; with each circle's sum of `(q − q_b)²` over its sites and
    /// ticks and its count (the linear part's spread beside the bias). A reading: the state is the same.
    pub fn strand_chirality(&self, classes: &[usize], past: bool) -> Result<Chirality> {
        let d = &self.declaration;
        if !d.pump || d.carry == 0 {
            return refuse("a circle's hands read on a field whose circles are not pumped");
        }
        let pass = self.strand_pass(classes, true, past)?;
        let (c, n, first) = (d.carry, classes.len(), d.carry_first());
        let c2 = 2 * c;
        let one = 1i128 << FACE_BITS;
        let l = &self.layout;
        let mut out = Chirality { circle_turns: vec![0; c], circle_right: vec![0; c], circle_square: vec![0; c], circle_count: vec![0; c], ..Default::default() };
        for cell in &pass.ticks {
            let kind = |t: usize, k: usize| -> (usize, i128) {
                let q = i128::from(cell.qh[t * c2 + k]);
                let (pr, pi) = (i128::from(cell.ph[t * c2 + k]), i128::from(cell.ph[t * c2 + c + k]));
                let p2 = pr * pr + pi * pi;
                let lhs = p2.unsigned_abs().isqrt() * (4 * one * one + q * q).unsigned_abs();
                let rhs = 4 * q.unsigned_abs() * (one * one).unsigned_abs();
                (if lhs < rhs { 0 } else if lhs == rhs { 1 } else if p2 <= one * one { 2 } else { 3 }, q)
            };
            for k in 0..c {
                let left = (first + k) % 2 == 0;
                let dir: i64 = if left { 1 } else { -1 };
                let qb = i128::from(self.theta[l.carry_bias + k]);
                let (mut prev, mut flips): (Option<(i64, i64)>, i64) = (None, 0);
                for step in 0..n {
                    let t = if left { step } else { n - 1 - step };
                    let (kd, q) = kind(t, k);
                    out.circle_square[k] += ((q - qb) * (q - qb)).unsigned_abs();
                    out.circle_count[k] += 1;
                    match kd {
                        0 => {
                            let s = dir * if q >= 0 { 1 } else { -1 };
                            let o = if flips % 2 == 0 { 1 } else { -1 };
                            if let Some((ps, po)) = prev {
                                out.pairs += 1;
                                out.s_agree += u64::from(ps == s);
                                out.os_agree += u64::from(po * ps == o * s);
                            }
                            prev = Some((s, o));
                            out.circle_turns[k] += 1;
                            out.circle_right[k] += u64::from(s > 0);
                            if left { out.left_turns += 1; out.left_right += u64::from(s > 0) } else { out.right_turns += 1; out.right_right += u64::from(s > 0) }
                        }
                        3 => flips += 1,
                        _ => {}
                    }
                }
            }
        }
        Ok(out)
    }

    pub fn strand_gates(&self, classes: &[usize], past: bool) -> Result<Vec<Vec<i64>>> {
        let pass = self.strand_pass(classes, true, past)?;
        let (c2, n) = (2 * self.declaration.carry, classes.len());
        Ok(pass.ticks.iter().map(|cell| cell.gam[..n * c2].to_vec()).collect())
    }

    /// [measurement; the lead, November 21, the reach] **A strand's codes, for a ruler on the host**: each open place's code of the symbol
    /// standing there, `−log₂ p̂(u_p)` on `2^(−20)` bits ([`face_code`]), the place every place before it known, read by two streams as
    /// [`Constitution::strand_pass`] reads it. A reading: the state is the same with it.
    pub fn strand_codes(&self, classes: &[usize], past: bool) -> Result<Vec<i64>> {
        let pass = self.strand_pass(classes, false, past)?;
        Ok(pass.faces.iter().zip(classes).map(|(f, &u)| face_code(f.masses[u], f.total)).collect())
    }

    /// [measurement; the lead, November 27, the formal thread's G-Z34] **A strand's faces whole, for a ruler on the host**: every
    /// place's face as [`Constitution::strand_codes`] reads it, every class's mass beside its total, so a ruler outside the machine can
    /// renormalize a place's face over a part of the alphabet or set it as an offset beside another face. A reading: the state is the
    /// same with it.
    pub fn strand_faces_read(&self, classes: &[usize], past: bool) -> Result<Vec<TowerFace>> {
        Ok(self.strand_pass(classes, false, past)?.faces)
    }

    /// [measurement; the lead, November 27, the formal thread's G-Z46] **A strand's carry gates, for a ruler on the host**: each known
    /// site's gate `γ` on every carry circle at the last tick (`[n][2C]`, real parts then imaginary, on `2^(−30)`), as
    /// [`Constitution::strand_pass`] formed it from the site's own pair chart, so a ruler outside the machine can compose a unit's turns
    /// on her own circles. A reading: the state is the same with it.
    pub fn strand_carry_gates(&self, classes: &[usize], past: bool) -> Result<Vec<i64>> {
        let pass = self.strand_pass(classes, false, past)?;
        let (c2, n) = (2 * self.declaration.carry, classes.len());
        Ok(pass.gates.get(..n * c2).map(<[i64]>::to_vec).unwrap_or_default())
    }

    /// [measurement; the lead, November 21] **A strand's open rows, for a ruler on the host**: at every tick and head, each open place's
    /// row as [`Constitution::strand_pass`] formed it, each source's place and its share of the row on `2^(−63)` (`[ticks][heads][n]`,
    /// the open place at place `p` in slot `p`). Where a far operand's weight goes at the place that needs it (the record of November 21
    /// on the reach) is read from these outside the machine. A reading: the state is the same with it.
    #[allow(clippy::type_complexity)]
    pub fn strand_open_rows(&self, classes: &[usize], past: bool) -> Result<Vec<Vec<Vec<Vec<(u32, u64)>>>>> {
        let pass = self.strand_pass(classes, true, past)?;
        let (heads, n) = (self.declaration.heads, classes.len());
        Ok(pass
            .ticks
            .iter()
            .map(|cell| (0..heads).map(|h| (0..n).map(|p| cell.rows.get(h * 2 * n + n + p).map_or_else(Vec::new, |row| row.iter().map(|s| (s.j, s.p)).collect())).collect()).collect())
            .collect())
    }

    /// [measurement; the lead, November 19, the frontier record §23] **A strand's carried products, for a ruler on the host**: each known
    /// site's scan value before it on every carry circle at the last tick, `Q(t − 1)` (`[n][2C]`, real parts then imaginary, on
    /// `2^(−16)`), as [`Constitution::strand_pass`] formed it: the unit's move the places before the site compose on each circle
    /// (`navigator.unit-composite-move`). Whether contexts that continue alike stand at one residue of that phase, the premise of rows at
    /// the residue the circles compose, is read from these outside the machine. A reading: the state is the same with it.
    pub fn strand_carries(&self, classes: &[usize], past: bool) -> Result<Vec<i64>> {
        let pass = self.strand_pass(classes, true, past)?;
        let (c2, n) = (2 * self.declaration.carry, classes.len());
        Ok(pass.ticks.last().map(|cell| cell.qm[..n * c2].to_vec()).unwrap_or_default())
    }

    /// [definition; the lead, November 18, the frontier record §6] **The strand's two streams read by one tick**: the known stream's
    /// sites and its open places are one batch of sites, the open places after the known ones, each at the place of the known site of
    /// its index ([`Sided::Strand`], [`ClassLists::twins_from`]). A site's near field, its falloff, its skin on a plain pace, its
    /// strand mate and the circle it reads are taken by its place; an open place is heard by no one and drives no circle. The same law
    /// as [`Constitution::strand_faces`], whose second tick it replaces: the faces are the same bits
    /// (`the_strands_two_streams_in_one_tick_are_the_second_ticks_bits`), so one tick and one return serve both streams, on the host and
    /// on the card. `keep` holds each tick's cell for the return.
    pub(crate) fn strand_pass(&self, classes: &[usize], keep: bool, past: bool) -> Result<StrandForward> {
        self.strand_pass_with(classes, keep, past, false)
    }

    /// [`Constitution::strand_pass`], with `second` each site's and each open place's row of the second place before
    /// ([`Region::second`]).
    pub(crate) fn strand_pass_with(&self, classes: &[usize], keep: bool, past: bool, second: bool) -> Result<StrandForward> {
        self.strand_pass_joined(classes, keep, past, second, &[])
    }

    /// [`Constitution::strand_pass_with`] on a passage read as its consecutive stretches ([`crate::field::Region::stretches`]): each
    /// stretch's first place a cut at [`JOINED_MASK`] for the open places of its stretch. Refused where the starts are not ascending
    /// places after the first, or where a ruler's cut is set beside them.
    pub(crate) fn strand_pass_joined(&self, classes: &[usize], keep: bool, past: bool, second: bool, stretches: &[usize]) -> Result<StrandForward> {
        self.strand_pass_acted(classes, keep, past, second, stretches, &[])
    }

    /// [`Constitution::strand_pass_joined`] with her acts' spans ([`crate::field::Region::acts`], ascending), from which the fovea's prior
    /// lays its centres.
    pub(crate) fn strand_pass_acted(&self, classes: &[usize], keep: bool, past: bool, second: bool, stretches: &[usize], acts: &[(usize, usize, usize)]) -> Result<StrandForward> {
        if acts.iter().any(|&(q, a, b)| q > a || a >= b || b > classes.len()) || acts.windows(2).any(|w| w[0].2 > w[1].0) {
            return refuse("her acts' questions and spans not ascending and disjoint spans of the passage");
        }
        if !stretches.is_empty() && (self.ruler_cut.is_some() || stretches[0] == 0 || stretches.windows(2).any(|w| w[0] >= w[1]) || stretches.last().is_some_and(|&s| s >= classes.len())) {
            return refuse("a passage's stretches that are not ascending places after its first, or beside a ruler's cut");
        }
        let d = &self.declaration;
        // [definition; the lead, November 22] A crossing triad's three legs stand at the site (`Declaration::crossing`, [`triad_products`]):
        // each product is one site's, of the known stream's sites and the open places alike, so the two streams read it as every tick does.
        if (d.triads > 0 && !d.crossing) || d.junction || d.depth > 0 || d.closed > 0 || d.lane_leak {
            return refuse("a passage read by two streams on a field with triads, a junction, depth rings, a closed face or a lane leak");
        }
        let n = classes.len();
        let known = vec![false; n];
        let region = Region { acts: None, classes, unresolved: &known, faces: &[], locked: &[], echo: &[], domain: None, port: None, before: false, strand: false, past: false, second: false, targets: None, stretches: None };
        self.admit_region(&region)?;
        let (dw, m2) = (d.width, 2 * d.complex());
        let reaches = self.reaches();
        // The known stream's clocks, moments and opening: what stands before each site, its own row in its opening.
        let paces = self.paces(&region)?;
        let mut known_moment = self.moments_sided(&region, &paces, false)?;
        let known_twin = if d.twin { self.moments_with(&region, &paces, false, true)? } else { Vec::new() };
        let mut x = self.open_sided(&region, &known_moment, Some(known_twin.as_slice()).filter(|t| !t.is_empty()), None, false, second)?;
        // The open places: the retarded opening on the clock each holds before its symbol arrives (its stride bare).
        let bare: Vec<(Vec<i64>, Vec<i64>)> = (0..d.heads).map(|h| Self::cavity_clocks(&paces, h, n)).collect();
        let (mut open_x, mut open_moment) = self.cavity_forward_sided(&region, &paces, false, second)?;
        // [measurement] A ruler's cut ([`Constitution::ruler_cut`]): where the mask does not let the moments across, every place from the
        // cut on takes the moments and the opening of the region that begins there, on that region's own clocks (a moment and an opening
        // read differences of the clock alone, so they stand in the passage's frames as they are).
        if let Some((c, mask)) = self.ruler_cut {
            if c < 1 || c + 2 > n {
                return refuse("a ruler's cut that leaves fewer than two places past it, or none before it");
            }
            if keep {
                return refuse("a ruler's cut read for a return (it is a forward's reading alone)");
            }
            if mask & CUT_MOMENTS == 0 {
                let rest = Region { acts: None, classes: &classes[c..], unresolved: &known[c..], faces: &[], locked: &[], echo: &[], domain: None, port: None, before: false, strand: false, past: false, second: false, targets: None, stretches: None };
                let rest_paces = self.paces(&rest)?;
                let rest_moment = self.moments_sided(&rest, &rest_paces, false)?;
                let rest_twin = if d.twin { self.moments_with(&rest, &rest_paces, false, true)? } else { Vec::new() };
                let rest_x = self.open_sided(&rest, &rest_moment, Some(rest_twin.as_slice()).filter(|t| !t.is_empty()), None, false, second)?;
                let (rest_open_x, rest_open_moment) = self.cavity_forward_sided(&rest, &rest_paces, false, second)?;
                known_moment[c * m2..].copy_from_slice(&rest_moment);
                x[c * dw..].copy_from_slice(&rest_x);
                open_x[c * dw..].copy_from_slice(&rest_open_x);
                open_moment[c * m2..].copy_from_slice(&rest_open_moment);
            }
        }
        x.extend_from_slice(&open_x);
        let mut out_written: Option<crate::field::ring::Written> = None;
        // [the Opus thread's order of December 4 (the write-back, arm A)] Where the ring writes into the medium
        // ([`crate::field::ring::RingRows::scan_written`]), its sources go into the openings of the known and the open sites before the
        // ticks, as the card adds them (its return is the card's; this host pass reads, and a host return takes none).
        if let Some(rg) = self.ring.as_ref().filter(|r| r.writes()) {
            let x0: Vec<Vec<i64>> = (0..n).map(|t| x[(n + t) * dw..(n + t + 1) * dw].to_vec()).collect();
            let w = rg.scan_written(&self.exponential, &rg.read(&self.exponential), classes, &x0, d.lanes)?;
            for t in 0..n {
                for (site, src) in [(t, &w.known[t]), (n + t, &w.open[t])] {
                    if let Some(v) = src {
                        x[site * dw..(site + 1) * dw].iter_mut().zip(v).for_each(|(a, b)| *a += b);
                    }
                }
            }
            if keep {
                out_written = Some(w);
            }
        }
        let untended = self.ruler_cut.filter(|&(_, mask)| mask & CUT_UNTENDED != 0).map(|_| x.clone());
        let one = 1i128 << PACE_BITS;
        // The joined clocks: the known sites' own, then the open places'.
        let joined = |clocks: &[(Vec<i64>, Vec<i64>)], strides: &[Vec<i64>]| -> Paces {
            let mut out = paces.clone();
            for h in 0..d.heads {
                if let Some(p) = paces.row.get(h).copied().flatten() {
                    out.tau[p].extend_from_slice(&clocks[h].0);
                    out.sigma[p].extend_from_slice(&clocks[h].1);
                    out.kappa[p].extend_from_slice(&strides[h]);
                }
            }
            out
        };
        let bare_strides: Vec<Vec<i64>> = (0..d.heads).map(|_| vec![one as i64; n]).collect();
        let clocks = bare.clone();
        let tick_paces = joined(&bare, &bare_strides);
        let moment: Vec<i64> = known_moment.iter().chain(&open_moment).copied().collect();
        let definite: Vec<bool> = (0..2 * n).map(|t| t < n).collect();
        let mut out = StrandForward { known: n, second, ring_written: out_written, ..Default::default() };
        // [the lead, November 18, the record of the two streams §11] The level, where the tower carries its one-sided block: each place
        // takes the epoch before its own at the split, the news the retarded opening's.
        let level = self.scale.as_deref().filter(|s| s.before_offsets(dw).is_some());
        let news = match level {
            Some(_) => Some(self.strand_news(classes, &open_x)?),
            None => None,
        };
        // [measurement] Under a ruler's `CUT_UNTENDED` the sites before the cut, and the open places there, stand at their opening where
        // the level reads them and at every tick.
        let hold = |x: &mut Vec<i64>| {
            if let (Some((c, _)), Some(opening)) = (self.ruler_cut, untended.as_ref()) {
                x[..c * dw].copy_from_slice(&opening[..c * dw]);
                x[n * dw..(n + c) * dw].copy_from_slice(&opening[n * dw..(n + c) * dw]);
            }
        };
        for k in 0..d.ticks {
            hold(&mut x);
            if let (Some(s), Some((known_news, open_news, expect))) = (level.filter(|s| s.split == k), news.as_ref()) {
                match self.ruler_cut.filter(|&(_, mask)| mask & CUT_LEVEL == 0) {
                    None => out.tower = Some(self.scale_forward_before(s, &mut x, n, known_news, open_news, past, keep, classes, expect.as_deref())?),
                    // [measurement] Past a ruler's cut the level is the one the region that begins there hears: its epochs anchored from the
                    // cut, none of them handed an epoch that ended before it. The places before the cut hear theirs as they did (an epoch
                    // is handed only to places past its end).
                    Some((c, _)) => {
                        for (lo, hi) in [(0, c), (c, n)] {
                            let mut part: Vec<i64> = x[lo * dw..hi * dw].iter().chain(&x[(n + lo) * dw..(n + hi) * dw]).copied().collect();
                            self.scale_forward_before(s, &mut part, hi - lo, &known_news[lo..hi], &open_news[lo..hi], past, false, &classes[lo..hi], expect.as_deref().map(|e| &e[lo..hi]))?;
                            let len = (hi - lo) * dw;
                            x[lo * dw..hi * dw].copy_from_slice(&part[..len]);
                            x[(n + lo) * dw..(n + hi) * dw].copy_from_slice(&part[len..]);
                        }
                    }
                }
            }
            hold(&mut x);
            let mut cell = TickCell::default();
            if keep {
                cell.before = x.clone();
            }
            if self.chart.is_some() {
                cell.facet_classes = (0..x.len() / dw).map(|t| (t < n).then(|| classes[t])).collect();
            }
            self.tick(&mut x, &definite, &definite, &tick_paces, &moment, &reaches, None, &mut cell, Sided::Strand { known: n, past, stretches })?;
            // [the run-time thread and the lead, November 30] The heard rows, at the tick and head the field holds them from.
            if let Some(hr) = self.heard.as_ref().filter(|hr| hr.tick == k) {
                match hr.join {
                    crate::field::heard::HeardJoin::Rows => out.heard = self.heard_rows(&cell, classes, hr.head)?,
                    crate::field::heard::HeardJoin::Shares => out.shares = Self::heard_shares_at(&cell, classes, hr.head)?,
                    // the fovea's shares join after her first face, below
                    crate::field::heard::HeardJoin::Fovea => {}
                }
            }
            // [the lead, November 30] Every woven string read at its own tick, dense over the alphabet on `2^(−24)`.
            if let Some(hr) = self.heard.as_ref().filter(|hr| !hr.weave.is_empty()) {
                let strings = hr.strings();
                if out.strings.is_empty() {
                    out.strings = vec![Vec::new(); strings.len()];
                }
                for (si, &(t, h)) in strings.iter().enumerate() {
                    if t == k {
                        out.strings[si] = Self::heard_shares_at(&cell, classes, h)?
                            .into_iter()
                            .map(|sh| if sh.is_empty() { Vec::new() } else {
                                let mut dense = vec![0i128; d.alphabet];
                                for (u, p) in sh {
                                    if let Some(slot) = dense.get_mut(u) {
                                        *slot = release(p as i128, SHARE_BITS - COVECTOR_BITS);
                                    }
                                }
                                dense
                            })
                            .collect();
                    }
                }
            }
            // [measurement] A ruler's rounding of every state after the tick, where set ([`Constitution::ruler_state_grain`]).
            if let Some(g) = self.ruler_state_grain.filter(|&g| g < STATE_BITS) {
                let k = STATE_BITS - g;
                for v in x.iter_mut() {
                    *v = fit64(release(i128::from(*v), k) << k)?;
                }
            }
            // [measurement] A ruler's rounding of one lane of every state after the tick, where set ([`Constitution::ruler_lane_grain`]).
            if let Some((j, h, relative)) = self.ruler_lane_grain.filter(|&(j, _, _)| j < d.lanes) {
                let lw = dw / d.lanes;
                for site in x.chunks_exact_mut(dw) {
                    let lane = &mut site[j * lw..(j + 1) * lw];
                    let k = if relative {
                        let rms = (lane.iter().map(|&v| (i128::from(v) * i128::from(v)) as u128).sum::<u128>() / lw as u128).isqrt();
                        if rms == 0 { 0 } else { rms.ilog2().saturating_sub(h) }
                    } else {
                        h
                    };
                    if k > 0 {
                        for v in lane.iter_mut() {
                            *v = fit64(release(i128::from(*v), k) << k)?;
                        }
                    }
                }
            }
            if keep {
                cell.after = x.clone();
                out.paces.push(tick_paces.clone());
                out.moments.push(moment.clone());
                out.clocks.push(clocks.clone());
            }
            // [the lead, November 30, #1314] The bank's charges at each open place at the last tick, for the chart.
            if let Some(c) = self.chart.as_ref().filter(|_| k + 1 == d.ticks) {
                let circles = d.carry;
                let (c2, first) = (2 * circles, circles - c.circles);
                if cell.qm.len() < 2 * n * c2 {
                    return refuse("a chart read on a pass whose circles kept no charge");
                }
                out.chart = (0..n).map(|t| {
                    let at = (n + t) * c2;
                    let mut q: Vec<i64> = (first..circles).map(|kk| cell.qm[at + kk]).chain((first..circles).map(|kk| cell.qm[at + circles + kk])).collect();
                    // [the lead, December 1] the balance: each charge beside its own one period back (zero before the region), their difference
                    if c.balanced() {
                        let back = |kk: usize, part: usize| -> i64 {
                            let p = c.periods[kk - first] as usize;
                            if t >= p { cell.qm[(n + t - p) * c2 + part * circles + kk] } else { 0 }
                        };
                        let now: Vec<i64> = q.clone();
                        q.extend((first..circles).map(|kk| now[kk - first] - back(kk, 0)));
                        q.extend((first..circles).map(|kk| now[c.circles + kk - first] - back(kk, 1)));
                    }
                    q
                }).collect();
            }
            if keep {
                out.ticks.push(cell);
            } else {
                out.gates = std::mem::take(&mut cell.gam);
            }
        }
        // [the lead, November 30] The woven joint at each open place where the block's own string met a source: the strings' product
        // ([`crate::field::heard::woven_joint`]) taken as the second face's shares, on `2^(−63)` as the shares of one string are.
        if let Some(hr) = self.heard.as_ref().filter(|hr| !hr.weave.is_empty()) {
            let grips = hr.grips(dw).to_vec();
            let exponential = |l: &[i64]| -> (Vec<u128>, u128) {
                let f = self.tempered(l, 1);
                (f.masses, f.total)
            };
            for t in 0..n {
                if out.strings.first().and_then(|s| s.get(t)).is_none_or(Vec::is_empty) {
                    out.shares[t] = Vec::new();
                    continue;
                }
                let at: Vec<Vec<i128>> = out.strings.iter().map(|s| s.get(t).filter(|v| !v.is_empty()).cloned().unwrap_or_else(|| vec![0; d.alphabet])).collect();
                let (joint, _) = crate::field::heard::woven_joint(&at, &grips, &exponential);
                out.shares[t] = joint.iter().enumerate().map(|(u, &v)| (u, (v as u128) << (SHARE_BITS - COVECTOR_BITS))).collect();
            }
        }
        out.faces = x[n * dw..].chunks_exact(dw).enumerate().map(|(t, yt)| self.readout_face_heard(yt, &reaches, out.heard_at(t, dw), out.chart_at(t), None)).collect::<Result<_>>()?;
        // [the lead, December 1] The fovea ([`crate::field::fovea`]): its shares at each open place from the places' classes and the code
        // the face before it gave each symbol, then each face again with its term.
        // [the formal thread, December 3] The walkers ([`crate::field::walkers`]): one scan of the region over her face before the reader's
        // terms, in place of the fovea's hypotheses and switch. It hands the join each open place's shares (the readers' mass by symbol
        // over their whole) and their mass `ρ`; her face votes among them ([`Constitution::voted_terms`]), and the fovea's map reads the
        // same shares, so each face is formed again with both.
        if let (Some(f), Some(w)) = (self.fovea.as_ref(), self.walkers.as_ref()) {
            out.fovea_codes = (0..n).map(|t| if t == 0 { 0 } else { out.faces[t].code(classes[t]) }).collect();
            let reads: Vec<Vec<i32>> = (0..n)
                .map(|t| -> Result<Vec<i32>> {
                    let (mut r, mut sc) = (Vec::with_capacity(dw), Vec::new());
                    lane_chart(&x[(n + t) * dw..(n + t + 1) * dw], d.lanes, &mut r, &mut sc)?;
                    Ok(r)
                })
                .collect::<Result<_>>()?;
            // the operand's second half: the question's read as the fovea's kinds' key takes it (its head's mean where the key reads the
            // head), zeros outside every act or where the kinds read no question
            if f.asked {
                out.fovea_question = (0..n).map(|t| crate::field::question_at(acts, t).map(|(q, a)| crate::field::fovea::FoveaRows::question_mean(&reads, q, a, dw)).unwrap_or_default()).collect();
                if f.head {
                    let codes = out.fovea_codes.clone();
                    out.fovea_head = (0..n).map(|t| crate::field::question_at(acts, t).map(|(q, a)| crate::field::fovea::FoveaRows::question_mean(&reads, q, crate::field::fovea::FoveaRows::head_end(&codes, q, a), dw)).unwrap_or_default()).collect();
                }
            }
            let operands: Vec<Vec<i32>> = (0..n)
                .map(|t| {
                    let mut o = reads[t].clone();
                    match out.kinds_question(f, t) {
                        Some(q) => o.extend_from_slice(q),
                        None => o.resize(2 * dw, 0),
                    }
                    o
                })
                .collect();
            let marks = crate::field::walkers::Landmarks::of(classes, w.mark, w.ground);
            let bare = out.faces.clone();
            let scan = w.scan(&self.exponential, &marks, acts, &operands, &|t, c| walk_share(&bare[t], c), 0, keep);
            out.fovea = scan.offers.iter().map(|o| o.shares.clone()).collect();
            out.fovea_rho = scan.offers.iter().map(|o| o.rho).collect();
            out.fovea_own_code = scan.own.clone();
            out.shares = scan.offers.iter().map(|o| o.shares.iter().filter(|&&(c, _)| c < d.alphabet).map(|&(c, sh)| (c, (sh.max(0) as u128) << (SHARE_BITS - FACE_BITS))).collect()).collect();
            if keep {
                out.walk = Some(WalkForward { marks, acts: acts.to_vec(), operands, bare, scan });
            }
            out.faces = x[n * dw..].chunks_exact(dw).enumerate().map(|(t, yt)| self.readout_face_heard(yt, &reaches, out.heard_at(t, dw), out.chart_at(t), out.fovea_at(t))).collect::<Result<_>>()?;
        }
        if self.fovea.is_some() && self.walkers.is_none() {
            // (the face's own code, `TowerFace::code`, the card's `level_face_code`: the same integers)
            let codes: Vec<i64> = (0..n).map(|t| if t == 0 { 0 } else { out.faces[t].code(classes[t]) }).collect();
            out.fovea_codes = codes.clone();
            let preview = self.fovea.as_ref().filter(|f| f.previews()).map(|f| f.alphabet);
            // [the lead, December 2] each place's act, the last that began at or before it, for the prior's centres
            let (mirror, prior) = self.fovea.as_ref().map_or((false, &[][..]), |f| (f.mirror, &f.prior[..]));
            // [the lead, December 2] where her state weighs the hypotheses, each kind's log-weight from her read at the place
            // [the lead, December 2] and where the kinds read the question, the mean of her reads over the question of the act each place
            // stands in ([`crate::field::fovea::FoveaRows::asked`])
            // [the formal thread's S1] the switch's term from her read at each place inside an act, where the switch is read at each place
            let mut switch_reads: Vec<i64> = vec![0; n];
            let terms: Vec<Vec<i64>> = match self.fovea.as_ref().filter(|f| !f.weigh.is_empty()) {
                Some(f) => {
                    let reads: Vec<Vec<i32>> = (0..n)
                        .map(|t| -> Result<Vec<i32>> {
                            let (mut r, mut sc) = (Vec::with_capacity(dw), Vec::new());
                            lane_chart(&x[(n + t) * dw..(n + t + 1) * dw], d.lanes, &mut r, &mut sc)?;
                            Ok(r)
                        })
                        .collect::<Result<_>>()?;
                    if f.asked || !f.switch.is_empty() {
                        out.fovea_question = (0..n).map(|t| crate::field::question_at(acts, t).map(|(q, a)| crate::field::fovea::FoveaRows::question_mean(&reads, q, a, dw)).unwrap_or_default()).collect();
                    }
                    // [the lead, December 2, the formal thread's G28] and where the kinds read the question's head, its mean read, the head
                    // ending where her news rises from the template to the operand (her face's codes before the fovea, which the
                    // hypotheses read)
                    if f.head && f.asked {
                        out.fovea_head = (0..n)
                            .map(|t| {
                                crate::field::question_at(acts, t)
                                    .map(|(q, a)| {
                                        // [the formal thread's G51] the head's strand face, its end the tail law's where an earlier act maps
                                        if f.head_face {
                                            let k = acts.iter().position(|&(_, aa, b)| aa <= t && t < b);
                                            // [the formal thread's G56] the span's one head edge: the tail law's, else a held offset's, else the change point
                                            let s0 = k.and_then(|k| crate::field::fovea::FoveaRows::span_by_earlier_act(classes, acts, k)).map_or_else(|| self.ruler_edges.map_or_else(|| crate::field::fovea::FoveaRows::head_end(&codes, q, a), |(h, _)| (q + h).min(a)), |(e, _)| e);
                                            self.head_face(classes, q, s0)
                                        } else {
                                            crate::field::fovea::FoveaRows::question_mean(&reads, q, crate::field::fovea::FoveaRows::head_end(&codes, q, a), dw)
                                        }
                                    })
                                    .unwrap_or_default()
                            })
                            .collect();
                    }
                    // [the lead, December 2] the switch's ρ at each place from the question it stands in ([the formal thread's G55] or from the
                    // head's strand face, `headswitch`)
                    if f.placed {
                        switch_reads = (0..n).map(|t| if crate::field::question_at(acts, t).is_some() { f.switch_read(&reads[t]) } else { 0 }).collect();
                    }
                    if !f.switch.is_empty() {
                        let sw_q = |t: usize| if f.switch_head { out.fovea_head.get(t) } else { out.fovea_question.get(t) };
                        out.fovea_rho = (0..n).map(|t| self.switch_rho(f.switch_logit(sw_q(t).filter(|v| !v.is_empty()).map(Vec::as_slice)) + switch_reads[t])).collect();
                    }
                    let kinds_q = |t: usize| if f.head { out.fovea_head.get(t) } else { out.fovea_question.get(t) };
                    (0..n).map(|t| f.kind_terms(&reads[t], kinds_q(t).filter(|v| !v.is_empty()).map(Vec::as_slice))).collect()
                }
                None => vec![Vec::new(); n],
            };
            let own = self.fovea.as_ref().filter(|f| f.own || f.own_centres).map(|_| d.alphabet);
            // [the lead, December 2, the formal thread's G31 to G33] where the act's edges stand, each act place's span: the question's first
            // place, her act's, the head's end and the operand's end, read from her face's codes before the fovea
            let edged = self.fovea.as_ref().is_some_and(|f| f.edged);
            let span = |t: usize| -> Option<(usize, usize, usize, usize)> {
                if !edged {
                    return None;
                }
                // the operand read off an earlier act of the region where one maps whole (the formal thread's tail law), else the news change
                // points
                let k = acts.iter().position(|&(_, a, b)| a <= t && t < b)?;
                let (q, a, _) = acts[k];
                let (end, tail) = crate::field::fovea::FoveaRows::span_by_earlier_act(classes, acts, k).unwrap_or_else(|| match self.ruler_edges {
                    // [the formal thread's G46] a ruler's held offsets
                    Some((h, l)) => ((q + h).min(a), a.saturating_sub(l).max(q + h).min(a)),
                    None => (crate::field::fovea::FoveaRows::head_end(&codes, q, a), crate::field::fovea::FoveaRows::tail_start(&codes, q, a)),
                });
                Some((q, a, end, tail))
            };
            let reads: Vec<crate::field::fovea::FoveaRead> = (0..n).map(|t| crate::field::fovea::FoveaRows::hypotheses_spanned(&self.exponential, classes, &codes, t, preview, mirror, crate::field::act_at(acts, t), prior, &terms[t], own, span(t), self.fovea.as_ref().is_some_and(|f| f.head_edge), self.fovea.as_ref().and_then(|f| f.opening), self.fovea.as_ref().filter(|f| f.units).and_then(|f| f.opening), self.fovea.as_ref().is_some_and(|f| f.keyed), self.fovea.as_ref().filter(|f| f.slipped).and_then(|f| f.ground), self.fovea.as_ref().filter(|f| f.figured).and_then(|f| f.ground))).collect();
            out.fovea_top = reads.iter().map(|r| r.top).collect();
            out.fovea_prior = reads.iter().map(|r| r.priors.clone()).collect();
            out.fovea_kinds = reads.iter().map(|r| r.kinds.clone()).collect();
            out.fovea_top_kind = reads.iter().map(|r| r.top_kind).collect();
            out.fovea_own = reads.iter().map(|r| r.own.clone()).collect();
            out.fovea_own_code = reads.iter().map(|r| r.own_code).collect();
            out.fovea_figs = reads.iter().map(|r| r.figs.clone()).collect();
            out.fovea = reads.into_iter().map(|r| r.shares).collect();
            // [the lead, December 1] Under the fovea's budget ([`crate::field::heard::HeardJoin::Fovea`]) its shares are the second face's,
            // on `2^(−63)` as a heard row's are.
            if self.heard.as_ref().is_some_and(|hr| hr.join == crate::field::heard::HeardJoin::Fovea) {
                out.shares = out
                    .fovea
                    .iter()
                    .map(|f| {
                        let mut s: Vec<(usize, u128)> = f.iter().filter(|&&(c, _)| c < d.alphabet).map(|&(c, s)| (c, (s.max(0) as u128) << (SHARE_BITS - FACE_BITS))).collect();
                        s.sort_unstable_by_key(|&(c, _)| c);
                        s
                    })
                    .collect();
            }
            // [the lead, December 2, the formal thread's G18] The running switch ([`crate::field::fovea::FoveaRows::running`]): each written
            // place of an act carries its evidence for the fovea, from her own face there and the fovea's shares, and a place's switch
            // reads the key with the act's evidence before it, summed from the act's first place and released once.
            if let Some(f) = self.fovea.as_ref().filter(|f| f.running && !f.switch.is_empty() && self.switches()) {
                let ev: Vec<i64> = (0..n)
                    .map(|t| -> Result<i64> {
                        if crate::field::question_at(acts, t).is_none() || out.shares.get(t).is_none_or(Vec::is_empty) {
                            return Ok(0);
                        }
                        let read = self.face_of_heard(&x[(n + t) * dw..(n + t + 1) * dw], &reaches, out.heard_at(t, dw), out.chart_at(t), out.fovea_at(t))?;
                        Ok(self.switch_evidence(read.own.as_ref().unwrap_or(&read.face), &out.shares[t], classes[t]))
                    })
                    .collect::<Result<_>>()?;
                out.fovea_rho = (0..n)
                    .map(|t| {
                        let sw_q = if f.switch_head { out.fovea_head.get(t) } else { out.fovea_question.get(t) };
                        let key = f.switch_logit(sw_q.filter(|v| !v.is_empty()).map(Vec::as_slice)) + switch_reads[t];
                        // [the formal thread's S1] the sum heard through its gain where the switch is read at each place
                        let run = crate::field::question_at(acts, t).map_or(0, |(_, a)| {
                            let sum: i128 = ev[a..t].iter().map(|&e| i128::from(e)).sum();
                            if f.placed { release(i128::from(f.run_gain()) * sum, READ_BITS - FACE_BITS + FACE_BITS) as i64 } else { release(sum, READ_BITS - FACE_BITS) as i64 }
                        });
                        self.switch_rho(key + run)
                    })
                    .collect();
            }
            out.faces = x[n * dw..].chunks_exact(dw).enumerate().map(|(t, yt)| self.readout_face_heard(yt, &reaches, out.heard_at(t, dw), out.chart_at(t), out.fovea_at(t))).collect::<Result<_>>()?;
        }
        // [the Opus lead's order of December 3 (R1)] The ring over every place of the region ([`crate::field::ring`]): her face at each
        // compared place (every place past the first), as the passes above leave it, joined by the ring's prediction.
        if let Some(rg) = self.ring.as_ref().filter(|r| !r.writes()) {
            let reads: Vec<Vec<i32>> = (0..n)
                .map(|t| -> Result<Vec<i32>> {
                    let (mut r, mut sc) = (Vec::with_capacity(dw), Vec::new());
                    lane_chart(&x[(n + t) * dw..(n + t + 1) * dw], d.lanes, &mut r, &mut sc)?;
                    Ok(r)
                })
                .collect::<Result<_>>()?;
            let her: Vec<Option<TowerFace>> = (0..n).map(|t| (t > 0).then(|| out.faces[t].clone())).collect();
            let scan = rg.scan(&self.exponential, classes, &reads, &her)?;
            for cp in &scan.compared {
                out.faces[cp.t] = cp.joined.clone();
            }
            if keep {
                out.ring = Some(RingForward { reads, scan });
            }
        }
        if keep {
            out.last = x;
        }
        let _ = m2;
        Ok(out)
    }

    /// [definition; the run-time thread and the lead, November 30] **A row's shares by symbol**: `π[u] = Σ_(j ∈ S, u_j = u) p_j` on
    /// `SHARE_BITS`, the symbols ascending, `S` the row's met sources and `u_j` the symbol at site `j`. The heard rows and their returns
    /// read a row through these alone, so a realization that sums a row's weight by symbol (one figure a pair) and one that sums by site
    /// give the same integers.
    pub(crate) fn heard_shares(row: &[Source], classes: &[usize]) -> Result<Vec<(usize, u128)>> {
        let mut by: std::collections::BTreeMap<usize, u128> = std::collections::BTreeMap::new();
        for s in row {
            let Some(&u) = classes.get(s.j as usize) else { return refuse("a heard row whose source is not a known site") };
            *by.entry(u).or_insert(0) += u128::from(s.p);
        }
        Ok(by.into_iter().collect())
    }

    /// [definition; the run-time thread and the lead, November 30] **A row's sources' encodings at their shares** ([`crate::field::heard`]):
    /// `v[i] = release(Σ_u π[u] E(u)_i, SHARE_BITS)` on `2^(−16)`, `π` a row's shares by symbol ([`Constitution::heard_shares`]) and `E(u)`
    /// the symbol's encoding row. One sum a coordinate, released once; zero where the row met no source.
    pub(crate) fn heard_row(&self, shares: &[(usize, u128)]) -> Result<Vec<i64>> {
        let (dw, l) = (self.declaration.width, &self.layout);
        let mut sum = vec![0i128; dw];
        for &(u, share) in shares {
            for (slot, &e) in sum.iter_mut().zip(&self.theta[l.enc + u * dw..l.enc + (u + 1) * dw]) {
                *slot += share as i128 * i128::from(e);
            }
        }
        sum.into_iter().map(|v| fit64(release(v, SHARE_BITS))).collect()
    }

    /// [definition; the run-time thread and the lead, November 30] **The heard rows of a strand's open places** at one tick's cell and
    /// head `head` (`[n][D]`): open place `t`'s row's sources' encodings at their shares ([`Constitution::heard_row`]), zero at the first
    /// place, whose row met no source.
    /// Which tick and head a state founds them at is read on this pass, never on a plain region with one place open: at the control's
    /// state of November 30 head 0 holds a copy's source from the second tick on (0.66 to 0.73 of its row on held letters, 0.91 to 0.96
    /// on shown capitals) and a reversal's only at the last (0.99 on shown digits), where the plain region read 0.29 at the second tick
    /// and 0.14 at the last (`read-reach`'s setting `heard:TICK:HEAD`; the record of that day, §14).
    pub(crate) fn heard_rows(&self, cell: &TickCell, classes: &[usize], head: usize) -> Result<Vec<i64>> {
        let n = classes.len();
        let mut out = Vec::with_capacity(n * self.declaration.width);
        for t in 0..n {
            let Some(row) = cell.rows.get(head * 2 * n + n + t) else { return refuse("heard rows read from a tick that kept no row of the place") };
            out.extend(self.heard_row(&Self::heard_shares(row, classes)?)?);
        }
        Ok(out)
    }

    /// [definition; the run-time thread, November 30] **The heard shares of a strand's open places** at one tick's cell and head `head`
    /// (one list a place): open place `t`'s row's shares by symbol ([`Constitution::heard_shares`]), none at the first place, whose row
    /// met no source. What the second face reads ([`crate::field::heard`]'s second law); the rows of [`Constitution::heard_rows`].
    pub(crate) fn heard_shares_at(cell: &TickCell, classes: &[usize], head: usize) -> Result<Vec<Vec<(usize, u128)>>> {
        let n = classes.len();
        (0..n)
            .map(|t| {
                let Some(row) = cell.rows.get(head * 2 * n + n + t) else { return refuse("heard shares read from a tick that kept no row of the place") };
                Self::heard_shares(row, classes)
            })
            .collect()
    }

    /// One tick of the strand's second stream ([`Constitution::strand_faces`]): each open place's move against the known stream's tick
    /// `known`, as [`Constitution::tick`] moves an open last place of a region under [`Sided::Before`]. `paces` are the known stream's
    /// clocks, `rx` the open places', `moment` their retarded moments.
    fn twin_tick(&self, y: &mut [i64], known: &TickCell, paces: &Paces, rx: &Paces, moment: &[i64], reaches: &Reaches) -> Result<()> {
        let d = &self.declaration;
        if d.friction_gate {
            return refuse("the second tick's oracle on a field whose friction is read from its receivers' state (the joined tick reads it)");
        }
        let (dw, m, n, f, heads) = (d.width, d.complex(), d.modes, d.contacts, d.heads);
        let (m2, span) = (2 * m, 2 * n);
        let sites = y.len() / dw;
        let l = &self.layout;
        let one = 1u128 << WEIGHT_BITS;
        let carried = |v: Option<i128>| v.ok_or(TowerError::Refused("a lock past its 128-bit carrier"));
        let mut current = vec![0i64; sites * m2];
        for t in 1..sites {
            let (mut r, mut sc) = (Vec::with_capacity(dw), Vec::with_capacity(d.lanes));
            lane_chart(&y[t * dw..(t + 1) * dw], d.lanes, &mut r, &mut sc)?;
            let mut pr = vec![0i64; m2];
            affine(&self.theta[l.probe..l.probe + m2 * dw], reaches.probe, dw, &r, Some(&self.theta[l.probe_bias..l.probe_bias + m2]), MATERIAL_BITS, MATERIAL_BITS, &mut pr)?;
            for (pp, &mv) in pr.iter_mut().zip(&moment[t * m2..(t + 1) * m2]) {
                *pp = fit64(*pp as i128 + mv as i128)?;
            }
            for h in 0..heads {
                // The probe framed on the place's own clock, at unit power.
                let mut wi = vec![0i64; span];
                for li in 0..n {
                    let c = h * n + li;
                    let (ur, ui) = self.frame(rx, t, h, li);
                    let (ur, ui) = (ur as i128, ui as i128);
                    let (qr, qi) = (pr[c] as i128, pr[m + c] as i128);
                    wi[li] = fit64(release(ur * qr - ui * qi, MOVE_BITS))?;
                    wi[n + li] = fit64(release(ui * qr + ur * qi, MOVE_BITS))?;
                }
                let (unit, _) = ratio_to_power(&wi)?;
                let wi: Vec<i64> = unit.into_iter().map(|v| v as i64).collect();
                let lists = &known.classes[h];
                let shared = !d.carries_moment(h);
                let temper = self.temper(h, true)?;
                let friction = self.friction(h, true);
                let mut series = SeriesRow::new(span);
                // Its near field before it, nearest first, then every known site past it (an open receiver's row, one side of it).
                let near = (1..NEAR).filter_map(|gap| t.checked_sub(gap));
                for j in near.chain(0..(t + 1).saturating_sub(NEAR)) {
                    let wj = &known.q[(h * sites + j) * span..(h * sites + j + 1) * span];
                    let vj = &known.v[(h * sites + j) * span..(h * sites + j + 1) * span];
                    let gap = t - j;
                    let mut s = 0i128;
                    let mut value = vec![0i128; span];
                    for li in 0..n {
                        let decay = self.pair_decay_between(rx, t, paces, j, h, li);
                        s = carried(s.checked_add(lock((wi[li] as i128, wi[n + li] as i128), (wj[li] as i128, wj[n + li] as i128), 1, decay)?))?;
                        (value[li], value[n + li]) = (decayed(decay, vj[li]), decayed(decay, vj[n + li]));
                    }
                    let base = fit64(release(s, FACE_BITS + 2 * self.decay(h, 0, gap).1 + 1))?;
                    let fall = if shared { octave(lists.class_count(j, t).max(1)) as i128 } else { octave(gap) as i128 };
                    let z = fit64(release(temper * base as i128, MATERIAL_BITS) - (fall << FACE_BITS) - friction * octave(gap) as i128)?;
                    series.push(self.face(z), one, one, &value);
                }
                let (framed, _) = series.release();
                for li in 0..n {
                    let (ur, ui) = self.frame(rx, t, h, li);
                    let (ur, ui) = (ur as i128, ui as i128);
                    let (yr, yi) = (fit64(framed[li])? as i128, fit64(framed[n + li])? as i128);
                    let c = h * n + li;
                    current[t * m2 + c] = fit64(release(ur * yr + ui * yi, MOVE_BITS))?;
                    current[t * m2 + m + c] = fit64(release(ur * yi - ui * yr, MOVE_BITS))?;
                }
            }
        }
        let mut o = vec![0i64; dw];
        for t in 0..sites {
            affine(&self.theta[l.out..l.out + dw * m2], reaches.out, m2, &current[t * m2..(t + 1) * m2], Some(&self.theta[l.out_bias..l.out_bias + dw]), MATERIAL_BITS, MATERIAL_BITS, &mut o)?;
            for (yv, ov) in y[t * dw..(t + 1) * dw].iter_mut().zip(&o) {
                *yv = fit64(*yv as i128 + *ov as i128)?;
            }
        }
        // The strand: the place's own `a` against the known site before it (the even contacts) and the circles as they stand before it.
        let (half, plain, circles) = (f / 2, d.carry_first(), d.carry);
        let c2 = 2 * circles;
        for t in 0..sites {
            let (mut r, mut sc) = (Vec::with_capacity(dw), Vec::with_capacity(d.lanes));
            lane_chart(&y[t * dw..(t + 1) * dw], d.lanes, &mut r, &mut sc)?;
            let mut a = vec![0i64; f];
            affine(&self.theta[l.a..l.a + f * dw], reaches.a, dw, &r, Some(&self.theta[l.a_bias..l.a_bias + f]), MATERIAL_BITS, MATERIAL_BITS, &mut a)?;
            let mut c = vec![0i64; f];
            for e in (0..plain + circles).filter(|e| e % 2 == 0) {
                let (ar, ai) = (a[e] as i128, a[half + e] as i128);
                let (br, bi) = if e < plain {
                    match t.checked_sub(1) {
                        Some(s) => (known.b[s * f + e] as i128, known.b[s * f + half + e] as i128),
                        None => (0, 0),
                    }
                } else {
                    let k = e - plain;
                    (known.qm[t * c2 + k] as i128, known.qm[t * c2 + circles + k] as i128)
                };
                c[e] = fit64(release(ar * br - ai * bi, FACE_BITS))?;
                c[half + e] = fit64(release(ar * bi + ai * br, FACE_BITS))?;
            }
            affine(&self.theta[l.w..l.w + dw * f], reaches.w, f, &c, Some(&self.theta[l.w_bias..l.w_bias + dw]), MATERIAL_BITS, MATERIAL_BITS, &mut o)?;
            for (yv, ov) in y[t * dw..(t + 1) * dw].iter_mut().zip(&o) {
                *yv = fit64(*yv as i128 + *ov as i128)?;
            }
        }
        Ok(())
    }
}

/// [definition; agent-inferred, November 4, §16.40] **The chart by lanes** (the tower record, D2): a site's face of `L`
/// lanes is read lane by lane, each lane's `W = D/L` coordinates a ratio to its own power, `r̂_ℓ = r_ℓ / ‖r_ℓ‖_rms`, its
/// scale `‖r_ℓ‖_rms` pushed after the lanes before it; one lane is the chart over the whole width. Why lanes: a lane
/// founded beside trained ones with every read from it at zero ([`Constitution::laned`]) leaves each other lane's chart, and so
/// every face, exactly as it was, which a chart over the whole width would not (the new coordinates would join the power
/// every coordinate is divided by), and the reads from it carry a covector at once.
pub(crate) fn lane_chart(xt: &[i64], lanes: usize, read: &mut Vec<i32>, scale: &mut Vec<i128>) -> Result<()> {
    for lane in xt.chunks_exact(xt.len() / lanes) {
        let (r, s) = ratio_to_power(lane)?;
        read.extend_from_slice(&r);
        scale.push(s);
    }
    Ok(())
}

/// The founding's scale of the charts and pair drives at width `D`, `√(3/D)` as a ratio of square
/// roots on `2^(−16)`.
pub(crate) fn chart_scale(width: usize) -> (u128, u128) {
    ((3u128 << 32).isqrt(), ((width as u128) << 32).isqrt())
}


/// [measurement; the lead, November 22] The circles' hands along their scans ([`Constitution::strand_chirality`]), summed over a passage's ticks.
#[derive(Clone, Debug, Default)]
pub struct Chirality {
    pub pairs: u64,
    pub s_agree: u64,
    pub os_agree: u64,
    pub circle_turns: Vec<u64>,
    pub circle_right: Vec<u64>,
    pub circle_square: Vec<u128>,
    pub circle_count: Vec<u64>,
    pub left_turns: u64,
    pub left_right: u64,
    pub right_turns: u64,
    pub right_right: u64,
}
