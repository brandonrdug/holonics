//! One level: site stores charged by the stream, contacts that read the units behind, a face that releases the next unit's word
//! ring by ring, the face's own step, and founding by measured saving as a step of every lap (docs/THE_LEVEL.md).
//!
//! This is the CPU reference of the law the card realizes (`crates/hnn-card`, `kernels/level.cu`): the same stores in the same
//! layout, the same face and the same step, run as one walker. The premise read of December 5 is its source
//! (research/records/receipts/2026-12-05_premise_level0/reader/main.rs); where this law departs from the reader, the departure is
//! named at its line.

use crate::boundary::{open_sites, word, RINGS};
use crate::word::{ex, lg, mulhi, FACE_BITS, LN2};
use std::collections::HashMap;

/// The rings of the unit's word.
pub const DIGITS: usize = 3;
/// The units behind a contact may read. The premise read's reach; reach past it belongs to the level above.
pub const LAGS: usize = 8;
/// A site's exponent is read by its charge, in octaves (0, 1, 2, 3-4, 5-8, 9-16, 17-32, 33 and more).
pub const BUCKETS: usize = 8;
/// The slots a site may take around its home.
pub const WINDOW: usize = 4;
/// The site's ratio is `(PRIOR c + 1) / (PRIOR C + n)`: a count of zero stands at an eighth of a count of one.
pub const PRIOR: u32 = 8;
/// A count fills here and its site's counts halve.
pub const FILL: u32 = 255;
/// Places in a lap: founding runs once a lap.
pub const LAP: usize = 12 * 4096;
/// Products tried beside the machine in a lap, founded at most in a lap, and the standing rings the level holds.
pub const TRIAL: usize = 24;
pub const FOUND_MOST: usize = 4;
pub const CAPACITY: usize = 40;
/// A trial is founded where it saves more than this, in `2^-FACE_BITS` of a bit a place: a thousandth of a bit.
pub const GRAIN: i64 = ONE >> 10;
/// The base sources a ring may hold.
pub const MOST_SOURCES: u32 = 6 * DIGITS as u32;
/// The face's reaches: a place's reach is the number of sources the deepest standing contact with a site there reads, 0 to
/// `MOST_SOURCES`.
pub const REACH: usize = MOST_SOURCES as usize + 1;
/// The room's price, in `2^-FACE_BITS` of a bit a place for every slot of the stores: measured (L0P, December 5) at a fixed structure,
/// where a halving of the stores cost her diet 0.024 nats (0.035 bits) a place, so a share `f` of the slots costs about `0.050 f` bits.
/// A measured number handed in: owed as a store's own state, its marginal value read from the sites it displaces (gap 3).
pub const ROOM_PRICE: i64 = 3300;
/// A site's idle fade: the stand/rest switch's contraction `1 - 2^(1 - SITE_SWITCH_BITS)` a lap it stands untouched (the formal
/// thread's record of December 6, §4f and its correction to §4g; its rate `agent-inferred` there).
pub const SITE_SWITCH_BITS: u32 = 8;
/// A site's stamp, the lap of its last deposit mod 256: the upper byte of its last count word, whose high half holds no count
/// (every ring is odd).
const STAMP_AT: u32 = u16::BITS + u8::BITS;

const ONE: i64 = 1 << FACE_BITS;

/// The grain of a position's share (`skew_share`): the face's, at which every ratio of the level is read.
pub const SKEW_BITS: u32 = FACE_BITS;

/// [definition] The share of index `i` of `n` under the skewed density the trials were once drawn by (a uniform word squared, scaled
/// to `n`): `sqrt((i + 1) / n) - sqrt(i / n)` on `2^-SKEW_BITS`, each end rounded up, so the shares sum to one whole and nearer
/// indices weigh more, falling as `1/sqrt`.
pub fn skew_share(i: usize, n: usize) -> u128 {
    let t = |i: usize| -> u128 {
        let x = ((i as u128) << SKEW_BITS).div_ceil(n as u128) << SKEW_BITS;
        let s = x.isqrt();
        (if s * s < x { s + 1 } else { s }).min(1 << SKEW_BITS)
    };
    t(i + 1) - t(i)
}

/// The writer's clocks' turns: the first three powers of the inverse of the root of `x^4 = x + 1` (1.2207440846…), the
/// golden ratio's kin for three clocks, on 2^-64 of a whole turn.
pub const TURNS: [u64; DIGITS] = [0xd1b5_4a32_d192_ed03, 0xabc9_8388_fb8f_ac02, 0x8cb9_2ba7_2f3d_8dd7];

/// [definition] The writer's clocks: one for each ring of the word, each turned by its own step (`TURNS`) as its ring's digit is
/// released, so the three phases fill the cube of the word's rings evenly together. A digit is released where its clock's phase
/// falls on the face's mass (`Level::release`): no draw, so the same state and stream write the same. Stream `s` starts at the
/// phases of turn `s + 1`.
#[derive(Clone, Copy, Debug)]
pub struct Clocks(pub [u64; DIGITS]);

impl Clocks {
    pub fn new(stream: u64) -> Clocks {
        Clocks(std::array::from_fn(|k| (stream + 1).wrapping_mul(TURNS[k])))
    }

    /// Ring `k`'s clock turned once: its new phase.
    pub fn turn(&mut self, k: usize) -> u64 {
        self.0[k] = self.0[k].wrapping_add(TURNS[k]);
        self.0[k]
    }
}

pub fn mix(h: u64, v: u64) -> u64 {
    let mut x = (h ^ v).wrapping_mul(0x9E37_79B9_7F4A_7C15);
    x ^= x >> 32;
    x = x.wrapping_mul(0xD6E8_FEB8_6659_FD93);
    x ^= x >> 29;
    x
}

/// Words a slot takes for a ring of `m` sites: one for its tag and contact, then its counts two to a word.
pub const fn slot_width(m: usize) -> usize {
    1 + m.div_ceil(2)
}

/// Words a site's slot takes at level 0's ring `k`.
pub const fn slot_words(k: usize) -> usize {
    slot_width(RINGS[k] as usize)
}

/// The confidence octave of a site's charge.
pub const fn bucket(c: u32) -> usize {
    match c {
        0 => 0,
        1 => 1,
        2 => 2,
        3..=4 => 3,
        5..=8 => 4,
        9..=16 => 5,
        17..=32 => 6,
        _ => 7,
    }
}

/// The site stores of one ring of the word: slots of `slot_words(k)` words, `2^room` of them. A slot's first word is
/// `tag << 16 | contact`, zero when empty; its counts follow, sixteen bits each.
#[derive(Clone)]
pub struct Sites {
    /// The sites of the ring the store serves (5, 7 or 9 at level 0; up to 13 at level 1).
    pub m: usize,
    pub room: u32,
    pub words: Vec<u32>,
    pub made: u64,
    pub displaced: u64,
    /// The charge the displaced sites held (lost with them).
    pub displaced_charge: u64,
}

impl Sites {
    /// The store of level 0's ring `k`.
    pub fn new(k: usize, room: u32) -> Sites {
        Sites::of(RINGS[k] as usize, room)
    }
    /// A store for a ring of `m` sites.
    pub fn of(m: usize, room: u32) -> Sites {
        assert!(m % 2 == 1, "a ring of odd sites leaves its last count word's high half for the site's stamp");
        Sites { m, room, words: vec![0; slot_width(m) << room], made: 0, displaced: 0, displaced_charge: 0 }
    }
    fn mask(&self) -> usize {
        (1usize << self.room) - 1
    }
    pub fn head(key: u64, uid: u16) -> u32 {
        ((((key >> 48) as u32) | 1) << 16) | u32::from(uid)
    }
    /// The slot that holds the site `key` of contact `uid`, if any.
    pub fn find(&self, key: u64, uid: u16) -> Option<usize> {
        let h = Self::head(key, uid);
        let home = key as usize;
        (0..WINDOW).map(|j| (home + j) & self.mask()).find(|&s| self.words[s * slot_width(self.m)] == h)
    }
    pub fn count(&self, slot: usize, r: usize) -> u32 {
        let w = self.words[slot * slot_width(self.m) + 1 + r / 2];
        (w >> (16 * (r % 2))) & 0xFFFF
    }
    /// A site's counts as a face reads them (up to 16 sites a ring) and their total.
    pub fn seen(&self, slot: usize) -> ([u32; 16], u32) {
        let mut c = [0u32; 16];
        let mut tot = 0;
        for (r, x) in c.iter_mut().enumerate().take(self.m) {
            *x = self.count(slot, r);
            tot += *x;
        }
        (c, tot)
    }
    pub fn charge(&self, slot: usize) -> u32 {
        (0..self.m).map(|r| self.count(slot, r)).sum()
    }
    /// A slot for a new site: an empty one in the window, else the one of least charge, whose site is displaced.
    pub fn make(&mut self, key: u64, uid: u16) -> usize {
        self.make_at(key, uid, 0, None)
    }
    /// A slot for a new site made at lap `lap`: an empty one in the window, else the one of least claim, whose site is displaced. A
    /// site's claim is its charge, faded where `fade` is given by its idle laps since its stamp (`site_fades`):
    /// `W (1 - 2a)^n`, the switch's contraction over the laps it stood untouched (the formal thread's correction to §4g).
    pub fn make_at(&mut self, key: u64, uid: u16, lap: u8, fade: Option<&[u64]>) -> usize {
        let home = key as usize;
        let mut best = usize::MAX;
        let mut least = u32::MAX;
        for j in 0..WINDOW {
            let s = (home + j) & self.mask();
            if self.words[s * slot_width(self.m)] == 0 {
                best = s;
                least = u32::MAX;
                break;
            }
            let w = self.charge(s);
            let c = match fade {
                Some(f) => ((u64::from(w) * f[usize::from(lap.wrapping_sub(self.stamp_of(s)))]) >> FACE_BITS) as u32,
                None => w,
            };
            if c < least {
                least = c;
                best = s;
            }
        }
        if least != u32::MAX {
            self.displaced += 1;
            self.displaced_charge += u64::from(self.charge(best));
        }
        self.made += 1;
        let o = best * slot_width(self.m);
        self.words[o..o + slot_width(self.m)].fill(0);
        self.words[o] = Self::head(key, uid);
        self.stamp(best, lap);
        best
    }
    /// The lap of a site's last deposit, mod 256.
    pub fn stamp_of(&self, slot: usize) -> u8 {
        (self.words[(slot + 1) * slot_width(self.m) - 1] >> STAMP_AT) as u8
    }
    pub fn stamp(&mut self, slot: usize, lap: u8) {
        let w = &mut self.words[(slot + 1) * slot_width(self.m) - 1];
        *w = (*w & !(u32::from(u8::MAX) << STAMP_AT)) | (u32::from(lap) << STAMP_AT);
    }
    /// Charge site `slot` with one arrival at `r`; where a count fills, the site's counts halve.
    pub fn deposit(&mut self, slot: usize, r: usize) {
        self.deposit_released(slot, r);
    }

    /// The same deposit, returning what a fill released: each count keeps its half rounded down and gives up the rest
    /// (`c - c/2`), so the site's charge and what it released sum to the charge it held.
    pub fn deposit_released(&mut self, slot: usize, r: usize) -> Option<[u32; 16]> {
        let o = slot * slot_width(self.m) + 1;
        self.words[o + r / 2] += 1 << (16 * (r % 2));
        if self.count(slot, r) < FILL {
            return None;
        }
        let mut out = [0u32; 16];
        for (q, x) in out.iter_mut().enumerate().take(self.m) {
            let c = self.count(slot, q);
            *x = c - c / 2;
        }
        let last = o + slot_width(self.m) - 2;
        for w in &mut self.words[o..last] {
            *w = (*w >> 1) & 0x7FFF_7FFF;
        }
        // the last word holds one count; its high half is the site's stamp
        let low = u32::from(u16::MAX);
        self.words[last] = (self.words[last] & !low) | ((self.words[last] & low) >> 1);
        Some(out)
    }

    /// Add charge to a site, each count held under its fill: returns what the fill would not take.
    pub fn add_capped(&mut self, slot: usize, add: &[u32; 16]) -> u64 {
        let mut over = 0u64;
        for (q, &a) in add.iter().enumerate().take(self.m) {
            let c = self.count(slot, q);
            let room = (FILL - 1).saturating_sub(c);
            let take = a.min(room);
            over += u64::from(a - take);
            self.words[slot * slot_width(self.m) + 1 + q / 2] += take << (16 * (q % 2));
        }
        over
    }

    /// Take from a site up to `take` at each count (no count goes under zero): returns what was taken.
    pub fn take(&mut self, slot: usize, take: &[u32; 16]) -> [u32; 16] {
        let mut got = [0u32; 16];
        for (q, &t) in take.iter().enumerate().take(self.m) {
            let c = self.count(slot, q);
            got[q] = t.min(c);
            self.words[slot * slot_width(self.m) + 1 + q / 2] -= got[q] << (16 * (q % 2));
        }
        got
    }
    /// Empty every slot whose contact is in `dead`.
    pub fn purge(&mut self, dead: &[bool]) {
        let sw = slot_width(self.m);
        for s in self.words.chunks_mut(sw) {
            if s[0] != 0 && dead[(s[0] & 0xFFFF) as usize] {
                s.fill(0);
            }
        }
    }
    /// Sites holding charge 1, 2-3, 4-15, 16 and more; and the live sites.
    /// The slots each contact holds: `held[uid]` over every slot of the store.
    pub fn held(&self, held: &mut [u64]) {
        let sw = slot_width(self.m);
        for s in self.words.chunks(sw) {
            if s[0] != 0 {
                held[(s[0] & 0xFFFF) as usize] += 1;
            }
        }
    }
    pub fn census(&self) -> ([u64; 4], u64) {
        let mut h = [0u64; 4];
        let mut live = 0;
        for s in 0..=self.mask() {
            if self.words[s * slot_width(self.m)] != 0 {
                live += 1;
                let c = self.charge(s);
                h[if c <= 1 { 0 } else if c <= 3 { 1 } else if c <= 15 { 2 } else { 3 }] += 1;
            }
        }
        (h, live)
    }
}

/// A contact: a product of base sources (units behind, by lag and ring), whose site at a place is the tuple of their sites. Its
/// exponents at the face are read by the site's charge octave, each with the running square of its receipt moment.
#[derive(Clone)]
pub struct Contact {
    pub uid: u16,
    /// Bit `lag * DIGITS + k`: the site of ring `k` of the unit `lag + 1` behind.
    pub mask: u32,
    pub seed: u64,
    pub w: [[i32; BUCKETS]; DIGITS],
    /// Each exponent's running square of its receipt moment (the step's scale).
    pub g2: [[u64; BUCKETS]; DIGITS],
    pub standing: bool,
    pub born: u32,
    /// Sums over the lap: a trial's saving beside the machine; a standing ring's saving left out.
    pub save: i64,
    pub loo: i64,
    pub rate: i64,
    pub ever: bool,
    /// The slots its sites held at the lap's end, over every ring's store: its upkeep is the room they take from the rest.
    pub held: u64,
    /// Its balance, a store of its laps' net readings (saving less upkeep): how many, their sum and the sum of their squares,
    /// halved at the stores' fill as a site's counts are (`Level::by_balance`).
    pub laps: i64,
    pub sum: i64,
    pub sq: i64,
    /// Where it reads `NAV`: the navigator whose unit it reads, and a second where two walkers meet at it (the junction: two
    /// located operands read at one site).
    pub nav: Navigator,
    pub nav2: Option<Navigator>,
    /// Each exponent's charge where its step is the collision (`Level::fuse`): its mass (held in `g2`) times its place, on the
    /// mass's grain, leaked as the mass is.
    pub wp: [[i64; BUCKETS]; DIGITS],
    /// Its exponents in the read form not in use (`Level::swap_forms`); none until the first swap, which opens it at these.
    pub other: Option<Box<Exponents>>,
    /// Under the arena, a standing contact's log-odds that it should stand (on `2^-16` of a bit): its candidate's at its founding,
    /// then each lap's leave-one-out saving less its upkeep added to the carried odds after fixed share on the stand-rest switch
    /// (`switch_carry`); it rests where they fall under zero (`Level::arena_lap`; the formal thread's record of December 6, §4a).
    pub bank: i64,
}

impl Contact {
    /// Its sources as words, its navigator named where it reads one: `navigator[=:= back]` is set at `=` and walks back from it.
    pub fn describe(&self) -> String {
        let d = describe(self.mask);
        if self.mask & NAV == 0 {
            return d;
        }
        let name = |u: u8| if u.is_ascii_graphic() { (u as char).to_string() } else { format!("{u:02x}") };
        let one = |n: &Navigator| format!("navigator[{}:{} {}]", name(n.t), name(n.a), if n.back { "back" } else { "on" });
        let nav = match self.nav2 {
            Some(n2) => format!("{}+{}", one(&self.nav), one(&n2)),
            None => one(&self.nav),
        };
        d.replacen("navigator", &nav, 1)
    }

    /// The contact's sources as one key (the founding's pool and its memory of failed draws): its mask, and its navigator where it
    /// reads one.
    pub fn key(&self) -> u64 {
        source_key(self.mask, self.nav, self.nav2)
    }

    /// Where the balance stands clear of its own spread: the mean of its readings is past their standard error exactly when the
    /// square of their sum exceeds the sum of their squares (the readings' cross terms are positive). Its sign, or 0 inside it.
    pub fn clear(&self) -> i64 {
        let s = i128::from(self.sum);
        if s * s > i128::from(self.sq) {
            self.sum.signum()
        } else {
            0
        }
    }

    /// The balance's mean reading.
    pub fn mean(&self) -> i64 {
        self.sum / self.laps.max(1)
    }
}

/// [definition] A candidate of the arena (the formal thread's record of December 6, §4): a standing contact extended by one source,
/// its share's logarithm (on `2^-16` of a bit, the population's shares summing to one) and its log-odds that it should stand (on
/// `2^-16` of a bit): minus its description and the switch at its entry, then each lap it is stepped its saving over the standing
/// mixture less its upkeep on the odds carried by fixed share (`switch_carry`).
#[derive(Clone, Debug)]
pub struct Candidate {
    pub mask: u32,
    pub nav: Navigator,
    pub nav2: Option<Navigator>,
    pub share: i64,
    pub saving: i64,
    /// Its odds when it was last put on the card: it stays there, its stores kept, until its odds found it or fall back under this.
    pub entry: i64,
}

impl Candidate {
    pub fn key(&self) -> u64 {
        source_key(self.mask, self.nav, self.nav2)
    }
}

/// [definition] Fixed share on a two-state switch (stand or rest), carried into the next lap (the formal thread's record of
/// December 6, §4a): log-odds `L` (on `2^-16` of a bit) become `log2((1 - a) 2^L + a) - log2(a 2^L + 1 - a)`, `a = 1/k`, so the
/// evidence a lap carries forward is capped near `log2 k` either way; each power read at the power table's grain (`ex`).
pub fn switch_carry(l: i64, k: u64) -> i64 {
    let one: u64 = 1 << crate::word::EX_PLACES;
    let a = (one / k.max(2)).max(1);
    let b = one - a;
    let mul = |x: u64, y: u64| ((u128::from(x) * u128::from(y)) >> crate::word::EX_PLACES) as u64;
    if l >= 0 {
        let p = ex(-l);
        lg((b + mul(a, p)).max(1)) - lg((a + mul(b, p)).max(1))
    } else {
        let p = ex(l);
        lg((mul(b, p) + a).max(1)) - lg((mul(a, p) + b).max(1))
    }
}

/// [definition] A site's idle fade over `n` laps, `(1 - 2a)^n` with `a = 2^-SITE_SWITCH_BITS` (the contraction two switches multiply,
/// `switch_contraction_multiplies`), on the face's grain `2^-FACE_BITS`, for `n` in `0..256`.
pub fn site_fades() -> Vec<u64> {
    let one: u64 = 1 << FACE_BITS;
    let c = one - (one >> (SITE_SWITCH_BITS - 1));
    let mut f = vec![one; 1 << u8::BITS];
    for n in 1..f.len() {
        f[n] = (f[n - 1] * c) >> FACE_BITS;
    }
    f
}

/// `log2` of a sum of powers of two given as logarithms on `2^-16` of a bit (the shares' normalizer): their largest plus the
/// logarithm of the sum of each power under it, each at the power's grain (`ex`).
fn log_sum(ls: impl Iterator<Item = i64> + Clone) -> i64 {
    let top = ls.clone().max().unwrap_or(0);
    let s: u64 = ls.map(|l| ex(l - top)).sum::<u64>().max(1);
    top + lg(s) - (i64::from(crate::word::EX_PLACES) << FACE_BITS)
}

/// [definition] The parent's opening of a site (the formal thread's record of December 6, §4c): where a contact extends another
/// that holds the place, its site reads `(n_r + G q_p(r)) / (W + G)`, `q_p = (8 n_p + 1)/(8 W_p + K)` the parent site's own law, in place
/// of `(8 n_r + 1)/(8 W + K)`: a site with no counts reads its parent, so a fresh deep site leaves the face where the parent left it,
/// and its counts are the fast crystal on the parent's slow one. `G` is this mass, `agent-inferred` from the formal receipt's best
/// (five of 5, 20, 80 at an exponent of 0.6 beside the parent's 0.4); its read as the family's spread on the face is owed.
pub const PARENT_MASS: u32 = 5;

/// A site's logarithms at the parent's opening, on `2^-16` of a bit: its counts `n` over `m` residues beside the parent site's
/// counts `np`, the opening's mass `g` on `2^-16`.
pub fn parent_opened(n: &[u32], np: &[u32], g: u64) -> [i64; 9] {
    let m = n.len() as u64;
    let w: u64 = n.iter().map(|&c| u64::from(c)).sum();
    let wp: u64 = np.iter().map(|&c| u64::from(c)).sum();
    let dp = u64::from(PRIOR) * wp + m;
    let den = lg(((w << FACE_BITS) + g) * dp);
    let mut out = [0i64; 9];
    for r in 0..n.len() {
        out[r] = lg(((u64::from(n[r]) * dp) << FACE_BITS) + g * (u64::from(PRIOR) * u64::from(np[r]) + 1)) - den;
    }
    out
}

/// The parent's share of each residue's estimate at the parent's opening, `pi_x = G q_x / (n_x + G q_x)` on `2^-16`: the derivative of
/// the site's logarithm at `x` by `ln G` (its normalizer's derivative is the same at every residue and cancels at the face).
pub fn parent_shares(n: &[u32], np: &[u32], g: u64) -> [i64; 9] {
    let m = n.len() as u64;
    let wp: u64 = np.iter().map(|&c| u64::from(c)).sum();
    let dp = u64::from(PRIOR) * wp + m;
    let mut out = [0i64; 9];
    for r in 0..n.len() {
        let a = g * (u64::from(PRIOR) * u64::from(np[r]) + 1);
        out[r] = ((u128::from(a) << FACE_BITS) / u128::from(((u64::from(n[r]) * dp) << FACE_BITS) + a).max(1)) as i64;
    }
    out
}

/// [definition] A site's read of its family's spread (`Level::parent_counts`), where its counts total 16 or 64 (so each site is read
/// once at each, before any halving): `X = sum_x (n_x/W - q_x)^2 / q_x` against the parent's law `q = (8 n_p + 1)/(8 W_p + K)`, and
/// `v = 1/W`, both on `2^-16`.
pub fn spread_read(n: &[u32], np: &[u32]) -> Option<(u64, u64)> {
    let w: u64 = n.iter().map(|&c| u64::from(c)).sum();
    if w != 16 && w != 64 {
        return None;
    }
    let m = n.len() as u64;
    let wp: u64 = np.iter().map(|&c| u64::from(c)).sum();
    let d = u64::from(PRIOR) * wp + m;
    let mut x = 0u64;
    for r in 0..n.len() {
        let a = u64::from(PRIOR) * u64::from(np[r]) + 1;
        let diff = (i128::from(n[r]) * i128::from(d) - i128::from(w) * i128::from(a)).unsigned_abs();
        x += ((diff * diff) << FACE_BITS) as u64 / (w * w * d * a);
    }
    Some((x, (1u64 << FACE_BITS) / w))
}

/// The delay rings a stream drives: a ring of length `n` (1 to `DELAYS`) presents the unit `n` places behind. `agent-inferred`: past
/// the longest copy her held rows hold (rows of about 180 octets) and the reach of the premise read's passages' common repeats.
pub const DELAYS: usize = 512;
/// The base source of the locked delay ring: its unit and the octave of its charge (bit 24 of a contact's mask).
pub const COPY: u32 = 1 << (LAGS * DIGITS);
/// The particles (docs/THE_LEVEL.md, closure): the last particle closed at a peak of the level's news, the one before it, and the
/// particle still open, each named by the chain of its octets (bits 25, 26, 27). Read by contacts given by command.
pub const UNIT1: u32 = COPY << 1;
pub const UNIT2: u32 = COPY << 2;
pub const OPEN: u32 = COPY << 3;
/// The particle level 1 gives the open particle (its released word's name and code), with the place in the open particle: level 0
/// spells the encoder's particle (bit 28; `upper::Upper::close`).
pub const INTENT: u32 = COPY << 4;
/// The names of the last particle closed and the one before it, as level 1 names them (bits 29, 30): with names by futures, the
/// particles' roles.
pub const NAME1: u32 = COPY << 5;
pub const NAME2: u32 = COPY << 6;
/// The unit a contact's navigator stands on (bit 31; `Navigator`).
pub const NAV: u32 = COPY << 7;

/// A navigator (docs/THE_LEVEL.md, the objects of a level): an initial configuration set at a landmark and a clock. When its trigger `t`
/// arrives it is set at the last `a` before it (at the trigger's own place where `a` is `t` and it walks back), one place on in
/// its direction, and walks one place a tick; the unit it stands on is a source. Walking on is the shift and walking back the dilation by
/// the unit -1 (`Geometry/RingMoves`, `HNN/Navigators`), so a
/// record read backwards needs no part beside one read forwards. Its reach is the delay rings': a trigger, an anchor or a place
/// past it gives nothing.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Navigator {
    pub t: u8,
    pub a: u8,
    pub back: bool,
}

impl Navigator {
    /// The unit it stands on at the history, read from the history by its definition.
    pub fn unit(&self, h: &History) -> Option<u8> {
        let t = h.t as usize;
        let reach = t.min(DELAYS);
        let at = |i: usize| h.ring[i % DELAYS];
        let pt = (1..=reach).map(|k| t - k).find(|&i| at(i) == self.t)?;
        let anchor = if self.back && self.a == self.t {
            pt
        } else {
            (1..=reach).map(|k| t - k).filter(|&i| i < pt).find(|&i| at(i) == self.a)?
        };
        let steps = t - pt;
        let pos = if self.back { anchor.checked_sub(steps)? } else { anchor + steps };
        (pos < t && t - pos <= DELAYS).then(|| at(pos))
    }

    /// The navigator as one word, as the card reads it and the founding's memory keys it: the trigger, the anchor, the direction,
    /// never zero.
    pub fn code(&self) -> u32 {
        u32::from(self.t) | (u32::from(self.a) << u8::BITS) | (u32::from(self.back) << (2 * u8::BITS)) | (1 << (3 * u8::BITS))
    }
}
/// The seed of a particle's name.
pub const UNIT_SEED: u64 = 0x6A09_E667_F3BC_C908;

/// The units behind as a stream holds them: the last `LAGS` units' words (the contacts' base sources) and its delay rings: the last
/// `DELAYS` units, and each ring's charge, the run of places at which the stream agreed with what that ring presented.
#[derive(Clone)]
pub struct History {
    pub words: [[u8; DIGITS]; LAGS],
    pub ring: Vec<u8>,
    pub charge: Vec<u8>,
    pub t: u32,
    /// Closure: the news of the last two places, the open particle's name over its settled octets and their count, and the two
    /// particles closed last.
    pub news: [i64; 2],
    pub open: u64,
    pub since: u32,
    pub closed: [u64; crate::upper::ORDERS + 1],
    /// Whether the last push closed a particle, and what level 1 gave the particle now open.
    pub closed_now: bool,
    pub intent: crate::upper::Intent,
    /// The octet that opened the particle now open, and level 1's names of the particles closed last.
    pub first: u8,
    pub names: [u64; crate::upper::ORDERS + 1],
}

/// A passage's start: no units behind, every ring uncharged.
pub fn empty_history() -> History {
    History {
        words: [[255; DIGITS]; LAGS],
        ring: vec![0; DELAYS],
        charge: vec![0; DELAYS],
        t: 0,
        news: [0; 2],
        open: UNIT_SEED,
        since: 0,
        closed: [0; crate::upper::ORDERS + 1],
        closed_now: false,
        intent: crate::upper::Intent { name: 0, bits: 15 },
        first: 0,
        names: [0; crate::upper::ORDERS + 1],
    }
}

/// The unit `u` arrives with the news `news` it cost: each ring that presented it gains a place of charge (to 255), each that did not
/// loses all of it; then the unit enters the rings and the words behind. Closure: the octet before this one was unsettled; where its
/// news stood above both neighbours' (a peak of the level's news), it opens the next particle and the open one closes, else it joins
/// the open particle's name.
pub fn push(h: &mut History, u: u8, news: i64) {
    let t = h.t as usize;
    for n in 1..=DELAYS {
        let c = &mut h.charge[n - 1];
        *c = if n <= t && h.ring[(t - n) % DELAYS] == u { c.saturating_add(1) } else { 0 };
    }
    h.closed_now = false;
    if t >= 1 {
        let before = u64::from(h.ring[(t - 1) % DELAYS]) + 1;
        if t >= 2 && h.since >= 1 && h.news[0] > h.news[1] && h.news[0] >= news {
            h.closed.rotate_right(1);
            h.closed[0] = h.open;
            h.closed_now = true;
            h.first = h.ring[(t - 1) % DELAYS];
            h.open = mix(UNIT_SEED, before);
            h.since = 1;
        } else {
            h.open = mix(h.open, before);
            h.since += 1;
        }
    }
    h.news = [news, h.news[0]];
    h.ring[t % DELAYS] = u;
    h.t += 1;
    for l in (1..LAGS).rev() {
        h.words[l] = h.words[l - 1];
    }
    h.words[0] = word(u);
}

/// The open particle's name as a source reads it: its settled octets and the unsettled one.
pub fn open_word(h: &History) -> u64 {
    if h.t == 0 { h.open } else { mix(h.open, u64::from(h.ring[(h.t as usize - 1) % DELAYS]) + 1) }
}

/// The locked ring (docs/THE_LEVEL.md, the delay rings): the ring of most charge, the nearest on a tie; its presented unit and its
/// charge's octave (1, 2-3, 4-7, 8-15, 16-31, 32 and more). None while no ring holds charge.
pub fn locked(h: &History) -> Option<(u8, u8)> {
    let (mut best, mut n) = (0u8, 0usize);
    for (i, &c) in h.charge.iter().enumerate() {
        if c > best {
            best = c;
            n = i + 1;
        }
    }
    (best > 0).then(|| (h.ring[(h.t as usize - n) % DELAYS], (7 - best.leading_zeros() as u8).min(5)))
}

/// A contact's site at a place, or none where it reads the locked ring and no ring is locked.
pub fn contact_hash(seed: u64, mask: u32, hist: &History, lock: Option<(u8, u8)>, nav: Option<(u8, Option<u8>)>) -> Option<u64> {
    let mut h = seed;
    let mut m = mask & !(COPY | UNIT1 | UNIT2 | OPEN | INTENT | NAME1 | NAME2 | NAV);
    while m != 0 {
        let b = m.trailing_zeros() as usize;
        m &= m - 1;
        h = mix(h, u64::from(hist.words[b / DIGITS][b % DIGITS]) + 1);
    }
    if mask & COPY != 0 {
        let (u, o) = lock?;
        h = mix(h, ((u64::from(u) << 8) | u64::from(o)) + 1);
    }
    if mask & UNIT1 != 0 {
        h = mix(h, hist.closed[0] ^ 0x11);
    }
    if mask & UNIT2 != 0 {
        h = mix(h, hist.closed[1] ^ 0x22);
    }
    if mask & OPEN != 0 {
        h = mix(h, open_word(hist) ^ 0x33);
    }
    if mask & INTENT != 0 {
        h = mix(h, mix(hist.intent.name, ((u64::from(hist.since.min(15)) << 4) | u64::from(hist.intent.bits)) + 0x55));
    }
    if mask & NAME1 != 0 {
        h = mix(h, hist.names[0] ^ 0x66);
    }
    if mask & NAME2 != 0 {
        h = mix(h, hist.names[1] ^ 0x77);
    }
    if mask & NAV != 0 {
        let (u1, u2) = nav?;
        h = mix(h, (u64::from(u1) + 1) ^ 0x99);
        if let Some(u2) = u2 {
            h = mix(h, (u64::from(u2) + 1) ^ 0xAA);
        }
    }
    Some(h)
}

/// The units a contact's navigators stand on, where it reads them: none where one it reads stands on nothing.
fn nav_units(c: &Contact, hist: &History) -> Option<(u8, Option<u8>)> {
    if c.mask & NAV == 0 {
        return None;
    }
    let u1 = c.nav.unit(hist)?;
    match c.nav2 {
        Some(n2) => Some((u1, Some(n2.unit(hist)?))),
        None => Some((u1, None)),
    }
}

/// A contact's sources as one key: its mask, and its navigators where it reads them (the pair's words folded into the key's top
/// half; two pairs that fold alike only share a place in the founding's memory).
pub fn source_key(mask: u32, nav: Navigator, nav2: Option<Navigator>) -> u64 {
    if mask & NAV == 0 {
        return u64::from(mask);
    }
    let w = nav.code() ^ nav2.map_or(0, |n| n.code().rotate_left(u8::BITS + 5));
    u64::from(mask) | (u64::from(w) << u32::BITS)
}

/// The navigators the level's contacts read, each once (the card keeps them as one bank, at most `NAVS`).
pub fn navigators_read(contacts: &[Contact]) -> Vec<Navigator> {
    let mut v: Vec<Navigator> = Vec::new();
    for c in contacts.iter().filter(|c| c.mask & NAV != 0) {
        for n in std::iter::once(c.nav).chain(c.nav2) {
            if !v.contains(&n) {
                v.push(n);
            }
        }
    }
    v
}

/// The navigators the card keeps for a level at once (its bank, a lane each).
pub const NAVS: usize = 16;

/// The key of a site at ring `k` once the rings before it released `pre` (the word released site by site).
pub fn digit_key(contact: u64, pre: u64, k: usize) -> u64 {
    mix(contact, mix(pre, k as u64 + 77))
}

pub const PRE0: u64 = 0x5151;

/// [definition] The two-point Shapley share of a place's group (the formal record of December 6, §4k): `j` the tips' saving
/// together (the code with every tip removed less the code with all), `x[c] = a_c + l_c` each tip's saving alone (restored over
/// all removed) and left out. Tip `c` takes `(a_c + l_c)/2 + (j - sum_d (a_d + l_d)/2)/m`, Shapley's share exactly for up to three
/// tips. Each share is the floor of `(m x_c + 2 j - sum x) / 2m`; the shares' remainder, under `m` grains of the face, goes a
/// grain each to the first tips (by index) where `whole`, so the shares sum to `j` exactly, and to none otherwise (a trial's
/// group, the trial read last, whose own share alone is kept).
pub fn group_shares(j: i64, x: &[i64], whole: bool) -> Vec<i64> {
    let m = x.len() as i64;
    let s: i64 = x.iter().sum();
    let mut out: Vec<i64> = x.iter().map(|&xc| (m * xc + 2 * j - s).div_euclid(2 * m)).collect();
    if whole {
        let rem = j - out.iter().sum::<i64>();
        for (r, o) in out.iter_mut().enumerate() {
            *o += i64::from((r as i64) < rem);
        }
    }
    out
}

/// How a place is read: whether it deposits, whether the trials' saving is measured, and whether the standing rings are each left
/// out to read what they save.
#[derive(Clone, Copy)]
pub struct Read {
    pub learn: bool,
    pub measure: bool,
    pub loo: bool,
    /// Where it learns, whether the place deposits: off in the still read's sections (`Level::still`), which step and do not deposit.
    pub deposit: bool,
}

/// A contact's exponents in one read form (`Level::still`): the deposit read's, or the still read's.
#[derive(Clone)]
pub struct Exponents {
    pub w: [[i32; BUCKETS]; DIGITS],
    pub g2: [[u64; BUCKETS]; DIGITS],
    pub wp: [[i64; BUCKETS]; DIGITS],
}

/// The face's exponents and the opening's mass in one read form.
#[derive(Clone)]
pub struct FaceForm {
    pub w: [[i32; REACH]; DIGITS],
    pub g2: [[u64; REACH]; DIGITS],
    pub p: [[i64; REACH]; DIGITS],
    pub parent_g: [u64; DIGITS],
    pub parent_m: [u64; DIGITS],
}

#[derive(Clone)]
pub struct Level {
    pub sites: Vec<Sites>,
    pub contacts: Vec<Contact>,
    pub next_uid: u16,
    pub lap: u32,
    pub failed: HashMap<u64, u32>,
    /// Navigators stand in the trials' pool, set at the units that leave the most tension behind them (`landmarks`).
    pub navigators: bool,
    /// The tension each unit left behind in the last lap, the news of the four places after it (the card's sum): the landmarks a
    /// navigator is drawn at.
    pub landmarks: Vec<u64>,
    /// The navigators' founding bound read on the last lap's stream (`HNN/Navigators`): candidate navigators, each weighed by the
    /// news its walk covers times the spread of the units it lands on there. Where it holds any, a navigator is drawn by it.
    pub nav_spread: Vec<(Navigator, u64)>,
    /// The balance owed to each position founding could try (`propose`, `owed_take`): what takes its trials in place of a draw.
    pub owed: std::collections::BTreeMap<u64, i128>,
    pub founding: bool,
    pub events: Vec<String>,
    /// Each lap's trials at founding's decision (`decide_by_balance`), as `sources:laps:rate:upkeep:verdict` (rate and upkeep on
    /// `2^-16` of a bit a place; `F` founded, `X` failed, `.` read on), for founding's span.
    pub trials: String,
    /// A slot's price scaled by the stores' fill (`decide`).
    pub upkeep_by_fill: bool,
    /// The face's exponent by reach stepped on its logarithm (`step_ratio`); off, on itself (`step`), where it can cross zero.
    pub log_face: bool,
    /// Founding by the arena (the formal thread's record of December 6, §4): every standing contact extended by one source is a
    /// candidate with a share, the trials are drawn by share, a trial's share is multiplied by two to its saving's bits on the lap,
    /// fixed share keeps every candidate above a floor, and a trial is founded when its cumulative saving passes its description and
    /// the switch's bits (`Level::arena_lap`). Off, by the fixed odds and each contact's balance.
    pub arena: bool,
    pub pool: Vec<Candidate>,
    /// Under the arena, a part that rests keeps its sites (the formal thread's correction to §4g): it leaves the section, its sites
    /// stay in the stores unread, their claims fading (`fade`) until contention takes them, and it waits here with its exponents; a
    /// part drawn again within the stamp's 256 laps returns as itself and finds its sites where it left them. Off, rest empties them.
    pub keep_rested: bool,
    pub dormant: Vec<Contact>,
    /// The still read (the formal thread's answer of December 6, 12:06 UTC): a second read form with its own exponents and opening
    /// mass, the held rows' own form, which learns on every `still`-th section read with no deposit and reads the held rows and the
    /// writer; the deposit read keeps its own. 0: one form. `other_face` holds the form not in use.
    pub still: u32,
    pub other_face: Option<Box<FaceForm>>,
    pub founded: u32,
    pub rested: u32,
    /// Level 1, over the particles this level closes (empty of contacts unless given).
    pub upper: crate::upper::Upper,
    /// A standing contact whose saving left out is negative rests (read beside the level where only a better trial displaces one).
    pub rest_by_balance: bool,
    /// The room's price: what the face's code would rise by, in `2^-FACE_BITS` of a bit a place, if every slot of the stores were
    /// taken from it; a contact holding a share of the slots is charged that share of it (`Contact::held`, `total`). None: no charge.
    pub room_price: Option<i64>,
    /// The slots of every ring's store together.
    pub total: u64,
    /// The particles (the last two closed, the open one) stand in the trials' pool beside the units behind and the locked ring.
    pub particles: bool,
    /// Trials extend every standing contact alike, not the best saving most often.
    pub even: bool,
    /// Founding and rest decided by each contact's balance once it stands clear of its spread (`Contact::clear`), a trial staying
    /// a trial until it does, and one rest a lap (the law); off, by the lap's reading alone (founding's first form, December 5).
    pub by_balance: bool,
    /// The face's own exponent on each ring, read by the place's reach (`REACH`), and its running square: the face is
    /// `z(r) = F_k(reach) sum_c w_c ell_c(r)`, so the face is as sure as the evidence that holds the place, read by how deep it
    /// reaches (the law, December 5, §23: held code 0.026 lower at a fixed structure, where one such exponent a ring, not read by
    /// reach, moved it by nothing). Off (`by_reach`), `F` is one and never stepped.
    pub face_w: [[i32; REACH]; DIGITS],
    pub face_g2: [[u64; REACH]; DIGITS],
    /// The face exponents' charges where their step is the collision.
    pub face_p: [[i64; REACH]; DIGITS],
    /// Each exponent's step is the collision of a reading with its store (`collide`; the formal thread's record of December 6,
    /// §3a): the store holds a mass and a charge, both leaking on the shared clock, and the card's walkers are fused by adding
    /// their charges and masses with the shared start counted once (`CardLevel::section`). Off, the step over the running root
    /// square (`step`) and the mean of the walkers' places.
    pub fuse: bool,
    /// Each site of a contact that extends another opens at the parent site's law (`parent_opened`); off, at the uniform one.
    pub parent_open: bool,
    /// The opening's mass on each ring (on `2^-16`), and where `parent_learn`, its logarithm stepped by the face's code (the formal
    /// thread's record of December 6, §4c): the lap's covector `g = -theta (pi_y - sum_x face(x) pi_x)` summed over the places read
    /// through the ring's parent-opened sites, and its square, met by the collision step on a mass leaked as an exponent's is.
    pub parent_g: [u64; DIGITS],
    pub parent_learn: bool,
    /// The opening's mass read from the counts instead (the formal thread's record of December 6, §4e): on each ring, over its
    /// standing parent-opened sites as each passes 16 and 64 counts, `X_s = sum_x (n_x/W - q_x)^2 / q_x` against the parent's law and
    /// `v_s = 1/W`; `A = sum X_s/(K - 1)`, `V = sum v_s`, `n` the sites, and `G = (n - A)/(A - V)` at the section's end, since
    /// `E[X_s]/(K - 1) = (1 + v_s G)/(1 + G)` under a family spread `G`. Sums on `2^-16`.
    pub parent_counts: bool,
    /// A site's claim at contention faded by its idle laps (`Sites::make_at`, `site_fades`); off, its charge as it stands. Each
    /// deposit stamps its site with the lap.
    pub fade: bool,
    pub fades: Vec<u64>,
    pub gc: [[u64; 3]; DIGITS],
    pub parent_m: [u64; DIGITS],
    pub g_sum: [i64; DIGITS],
    pub g_sq: [u64; DIGITS],
    /// Fresh stores open at their family's barycentre with mass one over its spread (`family`); off, at their own place with one nat a
    /// unit squared.
    pub family_open: bool,
    /// The collision's constants, and the section's clock: the place's tick and the tick it ends at, where every reading is
    /// leaked to (`open_section`).
    pub leak: Leak,
    pub tick: u64,
    pub horizon: u64,
    pub by_reach: bool,
    /// The face's own exponent, one a ring, not read by reach (an arm that tells the reach from the scale it carries).
    pub face_alone: bool,
    /// Each contact read by what it adds over the contact it extends (`Level::references`): its term is
    /// `w_c (ell_c(r) - ell_ref(c)(r))` where the contact it extends holds the place, else its whole ratio (the law, December 5,
    /// §27: held code 0.05 lower at a fixed structure and half the face's mass on octets that are no text after plain text). Off,
    /// every contact's whole ratio, which counts the evidence of the contacts it contains again.
    pub by_gain: bool,
    /// Founding's credit shared by a place's reading tips (the formal record of December 6, §4k): the tips are the parts, standing
    /// or on trial, whose sites hold the place and none of whose descendants (by `references`) holds it, and each takes the
    /// two-point Shapley share of what the tips save together (`group_shares`) in place of its saving left out; a trial takes
    /// its parent's place among the standing tips. Ancestors keep their saving left out. Every part's credit is read at the places
    /// of leave-one-out (a trial's in the measured half), so the trials' rate is over those places (the caller's `measured`).
    /// Off, every part's saving left out, and a trial's saving at every measured place.
    pub group: bool,
    /// Transport in place of loss: a site's fill passes what it releases to the site of the contact it extends at the same
    /// place, and a site founded here is seeded from that site's counts, taken from it (`PRIOR`'s eighth of each count). Off,
    /// a fill's release and a new site's floor are as before (December 5, the formal thread's `HNN/CrossingsAndFolds`).
    pub transport: bool,
    /// The lap's flow of charge: deposited, passed up, released with no site above to take it, refused by a full site above,
    /// seeded down (the census of the transport; emptied by the caller; the displaced sites' charge is the stores' own).
    pub flow: [u64; 5],
    /// The row's own charge (`set_cycle`): a read that does not deposit (the held rows, a prompt, her writes, a ruler's read)
    /// charges the sites of the row it reads, and each site it reads adds them to the stores' counts; `open_cycle` releases them
    /// where a row starts. The deposit a learning read makes at every place, held for the row's cycle, without a step.
    pub cycle: Option<Vec<Sites>>,
    /// [definition] **The release by the balance owed** (`owed_pick`): the writer releases each ring's digit by what her own state
    /// owes at the row's site, not at its clocks' phases. Off, the clocks (`Clocks`).
    pub release_owed: bool,
}

/// The face's step on one exponent: its receipt moment `g = sum_r t_r ell_r` over the running root square of that moment, at a rate
/// of `2^-8`, the square leaking `2^-12` a use (the premise read's rule). Both are rates by number: a defect of the precision law
/// and of gap 3 (rates as stores), kept because three forms of the patch solve from the moments read worse on the premise diet
/// (docs/THE_LEVEL.md, the step).
/// [definition] The same step taken on a ratio's logarithm (the formal thread's answer of December 6, 14:03 UTC): the face's exponent
/// by reach `F` is a scale, a ratio, whose coordinate is `phi = ln F`; its covector is `F g`, its root square is held in `g2`, and
/// `F` moves to `F (2 + dphi)/(2 - dphi)` (the Cayley ratio: `e^dphi` to second order, positive for `|dphi| < 2`, which the root
/// square's move keeps under a quarter, and a step of `x` then `-x` returns `F` exactly up to its rounding toward zero), so it never
/// reaches zero nor crosses it, and the sign the pair `(F, w)` could trade across zero (`z = F sum w ell` is even in the pair) is
/// carried by the contacts' exponents alone.
pub fn step_ratio(w: &mut i32, g2: &mut u64, g: i64) {
    let f = i64::from(*w);
    let dp = root_square(g2, (f * g) >> FACE_BITS);
    *w = (f * (2 * ONE + dp) / (2 * ONE - dp)).clamp(-16 * ONE, 16 * ONE) as i32;
}

pub fn step(w: &mut i32, g2: &mut u64, g: i64) {
    let dw = root_square(g2, g);
    *w = (i64::from(*w) + dw).clamp(-16 * ONE, 16 * ONE) as i32;
}

/// The root square's move for the receipt moment `g`, its running square leaked into `g2`.
fn root_square(g2: &mut u64, g: i64) -> i64 {
    let gq = g >> 4;
    *g2 = *g2 - (*g2 >> 12) + (gq * gq) as u64;
    let s = (*g2).isqrt() as i64 + 16;
    ((g << 12) / s) >> 2
}

/// The leak of a store's mass and charge a tick of the shared clock, one tick a place: `lambda = 1 - 2^-LEAK_BITS`. Carried over
/// from the root-square step's leak a use (`step`); a rate by number, a defect of gap 3 (rates as stores) until the formal thread
/// derives it.
pub const LEAK_BITS: u32 = 12;

/// `lambda^(2^i)` is held for `i` under this; a longer stretch leaks every unit of the word.
pub const LEAK_POWERS: usize = 20;

/// The mass's bound: the charge `M theta` stays a signed word with the place bounded by `BOUND` units.
const BOUND: i64 = 16;

/// [definition] The collision's constants (the formal thread's record of December 6, §3a): `ln 2` in `2^-64` (a reading's mass in
/// bits is `ln 2 g^2`, `g` its receipt), the opening mass (one nat a unit squared: `2^32 / ln 2` on the mass's grain, the square
/// of the receipt's `2^-16`), the mass's bound (`BOUND`), and the leak's powers `lambda^(2^i)` in `2^-64`, each the square of the
/// last (the card reads the same words).
#[derive(Clone, Copy, Debug)]
#[repr(C)]
pub struct Leak {
    pub ln2: u64,
    pub open: u64,
    pub cap: u64,
    pub pow: [u64; LEAK_POWERS],
}

impl Default for Leak {
    fn default() -> Self {
        Self::new()
    }
}

impl Leak {
    pub fn new() -> Leak {
        Self::with(LEAK_BITS)
    }

    /// The constants with the leak `2^-bits` a tick (the leak's read beside `LEAK_BITS`).
    pub fn with(bits: u32) -> Leak {
        let mut pow = [0u64; LEAK_POWERS];
        pow[0] = u64::MAX - (u64::MAX >> bits);
        for i in 1..LEAK_POWERS {
            pow[i] = mulhi(pow[i - 1], pow[i - 1]);
        }
        let open = ((1u128 << (2 * FACE_BITS + u64::BITS)) / u128::from(LN2)) as u64;
        Leak { ln2: LN2, open, cap: (i64::MAX / BOUND) as u64, pow }
    }

    /// `lambda^k` in `2^-64`: the powers of the set digits of `k`, multiplied from the lowest; `None` for `k = 0` (one, above
    /// the word).
    pub fn lambda(&self, k: u64) -> Option<u64> {
        if k >> LEAK_POWERS != 0 {
            return Some(0);
        }
        let mut f = None;
        for (i, &p) in self.pow.iter().enumerate() {
            if k >> i & 1 == 1 {
                f = Some(f.map_or(p, |a| mulhi(a, p)));
            }
        }
        f
    }

    /// `x lambda^k` for the factor `f = lambda(k)`; a signed word by its magnitude.
    pub fn by(x: u64, f: Option<u64>) -> u64 {
        f.map_or(x, |f| mulhi(x, f))
    }

    pub fn by_signed(x: i64, f: Option<u64>) -> i64 {
        let a = Self::by(x.unsigned_abs(), f) as i64;
        if x < 0 { -a } else { a }
    }
}

/// The place a store's charge and mass hold, `theta = P / M` on the face's grain, bounded by `BOUND` units.
pub fn place_of(p: i64, m: u64) -> i32 {
    ((i128::from(p) << FACE_BITS) / i128::from(m.max(1))).clamp(-i128::from(BOUND * ONE), i128::from(BOUND * ONE)) as i32
}

/// [definition] The collision of one reading with an exponent's store (the formal thread's record of December 6, §3a, Lean
/// `step_is_receipt_over_mass`, `fused_blocks_are_one_walker`). The reading carries the receipt `g` (in `2^-16` of a bit a unit of
/// the exponent, `g = sum_r t_r ell_r`, the code's descent: the record's receipt with its sign turned) and the mass `m = ln 2 g^2`
/// (on `2^-32`): a spring whose least lies at `theta + g/m`. It meets the store's mass `M` and charge `P = M theta`:
/// `P <- P + m theta + g`, `M <- M + m`, so the place moves by `g / (M + m)`, the receipt over the mass, with no root square and no
/// rate. The store and the reading are both held leaked to the section's end, `f = lambda^(T - t)`
/// for a reading at tick `t`: the common factor leaves the place as it is, the leak acts on the start and every reading alike, and
/// a sum of readings is a sum of words, the same in any order.
pub fn collide(w: &mut i32, m: &mut u64, p: &mut i64, g: i64, f: Option<u64>, ln2: u64) {
    let mq = mulhi((g * g) as u64, ln2);
    let dp = ((i128::from(mq) * i128::from(*w)) >> FACE_BITS) as i64 + (g << FACE_BITS);
    *m = m.wrapping_add(Leak::by(mq, f));
    *p = p.wrapping_add(Leak::by_signed(dp, f));
    *w = place_of(*p, *m);
}

/// [definition] A store at a section's start: one with no mass opens at one nat a unit squared, its place as it stands; its mass
/// at the start is kept between the opening's and the bound (an untouched store's place stays and its mass rests at the opening,
/// `agent-inferred`: the prior's spread does not leak), the charge scaled with it so the place holds; then mass and charge are
/// held leaked to the section's end `T`, and its place is read from them.
/// `fresh`: where its family names one, the place and mass a store with no mass opens at (`family`); the floor at the opening is
/// kept for stores that had mass.
pub fn open_store(w: &mut i32, m: &mut u64, p: &mut i64, f: Option<u64>, lk: &Leak, fresh: Option<(i32, u64)>) {
    let floor = if *m == 0 {
        let (w0, g) = fresh.unwrap_or((*w, lk.open));
        (*w, *m) = (w0, g);
        *p = ((i128::from(g) * i128::from(w0)) >> FACE_BITS) as i64;
        g.min(lk.open)
    } else {
        lk.open
    };
    let to = (*m).clamp(floor, lk.cap);
    if to != *m {
        *p = (i128::from(*p) * i128::from(to) / i128::from(*m)) as i64;
        *m = to;
    }
    *m = Leak::by(*m, f);
    *p = Leak::by_signed(*p, f);
    *w = place_of(*p, *m);
}

/// [definition] A family's opening (the formal thread's record of December 6, §3c and §3e): its members' barycentre at their own
/// masses, and their spread about it less their noise (a member's noise is one over its mass in nats). A fresh store opens at the
/// barycentre with mass `1/(sigma^2 + 1/M)`, `M` the barycentre's own mass (its members' sum): a new member's predictive spread is
/// the family's plus the barycentre's uncertainty, in series (`opening_in_series`). It is `1/sigma^2` where the family is well read,
/// least for the face's expected code over a fresh exponent's first lap (`trial_cost_stationary`), and `M` where no spread is named.
/// `None` under two members.
pub fn family(members: &[(i32, u64)], lk: &Leak) -> Option<(i32, u64)> {
    let ms: Vec<(i32, u64)> = members.iter().copied().filter(|&(_, m)| m > 0).collect();
    if ms.len() < 2 {
        return None;
    }
    let total: u128 = ms.iter().map(|&(_, m)| u128::from(m)).sum();
    let bar = (ms.iter().map(|&(w, m)| i128::from(w) * i128::from(m)).sum::<i128>() / total as i128) as i32;
    let spread = ms.iter().map(|&(w, m)| u128::from(m) * (i128::from(w) - i128::from(bar)).unsigned_abs().pow(2)).sum::<u128>() / total;
    // the members' noise at their masses, on the place's grain squared: n / total in nats, 2^64 / (M ln 2) a member
    let noise = ((((ms.len() as u128) << u64::BITS) / total) << u64::BITS) / u128::from(lk.ln2);
    let var = spread.saturating_sub(noise);
    // the barycentre's own uncertainty, one over its mass in nats, on the same grain
    let bar_noise = (((1u128 << u64::BITS) / total) << u64::BITS) / u128::from(lk.ln2);
    let mass = (u128::from(lk.open) << (2 * FACE_BITS)) / (var + bar_noise).max(1);
    Some((bar, u64::try_from(mass).unwrap_or(lk.cap).clamp(1, lk.cap)))
}

/// The face of one ring at one place: each open site's exponentiated sum, their total, and the code of the arrived site.
pub(crate) fn face(z: &[i64], open: u16, e: &mut [u64]) -> u64 {
    let zm = (0..z.len()).filter(|&r| open >> r & 1 == 1).map(|r| z[r]).max().unwrap_or(0);
    let mut s = 0u64;
    for r in 0..z.len() {
        e[r] = if open >> r & 1 == 1 { ex(z[r] - zm).max(1) } else { 0 };
        s += e[r];
    }
    s
}

pub(crate) fn code(s: u64, e: u64) -> i64 {
    lg(s) - lg(e.max(1))
}

impl Level {
    /// A level holding the empty ring alone (the unit's own frequency), the only ring by command, with stores of `2^room` slots.
    pub fn new(room: u32, founding: bool) -> Level {
        let mut l = Level {
            sites: (0..DIGITS).map(|k| Sites::new(k, room)).collect(),
            contacts: Vec::new(),
            next_uid: 1,
            lap: 0,
            failed: HashMap::new(),
            navigators: false,
            landmarks: vec![0; usize::from(u8::MAX) + 1],
            nav_spread: Vec::new(),
            owed: std::collections::BTreeMap::new(),
            founding,
            events: Vec::new(),
            trials: String::new(),
            upkeep_by_fill: false,
            log_face: false,
            arena: false,
            pool: Vec::new(),
            keep_rested: false,
            dormant: Vec::new(),
            still: 0,
            other_face: None,
            founded: 0,
            rested: 0,
            upper: crate::upper::Upper::new(room.min(20)),
            rest_by_balance: true,
            room_price: Some(ROOM_PRICE),
            total: 0,
            particles: false,
            even: false,
            by_balance: true,
            face_w: [[ONE as i32; REACH]; DIGITS],
            face_g2: [[0; REACH]; DIGITS],
            face_p: [[0; REACH]; DIGITS],
            fuse: false,
            parent_open: false,
            parent_g: [u64::from(PARENT_MASS) << FACE_BITS; DIGITS],
            parent_learn: false,
            parent_counts: false,
            fade: false,
            fades: site_fades(),
            gc: [[0; 3]; DIGITS],
            parent_m: [1 << (2 * FACE_BITS); DIGITS],
            g_sum: [0; DIGITS],
            g_sq: [0; DIGITS],
            family_open: false,
            leak: Leak::new(),
            tick: 0,
            horizon: 0,
            by_reach: true,
            face_alone: false,
            by_gain: true,
            group: false,
            transport: false,
            flow: [0; 5],
            cycle: None,
            release_owed: false,
        };
        l.add(0, true, ONE as i32);
        l
    }

    pub fn add(&mut self, mask: u32, standing: bool, w0: i32) {
        self.add_with(mask, Navigator::default(), None, standing, w0);
    }

    /// A contact reading `mask`, and the navigator `nav` where the mask reads `NAV`.
    pub fn add_with(&mut self, mask: u32, nav: Navigator, nav2: Option<Navigator>, standing: bool, w0: i32) {
        // a contact's id keys its sites and names them for the purge, so it is never one a living contact holds: past 2^16 contacts
        // the ids wrap, and a trial given a standing contact's id shared its sites and emptied them when it died (L0Y, December 5)
        let mut uid = self.next_uid;
        while self.contacts.iter().chain(&self.dormant).any(|c| c.uid == uid) {
            uid = uid.wrapping_add(1).max(1);
        }
        self.next_uid = uid.wrapping_add(1).max(1);
        self.contacts.push(Contact {
            uid,
            mask,
            seed: mix(0xABCD_EF01_2345_6789, u64::from(mask).wrapping_add(u64::from(uid) * 0x1_0000_0000_0001)),
            w: [[w0; BUCKETS]; DIGITS],
            g2: [[0; BUCKETS]; DIGITS],
            standing,
            born: self.lap,
            save: 0,
            loo: 0,
            rate: 0,
            ever: standing,
            held: 0,
            laps: 0,
            sum: 0,
            sq: 0,
            other: None,
            nav,
            nav2,
            wp: [[0; BUCKETS]; DIGITS],
            bank: 0,
        });
    }

    /// One place: the face reads the unit `u` ring by ring and, where `read.learn`, steps and charges every store it reached.
    /// Returns the place's news in `2^-FACE_BITS` of a bit.
    /// A section of `horizon` places opens (where the step is the collision): the clock set to its first tick, and every store
    /// opened and leaked to the section's end (`open_store`).
    pub fn open_section(&mut self, horizon: u64) {
        self.tick = 0;
        self.horizon = horizon;
        if !self.fuse {
            return;
        }
        let lk = self.leak;
        let f = lk.lambda(horizon);
        // each ring's families, where fresh stores open at their members' barycentre (`family_open`)
        let mut fam = [[None; 2]; DIGITS];
        if self.family_open {
            for (k, fk) in fam.iter_mut().enumerate() {
                let members: Vec<(i32, u64)> = self.contacts.iter().flat_map(|c| (0..BUCKETS).map(move |b| (c.w[k][b], c.g2[k][b]))).collect();
                let faces: Vec<(i32, u64)> = (0..REACH).map(|r| (self.face_w[k][r], self.face_g2[k][r])).collect();
                *fk = [family(&members, &lk), family(&faces, &lk)];
            }
        }
        for c in &mut self.contacts {
            for (k, fk) in fam.iter().enumerate() {
                for b in 0..BUCKETS {
                    open_store(&mut c.w[k][b], &mut c.g2[k][b], &mut c.wp[k][b], f, &lk, fk[0]);
                }
            }
        }
        for (k, fk) in fam.iter().enumerate() {
            for r in 0..REACH {
                open_store(&mut self.face_w[k][r], &mut self.face_g2[k][r], &mut self.face_p[k][r], f, &lk, fk[1]);
            }
        }
    }

    /// A section closes (where the opening's mass is read): each ring's mass on the logarithm of `G` leaks over the section's ticks and
    /// meets the section's squared covectors, and `ln G` takes the collision step `-sum g / M`, applied to `G` as a power of two (the
    /// formal thread's record of December 6, §4c). The section's sums are emptied.
    pub fn close_section(&mut self, horizon: u64) {
        if self.parent_open && self.parent_counts {
            for k in 0..DIGITS {
                let [a, v, n] = self.gc[k];
                if n > 0 {
                    // G = (n - A)/(A - V) on 2^-16; no spread past the noise, the largest G; none past the sites, the least
                    self.parent_g[k] = if a <= v {
                        u64::from(u32::MAX)
                    } else if n <= a {
                        1
                    } else {
                        (((u128::from(n - a)) << FACE_BITS) / u128::from(a - v)).clamp(1, u128::from(u32::MAX)) as u64
                    };
                }
                self.gc[k] = [0; 3];
            }
        }
        if !(self.parent_open && self.parent_learn) {
            return;
        }
        let f = self.leak.lambda(horizon);
        for k in 0..DIGITS {
            self.parent_m[k] = Leak::by(self.parent_m[k], f).saturating_add(self.g_sq[k]).max(1);
            // the step in nats on 2^-16, then in bits: -sum g 2^32 / M, times 1 / ln 2
            let du = -(i128::from(self.g_sum[k]) << (2 * FACE_BITS)) / i128::from(self.parent_m[k]);
            let db = ((du << u64::BITS) / i128::from(self.leak.ln2)) as i64;
            let g = u128::from(self.parent_g[k]);
            let next = if db <= 0 {
                (g * u128::from(ex(db))) >> crate::word::EX_PLACES
            } else {
                (g << crate::word::EX_PLACES) / u128::from(ex(-db).max(1))
            };
            self.parent_g[k] = (next as u64).clamp(1, u64::from(u32::MAX));
            (self.g_sum[k], self.g_sq[k]) = (0, 0);
        }
    }

    /// Every exponent's store emptied, its place kept: a state learned by one step read by the other (the root square's running
    /// squares are not masses), the stores open afresh at the next section.
    pub fn reopen_stores(&mut self) {
        for c in &mut self.contacts {
            (c.g2, c.wp) = ([[0; BUCKETS]; DIGITS], [[0; BUCKETS]; DIGITS]);
        }
        (self.face_g2, self.face_p) = ([[0; REACH]; DIGITS], [[0; REACH]; DIGITS]);
    }

    /// The contact each contact extends: the deepest standing contact whose sources are a proper part of its own (the lowest index
    /// on a tie), none for the contact of no sources. Read where `by_gain`.
    /// [definition] The face's gauge fixed once a section, after the walkers' exponents are merged (where `log_face`) (the formal thread's answer of December 6, 14:03 UTC): `z = F sum w ell`
    /// keeps one flat direction, `(F, w) -> (a F, w / a)`, along which the step on `ln F` and the contacts' steps on `w` drift (at one
    /// fixed structure the face's `F` fell to 0.005-0.1 past reach three while the contacts' `w` rose to their bound of 16). On each
    /// ring the standing contacts' exponents are divided by their mean size (over the charge octaves a step has reached) and every
    /// reach's `F` multiplied by it, so the face is unchanged; each exponent's running square, held in its own units, takes the
    /// factor's square, and `F`'s (held on `ln F`) none. A reach not yet reached opens at the nearest reached reach's `F`.
    pub fn fix_gauge(&mut self) {
        for k in 0..DIGITS {
            let (mut sum, mut n) = (0i128, 0i128);
            for c in self.contacts.iter().filter(|c| c.standing) {
                for b in 0..BUCKETS {
                    if c.g2[k][b] > 0 {
                        sum += i128::from(c.w[k][b]).abs();
                        n += 1;
                    }
                }
            }
            if n == 0 || sum == 0 {
                continue;
            }
            let a = (sum / n).max(1);
            let one = i128::from(ONE);
            for c in &mut self.contacts {
                for b in 0..BUCKETS {
                    c.w[k][b] = (i128::from(c.w[k][b]) * one / a) as i32;
                    c.g2[k][b] = (u128::from(c.g2[k][b]) * (a * a) as u128 / (one * one) as u128).min(u128::from(u64::MAX)) as u64;
                }
            }
            for r in 0..REACH {
                self.face_w[k][r] = (i128::from(self.face_w[k][r]) * a / one).clamp(-16 * one, 16 * one) as i32;
            }
            // a reach no step has reached opens at the nearest reached one below it (above, where none is below), not at the
            // gauge's running product
            let reached: Vec<usize> = (0..REACH).filter(|&r| self.face_g2[k][r] > 0).collect();
            if let (Some(&lo), false) = (reached.first(), reached.is_empty()) {
                for r in 0..REACH {
                    if self.face_g2[k][r] == 0 {
                        let near = reached.iter().copied().filter(|&q| q < r).last().unwrap_or(lo);
                        self.face_w[k][r] = self.face_w[k][near];
                    }
                }
            }
        }
    }

    /// The read forms exchanged: every contact's exponents and the face's with their other form, and the opening's mass with its
    /// own; a form not yet held opens at the one in use. Twice is none.
    pub fn swap_forms(&mut self) {
        for c in &mut self.contacts {
            let mine = Exponents { w: c.w, g2: c.g2, wp: c.wp };
            let other = c.other.take().map_or_else(|| mine.clone(), |b| *b);
            (c.w, c.g2, c.wp) = (other.w, other.g2, other.wp);
            c.other = Some(Box::new(mine));
        }
        let mine = FaceForm { w: self.face_w, g2: self.face_g2, p: self.face_p, parent_g: self.parent_g, parent_m: self.parent_m };
        let other = self.other_face.take().map_or_else(|| mine.clone(), |b| *b);
        (self.face_w, self.face_g2, self.face_p, self.parent_g, self.parent_m) = (other.w, other.g2, other.p, other.parent_g, other.parent_m);
        self.other_face = Some(Box::new(mine));
    }

    pub fn references(&self) -> Vec<Option<usize>> {
        let n = self.contacts.len();
        (0..n)
            .map(|i| {
                let mi = self.contacts[i].mask;
                (0..n)
                    .filter(|&j| j != i && self.contacts[j].standing && self.contacts[j].mask & !mi == 0 && self.contacts[j].mask != mi)
                    .filter(|&j| {
                        // a navigator's reader extends only one whose navigators it reads too
                        let (cj, ci) = (&self.contacts[j], &self.contacts[i]);
                        let reads = |n: &Navigator| ci.nav == *n || ci.nav2 == Some(*n);
                        cj.mask & NAV == 0 || (reads(&cj.nav) && cj.nav2.is_none_or(|n| reads(&n)))
                    })
                    .max_by_key(|&j| (self.contacts[j].mask.count_ones(), std::cmp::Reverse(j)))
            })
            .collect()
    }

    pub fn place(&mut self, hist: &History, u: u8, read: Read) -> i64 {
        // the shared clock: this place's reading leaked to the section's end
        let lf = self.leak.lambda(self.horizon.saturating_sub(self.tick));
        let ln2 = self.leak.ln2;
        self.tick += 1;
        let n = self.contacts.len();
        let d = word(u);
        let lock = locked(hist);
        let hr: Vec<Option<u64>> = self.contacts.iter().map(|c| contact_hash(c.seed, c.mask, hist, lock, nav_units(c, hist))).collect();
        let mut news = 0i64;
        let mut pre = PRE0;
        let mut slot = vec![usize::MAX; n];
        let mut key = vec![0u64; n];
        let mut bk = vec![0usize; n];
        let mut ell = vec![[0i64; 9]; n];
        let refs = if self.by_gain || self.transport || self.parent_open || self.group { self.references() } else { vec![None; n] };
        let mut snap = vec![[0u32; 16]; n];
        for k in 0..DIGITS {
            let m = RINGS[k] as usize;
            let open = open_sites(k, &d[..k]);
            let tk = d[k] as usize;
            for i in 0..n {
                slot[i] = usize::MAX;
                if !read.learn && !self.contacts[i].standing {
                    continue;
                }
                let Some(h) = hr[i] else { continue };
                key[i] = digit_key(h, pre, k);
                let mut cnt = [0u32; 16];
                if let Some(s) = self.sites[k].find(key[i], self.contacts[i].uid) {
                    slot[i] = s;
                    for (r, c) in cnt.iter_mut().enumerate().take(m) {
                        *c = self.sites[k].count(s, r);
                    }
                }
                if !read.learn {
                    slot[i] = self.cycle_read(k, key[i], self.contacts[i].uid, &mut cnt, slot[i]);
                }
                if slot[i] != usize::MAX {
                    let tot: u32 = cnt[..m].iter().sum();
                    let lt = lg(u64::from(PRIOR * tot + m as u32));
                    for r in 0..m {
                        ell[i][r] = lg(u64::from(PRIOR * cnt[r] + 1)) - lt;
                        snap[i][r] = cnt[r];
                    }
                    bk[i] = bucket(tot);
                }
            }
            // where a contact extends another that holds the place, its site opens at the parent's law
            if self.parent_open {
                for i in 0..n {
                    if let Some(j) = refs[i] {
                        if slot[i] != usize::MAX && slot[j] != usize::MAX {
                            let o = parent_opened(&snap[i][..m], &snap[j][..m], self.parent_g[k]);
                            ell[i][..m].copy_from_slice(&o[..m]);
                        }
                    }
                }
            }
            // each contact by what it adds over the contact it extends, where that contact holds the place
            let whole = ell.clone();
            for i in 0..n {
                if let Some(j) = refs[i].filter(|_| self.by_gain) {
                    if slot[i] != usize::MAX && slot[j] != usize::MAX {
                        for r in 0..m {
                            ell[i][r] = whole[i][r] - whole[j][r];
                        }
                    }
                }
            }
            let mut zraw = [0i64; 9];
            for i in 0..n {
                if self.contacts[i].standing && slot[i] != usize::MAX {
                    let w = i64::from(self.contacts[i].w[k][bk[i]]);
                    for r in 0..m {
                        zraw[r] += w * ell[i][r];
                    }
                }
            }
            // the place's reach on this ring and the face's exponent there
            let reach = (0..n)
                .filter(|&i| self.contacts[i].standing && slot[i] != usize::MAX)
                .map(|i| self.contacts[i].mask.count_ones() as usize)
                .max()
                .unwrap_or(0)
                .min(REACH - 1);
            let reach = if self.face_alone { 0 } else { reach };
            let on = self.by_reach;
            let f = i64::from(self.face_w[k][reach]);
            let sc = |v: i64| if on { (v * f) >> FACE_BITS } else { v };
            let z: Vec<i64> = zraw[..m].iter().map(|&v| sc(v >> FACE_BITS)).collect();
            let mut e = [0u64; 9];
            let s = face(&z, open, &mut e);
            let here = code(s, e[tk]);
            news += here;
            if read.learn {
                // p and the receipt t = q - p, in 2^-16
                let p: Vec<i64> = (0..m).map(|r| ((e[r] << FACE_BITS) / s) as i64).collect();
                // the opening's mass read from the counts: each standing parent-opened site as it passes 16 and 64 counts
                if self.parent_open && self.parent_counts {
                    for i in 0..n {
                        let Some(j) = refs[i] else { continue };
                        if !self.contacts[i].standing || slot[i] == usize::MAX || slot[j] == usize::MAX {
                            continue;
                        }
                        let x = spread_read(&snap[i][..m], &snap[j][..m]);
                        if let Some((xs, vs)) = x {
                            self.gc[k][0] += xs / (m as u64 - 1);
                            self.gc[k][1] += vs;
                            self.gc[k][2] += 1 << FACE_BITS;
                        }
                    }
                }
                // the opening's mass: the face's covector by its logarithm at this place. A standing parent-opened site enters the face
                // through its own term and, where `by_gain`, through each standing child's that holds the place, subtracted: its
                // coefficient is its exponent less its children's
                if self.parent_open && self.parent_learn {
                    let theta = |i: usize| sc(i64::from(self.contacts[i].w[k][bk[i]]));
                    let mut kappa: Vec<i64> = (0..n).map(|i| if self.contacts[i].standing && slot[i] != usize::MAX { theta(i) } else { 0 }).collect();
                    if self.by_gain {
                        for c in 0..n {
                            if let Some(i) = refs[c] {
                                if self.contacts[c].standing && slot[c] != usize::MAX && slot[i] != usize::MAX {
                                    kappa[i] -= theta(c);
                                }
                            }
                        }
                    }
                    let mut g = 0i64;
                    for i in 0..n {
                        let Some(j) = refs[i] else { continue };
                        if !self.contacts[i].standing || slot[i] == usize::MAX || slot[j] == usize::MAX {
                            continue;
                        }
                        let pi = parent_shares(&snap[i][..m], &snap[j][..m], self.parent_g[k]);
                        let mean: i64 = (0..m).map(|r| p[r] * pi[r]).sum::<i64>() >> FACE_BITS;
                        g -= (kappa[i] * (pi[tk] - mean)) >> FACE_BITS;
                    }
                    self.g_sum[k] += g;
                    self.g_sq[k] += (g * g) as u64;
                }
                let t: Vec<i64> = (0..m).map(|r| i64::from(r == tk) * ONE - p[r]).collect();
                let mut e2 = [0u64; 9];
                // founding's group credit (the formal record's §4k): the standing holders none of whose descendants holds the place
                // are its tips; `zn` is the face's sum with every tip's term taken out
                let hold: Vec<bool> = (0..n).map(|i| self.contacts[i].standing && slot[i] != usize::MAX).collect();
                let tv: Vec<[i64; 9]> = (0..n)
                    .map(|i| {
                        let w = i64::from(self.contacts[i].w[k][bk[i]]);
                        std::array::from_fn(|r| if slot[i] != usize::MAX { w * ell[i][r] } else { 0 })
                    })
                    .collect();
                let holds = |i: usize| hold[i];
                let term = |i: usize, r: usize| tv[i][r];
                let read_at = |zv: &[i64]| {
                    let mut e3 = [0u64; 9];
                    let z: Vec<i64> = zv[..m].iter().map(|&v| sc(v >> FACE_BITS)).collect();
                    let s3 = face(&z, open, &mut e3);
                    code(s3, e3[tk])
                };
                let mut tips = Vec::new();
                let mut tip = vec![false; n];
                let mut zn = [0i64; 9];
                let mut credit = vec![None; n];
                if self.group && read.loo {
                    let mut anc = vec![false; n];
                    for i in (0..n).filter(|&i| holds(i)) {
                        let mut a = refs[i];
                        while let Some(j) = a {
                            anc[j] = true;
                            a = refs[j];
                        }
                    }
                    tips = (0..n).filter(|&i| holds(i) && !anc[i]).collect();
                    for &i in &tips {
                        tip[i] = true;
                    }
                    zn[..m].copy_from_slice(&zraw[..m]);
                    for &i in &tips {
                        for r in 0..m {
                            zn[r] -= term(i, r);
                        }
                    }
                    // each standing tip's share, where two or more read the place (one tip's share is its saving left out)
                    if tips.len() >= 2 {
                        let none = read_at(&zn);
                        let x: Vec<i64> = tips
                            .iter()
                            .map(|&i| {
                                let (mut zl, mut za) = (zraw, zn);
                                for r in 0..m {
                                    zl[r] -= term(i, r);
                                    za[r] += term(i, r);
                                }
                                (read_at(&zl) - here) + (none - read_at(&za))
                            })
                            .collect();
                        for (&i, c) in tips.iter().zip(group_shares(none - here, &x, true)) {
                            credit[i] = Some(c);
                        }
                    }
                }
                if read.loo {
                    for i in 0..n {
                        if let Some(c) = credit[i] {
                            self.contacts[i].loo += c;
                            continue;
                        }
                        if self.contacts[i].standing && slot[i] != usize::MAX {
                            let w = i64::from(self.contacts[i].w[k][bk[i]]);
                            if w == 0 {
                                continue;
                            }
                            let z2: Vec<i64> = (0..m).map(|r| sc((zraw[r] - w * ell[i][r]) >> FACE_BITS)).collect();
                            let s2 = face(&z2, open, &mut e2);
                            self.contacts[i].loo += code(s2, e2[tk]) - here;
                        }
                    }
                }
                // trials beside the machine: each read with the standing face, saving measured, its own exponent stepped alone
                for i in 0..n {
                    if self.contacts[i].standing || slot[i] == usize::MAX {
                        continue;
                    }
                    let b = bk[i];
                    let w = i64::from(self.contacts[i].w[k][b]);
                    let z2: Vec<i64> = (0..m).map(|r| sc((zraw[r] + w * ell[i][r]) >> FACE_BITS)).collect();
                    let s2 = face(&z2, open, &mut e2);
                    if read.measure && read.loo && self.group {
                        // the trial among the tips: it takes the place of its nearest holding ancestor where that is a tip, and its
                        // share is read on the face with it put in
                        let here_t = code(s2, e2[tk]);
                        let mut a = refs[i];
                        while let Some(j) = a.filter(|&j| !holds(j)) {
                            a = refs[j];
                        }
                        let a = a.filter(|&j| tip[j]);
                        let mut znt = zn;
                        let mut zat = zraw;
                        for r in 0..m {
                            znt[r] += a.map_or(0, |j| term(j, r));
                            zat[r] += w * ell[i][r];
                        }
                        let none = read_at(&znt);
                        let mut za = znt;
                        for r in 0..m {
                            za[r] += w * ell[i][r];
                        }
                        // the trial's own reading first, then each standing tip's beside it
                        let mut x = vec![(here - here_t) + (none - read_at(&za))];
                        for &d in tips.iter().filter(|&&d| Some(d) != a) {
                            let (mut zl, mut za) = (zat, znt);
                            for r in 0..m {
                                zl[r] -= term(d, r);
                                za[r] += term(d, r);
                            }
                            x.push((read_at(&zl) - here_t) + (none - read_at(&za)));
                        }
                        self.contacts[i].save += group_shares(none - here_t, &x, false)[0];
                    } else if read.measure && !self.group {
                        self.contacts[i].save += here - code(s2, e2[tk]);
                    }
                    let p2: Vec<i64> = (0..m).map(|r| ((e2[r] << FACE_BITS) / s2) as i64).collect();
                    let g = sc((0..m).map(|r| (i64::from(r == tk) * ONE - p2[r]) * ell[i][r]).sum::<i64>() >> FACE_BITS);
                    let c = &mut self.contacts[i];
                    if self.fuse {
                        collide(&mut c.w[k][b], &mut c.g2[k][b], &mut c.wp[k][b], g, lf, ln2);
                    } else {
                        step(&mut c.w[k][b], &mut c.g2[k][b], g);
                    }
                }
                for i in 0..n {
                    if self.contacts[i].standing && slot[i] != usize::MAX {
                        let g = sc((0..m).map(|r| t[r] * ell[i][r]).sum::<i64>() >> FACE_BITS);
                        let b = bk[i];
                        let c = &mut self.contacts[i];
                        if self.fuse {
                            collide(&mut c.w[k][b], &mut c.g2[k][b], &mut c.wp[k][b], g, lf, ln2);
                        } else {
                            step(&mut c.w[k][b], &mut c.g2[k][b], g);
                        }
                    }
                }
                // the face's own exponent at this reach: its receipt moment over the contacts' sum
                if on {
                    let g: i64 = (0..m).map(|r| t[r] * (zraw[r] >> FACE_BITS)).sum::<i64>() >> FACE_BITS;
                    if self.fuse {
                        collide(&mut self.face_w[k][reach], &mut self.face_g2[k][reach], &mut self.face_p[k][reach], g, lf, ln2);
                    } else {
                        if self.log_face {
                            step_ratio(&mut self.face_w[k][reach], &mut self.face_g2[k][reach], g);
                        } else {
                            step(&mut self.face_w[k][reach], &mut self.face_g2[k][reach], g);
                        }
                    }
                }
                // deposition: every store the place reached, standing or on trial; a site not held is founded here
                if !read.deposit {
                } else if !self.transport {
                    for i in 0..n {
                        if hr[i].is_none() {
                            continue;
                        }
                        let o = if slot[i] != usize::MAX {
                            slot[i]
                        } else if self.fade {
                            self.sites[k].make_at(key[i], self.contacts[i].uid, self.lap as u8, Some(&self.fades))
                        } else {
                            self.sites[k].make(key[i], self.contacts[i].uid)
                        };
                        self.sites[k].deposit(o, tk);
                        if self.fade {
                            self.sites[k].stamp(o, self.lap as u8);
                        }
                    }
                } else {
                    // transport: the sites held deposit first, keeping what a fill releases
                    let mut released = vec![None; n];
                    for i in 0..n {
                        if hr[i].is_some() && slot[i] != usize::MAX {
                            released[i] = self.sites[k].deposit_released(slot[i], tk);
                            self.flow[0] += 1;
                        }
                    }
                    // what a fill released passes to the site of the contact it extends, where that holds the place
                    for i in 0..n {
                        let Some(rel) = released[i] else { continue };
                        let total: u64 = rel.iter().map(|&x| u64::from(x)).sum();
                        match refs[i].filter(|&j| slot[j] != usize::MAX) {
                            Some(j) => {
                                let over = self.sites[k].add_capped(slot[j], &rel);
                                self.flow[1] += total - over;
                                self.flow[3] += over;
                            }
                            None => self.flow[2] += total,
                        }
                    }
                    // a site founded here is seeded from the counts its extended contact's site held before this place's
                    // deposits, an eighth of each, taken from that site; then it takes its own arrival
                    for i in 0..n {
                        if hr[i].is_none() || slot[i] != usize::MAX {
                            continue;
                        }
                        let o = self.sites[k].make(key[i], self.contacts[i].uid);
                        if let Some(j) = refs[i].filter(|&j| slot[j] != usize::MAX) {
                            let want: [u32; 16] = std::array::from_fn(|q| snap[j][q] / PRIOR);
                            let got = self.sites[k].take(slot[j], &want);
                            self.sites[k].add_capped(o, &got);
                            self.flow[4] += got.iter().map(|&x| u64::from(x)).sum::<u64>();
                        }
                        self.sites[k].deposit(o, tk);
                        self.flow[0] += 1;
                    }
                }
            } else if self.cycle.is_some() {
                for i in 0..n {
                    if self.contacts[i].standing && hr[i].is_some() {
                        self.cycle_charge(k, key[i], self.contacts[i].uid, tk);
                    }
                }
            }
            pre = mix(pre, u64::from(d[k]) + 1);
        }
        news
    }

    /// The row's own charge of `2^room` sites a ring (`cycle`), or none where `room` is 0.
    pub fn set_cycle(&mut self, room: u32) {
        self.cycle = (room > 0).then(|| (0..DIGITS).map(|k| Sites::new(k, room)).collect());
    }

    /// A row starts: its own charge is released whole.
    pub fn open_cycle(&mut self) {
        for st in self.cycle.iter_mut().flatten() {
            st.words.fill(0);
        }
    }

    /// A contact's site in the row's own charge, its counts added to `cnt`; where the stores hold none (`slot` empty), its slot is
    /// counted past the stores' room, so the place reads it as held (the card's `cycle_read`).
    fn cycle_read(&self, k: usize, key: u64, uid: u16, cnt: &mut [u32; 16], slot: usize) -> usize {
        let Some(cy) = &self.cycle else { return slot };
        let Some(f) = cy[k].find(key, uid) else { return slot };
        for (r, c) in cnt.iter_mut().enumerate().take(cy[k].m) {
            *c += cy[k].count(f, r);
        }
        if slot == usize::MAX { (1usize << self.sites[k].room) + f } else { slot }
    }

    /// The arrived residue `r` deposited at a contact's site in the row's own charge, the site founded there where it stands nowhere.
    fn cycle_charge(&mut self, k: usize, key: u64, uid: u16, r: usize) {
        let Some(cy) = &mut self.cycle else { return };
        let f = match cy[k].find(key, uid) {
            Some(f) => f,
            None => cy[k].make(key, uid),
        };
        cy[k].deposit(f, r);
    }

    /// The end of a lap: rates read, trials founded where they save, the weakest standing ring rested where a trial outsaves it
    /// at capacity, the dead contacts' sites emptied, and the next trials proposed.
    pub fn end_lap(&mut self, measured: usize, loos: usize) {
        let mut held = vec![0u64; usize::from(u16::MAX) + 1];
        for s in &self.sites {
            s.held(&mut held);
        }
        for c in &mut self.contacts {
            c.held = held[c.uid as usize];
        }
        self.total = self.sites.iter().map(|s| 1u64 << s.room).sum();
        let dead = self.decide(measured, loos);
        for s in &mut self.sites {
            s.purge(&dead);
        }
    }

    /// A lap whose evidence founding does not take (the still read's, which deposits nothing: founding prices a part by what it saves
    /// while depositing): its savings dropped, the lap counted, no contact found, rested or dead.
    pub fn pass_lap(&mut self) -> Vec<bool> {
        self.lap += 1;
        for c in &mut self.contacts {
            (c.save, c.loo) = (0, 0);
        }
        vec![false; usize::from(u16::MAX) + 1]
    }

    /// The lap's decisions without the stores: which contacts found, rest or die. Returns the dead contacts by id, whose sites the
    /// holder of the stores empties (the CPU's in `end_lap`, the card's by its `purge`).
    pub fn decide(&mut self, measured: usize, loos: usize) -> Vec<bool> {
        self.lap += 1;
        // the trials' savings over the lap, whole (the arena's evidence), before the rates are read off them
        let lap_save: Vec<i64> = self.contacts.iter().map(|c| c.save).collect();
        for c in &mut self.contacts {
            c.rate = if c.standing { c.loo / loos.max(1) as i64 } else { c.save / measured.max(1) as i64 };
            c.loo = 0;
            c.save = 0;
        }
        if !self.founding {
            return vec![false; usize::from(u16::MAX) + 1];
        }
        if self.arena {
            let (price, total) = (self.room_price, self.total);
            let upkeep = move |held: u64| -> i64 {
                match price {
                    Some(p) if total > 0 => ((i128::from(p) * i128::from(held)) / i128::from(total)) as i64,
                    _ => 0,
                }
            };
            return self.arena_lap(&lap_save, measured, upkeep);
        }
        let mut cand: Vec<usize> = (0..self.contacts.len()).filter(|&i| !self.contacts[i].standing).collect();
        cand.sort_by_key(|&i| -self.contacts[i].rate);
        let mut dead = vec![false; usize::from(u16::MAX) + 1];
        let mut taken = 0;
        let lap = self.lap;
        // a contact's upkeep: the share of the stores' slots it holds, at the room's price (none where the price is not given)
        // where `upkeep_by_fill`, a slot's price is scaled by the stores' fill, the share of their slots the contacts hold: a free slot
        // displaces nothing, so it costs nothing until the stores are full (the formal thread's answer of December 6, 13:37 UTC)
        let held_all: u64 = if self.upkeep_by_fill { self.contacts.iter().map(|c| c.held).sum::<u64>().min(self.total) } else { self.total };
        let charge = move |held: u64, price: Option<i64>, total: u64| -> i64 {
            match price {
                Some(p) if total > 0 => ((i128::from(p) * i128::from(held) * i128::from(held_all)) / (i128::from(total) * i128::from(total))) as i64,
                _ => 0,
            }
        };
        let (price, total) = (self.room_price, self.total);
        if self.by_balance {
            return self.decide_by_balance(|held| charge(held, price, total));
        }
        // a standing contact whose saving fell under its upkeep costs the face more than it gives: it rests by its own balance
        // (with no price the upkeep is nothing: L0D against L0C, December 5)
        for c in &mut self.contacts {
            if self.rest_by_balance && c.standing && c.mask != 0 && c.born + 1 < lap && c.rate < charge(c.held, price, total) {
                self.events.push(format!("lap {lap} rests {} by its balance, saving {}", c.describe(), c.rate));
                c.standing = false;
                c.rate = i64::MIN;
                dead[c.uid as usize] = true;
                self.failed.insert(c.key(), lap);
                self.rested += 1;
            }
        }
        for &ci in &cand {
            let rate = self.contacts[ci].rate - charge(self.contacts[ci].held, price, total);
            let mut found = false;
            let nstand = self.contacts.iter().filter(|c| c.standing).count();
            // under capacity a trial that saves anything founds; at capacity it must pass the grain and out-save the weakest
            let bar = if nstand < CAPACITY { 0 } else { GRAIN };
            if taken < FOUND_MOST && rate > bar {
                if nstand < CAPACITY {
                    found = true;
                } else if let Some(wi) = (0..self.contacts.len())
                    .filter(|&i| self.contacts[i].standing && self.contacts[i].mask != 0 && self.contacts[i].born + 1 < lap)
                    .min_by_key(|&i| self.contacts[i].rate - charge(self.contacts[i].held, price, total))
                {
                    if rate > self.contacts[wi].rate - charge(self.contacts[wi].held, price, total) {
                        self.events.push(format!("lap {lap} rests {} saving {}", self.contacts[wi].describe(), self.contacts[wi].rate));
                        self.contacts[wi].standing = false;
                        self.contacts[wi].rate = i64::MIN;
                        dead[self.contacts[wi].uid as usize] = true;
                        self.failed.insert(self.contacts[wi].key(), lap);
                        self.rested += 1;
                        found = true;
                    }
                }
            }
            if found {
                taken += 1;
                self.founded += 1;
                self.events.push(format!("lap {lap} founds {} saving {rate}", self.contacts[ci].describe()));
                let c = &mut self.contacts[ci];
                c.standing = true;
                c.ever = true;
                c.born = lap;
            } else {
                dead[self.contacts[ci].uid as usize] = true;
                self.failed.insert(self.contacts[ci].key(), lap);
            }
        }
        self.contacts.retain(|c| c.standing);
        self.propose();
        dead
    }

    /// The lap's decisions by balance: each contact's net reading charged into its balance; the standing contact whose balance
    /// stands clear below nothing with the lowest mean rests (one a lap: a saving left out is read with every other contact
    /// standing); trials clear above nothing found, best mean first, as many as a lap founds; trials clear below nothing die; the
    /// rest stay trials, their sites kept.
    fn decide_by_balance(&mut self, upkeep: impl Fn(u64) -> i64) -> Vec<bool> {
        for c in &mut self.contacts {
            let r = c.rate - upkeep(c.held);
            c.laps += 1;
            c.sum += r;
            c.sq += r * r;
            if c.laps >= i64::from(FILL) {
                c.laps >>= 1;
                c.sum >>= 1;
                c.sq >>= 1;
            }
        }
        let lap = self.lap;
        let mut dead = vec![false; usize::from(u16::MAX) + 1];
        let rest = |l: &mut Level, dead: &mut [bool], i: usize, how: &str| {
            let c = &mut l.contacts[i];
            l.events.push(format!("lap {lap} rests {}{how}, balance {} over {} laps", c.describe(), c.mean(), c.laps));
            c.standing = false;
            dead[c.uid as usize] = true;
            l.failed.insert(c.key(), lap);
            l.rested += 1;
        };
        let restable = |c: &Contact| c.standing && c.mask != 0 && c.born + 1 < lap;
        let falling = (0..self.contacts.len())
            .filter(|&i| self.rest_by_balance && restable(&self.contacts[i]) && self.contacts[i].clear() < 0)
            .min_by_key(|&i| self.contacts[i].mean());
        if let Some(i) = falling {
            rest(self, &mut dead, i, " by its balance");
        }
        let trial_read: Vec<(u16, u32, i64, i64, i64)> = self
            .contacts
            .iter()
            .filter(|c| !c.standing)
            .map(|c| (c.uid, c.mask.count_ones(), c.laps, c.rate, upkeep(c.held)))
            .collect();
        let mut cand: Vec<usize> = (0..self.contacts.len()).filter(|&i| !self.contacts[i].standing && self.contacts[i].clear() > 0).collect();
        cand.sort_by_key(|&i| -self.contacts[i].mean());
        let mut taken = 0;
        for &ci in &cand {
            if taken == FOUND_MOST {
                break;
            }
            let nstand = self.contacts.iter().filter(|c| c.standing).count();
            let m = self.contacts[ci].mean();
            if nstand >= CAPACITY {
                // at capacity a trial must out-save the weakest standing contact's balance
                let weakest = (0..self.contacts.len()).filter(|&i| restable(&self.contacts[i])).min_by_key(|&i| self.contacts[i].mean());
                match weakest {
                    Some(wi) if m > self.contacts[wi].mean() => rest(self, &mut dead, wi, ""),
                    _ => {
                        dead[self.contacts[ci].uid as usize] = true;
                        self.failed.insert(self.contacts[ci].key(), lap);
                        continue;
                    }
                }
            }
            taken += 1;
            self.founded += 1;
            self.events.push(format!("lap {lap} founds {} balance {m} over {} laps", self.contacts[ci].describe(), self.contacts[ci].laps));
            let c = &mut self.contacts[ci];
            c.standing = true;
            c.ever = true;
            c.born = lap;
        }
        for c in &self.contacts {
            if !c.standing && c.clear() < 0 {
                dead[c.uid as usize] = true;
                self.failed.insert(c.key(), lap);
            }
        }
        let verdict = |uid: u16| match self.contacts.iter().find(|c| c.uid == uid) {
            Some(c) if c.standing => 'F',
            _ if dead[usize::from(uid)] => 'X',
            _ => '.',
        };
        self.trials = trial_read.iter().map(|&(u, d, l, r, k)| format!("{d}:{l}:{r}:{k}:{}", verdict(u))).collect::<Vec<_>>().join(" ");
        self.contacts.retain(|c| !dead[c.uid as usize]);
        self.propose();
        dead
    }

    /// [definition] The arena's positions: each standing contact extended by one base source (a ring of a unit behind, the locked
    /// ring, the particles and level 1's names where they are read, a navigator of the bound read on the last lap's stream) or by
    /// another standing contact's sources, at most `MOST_SOURCES` sources and two walkers, none a standing contact's key.
    pub fn positions(&self) -> Vec<(u32, Navigator, Option<Navigator>)> {
        let standing: Vec<&Contact> = self.contacts.iter().filter(|c| c.standing).collect();
        let mut base: Vec<(u32, Option<Navigator>)> = (0..LAGS * DIGITS).map(|b| (1u32 << b, None)).collect();
        base.push((COPY, None));
        if self.particles {
            base.extend([(UNIT1, None), (UNIT2, None), (OPEN, None)]);
            if self.upper.by_futures {
                base.extend([(NAME1, None), (INTENT, None)]);
            }
        }
        if self.navigators {
            base.extend(self.nav_spread.iter().map(|&(n, _)| (NAV, Some(n))));
        }
        let mut seen: std::collections::HashSet<u64> = self.contacts.iter().filter(|c| c.standing).map(Contact::key).collect();
        let mut out = Vec::new();
        let mut push = |mask: u32, nav: Navigator, nav2: Option<Navigator>, out: &mut Vec<(u32, Navigator, Option<Navigator>)>| {
            let (nav, nav2) = if mask & NAV == 0 { (Navigator::default(), None) } else { (nav, nav2) };
            if mask == 0 || mask.count_ones() > MOST_SOURCES {
                return;
            }
            if seen.insert(source_key(mask, nav, nav2)) {
                out.push((mask, nav, nav2));
            }
        };
        for a in &standing {
            for &(s, n) in &base {
                if a.mask & s == s && s != NAV {
                    continue;
                }
                match n {
                    Some(n) if a.mask & NAV != 0 => {
                        // a second walker joins the contact's own where it reads one (the junction), else the walk is its own
                        if a.nav2.is_none() && a.nav != n {
                            push(a.mask | NAV, a.nav, Some(n), &mut out);
                        }
                    }
                    Some(n) => push(a.mask | NAV, n, None, &mut out),
                    None => push(a.mask | s, a.nav, a.nav2, &mut out),
                }
            }
            for b in &standing {
                if b.mask & NAV != 0 && a.mask & NAV != 0 {
                    let mut walkers: Vec<Navigator> = std::iter::once(a.nav).chain(a.nav2).collect();
                    for n in std::iter::once(b.nav).chain(b.nav2) {
                        if !walkers.contains(&n) {
                            walkers.push(n);
                        }
                    }
                    if walkers.len() <= 2 {
                        push(a.mask | b.mask, walkers[0], walkers.get(1).copied(), &mut out);
                    }
                } else if b.mask & NAV != 0 {
                    push(a.mask | b.mask, b.nav, b.nav2, &mut out);
                } else {
                    push(a.mask | b.mask, a.nav, a.nav2, &mut out);
                }
            }
        }
        out
    }

    /// [definition] One lap of the arena (the formal thread's record of December 6, §4, with its answers of the same night). Its
    /// population is every position (`positions`), a new one entering at the floor. Each trial stepped this lap multiplies its share
    /// by `2^S`, `S` its saving in bits over the standing mixture on the whole lap's arrivals (its prequential code, its learning in
    /// it), and its log-odds take `S` less its upkeep on the odds carried by fixed share, opening at minus its description (the
    /// positions naming its contact and source, `log2 K`) and the switch's `j = log2 K` bits; a trial whose odds pass zero is founded
    /// (at capacity, only past the odds of the standing part of least odds and that part's switch, which then rests). A standing
    /// part's odds take its leave-one-out saving less upkeep the same way, and the part of least odds under zero rests, one a lap
    /// (§4a). Resting empties its stores, so revival relearns: that cost in the switch is owed. The shares are renormalized and mixed toward the floor by fixed share,
    /// `m <- (1 - a) m + a / K` with `a = 2^-j`, `j = log2 K`, so a decayed candidate can revive. The next lap's trials are every
    /// candidate above the floor where the card has room, else drawn by share without replacement (Thompson's draw, the share being
    /// the posterior that the candidate explains best); a candidate not stepped keeps its share but for the mixing. A standing
    /// contact rests by its balance as before. Returns the contacts whose sites are to be emptied.
    fn arena_lap(&mut self, lap_save: &[i64], places: usize, upkeep: impl Fn(u64) -> i64) -> Vec<bool> {
        let lap = self.lap;
        let mut dead = vec![false; usize::from(u16::MAX) + 1];
        // the standing contacts' balances, and a rest by balance (as `decide_by_balance`)
        for c in self.contacts.iter_mut().filter(|c| c.standing) {
            let r = c.rate - upkeep(c.held);
            c.laps += 1;
            c.sum += r;
            c.sq += r * r;
            if c.laps >= i64::from(FILL) {
                c.laps >>= 1;
                c.sum >>= 1;
                c.sq >>= 1;
            }
        }
        // each standing contact's log-odds: the lap's leave-one-out saving less its upkeep on the odds carried by fixed share; the
        // part of least odds under zero rests, one a lap (a twin's leave-one-out rises once its pair is gone)
        let kk = self.pool.len().max(2) as u64;
        for c in self.contacts.iter_mut().filter(|c| c.standing) {
            c.bank = (c.rate - upkeep(c.held)) * places as i64 + switch_carry(c.bank, kk);
        }
        let restable = |c: &Contact| c.standing && c.mask != 0 && c.born + 1 < lap;
        let mut kept: Vec<Contact> = Vec::new();
        if let Some(i) = (0..self.contacts.len()).filter(|&i| self.rest_by_balance && restable(&self.contacts[i]) && self.contacts[i].bank < 0).min_by_key(|&i| self.contacts[i].bank) {
            let c = &mut self.contacts[i];
            self.events.push(format!("lap {lap} rests {} by its odds, {} bits", c.describe(), c.bank >> FACE_BITS));
            c.standing = false;
            dead[c.uid as usize] = true;
            self.rested += 1;
            if self.keep_rested {
                kept.push(c.clone());
            }
        }
        // the evidence: each trial's share and cumulative saving
        let at: HashMap<u64, usize> = self.pool.iter().enumerate().map(|(i, c)| (c.key(), i)).collect();
        let k = self.pool.len().max(2) as u64;
        let j = lg(k);
        for (ci, c) in self.contacts.iter().enumerate() {
            if c.standing || dead[c.uid as usize] {
                continue;
            }
            if let Some(&pi) = at.get(&c.key()) {
                let p = &mut self.pool[pi];
                p.share += lap_save[ci];
                p.saving = lap_save[ci] - upkeep(c.held) * places as i64 + switch_carry(p.saving, k);
            }
        }
        // founding: the crossing of the cumulative saving over the description and the switch
        let mut order: Vec<usize> = (0..self.contacts.len()).filter(|&i| !self.contacts[i].standing && !dead[self.contacts[i].uid as usize]).collect();
        order.sort_by_key(|&i| at.get(&self.contacts[i].key()).map_or(0, |&pi| -self.pool[pi].saving));
        let mut taken = 0;
        for ci in order {
            let Some(&pi) = at.get(&self.contacts[ci].key()) else { continue };
            if self.pool[pi].saving <= 0 || taken == FOUND_MOST {
                continue;
            }
            let nstand = self.contacts.iter().filter(|c| c.standing).count();
            if nstand >= CAPACITY {
                // at capacity a candidate displaces the standing contact of least odds where its own odds pass that part's and the
                // displaced part's switch
                let saving = self.pool[pi].saving;
                let weakest = (0..self.contacts.len()).filter(|&i| restable(&self.contacts[i])).min_by_key(|&i| self.contacts[i].bank);
                match weakest {
                    Some(wi) if saving > self.contacts[wi].bank + j => {
                        let w = &mut self.contacts[wi];
                        self.events.push(format!("lap {lap} rests {}, odds {} bits", w.describe(), w.bank >> FACE_BITS));
                        w.standing = false;
                        dead[w.uid as usize] = true;
                        self.rested += 1;
                        if self.keep_rested {
                            kept.push(w.clone());
                        }
                    }
                    _ => continue,
                }
            }
            taken += 1;
            self.founded += 1;
            let c = &mut self.contacts[ci];
            self.events.push(format!("lap {lap} founds {} odds {} bits", c.describe(), self.pool[pi].saving >> FACE_BITS));
            (c.standing, c.ever, c.born) = (true, true, lap);
            (c.laps, c.sum, c.sq) = (0, 0, 0);
            c.bank = self.pool[pi].saving;
        }
        self.contacts.retain(|c| !dead[c.uid as usize]);
        // the population: every position, a new one at the floor, the founded and the lost gone
        let positions = self.positions();
        let old: HashMap<u64, Candidate> = self.pool.drain(..).map(|c| (c.key(), c)).collect();
        let floor0 = -lg(positions.len().max(2) as u64) * 2;
        self.pool = positions
            .into_iter()
            .map(|(mask, nav, nav2)| {
                let key = source_key(mask, nav, nav2);
                // a new candidate's odds open at minus its description and the switch, `2 log2 K`
                old.get(&key).cloned().unwrap_or(Candidate { mask, nav, nav2, share: floor0, saving: floor0, entry: floor0 })
            })
            .collect();
        // renormalize, then fixed share toward the floor a / K, a = 1 / K
        let k = self.pool.len().max(2) as u64;
        let z = log_sum(self.pool.iter().map(|c| c.share));
        let unit = i64::from(crate::word::EX_PLACES) << FACE_BITS;
        for c in &mut self.pool {
            let m = ex((c.share - z).min(0));
            let mixed = m - m / k + ((1u64 << crate::word::EX_PLACES) / (k * k)).max(1);
            c.share = lg(mixed) - unit;
        }
        // the trials: every candidate above the floor where the card has room, else drawn by share without replacement, the trials on
        // the card among them; a trial leaves only when a candidate of higher share takes its slot (the formal record's §4c), going
        // dormant with its odds kept and its stores released, and one drawn again keeps its stores
        // the card's room: the contacts a section holds (the standing contacts' capacity and the trials beside them) less the standing
        let room = (CAPACITY + TRIAL).saturating_sub(self.contacts.iter().filter(|c| c.standing).count());
        let floor = lg(((1u64 << crate::word::EX_PLACES) / (k * k)).max(1)) - unit;
        let on: std::collections::HashSet<u64> = self.contacts.iter().filter(|c| !c.standing).map(Contact::key).collect();
        let mut picks: Vec<usize> = (0..self.pool.len()).filter(|&i| self.pool[i].share > floor + (1 << FACE_BITS)).collect();
        // taken by the balance owed to each (`owed_take`), with no draw; a position gone from the pool takes its balance with it
        let idx: HashMap<u64, usize> = (0..self.pool.len()).map(|i| (self.pool[i].key(), i)).collect();
        self.owed.retain(|k, _| idx.contains_key(k));
        if picks.len() > room {
            let open: Vec<(u64, u128)> = picks.iter().map(|&i| (self.pool[i].key(), u128::from(ex((self.pool[i].share - z).min(0)).max(1)))).collect();
            picks = self.owed_take(open, room).iter().map(|k| idx[k]).collect();
        } else if picks.len() < room {
            // the card's remaining room taken among the rest (all at the floor alike)
            let open: Vec<(u64, u128)> = (0..self.pool.len()).filter(|i| !picks.contains(i)).map(|i| (self.pool[i].key(), 1)).collect();
            let more: Vec<usize> = self.owed_take(open, room - picks.len()).iter().map(|k| idx[k]).collect();
            picks.extend(more);
        }
        // the card's trials: those drawn again keep their stores; the rest go, the new ones enter
        for &i in &picks {
            if !on.contains(&self.pool[i].key()) {
                self.pool[i].entry = self.pool[i].saving;
            }
        }
        let want: std::collections::HashSet<u64> = picks.iter().map(|&i| self.pool[i].key()).collect();
        for c in &self.contacts {
            if !c.standing && !want.contains(&c.key()) {
                dead[c.uid as usize] = true;
            }
        }
        self.contacts.retain(|c| !dead[c.uid as usize]);
        let have: std::collections::HashSet<u64> = self.contacts.iter().map(Contact::key).collect();
        let mut bank = navigators_read(&self.contacts);
        for &i in &picks {
            let p = self.pool[i].clone();
            if have.contains(&p.key()) {
                continue;
            }
            if p.mask & NAV != 0 {
                let mut b2 = bank.clone();
                for n in std::iter::once(p.nav).chain(p.nav2) {
                    if !b2.contains(&n) {
                        b2.push(n);
                    }
                }
                if b2.len() > NAVS {
                    continue;
                }
                bank = b2;
            }
            // a part that rested within the stamp's laps returns as itself, its exponents and its sites as it left them
            if let Some(d) = self.dormant.iter().position(|d| d.key() == p.key()) {
                let mut c = self.dormant.swap_remove(d);
                (c.born, c.save, c.loo, c.rate) = (lap, 0, 0, 0);
                self.events.push(format!("lap {lap} wakes {}", c.describe()));
                self.contacts.push(c);
                continue;
            }
            self.add_with(p.mask, p.nav, p.nav2, false, 0);
        }
        // the parts that rested this lap leave the section with their sites kept: not purged, and dormant from this lap
        for mut c in kept {
            dead[c.uid as usize] = false;
            c.born = lap;
            self.dormant.push(c);
        }
        self.dormant.retain(|c| lap.saturating_sub(c.born) < 1 << u8::BITS);
        dead
    }

    /// [definition] The lap's trials, with no draw: every position founding could try (a standing contact extended by one base
    /// source, or two standing contacts joined) holds a balance owed to it. Its share is the density the draw once gave it: the
    /// standing contact by its saving's rank (`skew_share`, the best most often; alike where `even`), the source by its kind, a ring of
    /// a unit behind by its nearness. Each slot of the pool adds every open position's share to its balance and takes the position
    /// owed most (`owed_take`), so each is tried in its share's proportion, as the reader takes the slice whose clock stands furthest
    /// behind (`Diet::read_next`).
    pub fn propose(&mut self) {
        let mut order: Vec<usize> = (0..self.contacts.len()).filter(|&i| self.contacts[i].standing).collect();
        order.sort_by_key(|&i| (-self.contacts[i].rate, self.contacts[i].uid));
        let ns = order.len();
        // trials still undecided keep their places in the pool
        let added = self.contacts.iter().filter(|c| !c.standing).count();
        if ns == 0 || added >= TRIAL {
            return;
        }
        let have: Vec<u64> = self.contacts.iter().map(Contact::key).collect();
        // the standing contacts' shares on one denominator: the skewed density's on its grain, or one each where `even`
        let (rank, den): (Vec<u128>, u128) =
            if self.even { (vec![1; ns], ns as u128) } else { ((0..ns).map(|i| skew_share(i, ns)).collect(), 1 << SKEW_BITS) };
        let lag: Vec<u128> = (0..LAGS).map(|l| skew_share(l, LAGS)).collect();
        // a slot of the sixteen the base source was once drawn from, on the lag's whole and the digit's three
        let slot: u128 = (1u128 << SKEW_BITS) * DIGITS as u128;
        let marks: u64 = self.landmarks.iter().sum();
        let mut pos: std::collections::BTreeMap<u64, (u32, Navigator, Option<Navigator>, u128)> = std::collections::BTreeMap::new();
        let mut put = |mask: u32, nav: Navigator, nav2: Option<Navigator>, w: u128| {
            let (nav, nav2) = if mask & NAV == 0 { (Navigator::default(), None) } else { (nav, nav2) };
            if w > 0 && mask != 0 && mask.count_ones() <= MOST_SOURCES {
                pos.entry(source_key(mask, nav, nav2)).or_insert((mask, nav, nav2, 0)).3 += w;
            }
        };
        for (ia, &ca) in order.iter().enumerate() {
            let (a, nav, nav2) = (self.contacts[ca].mask, self.contacts[ca].nav, self.contacts[ca].nav2);
            // the standing contact extended (half the pool where two stand): its share times the source's, on the join's scale
            let ext = rank[ia] * den;
            let mut ring_slots = 14u128;
            put(a | COPY, nav, nav2, ext * 2 * slot);
            if self.particles {
                put(a | UNIT1, nav, nav2, ext * 2 * slot);
                put(a | UNIT2, nav, nav2, ext * slot);
                put(a | OPEN, nav, nav2, ext * slot);
                ring_slots -= 4;
                if self.upper.by_futures {
                    // where level 1 names the particles by their futures, its names behind and its released name stand beside them
                    put(a | NAME1, nav, nav2, ext * slot);
                    put(a | INTENT, nav, nav2, ext * slot);
                    ring_slots -= 2;
                }
            }
            if self.navigators && a & NAV == 0 && marks > 0 {
                // a navigator set at the landmarks the level's news located: by the bound read on the last lap's stream where it
                // holds any, else its trigger by the tension a unit left behind, its anchor the trigger itself or a second such unit,
                // either direction (two slots of sixteen, as the locked ring)
                ring_slots -= 2;
                let spread: u64 = self.nav_spread.iter().map(|x| x.1).sum();
                // the navigator's fraction of its two slots read on the face's grain (`agent-inferred`: the shares' products stay in
                // their word)
                let two = (ext * 2 * slot) >> FACE_BITS;
                if spread > 0 {
                    for &(n, s) in &self.nav_spread {
                        put(a | NAV, n, None, two * (u128::from(s) << FACE_BITS) / u128::from(spread));
                    }
                } else {
                    let m = u128::from(marks);
                    for (t, &mt) in self.landmarks.iter().enumerate().filter(|x| *x.1 > 0) {
                        for (an, &ma) in self.landmarks.iter().enumerate().filter(|x| *x.1 > 0) {
                            let f = ((u128::from(mt) * (if an == t { m } else { 0 } + u128::from(ma))) << FACE_BITS) / (4 * m * m);
                            for back in [false, true] {
                                put(a | NAV, Navigator { t: t as u8, a: an as u8, back }, None, two * f);
                            }
                        }
                    }
                }
            }
            // a ring of a unit behind: the slots left, nearer lags more often, each digit alike
            for (l, &wl) in lag.iter().enumerate() {
                for k in 0..DIGITS {
                    put(a | 1 << (l * DIGITS + k), nav, nav2, ext * ring_slots * wl);
                }
            }
            if ns < 2 {
                continue;
            }
            // two standing contacts joined (the other half): the second by the same rank, two navigators' walkers at most
            for (ib, &cb) in order.iter().enumerate() {
                let b = &self.contacts[cb];
                let (mut n1, mut n2) = (nav, nav2);
                if b.mask & NAV != 0 {
                    let mut walkers: Vec<Navigator> = if a & NAV != 0 { std::iter::once(nav).chain(nav2).collect() } else { Vec::new() };
                    for n in std::iter::once(b.nav).chain(b.nav2) {
                        if !walkers.contains(&n) {
                            walkers.push(n);
                        }
                    }
                    if walkers.len() > 2 {
                        continue;
                    }
                    n1 = walkers[0];
                    n2 = walkers.get(1).copied();
                }
                put(a | b.mask, n1, n2, rank[ia] * rank[ib] * 16 * slot);
            }
        }
        // the positions open this lap: none standing or on trial, none failed in the last sixteen laps, the card's navigators
        let lap = self.lap;
        let bank = navigators_read(&self.contacts);
        let open: Vec<(u64, u128)> = pos
            .iter()
            .filter(|(k, p)| {
                !have.contains(k)
                    && self.failed.get(k).is_none_or(|&l| lap >= l + 16)
                    && (p.0 & NAV == 0 || {
                        let mut b = bank.clone();
                        for n in std::iter::once(p.1).chain(p.2) {
                            if !b.contains(&n) {
                                b.push(n);
                            }
                        }
                        b.len() <= NAVS
                    })
            })
            .map(|(&k, p)| (k, p.3))
            .collect();
        // a balance is kept only for a position that stands open or barred: a position gone takes its balance with it
        self.owed.retain(|k, _| pos.contains_key(k));
        for k in self.owed_take(open, TRIAL - added) {
            let (mask, nav, nav2, _) = pos[&k];
            self.add_with(mask, nav, nav2, false, 0);
        }
    }

    /// [definition] `n` positions taken from `open` (each with its share) by the balance owed to it: each round adds every open
    /// position's share to its balance, takes the position owed most (the lower key where two are owed alike), and charges it the
    /// round's whole share; a position taken leaves the round. Over rounds each position is taken in its share's proportion, and the
    /// balances' sum never grows.
    fn owed_take(&mut self, mut open: Vec<(u64, u128)>, n: usize) -> Vec<u64> {
        let mut taken = Vec::new();
        while taken.len() < n && !open.is_empty() {
            let total: u128 = open.iter().map(|x| x.1).sum();
            let mut best = 0;
            for (i, &(k, w)) in open.iter().enumerate() {
                let b = self.owed.entry(k).or_insert(0);
                *b += w as i128;
                if i > 0 && *b > self.owed[&open[best].0] {
                    best = i;
                }
            }
            let (k, _) = open.remove(best);
            *self.owed.get_mut(&k).expect("a balance for each open position") -= total as i128;
            taken.push(k);
        }
        taken
    }

    /// After a push that closed a particle, level 1 reads it (and steps and charges where `learn`) and gives the particle now open.
    /// Returns the closed particle's code at level 1, if one closed and level 1 reads anything.
    pub fn close(&mut self, hist: &mut History, learn: bool) -> Option<i64> {
        if !hist.closed_now || self.upper.contacts.is_empty() {
            return None;
        }
        let (news, intent) = self.upper.close(&hist.closed, hist.first, &mut hist.names, learn);
        hist.intent = intent;
        Some(news)
    }

    /// The same step run forward: each ring of the next unit's word released from the face at its clock's phase (`Clocks`).
    /// Returns the unit and the news its release cost, which closure reads as it reads any place's.
    pub fn release(&mut self, hist: &History, clocks: &mut Clocks) -> (u8, i64) {
        let hr = self.hashes(hist);
        let mut d = [0u8; DIGITS];
        let mut pre = PRE0;
        let mut news = 0i64;
        for k in 0..DIGITS {
            let (e, s, open) = self.ring_face(&hr, k, pre, &d[..k]);
            let mut pick = 0;
            if self.release_owed {
                pick = self.owed_pick(&hr, k, pre, &e, s, open);
            } else {
                let mut x = mulhi(clocks.turn(k), s);
                for r in 0..RINGS[k] as usize {
                    if open >> r & 1 == 1 {
                        pick = r;
                        if x < e[r] {
                            break;
                        }
                        x -= e[r];
                    }
                }
            }
            d[k] = pick as u8;
            news += code(s, e[pick]);
            // she reads her own release: it charges the row's own sites as an arrived unit would
            if self.cycle.is_some() {
                for i in 0..self.contacts.len() {
                    if let (true, Some(h)) = (self.contacts[i].standing, hr[i]) {
                        self.cycle_charge(k, digit_key(h, pre, k), self.contacts[i].uid, pick);
                    }
                }
            }
            pre = mix(pre, u64::from(d[k]) + 1);
        }
        (crate::boundary::octet(d).unwrap_or(b' '), news)
    }

    /// [definition] The release by the balance owed at the row's site (`release_owed`). At the site, in the row's own charge, of the
    /// deepest standing contact holding the place (most sources; the lowest index among equals), the row has read or released
    /// `n_r` of each residue over `N = sum n_r` visits; at this visit residue `r` is owed `(N + 1) e_r / s - n_r`, her face's share
    /// of the visits less what the site already took, and the most owed open residue is released (the lowest among equals). It is
    /// her own state alone: no clock, so the same state writes the same, and a residue her face holds at `2^-b` is released at a
    /// site only past about `2^(b-1)` visits, where a clock's phase falls on it once in `2^b` places wherever it stands. At a first
    /// visit it releases the residue her face holds most. `agent-inferred`: the deepest holder's site as the site (the most
    /// specific context the place is held at). Why (the level-0 record §63): at every oscillator's first departure her writer's own
    /// face held the true digit at 0.00 bits and its clock released one it priced at 10 to 13 bits.
    fn owed_pick(&self, hr: &[Option<u64>], k: usize, pre: u64, e: &[u64; 9], s: u64, open: u16) -> usize {
        let m = RINGS[k] as usize;
        let mut deepest: Option<(u32, usize, u64)> = None;
        for (i, c) in self.contacts.iter().enumerate() {
            if !c.standing {
                continue;
            }
            let Some(h) = hr[i] else { continue };
            let key = digit_key(h, pre, k);
            let held = self.sites[k].find(key, c.uid).is_some() || self.cycle.as_ref().is_some_and(|cy| cy[k].find(key, c.uid).is_some());
            let depth = c.mask.count_ones();
            if held && deepest.is_none_or(|(d, _, _)| depth > d) {
                deepest = Some((depth, i, key));
            }
        }
        let mut n = [0u32; 9];
        if let (Some((_, i, key)), Some(cy)) = (deepest, &self.cycle) {
            if let Some(f) = cy[k].find(key, self.contacts[i].uid) {
                for (r, x) in n.iter_mut().enumerate().take(m) {
                    *x = cy[k].count(f, r);
                }
            }
        }
        let visits: u64 = n[..m].iter().map(|&x| u64::from(x)).sum();
        let mut pick = 0;
        let mut most: Option<i128> = None;
        for r in 0..m {
            if open >> r & 1 == 0 {
                continue;
            }
            let owed = i128::from(visits + 1) * i128::from(e[r]) - i128::from(n[r]) * i128::from(s);
            if most.is_none_or(|v| owed > v) {
                most = Some(owed);
                pick = r;
            }
        }
        pick
    }

    /// Each contact's hash at the history, where it reads one.
    fn hashes(&self, hist: &History) -> Vec<Option<u64>> {
        let lock = locked(hist);
        self.contacts.iter().map(|c| contact_hash(c.seed, c.mask, hist, lock, nav_units(c, hist))).collect()
    }

    /// The face of ring `k` after the digits `d` (chained into `pre`): each open residue's mass and their sum.
    fn ring_face(&self, hr: &[Option<u64>], k: usize, pre: u64, d: &[u8]) -> ([u64; 9], u64, u16) {
        self.ring_face_at(hr, k, pre, d, 1 << FACE_BITS)
    }

    /// The same face with every exponent scaled by `scale` in `2^-FACE_BITS` (a ruler's read; the machine's face is `scale = 1`).
    fn ring_face_at(&self, hr: &[Option<u64>], k: usize, pre: u64, d: &[u8], scale: i64) -> ([u64; 9], u64, u16) {
        self.ring_face_with(hr, k, pre, d, scale, Coefficients::AsRead)
    }

    /// The face of ring k with each standing contact's ratio taken at the coefficients `how` names (a ruler's read of the joints,
    /// `HNN.NestedEvidence`): as the level reads them, or each contact's whole ratio at its counting number over the contacts that
    /// hold the place (`kappa_c = 1 - sum of kappa over the holding contacts whose sources contain its own`, so a region's evidence
    /// is counted once); either with the learned exponents or with every exponent one.
    fn ring_face_with(&self, hr: &[Option<u64>], k: usize, pre: u64, d: &[u8], scale: i64, how: Coefficients) -> ([u64; 9], u64, u16) {
        let m = RINGS[k] as usize;
        let open = open_sites(k, d);
        let mut zraw = [0i64; 9];
        let mut reach = 0usize;
        let n = self.contacts.len();
        // each standing contact's site here, its ratio and its exponent
        let mut held: Vec<Option<([i64; 9], i64)>> = vec![None; n];
        let mut counts: Vec<[u32; 9]> = vec![[0; 9]; n];
        for (i, c) in self.contacts.iter().enumerate() {
            if !c.standing {
                continue;
            }
            let Some(h) = hr[i] else { continue };
            let key = digit_key(h, pre, k);
            let mut cnt = [0u32; 16];
            let mut slot = usize::MAX;
            if let Some(s) = self.sites[k].find(key, c.uid) {
                slot = s;
                for (r, x) in cnt.iter_mut().enumerate().take(m) {
                    *x = self.sites[k].count(s, r);
                }
            }
            if self.cycle_read(k, key, c.uid, &mut cnt, slot) != usize::MAX {
                reach = reach.max(c.mask.count_ones() as usize);
                let tot: u32 = cnt[..m].iter().sum();
                let lt = lg(u64::from(PRIOR * tot + m as u32));
                let mut l = [0i64; 9];
                for r in 0..m {
                    l[r] = lg(u64::from(PRIOR * cnt[r] + 1)) - lt;
                    counts[i][r] = cnt[r];
                }
                held[i] = Some((l, i64::from(c.w[k][bucket(tot)])));
            }
        }
        // where a contact extends another that holds the place, its site opens at the parent's law (as `place` reads it)
        if self.parent_open {
            let refs = self.references();
            for i in 0..n {
                if let (Some(j), Some((_, w))) = (refs[i], held[i]) {
                    if held[j].is_some() {
                        held[i] = Some((parent_opened(&counts[i][..m], &counts[j][..m], self.parent_g[k]), w));
                    }
                }
            }
        }
        let unit = matches!(how, Coefficients::AsReadUnit | Coefficients::CountingUnit);
        if matches!(how, Coefficients::Counting | Coefficients::CountingUnit) {
            let mut order: Vec<usize> = (0..n).filter(|&i| held[i].is_some()).collect();
            order.sort_by_key(|&i| std::cmp::Reverse(self.contacts[i].mask.count_ones()));
            let mut kappa = vec![0i64; n];
            for &i in &order {
                let mi = self.contacts[i].mask;
                let above: i64 =
                    order.iter().filter(|&&j| j != i && self.contacts[j].mask & mi == mi && self.contacts[j].mask != mi).map(|&j| kappa[j]).sum();
                kappa[i] = 1 - above;
                let (l, w) = held[i].expect("held");
                let w = if unit { ONE } else { w };
                for r in 0..m {
                    zraw[r] += kappa[i] * w * l[r];
                }
            }
        } else {
            let refs = if self.by_gain { self.references() } else { vec![None; n] };
            for i in 0..n {
                if let Some((l, w)) = held[i] {
                    let w = if unit { ONE } else { w };
                    let base = refs[i].and_then(|j| held[j]).map(|(lj, _)| lj);
                    for r in 0..m {
                        zraw[r] += w * (l[r] - base.map_or(0, |b| b[r]));
                    }
                }
            }
        }
        let reach = if self.face_alone { 0 } else { reach.min(REACH - 1) };
        let f = if self.by_reach { i64::from(self.face_w[k][reach]) } else { ONE };
        let z: Vec<i64> = zraw[..m].iter().map(|&v| ((((v >> FACE_BITS) * f) >> FACE_BITS) * scale) >> FACE_BITS).collect();
        let mut e = [0u64; 9];
        let s = face(&z, open, &mut e);
        (e, s, open)
    }

    /// On each ring along the arrived octet's word (a ruler's read): whether the arrived residue is one the deepest standing contact
    /// with a site there has never met, and the face's mass on every residue that contact has not met, in `2^-FACE_BITS`; `None` on
    /// a ring where no standing contact holds the place.
    pub fn novelty(&self, hist: &History, u: u8) -> [Option<(bool, u64)>; DIGITS] {
        let hr = self.hashes(hist);
        let d = word(u);
        let mut out = [None; DIGITS];
        let mut pre = PRE0;
        for k in 0..DIGITS {
            let m = RINGS[k] as usize;
            let deepest = self
                .contacts
                .iter()
                .zip(&hr)
                .filter_map(|(c, h)| {
                    let h = (*h)?;
                    if !c.standing {
                        return None;
                    }
                    self.sites[k].find(digit_key(h, pre, k), c.uid).map(|s| (c.mask.count_ones(), s))
                })
                .max_by_key(|&(depth, _)| depth);
            if let Some((_, s)) = deepest {
                let (e, sum, open) = self.ring_face(&hr, k, pre, &d[..k]);
                let unmet = |r: usize| open >> r & 1 == 1 && self.sites[k].count(s, r) == 0;
                let mass: u64 = (0..m).filter(|&r| unmet(r)).map(|r| (e[r] << FACE_BITS) / sum).sum();
                out[k] = Some((unmet(usize::from(d[k])), mass));
            }
            pre = mix(pre, u64::from(d[k]) + 1);
        }
        out
    }

    /// The joints at the history on ring 0 (a ruler's read, for the nested-evidence theorems, `HNN.NestedEvidence`): over the
    /// standing contacts with a site, the coefficient each whole ratio takes in the face as `by_gain` reads it (one less the
    /// contacts holding the place that take it as their reference), beside its counting number (one less the counting numbers of
    /// every contact holding the place whose sources contain its own). Returns the sum over contacts of the two's difference in
    /// absolute value, and the most contacts holding the place that share one reference.
    pub fn joints(&self, hist: &History) -> (i64, usize) {
        let hr = self.hashes(hist);
        let refs = self.references();
        let n = self.contacts.len();
        let holds: Vec<bool> = (0..n)
            .map(|i| {
                let c = &self.contacts[i];
                c.standing && hr[i].is_some_and(|h| self.sites[0].find(digit_key(h, PRE0, 0), c.uid).is_some())
            })
            .collect();
        let mut order: Vec<usize> = (0..n).filter(|&i| holds[i]).collect();
        order.sort_by_key(|&i| std::cmp::Reverse(self.contacts[i].mask.count_ones()));
        let mut kappa = vec![0i64; n];
        for &i in &order {
            let mi = self.contacts[i].mask;
            let above: i64 = order
                .iter()
                .filter(|&&j| j != i && self.contacts[j].mask & mi == mi && self.contacts[j].mask != mi)
                .map(|&j| kappa[j])
                .sum();
            kappa[i] = 1 - above;
        }
        let mut miss = 0i64;
        let mut siblings = 0usize;
        for &i in &order {
            let children = order.iter().filter(|&&j| refs[j] == Some(i)).count();
            siblings = siblings.max(children);
            miss += (1 - children as i64 - kappa[i]).abs();
        }
        (miss, siblings)
    }

    /// For each standing contact holding ring 0's place at the history (a ruler's read, `forest_upset_weight`): one plus the
    /// contacts holding the place above it whose reference does not contain it, which count its evidence again, and the contacts
    /// holding the place that share its reference. Summed over the contacts, with their count.
    pub fn multiplicity(&self, hist: &History) -> (u64, u64, u64) {
        let hr = self.hashes(hist);
        let refs = self.references();
        let n = self.contacts.len();
        let holds: Vec<usize> = (0..n)
            .filter(|&i| {
                let c = &self.contacts[i];
                c.standing && hr[i].is_some_and(|h| self.sites[0].find(digit_key(h, PRE0, 0), c.uid).is_some())
            })
            .collect();
        let contains = |a: u32, b: u32| a & b == b;
        let (mut mult, mut sib) = (0u64, 0u64);
        for &i in &holds {
            let mi = self.contacts[i].mask;
            let again = holds
                .iter()
                .filter(|&&j| {
                    let mj = self.contacts[j].mask;
                    j != i && contains(mj, mi) && mj != mi && refs[j].is_none_or(|r| !contains(self.contacts[r].mask, mi))
                })
                .count() as u64;
            mult += 1 + again;
            sib += holds.iter().filter(|&&j| j != i && refs[j].is_some() && refs[j] == refs[i]).count() as u64;
        }
        (mult, sib, holds.len() as u64)
    }

    /// How many sources the deepest standing contact with a site of ring 0 at the history reads (a ruler's read): 0 where only
    /// the unit's own frequency answers.
    pub fn reach(&self, hist: &History) -> u32 {
        let hr = self.hashes(hist);
        self.contacts
            .iter()
            .zip(&hr)
            .filter(|(c, h)| c.standing && h.is_some_and(|h| self.sites[0].find(digit_key(h, PRE0, 0), c.uid).is_some()))
            .map(|(c, _)| c.mask.count_ones())
            .max()
            .unwrap_or(0)
    }

    /// The arrived octet's code at the history under the face's coefficients `how` (a ruler's read), in `2^-FACE_BITS` of a bit:
    /// on each ring the logarithm of the face's total over the arrived residue's share, as the card's `codeq` reads it.
    pub fn code_with(&self, hist: &History, u: u8, how: Coefficients) -> i64 {
        let hr = self.hashes(hist);
        let d = word(u);
        let mut pre = PRE0;
        let mut code = 0i64;
        for k in 0..DIGITS {
            let (e, s, _) = self.ring_face_with(&hr, k, pre, &d[..k], ONE, how);
            code += lg(s.max(1)) - lg(e[usize::from(d[k])].max(1));
            pre = mix(pre, u64::from(d[k]) + 1);
        }
        code
    }

    /// The face over every octet at the history (a ruler's read, not the machine's): each octet's mass as the product of its
    /// three rings' shares, each share in `2^-FACE_BITS`, so the masses sum to about `2^(3 FACE_BITS)`.
    pub fn octets(&self, hist: &History, scale: i64) -> Vec<u64> {
        let hr = self.hashes(hist);
        let mut out = vec![0u64; usize::from(u8::MAX) + 1];
        let (e0, s0, _) = self.ring_face_at(&hr, 0, PRE0, &[], scale);
        for r0 in 0..RINGS[0] as usize {
            let p0 = (e0[r0] << FACE_BITS) / s0;
            let pre0 = mix(PRE0, r0 as u64 + 1);
            let (e1, s1, open1) = self.ring_face_at(&hr, 1, pre0, &[r0 as u8], scale);
            for r1 in (0..RINGS[1] as usize).filter(|&r| open1 >> r & 1 == 1) {
                let p1 = (e1[r1] << FACE_BITS) / s1;
                let pre1 = mix(pre0, r1 as u64 + 1);
                let (e2, s2, open2) = self.ring_face_at(&hr, 2, pre1, &[r0 as u8, r1 as u8], scale);
                for r2 in (0..RINGS[2] as usize).filter(|&r| open2 >> r & 1 == 1) {
                    if let Some(o) = crate::boundary::octet([r0 as u8, r1 as u8, r2 as u8]) {
                        out[usize::from(o)] = p0 * p1 * ((e2[r2] << FACE_BITS) / s2);
                    }
                }
            }
        }
        out
    }
}

/// The coefficients a ruler reads the face at (`Level::code_with`): as the level reads them, or at the counting numbers, each with
/// the learned exponents or with every exponent one.
#[derive(Clone, Copy, Debug)]
pub enum Coefficients {
    AsRead,
    AsReadUnit,
    Counting,
    CountingUnit,
}

/// A contact's sources as words: `2back[5.9]` reads the sites of rings 5 and 9 of the unit two behind.
pub fn describe(mask: u32) -> String {
    if mask == 0 {
        return "(the unit's own frequency)".into();
    }
    // the mask holds the locked ring's bit past the units behind
    let mut parts = Vec::new();
    for (bit, name) in [(COPY, "locked-ring"), (UNIT1, "particle1"), (UNIT2, "particle2"), (OPEN, "open-particle"), (INTENT, "intent"), (NAME1, "name1"), (NAME2, "name2"), (NAV, "navigator")] {
        if mask & bit != 0 {
            parts.push(name.to_string());
        }
    }
    for lag in 0..LAGS {
        let ks: Vec<String> = (0..DIGITS).filter(|k| mask >> (lag * DIGITS + k) & 1 == 1).map(|k| RINGS[k].to_string()).collect();
        if ks.len() == DIGITS {
            parts.push(format!("{}back[whole]", lag + 1));
        } else if !ks.is_empty() {
            parts.push(format!("{}back[{}]", lag + 1, ks.join(".")));
        }
    }
    parts.join(" ")
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A site with no counts reads its parent's law at the parent's opening (`parent_opened`; the formal record's
    /// `parent_opening_at_no_counts`); with counts far past the opening's mass it reads its own.
    #[test]
    fn a_fresh_site_reads_its_parent() {
        let np = [30u32, 10, 0, 0, 0];
        let own = parent_opened(&[0; 5], &np, u64::from(PARENT_MASS) << FACE_BITS);
        let dp = u64::from(PRIOR) * 40 + 5;
        for r in 0..5 {
            let parent = lg(u64::from(PRIOR) * u64::from(np[r]) + 1) - lg(dp);
            assert!((own[r] - parent).abs() <= 2, "{r}: {} against {parent}", own[r]);
        }
        let heavy = parent_opened(&[0, 0, 0, 0, 5000], &np, u64::from(PARENT_MASS) << FACE_BITS);
        assert!(heavy[4] > -(ONE / 256) && heavy[0] < -8 * ONE, "{heavy:?}");
    }

    /// The skewed draw's shares count every 2^32 word once, nearer indices more; the balances take each position in its share's
    /// proportion with no draw, and the same balances take the same positions.
    #[test]
    fn balances_take_each_position_in_its_share_with_no_draw() {
        for n in [1, 2, 8, 37] {
            let w: Vec<u128> = (0..n).map(|i| skew_share(i, n)).collect();
            assert_eq!(w.iter().sum::<u128>(), 1 << SKEW_BITS, "{n}");
            assert!(w.windows(2).all(|p| p[0] >= p[1]), "{n}: {w:?}");
        }
        let mut l = Level::new(8, false);
        let mut seen = HashMap::new();
        let share = [5u128, 3, 1, 1];
        for _ in 0..1000 {
            for k in l.owed_take(share.iter().enumerate().map(|(k, &w)| (k as u64, w)).collect(), 1) {
                *seen.entry(k).or_insert(0u32) += 1;
            }
        }
        assert_eq!([seen[&0], seen[&1], seen[&2], seen[&3]], [500, 300, 100, 100]);
        let (mut a, mut b) = (Level::new(8, false), Level::new(8, false));
        let open: Vec<(u64, u128)> = (0..40).map(|k| (k, skew_share(k as usize, 40))).collect();
        for _ in 0..50 {
            assert_eq!(a.owed_take(open.clone(), 3), b.owed_take(open.clone(), 3));
        }
        let mut c = Level::new(8, false);
        let three = c.owed_take(open, 3);
        assert_eq!(three.len(), 3);
        assert!(three.windows(2).all(|p| p[0] != p[1]), "a position is taken once a round");
    }

    /// A read that does not deposit charges the row's own sites (`cycle`): on a text of period eight, a contact reading the unit
    /// eight places behind codes the later periods far under the first, where the same read without the row's charge codes every
    /// period alike; the stores take nothing, and a new row starts from no charge.
    #[test]
    fn a_row_charges_its_own_sites_and_releases_them() {
        let text: Vec<u8> = b"abcdefgh".iter().copied().cycle().take(96).collect();
        let read = Read { learn: false, measure: false, loo: false, deposit: false };
        let run = |cycle: u32| {
            let mut l = Level::new(10, false);
            l.add(0b111 << (7 * DIGITS), true, ONE as i32);
            l.set_cycle(cycle);
            l.open_cycle();
            let mut h = empty_history();
            let mut c = Vec::new();
            for &u in &text {
                let n = l.place(&h, u, read);
                c.push(n);
                push(&mut h, u, n);
            }
            assert!(l.sites.iter().all(|st| st.words.iter().all(|&w| w == 0)), "a read with no deposit leaves the stores as they were");
            (c, l)
        };
        let late = |c: &[i64]| c[64..].iter().sum::<i64>();
        let first = |c: &[i64]| c[8..40].iter().sum::<i64>();
        let (bare, _) = run(0);
        assert_eq!(late(&bare), first(&bare), "with no row's charge every period codes alike");
        let (own, mut l) = run(8);
        assert!(late(&own) * 4 < first(&own), "the later periods {} against the first {}", late(&own), first(&own));
        l.open_cycle();
        assert!(l.cycle.iter().flatten().all(|st| st.words.iter().all(|&w| w == 0)));
    }

    /// The release by the balance owed (`owed_pick`): a row of period eight read with no deposit and its own charge, then continued
    /// from that charge alone, is written whole for four periods, where the release reads nothing but her own state; the same
    /// state written at the clocks' phases departs within those places (each ring's face holds a tail of a few hundredths there).
    #[test]
    fn the_balance_owed_writes_a_charged_period_whole() {
        let text: Vec<u8> = b"abcdefgh".iter().copied().cycle().take(96).collect();
        let read = Read { learn: false, measure: false, loo: false, deposit: false };
        let write = |owed: bool| {
            let mut l = Level::new(10, false);
            l.add(0b111 << (7 * DIGITS), true, ONE as i32);
            l.set_cycle(8);
            l.open_cycle();
            l.release_owed = owed;
            let mut h = empty_history();
            for &u in &text {
                let n = l.place(&h, u, read);
                push(&mut h, u, n);
            }
            let mut clocks = Clocks::new(0);
            let mut out = Vec::new();
            for _ in 0..32 {
                let (u, n) = l.release(&h, &mut clocks);
                out.push(u);
                push(&mut h, u, n);
            }
            out
        };
        let whole: Vec<u8> = b"abcdefgh".iter().copied().cycle().take(32).collect();
        assert_eq!(write(true), whole);
        assert_ne!(write(false), whole);
    }

    /// The writer's clocks fill the cube of the three rings evenly: over a thousand turns every cell of 5 x 7 x 9 is reached.
    #[test]
    fn the_writers_clocks_reach_every_word() {
        let mut c = Clocks::new(0);
        let mut hit = std::collections::HashSet::new();
        for _ in 0..1000 {
            let d: Vec<u64> = (0..DIGITS).map(|k| mulhi(c.turn(k), u64::from(RINGS[k]))).collect();
            hit.insert(d);
        }
        assert_eq!(hit.len(), 5 * 7 * 9);
    }

    /// Fixed share on the stand-rest switch carries at most about `log2 k` bits of odds either way, and keeps even odds even.
    #[test]
    fn a_switch_carries_its_odds_capped_by_its_positions() {
        let k = 4096u64;
        let cap = lg(k - 1);
        for l in [100 * ONE, 40 * ONE, -40 * ONE, -100 * ONE] {
            let c = switch_carry(l, k);
            assert!((c.abs() - cap).abs() <= ONE / 64, "{l}: {c} against {cap}");
            assert_eq!(c.signum(), l.signum());
        }
        assert!(switch_carry(0, k).abs() <= 2);
        assert!((switch_carry(ONE, k) - ONE).abs() <= ONE / 64);
    }

    /// A family opens a fresh store at its members' barycentre with mass one over their spread and the barycentre's uncertainty in
    /// series (the formal record's §3e): two heavy members a unit either side of zero give one nat a unit squared; members inside
    /// their own noise name no spread, and the opening takes the barycentre's mass; one member names no family.
    #[test]
    fn a_family_opens_at_its_barycentre_with_one_over_its_spread() {
        let lk = Leak::new();
        let heavy = lk.open * 1_000_000;
        let (w, g) = family(&[(ONE as i32, heavy), (-(ONE as i32), heavy)], &lk).expect("a family");
        assert_eq!(w, 0);
        assert!(g.abs_diff(lk.open) <= lk.open / 1000, "{g} against {}", lk.open);
        let (_, g) = family(&[(1, lk.open), (-1, lk.open)], &lk).expect("a family");
        assert!(g.abs_diff(2 * lk.open) <= 2, "{g} against {}", 2 * lk.open);
        assert!(family(&[(5, heavy)], &lk).is_none());
    }

    /// The collision on one exponent: from the opening, a reading of receipt `g` moves the place by `g` over the store's mass and the
    /// reading's, and the charge stays the mass times the place (to the place's grain).
    #[test]
    fn a_collision_moves_the_place_by_the_receipt_over_the_mass() {
        let lk = Leak::new();
        let (mut w, mut m, mut p) = (0i32, lk.open, 0i64);
        let g = ONE / 4;
        collide(&mut w, &mut m, &mut p, g, None, lk.ln2);
        let want = ((i128::from(g) << (2 * FACE_BITS)) / i128::from(m)) as i32;
        assert!((w - want).abs() <= 1, "{w} against {want}");
        assert!((p - ((i128::from(m) * i128::from(w)) >> FACE_BITS) as i64).abs() <= (m >> FACE_BITS) as i64);
    }

    /// Transport keeps the charge: a fill releases what its halving takes, the site above takes it under its own fill, and a site
    /// founded below is seeded by what is taken from the site above (`HNN/CrossingsAndFolds`: nothing leaks to nothing).
    #[test]
    fn transport_keeps_the_charge() {
        let mut s = Sites::of(9, 6);
        let child = s.make(0x1111_2222_3333_4444, 3);
        let parent = s.make(0x5555_6666_7777_8888, 2);
        let mut passed = 0u64;
        let mut refused = 0u64;
        for i in 0..1000u32 {
            let r = (i % 3) as usize;
            if let Some(rel) = s.deposit_released(child, r) {
                let total: u64 = rel.iter().map(|&x| u64::from(x)).sum();
                let over = s.add_capped(parent, &rel);
                passed += total - over;
                refused += over;
            }
        }
        assert!(passed > 0);
        assert_eq!(u64::from(s.charge(child)) + u64::from(s.charge(parent)) + refused, 1000, "deposited = held + refused");
        let born = s.make(0x9999_AAAA_BBBB_CCCC, 4);
        let before = s.charge(parent);
        let want: [u32; 16] = std::array::from_fn(|q| s.count(parent, q) / PRIOR);
        let got = s.take(parent, &want);
        s.add_capped(born, &got);
        assert_eq!(s.charge(parent) + s.charge(born), before, "a seed is taken from the site above");
    }

    /// Group credit's two-point share is Shapley's for up to three tips, and the shares of any group sum to its saving.
    #[test]
    fn group_shares_are_shapleys_up_to_three_tips_and_sum_to_the_groups_saving() {
        // a game of up to three tips: v(A) the saving of the tips in A restored over all removed, on multiples of 12 so every
        // share is whole; Shapley's share against the two-point form
        let mut g = 1u64;
        let mut draw = || {
            g = mix(g, 3);
            (g % 2001) as i64 - 1000
        };
        for m in 1..=3usize {
            for _ in 0..200 {
                let mut v = vec![0i64; 1 << m];
                for a in 1..(1 << m) {
                    v[a] = 12 * draw();
                }
                let j = v[(1 << m) - 1];
                let x: Vec<i64> = (0..m).map(|c| v[1 << c] + (j - v[((1 << m) - 1) ^ (1 << c)])).collect();
                let fact = |n: usize| (1..=n as i64).product::<i64>();
                let shapley: Vec<i64> = (0..m)
                    .map(|c| {
                        (0..(1usize << m))
                            .filter(|a| a & (1 << c) == 0)
                            .map(|a| {
                                let s = a.count_ones() as usize;
                                fact(s) * fact(m - s - 1) * (v[a | (1 << c)] - v[a])
                            })
                            .sum::<i64>()
                            / fact(m)
                    })
                    .collect();
                assert_eq!(group_shares(j, &x, true), shapley);
            }
        }
        // any group: the shares sum to its saving exactly, and a trial's floor is under its whole share by less than a grain
        for m in 1..=12usize {
            for _ in 0..200 {
                let x: Vec<i64> = (0..m).map(|_| draw()).collect();
                let j = draw();
                let sh = group_shares(j, &x, true);
                assert_eq!(sh.iter().sum::<i64>(), j);
                let fl = group_shares(j, &x, false);
                assert!(sh.iter().zip(&fl).all(|(a, b)| a - b == 0 || a - b == 1));
            }
        }
    }

    /// A balance stands clear of its spread when its readings' cross terms are positive: two of one sign clear it, one never does.
    #[test]
    fn a_balance_clears_when_its_readings_agree() {
        let mut c = Level::new(10, false).contacts[0].clone();
        for (r, want) in [(5, 0), (3, 1), (-20, 0), (-20, -1)] {
            c.laps += 1;
            c.sum += r;
            c.sq += r * r;
            assert_eq!(c.clear(), want);
        }
    }

    /// Past 2^16 contacts made the ids wrap; a new contact never takes the id of one that still lives, the base contact's included.
    #[test]
    fn a_wrapped_id_skips_the_living_contacts() {
        let mut l = Level::new(10, false);
        l.add(5, true, 0);
        let living: Vec<u16> = l.contacts.iter().map(|c| c.uid).collect();
        for _ in 0..70_000 {
            l.add(7, false, 0);
            assert!(!living.contains(&l.contacts[l.contacts.len() - 1].uid));
            l.contacts.retain(|c| c.standing);
        }
    }

    /// A stream that repeats itself locks the ring of the repeat's length, which presents the unit that followed last time.
    #[test]
    fn a_repeat_locks_the_ring_of_its_length() {
        let mut h = empty_history();
        assert_eq!(locked(&h), None);
        for &u in b"the quick brown fox; the quick" {
            push(&mut h, u, 0);
        }
        // "the quick" agreed with the ring of length 21 for nine places: charge octave 3 (8-15); it presents ' '
        assert_eq!(locked(&h), Some((b' ', 3)));
        push(&mut h, b'X', 0);
        assert_eq!(h.charge[20], 0, "a unit the ring did not present takes all its charge");
    }

    /// A particle closes where the level's news peaks: the octet at the peak opens the next particle, and a particle is named by its
    /// own octets, whatever came before it.
    #[test]
    fn a_peak_of_news_closes_a_particle() {
        let mut a = empty_history();
        for (u, n) in [(b'a', 5), (b'b', 1), (b'c', 9), (b'd', 2)] {
            push(&mut a, u, n);
        }
        let mut b = empty_history();
        for (u, n) in [(b'x', 1), (b'y', 3), (b'z', 0), (b'a', 7), (b'b', 1), (b'c', 9), (b'd', 2)] {
            push(&mut b, u, n);
        }
        assert_eq!(a.closed[0], mix(mix(UNIT_SEED, u64::from(b'a') + 1), u64::from(b'b') + 1));
        assert_eq!(a.closed[0], b.closed[0], "a particle's name is its own octets'");
        assert_eq!(open_word(&a), open_word(&b), "the open particle `cd`");
    }

    /// A site's claim at contention is its charge faded by its idle laps: a heavy site idle for long yields to a lighter one
    /// deposited this lap, and with no fade the lighter one yields as before. The stamp shares the last count word and leaves its
    /// count, through a halving too.
    #[test]
    fn an_idle_site_yields_its_slot_by_its_faded_charge() {
        let fades = site_fades();
        assert_eq!(fades[0], 1 << FACE_BITS);
        assert!(fades[90] * 2 < fades[0] + fades[0] / 8 && fades[90] * 2 > fades[0] - fades[0] / 8, "half by about 90 laps");
        let mut s = Sites::of(5, 2);
        let heavy = s.make_at(0, 1, 0, Some(&fades));
        for _ in 0..200 {
            s.deposit(heavy, 4);
        }
        assert_eq!(s.stamp_of(heavy), 0);
        for (j, k) in [(1u64, 30u32), (2, 30), (3, 30)] {
            let o = s.make_at(j, 2, 200, Some(&fades));
            for _ in 0..k {
                s.deposit(o, 0);
            }
        }
        let c4 = s.count(heavy, 4);
        s.stamp(heavy, 7);
        assert_eq!((s.stamp_of(heavy), s.count(heavy, 4)), (7, c4));
        s.stamp(heavy, 0);
        let mut later = s.clone();
        // at lap 200 the heavy site (200 counts, idle 200 laps) claims 200 x 0.21 = 41 against the lighter ones' 30: it holds
        assert_ne!(s.make_at(0x10, 3, 200, Some(&fades)), heavy);
        // at lap 255, the lighter ones deposited that lap, it claims 200 x 0.13 = 26 against their 30: it yields
        for j in 1..4u64 {
            let o = later.find(j, 2).unwrap();
            later.stamp(o, 255);
        }
        let mut plain = later.clone();
        assert_eq!(later.make_at(0x10, 3, 255, Some(&fades)), heavy);
        assert_ne!(plain.make_at(0x10, 3, 255, None), heavy, "with no fade the heavy site holds");
    }

    /// Two read forms: a swap opens the other form at the one in use, the forms then step apart, and a second swap restores each.
    #[test]
    fn two_read_forms_swap_and_swap_back() {
        let mut l = Level::new(8, false);
        l.add(0b1, true, 100);
        let w0 = l.contacts.iter().map(|c| c.w).collect::<Vec<_>>();
        let (fw0, g0) = (l.face_w, l.parent_g);
        l.swap_forms();
        assert_eq!(l.contacts.iter().map(|c| c.w).collect::<Vec<_>>(), w0, "the other form opens at the one in use");
        l.contacts[1].w[0][0] = 7;
        l.parent_g[1] = 3;
        l.swap_forms();
        assert_eq!(l.contacts.iter().map(|c| c.w).collect::<Vec<_>>(), w0);
        assert_eq!((l.face_w, l.parent_g), (fw0, g0));
        l.swap_forms();
        assert_eq!((l.contacts[1].w[0][0], l.parent_g[1]), (7, 3));
    }

    /// A site's counts are its own comparison with the stream: charge in equals the sum of counts until a count fills, and a fill
    /// halves every count of the site, which is the store's leak.
    #[test]
    fn a_site_store_balances_its_charge_against_its_halving() {
        let mut s = Sites::new(2, 4);
        let o = s.make(0x1234_5678_9ABC_DEF0, 7);
        assert_eq!(s.find(0x1234_5678_9ABC_DEF0, 7), Some(o));
        let mut held: u64 = 0;
        let mut leaked: u64 = 0;
        for i in 0..2000u32 {
            let r = if i % 3 == 0 { 4 } else { (i % 9) as usize };
            let before = u64::from(s.charge(o));
            s.deposit(o, r);
            let after = u64::from(s.charge(o));
            if after < before + 1 {
                leaked += before + 1 - after;
            }
            held = after;
        }
        assert_eq!(2000, held + leaked, "charge in equals charge held plus charge released by halving");
    }

}
