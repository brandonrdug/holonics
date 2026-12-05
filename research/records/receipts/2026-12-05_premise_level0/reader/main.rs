// Premise read of level 0's law (the recomposition plan, step 1), on CPU as a ruler.
//
// One level. A unit is an octet, named by a word of digits (sites on rings). Sources are rings
// over the units just behind: a ring is a set of (lag, digit) base sources, and its site at a
// place is the tuple of those digits. Each site is a store of integer charge: it counts which
// digit followed it (its own comparison with the stream), and halves when a count fills.
// The face of digit k is the ratio  p(r) ~ prod_s (c_s[r] / C_s) ^ w_s  over the standing rings,
// with exponents w_s learned from the face's own receipt t = q - p  (moment B = t f^T, rate from
// the moment's own running square). No covector travels anywhere else.
// Founding is a step of every lap: products of standing rings are tried beside the machine,
// and one is founded when its measured saving exceeds a grain, or exceeds the saving of the
// weakest standing ring once the level is at capacity. Nothing but the empty ring enters by command.
//
// All of the model's arithmetic is integer (fixed point); floats appear only in the printed report.

use std::collections::HashMap;
use std::env;
use std::fs;
use std::time::Instant;

const MAXK: usize = 8;
const MAXM: usize = 256;
const NB: usize = 8;
const LAGS: usize = 8;
const WIN: usize = 4;
const PRIOR: u32 = 8;
const KTRIAL: usize = 24;
const FMAX: usize = 4;
const PASSAGE: usize = 4096;
const LAP: usize = 12 * PASSAGE;
const MAXR: usize = 128;
const ONE: i64 = 1 << 16;
const GRAIN: i64 = ONE / 1024; // bits a place

fn mix(h: u64, v: u64) -> u64 {
    let mut x = (h ^ v).wrapping_mul(0x9E37_79B9_7F4A_7C15);
    x ^= x >> 32;
    x = x.wrapping_mul(0xD6E8_FEB8_6659_FD93);
    x ^= x >> 29;
    x
}

fn isqrt128(n: u128) -> u128 {
    if n == 0 {
        return 0;
    }
    let mut x = 1u128 << ((128 - n.leading_zeros() + 1) / 2);
    loop {
        let y = (x + n / x) >> 1;
        if y >= x {
            return x;
        }
        x = y;
    }
}

fn isqrt64(n: u64) -> u64 {
    isqrt128(n as u128) as u64
}

// log2 of a positive integer in Q16, by repeated squaring of the mantissa.
fn log2q(x: u64) -> i64 {
    let e = 63 - x.leading_zeros() as i64;
    let mut y: u64 = if e >= 31 { x >> (e - 31) } else { x << (31 - e) };
    let mut f: i64 = 0;
    for _ in 0..16 {
        y = (y * y) >> 31;
        f <<= 1;
        if y >= (1u64 << 32) {
            f |= 1;
            y >>= 1;
        }
    }
    (e << 16) + f
}

struct Fx {
    exp2: [u32; 256], // 2^(-j/256) in Q30, from the 256th root of two (eight integer square roots)
    logn: Vec<i32>,
}

impl Fx {
    fn new() -> Fx {
        let mut g: u128 = 2u128 << 60; // 2 in Q60
        for _ in 0..8 {
            g = isqrt128(g << 60);
        }
        let mut exp2 = [0u32; 256];
        let mut t: u128 = 1u128 << 60;
        for j in 0..256 {
            exp2[j] = (t >> 30) as u32;
            t = (t << 60) / g;
        }
        let mut logn = vec![0i32; (PRIOR as usize) * 255 + 2];
        for n in 1..logn.len() {
            logn[n] = log2q(n as u64) as i32;
        }
        Fx { exp2, logn }
    }
    #[inline]
    fn exp2neg(&self, a: i64) -> u64 {
        let i = a >> 16;
        if i >= 30 {
            return 1;
        }
        let j = ((a & 0xFFFF) >> 8) as usize;
        ((self.exp2[j] as u64) >> i).max(1)
    }
    // e[r] = 2^(z[r] - max z) in Q30; returns the sum.
    #[inline]
    fn softmax(&self, z: &[i64], e: &mut [u64]) -> u64 {
        let mut zm = i64::MIN;
        for &v in z {
            if v > zm {
                zm = v;
            }
        }
        let mut s = 0u64;
        for (r, &v) in z.iter().enumerate() {
            let x = self.exp2neg(zm - v);
            e[r] = x;
            s += x;
        }
        s
    }
}

#[derive(Clone)]
struct Word {
    name: String,
    rad: Vec<usize>,
    residue: bool,
    chained: bool,
    compose: HashMap<[u8; MAXK], u8>,
}

impl Word {
    fn new(spec: &str) -> Word {
        let (rad, residue, chained): (Vec<usize>, bool, bool) = match spec {
            "res579" => (vec![5, 7, 9], true, true),
            "res579free" => (vec![5, 7, 9], true, false),
            "pos488" => (vec![4, 8, 8], false, true),
            "pos1616" => (vec![16, 16], false, true),
            "bits" => (vec![2; 8], false, true),
            "class" => (vec![256], false, true),
            _ => panic!("unknown word {spec}"),
        };
        let mut w = Word { name: spec.to_string(), rad, residue, chained, compose: HashMap::new() };
        for u in 0..=255u8 {
            let d = w.digits(u);
            w.compose.insert(d, u);
        }
        w
    }
    #[inline]
    fn digits(&self, u: u8) -> [u8; MAXK] {
        let mut d = [0u8; MAXK];
        if self.residue {
            for (i, &m) in self.rad.iter().enumerate() {
                d[i] = (u as usize % m) as u8;
            }
        } else {
            let mut x = u as usize;
            for i in (0..self.rad.len()).rev() {
                d[i] = (x % self.rad[i]) as u8;
                x /= self.rad[i];
            }
        }
        d
    }
}

struct Table {
    stride: usize,
    cap: usize,
    data: Vec<u8>,
    displaced: u64,
    made: u64,
}

impl Table {
    fn new(m: usize, logcap: u32) -> Table {
        let cap = 1usize << logcap;
        let stride = 4 + m;
        Table { stride, cap, data: vec![0u8; (cap + WIN) * stride], displaced: 0, made: 0 }
    }
    #[inline]
    fn find(&self, key: u64, uid: u16) -> usize {
        let home = (key as usize) & (self.cap - 1);
        let tb = (((key >> 48) as u16) | 1).to_le_bytes();
        let ub = uid.to_le_bytes();
        for j in 0..WIN {
            let o = (home + j) * self.stride;
            let e = &self.data[o..o + 4];
            if e[2] == ub[0] && e[3] == ub[1] && e[0] == tb[0] && e[1] == tb[1] {
                return o;
            }
        }
        usize::MAX
    }
    fn make(&mut self, key: u64, uid: u16) -> usize {
        let home = (key as usize) & (self.cap - 1);
        let tb = (((key >> 48) as u16) | 1).to_le_bytes();
        let ub = uid.to_le_bytes();
        let mut best = usize::MAX;
        let mut bestc = u32::MAX;
        for j in 0..WIN {
            let o = (home + j) * self.stride;
            if self.data[o + 2] == 0 && self.data[o + 3] == 0 {
                best = o;
                bestc = u32::MAX;
                break;
            }
            let c: u32 = self.data[o + 4..o + self.stride].iter().map(|&x| x as u32).sum();
            if c < bestc {
                bestc = c;
                best = o;
            }
        }
        if bestc != u32::MAX {
            self.displaced += 1;
        }
        self.made += 1;
        self.data[best..best + self.stride].fill(0);
        self.data[best] = tb[0];
        self.data[best + 1] = tb[1];
        self.data[best + 2] = ub[0];
        self.data[best + 3] = ub[1];
        best
    }
    fn purge(&mut self, dead: &[bool]) {
        for s in 0..self.cap + WIN {
            let o = s * self.stride;
            let uid = u16::from_le_bytes([self.data[o + 2], self.data[o + 3]]) as usize;
            if uid != 0 && dead[uid] {
                self.data[o..o + self.stride].fill(0);
            }
        }
    }
    // sites holding total charge 1, 2 to 3, 4 to 15, 16 or more
    fn census(&self) -> [usize; 4] {
        let mut h = [0usize; 4];
        for s in 0..self.cap + WIN {
            let o = s * self.stride;
            if self.data[o + 2] != 0 || self.data[o + 3] != 0 {
                let c: u32 = self.data[o + 4..o + self.stride].iter().map(|&x| x as u32).sum();
                let b = if c <= 1 { 0 } else if c <= 3 { 1 } else if c <= 15 { 2 } else { 3 };
                h[b] += 1;
            }
        }
        h
    }
    fn live(&self) -> usize {
        let mut n = 0;
        for s in 0..self.cap + WIN {
            let o = s * self.stride;
            if self.data[o + 2] != 0 || self.data[o + 3] != 0 {
                n += 1;
            }
        }
        n
    }
}

#[derive(Clone)]
struct Ring {
    uid: u16,
    mask: u64,
    seed: u64,
    w: [[i32; NB]; MAXK],
    g2: [[u64; NB]; MAXK],
    standing: bool,
    born: u32,
    save: i64,
    loo: i64,
    rate: i64,
    ever: bool,
}

#[inline]
fn bucket(c: u32) -> usize {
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

#[inline]
fn upd(w: &mut i32, g2: &mut u64, g: i64) {
    let gq = g >> 4; // Q12
    *g2 = *g2 - (*g2 >> 12) + (gq * gq) as u64;
    let s = isqrt64(*g2) as i64 + 16;
    let dw = ((g << 12) / s) >> 2;
    *w = (*w as i64 + dw).clamp(-16 * ONE, 16 * ONE) as i32;
}

struct Machine {
    word: Word,
    kd: usize,
    tabs: Vec<Table>,
    rings: Vec<Ring>,
    fx: Fx,
    next_uid: u16,
    lap: u32,
    failed: HashMap<u64, u32>,
    rng: u64,
    founding: bool,
    rmax: usize,
    maxbits: u32,
    events: Vec<String>,
    founded: u32,
    rested: u32,
    valid_last: HashMap<u64, Vec<bool>>,
    keep_form: bool,
    dormant: HashMap<u64, Ring>,
    woken: u32,
    ellbuf: Vec<[i32; MAXM]>,
    by_tension: bool,
    mean_news: [i64; MAXK],
    skipped: u64,
}

fn ring_hash(seed: u64, mask: u64, kd: usize, hist: &[[u8; MAXK]; LAGS]) -> u64 {
    let mut h = seed;
    let mut mm = mask;
    while mm != 0 {
        let b = mm.trailing_zeros() as usize;
        mm &= mm - 1;
        h = mix(h, hist[b / kd][b % kd] as u64 + 1);
    }
    h
}

impl Machine {
    fn new(word: Word, logcap: u32, founding: bool, rmax: usize) -> Machine {
        let kd = word.rad.len();
        let tabs = word.rad.iter().map(|&m| Table::new(m, if m > 64 { logcap - 2 } else { logcap })).collect();
        let mut m = Machine {
            word,
            kd,
            tabs,
            rings: Vec::new(),
            fx: Fx::new(),
            next_uid: 1,
            lap: 0,
            failed: HashMap::new(),
            rng: 0x243F_6A88_85A3_08D3,
            founding,
            rmax,
            maxbits: (6 * kd) as u32,
            events: Vec::new(),
            founded: 0,
            rested: 0,
            valid_last: HashMap::new(),
            keep_form: false,
            dormant: HashMap::new(),
            woken: 0,
            ellbuf: vec![[0i32; MAXM]; MAXR],
            by_tension: false,
            mean_news: [0; MAXK],
            skipped: 0,
        };
        m.add_ring(0, true, ONE as i32);
        m
    }
    fn rnd(&mut self) -> u64 {
        self.rng ^= self.rng << 13;
        self.rng ^= self.rng >> 7;
        self.rng ^= self.rng << 17;
        self.rng.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }
    fn add_ring(&mut self, mask: u64, standing: bool, w0: i32) {
        let uid = self.next_uid;
        self.next_uid += 1;
        self.rings.push(Ring {
            uid,
            mask,
            seed: mix(0xABCD_EF01_2345_6789, mask.wrapping_add(uid as u64 * 0x1_0000_0000_0001)),
            w: [[w0; NB]; MAXK],
            g2: [[0; NB]; MAXK],
            standing,
            born: self.lap,
            save: 0,
            loo: 0,
            rate: 0,
            ever: standing,
        });
    }
    fn describe(&self, mask: u64) -> String {
        if mask == 0 {
            return "(none: the unit's own frequency)".to_string();
        }
        let mut s = String::new();
        for lag in 0..LAGS {
            let mut ds = String::new();
            for k in 0..self.kd {
                if mask >> (lag * self.kd + k) & 1 == 1 {
                    if self.kd > 4 {
                        ds.push_str(&format!("{k}"));
                    } else {
                        if !ds.is_empty() {
                            ds.push('.');
                        }
                        ds.push_str(&format!("{}", self.word.rad[k]));
                    }
                }
            }
            if !ds.is_empty() {
                if !s.is_empty() {
                    s.push(' ');
                }
                let whole = (0..self.kd).all(|k| mask >> (lag * self.kd + k) & 1 == 1);
                if whole {
                    s.push_str(&format!("{}back[whole]", lag + 1));
                } else {
                    s.push_str(&format!("{}back[{}]", lag + 1, ds));
                }
            }
        }
        s
    }

    // One place: reads the unit u at the face, and (if learn) charges every store it reached.
    // Returns the news of the place in Q16 bits.
    fn place(&mut self, hist: &[[u8; MAXK]; LAGS], u: u8, learn: bool, measure: bool, loo: bool) -> i64 {
        let n = self.rings.len();
        let kd = self.kd;
        let d = self.word.digits(u);
        let mut hr = [0u64; MAXR];
        for i in 0..n {
            hr[i] = ring_hash(self.rings[i].seed, self.rings[i].mask, kd, hist);
        }
        let mut total: i64 = 0;
        let mut pre: u64 = 0x5151;
        let mut ell = std::mem::take(&mut self.ellbuf);
        let mut slot = [usize::MAX; MAXR];
        let mut key = [0u64; MAXR];
        let mut bk = [0usize; MAXR];
        let mut zraw = [0i64; MAXM];
        let mut z = [0i64; MAXM];
        let mut z2 = [0i64; MAXM];
        let mut e = [0u64; MAXM];
        let mut e2 = [0u64; MAXM];
        let mut t = [0i64; MAXM];
        let mut pall = [[0u64; 16]; 3];
        for k in 0..kd {
            let m = self.word.rad[k];
            let pkk = if self.word.chained { mix(pre, k as u64 + 77) } else { mix(0x5151, k as u64 + 77) };
            for i in 0..n {
                if !learn && !self.rings[i].standing {
                    slot[i] = usize::MAX;
                    continue;
                }
                key[i] = mix(hr[i], pkk);
                let o = self.tabs[k].find(key[i], self.rings[i].uid);
                slot[i] = o;
                if o != usize::MAX {
                    let c = &self.tabs[k].data[o + 4..o + 4 + m];
                    let mut tot: u32 = 0;
                    for &x in c {
                        tot += x as u32;
                    }
                    let lt = log2q((PRIOR * tot + m as u32) as u64) as i32;
                    for r in 0..m {
                        ell[i][r] = self.fx.logn[(PRIOR * c[r] as u32 + 1) as usize] - lt;
                    }
                    bk[i] = bucket(tot);
                }
            }
            for r in 0..m {
                zraw[r] = 0;
            }
            for i in 0..n {
                if self.rings[i].standing && slot[i] != usize::MAX {
                    let w = self.rings[i].w[k][bk[i]] as i64;
                    for r in 0..m {
                        zraw[r] += w * ell[i][r] as i64;
                    }
                }
            }
            for r in 0..m {
                z[r] = zraw[r] >> 16;
            }
            let s = self.fx.softmax(&z[..m], &mut e[..m]);
            let tk = d[k] as usize;
            let ls = log2q(s);
            let mut code = ls - log2q(e[tk]);
            if self.word.residue && self.word.chained && k == kd - 1 {
                // the last ring's face is read over the sites that name a unit
                let vkey = pre;
                if !self.valid_last.contains_key(&vkey) {
                    let mut v = vec![false; m];
                    for r in 0..m {
                        let mut dd = d;
                        dd[k] = r as u8;
                        v[r] = self.word.compose.contains_key(&dd);
                    }
                    self.valid_last.insert(vkey, v);
                }
                let v = &self.valid_last[&vkey];
                let mut sv = 0u64;
                for r in 0..m {
                    if v[r] {
                        sv += e[r];
                    }
                }
                code = log2q(sv.max(1)) - log2q(e[tk]);
            }
            total += code;
            if !self.word.chained && k < 3 {
                for r in 0..m {
                    pall[k][r] = (e[r] << 16) / s;
                }
            }
            if learn {
                for r in 0..m {
                    t[r] = -(((e[r] << 16) / s) as i64);
                }
                t[tk] += ONE;
                if loo {
                    for i in 0..n {
                        if self.rings[i].standing && slot[i] != usize::MAX {
                            let w = self.rings[i].w[k][bk[i]] as i64;
                            if w == 0 {
                                continue;
                            }
                            for r in 0..m {
                                z2[r] = (zraw[r] - w * ell[i][r] as i64) >> 16;
                            }
                            let s2 = self.fx.softmax(&z2[..m], &mut e2[..m]);
                            let c2 = log2q(s2) - log2q(e2[tk]);
                            self.rings[i].loo += c2 - (ls - log2q(e[tk]));
                        }
                    }
                }
                for i in 0..n {
                    if !self.rings[i].standing && slot[i] != usize::MAX {
                        let w = self.rings[i].w[k][bk[i]] as i64;
                        for r in 0..m {
                            z2[r] = (zraw[r] + w * ell[i][r] as i64) >> 16;
                        }
                        let s2 = self.fx.softmax(&z2[..m], &mut e2[..m]);
                        let c2 = log2q(s2) - log2q(e2[tk]);
                        if measure {
                            self.rings[i].save += (ls - log2q(e[tk])) - c2;
                        }
                        let mut g: i64 = 0;
                        for r in 0..m {
                            let tr = (if r == tk { ONE } else { 0 }) - ((e2[r] << 16) / s2) as i64;
                            g += tr * ell[i][r] as i64;
                        }
                        let b = bk[i];
                        let ring = &mut self.rings[i];
                        upd(&mut ring.w[k][b], &mut ring.g2[k][b], g >> 16);
                    }
                }
                for i in 0..n {
                    if self.rings[i].standing && slot[i] != usize::MAX {
                        let mut g: i64 = 0;
                        for r in 0..m {
                            g += t[r] * ell[i][r] as i64;
                        }
                        let b = bk[i];
                        let ring = &mut self.rings[i];
                        upd(&mut ring.w[k][b], &mut ring.g2[k][b], g >> 16);
                    }
                }
                // A site is founded where the standing rings could not bridge the place:
                // where this digit's news stood above the face's own running level.
                let news_k = ls - log2q(e[tk]);
                let found_here = !self.by_tension || news_k > self.mean_news[k];
                self.mean_news[k] += (news_k - self.mean_news[k]) >> 10;
                for pass in 0..2 {
                    for i in 0..n {
                        let o = if pass == 0 {
                            slot[i]
                        } else if slot[i] == usize::MAX {
                            if found_here {
                                self.tabs[k].make(key[i], self.rings[i].uid)
                            } else {
                                self.skipped += 1;
                                usize::MAX
                            }
                        } else {
                            usize::MAX
                        };
                        if o == usize::MAX {
                            continue;
                        }
                        let c = &mut self.tabs[k].data[o + 4..o + 4 + m];
                        c[tk] += 1;
                        if c[tk] == 255 {
                            for x in c.iter_mut() {
                                *x >>= 1;
                            }
                        }
                    }
                }
            }
            pre = mix(pre, d[k] as u64 + 1);
        }
        if !self.word.chained {
            // rings read apart: the code of the unit is read over the tuples that name a unit
            let mut zv: u64 = 0;
            for v in 0..=255u8 {
                let dv = self.word.digits(v);
                let mut p: u64 = 1;
                for k in 0..kd {
                    p *= pall[k][dv[k] as usize];
                }
                zv += p;
            }
            total += log2q(zv.max(1)) - (16 * kd as i64) * ONE;
        }
        self.ellbuf = ell;
        total
    }

    fn end_lap(&mut self, places_measured: usize, places_loo: usize) {
        self.lap += 1;
        if !self.founding {
            for r in self.rings.iter_mut() {
                r.rate = r.loo / places_loo.max(1) as i64;
                r.loo = 0;
            }
            return;
        }
        for r in self.rings.iter_mut() {
            if r.standing {
                r.rate = r.loo / places_loo.max(1) as i64;
            } else {
                r.rate = r.save / places_measured.max(1) as i64;
            }
            r.loo = 0;
            r.save = 0;
        }
        let mut cand: Vec<usize> = (0..self.rings.len()).filter(|&i| !self.rings[i].standing).collect();
        cand.sort_by_key(|&i| -self.rings[i].rate);
        let mut dead = vec![false; 65536];
        let mut taken = 0;
        let lap = self.lap;
        for &ci in cand.iter() {
            let rate = self.rings[ci].rate;
            let mut found = false;
            if taken < FMAX && rate > GRAIN {
                let nstand = self.rings.iter().filter(|r| r.standing).count();
                if nstand < self.rmax {
                    found = true;
                } else {
                    let weakest = (0..self.rings.len())
                        .filter(|&i| self.rings[i].standing && self.rings[i].mask != 0 && self.rings[i].born + 1 < lap)
                        .min_by_key(|&i| self.rings[i].rate);
                    if let Some(wi) = weakest {
                        if rate > self.rings[wi].rate {
                            let desc = self.describe(self.rings[wi].mask);
                            self.events.push(format!(
                                "lap {:3}  rests    {:<44} its saving had fallen to {:.4} bits a place",
                                lap,
                                desc,
                                self.rings[wi].rate as f64 / ONE as f64
                            ));
                            self.rings[wi].standing = false;
                            self.rings[wi].rate = i64::MIN;
                            if self.keep_form {
                                let r = self.rings[wi].clone();
                                self.dormant.insert(r.mask, r);
                            } else {
                                dead[self.rings[wi].uid as usize] = true;
                            }
                            self.failed.insert(self.rings[wi].mask, lap);
                            self.rested += 1;
                            found = true;
                        }
                    }
                }
            }
            if found {
                taken += 1;
                self.founded += 1;
                let desc = self.describe(self.rings[ci].mask);
                self.events.push(format!(
                    "lap {:3}  founded  {:<44} saving {:.4} bits a place",
                    lap,
                    desc,
                    rate as f64 / ONE as f64
                ));
                if self.rings[ci].ever {
                    self.woken += 1;
                }
                self.rings[ci].standing = true;
                self.rings[ci].ever = true;
                self.rings[ci].born = lap;
            } else {
                if self.keep_form && self.rings[ci].ever {
                    let r = self.rings[ci].clone();
                    self.dormant.insert(r.mask, r);
                } else {
                    dead[self.rings[ci].uid as usize] = true;
                }
                self.failed.insert(self.rings[ci].mask, lap);
            }
        }
        self.rings.retain(|r| r.standing);
        for t in self.tabs.iter_mut() {
            t.purge(&dead);
        }
        self.propose();
    }

    fn propose(&mut self) {
        let mut order: Vec<usize> = (0..self.rings.len()).collect();
        order.sort_by_key(|&i| -self.rings[i].rate);
        let ns = order.len();
        let mut have: Vec<u64> = self.rings.iter().map(|r| r.mask).collect();
        let mut added = 0;
        let mut tries = 0;
        while added < KTRIAL && tries < 4000 {
            tries += 1;
            let pick = |s: &mut Machine| -> u64 {
                let x = (s.rnd() >> 11) as f64 / (1u64 << 53) as f64;
                let i = ((x * x) * ns as f64) as usize;
                s.rings[order[i.min(ns - 1)]].mask
            };
            let a = pick(self);
            let mask = if self.rnd() % 2 == 0 || ns < 2 {
                // a standing ring times one base source; nearer lags are drawn more often
                let x = (self.rnd() >> 11) as f64 / (1u64 << 53) as f64;
                let lag = ((x * x) * LAGS as f64) as usize;
                let k = (self.rnd() % self.kd as u64) as usize;
                a | 1u64 << (lag.min(LAGS - 1) * self.kd + k)
            } else {
                a | pick(self)
            };
            if mask == 0 || mask.count_ones() > self.maxbits || have.contains(&mask) {
                continue;
            }
            if let Some(&l) = self.failed.get(&mask) {
                let wait = if self.dormant.contains_key(&mask) { 4 } else { 16 };
                if self.lap < l + wait {
                    continue;
                }
            }
            have.push(mask);
            if let Some(mut r) = self.dormant.remove(&mask) {
                // a rested ring wakes with the form it kept: its stores and its exponents
                r.standing = false;
                r.save = 0;
                r.loo = 0;
                self.rings.push(r);
            } else {
                self.add_ring(mask, false, 0);
            }
            added += 1;
        }
    }

    // The same step run forward: each digit of the next unit is released from the face.
    fn release(&mut self, hist: &[[u8; MAXK]; LAGS]) -> u8 {
        let n = self.rings.len();
        let kd = self.kd;
        let mut hr = [0u64; MAXR];
        for i in 0..n {
            hr[i] = ring_hash(self.rings[i].seed, self.rings[i].mask, kd, hist);
        }
        for _attempt in 0..16 {
            let mut d = [0u8; MAXK];
            let mut pre: u64 = 0x5151;
            for k in 0..kd {
                let m = self.word.rad[k];
                let pkk = if self.word.chained { mix(pre, k as u64 + 77) } else { mix(0x5151, k as u64 + 77) };
                let mut zraw = [0i64; MAXM];
                for i in 0..n {
                    if !self.rings[i].standing {
                        continue;
                    }
                    let o = self.tabs[k].find(mix(hr[i], pkk), self.rings[i].uid);
                    if o == usize::MAX {
                        continue;
                    }
                    let c = &self.tabs[k].data[o + 4..o + 4 + m];
                    let mut tot: u32 = 0;
                    for &x in c {
                        tot += x as u32;
                    }
                    let lt = log2q((PRIOR * tot + m as u32) as u64) as i32;
                    let w = self.rings[i].w[k][bucket(tot)] as i64;
                    for r in 0..m {
                        zraw[r] += w * (self.fx.logn[(PRIOR * c[r] as u32 + 1) as usize] - lt) as i64;
                    }
                }
                let mut z = [0i64; MAXM];
                for r in 0..m {
                    z[r] = zraw[r] >> 16;
                }
                let mut e = [0u64; MAXM];
                let s = self.fx.softmax(&z[..m], &mut e[..m]);
                let mut x = self.rnd() % s;
                let mut pickr = m - 1;
                for r in 0..m {
                    if x < e[r] {
                        pickr = r;
                        break;
                    }
                    x -= e[r];
                }
                d[k] = pickr as u8;
                pre = mix(pre, d[k] as u64 + 1);
            }
            if let Some(&u) = self.word.compose.get(&d) {
                return u;
            }
        }
        b' '
    }
}

fn push(hist: &mut [[u8; MAXK]; LAGS], d: [u8; MAXK]) {
    for l in (1..LAGS).rev() {
        hist[l] = hist[l - 1];
    }
    hist[0] = d;
}

fn show(b: &[u8]) -> String {
    String::from_utf8_lossy(b).replace('\r', "")
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let spec = &args[1];
    let mode = &args[2]; // found | hand
    let dir = &args[3];
    let limit: usize = args.get(4).map(|s| s.parse().unwrap()).unwrap_or(usize::MAX);
    let logcap: u32 = args.get(5).map(|s| s.parse().unwrap()).unwrap_or(24);
    let rmax: usize = args.get(6).map(|s| s.parse().unwrap()).unwrap_or(40);
    let regs = ["prose", "lean", "rust"];
    let diet: Vec<Vec<u8>> = regs.iter().map(|r| fs::read(format!("{dir}/diet_{r}.bin")).unwrap()).collect();
    let held: Vec<Vec<u8>> = regs.iter().map(|r| fs::read(format!("{dir}/held_{r}.bin")).unwrap()).collect();
    let word = Word::new(spec);
    let keep: bool = args.get(7).map(|s| s == "1").unwrap_or(false);
    let mut m = Machine::new(word.clone(), logcap, mode == "found", rmax);
    m.keep_form = keep;
    m.by_tension = args.get(8).map(|s| s == "1").unwrap_or(false);
    if mode == "hand" {
        // the control whose structure enters by command: the whole units 1 to 6 behind
        m.rings[0].w = [[(ONE * 3 / 10) as i32; NB]; MAXK];
        for order in 1..=6 {
            let mut mask = 0u64;
            for lag in 0..order {
                for k in 0..m.kd {
                    mask |= 1u64 << (lag * m.kd + k);
                }
            }
            m.add_ring(mask, true, (ONE * 3 / 10) as i32);
        }
    } else {
        m.propose();
    }
    let npass = diet.iter().map(|d| d.len() / PASSAGE).min().unwrap().min(limit);
    let mut acc = vec![[0i64; 10]; 3];
    let mut cnt = vec![[0u64; 10]; 3];
    let t0 = Instant::now();
    let mut in_lap = 0usize;
    let mut meas = 0usize;
    let mut loos = 0usize;
    let mut places: u64 = 0;
    let mut last_t = Instant::now();
    let mut last_places = 0u64;
    let mut speed_end = 0.0f64;
    for p in 0..npass {
        for reg in 0..3 {
            let pas = &diet[reg][p * PASSAGE..(p + 1) * PASSAGE];
            let mut hist = [[255u8; MAXK]; LAGS];
            for &u in pas {
                let measure = in_lap >= LAP / 2;
                let loo = places & 3 == 0;
                let code = m.place(&hist, u, true, measure, loo);
                let dec = p * 10 / npass;
                acc[reg][dec] += code;
                cnt[reg][dec] += 1;
                push(&mut hist, word.digits(u));
                places += 1;
                in_lap += 1;
                if measure {
                    meas += 1;
                }
                if loo {
                    loos += 1;
                }
                if in_lap == LAP {
                    m.end_lap(meas, loos);
                    in_lap = 0;
                    meas = 0;
                    loos = 0;
                    if m.lap % 8 == 0 {
                        let dt = last_t.elapsed().as_secs_f64();
                        speed_end = (places - last_places) as f64 / dt;
                        eprintln!(
                            "lap {} places {} standing {} founded {} rested {} {:.0} places/s",
                            m.lap,
                            places,
                            m.rings.iter().filter(|r| r.standing).count(),
                            m.founded,
                            m.rested,
                            speed_end
                        );
                        last_t = Instant::now();
                        last_places = places;
                    }
                }
            }
        }
    }
    let secs = t0.elapsed().as_secs_f64();
    println!("# word {}  mode {}  passages a register {}  places {}", spec, mode, npass, places);
    println!("# wall {:.1} s, {:.0} places a second over the whole diet, {:.0} at the end, one CPU core", secs, places as f64 / secs, speed_end);
    println!("\n## News at the face while she reads the diet, bits an octet, by register and by tenth of the diet");
    for reg in 0..3 {
        let row: Vec<String> = (0..10).map(|d| format!("{:.3}", acc[reg][d] as f64 / ONE as f64 / cnt[reg][d].max(1) as f64)).collect();
        println!("{:5}  {}", regs[reg], row.join("  "));
    }
    // drop the rings still on trial before the frozen reads
    m.rings.retain(|r| r.standing);
    println!("\n## Unseen files, read with no deposit, bits an octet");
    let mut strip: Vec<(u8, i64)> = Vec::new();
    for reg in 0..3 {
        let mut tot = 0i64;
        let mut n = 0u64;
        for pas in held[reg].chunks(PASSAGE) {
            let mut hist = [[255u8; MAXK]; LAGS];
            for &u in pas {
                let c = m.place(&hist, u, false, false, false);
                if reg == 0 {
                    strip.push((u, c));
                }
                tot += c;
                n += 1;
                push(&mut hist, word.digits(u));
            }
        }
        println!("{:5}  {:.3}", regs[reg], tot as f64 / ONE as f64 / n as f64);
    }
    println!("\n## Standing rings at the end ({}), by what each alone saves (bits a place, leave-one-out over the last lap)", m.rings.len());
    let mut order: Vec<usize> = (0..m.rings.len()).collect();
    order.sort_by_key(|&i| -m.rings[i].rate);
    for &i in &order {
        let r = &m.rings[i];
        println!(
            "{:<52} born lap {:3}  saves {:.4}  exponent at a well-charged site {:.2}",
            m.describe(r.mask),
            r.born,
            r.rate as f64 / ONE as f64,
            (0..m.kd).map(|k| r.w[k][7] as f64).sum::<f64>() / m.kd as f64 / ONE as f64
        );
    }
    println!("\n## Founding: {} founded ({} of them woken from rest with their form), {} rested, {} resting now, {} laps", m.founded, m.woken, m.rested, m.dormant.len(), m.lap);
    for (i, e) in m.events.iter().enumerate() {
        if i < 60 || i + 12 >= m.events.len() {
            println!("{e}");
        } else if i == 60 {
            println!("  ...");
        }
    }
    println!("\n## Stores (sites not founded because the place was already bridged: {})", m.skipped);
    for (k, t) in m.tabs.iter().enumerate() {
        println!("digit {} (ring of {}): {} sites hold charge of {} made, {} displaced; room {}", k, m.word.rad[k], t.live(), t.made, t.displaced, t.cap);
        let h = t.census();
        println!("   by total charge: {} sites charged once, {} two or three times, {} four to fifteen, {} sixteen or more", h[0], h[1], h[2], h[3]);
    }
    println!("\n## Writes (the same step run forward from an unseen prompt, no deposit)");
    for reg in 0..3 {
        for (j, off) in [0usize, 20000, 40000].iter().enumerate() {
            let src = &held[reg][*off..];
            // start at a line start
            let st = src.iter().position(|&b| b == b'\n').unwrap_or(0) + 1;
            let prompt = &src[st..st + 120];
            let refr = &src[st + 120..st + 120 + 200];
            let mut hist = [[255u8; MAXK]; LAGS];
            for &u in prompt {
                push(&mut hist, word.digits(u));
            }
            let mut out = Vec::new();
            for _ in 0..360 {
                let u = m.release(&hist);
                out.push(u);
                push(&mut hist, word.digits(u));
            }
            println!("--- {} {} PROMPT\n{}\n--- {} {} REFERENCE\n{}\n--- {} {} SHE WROTE\n{}\n", regs[reg], j, show(prompt), regs[reg], j, show(refr), regs[reg], j, show(&out));
        }
    }
    println!("## News along one unseen prose stretch (bits at each octet, 0 to 9, + for ten or more)");
    let mut st = 0;
    'outer: for i in 200..strip.len().saturating_sub(120) {
        if strip[i - 1].0 == b'\n' && (i..i + 110).all(|j| strip[j].0 >= 32 && strip[j].0 < 127) {
            st = i;
            break 'outer;
        }
    }
    let line: String = (st..st + 110).map(|j| strip[j].0 as char).collect();
    let bits: String = (st..st + 110)
        .map(|j| {
            let b = ((strip[j].1 as f64 / ONE as f64) + 0.5) as i64;
            if b >= 10 { '+' } else { (b'0' + b.max(0) as u8) as char }
        })
        .collect();
    println!("{line}\n{bits}");
    println!("\n## Unseen files, read live (she deposits as she reads; no founding), bits an octet");
    for reg in 0..3 {
        let mut tot = 0i64;
        let mut n = 0u64;
        for pas in held[reg].chunks(PASSAGE) {
            let mut hist = [[255u8; MAXK]; LAGS];
            for &u in pas {
                let c = m.place(&hist, u, true, false, false);
                tot += c;
                n += 1;
                push(&mut hist, word.digits(u));
            }
        }
        println!("{:5}  {:.3}", regs[reg], tot as f64 / ONE as f64 / n as f64);
    }
}
