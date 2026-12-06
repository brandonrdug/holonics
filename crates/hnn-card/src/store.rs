//! Her store as the commands read it (the exterior): passages drawn from the store's training documents for her diet, her held rows,
//! and the panel's prompts. Nothing here is machinery: it cuts octets and hands them to the level.

use std::fs::File;
use std::os::unix::fs::FileExt;

type Res<T> = Result<T, Box<dyn std::error::Error>>;

/// The diet's slices and the share of passages each is drawn for. `agent-inferred`: the store table's shares for its five slices
/// (code 40, web 20, science 20, books 12, wikidata 8) scaled to 77, then theory, logic and acts, which her line reads and the panel
/// judges, and the image and sound slices so the panel can read them.
const DIET: [(&str, u32); 10] = [
    ("code", 30),
    ("web", 15),
    ("science", 15),
    ("books", 10),
    ("wikidata", 7),
    ("theory", 7),
    ("logic", 7),
    ("acts", 5),
    ("raster", 2),
    ("wave", 2),
];

/// The longest passage drawn: a window of a document, as the premise read's passages.
const PASSAGE: u64 = 4096;

struct Slice {
    name: &'static str,
    share: u32,
    file: File,
    docs: Vec<(u64, u64)>,
    /// The reader's place in the slice (`reader`): the pieces begun on its golden walk, the octets of the current piece read, the
    /// walk's stride and the slice's own clock.
    begun: u64,
    at: u64,
    stride: u64,
    clock: u128,
    /// The slice's retained mass (`forget`): what the stores still hold of it, in places on `2^-16`, the opening's unit and every place
    /// read, leaked over its lifetime; and the tick it was last leaked to.
    mass: u64,
    seen: u64,
}

/// [definition] The walk's estimates by slice, handed from the lap's loop to the cutting thread (the formal thread's record of
/// December 6, §1a): each slice's lifetime `tau_s` in ticks (places cut) and its free directions `d_s` (on `2^-16` of a bit, a place
/// times a place), zero where not yet read.
#[derive(Clone, Default)]
pub struct Law {
    pub tau: Vec<u64>,
    pub d: Vec<u64>,
}

/// The walk's law lap by lap, shared by the lap's loop that reads it and the thread that cuts the diet ahead of the card. The cutter
/// reads the law of a fixed lap for each section (`Diet::begin`), so what it cuts does not depend on how far ahead it runs. Until
/// December 6 it read the law as it stood, a lap or two late by the host's load: the line's runs from nothing moved with it
/// (the level-0 record, §57).
pub struct Laws {
    v: std::sync::Mutex<Vec<Law>>,
    ready: std::sync::Condvar,
}

impl Laws {
    pub fn new(first: Law) -> std::sync::Arc<Laws> {
        std::sync::Arc::new(Laws { v: std::sync::Mutex::new(vec![first]), ready: std::sync::Condvar::new() })
    }
    /// The law after `k` laps, waiting for the lap's loop to read it.
    fn at(&self, k: usize) -> Res<Law> {
        let mut v = self.v.lock().map_err(|_| "the walk's lock")?;
        while v.len() <= k {
            v = self.ready.wait(v).map_err(|_| "the walk's lock")?;
        }
        Ok(v[k].clone())
    }
    fn last(&self) -> Res<Law> {
        let v = self.v.lock().map_err(|_| "the walk's lock")?;
        Ok(v[v.len() - 1].clone())
    }
    fn push(&self, law: Law) -> Res<()> {
        self.v.lock().map_err(|_| "the walk's lock")?.push(law);
        self.ready.notify_all();
        Ok(())
    }
}

/// The retained mass's unit: a place, on `2^-16`.
const PLACE: u64 = 1 << holonics_hnn::word::FACE_BITS;

/// [definition] A retained mass leaked over `k` ticks of a lifetime `tau`: `1 + (N - 1) (1 - 1/tau)^k`, the opening's unit kept
/// (`retained_mass`); the factor's powers squared from it, multiplied from the lowest digit of `k`.
pub fn leaked(mass: u64, tau: u64, k: u64) -> u64 {
    if tau == 0 || k == 0 || mass <= PLACE {
        return mass;
    }
    let mut f: Option<u64> = None;
    let mut p = u64::MAX - u64::MAX / tau;
    let mut k = k;
    while k > 0 {
        if k & 1 == 1 {
            f = Some(f.map_or(p, |a| holonics_hnn::word::mulhi(a, p)));
        }
        p = holonics_hnn::word::mulhi(p, p);
        k >>= 1;
    }
    PLACE + f.map_or(mass - PLACE, |f| holonics_hnn::word::mulhi(mass - PLACE, f))
}

/// [definition] The walk's estimator (the formal thread's record of December 6, §1a), read on the lap's loop. Each slice keeps its
/// retained mass as the walk leaks it, and at every lap that read it the point (`1/(2 N_s)`, her news a place on it): a least-squares
/// line through those points, five running sums, gives its free directions `d_s` (the slope, since the excess is `d_s/(2 N_s)`) and
/// its floor. Its lifetime is read from the rise of its excess between two reads with laps unread between them, `alpha d/tau` with
/// `alpha` one (`lifetime_from_rise`), pooled as the sum of the gaps' ticks over the sum of their rises in nats; until a rise is read,
/// it is the stores' own lifetime, `1/(delta + h ln 2)` with `delta` the sites displaced and `h` the sites halved at their fill, a tick
/// and a held site each (`agent-inferred`: a slice's sites turn over as the stores do).
pub struct Estimate {
    law: std::sync::Arc<Laws>,
    mass: Vec<u64>,
    sums: Vec<[i128; 5]>,
    last: Vec<Option<(u64, u64, i64)>>,
    rise: Vec<(u128, u128)>,
    tick: u64,
    lap: u64,
}

impl Estimate {
    pub fn new(law: std::sync::Arc<Laws>, n: usize) -> Estimate {
        Estimate { law, mass: vec![PLACE; n], sums: vec![[0; 5]; n], last: vec![None; n], rise: vec![(0, 0); n], tick: 0, lap: 0 }
    }

    /// One lap's reading: each slice's news summed and its places (`sums`), over `ticks` places cut in all; the stores' turnover in
    /// the lap: the sites held, halved and displaced.
    pub fn read(&mut self, sums: &[(i64, u64)], ticks: u64, held: u64, halved: u64, displaced: u64) -> Res<()> {
        let mut law = self.law.last()?;
        // the stores' lifetime in ticks: held sites times the lap's ticks over the sites lost, a halving losing ln 2 of a site
        let lost = u128::from(displaced) + ((u128::from(halved) * u128::from(holonics_hnn::word::LN2)) >> u64::BITS);
        let store_tau = if lost == 0 { 0 } else { u64::try_from(u128::from(held) * u128::from(ticks) / lost).unwrap_or(u64::MAX) };
        self.lap += 1;
        let x_one: i128 = 1 << (2 * holonics_hnn::word::FACE_BITS + u8::BITS);
        for (s, &(code, places)) in sums.iter().enumerate() {
            if self.rise[s].1 == 0 {
                law.tau[s] = store_tau;
            }
            self.mass[s] = leaked(self.mass[s], law.tau[s], ticks);
            if places == 0 {
                continue;
            }
            self.mass[s] += places << holonics_hnn::word::FACE_BITS;
            let y = code / places as i64;
            let x = x_one / (2 * i128::from((self.mass[s] >> holonics_hnn::word::FACE_BITS).max(1)));
            let m = &mut self.sums[s];
            for (v, a) in m.iter_mut().zip([1, x, i128::from(y), x * x, x * i128::from(y)]) {
                *v += a;
            }
            let (n, sx, sy, sxx, sxy) = (m[0], m[1], m[2], m[3], m[4]);
            let den = n * sxx - sx * sx;
            let mut floor = None;
            if n >= 3 && den > 0 {
                let num = n * sxy - sx * sy;
                if num > 0 {
                    law.d[s] = u64::try_from(num * x_one / den).unwrap_or(u64::MAX);
                }
                floor = Some((sy - num * sx / den) / n);
            }
            // the rise of the excess over the laps the slice sat unread
            if let (Some((lap0, t0, y0)), Some(b)) = (self.last[s], floor) {
                let (e0, e1) = (i128::from(y0) - b, i128::from(y) - b);
                if lap0 + 1 < self.lap && e0 > 0 && e1 > e0 {
                    let up = holonics_hnn::word::lg(e1 as u64) - holonics_hnn::word::lg(e0 as u64);
                    let r = &mut self.rise[s];
                    r.0 += u128::from(self.tick + ticks - t0);
                    r.1 += up as u128;
                    // tau = ticks / (rise in bits times ln 2), the rise on 2^-16 of a bit
                    let nats = (r.1 * u128::from(holonics_hnn::word::LN2)) >> u64::BITS;
                    law.tau[s] = u64::try_from((r.0 << holonics_hnn::word::FACE_BITS) / nats.max(1)).unwrap_or(u64::MAX);
                }
            }
            self.last[s] = Some((self.lap, self.tick + ticks, y));
        }
        self.tick += ticks;
        self.law.push(law)
    }

    /// The walk's state by slice, for its trace line: retained places, lifetime in ticks and free directions.
    pub fn shown(&self) -> Res<String> {
        let law = self.law.last()?;
        Ok((0..self.mass.len()).map(|s| format!("{}:{},{},{}", s, self.mass[s] >> holonics_hnn::word::FACE_BITS, law.tau[s], law.d[s])).collect::<Vec<_>>().join(" "))
    }
}

pub struct Diet {
    slices: Vec<Slice>,
    total: u32,
    rng: u64,
    /// The reader of line L's pass (the engine's `StorePass`, December 4, §6): each slice's documents read on its golden walk, each to
    /// its end, and the slice read next the one whose own clock stands furthest behind, the clocks moved by the places read over the
    /// slice's share of her news. Off, the passages are drawn at random as before.
    reader: bool,
    /// Each slice's tension, the news a place it delivered in the last lap read (`2^-16` of a bit), shared with the lap's loop; zero
    /// where unread.
    pub tension: std::sync::Arc<std::sync::Mutex<Vec<u64>>>,
    /// The walk with forgetting (`reader=2`, the formal thread's record of December 6, §1a): the slice read next the one whose read is
    /// worth most, `q_s tau_s d_s / (2 N_s^2)`, its retained mass `N_s` leaked over its lifetime; the estimates come from the lap's loop
    /// (`Estimate`), and the clock is the places cut.
    forget: bool,
    pub law: std::sync::Arc<Laws>,
    /// The section being cut: it reads the walk's law after the lap two before it (`begin`).
    section: usize,
    tick: u64,
}

/// [definition] The golden stride of `m` pieces (the engine's `passage::golden_stride`): the stride nearest `m (sqrt 5 - 1)/2` that is
/// coprime to `m`, so `k -> k g mod m` reads every piece once a pass and consecutive reads stand about 0.618 of the slice apart.
pub fn golden_stride(m: u64) -> u64 {
    if m <= 1 {
        return 1;
    }
    // m (sqrt 5 - 1)/2 in whole numbers: the floor of m sqrt 5 is the root of 5 m^2, so no grain is handed in
    let m2 = u128::from(m) * u128::from(m);
    let mut g = (((5 * m2).isqrt() - u128::from(m)) / 2).max(1) as u64;
    while gcd(g, m) != 1 {
        g += 1;
    }
    g % m
}

fn gcd(a: u64, b: u64) -> u64 {
    if b == 0 { a } else { gcd(b, a % b) }
}

/// A stream's place in its passage.
#[derive(Default)]
pub struct Cursor {
    bytes: Vec<u8>,
    pos: usize,
    slice: u8,
}

impl Diet {
    /// The diet's slices, and the worlds' (`tools/world_store.py`) at `world` passages in the diet's 100 where it is given.
    pub fn open(dir: &str, seed: u64, world: Option<u32>) -> Res<Diet> {
        let mut slices = Vec::new();
        for (name, share) in DIET.into_iter().chain(world.map(|w| ("world", w))) {
            let file = File::open(format!("{dir}/DOCS_{name}.bin"))?;
            let tsv = std::fs::read_to_string(format!("{dir}/DOCS_{name}.tsv"))?;
            let mut docs = Vec::new();
            let mut off = 0u64;
            for line in tsv.lines().skip(1) {
                let f: Vec<&str> = line.split('\t').collect();
                let len = f[1].parse::<u64>()? + f[2].parse::<u64>()?;
                docs.push((off, len));
                off += len;
            }
            let stride = golden_stride(docs.len() as u64);
            slices.push(Slice { name, share, file, docs, begun: 0, at: 0, stride, clock: 0, mass: PLACE, seen: 0 });
        }
        let total = slices.iter().map(|s| s.share).sum();
        let n = slices.len();
        let law = Law { tau: vec![0; n], d: vec![0; n] };
        Ok(Diet {
            slices,
            total,
            rng: 0x9E37_79B9_7F4A_7C15 ^ seed,
            reader: false,
            tension: std::sync::Arc::new(std::sync::Mutex::new(vec![0; n])),
            forget: false,
            law: Laws::new(law),
            section: 0,
            tick: 0,
        })
    }

    /// The reader on (`reader`).
    pub fn read_by_tension(&mut self) {
        self.reader = true;
    }

    /// The walk with forgetting on (`reader=2`).
    /// The cutter starts section `s` (from zero): it will read the walk's law after lap `s - 2`, the initial law for the first two.
    pub fn begin(&mut self, s: usize) {
        self.section = s;
    }

    pub fn read_by_value(&mut self) {
        self.reader = true;
        self.forget = true;
    }

    /// [definition] The slice the walk with forgetting reads next (§1a): every slice's retained mass leaked to now, then the largest
    /// `q_s tau_s d_s / (2 N_s^2)`, compared as its logarithm (`lg`, on `2^-16` of a bit) so no product leaves its word. A lifetime
    /// not yet read is the longest one read (the walk's age where none is); free directions not yet read are the most read, so an
    /// unread slice is read to learn them.
    fn value_next(&mut self) -> Res<usize> {
        let law = self.law.at(self.section.saturating_sub(1))?;
        let now = self.tick;
        for (s, sl) in self.slices.iter_mut().enumerate() {
            sl.mass = leaked(sl.mass, law.tau[s], now - sl.seen);
            sl.seen = now;
        }
        let tau_open = law.tau.iter().copied().max().filter(|&t| t > 0).unwrap_or(now.max(1));
        let d_open = law.d.iter().copied().max().filter(|&d| d > 0).unwrap_or(1);
        let lg = holonics_hnn::word::lg;
        (0..self.slices.len())
            .filter(|&i| !self.slices[i].docs.is_empty())
            .min_by_key(|&i| {
                let sl = &self.slices[i];
                let tau = if law.tau[i] > 0 { law.tau[i] } else { tau_open };
                let d = if law.d[i] > 0 { law.d[i] } else { d_open };
                (2 * lg((sl.mass >> holonics_hnn::word::FACE_BITS).max(1)) - lg(u64::from(sl.share).max(1)) - lg(tau) - lg(d), i)
            })
            .ok_or_else(|| "no slice to read".into())
    }

    /// [definition] The next passage of the reader: the slice whose clock stands furthest behind, its current piece on the golden walk
    /// read on from where the last passage left it, at most `PASSAGE` octets; the slice's clock moves by those octets over its share
    /// `p_s = share_s T_s / Z` (`Z` the shares' sum weighted by tension, a slice not yet read at the read ones' mean, every tension one
    /// before any is read), as the engine's `Cut::slice_weights` and `clock_step`.
    fn read_next(&mut self) -> Res<(usize, u64, u64)> {
        let t = self.tension.lock().map_err(|_| "the tension's lock")?.clone();
        let (flux, quota) = t.iter().zip(&self.slices).filter(|(v, _)| **v > 0).fold((0u128, 0u128), |(f, q), (v, s)| (f + u128::from(s.share) * u128::from(*v), q + u128::from(s.share)));
        let unread = if quota == 0 { 1 } else { (flux / quota).max(1) };
        let w: Vec<u128> = t.iter().map(|&v| if v > 0 { u128::from(v) } else { unread }).collect();
        let z: u128 = w.iter().zip(&self.slices).map(|(&w, s)| u128::from(s.share) * w).sum::<u128>().max(1);
        let si = if self.forget {
            self.value_next()?
        } else {
            (0..self.slices.len()).filter(|&i| !self.slices[i].docs.is_empty()).min_by_key(|&i| (self.slices[i].clock, i)).ok_or("no slice to read")?
        };
        let sl = &mut self.slices[si];
        let m = sl.docs.len() as u64;
        let (off, len) = sl.docs[((u128::from(sl.begun % m) * u128::from(sl.stride)) % u128::from(m)) as usize];
        let take = (len - sl.at.min(len)).min(PASSAGE);
        let at = sl.at;
        sl.at += take;
        if sl.at >= len {
            (sl.begun, sl.at) = (sl.begun + 1, 0);
        }
        sl.clock += u128::from(take) * z / (u128::from(sl.share) * w[si]).max(1);
        sl.mass += take << holonics_hnn::word::FACE_BITS;
        self.tick += take;
        Ok((si, off + at, take))
    }

    fn rnd(&mut self) -> u64 {
        self.rng ^= self.rng << 13;
        self.rng ^= self.rng >> 7;
        self.rng ^= self.rng << 17;
        self.rng.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }

    pub fn slices(&self) -> usize {
        self.slices.len()
    }

    pub fn name(&self, slice: u8) -> &'static str {
        self.slices[slice as usize].name
    }

    /// The stream's next unit, whether a passage starts at it, and its slice.
    pub fn next(&mut self, c: &mut Cursor) -> Res<(u8, bool, u8)> {
        let mut start = false;
        while c.pos >= c.bytes.len() && self.reader {
            let (si, at, take) = self.read_next()?;
            c.bytes.resize(take as usize, 0);
            self.slices[si].file.read_exact_at(&mut c.bytes, at)?;
            c.pos = 0;
            c.slice = si as u8;
            start = true;
        }
        while c.pos >= c.bytes.len() {
            let mut x = (self.rnd() % u64::from(self.total)) as u32;
            let mut si = 0;
            while x >= self.slices[si].share {
                x -= self.slices[si].share;
                si += 1;
            }
            let d = (self.rnd() % self.slices[si].docs.len() as u64) as usize;
            let (off, len) = self.slices[si].docs[d];
            let take = len.min(PASSAGE);
            let at = if len > take { self.rnd() % (len - take + 1) } else { 0 };
            c.bytes.resize(take as usize, 0);
            self.slices[si].file.read_exact_at(&mut c.bytes, off + at)?;
            c.pos = 0;
            c.slice = si as u8;
            start = true;
        }
        let u = c.bytes[c.pos];
        c.pos += 1;
        Ok((u, start, c.slice))
    }
}

/// A held row: its slice and its octets (the prompt's octet, then the text).
pub struct Row {
    pub label: String,
    pub slice: String,
    pub text: Vec<u8>,
}

fn unescape(t: &str) -> Vec<u8> {
    if let Some(h) = t.strip_prefix("hex:") {
        return (0..h.len() / 2).map(|i| u8::from_str_radix(&h[2 * i..2 * i + 2], 16).unwrap_or(0)).collect();
    }
    let b = t.as_bytes();
    let mut out = Vec::with_capacity(b.len());
    let mut i = 0;
    while i < b.len() {
        if b[i] == b'\\' && i + 1 < b.len() {
            out.push(match b[i + 1] {
                b'n' => b'\n',
                b't' => b'\t',
                b'r' => b'\r',
                b'\\' => b'\\',
                o => o,
            });
            i += 2;
        } else {
            out.push(b[i]);
            i += 1;
        }
    }
    out
}

/// Held rows (`label \t prompt \t text`, the label's second field the slice), as `read-strand-tension` reads them.
pub fn rows(path: &str) -> Res<Vec<Row>> {
    let mut v = Vec::new();
    for line in std::fs::read_to_string(path)?.lines() {
        let f: Vec<&str> = line.split('\t').collect();
        if f.len() < 3 {
            continue;
        }
        let mut text = unescape(f[1]);
        text.extend(unescape(f[2]));
        v.push(Row { label: f[0].to_string(), slice: f[0].split(':').nth(1).unwrap_or("").to_string(), text });
    }
    Ok(v)
}

/// A prompt of the panel: its label, its prompt and its reference continuation.
pub struct Prompt {
    pub label: String,
    pub prompt: Vec<u8>,
    pub reference: Vec<u8>,
}

/// The panel (`label \t prompt \t reference`, `hex:` or escaped text).
pub fn prompts(path: &str) -> Res<Vec<Prompt>> {
    let mut v = Vec::new();
    for line in std::fs::read_to_string(path)?.lines() {
        let f: Vec<&str> = line.split('\t').collect();
        if f.len() < 3 {
            continue;
        }
        v.push(Prompt { label: f[0].to_string(), prompt: unescape(f[1]), reference: unescape(f[2]) });
    }
    Ok(v)
}
