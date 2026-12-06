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
            slices.push(Slice { name, share, file, docs, begun: 0, at: 0, stride, clock: 0 });
        }
        let total = slices.iter().map(|s| s.share).sum();
        let n = slices.len();
        Ok(Diet { slices, total, rng: 0x9E37_79B9_7F4A_7C15 ^ seed, reader: false, tension: std::sync::Arc::new(std::sync::Mutex::new(vec![0; n])) })
    }

    /// The reader on (`reader`).
    pub fn read_by_tension(&mut self) {
        self.reader = true;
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
        let si = (0..self.slices.len()).filter(|&i| !self.slices[i].docs.is_empty()).min_by_key(|&i| (self.slices[i].clock, i)).ok_or("no slice to read")?;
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
