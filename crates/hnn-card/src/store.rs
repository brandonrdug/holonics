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
}

pub struct Diet {
    slices: Vec<Slice>,
    total: u32,
    rng: u64,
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
            slices.push(Slice { name, share, file, docs });
        }
        let total = slices.iter().map(|s| s.share).sum();
        Ok(Diet { slices, total, rng: 0x9E37_79B9_7F4A_7C15 ^ seed })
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
