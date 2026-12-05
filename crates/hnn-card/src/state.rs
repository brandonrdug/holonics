//! A saved state: a list of parts, each with its object, the name of its law, its ports and stores, and its numbers, as `key=value`
//! words on one line (`PARTS`); a store's slots beside it as raw little-endian words with their count and check. Nothing is read by
//! position. A part whose object this code does not know is kept as it was written and loads resting.

use crate::level::CardLevel;
use holonics_hnn::boundary::RINGS;
use holonics_hnn::level::{describe, slot_words, Contact, Level, BUCKETS, CAPACITY, DIGITS, FILL, FOUND_MOST, GRAIN, LAGS, PRIOR, TRIAL, WINDOW};
use std::collections::BTreeMap;
use std::io::Write;

type Res<T> = Result<T, Box<dyn std::error::Error>>;

fn fnv(words: &[u32]) -> u64 {
    words.iter().fold(0xCBF2_9CE4_8422_2325u64, |h, &w| (h ^ u64::from(w)).wrapping_mul(0x0100_0000_01B3))
}

fn list<T: ToString>(v: impl IntoIterator<Item = T>) -> String {
    v.into_iter().map(|x| x.to_string()).collect::<Vec<_>>().join(",")
}

pub fn save(dir: &str, lvl: &Level, cl: &CardLevel) -> Res<()> {
    std::fs::create_dir_all(dir)?;
    let mut p = String::from("hnn-state\t1\n");
    p.push_str(&format!(
        "part\tname=boundary\tobject=boundary\tlaw=residues\trings={}\talphabet=256\n",
        list(RINGS.iter())
    ));
    let stores = cl.stores()?;
    for (k, s) in stores.iter().enumerate() {
        let file = format!("sites.{k}.bin");
        let mut f = std::io::BufWriter::new(std::fs::File::create(format!("{dir}/{file}"))?);
        for w in s {
            f.write_all(&w.to_le_bytes())?;
        }
        f.flush()?;
        p.push_str(&format!(
            "part\tname=sites.{k}\tobject=store\tlaw=site-count\treads=contacts\tdrives=face.{k}\tring={}\troom={}\tslot_words={}\twindow={WINDOW}\tfill={FILL}\tprior={PRIOR}\tfile={file}\twords={}\tcheck={:016x}\n",
            RINGS[k],
            cl.rooms[k],
            slot_words(k),
            s.len(),
            fnv(s)
        ));
    }
    p.push_str(&format!(
        "part\tname=face\tobject=face\tlaw=ratio-of-ratios\treads=sites\tdrives=receipt\tbuckets={BUCKETS}\tgrain=16\tstep=receipt-over-root-square\trate=2^-8\tleak=2^-12\n"
    ));
    p.push_str(&format!(
        "part\tname=founding\tobject=founding\tlaw=measured-saving\tlap={}\tcapacity={CAPACITY}\ttrial={TRIAL}\tmost={FOUND_MOST}\tgrain={GRAIN}\tlags={LAGS}\tnext={}\trng={:016x}\tfounded={}\trested={}\tfailed={}\n",
        lvl.lap,
        lvl.next_uid,
        lvl.rng,
        lvl.founded,
        lvl.rested,
        list(lvl.failed.iter().map(|(m, l)| format!("{m:x}:{l}")))
    ));
    for c in &lvl.contacts {
        p.push_str(&format!(
            "part\tname=contact.{}\tobject=contact\tlaw=product\treads={}\tdrives=face\tuid={}\tmask={:x}\tseed={:016x}\tstanding={}\tborn={}\trate={}\tw={}\tg2={}\n",
            c.uid,
            describe(c.mask).replace(' ', "+"),
            c.uid,
            c.mask,
            c.seed,
            u8::from(c.standing),
            c.born,
            c.rate,
            list(c.w.iter().flatten()),
            list(c.g2.iter().flatten())
        ));
    }
    std::fs::write(format!("{dir}/PARTS"), p)?;
    Ok(())
}

fn nums<T: std::str::FromStr>(s: &str) -> Vec<T> {
    s.split(',').filter(|x| !x.is_empty()).filter_map(|x| x.parse().ok()).collect()
}

/// A loaded state: the level, its stores' rooms, and the stores' words where the state holds them.
pub type Loaded = (Level, [u32; 3], Option<Vec<Vec<u32>>>);

pub fn load(dir: &str) -> Res<Loaded> {
    let text = std::fs::read_to_string(format!("{dir}/PARTS"))?;
    let mut lvl = Level::new(0, true);
    lvl.contacts.clear();
    let mut rooms = [0u32; 3];
    let mut stores = vec![Vec::new(); 3];
    for line in text.lines().skip(1) {
        let kv: BTreeMap<&str, &str> = line.split('\t').skip(1).filter_map(|t| t.split_once('=')).collect();
        match kv.get("object").copied() {
            Some("store") => {
                let k: usize = kv["name"].trim_start_matches("sites.").parse()?;
                rooms[k] = kv["room"].parse()?;
                let bytes = std::fs::read(format!("{dir}/{}", kv["file"]))?;
                let words: Vec<u32> = bytes.chunks_exact(4).map(|b| u32::from_le_bytes([b[0], b[1], b[2], b[3]])).collect();
                if format!("{:016x}", fnv(&words)) != kv["check"] {
                    return Err(format!("{}: its check does not hold", kv["file"]).into());
                }
                stores[k] = words;
            }
            Some("founding") => {
                lvl.lap = kv["lap"].parse()?;
                lvl.next_uid = kv["next"].parse()?;
                lvl.rng = u64::from_str_radix(kv["rng"], 16)?;
                lvl.founded = kv["founded"].parse()?;
                lvl.rested = kv["rested"].parse()?;
                for f in kv["failed"].split(',').filter(|x| !x.is_empty()) {
                    let (m, l) = f.split_once(':').ok_or("failed=mask:lap")?;
                    lvl.failed.insert(u32::from_str_radix(m, 16)?, l.parse()?);
                }
            }
            Some("contact") => {
                let w: Vec<i32> = nums(kv["w"]);
                let g2: Vec<u64> = nums(kv["g2"]);
                let mut c = Contact {
                    uid: kv["uid"].parse()?,
                    mask: u32::from_str_radix(kv["mask"], 16)?,
                    seed: u64::from_str_radix(kv["seed"], 16)?,
                    w: [[0; BUCKETS]; DIGITS],
                    g2: [[0; BUCKETS]; DIGITS],
                    standing: kv["standing"] == "1",
                    born: kv["born"].parse()?,
                    save: 0,
                    loo: 0,
                    rate: kv["rate"].parse()?,
                    ever: true,
                };
                for k in 0..DIGITS {
                    for b in 0..BUCKETS {
                        c.w[k][b] = w[k * BUCKETS + b];
                        c.g2[k][b] = g2[k * BUCKETS + b];
                    }
                }
                lvl.contacts.push(c);
            }
            _ => {}
        }
    }
    let have = stores.iter().all(|s| !s.is_empty());
    Ok((lvl, rooms, have.then_some(stores)))
}
