//! A saved state: a list of parts, each with its object, the name of its law, its ports and stores, and its numbers, as `key=value`
//! words on one line (`PARTS`); a store's slots beside it as raw little-endian words with their count and check. Nothing is read by
//! position. A part whose object this code does not know is kept as it was written and loads resting.

use crate::level::CardLevel;
use holonics_hnn::boundary::RINGS;
use holonics_hnn::level::{slot_words, Contact, Level, Navigator, BUCKETS, CAPACITY, DIGITS, FILL, FOUND_MOST, GRAIN, LAGS, PRIOR, REACH, TRIAL, WINDOW};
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
    let stores1 = cl.stores1()?;
    for (j, s1) in stores1.iter().enumerate() {
        let file = format!("sites1.{j}.bin");
        let mut f = std::io::BufWriter::new(std::fs::File::create(format!("{dir}/{file}"))?);
        for w in s1 {
            f.write_all(&w.to_le_bytes())?;
        }
        f.flush()?;
        p.push_str(&format!(
            "part\tname=sites1.{j}\tobject=store1\tlaw=site-count\treads=contacts1\tdrives=face1.{j}\tring={}\troom={}\tfile={file}\twords={}\tcheck={:016x}\n",
            if j < 5 { holonics_hnn::upper::RINGS1[j] } else { holonics_hnn::boundary::RINGS[j - 5] },
            cl.room1,
            s1.len(),
            fnv(s1)
        ));
    }
    for c in &lvl.upper.contacts {
        p.push_str(&format!(
            "part\tname=contact1.{}\tobject=contact1\tlaw=product\treads=particles-behind:{}\tdrives=face1\tuid={}\torder={}\tseed={:016x}\tw={}\tg2={}\n",
            c.uid,
            c.order,
            c.uid,
            c.order,
            c.seed,
            list(c.w.iter().flatten()),
            list(c.g2.iter().flatten())
        ));
    }
    p.push_str(&format!(
        "part\tname=level1\tobject=level1\tlaw={}\tby_futures={}\n",
        if lvl.upper.by_futures { "names-by-futures" } else { "names-by-spelling" },
        u8::from(lvl.upper.by_futures)
    ));
    p.push_str(&format!(
        "part\tname=face\tobject=face\tlaw=ratio-of-ratios\treads=sites\tdrives=receipt\tbuckets={BUCKETS}\tgrain=16\t{}\tby_reach={}\tby_gain={}\ttransport={}\tw={}\tg2={}\tp={}\n",
        if lvl.fuse { "step=collision\tleak=2^-12-a-tick" } else { "step=receipt-over-root-square\trate=2^-8\tleak=2^-12" },
        if !lvl.by_reach { 0 } else if lvl.face_alone { 2 } else { 1 },
        u8::from(lvl.by_gain),
        u8::from(lvl.transport),
        list(lvl.face_w.iter().flatten()),
        list(lvl.face_g2.iter().flatten()),
        list(lvl.face_p.iter().flatten())
    ));
    p.push_str(&format!(
        "part\tname=founding\tobject=founding\tlaw=measured-saving\tlap={}\tcapacity={CAPACITY}\ttrial={TRIAL}\tmost={FOUND_MOST}\tgrain={GRAIN}\tlags={LAGS}\tnext={}\towed={}\tfounded={}\trested={}\tfailed={}\n",
        lvl.lap,
        lvl.next_uid,
        list(lvl.owed.iter().map(|(k, b)| format!("{k:x}:{b}"))),
        lvl.founded,
        lvl.rested,
        list(lvl.failed.iter().map(|(m, l)| format!("{m:x}:{l}")))
    ));
    for c in &lvl.contacts {
        p.push_str(&format!(
            "part\tname=contact.{}\tobject=contact\tlaw=product\treads={}\tdrives=face\tuid={}\tmask={:x}\tnav={:x}\tnav2={:x}\tseed={:016x}\tstanding={}\tborn={}\trate={}\tbalance={},{},{}\tw={}\tg2={}\tp={}\n",
            c.uid,
            c.describe().replace(' ', "+"),
            c.uid,
            c.mask,
            if c.mask & holonics_hnn::level::NAV != 0 { c.nav.code() } else { 0 },
            c.nav2.map_or(0, |n| n.code()),
            c.seed,
            u8::from(c.standing),
            c.born,
            c.rate,
            c.laps,
            c.sum,
            c.sq,
            list(c.w.iter().flatten()),
            list(c.g2.iter().flatten()),
            list(c.wp.iter().flatten())
        ));
    }
    std::fs::write(format!("{dir}/PARTS"), p)?;
    Ok(())
}

fn nums<T: std::str::FromStr>(s: &str) -> Vec<T> {
    s.split(',').filter(|x| !x.is_empty()).filter_map(|x| x.parse().ok()).collect()
}

/// A loaded state: the level, its stores' rooms, and the stores' words where the state holds them.
pub type Loaded = (Level, [u32; 3], Option<(Vec<Vec<u32>>, Vec<Vec<u32>>)>);

/// A navigator from its word (`Navigator::code`).
fn navigator_of(w: u32) -> Navigator {
    Navigator { t: w as u8, a: (w >> u8::BITS) as u8, back: (w >> (2 * u8::BITS)) & 1 == 1 }
}

pub fn load(dir: &str) -> Res<Loaded> {
    let text = std::fs::read_to_string(format!("{dir}/PARTS"))?;
    let mut lvl = Level::new(0, true);
    lvl.contacts.clear();
    let mut rooms = [0u32; 3];
    let mut stores = vec![Vec::new(); 3];
    let mut stores1 = vec![Vec::new(); 8];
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
            Some("level1") => {
                lvl.upper.by_futures = kv.get("by_futures") == Some(&"1");
            }
            Some("store1") => {
                let j: usize = kv["name"].trim_start_matches("sites1.").parse()?;
                let bytes = std::fs::read(format!("{dir}/{}", kv["file"]))?;
                let words: Vec<u32> = bytes.chunks_exact(4).map(|b| u32::from_le_bytes([b[0], b[1], b[2], b[3]])).collect();
                if format!("{:016x}", fnv(&words)) != kv["check"] {
                    return Err(format!("{}: its check does not hold", kv["file"]).into());
                }
                stores1[j] = words;
            }
            Some("contact1") => {
                let w: Vec<i32> = nums(kv["w"]);
                let g2: Vec<u64> = nums(kv["g2"]);
                let mut c = holonics_hnn::upper::Contact1 {
                    uid: kv["uid"].parse()?,
                    order: kv["order"].parse()?,
                    seed: u64::from_str_radix(kv["seed"], 16)?,
                    w: [[0; BUCKETS]; holonics_hnn::upper::DIGITS1],
                    g2: [[0; BUCKETS]; holonics_hnn::upper::DIGITS1],
                };
                for j in 0..holonics_hnn::upper::DIGITS1 {
                    for b in 0..BUCKETS {
                        c.w[j][b] = w[j * BUCKETS + b];
                        c.g2[j][b] = g2[j * BUCKETS + b];
                    }
                }
                lvl.upper.contacts.push(c);
            }
            Some("founding") => {
                lvl.lap = kv["lap"].parse()?;
                lvl.next_uid = kv["next"].parse()?;
                // a state from before the balances were kept opens them at nothing (its draw word is read by no law now)
                for f in kv.get("owed").map_or("", |v| v).split(',').filter(|x| !x.is_empty()) {
                    let (k, b) = f.split_once(':').ok_or("owed=key:balance")?;
                    lvl.owed.insert(u64::from_str_radix(k, 16)?, b.parse()?);
                }
                lvl.founded = kv["founded"].parse()?;
                lvl.rested = kv["rested"].parse()?;
                for f in kv["failed"].split(',').filter(|x| !x.is_empty()) {
                    let (m, l) = f.split_once(':').ok_or("failed=mask:lap")?;
                    lvl.failed.insert(u64::from_str_radix(m, 16)?, l.parse()?);
                }
            }
            Some("face") => {
                // a state that does not say how its face reads its contacts was trained on each contact whole
                lvl.by_gain = kv.get("by_gain").is_some_and(|v| *v == "1");
                lvl.transport = kv.get("transport").is_some_and(|v| *v == "1");
                if let (Some(on), Some(w), Some(g2)) = (kv.get("by_reach"), kv.get("w"), kv.get("g2")) {
                    let (w, g2): (Vec<i32>, Vec<u64>) = (nums(w), nums(g2));
                    lvl.by_reach = *on == "1" || *on == "2";
                    lvl.face_alone = *on == "2";
                    // the step the exponents were learned by: their `g2` are masses where it was the collision, with charges
                    lvl.fuse = kv.get("step") == Some(&"collision");
                    let p: Vec<i64> = kv.get("p").map(|v| nums(v)).unwrap_or_default();
                    for k in 0..DIGITS {
                        for r in 0..REACH {
                            lvl.face_w[k][r] = w[k * REACH + r];
                            lvl.face_g2[k][r] = g2[k * REACH + r];
                            lvl.face_p[k][r] = p.get(k * REACH + r).copied().unwrap_or(0);
                        }
                    }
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
                    held: 0,
                    laps: 0,
                    sum: 0,
                    sq: 0,
                    // a navigator's word: its trigger, its anchor and its direction (`Navigator::code`); none in a state before it
                    nav: kv.get("nav").and_then(|v| u32::from_str_radix(v, 16).ok()).map_or_else(Default::default, navigator_of),
                    nav2: kv.get("nav2").and_then(|v| u32::from_str_radix(v, 16).ok()).filter(|&w| w != 0).map(navigator_of),
                    wp: [[0; BUCKETS]; DIGITS],
                    other: None,
                    bank: 0,
                };
                // each exponent's charge where its step was the collision; none in a state before it
                if let Some(p) = kv.get("p") {
                    let p: Vec<i64> = nums(p);
                    for k in 0..DIGITS {
                        for b in 0..BUCKETS {
                            c.wp[k][b] = p.get(k * BUCKETS + b).copied().unwrap_or(0);
                        }
                    }
                }
                if let Some(b) = kv.get("balance") {
                    let v: Vec<i64> = nums(b);
                    (c.laps, c.sum, c.sq) = (v[0], v[1], v[2]);
                }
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
    let have1 = stores1.iter().all(|s| !s.is_empty());
    let stores1 = if have1 { stores1 } else { Vec::new() };
    Ok((lvl, rooms, have.then_some((stores, stores1))))
}
