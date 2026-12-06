//! `hnn`: the recomposed machine's commands (docs/THE_LEVEL.md). Six words:
//!
//! - `found OUT [rooms=a,b,c]`: a new state, the empty ring alone.
//! - `live OUT STORE [from=STATE] [masks=STATE] [sections=N] [blocks=B] [warps=W] [places=P] [held=TSV] [panel=TSV] [every=E]
//!   [write=N]`: she reads her store's diet on the card, a lap a section, founding at every lap (with `masks`, the standing contacts
//!   of a saved state by command and founding off); every `E` laps her held rows are read and the panel is written; the state is
//!   saved at the end.
//! - `write STATE PANEL N OUT`: each prompt of the panel continued `N` places (`OUT/forms.written`: label, prompt, write, reference).
//! - `observe STATE HELD`: her held rows read with no deposit, the news by slice in nats a place.
//! - `part STATE`: the state's parts.
//! - `check`: the CPU reference and the card on one small stream, bit for bit.
#![allow(clippy::disallowed_methods, clippy::disallowed_types, clippy::float_arithmetic, clippy::cast_precision_loss)]
mod driver;
mod level;
mod state;
mod store;

use holonics_hnn::level::{empty_history, push, Level, Read};
use std::collections::BTreeMap;
use std::time::Instant;

type Res<T> = Result<T, Box<dyn std::error::Error>>;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let word = args.get(1).map(String::as_str).unwrap_or("");
    let result: Res<()> = match word {
        "found" => found(&args[2..]),
        "live" => live(&args[2..]),
        "write" => write_cmd(&args[2..]),
        "observe" => observe_cmd(&args[2..]),
        "part" => part(&args[2..]),
        "check" => check(&args[2..]),
        _ => Err(format!("usage: hnn found|live|write|observe|part|check ...; got `{word}`").into()),
    };
    if let Err(e) = result {
        eprintln!("hnn {word}: {e}");
        std::process::exit(1);
    }
}

/// `key=value` options after the positional words.
fn opts(args: &[String]) -> BTreeMap<String, String> {
    args.iter().filter_map(|a| a.split_once('=')).map(|(k, v)| (k.to_string(), v.to_string())).collect()
}

fn opt<T: std::str::FromStr>(o: &BTreeMap<String, String>, k: &str, d: T) -> T {
    o.get(k).and_then(|v| v.parse().ok()).unwrap_or(d)
}

fn rooms(o: &BTreeMap<String, String>, d: [u32; 3]) -> [u32; 3] {
    o.get("rooms").map_or(d, |v| {
        let r: Vec<u32> = v.split(',').map(|x| x.parse().expect("rooms=a,b,c")).collect();
        [r[0], r[1], r[2]]
    })
}

fn found(args: &[String]) -> Res<()> {
    let o = opts(args);
    let r = rooms(&o, [24, 24, 24]);
    let mut lvl = Level::new(0, true);
    lvl.propose();
    let card = driver::Card::open()?;
    let cl = level::CardLevel::new(&card, r, 1, 1, 1)?;
    state::save(&args[0], &lvl, &cl)?;
    println!("FOUND {} rooms={:?}", args[0], r);
    Ok(())
}

fn part(args: &[String]) -> Res<()> {
    print!("{}", std::fs::read_to_string(format!("{}/PARTS", args[0]))?);
    Ok(())
}

/// Her held rows read with no deposit on the card: the news of every place after the first, summed by slice.
fn observe(lvl: &mut Level, cl: &mut level::CardLevel, rows: &[store::Row]) -> Res<BTreeMap<String, (i64, u64)>> {
    observe_into(lvl, cl, rows, &mut None)
}

/// As `observe`, and each row's news place by place into `sink` (row index, place, news in 2^-16 of a bit).
fn observe_into(lvl: &mut Level, cl: &mut level::CardLevel, rows: &[store::Row], sink: &mut Option<Vec<(usize, usize, i32)>>) -> Res<BTreeMap<String, (i64, u64)>> {
    let streams = cl.streams();
    let places = cl.places as usize;
    let saved = cl.save_hist()?;
    let mut by: BTreeMap<String, (i64, u64)> = BTreeMap::new();
    for (ci, chunk) in rows.chunks(streams).enumerate() {
        let mut input = vec![level::NONE; streams * places];
        for (s, row) in chunk.iter().enumerate() {
            for (j, &u) in row.text.iter().take(places).enumerate() {
                input[s * places + j] = u16::from(u) | if j == 0 { level::START } else { 0 };
            }
        }
        let code = cl.section(lvl, &input, false)?;
        for (s, row) in chunk.iter().enumerate() {
            let e = by.entry(row.slice.clone()).or_default();
            for j in 1..row.text.len().min(places) {
                e.0 += i64::from(code[s * places + j]);
                e.1 += 1;
                if let Some(v) = sink.as_mut() {
                    v.push((ci * streams + s, j, code[s * places + j]));
                }
            }
        }
    }
    cl.load_hist(&saved)?;
    Ok(by)
}

/// The card's probe of her rows (`level_probe`): by slice, the code at the writer's face, the face's mass on octets that are no text
/// over all places and over the plain places (the place's own octet and the eight behind printable, tab, newline or return), and the
/// plain places' mass by the reach of the deepest contact holding them on the first ring. Sums of whole quantities, printed whole.
fn probe_rows(lvl: &Level, cl: &mut level::CardLevel, rows: &[store::Row]) -> Res<()> {
    let streams = cl.streams();
    let places = cl.places as usize;
    let plain = |o: u8| (0x20..0x7F).contains(&o) || o == b'\t' || o == b'\n' || o == b'\r';
    let one = 2f64.powi(48);
    // by slice: places, code in 2^-16 bits, mass everywhere, plain places, mass at plain places
    let mut by: BTreeMap<String, [f64; 5]> = BTreeMap::new();
    let mut by_reach: BTreeMap<u8, [f64; 2]> = BTreeMap::new();
    let t0 = std::time::Instant::now();
    for chunk in rows.chunks(streams) {
        let mut input = vec![level::NONE; streams * places];
        for (s, row) in chunk.iter().enumerate() {
            for (j, &u) in row.text.iter().take(places).enumerate() {
                input[s * places + j] = u16::from(u) | if j == 0 { level::START } else { 0 };
            }
        }
        let level::Probe { code, foreign, reach, .. } = cl.probe(lvl, &input)?;
        for (s, row) in chunk.iter().enumerate() {
            let e = by.entry(row.slice.clone()).or_default();
            for j in 1..row.text.len().min(places) {
                let i = s * places + j;
                e[0] += 1.0;
                e[1] += f64::from(code[i]);
                e[2] += foreign[i] as f64 / one;
                if j >= 8 && row.text[j - 8..=j].iter().all(|&o| plain(o)) {
                    e[3] += 1.0;
                    e[4] += foreign[i] as f64 / one;
                    let b = by_reach.entry(reach[i]).or_default();
                    b[0] += 1.0;
                    b[1] += foreign[i] as f64 / one;
                }
            }
        }
    }
    println!("PROBE read on the card in {} ms", t0.elapsed().as_millis());
    println!("PROBE slice places code | mass on octets that are no text: everywhere | plain places' share, mass there");
    for (k, e) in &by {
        let n = e[0].max(1.0);
        println!(
            "PROBE {k} {} {:.4} | {:.4} | {:.3} {:.4}",
            e[0], e[1] / n / 65536.0 * std::f64::consts::LN_2, e[2] / n, e[3] / n, e[4] / e[3].max(1.0)
        );
    }
    let all: f64 = by_reach.values().map(|b| b[0]).sum();
    println!("PROBE_REACH reach | share of plain places | mass on octets that are no text there");
    for (r, b) in &by_reach {
        println!("PROBE_REACH {r} | {:.3} | {:.4}", b[0] / all.max(1.0), b[1] / b[0].max(1.0));
    }
    Ok(())
}

/// The field's ruler (`live … field=1`): at every place of `rows`, read on the card with no deposit, each ring's code and the face's
/// expected code there (2^-16 of a bit, along the arrived word), the reach and the deepest contact with a site on the first ring, and
/// every contact with one (two words of bits); `from[r]` is the place where row `r`'s continuation starts (its prompt before it).
/// Written whole to `path`, a line a place, for a ruler that reads the field part by part. Where `motion` names a file, the motion
/// beside it, a line a place: each contact holding the place as `index:site:flow` (its site on the first ring, and the code the
/// arrived unit sheds when it alone takes one deposit of it), so a ruler can draw a deposit's path from the places that charged a site
/// to the places that read it.
fn field_rows(lvl: &Level, cl: &mut level::CardLevel, rows: &[store::Row], from: &[usize], path: &str, motion: Option<&str>) -> Res<()> {
    let streams = cl.streams();
    let places = cl.places as usize;
    let fw = level::FIELD_WORDS;
    let mut t = String::from(
        "label\tplace\tfrom\toctet\tcode5\tcode7\tcode9\tent5\tent7\tent9\treach\tdeep\thold\theat5\theat7\theat9\tflow5\tflow7\tflow9\t\
         loud5\tloud7\tloud9\ttense1\theat1\ttense2\theat2\n",
    );
    let mut mt = String::from("label\tplace\tholders (index:site:flow)\n");
    let mw = level::MOTION_WORDS;
    for (ci, chunk) in rows.chunks(streams).enumerate() {
        let mut input = vec![level::NONE; streams * places];
        for (s, row) in chunk.iter().enumerate() {
            for (j, &u) in row.text.iter().take(places).enumerate() {
                input[s * places + j] = u16::from(u) | if j == 0 { level::START } else { 0 };
            }
        }
        let level::Probe { reach, field, motion: mo, .. } = cl.probe_motion(lvl, &input, motion.is_some())?;
        for (s, row) in chunk.iter().enumerate() {
            for j in 1..row.text.len().min(places) {
                let i = s * places + j;
                if motion.is_some() {
                    let m = &mo[i * mw..(i + 1) * mw];
                    let held: Vec<String> = (0..mw / 2).filter(|&c| m[c] >= 0).map(|c| format!("{c}:{}:{}", m[c], m[mw / 2 + c])).collect();
                    mt.push_str(&format!("{}\t{j}\t{}\n", row.label, held.join(" ")));
                }
                let f = &field[i * fw..(i + 1) * fw];
                t.push_str(&format!(
                    "{}\t{j}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{:08x}{:08x}\t{}\n",
                    row.label,
                    from[ci * streams + s],
                    row.text[j],
                    f[0],
                    f[1],
                    f[2],
                    f[3],
                    f[4],
                    f[5],
                    reach[i],
                    f[6],
                    f[8] as u32,
                    f[7] as u32,
                    f[9..].iter().map(|v| v.to_string()).collect::<Vec<_>>().join("\t")
                ));
            }
        }
    }
    std::fs::write(path, t)?;
    if let Some(mp) = motion {
        std::fs::write(mp, mt)?;
    }
    Ok(())
}

/// The field's rulers at a checkpoint (`live … field=1`): the held rows, the panel's prompts with their references, the panel's prompts
/// with what she wrote (these two with their motion), and the contacts by their place in the level's order.
fn field_at(
    lvl: &Level,
    cl: &mut level::CardLevel,
    held: &[store::Row],
    panel: &[store::Prompt],
    w: &[Vec<u8>],
    picks: &[Vec<i32>],
    dir: &str,
) -> Res<()> {
    std::fs::create_dir_all(dir)?;
    // the held rows without their motion: the panel's rows carry it, and the held rows' would cost the card its memory for no reader
    field_rows(lvl, cl, held, &vec![0; held.len()], &format!("{dir}/held.tsv"), None)?;
    let rows = |cont: &dyn Fn(usize) -> Vec<u8>| -> Vec<store::Row> {
        panel
            .iter()
            .enumerate()
            .map(|(i, p)| store::Row {
                label: p.label.clone(),
                slice: p.label.split(':').nth(1).unwrap_or("").to_string(),
                text: [p.prompt.clone(), cont(i)].concat(),
            })
            .collect()
    };
    let from: Vec<usize> = panel.iter().map(|p| p.prompt.len()).collect();
    field_rows(lvl, cl, &rows(&|i| panel[i].reference.clone()), &from, &format!("{dir}/reference.tsv"), Some(&format!("{dir}/reference_motion.tsv")))?;
    field_rows(lvl, cl, &rows(&|i| w[i].clone()), &from, &format!("{dir}/written.tsv"), Some(&format!("{dir}/written_motion.tsv")))?;
    // her writer's own face at each place she wrote: by ring the code of her release and of the digit her face held most, in 2^-16 of
    // a bit (the place counted as in written.tsv: the continuation's octet j at the prompt's length plus j)
    let mut t = String::from("label	place	pick5	most5	pick7	most7	pick9	most9
");
    for (i, p) in picks.iter().enumerate() {
        for (j, c) in p.chunks(6).enumerate() {
            t.push_str(&format!("{}	{}	{}	{}	{}	{}	{}	{}
", panel[i].label, from[i] + j, c[0], c[1], c[2], c[3], c[4], c[5]));
        }
    }
    std::fs::write(format!("{dir}/written_picks.tsv"), t)?;
    let mut t = String::from("index\tuid\tmask\tsources\tstanding\tborn\treads\n");
    for (i, c) in lvl.contacts.iter().enumerate() {
        t.push_str(&format!("{i}\t{}\t{:x}\t{}\t{}\t{}\t{}\n", c.uid, c.mask, c.mask.count_ones(), u8::from(c.standing), c.born, c.describe()));
    }
    std::fs::write(format!("{dir}/contacts.tsv"), t)?;
    Ok(())
}

fn store_label(r: &store::Row) -> String {
    r.label.clone()
}

fn nats(sum: i64, n: u64) -> f64 {
    sum as f64 / 65536.0 / n.max(1) as f64 * std::f64::consts::LN_2
}

fn print_by(tag: &str, by: &BTreeMap<String, (i64, u64)>) {
    let (s, n) = by.values().fold((0i64, 0u64), |a, v| (a.0 + v.0, a.1 + v.1));
    let parts: Vec<String> = by.iter().map(|(k, v)| format!("{k}={:.4}", nats(v.0, v.1))).collect();
    println!("{tag} {} all={:.4} places={n}", parts.join(" "), nats(s, n));
}

/// Each prompt continued `n` places on the card: its prompt read with no deposit, then the face run forward.
fn write(lvl: &mut Level, cl: &mut level::CardLevel, panel: &[store::Prompt], n: u32, coded: bool) -> Res<(Vec<Vec<u8>>, Vec<Vec<i32>>)> {
    let streams = cl.streams();
    let places = cl.places as usize;
    let saved = cl.save_hist()?;
    let mut out = Vec::new();
    let mut picks = Vec::new();
    for chunk in panel.chunks(streams) {
        let mut input = vec![level::NONE; streams * places];
        for (s, p) in chunk.iter().enumerate() {
            let tail = &p.prompt[p.prompt.len().saturating_sub(places)..];
            for (j, &u) in tail.iter().enumerate() {
                input[s * places + j] = u16::from(u) | if j == 0 { level::START } else { 0 };
            }
        }
        cl.section(lvl, &input, false)?;
        let (w, p) = cl.release_coded(lvl, n, coded)?;
        let pw = n as usize * holonics_hnn::level::DIGITS * 2;
        for s in 0..chunk.len() {
            out.push(w[s * n as usize..(s + 1) * n as usize].to_vec());
            if coded {
                picks.push(p[s * pw..(s + 1) * pw].to_vec());
            }
        }
    }
    cl.load_hist(&saved)?;
    Ok((out, picks))
}

fn hex(b: &[u8]) -> String {
    let mut s = String::from("hex:");
    for x in b {
        s.push_str(&format!("{x:02x}"));
    }
    s
}

fn shown(b: &[u8]) -> String {
    String::from_utf8_lossy(b).replace('\n', "⏎").replace('\t', "⇥").replace('\r', "")
}

fn save_writes(out: &str, panel: &[store::Prompt], w: &[Vec<u8>]) -> Res<()> {
    std::fs::create_dir_all(out)?;
    let mut t = String::new();
    for (p, w) in panel.iter().zip(w) {
        t.push_str(&format!("{}\t{}\t{}\t{}\n", p.label, hex(&p.prompt), hex(w), hex(&p.reference)));
    }
    std::fs::write(format!("{out}/forms.written"), t)?;
    Ok(())
}

fn print_writes(panel: &[store::Prompt], w: &[Vec<u8>], every_kind: usize) {
    let mut seen: BTreeMap<String, usize> = BTreeMap::new();
    for (p, w) in panel.iter().zip(w) {
        let kind = p.label.split(':').nth(1).unwrap_or("").to_string();
        let c = seen.entry(kind.clone()).or_default();
        *c += 1;
        if *c > every_kind {
            continue;
        }
        let pr = &p.prompt[p.prompt.len().saturating_sub(80)..];
        println!("WRITE {} PROMPT …{}", p.label, shown(pr));
        println!("WRITE {} REFERENCE {}", p.label, shown(&p.reference[..p.reference.len().min(w.len())]));
        println!("WRITE {} SHE WROTE {}", p.label, shown(w));
    }
}

/// The panel's score, by kind (a label's fields before its last): the rows written whole, every line of the reference as the
/// reference wrote it (the worlds' own rule, `tools/world_store.py score`); each row's lines right before its first wrong one; and
/// each row's units written as the reference wrote them before the first that differs. A ruler: it reads the writes and changes
/// nothing. A world's chain is read by its lines, prose by its units.
fn print_scores(lap: u32, panel: &[store::Prompt], w: &[Vec<u8>]) {
    // by kind: rows, rows whole, each row's lines right, each row's units right
    type Score = (usize, usize, Vec<String>, Vec<String>);
    let mut by: BTreeMap<&str, Score> = BTreeMap::new();
    for (p, w) in panel.iter().zip(w) {
        if p.reference.is_empty() {
            continue;
        }
        let kind = p.label.rsplit_once(':').map_or(p.label.as_str(), |(k, _)| k);
        let rl: Vec<&[u8]> = p.reference.split(|&b| b == b'\n').collect();
        let wl: Vec<&[u8]> = w.split(|&b| b == b'\n').collect();
        let lines = rl.iter().zip(&wl).take_while(|(a, b)| a == b).count();
        let units = p.reference.iter().zip(w).take_while(|(a, b)| a == b).count();
        let e = by.entry(kind).or_default();
        e.0 += 1;
        e.1 += usize::from(lines == rl.len());
        e.2.push(format!("{lines}/{}", rl.len()));
        e.3.push(units.to_string());
    }
    for (kind, (n, whole, lines, units)) in by {
        println!("SCORE {lap} {kind} whole={whole}/{n} lines={} units={}", lines.join(","), units.join(","));
    }
}

/// The navigators' founding draw read on a lap's own stream (the formal thread's `HNN/Navigators`, its third answer, made a reading
/// of what a walk tells). A walk's weight is the news its table names right past the best single unit: at the places it covers,
/// the news tabled by the unit it lands on against the unit that arrives, the news of the unit that most often arrives at each
/// landed unit summed, less the news of the unit that most often arrives anywhere it covers. A walk that lands on one unit
/// wherever it covers names nothing past it and weighs nothing. First every unit is weighed as a trigger anchored at itself, either
/// way; then the sixteen that weigh most are each anchored at every one of the sixteen, either way. Read on a quarter of the lap's
/// streams, on the host's threads while the card runs the next lap; each stream's walk starts with the lap.
fn navigator_spread(input: &[u16], code: &[i32], places: usize) -> Vec<(holonics_hnn::level::Navigator, u64)> {
    use holonics_hnn::level::Navigator;
    let rows: Vec<(&[u16], &[i32])> = input.chunks(places).zip(code.chunks(places)).step_by(4).collect();
    let weigh = |n: &Navigator, table: &mut Vec<u64>| -> u64 {
        table.iter_mut().for_each(|x| *x = 0);
        for &(units, news) in &rows {
            // the walk's state in the row's places: the trigger's last arrival, the anchor set then, the anchor's last arrival
            let (mut pt, mut an, mut la): (Option<usize>, Option<usize>, Option<usize>) = (None, None, None);
            for j in 0..places {
                let x = units[j];
                if x & level::NONE != 0 {
                    break;
                }
                if x & level::START != 0 {
                    (pt, an, la) = (None, None, None);
                }
                let u = (x & 0xFF) as usize;
                if let (Some(p), Some(a)) = (pt, an) {
                    let steps = j - p;
                    let pos = if n.back { a.checked_sub(steps) } else { Some(a + steps) };
                    if let Some(pos) = pos.filter(|&q| q < j && news[j] > 0) {
                        table[((units[pos] & 0xFF) as usize) * 256 + u] += news[j] as u64;
                    }
                }
                if u == usize::from(n.t) {
                    an = if n.back && n.a == n.t { Some(j) } else { la };
                    pt = Some(j);
                }
                if u == usize::from(n.a) {
                    la = Some(j);
                }
            }
        }
        let named: u64 = table.chunks(256).map(|row| row.iter().copied().max().unwrap_or(0)).sum();
        let mut by_arrival = vec![0u64; 256];
        for row in table.chunks(256) {
            by_arrival.iter_mut().zip(row).for_each(|(a, x)| *a += x);
        }
        named.saturating_sub(by_arrival.into_iter().max().unwrap_or(0)) >> holonics_hnn::word::FACE_BITS
    };
    let parts = std::thread::available_parallelism().map_or(1, |n| n.get());
    let weigh_all = |cands: &[Navigator]| -> Vec<u64> {
        let wf = &weigh;
        std::thread::scope(|sc| {
            let hs: Vec<_> = (0..parts)
                .map(|p| {
                    sc.spawn(move || {
                        let mut table = vec![0u64; 256 * 256];
                        cands.iter().skip(p).step_by(parts).map(|c| wf(c, &mut table)).collect::<Vec<_>>()
                    })
                })
                .collect();
            let shares: Vec<Vec<u64>> = hs.into_iter().map(|h| h.join().expect("a share of the navigators")).collect();
            (0..cands.len()).map(|i| shares[i % parts][i / parts]).collect()
        })
    };
    // every unit a trigger anchored at itself, either way
    let selfs: Vec<Navigator> = (0..=u8::MAX).flat_map(|t| [false, true].map(|back| Navigator { t, a: t, back })).collect();
    let ws = weigh_all(&selfs);
    let mut best = vec![0u64; 256];
    for (n, &w) in selfs.iter().zip(&ws) {
        best[usize::from(n.t)] = best[usize::from(n.t)].max(w);
    }
    let mut tops: Vec<(u64, u8)> = best.iter().enumerate().filter(|x| *x.1 > 0).map(|(u, &w)| (w, u as u8)).collect();
    tops.sort_unstable_by(|a, b| b.cmp(a));
    tops.truncate(16);
    // the sixteen that weigh most, each anchored at every one of them (itself already weighed), either way
    let pairs: Vec<Navigator> = tops
        .iter()
        .flat_map(|&(_, t)| tops.iter().filter(move |x| x.1 != t).flat_map(move |&(_, a)| [false, true].map(|back| Navigator { t, a, back })))
        .collect();
    let wp = weigh_all(&pairs);
    // the draw is among the thirty-two that weigh most: many light walks together would otherwise outweigh the few that name news
    let mut all: Vec<(Navigator, u64)> = selfs.into_iter().zip(ws).chain(pairs.into_iter().zip(wp)).filter(|x| x.1 > 0).collect();
    all.sort_unstable_by(|a, b| b.1.cmp(&a.1));
    all.truncate(32);
    all
}

fn live(args: &[String]) -> Res<()> {
    let out = &args[0];
    let store_dir = &args[1];
    let o = opts(&args[2..]);
    let card = driver::Card::open()?;
    let blocks: u32 = opt(&o, "blocks", card.multiprocessors);
    let warps: u32 = opt(&o, "warps", 32);
    let places: u32 = opt(&o, "places", 512);
    let sections: u32 = opt(&o, "sections", 100);
    let every: u32 = opt(&o, "every", 25);
    let wn: u32 = opt(&o, "write", 256);
    let (mut lvl, r, stores) = match o.get("from") {
        Some(from) => state::load(from)?,
        None => {
            let mut l = Level::new(0, true);
            if let Some(src) = o.get("masks") {
                // structure by command: the standing contacts of a saved state, each from nothing, founding off (a change to the
                // step or the stores is read at one structure, where runs agree to 0.002; founding's runs spread 0.07)
                l.founding = false;
                let text = std::fs::read_to_string(format!("{src}/PARTS"))?;
                for line in text.lines() {
                    let kv: BTreeMap<&str, &str> = line.split('\t').skip(1).filter_map(|t| t.split_once('=')).collect();
                    if kv.get("object") == Some(&"contact") && kv.get("standing") == Some(&"1") {
                        let mask = u32::from_str_radix(kv["mask"], 16)?;
                        if mask != 0 {
                            l.add(mask, true, (1 << holonics_hnn::word::FACE_BITS) * 3 / 10);
                        }
                    }
                }
                // `extra=HEX,...`: more contacts by command beside the saved structure
                for m in o.get("extra").map(String::as_str).unwrap_or("").split(',').filter(|x| !x.is_empty()) {
                    l.add(u32::from_str_radix(m, 16)?, true, (1 << holonics_hnn::word::FACE_BITS) * 3 / 10);
                }
            } else {
                // `extra=HEX,...` from nothing: contacts standing by command from the first lap, founding at work around them (and free
                // to rest them by their balance)
                for m in o.get("extra").map(String::as_str).unwrap_or("").split(',').filter(|x| !x.is_empty()) {
                    l.add(u32::from_str_radix(m, 16)?, true, (1 << holonics_hnn::word::FACE_BITS) * 3 / 10);
                }
                l.propose();
            }
            (l, rooms(&o, [24, 24, 24]), None)
        }
    };
    // `upper=K`: level 1 with contacts of orders 0 to K-1 by command (the particles behind)
    if let Some(k) = o.get("upper").and_then(|v| v.parse::<usize>().ok()).filter(|_| lvl.upper.contacts.is_empty()) {
        lvl.upper = holonics_hnn::upper::Upper::new(0).with_orders(k, (1 << holonics_hnn::word::FACE_BITS) * 3 / 10);
    }
    // `balance=0`: no contact rests by its own balance; one rests only where a trial outsaves it at capacity
    if o.get("balance").is_some_and(|v| v == "0") {
        lvl.rest_by_balance = false;
    }
    // `price=P`: founding and rest charge each contact the share of the stores' slots it holds at P (in `2^-16` of a bit a place for
    // the whole room; the law's measured price by default, `price=0` for none)
    if let Some(p) = o.get("price").and_then(|v| v.parse::<i64>().ok()) {
        lvl.room_price = (p > 0).then_some(p);
    }
    // `particles=1`: the particles stand in the trials' pool
    lvl.particles = o.get("particles").is_some_and(|v| v == "1");
    // `even=1`: trials extend every standing contact alike
    lvl.even = o.get("even").is_some_and(|v| v == "1");
    // `by_balance=0`: founding and rest by the lap's reading alone, not by the contact's balance (founding's first form)
    if o.get("by_balance").is_some_and(|v| v == "0") {
        lvl.by_balance = false;
    }
    // the face's own exponent on each ring, read by the place's reach, is the law; `by_reach=0` reads without it, `by_reach=2` with
    // one such exponent a ring, not read by reach
    match o.get("by_reach").map(String::as_str) {
        Some("0") => lvl.by_reach = false,
        Some("2") => lvl.face_alone = true,
        _ => {}
    }
    // `fuse=1`: each exponent's step is the collision with its store's mass and charge, and the card's walkers are fused by adding
    // them, the start counted once (the formal thread's record of December 6, §3 and §3a). A state learned by the other step holds
    // running squares where this one holds masses: its exponents' stores open afresh, their places kept.
    let fuse = o.get("fuse").is_some_and(|v| v == "1");
    if fuse != lvl.fuse {
        lvl.reopen_stores();
    }
    lvl.fuse = fuse;
    // `arena=1`: founding by the arena (the formal record's §4): trials drawn by share, shares moved by the whole lap's saving,
    // fixed share, founding at the crossing of the cumulative saving over the description and the switch
    lvl.arena = o.get("arena").is_some_and(|v| v == "1");
    // `open=family`: fresh stores open at their family's barycentre with mass one over its spread (the formal record's §3e)
    lvl.family_open = o.get("open").is_some_and(|v| v == "family");
    // `open=parent`: each site of a contact that extends another opens at the parent site's law (the formal record's §4c)
    lvl.parent_open = o.get("open").is_some_and(|v| v == "parent");
    // `parent=learn`: the opening's mass on each ring read by descent on the face's code (the formal record's §4c)
    lvl.parent_learn = o.get("parent").is_some_and(|v| v == "learn");
    // `parent=counts`: the opening's mass on each ring read from the family's spread in its counts (the formal record's §4e)
    lvl.parent_counts = o.get("parent").is_some_and(|v| v == "counts");
    // `still=N`: a second read form, the held rows' own, with its own exponents and opening mass, which learns on every N-th section
    // read with no deposit and reads the held rows and the writer (the formal thread's answer of December 6, 12:06 UTC)
    lvl.still = opt(&o, "still", 0);
    // `fade=1`: a site's claim at contention is its charge faded by the laps since its last deposit (the formal record's §4g)
    lvl.fade = o.get("fade").is_some_and(|v| v == "1");
    // `keep=1`: under the arena a part that rests keeps its sites, fading, and wakes as itself when drawn again (the formal record's §4g)
    lvl.keep_rested = o.get("keep").is_some_and(|v| v == "1");
    // `upfill=1`: a slot's price scaled by the stores' fill (founding's span, the formal thread's answer of December 6, 13:37 UTC)
    lvl.upkeep_by_fill = o.get("upfill").is_some_and(|v| v == "1");
    // `logface=1`: the face's exponent by reach stepped on its logarithm, so it cannot cross zero (the formal thread, 14:03 UTC)
    lvl.log_face = o.get("logface").is_some_and(|v| v == "1");
    // `group=1`: founding's credit shared by a place's reading tips, the two-point Shapley share (the formal record's §4k)
    lvl.group = o.get("group").is_some_and(|v| v == "1");
    // `leak=N`: the collision's stores leak `2^-N` a tick (the read of `LEAK_BITS`, a picked width)
    if let Some(n) = o.get("leak").and_then(|v| v.parse::<u32>().ok()) {
        lvl.leak = holonics_hnn::level::Leak::with(n);
    }
    // `navigators=1`: navigators set at the units that open particles stand in the trials' pool
    lvl.navigators = o.get("navigators").is_some_and(|v| v == "1");
    // `transport=1`: a fill's release passes to the extended contact's site, and a new site is seeded from it
    if o.get("transport").is_some_and(|v| v == "1") {
        lvl.transport = true;
    }
    // each contact read by what it adds over the contact it extends is the law; `by_gain=0` reads every contact whole
    if o.get("by_gain").is_some_and(|v| v == "0") {
        lvl.by_gain = false;
    }
    // `futures=1`: level 1 names the particles by their futures (its units and level 0's names behind)
    if o.get("futures").is_some_and(|v| v == "1") {
        lvl.upper.by_futures = true;
    }
    // level 1's stores take their room only where level 1 reads (contacts, futures) or a state brings them
    let level1 = !lvl.upper.contacts.is_empty() || lvl.upper.by_futures || stores.is_some();
    let room1 = if level1 { r.iter().copied().min().unwrap_or(20).saturating_sub(2) } else { u8::BITS };
    let mut cl = level::CardLevel::with_room1(&card, r, room1, blocks, warps, places)?;
    // `cycle=R`: the reads that do not deposit charge the row's own sites, 2^R a ring for each stream (`CardLevel::set_cycle`)
    cl.set_cycle(opt(&o, "cycle", 0))?;
    // `release=owed`: the writer releases by the balance owed at the row's site, not at its clocks' phases (`Level::owed_pick`);
    // `release=both`: at each checkpoint the clocks' writes, then the balance's beside them (`w_N_owed`, `field_N_owed`)
    let both = o.get("release").is_some_and(|v| v == "both");
    lvl.release_owed = o.get("release").is_some_and(|v| v == "owed");
    cl.owed = lvl.release_owed;
    if let Some(s) = stores {
        cl.load_stores(&s)?;
    }
    let held = o.get("held").map(|p| store::rows(p)).transpose()?.unwrap_or_default();
    let panel = o.get("panel").map(|p| store::prompts(p)).transpose()?.unwrap_or_default();
    // `world=W`: the worlds (the terrain's kinds and the unfolded chains, `tools/world_store.py`) as a slice of W in the diet's 100
    // the diet's reader, line L's (the engine's `StorePass`): each slice on its golden walk, the slice read next by its clock over its
    // share of her news, no draw (`reader=1` names it, as before)
    let mut diet = store::Diet::open(store_dir, o.get("world").and_then(|v| v.parse().ok()))?;
    // `reader=2`: the walk with forgetting (the formal thread's record of December 6, §1a): the read worth most, its estimates read
    // on this loop each lap
    let mut walk = None;
    if o.get("reader").is_some_and(|v| v == "2") {
        diet.read_by_value();
        walk = Some(store::Estimate::new(diet.law.clone(), diet.slices()));
    }
    let tension = diet.tension.clone();
    let names: Vec<&'static str> = (0..diet.slices()).map(|i| diet.name(i as u8)).collect();
    let streams = cl.streams();
    // The diet is cut on a thread of its own, two sections ahead, so the card never waits on the octets (the card is the medium).
    let (tx, rx) = std::sync::mpsc::sync_channel::<Result<(Vec<u16>, Vec<u8>), String>>(2);
    let cut_places = places as usize;
    std::thread::spawn(move || {
        let mut diet = diet;
        let mut cursors: Vec<store::Cursor> = (0..streams).map(|_| store::Cursor::default()).collect();
        for sec in 0..sections {
            diet.begin(sec as usize);
            let mut input = vec![0u16; streams * cut_places];
            let mut slices = vec![0u8; streams * cut_places];
            let mut fault = None;
            'cut: for (s, c) in cursors.iter_mut().enumerate() {
                for j in 0..cut_places {
                    match diet.next(c) {
                        Ok((u, start, slice)) => {
                            input[s * cut_places + j] = u16::from(u) | if start { level::START } else { 0 };
                            slices[s * cut_places + j] = slice;
                        }
                        Err(e) => {
                            fault = Some(e.to_string());
                            break 'cut;
                        }
                    }
                }
            }
            if tx.send(fault.map_or(Ok((input, slices)), Err)).is_err() {
                return;
            }
        }
    });
    let (free, total) = card.memory()?;
    println!(
        "LIVE_OPEN card={} free={free} total={total} rooms={r:?} streams={streams} places={places} section_places={} contacts={}",
        card.name,
        streams * places as usize,
        lvl.contacts.len()
    );
    let t0 = Instant::now();
    let mut read_octets: u64 = 0;
    let mut cpu_ticks: u64 = 0;
    // the navigators' bound of the lap before, read on the host's threads while the card runs this one
    let mut spread: Option<std::thread::JoinHandle<Vec<(holonics_hnn::level::Navigator, u64)>>> = None;
    for sec in 0..sections {
        let ts = Instant::now();
        let (input, slices) = rx.recv().map_err(|e| e.to_string())??;
        let tin = ts.elapsed();
        cl.trace.iter_mut().for_each(|t| *t = 0);
        cl.cycles = [0; 5];
        lvl.flow = [0; 5];
        // `heat=L,...`: the stores of laps L - 8, L - 1 and L written for the excess heat's ruler at lags one and eight
        // (`tools/excess_heat.py`)
        if let Some(v) = o.get("heat") {
            let lap = sec as u64 + 1;
            if v.split(',').filter_map(|x| x.parse::<u64>().ok()).any(|l| lap + 8 == l || lap + 1 == l || lap == l) {
                std::fs::create_dir_all(format!("{out}_heat"))?;
                cl.dump = Some(format!("{out}_heat/lap{lap}.bin"));
            }
        }
        // the still read's section: its form swapped in, stepped with no deposit
        let quiet = lvl.still > 0 && (sec + 1) % lvl.still == 0;
        if quiet {
            lvl.swap_forms();
            cl.nodep = true;
        }
        let code = cl.section(&mut lvl, &input, true)?;
        if quiet {
            cl.nodep = false;
            lvl.swap_forms();
        }
        let tcard = ts.elapsed() - tin;
        // the tension each unit left behind in the section: the landmarks the founding draws navigators at
        lvl.landmarks.copy_from_slice(&cl.trace[level::TRACE_W - level::LANDMARKS..]);
        if lvl.navigators {
            if let Some(h) = spread.take() {
                lvl.nav_spread = h.join().map_err(|_| "the navigators' bound")?;
            }
            let (inp, cod, pl) = (input.clone(), code.clone(), places as usize);
            spread = Some(std::thread::spawn(move || navigator_spread(&inp, &cod, pl)));
        }
        read_octets += input.len() as u64;
        // the lap's code by slice, summed by the slice's index and named once
        let mut sums = vec![(0i64, 0u64); names.len()];
        for (j, &c) in code.iter().enumerate() {
            let e = &mut sums[slices[j] as usize];
            e.0 += i64::from(c);
            e.1 += 1;
        }
        let by: BTreeMap<String, (i64, u64)> =
            names.iter().zip(&sums).filter(|(_, e)| e.1 > 0).map(|(n, &e)| ((*n).to_string(), e)).collect();
        if (lvl.parent_learn || lvl.parent_counts) && (sec + 1) % 50 == 0 {
            let g: Vec<String> = lvl.parent_g.iter().map(|&g| format!("{:.3}", g as f64 / 65536.0)).collect();
            // the still read's own mass beside the deposit read's
            let still = lvl.other_face.as_ref().map_or(String::new(), |f| {
                format!(" still={}", f.parent_g.iter().map(|&g| format!("{:.3}", g as f64 / 65536.0)).collect::<Vec<_>>().join(","))
            });
            println!("PARENT {} G={}{still}", sec + 1, g.join(","));
        }
        if let Some(w) = walk.as_mut() {
            let held: u64 = lvl.contacts.iter().map(|c| c.held).sum();
            w.read(&sums, code.len() as u64, held, cl.turn[0], cl.turn[1])?;
            cl.turn = [0; 2];
            if (sec + 1) % 50 == 0 {
                println!("WALK {} {}", sec + 1, w.shown()?);
            }
        }
        // each slice's news a place this lap, the reader's tension (it cuts a section or two ahead, so it reads it a lap or two late)
        if let Ok(mut t) = tension.lock() {
            for (i, e) in sums.iter().enumerate() {
                if e.1 > 0 {
                    t[i] = (e.0.max(1) as u64) / e.1;
                }
            }
        }
        // the trials' places: the measured half (the whole section under the arena), and of it only the places of leave-one-out
        // where the credit is the group's (`Level::group`)
        let half = if lvl.arena { 0 } else { places as usize / 2 };
        let measured = if lvl.group { streams * ((places as usize).div_ceil(4) - half.div_ceil(4)) } else { streams * (places as usize - half) };
        let loos = streams * (places as usize).div_ceil(4);
        // the host's part of the lap, timed by piece: the census of the stores' slots (a sweep on the card), the decision, the purge
        let th = Instant::now();
        if lvl.room_price.is_some() {
            cl.held(&mut lvl)?;
            // `census=check`: the census the foundings moved, against a sweep of the stores, every lap
            if o.get("census").is_some_and(|v| v == "check") {
                let swept = cl.sweep(&lvl)?;
                let differ = lvl.contacts.iter().zip(&swept).filter(|(c, h)| c.held != **h).count();
                println!("CENSUS_CHECK {} contacts={} differ={differ}", lvl.lap, lvl.contacts.len());
            }
        }
        let t_held = th.elapsed();
        // every tenth lap each standing contact's live sites before the decision, as uid:sources:slots (founding's span, the formal
        // thread's H1 of December 6, 12:56 UTC: whether deep contacts lose their sites before they rest)
        if lvl.room_price.is_some() && (sec + 1) % 10 == 0 {
            let v: Vec<String> = lvl.contacts.iter().filter(|c| c.standing).map(|c| format!("{}:{}:{}", c.uid, c.mask.count_ones(), c.held)).collect();
            println!("HOLD {} {}", lvl.lap + 1, v.join(" "));
        }
        // a still lap's evidence is not founding's (the formal thread's ask of December 6, 12:35 UTC)
        let dead = if quiet { lvl.pass_lap() } else { lvl.decide(measured, loos) };
        let t_decide = th.elapsed() - t_held;
        // the lap's trials at founding's decision: sources:laps:rate:upkeep:verdict
        if !lvl.trials.is_empty() {
            println!("TRIALS {} {}", lvl.lap, std::mem::take(&mut lvl.trials));
        }
        cl.purge(&dead, &lvl)?;
        let t_purge = th.elapsed() - t_held - t_decide;
        let standing = lvl.contacts.iter().filter(|c| c.standing).count();
        print_by(
            &format!(
                "LAP {} octets={read_octets} standing={standing} founded={} rested={} fill={:.4} particles={} l1_bits={:.3} ms_in={} ms_card={} ms={}",
                lvl.lap,
                lvl.founded,
                lvl.rested,
                // the share of the stores' slots the living contacts hold (read where the room is charged)
                lvl.contacts.iter().map(|c| c.held).sum::<u64>() as f64 / lvl.total.max(1) as f64,
                cl.news1.1,
                cl.news1.0 as f64 / 65536.0 / cl.news1.1.max(1) as f64,
                tin.as_millis(),
                tcard.as_millis(),
                ts.elapsed().as_millis()
            ),
            &by,
        );
        // the host's own work this lap: its threads' CPU time (/proc/self/stat, user and system, in ticks of 10 ms)
        let cpu_now = std::fs::read_to_string("/proc/self/stat")
            .ok()
            .and_then(|t| {
                let f: Vec<&str> = t.rsplit(')').next()?.split_whitespace().collect();
                Some(f.get(11)?.parse::<u64>().ok()? + f.get(12)?.parse::<u64>().ok()?)
            })
            .unwrap_or(0);
        let cpu_lap = cpu_now.saturating_sub(cpu_ticks);
        cpu_ticks = cpu_now;
        // the lap's activity whole, a histogram a ring, with the wall clock to align the card's own samples (gpu.csv)
        let w = holonics_hnn::level::REACH;
        let hist = |v: &[u64]| v.iter().map(u64::to_string).collect::<Vec<_>>().join(",");
        let (reach, hold) = cl.trace[..level::TRACE_W - level::LANDMARKS].split_at(holonics_hnn::level::DIGITS * w);
        let hw = hold.len() / holonics_hnn::level::DIGITS;
        println!(
            "TRACE {} t={} host_cpu_ms={} wall_ms={} held_ms={} decide_ms={} purge_ms={} cycles_m={} flow={} marks={} read={} navs={} reach={} | {} | {} holding={} | {} | {}",
            lvl.lap,
            std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_or(0, |d| d.as_millis()),
            cpu_lap * 10,
            ts.elapsed().as_millis(),
            t_held.as_millis(),
            t_decide.as_millis(),
            t_purge.as_millis(),
            // millions of the warps' clock cycles by phase: keys, lookups, face and steps, deposits, the rest
            hist(&cl.cycles.map(|c| c / 1_000_000)),
            // deposited, passed up, released with no site above, refused by a full site above, seeded down
            hist(&lvl.flow),
            // the eight units that left the most tension behind, as octet:bits
            {
                let mut m: Vec<(u64, usize)> = lvl.landmarks.iter().enumerate().map(|(u, &c)| (c, u)).filter(|x| x.0 > 0).collect();
                m.sort_unstable_by(|a, b| b.cmp(a));
                m.iter().take(8).map(|(c, u)| format!("{u:02x}:{c}")).collect::<Vec<_>>().join(",")
            },
            // the places each slice gave this lap, in the diet's order
            sums.iter().map(|e| e.1.to_string()).collect::<Vec<_>>().join(","),
            // the four navigators the bound weighs most, as trigger:anchor:direction:weight
            {
                let mut v = lvl.nav_spread.clone();
                v.sort_unstable_by(|a, b| b.1.cmp(&a.1));
                v.iter().take(4).map(|(n, w)| format!("{:02x}:{:02x}:{}:{w}", n.t, n.a, if n.back { "b" } else { "o" })).collect::<Vec<_>>().join(",")
            },
            hist(&reach[..w]),
            hist(&reach[w..2 * w]),
            hist(&reach[2 * w..]),
            hist(&hold[..hw]),
            hist(&hold[hw..2 * hw]),
            hist(&hold[2 * hw..])
        );
        for e in lvl.events.drain(..) {
            println!("EVENT {e}");
        }
        if o.get("save_at").is_some_and(|v| v.split(',').any(|x| x == (sec + 1).to_string())) {
            state::save(&format!("{out}_at{}", lvl.lap), &lvl, &cl)?;
            println!("SAVED {out}_at{}", lvl.lap);
        }
        if (sec + 1) % every == 0 || sec + 1 == sections {
            // the held rows and the writer read in the still form where there is one
            if lvl.still > 0 {
                lvl.swap_forms();
            }
            if !held.is_empty() {
                let h = observe(&mut lvl, &mut cl, &held)?;
                print_by(&format!("HELD {}", lvl.lap), &h);
                // the card's probe of the same rows at every checkpoint: the face's mass on octets that are no text, by slice and reach
                probe_rows(&lvl, &mut cl, &held)?;
            }
            if !panel.is_empty() {
                let field = o.get("field").is_some_and(|v| v == "1");
                let (w, picks) = write(&mut lvl, &mut cl, &panel, wn, field)?;
                save_writes(&format!("{out}/w_{}", lvl.lap), &panel, &w)?;
                print_writes(&panel, &w, 1);
                print_scores(lvl.lap, &panel, &w);
                // `field=1`: the field read part by part at this checkpoint, beside the writes
                if field {
                    field_at(&lvl, &mut cl, &held, &panel, &w, &picks, &format!("{out}/field_{}", lvl.lap))?;
                }
                if both {
                    lvl.release_owed = true;
                    cl.owed = true;
                    let (w, picks) = write(&mut lvl, &mut cl, &panel, wn, field)?;
                    println!("RELEASE owed");
                    save_writes(&format!("{out}/w_{}_owed", lvl.lap), &panel, &w)?;
                    print_writes(&panel, &w, 1);
                    print_scores(lvl.lap, &panel, &w);
                    if field {
                        field_at(&lvl, &mut cl, &held, &panel, &w, &picks, &format!("{out}/field_{}_owed", lvl.lap))?;
                    }
                    lvl.release_owed = false;
                    cl.owed = false;
                }
            }
            if lvl.still > 0 {
                lvl.swap_forms();
            }
        }
    }
    // the two read forms side by side: each contact's exponents by ring and charge octave, the deposit read's then the still read's,
    // and the face's own by ring and reach (the formal thread's ask of December 6, 12:35 UTC: their difference is a map of where the
    // diet and the held rows part)
    if lvl.still > 0 {
        let x = |w: i32| format!("{:.3}", f64::from(w) / 65536.0);
        for c in &lvl.contacts {
            if let Some(o) = &c.other {
                for k in 0..holonics_hnn::level::DIGITS {
                    println!(
                        "FORMS {} {} ring={k} sources={} deposit={} still={}",
                        c.uid,
                        c.describe(),
                        c.mask.count_ones(),
                        c.w[k].iter().map(|&w| x(w)).collect::<Vec<_>>().join(","),
                        o.w[k].iter().map(|&w| x(w)).collect::<Vec<_>>().join(",")
                    );
                }
            }
        }
        if let Some(f) = &lvl.other_face {
            for k in 0..holonics_hnn::level::DIGITS {
                println!(
                    "FORMS face ring={k} deposit={} still={}",
                    lvl.face_w[k].iter().map(|&w| x(w)).collect::<Vec<_>>().join(","),
                    f.w[k].iter().map(|&w| x(w)).collect::<Vec<_>>().join(",")
                );
            }
        }
    }
    println!("LIVE_DONE laps={} octets={read_octets} s={}", lvl.lap, t0.elapsed().as_secs());
    state::save(out, &lvl, &cl)?;
    println!("SAVED {out}");
    Ok(())
}

fn write_cmd(args: &[String]) -> Res<()> {
    let (mut lvl, r, stores) = state::load(&args[0])?;
    let panel = store::prompts(&args[1])?;
    let n: u32 = args[2].parse()?;
    let card = driver::Card::open()?;
    // 24 warps a block: the section's kernels are bounded to 768 threads, as the live run reads them
    let mut cl = level::CardLevel::new(&card, r, card.multiprocessors, 24, 512)?;
    cl.load_stores(&stores.ok_or("a state without stores")?)?;
    let (w, _) = write(&mut lvl, &mut cl, &panel, n, false)?;
    save_writes(&args[3], &panel, &w)?;
    print_writes(&panel, &w, 2);
    print_scores(lvl.lap, &panel, &w);
    Ok(())
}

/// `observe STATE HELD [live]`: her held rows with no deposit; with `live`, each row read as she reads anything, depositing as she
/// goes, and each row alone: the rows are read in waves of one row a slice (pieces of one document never share a wave), and the
/// stores are put back as the state holds them before every wave, so no row reads another's deposits.
fn observe_cmd(args: &[String]) -> Res<()> {
    let (mut lvl, r, stores) = state::load(&args[0])?;
    let mut stores = stores.ok_or("a state without stores")?;
    let rows = store::rows(&args[1])?;
    let ruler = |o: &str| opts(&args[2..]).get(o).is_some_and(|v| v == "1");
    if ruler("tail") || ruler("joints") {
        for (k, words) in stores.0.iter_mut().enumerate() {
            lvl.sites[k].room = r[k];
            lvl.sites[k].words = std::mem::take(words);
        }
        return if ruler("joints") { joint_codes(&lvl, &rows) } else { tail(&lvl, &rows) };
    }
    let card = driver::Card::open()?;
    let mut cl = level::CardLevel::new(&card, r, card.multiprocessors, 24, 512)?;
    cl.load_stores(&stores)?;
    let o = opts(&args[2..]);
    // `rest=locked`: the contacts that read the locked ring rest for this read (the state on disk is unchanged)
    if o.get("rest").is_some_and(|v| v == "locked") {
        for c in &mut lvl.contacts {
            if c.mask & holonics_hnn::level::COPY != 0 {
                c.standing = false;
            }
        }
    }
    // `probe=1`: the face's mass on octets that are no text at every place of the rows, read on the card
    if o.get("probe").is_some_and(|v| v == "1") {
        return probe_rows(&lvl, &mut cl, &rows);
    }
    let mut sink = o.get("out").map(|_| Vec::new());
    let by = observe_into(&mut lvl, &mut cl, &rows, &mut sink)?;
    print_by("HELD", &by);
    let write_places = |path: &str, v: &[(usize, usize, i32)]| -> Res<()> {
        let mut t = String::new();
        for &(r, j, c) in v {
            t.push_str(&format!("{}\t{j}\t{c}\n", store_label(&rows[r])));
        }
        std::fs::write(path, t)?;
        Ok(())
    };
    if let (Some(path), Some(v)) = (o.get("out"), sink.as_ref()) {
        write_places(&format!("{path}.frozen.tsv"), v)?;
    }
    if args.get(2).is_some_and(|a| a == "live") {
        let mut live_places: Vec<(usize, usize, i32)> = Vec::new();
        let mut slices: BTreeMap<String, Vec<(usize, &store::Row)>> = BTreeMap::new();
        for (i, row) in rows.iter().enumerate() {
            slices.entry(row.slice.clone()).or_default().push((i, row));
        }
        let waves = slices.values().map(Vec::len).max().unwrap_or(0);
        let places = cl.places as usize;
        let streams = cl.streams();
        let mut live: BTreeMap<String, (i64, u64)> = BTreeMap::new();
        for wv in 0..waves {
            cl.load_stores(&stores)?;
            let wave: Vec<(usize, &store::Row)> = slices.values().filter_map(|v| v.get(wv).copied()).collect();
            let mut input = vec![level::NONE; streams * places];
            for (s, (_, row)) in wave.iter().enumerate() {
                for (j, &u) in row.text.iter().take(places).enumerate() {
                    input[s * places + j] = u16::from(u) | if j == 0 { level::START } else { 0 };
                }
            }
            let mut lv = lvl.clone();
            let code = cl.section(&mut lv, &input, true)?;
            for (s, (ri, row)) in wave.iter().enumerate() {
                let e = live.entry(row.slice.clone()).or_default();
                for j in 1..row.text.len().min(places) {
                    e.0 += i64::from(code[s * places + j]);
                    e.1 += 1;
                    live_places.push((*ri, j, code[s * places + j]));
                }
            }
        }
        print_by("HELD_LIVE", &live);
        if let Some(path) = o.get("out") {
            write_places(&format!("{path}.live.tsv"), &live_places)?;
        }
    }
    Ok(())
}

/// `observe STATE HELD joints=1`, on the CPU's threads (a premise read of the joints counted once, `HNN.NestedEvidence`): by
/// slice, the held rows' code in nats a place with the face's coefficients as the state reads them and at the counting numbers,
/// each with the learned exponents and with every exponent one. The state's exponents were learned under its own coefficients.
fn joint_codes(lvl: &Level, rows: &[store::Row]) -> Res<()> {
    use holonics_hnn::level::Coefficients as C;
    let hows = [C::AsRead, C::AsReadUnit, C::Counting, C::CountingUnit];
    let work = |part: usize, parts: usize| -> BTreeMap<String, [f64; 5]> {
        let mut by: BTreeMap<String, [f64; 5]> = BTreeMap::new();
        for row in rows.iter().skip(part).step_by(parts) {
            let mut h = holonics_hnn::level::empty_history();
            let e = by.entry(row.slice.clone()).or_default();
            for (j, &u) in row.text.iter().enumerate() {
                if j > 0 {
                    e[0] += 1.0;
                    for (i, &how) in hows.iter().enumerate() {
                        e[1 + i] += lvl.code_with(&h, u, how) as f64 / 65536.0 * std::f64::consts::LN_2;
                    }
                }
                holonics_hnn::level::push(&mut h, u, 0);
            }
        }
        by
    };
    let parts = std::thread::available_parallelism().map_or(1, |n| n.get());
    let shares: Vec<BTreeMap<String, [f64; 5]>> = std::thread::scope(|sc| {
        let hs: Vec<_> = (0..parts).map(|p| sc.spawn(move || work(p, parts))).collect();
        hs.into_iter().map(|h| h.join().expect("a share of the rows")).collect()
    });
    let mut by: BTreeMap<String, [f64; 5]> = BTreeMap::new();
    for b in shares {
        for (k, v) in b {
            by.entry(k).or_default().iter_mut().zip(v).for_each(|(a, x)| *a += x);
        }
    }
    println!("JOINTCODE slice places | as read | as read, exponents one | counting numbers | counting numbers, exponents one (nats a place)");
    let mut all = [0f64; 5];
    for (k, e) in &by {
        let n = e[0].max(1.0);
        println!("JOINTCODE {k} {} | {:.4} | {:.4} | {:.4} | {:.4}", e[0], e[1] / n, e[2] / n, e[3] / n, e[4] / n);
        all.iter_mut().zip(e).for_each(|(a, x)| *a += x);
    }
    let n = all[0].max(1.0);
    println!("JOINTCODE all {} | {:.4} | {:.4} | {:.4} | {:.4}", all[0], all[1] / n, all[2] / n, all[3] / n, all[4] / n);
    Ok(())
}

/// `observe STATE HELD tail=1`, on the CPU: at every place of her held rows the face over all 256 octets, and by slice the mass it
/// gives the octets past 0x7F and the control octets (under 0x20 but tab, newline and return; and 0x7F) beside how often each
/// comes; and the same at the places whose eight octets behind and whose own octet are plain text, where any such mass is a
/// write's way out of its prompt.
fn tail(lvl: &Level, rows: &[store::Row]) -> Res<()> {
    let one = (1u64 << (3 * holonics_hnn::word::FACE_BITS)) as f64;
    let plain = |o: u8| (0x20..0x7F).contains(&o) || o == b'\t' || o == b'\n' || o == b'\r';
    let control = |o: u8| !plain(o) && o < 0x80;
    type Acc = (BTreeMap<String, [f64; 10]>, BTreeMap<u32, [f64; 9]>, [[f64; 3]; 3], [f64; 4], [f64; 3]);
    // the rows read on every thread of the host, each a share of the rows, and the shares' sums added: sums of whole counts, so
    // the order they are added in changes nothing but the last bits of a float a printed reading rounds away
    let work = |part: usize, parts: usize| -> Acc {
        // by slice: places, code, mass past 0x7F, count past 0x7F, control mass, control count; plain places, their mass past 0x7F and control
        let mut by: BTreeMap<String, [f64; 10]> = BTreeMap::new();
        // at plain places, by the sources the deepest contact with a site reads: places, mass past 0x7F and control, code
        let mut by_reach: BTreeMap<u32, [f64; 9]> = BTreeMap::new();
        // on each ring, at every place a standing contact holds: places, arrivals the deepest contact had not met, the face's mass on
        // what it had not met
        let mut novel = [[0f64; 3]; 3];
        // the joints: places read, places where the gain's coefficients differ from the counting numbers, their summed difference, and
        // the most siblings on one reference, summed
        let mut joints = [0f64; 4];
        // the multiplicity of each holding contact's evidence, its siblings, and the contacts holding a place, summed
        let mut mult = [0f64; 3];
        for row in rows.iter().skip(part).step_by(parts) {
            let mut h = holonics_hnn::level::empty_history();
            let e = by.entry(row.slice.clone()).or_default();
            for (j, &u) in row.text.iter().enumerate() {
                if j > 0 {
                    let p = lvl.octets(&h, 1 << holonics_hnn::word::FACE_BITS);
                    let high: u64 = p[0x80..].iter().sum();
                    let ctl: u64 = (0..0x80).filter(|&o| control(o as u8)).map(|o| p[o]).sum();
                    e[0] += 1.0;
                    e[1] -= (p[usize::from(u)].max(1) as f64 / one).ln();
                    e[2] += high as f64 / one;
                    e[3] += f64::from(u8::from(u >= 0x80));
                    e[4] += ctl as f64 / one;
                    e[5] += f64::from(u8::from(control(u)));
                    if j >= 8 && row.text[j - 8..=j].iter().all(|&o| plain(o)) {
                        e[6] += 1.0;
                        e[7] += high as f64 / one;
                        e[8] += ctl as f64 / one;
                        // of it, the foreign octets that share the arrived octet's first two digits: the mass the last ring gives away
                        let same: u64 = (0..256usize).filter(|&o| !plain(o as u8) && o % 5 == usize::from(u) % 5 && o % 7 == usize::from(u) % 7).map(|o| p[o]).sum();
                        e[9] += same as f64 / one;
                        let b = by_reach.entry(lvl.reach(&h)).or_default();
                        b[0] += 1.0;
                        b[1] += (high + ctl) as f64 / one;
                        b[2] -= (p[usize::from(u)].max(1) as f64 / one).ln();
                        // the same face with every exponent scaled by 3/2, 2 and 3: its tail and its code
                        for (i, sc) in [3i64, 4, 6].into_iter().enumerate() {
                            let q = lvl.octets(&h, (sc << holonics_hnn::word::FACE_BITS) / 2);
                            let foreign: u64 = (0..256).filter(|&o| !plain(o as u8)).map(|o| q[o]).sum();
                            b[3 + 2 * i] += foreign as f64 / one;
                            b[4 + 2 * i] -= (q[usize::from(u)].max(1) as f64 / one).ln();
                        }
                    }
                }
                if j > 0 {
                    let (miss, sib) = lvl.joints(&h);
                    let (mu, sb, held) = lvl.multiplicity(&h);
                    mult[0] += mu as f64;
                    mult[1] += sb as f64;
                    mult[2] += held as f64;
                    joints[0] += 1.0;
                    joints[1] += f64::from(u8::from(miss > 0));
                    joints[2] += miss as f64;
                    joints[3] += sib as f64;
                    for (k, x) in lvl.novelty(&h, u).iter().enumerate() {
                        if let Some((arrived, mass)) = x {
                            novel[k][0] += 1.0;
                            novel[k][1] += f64::from(u8::from(*arrived));
                            novel[k][2] += *mass as f64 / f64::from(1u32 << holonics_hnn::word::FACE_BITS);
                        }
                    }
                }
                holonics_hnn::level::push(&mut h, u, 0);
            }
        }
        (by, by_reach, novel, joints, mult)
    };
    let parts = std::thread::available_parallelism().map_or(1, |n| n.get());
    let shares: Vec<Acc> = std::thread::scope(|sc| {
        let hs: Vec<_> = (0..parts).map(|p| sc.spawn(move || work(p, parts))).collect();
        hs.into_iter().map(|h| h.join().expect("a share of the rows")).collect()
    });
    let mut by: BTreeMap<String, [f64; 10]> = BTreeMap::new();
    let mut by_reach: BTreeMap<u32, [f64; 9]> = BTreeMap::new();
    let (mut novel, mut joints, mut mult) = ([[0f64; 3]; 3], [0f64; 4], [0f64; 3]);
    for (b, br, nv, jo, mu) in shares {
        for (k, v) in b {
            let e = by.entry(k).or_default();
            e.iter_mut().zip(v).for_each(|(a, x)| *a += x);
        }
        for (k, v) in br {
            let e = by_reach.entry(k).or_default();
            e.iter_mut().zip(v).for_each(|(a, x)| *a += x);
        }
        for k in 0..3 {
            novel[k].iter_mut().zip(nv[k]).for_each(|(a, x)| *a += x);
        }
        joints.iter_mut().zip(jo).for_each(|(a, x)| *a += x);
        mult.iter_mut().zip(mu).for_each(|(a, x)| *a += x);
    }
    let jn = joints[0].max(1.0);
    println!(
        "JOINTS places {} | where the gain's coefficients differ from the counting numbers {:.4} | their difference a place {:.3} | most siblings on one reference a place {:.2}",
        joints[0], joints[1] / jn, joints[2] / jn, joints[3] / jn
    );
    println!(
        "MULTIPLICITY contacts holding a place {:.2} | each one's evidence counted {:.3} times | siblings on its reference {:.3} | calibrating exponent 1/multiplicity {:.3}",
        mult[2] / jn,
        mult[0] / mult[2].max(1.0),
        mult[1] / mult[2].max(1.0),
        mult[2] / mult[0].max(1.0)
    );
    println!("NOVEL ring places | arrivals the deepest contact had not met | the face's mass on what it had not met");
    for (k, n) in novel.iter().enumerate() {
        println!("NOVEL {k} {} | {:.4} | {:.4}", n[0], n[1] / n[0].max(1.0), n[2] / n[0].max(1.0));
    }
    println!("TAIL slice places code | past-0x7F: mass, share | control: mass, share | plain places: share, mass past 0x7F, control mass, of it given at the last ring");
    for (k, e) in &by {
        let n = e[0].max(1.0);
        println!(
            "TAIL {k} {} {:.4} | {:.4} {:.4} | {:.4} {:.4} | {:.3} {:.4} {:.4} {:.4}",
            e[0], e[1] / n, e[2] / n, e[3] / n, e[4] / n, e[5] / n, e[6] / n, e[7] / e[6].max(1.0), e[8] / e[6].max(1.0), e[9] / e[6].max(1.0)
        );
    }
    let all: f64 = by_reach.values().map(|b| b[0]).sum();
    println!("TAIL_REACH sources of the deepest contact with a site | share of plain places | foreign mass, code: as it stands | exponents x1.5 | x2 | x3");
    for (r, b) in &by_reach {
        let n = b[0].max(1.0);
        println!(
            "TAIL_REACH {r} | {:.3} | {:.4} {:.4} | {:.4} {:.4} | {:.4} {:.4} | {:.4} {:.4}",
            b[0] / all.max(1.0), b[1] / n, b[2] / n, b[3] / n, b[4] / n, b[5] / n, b[6] / n, b[7] / n, b[8] / n
        );
    }
    Ok(())
}

/// `check`: the CPU reference and the card read the same small stream from the same empty level, one walker of one warp, and
/// every place's news and every exponent must agree.
fn check(args: &[String]) -> Res<()> {
    let card = driver::Card::open()?;
    println!("CARD {} multiprocessors={}", card.name, card.multiprocessors);
    let places = 4096u32;
    let mut text = Vec::new();
    while text.len() < places as usize {
        text.extend_from_slice(include_bytes!("../../hnn/src/level.rs"));
    }
    text.truncate(places as usize);
    let mut cpu = Level::new(20, true);
    cpu.propose();
    // the locked ring read standing and on trial, alone and with the unit one behind, so the check reaches its every path
    cpu.add(holonics_hnn::level::COPY, true, 1 << 14);
    cpu.add(holonics_hnn::level::COPY | 0b111, true, 1 << 14);
    cpu.add(holonics_hnn::level::COPY | 0b111_000, false, 0);
    let quarter = (1 << holonics_hnn::word::FACE_BITS) / 4;
    cpu.add(holonics_hnn::level::UNIT1 | 0b111, true, quarter);
    cpu.add(holonics_hnn::level::UNIT2 | holonics_hnn::level::OPEN, true, quarter);
    cpu.add(holonics_hnn::level::OPEN, false, 0);
    cpu.add(holonics_hnn::level::INTENT | 0b111, true, quarter);
    cpu.add(holonics_hnn::level::INTENT, false, 0);
    // navigators: the column above, a record read back from its `=`, and one on trial set at `;` from the last `l`
    let nav = |t: u8, a: u8, back: bool| holonics_hnn::level::Navigator { t, a, back };
    cpu.add_with(holonics_hnn::level::NAV, nav(b'\n', b'\n', false), None, true, quarter);
    cpu.add_with(holonics_hnn::level::NAV | 0b111, nav(b'=', b'=', true), None, true, quarter);
    // two walkers meeting at one contact (the junction)
    cpu.add_with(holonics_hnn::level::NAV | 0b111_000, nav(b'\n', b'\n', false), Some(nav(b'=', b'=', true)), true, quarter);
    cpu.add_with(holonics_hnn::level::NAV, nav(b';', b'l', false), None, false, 0);
    // level 1 with contacts of orders 0 to 2, its stores the card's room for them (two under the level's), naming by futures where
    // asked, and level 0 reading the names behind
    cpu.upper = holonics_hnn::upper::Upper::new(18).with_orders(3, quarter);
    cpu.upper.by_futures = opts(args).get("futures").is_some_and(|v| v == "1");
    cpu.add(holonics_hnn::level::NAME1 | holonics_hnn::level::NAME2 | 0b111, true, quarter);
    // the face's own exponent by reach read and stepped on both (`by_reach=0` without it, `by_reach=2` one a ring)
    cpu.by_reach = opts(args).get("by_reach").is_none_or(|v| v != "0");
    cpu.face_alone = opts(args).get("by_reach").is_some_and(|v| v == "2");
    cpu.by_gain = opts(args).get("by_gain").is_none_or(|v| v != "0");
    cpu.transport = opts(args).get("transport").is_some_and(|v| v == "1");
    let mut gpu = Level::new(0, true);
    gpu.by_reach = cpu.by_reach;
    gpu.face_alone = cpu.face_alone;
    gpu.by_gain = cpu.by_gain;
    gpu.transport = cpu.transport;
    // `fuse=1`: the step as the collision, on both; the card's one walker fused by its mass and charge must give its own place
    gpu.fuse = opts(args).get("fuse").is_some_and(|v| v == "1");
    cpu.fuse = gpu.fuse;
    // `open=parent`: each site of a contact that extends another opens at the parent site's law, on both
    gpu.parent_open = opts(args).get("open").is_some_and(|v| v == "parent");
    cpu.parent_open = gpu.parent_open;
    // `parent=learn`: the opening's mass stepped by the face's code, on both
    gpu.parent_learn = opts(args).get("parent").is_some_and(|v| v == "learn");
    cpu.parent_learn = gpu.parent_learn;
    gpu.parent_counts = opts(args).get("parent").is_some_and(|v| v == "counts");
    cpu.parent_counts = gpu.parent_counts;
    // `fade=1`: the claim at contention faded by a site's idle laps, on both
    gpu.fade = opts(args).get("fade").is_some_and(|v| v == "1");
    cpu.fade = gpu.fade;
    // `logface=1`: the face's exponent by reach stepped on its logarithm, on both
    gpu.log_face = opts(args).get("logface").is_some_and(|v| v == "1");
    cpu.log_face = gpu.log_face;
    // `group=1`: founding's credit shared by a place's reading tips, on both
    gpu.group = opts(args).get("group").is_some_and(|v| v == "1");
    cpu.group = gpu.group;
    gpu.contacts = cpu.contacts.clone();
    gpu.upper.contacts = cpu.upper.contacts.clone();
    gpu.upper.by_futures = cpu.upper.by_futures;
    gpu.next_uid = cpu.next_uid;
    let mut cl = level::CardLevel::new(&card, [20, 20, 20], 1, 1, places)?;
    // `nodep=1`: the section learns with no deposit (the still read's), on both
    cl.nodep = opts(args).get("nodep").is_some_and(|v| v == "1");
    // `cycle=R`: the reads that do not deposit charge the row's own sites, 2^R a ring, on both
    let cycle: u32 = opt(&opts(args), "cycle", 0);
    cl.set_cycle(cycle)?;
    cpu.set_cycle(cycle);
    // `release=owed`: the writer by the balance owed at the row's site, on both
    cpu.release_owed = opts(args).get("release").is_some_and(|v| v == "owed");
    cl.owed = cpu.release_owed;
    // the CPU's section opens as the card's does (the card's opens inside `section`)
    cpu.open_section(u64::from(places));
    let mut hist = empty_history();
    let mut cpu_code = Vec::new();
    for (j, &u) in text.iter().enumerate() {
        let read = Read { learn: true, measure: j >= places as usize / 2, loo: j & 3 == 0, deposit: !cl.nodep };
        let c = cpu.place(&hist, u, read);
        cpu_code.push(c);
        push(&mut hist, u, c);
        cpu.close(&mut hist, true);
    }
    // the CPU's section closes as the card's does (the card's closes inside `section`)
    cpu.close_section(u64::from(places));
    if cpu.log_face {
        cpu.fix_gauge();
    }
    let input: Vec<u16> = text.iter().enumerate().map(|(j, &u)| u16::from(u) | if j == 0 { level::START } else { 0 }).collect();
    let gpu_code = cl.section(&mut gpu, &input, true)?;
    let differ = (0..places as usize).filter(|&j| i64::from(gpu_code[j]) != cpu_code[j]).count();
    // the census of slots by contact, on both
    let mut held = vec![0u64; usize::from(u16::MAX) + 1];
    for st in &cpu.sites {
        st.held(&mut held);
    }
    cl.held(&mut gpu)?;
    let held_differ = gpu.contacts.iter().filter(|c| c.held != held[c.uid as usize]).count();
    println!("HELD census: contacts whose slots differ {held_differ} (slots {} on the card)", gpu.contacts.iter().map(|c| c.held).sum::<u64>());
    if held_differ > 0 {
        return Err("the card's census of slots disagrees with the CPU's".into());
    }
    let wdiff = cpu
        .contacts
        .iter()
        .zip(&gpu.contacts)
        .filter(|(a, b)| a.w != b.w || a.g2 != b.g2 || a.save != b.save || a.loo != b.loo)
        .count()
        + usize::from(cpu.face_w != gpu.face_w || cpu.face_g2 != gpu.face_g2 || cpu.parent_g != gpu.parent_g);
    // the same face run forward: 256 units from the stream's end, the card's draw word for word
    let mut clocks = holonics_hnn::level::Clocks::new(0);
    let mut cpu_w = Vec::new();
    for _ in 0..256 {
        let (u, n) = cpu.release(&hist, &mut clocks);
        cpu_w.push(u);
        push(&mut hist, u, n);
        cpu.close(&mut hist, false);
    }
    let gpu_w = cl.release(&gpu, 256)?;
    let wdiffer = (0..256).filter(|&j| cpu_w[j] != gpu_w[j]).count();
    println!("WRITE cpu  {}", shown(&cpu_w));
    println!("WRITE card {}", shown(&gpu_w[..256]));
    // the same text read again from no history with no deposit (the held rows' read; with `cycle=R`, its own charge): the CPU, the
    // card's section and the card's probe
    cpu.open_cycle();
    cpu.open_section(u64::from(places));
    let mut h2 = empty_history();
    let mut cpu_read = Vec::new();
    for &u in &text {
        let c = cpu.place(&h2, u, Read { learn: false, measure: false, loo: false, deposit: false });
        cpu_read.push(c);
        push(&mut h2, u, c);
        cpu.close(&mut h2, false);
    }
    let gpu_read = cl.section(&mut gpu, &input, false)?;
    let probe = cl.probe(&gpu, &input)?;
    let rdiffer = (0..places as usize).filter(|&j| i64::from(gpu_read[j]) != cpu_read[j]).count();
    // the probe reads the face by the section's law (the parent's opening and the log face included); the places where its code parts
    // from the section's are not yet located, so it is printed beside the section's, not matched
    let pdiffer = (0..places as usize).filter(|&j| probe.code[j] != gpu_read[j]).count();
    println!(
        "READ no deposit, cycle={cycle}: card section against the CPU differ={rdiffer}, cpu_bits={} card_bits={}; probe places apart from the section {pdiffer}, probe_bits={}",
        cpu_read.iter().sum::<i64>() >> 16,
        gpu_read.iter().map(|&c| i64::from(c)).sum::<i64>() >> 16,
        probe.code.iter().take(places as usize).map(|&c| i64::from(c)).sum::<i64>() >> 16
    );
    let cs: i64 = cpu_code.iter().sum();
    let gs: i64 = gpu_code.iter().map(|&c| i64::from(c)).sum();
    let up_differ = cpu.upper.contacts.iter().zip(&gpu.upper.contacts).filter(|(a, b)| a.w != b.w || a.g2 != b.g2).count();
    println!(
        "CHECK places={places} differ={differ} contacts_differ={wdiff} level1_differ={up_differ} writes_differ={wdiffer} cpu_bits={} card_bits={}",
        cs >> 16,
        gs >> 16
    );
    if differ > 0 || wdiff > 0 || wdiffer > 0 || up_differ > 0 || rdiffer > 0 {
        return Err("the card and the CPU reference disagree".into());
    }
    Ok(())
}
