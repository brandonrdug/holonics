//! [definition; theory, November 12 (the record of the opening's room, §4)] **`train-store`, the store's trainer**: a learner continued on a
//! store of whole documents (`tools/corpus_passage.py`), read by keyed stretches, one keyed state a stretch, in sections declared to fill one
//! batch of the card. Its cut is the reference port's (`store_stretch_census.py`, the passage record's receipts), draw for draw, and its lines
//! are held to the port's. Its law is in code and in the learner's state: the rate held at the state's `rate_bits`, every step standing at its
//! size, no growth but the letters' at the crossing, the step's transfer and external price printed and never acted on. It reads no
//! environment variable for its law: a run where any variable named `FIELD_…` is set is refused, but for the readings the card's driver
//! reads before any command (`FIELD_PROFILE`, `FIELD_PHASES`, `FIELD_TRACE`), which leave every bit of the state as it is.
//!
//! Why no room and no opening (the record §2 and §4): a document has no question and no answer; the code line's openings computed 0.704 of a
//! lap's sites for 0.018 of its compared places. Why one state a stretch (§4 item 2): a pass over fresh text meets a new stretch at every draw,
//! and a second state of the same bytes buys less than the next stretch does. Why a declared section (§4 item 3): a section is the unit a
//! deposit consumes, so its extent is law and is carried in the state; a section read from the device's free memory would let the bits follow
//! the schedule. Why the letters at a crossing (§4 item 4, [`holonics_engine::field::Constitution::lettered`]): the codec held only the code
//! passage's bytes and refused every other.

use holonics_engine::codec::Codec;
use holonics_engine::passage::held_out;
use holonics_engine::region::{views_of, OwnedRegion};
use crate::exterior::*;
use holonics_engine::codec::count;
use std::io::Read;
use std::path::Path;
use holonics_engine::field::{Learner, Realization, MaterialMean, PassSlice, StorePass};
use std::collections::HashMap;
use std::io::{BufRead, Seek, SeekFrom};
use holonics_engine::passage::{Cut, Piece, PieceBytes, Slice, Stretch, held_set};

/// The store's slices in its own order: `tools/corpus_passage.py`'s `SLICES` (Common Corpus's five), then the arithmetic world
/// (`tools/arithmetic_world.py`) and the word problems (`tools/words_passage.py`), joined on November 16 ([`join_store`]).
// [the lead, November 22] `theory` and `logic`: the repository's own guides and records, and its Lean (`tools/holonics_passage.py`).
// [the lead, November 23] `dialogue` and `acts`: the private conversation history, its turns and its tool calls with their results
// (`tools/history_passage.py`; Brandon, November 23 01:37Z), joined once a mix held its pull (G-T4); [November 24] `harness`, its
// system-side text, the curated collection in full (Brandon, 05:44Z). [November 25] `wave`, a sampled propagation at its boundary chart's
// thirteen levels on the octets no UTF-8 text holds (`tools/wave_passage.py`; G-M1), joined with its letters ([`join_store`]).
// [November 26] `pairs`, speech beside its words: each utterance's loudness at a frame of 10 ms on the wave's thirteen octets, then its
// transcript (`tools/speech_pairs.py`; Brandon, November 25 17:10Z and November 26 18:27Z). [December 2] `raster`, still images read a
// line at a time as a wave whose period is its line, on the wave's thirteen octets through its chart, each beside its digit in one
// document, the image first or the name first (`tools/raster_panel.py`; Brandon's message of December 2 19:15Z on the modalities joining now).
const SLICES: [&str; 15] = ["code", "web", "science", "books", "wikidata", "arithmetic", "words", "theory", "logic", "dialogue", "acts", "harness", "wave", "pairs", "raster"];
/// [definition; Build B] The most places the world's reaction takes: a signed value of 128 bits (39 digits and its sign) and a line feed, or
/// `?` between two line feeds.
const REACTION_BOUND: u64 = 41;

/// [definition; Build B] Whether the stretch of count `d` is an act of the world joined to its slice: one in `every`, keyed by the key
/// file's seed and the stretch's count (the mixer of [`holonics_engine::passage`]'s draws, SplitMix64).
/// [definition; the lead, November 23, an act answered in kind] The slice an act of the terrain is drawn from (the world's slice name is
/// [`holonics_engine::field::TERRAIN_WORLD`]).
const TERRAIN_ACT: usize = usize::MAX;
use holonics_engine::field::TERRAIN_WORLD;

fn acts_here(seed: u64, d: u64, every: u64) -> bool {
    let mut z = seed.wrapping_add(d.wrapping_mul(0x9E37_79B9_7F4A_7C15)) ^ 0x776F_726C_6400_0000;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    (z ^ (z >> 31)) % every == 0
}

/// [definition; the lead, November 24, an act answered in kind] **Her writer's draft of each prompt's next `run` places**, as `write-next`
/// writes on a line read by two streams: at each step every prompt with what it has written and one more site holding the void is read as a
/// passage by two streams, the open place at that last site is read (it hears every known place), and a letter is drawn from its face at the
/// field's own temperature by a keyed uniform under the letters' mass (the void is not drawn). One read of the field a place, all prompts
/// together. Returns each prompt's written places.
#[allow(clippy::too_many_arguments)]
pub(crate) fn write_strand(field: &holonics_engine::field::Constitution, prompts: &[&[usize]], run: usize, void: usize, seed: u64, past: bool, second: bool, realization: &mut dyn Realization) -> Result<Vec<Vec<usize>>> {
    let mix = |counter: u64| -> u64 { crate::ruler::tension::key_mix(seed, counter) };
    let mut written: Vec<Vec<usize>> = vec![Vec::new(); prompts.len()];
    for step in 0..run {
        let regions: Vec<OwnedRegion> = prompts
            .iter()
            .zip(&written)
            .map(|(p, w)| {
                let mut classes: Vec<usize> = p.iter().chain(w.iter()).copied().collect();
                classes.push(void);
                let n = classes.len();
                // [the lead, December 2] her act begins at her first written place
                OwnedRegion { strand: true, past, second, acts: vec![(0, p.len(), n)], ..OwnedRegion::plain(classes, vec![false; n]) }
            })
            .collect();
        let views = views_of(&regions);
        let faces = realization.read_faces(field, &views).map_err(|e| e.to_string())?;
        for (k, (face, w)) in faces.iter().zip(written.iter_mut()).enumerate() {
            let f = face.last().and_then(|f| f.as_ref()).ok_or("a written place that carries no face")?;
            let letters = f.total - f.masses[void];
            if letters == 0 {
                return Err("a face with no mass on a letter".into());
            }
            w.push(crate::ruler::tension::keyed_draw(f, void, false, letters, &mix, k, step).ok_or("a draw past the letters' mass")?);
        }
    }
    Ok(written)
}

/// [definition; theory, November 16 20:39Z] A draft's own places, the ones its refine redraws: its expression before its first `= `, or the
/// places before its first line feed, or every place it wrote. The `= `, the predicted value and what follows stay written.
fn draft_places(draft: &[u8]) -> usize {
    let eq = draft.windows(2).position(|w| w == b"= ");
    let feed = draft.iter().position(|&b| b == b'\n');
    match (eq, feed) {
        (Some(e), f) if f.is_none_or(|f| e < f) => e,
        (_, Some(f)) => f,
        _ => draft.len(),
    }
}

/// [definition; Build B] An act's prompt from its stretch's bytes: the last `records` whole lines of the stretch (each ending with its line
/// feed), or none where the stretch holds no whole line.
fn world_prompt(bytes: &[u8], records: usize) -> Option<Vec<u8>> {
    let last = bytes.iter().rposition(|&b| b == b'\n')?;
    let body = &bytes[..=last];
    let starts: Vec<usize> = std::iter::once(0).chain(body.iter().enumerate().filter(|(_, b)| **b == b'\n').map(|(k, _)| k + 1)).filter(|&k| k <= last).collect();
    // A line begins at the stretch's start only where the stretch begins a record; the first partial line is never a record.
    let whole: Vec<usize> = starts.iter().copied().filter(|&k| k > 0).collect();
    let from = *whole.iter().rev().nth(records.saturating_sub(1)).or(whole.first())?;
    Some(body[from..].to_vec())
}

/// The head of a slice's index of pieces (`tools/corpus_passage.py`'s `INDEX_HEAD`).
const INDEX_HEAD: &str = "document\ttitle_octets\ttext_octets\topens\tcloses";
/// The head of a store's counts (`tools/corpus_passage.py`'s `STORE_HEAD`).
const STORE_HEAD: &str = "role\tslice\tshare\tline_floor\tdocuments\tpieces\ttext_octets\tstore_octets\tsha256";
/// [definition; the record §4 item 1] **A stretch's two draws**: a context and a run, each on an octave uniform over `[4, 8)` to `[256, 512)`
/// and uniform within it, so a stretch is 8 to 1,022 places, 217 on the mean. The least stands under the near field (`NEAR`, 6 places) and the
/// longest stretch near twice the code line's mean mask region (458) and well inside the declared reach (3,771), so no ring is asked a distance
/// the code line never gave it. Written into the pass at the crossing; a wider range is a crossing with its own guess.
const LEAST: u64 = 4;
const OCTAVES: u64 = 7;
/// [definition; the record §4 item 3] **The section's first bounds**: 15,606,223 pairs of sites and 41,490 sites, which reserve nine tenths of
/// te7's one-batch peak store (8,440,325,846 octets) at 280 octets a pair and at the octets a site that 257 classes take (77,766), split at the
/// cut's own mean of 376.1 pairs of sites a site (`store_stretch_draw.txt`). Written into the pass at the crossing and changed only at a
/// declared crossing (a growth of the constitution).
const PAIRS_BOUND: u64 = 15_606_223;
const SITES_BOUND: u64 = 41_490;
/// The readings the card's driver reads before any command, which leave the state's bytes as they are; `FIELD_BLANK_LIVE` (with the profile)
/// reads a blank's face covector back at each return (November 16).
const READINGS: [&str; 4] = ["FIELD_PROFILE", "FIELD_PHASES", "FIELD_TRACE", "FIELD_BLANK_LIVE"];

/// A slice's file as its source of bytes.
struct SliceFile(std::fs::File);

impl PieceBytes for SliceFile {
    fn read_at(&mut self, at: u64, out: &mut [u8]) -> Result<()> {
        self.0.seek(SeekFrom::Start(at))?;
        self.0.read_exact(out)?;
        Ok(())
    }
}

/// [measurement; the port's `Tally`] A section's counts by the port's fields (the two pairs fields left to the port).
#[derive(Clone, Copy, Debug, Default)]
struct Tally {
    regions: u64,
    sites: u64,
    domain: u64,
    squared: u64,
    open: u64,
}

impl Tally {
    fn take(&mut self, region: &OwnedRegion, counted: usize) {
        // [the lead, November 18] A passage read by two streams stands on the card as its known stream's sites and as many open places, and
        // compares every place past its first.
        let n = region.classes.len() as u64 * if region.strand { 2 } else { 1 };
        self.regions += 1;
        self.sites += n;
        self.domain += counted as u64;
        self.squared += n * n;
        self.open += if region.strand { region.classes.len().saturating_sub(1) as u64 } else { region.unresolved.iter().filter(|&&u| u).count() as u64 };
    }

    fn text(&self) -> String {
        format!("regions={} sites={} domain={} squared={} open={}", self.regions, self.sites, self.domain, self.squared, self.open)
    }
}

/// The store's counts, `(role, slice) → (pieces, store octets)`, from its `STORE.tsv`.
pub(crate) fn store_counts(text: &str) -> Result<HashMap<(String, String), (u64, u128)>> {
    let mut lines = text.lines();
    if lines.next() != Some(STORE_HEAD) {
        return Err("a STORE.tsv that does not open with its head".into());
    }
    let mut out = HashMap::new();
    for line in lines {
        let w: Vec<&str> = line.split('\t').collect();
        if w.len() != 9 {
            return Err("a STORE.tsv row that is not nine fields".into());
        }
        out.insert((w[0].to_string(), w[1].to_string()), (count(w[5])? as u64, w[7].parse::<u128>()?));
    }
    Ok(out)
}

/// A slice's first `count` pieces from its index, each with its offset in the slice's file (the bytes of every piece before it).
fn pieces_of(path: &Path, count: u64) -> Result<Vec<Piece>> {
    let mut lines = std::io::BufReader::new(std::fs::File::open(path)?).lines();
    if lines.next().transpose()?.as_deref() != Some(INDEX_HEAD) {
        return Err("a slice's index that does not open with its head".into());
    }
    let mut out = Vec::with_capacity(count as usize);
    let mut offset = 0u64;
    for line in lines {
        if out.len() as u64 == count {
            break;
        }
        let line = line?;
        let w: Vec<u64> = line.split('\t').map(|v| v.parse::<u64>()).collect::<std::result::Result<_, _>>()?;
        let [document, title, text, opens, closes] = w[..] else { return Err("a slice's index row that is not five counts".into()) };
        let piece = Piece { document, offset, title, text, opens: opens == 1, closes: closes == 1 };
        // [theory, November 12, P49] A piece of no places would wrap the cut's `rest − 1`; `tools/corpus_passage.py` writes none.
        if piece.places() == 0 {
            return Err("a piece of zero places (tools/corpus_passage.py writes none)".into());
        }
        out.push(piece);
        offset += title + text;
    }
    if out.len() as u64 != count {
        return Err("a slice's index shorter than its role's pieces".into());
    }
    Ok(out)
}

/// [measurement; the record §4 item 4] Which byte values the store's documents hold, over every slice's training and held files (the line feed
/// counted as held: a piece that opens with a title is read with one), read a block at a time.
fn bytes_held(store: &Path) -> Result<[bool; 256]> {
    let mut held = [false; 256];
    held[b'\n' as usize] = true;
    let mut block = vec![0u8; READ_BUDGET as usize];
    for name in SLICES {
        for stem in ["DOCS", "HELD"] {
            let path = store.join(format!("{stem}_{name}.bin"));
            if !path.exists() {
                continue;
            }
            let mut file = std::fs::File::open(path)?;
            loop {
                let n = file.read(&mut block)?;
                if n == 0 {
                    break;
                }
                for &b in &block[..n] {
                    held[b as usize] = true;
                }
            }
        }
    }
    Ok(held)
}

/// A count of codes on `2^(−20)` bits over `sites` in millionths of a bit a site (toward zero, as `train-field`'s section line).
fn micro(code: i64, sites: usize) -> i128 {
    if sites == 0 {
        return 0;
    }
    (code as i128 * 1_000_000) / ((sites as i128) << 20)
}

/// The realization's counters as a line's words (`-` where it keeps none).
fn counters_text(realization: &dyn Realization) -> String {
    match realization.counters() {
        Some(c) => format!("reads={} returns={} pairs={} batches={} peak_store={}", c.reads, c.returns, c.pairs, c.batches, c.peak_store),
        None => "counters=-".to_string(),
    }
}

/// [measurement; the lead, November 25] The sections a `work` reading reads its slices' work at: the last of every sixteen holds its field
/// before its deposit, the next reads its own regions after its deposit and with that field, two extra comparison reads in sixteen
/// sections (a reading's schedule, no law's).
const WORK_EVERY: usize = 16;

/// `train-store UNITS UNITS_SHA STORE STORE_SHA ROLE KEYS KEYS_SHA CODEC CODEC_SHA HELD HELD_SHA SECTIONS SAVE STOP_MS OUT FROM FROM_SHA`:
/// the learner `FROM` continued over the store `STORE` (`STORE_SHA` its `STORE.tsv`'s) in the role `ROLE` (`prefix`, `train` or `held`), for
/// `SECTIONS` sections, saving `OUT/STATE.k` and `OUT/MEAN.k` every `SAVE` sections and at the last (`k` the sections done in this run, and
/// `MEAN.k` the mean of the states after each section since the save before); a section ending past `STOP_MS` from the run's start saves
/// `OUT/STATE.stopped` and ends. `CODEC` is the learner's codec; `HELD` is the code line's held passage, the yardstick read at the crossing.
///
/// [definition; the record §4 item 4] **The crossing** (a learner with no pass): the held passage read at the code line's codec and printed
/// as `STORE_YARDSTICK at=before` (`train-field`'s `FIELD_HELD` read, [`held_out`]); the byte values the store's documents hold counted, the
/// codec extended by the fresh ones in byte order (`field-codec-v3`, written as `OUT/CODEC`), the learner grown by as many letters
/// ([`Learner::lettered`]), the yardstick read again (`at=after`), the pass set at the store's start with its law (the octaves of a
/// stretch's draws, the section's bounds) and `OUT/STATE.0` saved. A continued learner (with its pass) reads on from its place.
pub fn train(args: &[String], realization: &mut dyn Realization) -> Result<()> {
    // [measurement; the lead, November 25, Brandon's 05:32Z: what steers is power at her ports, effort paired with flow] A trailing `work`
    // reads, at every `WORK_EVERY`-th section, the work each slice's news did on her through the section's deposit (`STORE_WORK`): the
    // opening's code at its regions' compared places before the deposit less after it, on the same stretches. A reading: the state's bytes
    // are the same with it and without it.
    let work_read = args.len() == 19 && args[18] == "work";
    if args.len() != 18 && !work_read {
        return Err("train-store UNITS UNITS_SHA STORE STORE_SHA ROLE KEYS KEYS_SHA CODEC CODEC_SHA HELD HELD_SHA SECTIONS SAVE STOP_MS OUT FROM FROM_SHA [work]".into());
    }
    let started = std::time::Instant::now();
    // [definition; the record §5, R5] The store's law reads no variable: every one named `FIELD_…` is refused, but for the card driver's two
    // readings.
    let set: Vec<String> = std::env::vars_os().filter_map(|(k, _)| k.into_string().ok()).filter(|k| k.starts_with("FIELD_") && !READINGS.contains(&k.as_str())).collect();
    if !set.is_empty() {
        return Err(format!("train-store reads no variable for its law, and {} set", set.join(", ")).into());
    }
    let units = units_of(&args[1], &args[2])?;
    if !units.merges().is_empty() {
        return Err("the store's cut is on bytes: a units file of merges is refused".into());
    }
    let store = Path::new(&args[3]);
    let counts = store_counts(std::str::from_utf8(&pinned_read(&store.join("STORE.tsv").to_string_lossy(), &args[4], READ_BUDGET as usize)?)?)?;
    let role = args[5].as_str();
    let keys = pinned_read(&args[6], &args[7], READ_BUDGET as usize)?;
    let seed = u64::from_be_bytes(keys.get(keys.len().saturating_sub(8)..).filter(|w| w.len() == 8).ok_or("a key file of fewer than eight bytes")?.try_into()?);
    let codec_text = String::from_utf8(pinned_read(&args[8], &args[9], READ_BUDGET as usize)?)?;
    let held_text_bytes = pinned_read(&args[10], &args[11], READ_BUDGET as usize)?;
    let (sections, save, stop_ms) = (positive(&args[12])?, positive(&args[13])?, positive(&args[14])? as u128);
    let out = Path::new(&args[15]);
    let from_text = pinned_read(&args[16], &args[17], STATE_BUDGET)?;
    let mut learner = Learner::from_text(std::str::from_utf8(&from_text)?).map_err(|e| e.to_string())?;
    // A state's text read and written back: every code line state reads and writes byte for byte (the pass line only where present).
    println!("STORE_STATE_TEXT bytes={} roundtrip={} pass={}", from_text.len(), if learner.to_text().as_bytes() == from_text.as_slice() { "equal" } else { "differs" }, if learner.pass.is_some() { "present" } else { "none" });
    if learner.to_text().as_bytes() != from_text.as_slice() {
        return Err("a state that does not read and write back byte for byte".into());
    }
    let names: Vec<&str> = SLICES.iter().copied().filter(|n| counts.contains_key(&(role.to_string(), n.to_string()))).collect();
    if names.is_empty() {
        return Err(format!("a store with no slice of the role {role}").into());
    }
    std::fs::create_dir(out)?;
    let mut codec = Codec::from_text(&codec_text, units)?;
    if learner.pass.is_none() {
        // The crossing.
        if learner.field.declaration.alphabet != codec.alphabet() {
            return Err("a crossing learner whose alphabet is not its codec's".into());
        }
        let before = held_out(&learner.field, &codec, &held_set(&codec, &held_text_bytes)?, realization)?;
        println!("STORE_YARDSTICK at=before {} ms={}", held_text(&before), started.elapsed().as_millis());
        let held = bytes_held(store)?;
        let standing: Vec<bool> = (0..256usize).map(|b| codec.encode(&[b as u8]).is_ok()).collect();
        let fresh: Vec<u32> = (0..256u32).filter(|&b| held[b as usize] && !standing[b as usize]).collect();
        let (n_held, n_standing) = (held.iter().filter(|&&h| h).count(), standing.iter().filter(|&&s| s).count());
        let standing_held = (0..256).filter(|&b| held[b] && standing[b]).count();
        println!("STORE_BYTES held={n_held} standing={n_standing} standing_held={standing_held} fresh={} held_by_none={} ms={}", fresh.len(), 256 - n_held, started.elapsed().as_millis());
        codec = codec.extended(&fresh)?;
        learner = learner.lettered(fresh.len()).map_err(|e| e.to_string())?;
        println!("STORE_LETTERS fresh={} alphabet={} void={} material={} ms={}", fresh.len(), codec.alphabet(), codec.void(), learner.field.material_len(), started.elapsed().as_millis());
        let after = held_out(&learner.field, &codec, &held_set(&codec, &held_text_bytes)?, realization)?;
        println!("STORE_YARDSTICK at=after {} ms={}", held_text(&after), started.elapsed().as_millis());
        learner.pass = Some(StorePass { role: role.to_string(), store: args[4].clone(), stretches: 0, least: LEAST, octaves: OCTAVES, pairs: PAIRS_BOUND, sites: SITES_BOUND, own: false, slices: names.iter().map(|n| PassSlice { name: n.to_string(), piece: 0, cursor: 0, taken: 0 }).collect(), world: None, frontier: 0, before: false, strand: false, past: false, second: false, terrain: None, slice_tension: None, slice_clock: None, slice_walk: None, slice_trail: None, joined: false, joined_whole: false });
        write_new(&out.join("STATE.0"), learner.to_text().as_bytes())?;
        println!("STORE_CROSSING role={role} saved=STATE.0 ms={}", started.elapsed().as_millis());
    }
    write_new(&out.join("CODEC"), codec.to_text().as_bytes())?;
    let pass = learner.pass.clone().ok_or("a learner with no pass past its crossing")?;
    if pass.role != role || pass.store != args[4] || pass.slices.iter().map(|s| s.name.as_str()).ne(names.iter().copied()) {
        return Err("a learner whose pass is of another role, store or slices".into());
    }
    if learner.field.declaration.alphabet != codec.alphabet() {
        return Err("a learner whose alphabet is not its codec's".into());
    }
    // [the record §5, R3] The declaration by part, and the pass's law.
    let d = learner.field.declaration;
    let l = learner.field.layout();
    println!(
        "STORE_DECLARATION alphabet={} void={} lanes={} lane_width={} heads={} still={} modes={} contacts={} carry={} triads={} ticks={} frames={} reach={} rate_bits={} material={} enc={} before={} after={} read_bias={} moment_before={} moment_after={} pace={} least={} octaves={} pairs_bound={} sites_bound={}",
        d.alphabet,
        codec.void(),
        d.lanes,
        d.lane_width(),
        d.heads,
        d.still,
        d.modes,
        d.contacts,
        d.carry,
        d.triads,
        d.ticks,
        d.frames,
        d.reach,
        learner.rate_bits,
        learner.field.material_len(),
        l.before - l.enc,
        l.after - l.before,
        l.q - l.after,
        l.moment_before - l.read_bias,
        l.moment_after - l.moment_before,
        l.temper - l.moment_after,
        l.moment_face - l.pace,
        pass.least,
        pass.octaves,
        pass.pairs,
        pass.sites
    );
    let stem = if role == "held" { "HELD" } else { "DOCS" };
    let mut slices = Vec::with_capacity(names.len());
    for &name in &names {
        let (count, quota) = counts[&(role.to_string(), name.to_string())];
        slices.push(Slice { name: name.to_string(), quota, pieces: pieces_of(&store.join(format!("{stem}_{name}.tsv")), count)?, source: Box::new(SliceFile(std::fs::File::open(store.join(format!("{stem}_{name}.bin")))?)) });
    }
    println!("STORE_PASS_AT stretches={} {} {} ms={}", pass.stretches, pass.slices.iter().map(|s| format!("{}_piece={} {}_cursor={} {}_taken={}", s.name, s.piece, s.name, s.cursor, s.name, s.taken)).collect::<Vec<_>>().join(" "), counters_text(realization), started.elapsed().as_millis());
    let mut cut = Cut { seed, slices, pass };
    let mut mean = MaterialMean::new(learner.field.material_len());
    // [definition; the lead, November 22, the second precision pass] Under a lattice the trainer also sums the whole words (each read part
    // plus its rest): at a save their mean is written as `WHOLE.k` beside `MEAN.k` (the mean of read parts), and each family's spread, the
    // end's whole words less that mean, re-founds the families whose spread moved a place ([`Learner::refound_lattice`]).
    // [the run-time thread, November 30] Where the lattice holds its own window the save writes `WHOLE.k` and re-founds nothing: the
    // window's count is the state's ([`holonics_engine::field::LatticeWindow`]), and a save is a write.
    let mut whole = learner.lattice.as_ref().map(|_| MaterialMean::new(learner.field.material_len()));
    // The step's price since the last save ([`Receipt::transfer`] and [`Receipt::external`]), printed and never acted on.
    let (mut transfers, mut externals, mut curvatures, mut priced, mut since) = (0i128, 0i128, 0i128, 0usize, 0usize);
    let mut prior: Option<i128> = None;
    let mut done = 0usize;
    let mut ended = false;
    // [measurement; theory, November 13, P56 item 4] The host's part of a section by phase, summed, printed where a reading is set (`FIELD_PROFILE`,
    // `FIELD_PHASES`): the cut, the views, the realized section (the card's run and the deposit on the host), the mean of states, the lines, the pass
    // line and the saves (ns).
    let host_phases = std::env::var_os("FIELD_PROFILE").is_some() || std::env::var_os("FIELD_PHASES").is_some();
    let mut host = [0u128; 7];
    // [measurement; the lead, November 25] The work reading's field before a deposit: the constitution the last of every sixteen sections
    // read, held to price that section's deposit on the next section's stretches, which no deposit has been fit on (`STORE_TRANSFER`).
    let mut before_deposit: Option<holonics_engine::field::Constitution> = None;
    while done < sections {
        let section_start = std::time::Instant::now();
        let mut regions: Vec<OwnedRegion> = Vec::new();
        let (mut tally, mut by_slice) = (Tally::default(), vec![0u64; cut.slices.len()]);
        let (mut in_pairs, mut in_sites) = (0u64, 0u64);
        // The section's stretches read at the frontier (the pass's share, [`holonics_engine::field::StorePass::frontier`]).
        let mut at_frontier = 0u64;
        // [definition; the lead, November 21] The terrain's own records, first in the section, as many regions of `records` records of one
        // kind as its share of the section's sites holds ([`holonics_engine::field::PassTerrain`]): every expression known, every answer and
        // its line feed open. A region's kind turns with the terrain's count of records, so every kind is met alike.
        let (mut terrain_regions, mut terrain_records, mut terrain_budget) = (0usize, 0u64, 0u64);
        // [definition; the lead, November 22] The terrain's count of records met when the section opens, kept so that a section the pass ends
        // in returns the records it drew ([`PassTerrain::met`]).
        let met_at_open = cut.pass.terrain.as_ref().map(|t| t.met);
        let worlds_at_open = cut.pass.terrain.as_ref().and_then(|t| t.worlds);
        // [the run-time thread, November 30] and its kinds' sites owed and turn, which the section's regions moved.
        let kinds_at_open = cut.pass.terrain.as_ref().and_then(|t| t.kinds.clone());
        let mut terrain_arith = 0usize;
        // Each terrain region the section reads: its kind and its answers among its compared places ([`TerrainSection::answers`]).
        let mut terrain_read: Vec<(usize, Vec<usize>)> = Vec::new();
        // [definition; the lead, November 23, an act answered in kind] Where the world is the terrain's (`world terrain EVERY RECORDS RUN`),
        // one region in `EVERY` (keyed by its first record's count) is an act: its records but the last stand as the prompt, she drafts the
        // last record from them, and the world answers what she wrote (`world::react`).
        let mut acts: Vec<(Vec<usize>, usize, Option<Vec<usize>>)> = Vec::new();
        let terrain_world = cut.pass.world.as_ref().filter(|w| w.slice == TERRAIN_WORLD).map(|w| w.every);
        if cut.pass.terrain.is_some() {
            let drawn = terrain_section(&mut cut.pass, &codec, seed)?;
            terrain_budget = drawn.budget;
            for ((((region, counted), &(last_start, key)), &kind), answers) in drawn.regions.into_iter().zip(&drawn.last).zip(&drawn.kinds).zip(drawn.answers) {
                if terrain_world.is_some_and(|e| last_start > 1 && acts_here(seed, key, e)) {
                    acts.push((region.classes[..last_start].to_vec(), TERRAIN_ACT, None));
                    continue;
                }
                tally.take(&region, counted);
                regions.push(region);
                terrain_read.push((kind, answers));
            }
            (in_pairs, in_sites, terrain_regions, terrain_records) = (drawn.pairs, drawn.sites, drawn.count, drawn.records);
            terrain_arith = drawn.arith_regions;
        }
        // [definition; Build B] The section's acts: the prompt's classes and the slice of each stretch the world answers.
        // [definition; the lead, November 23, a draft world] A draft world's act carries the passage's own symbols at the drafted places (its targets).
        let mut stretches_drawn = 0usize;
        // [definition; the lead, November 24] Each passage region's slice, in the order the regions stand from `passage_start`, so the
        // section's receipt carries each slice's tension into the next section's cut ([`StorePass::slice_tension`]).
        let (passage_start, mut region_slice) = (regions.len(), Vec::<usize>::new());
        // [definition; the lead, November 25] Whether each passage region's stretch ended its piece, the places it compares, and the section's
        // counts before its passage ([`StorePass::joined`]), so a joined passage is counted as the one region it is read as.
        let (mut region_done, mut region_counted, tally_before) = (Vec::<bool>::new(), Vec::<usize>::new(), tally);
        while let Some(drawn) = cut.next() {
            stretches_drawn += 1;
            let draft_world = cut.pass.world.as_ref().is_some_and(|w| w.records == 0);
            let act = cut.pass.world.as_ref().filter(|w| (!drawn.frontier || draft_world) && cut.slices[drawn.slice].name == w.slice && acts_here(seed, drawn.d, w.every) && (!draft_world || drawn.sites() > w.run + 1)).map(|w| w.run);
            // A draft world's act is the stretch itself, read by two streams: no reaction is appended.
            let n = drawn.sites() + act.filter(|_| !draft_world).map_or(0, |run| run + REACTION_BOUND);
            // A stretch read by two streams is staged as its known stream's sites and as many open places: the section's bounds are the card's.
            let n = if (drawn.frontier && cut.pass.strand) || (act.is_some() && draft_world) { 2 * n } else { n };
            if in_sites > 0 && (in_pairs + n * n > cut.pass.pairs || in_sites + n > cut.pass.sites) {
                break;
            }
            let prompt = match act {
                Some(run) => {
                    let at = cut.pass.slices[drawn.slice].clone();
                    let bytes = cut.slices[drawn.slice].bytes(at.piece as usize, at.cursor, drawn.q + drawn.a)?;
                    if draft_world {
                        // [definition; the lead, November 23, a draft world] The stretch less its last `run` places is the prompt; those places are the
                        // passage's answer to her draft. A stretch whose bytes hold no place before its last `run` is no act (its sites can stand
                        // above its bytes where it ends its piece: on W98p's lap a stretch of 28 bytes drew an act of 32 places at section 2,278).
                        let run = run as usize;
                        (bytes.len() > run + 1).then(|| (bytes[..bytes.len() - run].to_vec(), Some(bytes[bytes.len() - run..].to_vec())))
                    } else {
                        cut.pass.world.as_ref().and_then(|w| world_prompt(&bytes, w.records as usize)).map(|p| (p, None))
                    }
                }
                None => None,
            };
            let slice = drawn.slice;
            let piece_ends = drawn.done;
            at_frontier += u64::from(drawn.frontier);
            let Stretch { region, counted, .. } = cut.take(drawn, &codec)?;
            by_slice[slice] += 1;
            (in_pairs, in_sites) = (in_pairs + n * n, in_sites + n);
            match prompt {
                Some((p, truth)) => acts.push((codec.encode(&p)?, slice, truth.map(|t| codec.encode(&t)).transpose()?)),
                None => {
                    tally.take(&region, counted);
                    regions.push(region);
                    region_slice.push(slice);
                    region_done.push(piece_ends);
                    region_counted.push(counted);
                }
            }
        }
        // [definition; the lead, November 25, Fable's construction] A slice's consecutive stretches read as one passage ([`StorePass::joined`]).
        if cut.pass.joined {
            let passage: Vec<OwnedRegion> = regions.drain(passage_start..).collect();
            let (joined, slices, counted) = join_stretches(passage, &region_slice, &region_done, &region_counted, learner.field.declaration.reach, cut.pass.pairs, cut.pass.joined_whole);
            // The passage's counts again, a joined passage one region whose later stretches' first places are compared.
            tally = tally_before;
            for (region, &c) in joined.iter().zip(&counted) {
                tally.take(region, c);
            }
            regions.extend(joined);
            region_slice = slices;
        }
        // [definition; the lead, November 22] **A pass ends with its passage**: a section that draws no stretch of the role's documents ends
        // the pass, whatever the terrain's share would add (the terrain is a share of a section beside the passage, never a passage of its
        // own), and the records it drew are returned to the terrain's count. Reason: from November 21 the terrain filled every section, so the
        // pass's end, read as a section with no region, never came; on W82's lap the store's text ended at section 1,592 and the line trained
        // 1,408 sections on the terrain alone, its held text 0.11 nats a place over W81e's mean on the 800 held frontier rows.
        if stretches_drawn == 0 && acts.iter().all(|a| a.1 == TERRAIN_ACT) {
            if let (Some(t), Some(m)) = (cut.pass.terrain.as_mut(), met_at_open) {
                t.met = m;
                t.worlds = worlds_at_open;
                t.kinds = kinds_at_open;
            }
            ended = true;
            break;
        }
        // [definition; Build B] The field acts and the world answers: each act's prompt released `run` places on the field as it stands
        // (the writer `write-store` runs, keyed by the pass's count of stretches), the world's reaction to each draft appended, and the
        // reaction alone open. The prompt and the draft are known context, never a target.
        let mut world_line = String::new();
        if let (Some(w), false) = (cut.pass.world.clone(), acts.is_empty()) {
            let run = w.run as usize;
            let release: Vec<(&[usize], usize)> = acts.iter().map(|(p, _, _)| (p.as_slice(), run)).collect();
            let act_seed = seed ^ cut.pass.stretches.wrapping_mul(0x9E37_79B9_7F4A_7C15);
            // [definition; the lead, November 23, a draft world] A draft world that refines draws each draft whole from one read and reopens it
            // `refine` times (the release's runs, no bound on a run); otherwise the writer's sweeps draw one place a read.
            let joint = w.records == 0 && w.refine > 0;
            let (sweeps, passes, bound) = if joint { (1, w.refine as usize, i128::MAX) } else { (run, 0, 0) };
            // [definition; the lead, November 24, an act answered in kind] The terrain's acts are drafted by her own writer, read by two streams
            // place after place as `write-next` writes (`write_strand`): the release below reads its open places from both sides, a regime she
            // neither trains in nor writes with, and on W102a's lap the world could read 0.7% of the drafts it drew.
            let mut drafts = if w.slice == TERRAIN_WORLD {
                let prompts: Vec<&[usize]> = acts.iter().map(|(p, _, _)| p.as_slice()).collect();
                let mut written = write_strand(&learner.field, &prompts, run, codec.void(), act_seed, cut.pass.past, cut.pass.second, realization)?;
                for d in &mut written {
                    d.push(codec.void());
                }
                written
            } else {
                learner.field.sample_runs(&release, sweeps, passes, codec.void(), act_seed, bound, true, false, None, false, realization, &mut |_, _| true, &mut |_| {}).map_err(|e| e.to_string())?
            };
            if w.refine > 0 && !joint {
                // [definition; theory, November 16 20:39Z] Each draft redrawn once, place by place in landmark order, its predicted reaction known.
                let lens: Vec<usize> = drafts.iter().map(|d| draft_places(&codec.decode(&d[..d.iter().position(|&c| c == codec.void()).unwrap_or(d.len())]))).collect();
                let prompts: Vec<&[usize]> = acts.iter().map(|(p, _, _)| p.as_slice()).collect();
                drafts = learner.field.refine_drafts(&prompts, &drafts, &lens, codec.void(), act_seed ^ 0x7265_6669_6E65, realization).map_err(|e| e.to_string())?;
            }
            let (mut read_ok, mut draft_places, mut world_places) = (0usize, 0usize, 0usize);
            let first = regions.len();
            for ((prompt, slice, truth), draft) in acts.iter().zip(&drafts) {
                let written = &draft[..draft.iter().position(|&c| c == codec.void()).unwrap_or(draft.len())];
                if *slice == TERRAIN_ACT {
                    // [definition; the lead, November 23, an act answered in kind] The terrain's act, read by two streams as the terrain is: the
                    // prompt's records compared as the terrain compares them, her drafted expression known and not compared, and the world's
                    // answer compared, so the comparison stands at what the world returned (the formal thread's record of November 23, §3.1).
                    let reaction = crate::world::react(&codec.decode(written));
                    if reaction.appended != b"?\n" && reaction.appended != b"\n?\n" {
                        read_ok += 1;
                    }
                    let answered = codec.encode(&reaction.appended)?;
                    let drafted = &written[..reaction.read.min(written.len())];
                    let mut classes = prompt.clone();
                    classes.extend_from_slice(drafted);
                    classes.extend_from_slice(&answered);
                    let mut targets = prompt.clone();
                    targets.extend(std::iter::repeat_n(holonics_engine::field::UNCOMPARED, drafted.len()));
                    targets.extend_from_slice(&answered);
                    let n = classes.len();
                    let region = OwnedRegion { strand: true, past: cut.pass.past, second: cut.pass.second, targets: Some(targets), acts: vec![(0, prompt.len(), n)], ..OwnedRegion::plain(classes, vec![false; n]) };
                    tally.take(&region, n - 1 - drafted.len());
                    (draft_places, world_places) = (draft_places + drafted.len(), world_places + answered.len());
                    regions.push(region);
                    continue;
                }
                if let Some(truth) = truth {
                    // [definition; the lead, November 23, a draft world] Her draft stands in the known stream after the prompt, and every place is
                    // compared with the passage's own symbol there: the prompt's with themselves, the drafted places with what the passage holds.
                    let k = written.len().min(truth.len());
                    let mut classes = prompt.clone();
                    classes.extend_from_slice(&written[..k]);
                    let mut targets = prompt.clone();
                    targets.extend_from_slice(&truth[..k]);
                    let n = classes.len();
                    if n < 2 {
                        continue;
                    }
                    let agree = (0..k).filter(|&t| written[t] == truth[t]).count();
                    read_ok += usize::from(agree == k);
                    let region = OwnedRegion { strand: true, past: cut.pass.past, second: cut.pass.second, targets: Some(targets), acts: vec![(0, prompt.len(), n)], ..OwnedRegion::plain(classes, vec![false; n]) };
                    tally.take(&region, n - 1);
                    (draft_places, world_places) = (draft_places + k, world_places + agree);
                    regions.push(region);
                    continue;
                }
                let reaction = crate::world::react(&codec.decode(written));
                if reaction.appended != b"?\n" && reaction.appended != b"\n?\n" {
                    read_ok += 1;
                }
                let answered = codec.encode(&reaction.appended)?;
                let mut classes = prompt.clone();
                classes.extend_from_slice(&written[..reaction.read.min(written.len())]);
                let known = classes.len();
                classes.extend_from_slice(&answered);
                let mut open = vec![false; known];
                open.extend(std::iter::repeat_n(true, answered.len()));
                let region = OwnedRegion::plain(classes, open);
                tally.take(&region, answered.len());
                (draft_places, world_places) = (draft_places + reaction.read.min(written.len()), world_places + answered.len());
                regions.push(region);
            }
            world_line = format!("acts={} read={read_ok} draft_places={draft_places} world_places={world_places} first={first}", acts.len());
        }
        let regions_ms = section_start.elapsed().as_millis();
        host[0] += section_start.elapsed().as_nanos();
        let views_start = std::time::Instant::now();
        let views = views_of(&regions);
        host[1] += views_start.elapsed().as_nanos();
        // [the lead, November 25] A pass that holds its slices' trails reads their work at every such section: the trail's charge.
        let reading = work_read || cut.pass.slice_trail.is_some();
        if reading && done % WORK_EVERY == WORK_EVERY - 1 {
            before_deposit = Some(learner.field.clone());
        }
        let deposit_start = std::time::Instant::now();
        let receipt = learner.section_realized(&views, realization).map_err(|e| e.to_string())?;
        let deposit_ms = deposit_start.elapsed().as_millis();
        host[2] += deposit_start.elapsed().as_nanos();
        let mean_start = std::time::Instant::now();
        mean.take(&learner.field).map_err(|e| e.to_string())?;
        if let Some(w) = whole.as_mut() {
            w.take_whole(&learner).map_err(|e| e.to_string())?;
        }
        // [definition; the run-time thread, November 30] Where the lattice holds its own window its count is the state's: the section's
        // whole words join it, and the lattice is re-founded where it closes, whatever the saves ([`Learner::lattice_tick`]).
        let window_closed = learner.lattice_tick().map_err(|e| e.to_string())?;
        host[3] += mean_start.elapsed().as_nanos();
        let lines_start = std::time::Instant::now();
        if receipt.sites as u64 != tally.domain {
            return Err(format!("a section whose receipt counts {} sites against the cut's domain of {}", receipt.sites, tally.domain).into());
        }
        let opt = |v: Option<i64>| v.map_or("-".to_string(), |c| micro(c, receipt.sites).to_string());
        // [P60 item 6] The opening's code over the section's compared places, in millionths of a bit a place, where the field has the lift; a
        // line of a field without it is the line as before.
        let opening = if receipt.opening.is_empty() {
            String::new()
        } else {
            let (code, places) = receipt.opening.iter().fold((0i128, 0usize), |(c, n), &(rc, rn)| (c + rc as i128, n + rn));
            format!(" opening={} opening_places={places}", if places == 0 { 0 } else { (code * 1_000_000) / ((places as i128) << 20) })
        };
        // The count of the section's regions read at the frontier, on the line only where the pass declares a share, so a line without one
        // is the line as before.
        let frontier = if cut.pass.frontier > 0 { format!(" frontier={at_frontier}") } else { String::new() };
        println!(
            "STORE_SECTION n={done} {} {} stretches={} before={} after={} deposited={} transfer={} external={} rate={}{opening}{frontier} regions_ms={regions_ms} deposit_ms={deposit_ms} ms={}",
            tally.text(),
            cut.slices.iter().zip(&by_slice).map(|(s, n)| format!("{}={n}", s.name)).collect::<Vec<_>>().join(" "),
            cut.pass.stretches,
            micro(receipt.code_before, receipt.sites),
            opt(receipt.code_after),
            receipt.deposited,
            opt(receipt.transfer),
            opt(receipt.external),
            learner.rate_bits,
            section_start.elapsed().as_millis()
        );
        if !world_line.is_empty() {
            // [measurement; Build B] The world's places' code at the section's comparison (the opening's, before the deposit), in millionths of a
            // bit a place, beside the section's own line.
            let first: usize = world_line.rsplit("first=").next().and_then(|v| v.parse().ok()).unwrap_or(regions.len());
            let (code, places) = receipt.opening.iter().skip(first).fold((0i128, 0usize), |(c, n), &(rc, rn)| (c + rc as i128, n + rn));
            println!("STORE_WORLD n={done} {world_line} world_code={}", if places == 0 { 0 } else { (code * 1_000_000) / ((places as i128) << 20) });
        }
        if reading && done % WORK_EVERY == 0 && !receipt.opening.is_empty() {
            // [measurement; the lead, November 25] Each slice's work through a deposit, in millionths of a bit a compared place. `STORE_WORK`:
            // the opening's code on the section's own regions before its deposit less after it, the stretches the deposit was fit on (in
            // sample). `STORE_TRANSFER`, where the section before held its field: these regions read with the field before that section's
            // deposit less as this section's comparison read them (after it), so that deposit priced on stretches no deposit has been fit on
            // (out of sample), the slice's reducible news; positive where the deposit took up what the slice teaches, negative where what
            // the other slices moved costs it. Why both: in sample the slices that repeat inside a document take two to ten times the rest,
            // and the section before's own stretches, read again after the next deposit, carry that deposit's momentum of their own fit.
            let n = cut.slices.len();
            let per = |b: i128, a: i128, places: usize| micro_signed(b - a, places);
            let line = |tag: &str, sums: &[(i128, i128, usize)]| {
                let (tb, ta, tp) = sums.iter().fold((0i128, 0i128, 0usize), |(x, y, z), s| (x + s.0, y + s.1, z + s.2));
                println!("{tag} n={done} all={} places={tp} {}", per(tb, ta, tp), cut.slices.iter().zip(sums).map(|(s, &(b, a, p))| format!("{}={}/{}", s.name, per(b, a, p), p)).collect::<Vec<_>>().join(" "));
            };
            let sum_of = |codes: &[Vec<Option<i64>>]| -> Vec<(i128, i128, usize)> {
                let mut sums = vec![(0i128, 0i128, 0usize); n];
                for (r, &sl) in region_slice.iter().enumerate() {
                    if let (Some(&(b, p)), Some(c)) = (receipt.opening.get(passage_start + r), codes.get(passage_start + r)) {
                        let a: i128 = c.iter().flatten().map(|&v| i128::from(v)).sum();
                        (sums[sl].0, sums[sl].1, sums[sl].2) = (sums[sl].0 + i128::from(b), sums[sl].1 + a, sums[sl].2 + p);
                    }
                }
                sums
            };
            let (_, _, after) = realization.read_and_return_opening(&learner.field, &views).map_err(|e| e.to_string())?;
            line("STORE_WORK", &sum_of(&after));
            if let Some(field) = before_deposit.take() {
                let (_, _, earlier) = realization.read_and_return_opening(&field, &views).map_err(|e| e.to_string())?;
                // `sum_of` pairs the comparison's codes (after the deposit before) with these (before it): the deposit's work is earlier less now.
                let sums: Vec<(i128, i128, usize)> = sum_of(&earlier).into_iter().map(|(now, then, p)| (then, now, p)).collect();
                line("STORE_TRANSFER", &sums);
                // [definition; the lead, November 25] Each slice's trail charged by its out-of-sample work, `(x − trail)/R`, `R` the readings
                // in a mean's window ([`holonics_engine::field::StorePass::slice_trail`]); a slice the section did not read keeps its trail.
                let window = (save / WORK_EVERY).max(1) as i128;
                if let Some((trail, _)) = cut.pass.slice_trail.as_mut() {
                    for (t, &(b, a, p)) in trail.iter_mut().zip(&sums) {
                        if p > 0 {
                            let x = per(b, a, p);
                            *t = i64::try_from(i128::from(*t) + (x - i128::from(*t)) / window).unwrap_or(*t);
                        }
                    }
                    println!("STORE_TRAIL n={done} {}", cut.slices.iter().zip(trail.iter()).map(|(s, t)| format!("{}={t}", s.name)).collect::<Vec<_>>().join(" "));
                }
            }
        }
        if let Some(ts) = cut.pass.slice_tension.as_mut() {
            // [definition; the lead, November 24] Each slice's tension, read from the section's opening code at its regions' open places
            // (millionths of a bit a place), carried into the next section's cut; a slice the section did not read keeps its reading.
            let mut sums = vec![(0i128, 0usize); ts.len()];
            for (r, &sl) in region_slice.iter().enumerate() {
                if let Some(&(c, n)) = receipt.opening.get(passage_start + r) {
                    sums[sl].0 += i128::from(c);
                    sums[sl].1 += n;
                }
            }
            for (t, &(c, n)) in ts.iter_mut().zip(&sums) {
                if n > 0 {
                    *t = micro_a_place(c, n);
                }
            }
            println!("STORE_TENSION n={done} {}", cut.slices.iter().zip(ts.iter()).map(|(s, t)| format!("{}={t}", s.name)).collect::<Vec<_>>().join(" "));
        }
        if let Some(t) = cut.pass.terrain.as_mut() {
            // [definition; the lead, November 21] The terrain's tension and the passage's, read from the section's opening code at their open
            // places (millionths of a bit a place), carried into the next section's share. A side with no places keeps its reading.
            let micro_of = |part: &[(i64, usize)]| {
                let (code, places) = part.iter().fold((0i128, 0usize), |(c, n), &(rc, rn)| (c + i128::from(rc), n + rn));
                (places > 0).then(|| micro_a_place(code, places))
            };
            if t.kinds.is_some() {
                // [definition; the run-time thread's law of November 30 05:27 UTC] One tension a kind: each kind's code a place over its
                // regions of this section, a world's tension the mean of its kinds', and with `answers` every reading the comparison's own.
                let streams: Vec<usize> = if t.worlds.is_some() { vec![crate::world::KINDS.len(), crate::sentences::KINDS.len()] } else { vec![t.kinds.as_ref().map_or(0, |k| k.codes.len())] };
                let by_kind = kind_codes(&receipt, &terrain_read, t.kinds.as_ref().map_or(0, |k| k.codes.len()), t.answers)?;
                let read = if t.answers { &receipt.finals } else { &receipt.opening };
                let passage = micro_of(read.get(terrain_read.len()..).unwrap_or(&[]));
                if let Some(k) = t.kinds.as_mut() {
                    // [the run-time thread, November 30 06:50 UTC] A kind's reading charges its store
                    // (`holonics_engine::field::TerrainKinds::charge`), which holds no more places than the terrain compares in a
                    // section: this section's places at the read face, what the terrain's one tension stands on.
                    let hold: u64 = by_kind.iter().map(|&(_, places)| places as u64).sum();
                    for (kind, &(code, places)) in by_kind.iter().enumerate() {
                        k.charge(kind, micro_bits(code), places as u64, hold);
                    }
                    let means = k.means(&streams);
                    t.tension_world = means[0];
                    if let (Some(w), Some(&m)) = (t.worlds.as_mut(), means.get(1)) {
                        w.0 = m;
                    }
                }
                if let Some(p) = passage {
                    t.tension_passage = p;
                }
            } else if receipt.opening.len() >= terrain_regions {
                let (world, passage) = receipt.opening.split_at(terrain_regions);
                // [`PassTerrain::worlds`] each world's tension at its own open places, the arithmetic world's regions first
                match t.worlds.as_mut() {
                    Some(ws) if terrain_arith <= world.len() => {
                        let (a, sw) = world.split_at(terrain_arith);
                        if let Some(w) = micro_of(a) {
                            t.tension_world = w;
                        }
                        if let Some(w) = micro_of(sw) {
                            ws.0 = w;
                        }
                    }
                    _ => {
                        if let Some(w) = micro_of(world) {
                            t.tension_world = w;
                        }
                    }
                }
                if let Some(p) = micro_of(passage) {
                    t.tension_passage = p;
                }
            }
            // The kinds' tensions and the sites carried, on the line only where the terrain holds them: a line without is the line as before.
            let kinds = t.kinds.as_ref().map_or(String::new(), |k| {
                let join = |v: Vec<String>| v.join(",");
                format!(" kinds={} over={} owed={} turn={}", join(k.tensions().iter().map(u64::to_string).collect()), join(k.places.iter().map(u64::to_string).collect()), join(k.owed.iter().map(u64::to_string).collect()), k.turn)
            });
            println!(
                "STORE_TERRAIN n={done} regions={terrain_regions} records={terrain_records} budget={terrain_budget} met={} world_code={} passage_code={} next_share={}{kinds}",
                t.met,
                t.tension_world,
                t.tension_passage,
                t.share(cut.pass.sites)
            );
        }
        if let (Some(t), Some(e)) = (receipt.transfer, prior) {
            (transfers, externals, curvatures, priced) = (transfers + t as i128, externals + e, curvatures + (t as i128 - e), priced + 1);
        }
        prior = receipt.external.filter(|_| receipt.deposited && receipt.halvings == 0).map(i128::from);
        host[4] += lines_start.elapsed().as_nanos();
        let pass_start = std::time::Instant::now();
        learner.pass = Some(cut.pass.clone());
        host[5] += pass_start.elapsed().as_nanos();
        done += 1;
        since += 1;
        if let Some(n) = window_closed {
            println!("STORE_LATTICE k={done} refounded={n} window={} {}", learner.lattice.as_ref().and_then(|l| l.window.as_ref()).map_or(0, |w| w.every), lattice_line(&learner));
        }
        let saves_start = std::time::Instant::now();
        if done % save == 0 || done == sections {
            let refounded = save_whole(&mut learner, whole.as_ref(), out, done)?;
            write_new(&out.join(format!("STATE.{done}")), learner.to_text().as_bytes())?;
            let (rest, moved, square) = mean.released(&learner.field).map_err(|e| e.to_string())?;
            let mut resting = learner.clone();
            resting.field = rest;
            write_new(&out.join(format!("MEAN.{done}")), resting.to_text().as_bytes())?;
            if let Some(n) = refounded {
                println!("STORE_LATTICE k={done} refounded={n} {}", lattice_line(&learner));
            }
            println!(
                "STORE_SAVE k={done} sections={since} states={} moved={moved} square={square} priced={priced} transfer={transfers} external={externals} curvature={curvatures} octave={} rate={} {} ms={}",
                mean.states(),
                step_transfer(2 * transfers, curvatures),
                learner.rate_bits,
                counters_text(realization),
                started.elapsed().as_millis()
            );
            mean = MaterialMean::new(learner.field.material_len());
            whole = learner.lattice.as_ref().map(|_| MaterialMean::new(learner.field.material_len()));
            (transfers, externals, curvatures, priced, since) = (0, 0, 0, 0, 0);
        }
        host[6] += saves_start.elapsed().as_nanos();
        if started.elapsed().as_millis() > stop_ms {
            write_new(&out.join("STATE.stopped"), learner.to_text().as_bytes())?;
            println!("STORE_STOPPED sections={done}/{sections} stretches={} {} ms={}", cut.pass.stretches, counters_text(realization), started.elapsed().as_millis());
            return Ok(());
        }
    }
    if ended && since > 0 {
        let refounded = save_whole(&mut learner, whole.as_ref(), out, done)?;
        if let Some(n) = refounded {
            println!("STORE_LATTICE k={done} refounded={n} {}", lattice_line(&learner));
        }
        write_new(&out.join(format!("STATE.{done}")), learner.to_text().as_bytes())?;
        let (rest, moved, square) = mean.released(&learner.field).map_err(|e| e.to_string())?;
        let mut resting = learner.clone();
        resting.field = rest;
        write_new(&out.join(format!("MEAN.{done}")), resting.to_text().as_bytes())?;
        println!("STORE_SAVE k={done} sections={since} states={} moved={moved} square={square} priced={priced} transfer={transfers} external={externals} curvature={curvatures} octave={} rate={} {} ms={}", mean.states(), step_transfer(2 * transfers, curvatures), learner.rate_bits, counters_text(realization), started.elapsed().as_millis());
    }
    if host_phases {
        // A reading's milliseconds to one decimal from its nanoseconds, nearest (integers: the guard lints bar floats in this crate).
        let ms = |ns: u128| {
            let tenths = (ns + 50_000) / 100_000;
            format!("{}.{}", tenths / 10, tenths % 10)
        };
        // [measurement; theory, November 13, P58 item 4] The deposit's parts (`SECTION_PARTS`).
        let parts: Vec<String> = holonics_engine::field::SECTION_PARTS
            .iter()
            .zip(holonics_engine::field::SECTION_PART_NAMES)
            .map(|(p, name)| format!("{name}_ms={}", ms(u128::from(p.load(std::sync::atomic::Ordering::Relaxed)))))
            .collect();
        println!("STORE_DEPOSIT_PARTS sections={done} {}", parts.join(" "));
        println!(
            "STORE_HOST sections={done} cut_ms={} views_ms={} realized_ms={} mean_ms={} lines_ms={} pass_ms={} saves_ms={} elapsed_ms={}",
            ms(host[0]),
            ms(host[1]),
            ms(host[2]),
            ms(host[3]),
            ms(host[4]),
            ms(host[5]),
            ms(host[6]),
            started.elapsed().as_millis()
        );
    }
    println!(
        "STORE_PASS role={role} sections={done} stretches_read={} ended={ended} {} ms={}",
        cut.pass.stretches,
        cut.pass.slices.iter().map(|s| format!("{}_pieces={}", s.name, s.piece)).collect::<Vec<_>>().join(" "),
        started.elapsed().as_millis()
    );
    Ok(())
}

/// The variables a store command refuses: every one named `FIELD_…` but the card driver's two readings ([`READINGS`]).
pub(crate) fn refuse_variables(command: &str) -> Result<()> {
    let set: Vec<String> = std::env::vars_os().filter_map(|(k, _)| k.into_string().ok()).filter(|k| k.starts_with("FIELD_") && !READINGS.contains(&k.as_str())).collect();
    if !set.is_empty() {
        return Err(format!("{command} reads no variable for its law, and {} set", set.join(", ")).into());
    }
    Ok(())
}

/// The slices of `role` the store holds, in the store's order.
pub(crate) fn role_names(counts: &HashMap<(String, String), (u64, u128)>, role: &str) -> Vec<&'static str> {
    SLICES.iter().copied().filter(|n| counts.contains_key(&(role.to_string(), n.to_string()))).collect()
}

/// A slice of `role` opened: its index's pieces and its file.
pub(crate) fn open_slice(store: &Path, role: &str, name: &str, counts: &HashMap<(String, String), (u64, u128)>) -> Result<Slice> {
    let stem = if role == "held" { "HELD" } else { "DOCS" };
    let (count, quota) = counts[&(role.to_string(), name.to_string())];
    Ok(Slice { name: name.to_string(), quota, pieces: pieces_of(&store.join(format!("{stem}_{name}.tsv")), count)?, source: Box::new(SliceFile(std::fs::File::open(store.join(format!("{stem}_{name}.bin")))?)) })
}

/// The sections the held forward reads at, `σ = 2^(−e)` bits.
const HELD_SIGMAS: [u32; 2] = [6, 4];

/// [definition; agent-inferred, November 14] **`found-lane STATE STATE_SHA KEYS KEYS_SHA OUT`**: the learner `STATE` with one more lane on its
/// fine field ([`Learner::laned`]: every read from the lane and every write into it at zero, a tower's level kept and the glue's reads and
/// writes of the lane at zero), its draws read from `KEYS` past the learner's count, written to `OUT`. Before it writes, every line is judged
/// (`FOUND_LANE_LINE`): the learner's head may change only its count of key draws; the fine field's declaration only its width and its lanes;
/// the fine field's material, the glue and the two moment lines keep every standing word at the place the founding's map gives it (a moment
/// line's lane words at zero in the first and at their family's mean in the second); every other line (the level's line, its field's
/// declaration and material, the parts, the pass) is equal. Anything else is refused and nothing is written (November 11: a state tool that
/// left a line behind). Reads no realization: that every face is kept is read on the card by the line's own held read of the founded state.
/// [measurement; November 15, T6 of the theory thread's #841] `read-open-rows UNITS UNITS_SHA STORE STORE_SHA ROLE KEYS KEYS_SHA CODEC CODEC_SHA
/// SECTIONS STATE STATE_SHA`: the sections the line would train next from `STATE` (a lap's mean: its pass line places the cut), each region's
/// forward on the host's threads, and its open rows' shares by where they lie ([`holonics_engine::field::OpenRows`]), summed by slice, head
/// and tick: the near field's share, the far sources' by octave of distance, split by whether the receiver probes the source's class, with
/// each octave's Rényi-2 count and largest share. A reading on the host beside the card's runs: the state is read, never written.
#[allow(clippy::float_arithmetic, reason = "a reading written at the exterior: printed fractions and counts (the precision law governs what the machinery stores and computes, not how a reading is written; October 18)")]
pub fn read_open_rows(args: &[String]) -> Result<()> {
    use holonics_engine::field::{OpenCrowds, OpenRows, OPEN_OCTAVES};
    use rayon::prelude::*;
    // [measurement; theory, November 15 21:16Z] `ticks` and `held` read with OTHER's field where given (the sections stay STATE's pass's).
    let mode = args.get(13).map(String::as_str);
    let fits = match (args.len(), mode) {
        (13, None) | (14, Some("crowds" | "ticks" | "held" | "halves" | "bytick" | "carried")) => true,
        (16, Some("jitter" | "ticks" | "held")) => true,
        _ => false,
    };
    if !fits {
        return Err("read-open-rows UNITS UNITS_SHA STORE STORE_SHA ROLE KEYS KEYS_SHA CODEC CODEC_SHA SECTIONS STATE STATE_SHA [crowds | ticks [OTHER OTHER_SHA] | held [OTHER OTHER_SHA] | jitter OTHER OTHER_SHA]".into());
    }
    let with_crowds = mode == Some("crowds");
    let with_ticks = mode == Some("ticks");
    let with_held = mode == Some("held");
    let with_halves = mode == Some("halves");
    let with_bytick = mode == Some("bytick");
    let with_carried = mode == Some("carried");
    let loaded = if args.len() == 16 { Some(Learner::from_text(std::str::from_utf8(&pinned_read(&args[14], &args[15], STATE_BUDGET)?)?).map_err(|e| e.to_string())?) } else { None };
    let (other, reader) = if mode == Some("jitter") { (loaded, None) } else { (None, loaded) };
    let started = std::time::Instant::now();
    refuse_variables("read-open-rows")?;
    let units = units_of(&args[1], &args[2])?;
    let store = Path::new(&args[3]);
    let counts = store_counts(std::str::from_utf8(&pinned_read(&store.join("STORE.tsv").to_string_lossy(), &args[4], READ_BUDGET as usize)?)?)?;
    let role = args[5].as_str();
    let keys = pinned_read(&args[6], &args[7], READ_BUDGET as usize)?;
    let seed = u64::from_be_bytes(keys.get(keys.len().saturating_sub(8)..).filter(|w| w.len() == 8).ok_or("a key file of fewer than eight bytes")?.try_into()?);
    let codec = Codec::from_text(&String::from_utf8(pinned_read(&args[8], &args[9], READ_BUDGET as usize)?)?, units)?;
    let sections = positive(&args[10])?;
    let learner = Learner::from_text(std::str::from_utf8(&pinned_read(&args[11], &args[12], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
    let pass = learner.pass.clone().ok_or("a state with no pass line: read-open-rows reads a state of the store's line")?;
    if learner.field.declaration.alphabet != codec.alphabet() {
        return Err("a state whose alphabet is not its codec's".into());
    }
    let names: Vec<&str> = SLICES.iter().copied().filter(|n| counts.contains_key(&(role.to_string(), n.to_string()))).collect();
    if pass.role != role || pass.slices.iter().map(|s| s.name.as_str()).ne(names.iter().copied()) {
        return Err("a state whose pass is of another role or slices".into());
    }
    let stem = if role == "held" { "HELD" } else { "DOCS" };
    let mut slices = Vec::with_capacity(names.len());
    for &name in &names {
        let (count, quota) = counts[&(role.to_string(), name.to_string())];
        slices.push(Slice { name: name.to_string(), quota, pieces: pieces_of(&store.join(format!("{stem}_{name}.tsv")), count)?, source: Box::new(SliceFile(std::fs::File::open(store.join(format!("{stem}_{name}.bin")))?)) });
    }
    let d = learner.field.declaration;
    let (heads, ticks) = (d.heads, d.ticks);
    let mut cut = Cut { seed, slices, pass };
    let mut acc: Vec<Vec<OpenRows>> = vec![vec![OpenRows::default(); ticks * heads]; names.len()];
    let mut crowds: Vec<Vec<OpenCrowds>> = vec![vec![OpenCrowds::default(); ticks * heads]; names.len()];
    let mut jitter: Vec<[[u64; 40]; OPEN_OCTAVES]> = vec![[[0u64; 40]; OPEN_OCTAVES]; ticks * heads];
    let mut news: Vec<Vec<holonics_engine::field::TickNews>> = vec![vec![holonics_engine::field::TickNews::default(); ticks]; names.len()];
    let mut held: Vec<holonics_engine::field::HeldRead> = vec![holonics_engine::field::HeldRead::default(); names.len()];
    let mut halves: Vec<[i128; 5]> = vec![[0; 5]; names.len()];
    let mut bytick: Vec<Vec<i128>> = vec![Vec::new(); names.len()];
    let mut carried_acc: Vec<Vec<[i128; 3]>> = vec![Vec::new(); names.len()];
    let mut carried_compared: Vec<u64> = vec![0; names.len()];
    let (mut done, mut regions_read) = (0usize, 0usize);
    while done < sections {
        let mut regions: Vec<(usize, OwnedRegion)> = Vec::new();
        let (mut in_pairs, mut in_sites) = (0u64, 0u64);
        while let Some(drawn) = cut.next() {
            let n = drawn.sites();
            if in_sites > 0 && (in_pairs + n * n > cut.pass.pairs || in_sites + n > cut.pass.sites) {
                break;
            }
            let slice = drawn.slice;
            let Stretch { region, .. } = cut.take(drawn, &codec)?;
            (in_pairs, in_sites) = (in_pairs + n * n, in_sites + n);
            regions.push((slice, region));
        }
        if regions.is_empty() {
            break;
        }
        let owned: Vec<OwnedRegion> = regions.iter().map(|(_, r)| r.clone()).collect();
        let views = views_of(&owned);
        let field = reader.as_ref().map_or(&learner.field, |r| &r.field);
        if with_carried {
            // [measurement; theory, November 15 22:29Z] The held set dropped and carried one tick, at 1/64 and 1/16 bit, by slice.
            let read: Vec<std::result::Result<Vec<[i128; 3]>, String>> = views.par_iter().map(|v| field.held_carried(v, &HELD_SIGMAS).map_err(|e| e.to_string())).collect();
            for ((slice, r), cell) in regions.iter().zip(read) {
                let c = cell?;
                carried_acc[*slice].resize(c.len(), [0; 3]);
                for (acc, row) in carried_acc[*slice].iter_mut().zip(&c) {
                    for i in 0..3 {
                        acc[i] += row[i];
                    }
                }
                carried_compared[*slice] += r.unresolved.iter().filter(|&&u| u).count() as u64;
            }
            regions_read += regions.len();
            done += 1;
            println!("CARRIED_SECTION n={done} regions={} sites={in_sites} ms={}", regions.len(), started.elapsed().as_millis());
            continue;
        }
        if with_bytick {
            // [measurement; theory, November 15 22:04Z] The held set at 1/16 bit a tick at a time, by slice.
            let read: Vec<std::result::Result<Vec<i128>, String>> = views.par_iter().map(|v| field.held_by_tick(v, 4).map_err(|e| e.to_string())).collect();
            for ((slice, _), cell) in regions.iter().zip(read) {
                let c = cell?;
                bytick[*slice].resize(c.len(), 0);
                bytick[*slice].iter_mut().zip(&c).for_each(|(a, b)| *a += b);
            }
            regions_read += regions.len();
            done += 1;
            println!("BYTICK_SECTION n={done} regions={} sites={in_sites} ms={}", regions.len(), started.elapsed().as_millis());
            continue;
        }
        if with_halves {
            // [measurement; theory, November 15 21:45Z] The held set at 1/16 bit and its two complementary halves, by slice.
            let read: Vec<std::result::Result<[i128; 4], String>> = views.par_iter().map(|v| field.held_halves(v, 4).map_err(|e| e.to_string())).collect();
            for ((slice, r), cell) in regions.iter().zip(read) {
                let c = cell?;
                for i in 0..4 {
                    halves[*slice][i] += c[i];
                }
                halves[*slice][4] += r.classes.len() as i128;
            }
            regions_read += regions.len();
            done += 1;
            println!("HALVES_SECTION n={done} regions={} sites={in_sites} ms={}", regions.len(), started.elapsed().as_millis());
            continue;
        }
        if with_held {
            // [measurement; theory, November 15 21:16Z] The forward with its quiet written site-ticks held, at 1/64 and 1/16 bit, by slice.
            let read: Vec<std::result::Result<holonics_engine::field::HeldRead, String>> = views.par_iter().map(|v| field.held_forward(v, &HELD_SIGMAS).map_err(|e| e.to_string())).collect();
            for ((slice, _), cell) in regions.iter().zip(read) {
                held[*slice].add(&cell?);
            }
            regions_read += regions.len();
            done += 1;
            println!("HELD_SECTION n={done} regions={} sites={in_sites} ms={}", regions.len(), started.elapsed().as_millis());
            continue;
        }
        if with_ticks {
            // [measurement; theory, November 15 20:38Z] What each site's tick moves and what reaches it, by slice and tick.
            let read: Vec<std::result::Result<Vec<holonics_engine::field::TickNews>, String>> = views.par_iter().map(|v| field.tick_news(v).map_err(|e| e.to_string())).collect();
            for ((slice, _), cells) in regions.iter().zip(read) {
                for (k, c) in cells?.iter().enumerate() {
                    news[*slice][k].add(c);
                }
            }
            regions_read += regions.len();
            done += 1;
            println!("TICK_NEWS_SECTION n={done} regions={} sites={in_sites} ms={}", regions.len(), started.elapsed().as_millis());
            continue;
        }
        if let Some(other) = other.as_ref() {
            let read: Vec<std::result::Result<Vec<[[u64; 40]; OPEN_OCTAVES]>, String>> = views.par_iter().map(|v| learner.field.far_jitter(&other.field, v).map_err(|e| e.to_string())).collect();
            for cells in read {
                for (a, c) in jitter.iter_mut().zip(cells?) {
                    for o in 0..OPEN_OCTAVES {
                        for b in 0..40 {
                            a[o][b] += c[o][b];
                        }
                    }
                }
            }
            regions_read += regions.len();
            done += 1;
            println!("OPEN_ROWS_SECTION n={done} regions={} sites={in_sites} ms={}", regions.len(), started.elapsed().as_millis());
            continue;
        }
        let read: Vec<std::result::Result<(Vec<OpenRows>, Vec<OpenCrowds>), String>> = views
            .par_iter()
            .map(|v| {
                let rows = learner.field.open_rows(v).map_err(|e| e.to_string())?;
                let cr = if with_crowds { learner.field.open_crowds(v).map_err(|e| e.to_string())? } else { Vec::new() };
                Ok((rows, cr))
            })
            .collect();
        for ((slice, _), cells) in regions.iter().zip(read) {
            let (rows, cr) = cells?;
            for (a, c) in acc[*slice].iter_mut().zip(rows) {
                a.add(&c);
            }
            for (a, c) in crowds[*slice].iter_mut().zip(cr) {
                a.add(&c);
            }
        }
        regions_read += regions.len();
        done += 1;
        println!("OPEN_ROWS_SECTION n={done} regions={} sites={in_sites} ms={}", regions.len(), started.elapsed().as_millis());
    }
    let kind = |h: usize| if !d.carries_moment(h) { "still" } else if d.is_depth(h) { "depth" } else { "paced" };
    if with_carried {
        let nats = std::f64::consts::LN_2 / (1u64 << 20) as f64;
        for (s, name) in names.iter().enumerate() {
            let n = carried_compared[s].max(1) as f64;
            for (i, e) in HELD_SIGMAS.iter().enumerate() {
                let Some(&[whole, dropped, carried]) = carried_acc[s].get(i) else { continue };
                println!("CARRIED slice={name} sigma=2^-{e} compared={} rise_nats_a_compared dropped={:.5} carried={:.5} carried_over_dropped={:.3}", carried_compared[s], (dropped - whole) as f64 * nats / n, (carried - whole) as f64 * nats / n, (carried - whole) as f64 / (dropped - whole).max(1) as f64);
            }
        }
        println!("CARRIED_DONE sections={done} regions={regions_read} ms={}", started.elapsed().as_millis());
        return Ok(());
    }
    if with_bytick {
        for (s, name) in names.iter().enumerate() {
            let c = &bytick[s];
            let Some(&full) = c.first() else { continue };
            let rises: Vec<String> = c[1..].iter().enumerate().map(|(k, &v)| format!("t{k}={:.3}", (v - full) as f64 / (1u64 << 20) as f64)).collect();
            println!("BYTICK slice={name} sigma=2^-4 rise_bits {}", rises.join(" "));
        }
        println!("BYTICK_DONE sections={done} regions={regions_read} ms={}", started.elapsed().as_millis());
        return Ok(());
    }
    if with_halves {
        for (s, name) in names.iter().enumerate() {
            let [full, all, a, b, sites] = halves[s];
            let rise = |v: i128| (v - full) as f64 / (1u64 << 20) as f64;
            let (ra, rb, rf) = (rise(a), rise(b), rise(all));
            println!("HALVES slice={name} sigma=2^-4 sites={sites} rise_bits all={rf:.3} half_a={ra:.3} half_b={rb:.3} half_over_all a={:.3} b={:.3} sum_over_all={:.3}", ra / rf, rb / rf, (ra + rb) / rf);
        }
        println!("HALVES_DONE sections={done} regions={regions_read} ms={}", started.elapsed().as_millis());
        return Ok(());
    }
    if with_held {
        let bits = |v: i128| v as f64 / (1u64 << 20) as f64;
        let abits = |v: i128| v as f64 / (1u64 << 40) as f64;
        for (s, name) in names.iter().enumerate() {
            let c = &held[s];
            let (nc, nw) = (c.compared.max(1) as f64, c.written.max(1) as f64);
            for (i, e) in HELD_SIGMAS.iter().enumerate() {
                let (Some(&o), Some(&ch)) = (c.code_oracle.get(i), c.code_chart.get(i)) else { continue };
                let ticks_text: Vec<String> = (0..c.a_all.len())
                    .map(|k| {
                        let (n, ah, abh, abc) = (c.held[i][k], c.a_held[i][k], c.abs_held[i][k], c.abs_chart[i][k]);
                        format!("t{k}:held={:.3} sum_a/abs={:+.3} held_sum_a/abs={:+.3} held_abs_share={:.4} chart_abs_over_oracle={:.2}", n as f64 / nw, c.a_all[k] as f64 / c.abs_all[k].max(1) as f64, ah as f64 / abh.max(1) as f64, abh as f64 / c.abs_all[k].max(1) as f64, abc as f64 / abh.max(1) as f64)
                    })
                    .collect();
                println!(
                    "HELD slice={name} sigma=2^-{e} compared={} written={} code_bits_a_compared full={:.5} oracle={:+.5} chart={:+.5} rise_bits_a_written oracle={:+.5} chart={:+.5} {}",
                    c.compared, c.written, bits(c.code_full) / nc, bits(o - c.code_full) / nc, bits(ch - c.code_full) / nc, bits(o - c.code_full) / nw, bits(ch - c.code_full) / nw, ticks_text.join(" ")
                );
                let _ = abits;
            }
        }
        println!("HELD_DONE sections={done} regions={regions_read} ms={}", started.elapsed().as_millis());
        return Ok(());
    }
    if with_ticks {
        // `a` on `2^(−40)` bits; a share under `σ = 2^(−e)` bits counts the octaves `b ≤ 40 − e` (`|a| < 2^(40 − e)`).
        for (s, name) in names.iter().enumerate() {
            for k in 0..ticks {
                let c = &news[s][k];
                for (kind, label) in ["written", "open"].iter().enumerate() {
                    let n = c.sites[kind].max(1) as f64;
                    let total = c.cost_abs[kind].max(1) as f64;
                    let under = |e: usize| -> (f64, f64) {
                        let top = 40 - e;
                        (c.cost[kind][..=top].iter().sum::<u64>() as f64 / n, c.cost_mass[kind][..=top].iter().sum::<u128>() as f64 / total)
                    };
                    let shares: Vec<String> = [6usize, 5, 4, 3, 2].iter().map(|&e| { let (a, b) = under(e); format!("s2^-{e}:{a:.3}/{b:.4}") }).collect();
                    let hist = |h: &[u64]| -> String { h.iter().enumerate().filter(|&(_, &v)| v > 0).map(|(b, v)| format!("{b}:{v}")).collect::<Vec<_>>().join(",") };
                    println!("TICK_NEWS slice={name} tick={k} kind={label} sites={} unread_current={:.4} rule_misses={}/{} mean_abs_bits={:.6} under_sigma(sites/mass) {}", c.sites[kind], c.unread[kind] as f64 / n, c.rule_misses[0], c.rule_misses[1], c.cost_abs[kind] as f64 / n / (1u64 << 40) as f64, shares.join(" "));
                    println!("TICK_NEWS_OCTAVES slice={name} tick={k} kind={label} cost {} update(80+) {} covector {}", hist(&c.cost[kind]), hist(&c.update[kind]), hist(&c.covector[kind]));
                }
            }
        }
        println!("TICK_NEWS_DONE sections={done} regions={regions_read} ms={}", started.elapsed().as_millis());
        return Ok(());
    }
    if other.is_some() {
        // The median and quartiles of |Δz| by head, tick and octave, in bits (the bin's upper edge, 2^(b+1) on the face's 2^(−16) grain).
        let quantile = |hist: &[u64; 40], q: f64| -> f64 {
            let total: u64 = hist.iter().sum();
            let mut run = 0u64;
            for (b, &c) in hist.iter().enumerate() {
                run += c;
                if run as f64 >= q * total as f64 {
                    return (1u64 << (b + 1)) as f64 / 65536.0;
                }
            }
            f64::NAN
        };
        for h in 0..heads {
            for k in 0..ticks {
                let cell = &jitter[k * heads + h];
                let mut all = [0u64; 40];
                for o in 0..OPEN_OCTAVES {
                    for b in 0..40 {
                        all[b] += cell[o][b];
                    }
                }
                let by: Vec<String> = (0..OPEN_OCTAVES).filter(|&o| cell[o].iter().sum::<u64>() > 0).map(|o| format!("o{o}:{:.4}/{:.4}/{:.4}", quantile(&cell[o], 0.25), quantile(&cell[o], 0.5), quantile(&cell[o], 0.75))).collect();
                println!("FAR_JITTER head={h} kind={} tick={k} pairs={} q25_bits={:.4} median_bits={:.4} q75_bits={:.4} by_octave(q25/median/q75) {}", kind(h), all.iter().sum::<u64>(), quantile(&all, 0.25), quantile(&all, 0.5), quantile(&all, 0.75), by.join(" "));
            }
        }
        println!("OPEN_ROWS_DONE sections={done} regions={regions_read} ms={}", started.elapsed().as_millis());
        return Ok(());
    }
    let frac = |x: u128, total: u128| if total == 0 { 0.0 } else { x as f64 / total as f64 };
    for (s, name) in names.iter().enumerate() {
        for h in 0..heads {
            for k in 0..ticks {
                let c = &acc[s][k * heads + h];
                let total = c.near + c.crowd + c.far.iter().flatten().sum::<u128>();
                let (probed, other): (u128, u128) = (c.far.iter().map(|f| f[1]).sum(), c.far.iter().map(|f| f[0]).sum());
                println!("OPEN_ROWS slice={name} head={h} kind={} tick={k} rows={} near={:.4} crowd={:.4} far_probed={:.4} far_other={:.4}", kind(h), c.rows, frac(c.near, total), frac(c.crowd, total), frac(probed, total), frac(other, total));
                let octaves: Vec<String> = (0..OPEN_OCTAVES)
                    .filter(|&o| c.counted[o][0] + c.counted[o][1] > 0)
                    .map(|o| {
                        let part = |k: usize| {
                            let n = c.counted[o][k].max(1) as f64;
                            format!("{:.4}/{:.1}/{:.3}", frac(c.far[o][k], total), c.effective[o][k] as f64 / 256.0 / n, c.peak[o][k] as f64 / 65536.0 / n)
                        };
                        format!("o{o}:probed={},other={}", part(1), part(0))
                    })
                    .collect();
                println!("OPEN_ROWS_OCTAVES slice={name} head={h} tick={k} (share/renyi2_count/peak) {}", octaves.join(" "));
                if with_crowds {
                    let c = &crowds[s][k * heads + h];
                    let (pairs, band, lock): (u64, u64, u64) = (c.pairs.iter().sum(), c.band_terms.iter().sum(), c.lock_terms.iter().sum());
                    println!("OPEN_CROWDS slice={name} head={h} kind={} tick={k} rows={} far_pairs={pairs} band_terms={band} band_ratio={:.4} lock_terms={lock} lock_ratio={:.4}", kind(h), c.rows, band as f64 / pairs.max(1) as f64, lock as f64 / pairs.max(1) as f64);
                    let by: Vec<String> = (0..OPEN_OCTAVES)
                        .filter(|&o| c.pairs[o] > 0)
                        .map(|o| format!("o{o}:pairs={},band={:.3},lock={:.3},whole_band={:.3},whole_lock={:.3}", c.pairs[o], c.band_terms[o] as f64 / c.pairs[o] as f64, c.lock_terms[o] as f64 / c.pairs[o] as f64, c.band_whole[o] as f64 / c.crowds[o].max(1) as f64, c.lock_whole[o] as f64 / c.crowds[o].max(1) as f64))
                        .collect();
                    println!("OPEN_CROWDS_OCTAVES slice={name} head={h} tick={k} {}", by.join(" "));
                    let wider: Vec<String> = ["quarter_bit", "one_bit", "four_bits"]
                        .iter()
                        .enumerate()
                        .map(|(t, label)| format!("{label}:band={:.4},lock={:.4}", c.band_at[t].iter().sum::<u64>() as f64 / pairs.max(1) as f64, c.lock_at[t].iter().sum::<u64>() as f64 / pairs.max(1) as f64))
                        .collect();
                    println!("OPEN_CROWDS_WIDER slice={name} head={h} tick={k} {}", wider.join(" "));
                    let cover: Vec<String> = ["sixteenth_bit", "quarter_bit", "one_bit", "four_bits"]
                        .iter()
                        .enumerate()
                        .map(|(t, label)| format!("{label}={:.4}", c.cover[t].iter().sum::<u64>() as f64 / pairs.max(1) as f64))
                        .collect();
                    println!("OPEN_CROWDS_COVER slice={name} head={h} kind={} tick={k} (the floor of any grouping by lock, over the far pairs) {}", kind(h), cover.join(" "));
                    let by_octave: Vec<String> = (0..OPEN_OCTAVES).filter(|&o| c.pairs[o] > 0).map(|o| format!("o{o}:{:.3}/{:.3}/{:.3}/{:.3}", c.cover[0][o] as f64 / c.pairs[o] as f64, c.cover[1][o] as f64 / c.pairs[o] as f64, c.cover[2][o] as f64 / c.pairs[o] as f64, c.cover[3][o] as f64 / c.pairs[o] as f64)).collect();
                    println!("OPEN_CROWDS_COVER_OCTAVES slice={name} head={h} tick={k} {}", by_octave.join(" "));
                }
            }
        }
    }
    println!("OPEN_ROWS_DONE sections={done} regions={regions_read} ms={}", started.elapsed().as_millis());
    Ok(())
}

/// [definition; the lead, November 24] `found-level-lane STATE STATE_SHA MEAN MEAN_SHA KEYS KEYS_SHA OUT`: **the learner `STATE` with the level's own lane**
/// ([`Learner::level_laned`]: one more face lane on the fine field, written by the level's prolongation alone, its other writers and the
/// prolongation's rows of the old lanes at zero, the lane's rows drawn from `KEYS` at the old block's spread), written to `OUT`. Where the
/// state reads a lattice, it is folded back ([`Learner::unlatticed`]), the lane founded, and the lattice founded again from `MEAN` laned
/// alike (the save's mean the lattice's spreads are read from). The written state is read back and checked byte for byte; its level line
/// carries the word `lane`. Reads no realization.
pub fn found_level_lane(args: &[String]) -> Result<()> {
    if args.len() != 8 {
        return Err("found-level-lane STATE STATE_SHA MEAN MEAN_SHA KEYS KEYS_SHA OUT".into());
    }
    let read = |path: &str, sha: &str| -> Result<Learner> {
        let text = pinned_read(path, sha, STATE_BUDGET)?;
        let learner = Learner::from_text(std::str::from_utf8(&text)?).map_err(|e| e.to_string())?;
        if learner.to_text().as_bytes() != text.as_slice() {
            return Err("a state that does not read and write back byte for byte".into());
        }
        Ok(learner)
    };
    let (end, mean) = (read(&args[1], &args[2])?, read(&args[3], &args[4])?);
    let keys = pinned_read(&args[5], &args[6], STATE_BUDGET)?;
    let out = Path::new(&args[7]);
    if out.exists() {
        return Err("a founded state's path that exists".into());
    }
    // A lattice is folded back, the lane founded on the end and on the mean alike, and the lattice founded again from the laned mean.
    let latticed = end.lattice.is_some();
    // [the run-time thread, November 30] The lattice's window keeps its count through the founding and opens again over the laned material.
    let window = end.lattice.as_ref().and_then(|l| l.window.as_ref()).map(|w| w.every);
    let founded = end.unlatticed().map_err(|e| e.to_string())?.level_laned(&keys).map_err(|e| e.to_string())?;
    let founded = if latticed {
        let laned_mean = mean.unlatticed().map_err(|e| e.to_string())?.level_laned(&keys).map_err(|e| e.to_string())?;
        let founded = founded.with_lattice_from(&laned_mean).map_err(|e| e.to_string())?;
        if window.is_some() { founded.with_lattice_window(window).map_err(|e| e.to_string())? } else { founded }
    } else {
        founded
    };
    let written = founded.to_text();
    if Learner::from_text(&written).map_err(|e| e.to_string())?.to_text() != written {
        return Err("a learner that does not read back as itself".into());
    }
    let held = founded.field.level_lane_held().map_err(|e| e.to_string())?.map_or(0, |h| h.len());
    std::fs::write(out, &written)?;
    let d = founded.field.declaration;
    println!("FOUND_LEVEL_LANE width={} lanes={} held={held} drawn={} entries={} lattice={latticed}", d.width, d.lanes, founded.drawn, founded.field.material_len());
    Ok(())
}

/// [definition; the lead, November 24, the record of the evening §3] `found-fade STATE STATE_SHA FROM TO MILLI OUT`: **the state whose
/// turned rings hold their fades** ([`holonics_engine::field::Declaration::fade`], [`holonics_engine::field::Learner::with_fade_between`]),
/// founded at `2^(MILLI/1000)` of the skin's fade on the rings of period `FROM` to `TO` and at the skin's on the others. Every other line of
/// the state is kept, its lattice's spreads and rests among them, so it differs from its source by the fades alone and runs as an arm beside
/// the source's control. At `MILLI = 0` every face is the source's bit for bit. Written and read back.
pub fn found_fade(args: &[String]) -> Result<()> {
    if args.len() != 7 {
        return Err("found-fade STATE STATE_SHA FROM TO MILLI OUT".into());
    }
    let text = pinned_read(&args[1], &args[2], STATE_BUDGET)?;
    let end = Learner::from_text(std::str::from_utf8(&text)?).map_err(|e| e.to_string())?;
    if end.to_text().as_bytes() != text.as_slice() {
        return Err("a state that does not read and write back byte for byte".into());
    }
    let (from, to): (usize, usize) = (args[3].parse()?, args[4].parse()?);
    let ell = i32::try_from(holonics_engine::field::div_nearest(i128::from(args[5].parse::<i64>()?) << holonics_engine::field::MATERIAL_BITS, 1000)).map_err(|_| "a fade past its chart")?;
    let out = Path::new(&args[6]);
    if out.exists() {
        return Err("a founded state's path that exists".into());
    }
    let founded = end.with_fade_between(from, to, ell).map_err(|e| e.to_string())?;
    let written = founded.to_text();
    if Learner::from_text(&written).map_err(|e| e.to_string())?.to_text() != written {
        return Err("a learner that does not read back as itself".into());
    }
    std::fs::write(out, &written)?;
    let f = &founded.field;
    let at = f.layout().fade;
    let fades: Vec<String> = f.rings().iter().enumerate().filter(|(s, _)| f.theta[at + s] != 0).map(|(s, (n, _))| format!("{n}:{}", f.theta[at + s])).collect();
    println!("FOUND_FADE rings={} faded={} [{}] entries={} lattice={}", f.rings().len(), fades.len(), fades.join(" "), f.material_len(), founded.lattice.is_some());
    Ok(())
}

/// [measurement; the lead, November 27, the review's build step 1] `read-epochs UNITS UNITS_SHA CODEC CODEC_SHA ROWS ROWS_SHA STATE STATE_SHA
/// OUT`: **each row's epochs as the level cuts them** (its founded units held), from one pass that keeps no tick
/// (`Constitution::strand_epochs`): `OUT/cut.tsv` a line a row, its index, its places and its known stream's anchors, comma-separated
/// (the form `tools/epoch_cut_ruler.py` reads). On the host's threads; the state is read, never written. The directory is private.
pub fn read_epochs(args: &[String]) -> Result<()> {
    if args.len() != 10 {
        return Err("read-epochs UNITS UNITS_SHA CODEC CODEC_SHA ROWS ROWS_SHA STATE STATE_SHA OUT".into());
    }
    use rayon::prelude::*;
    let started = std::time::Instant::now();
    let units = units_of(&args[1], &args[2])?;
    let codec = Codec::from_text(&String::from_utf8(pinned_read(&args[3], &args[4], READ_BUDGET as usize)?)?, units)?;
    let table = String::from_utf8(pinned_read(&args[5], &args[6], READ_BUDGET as usize)?)?;
    let learner = Learner::from_text(std::str::from_utf8(&pinned_read(&args[7], &args[8], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
    let out = Path::new(&args[9]);
    if out.exists() {
        return Err(format!("{} exists", out.display()).into());
    }
    let unescape = |t: &str| -> std::result::Result<Vec<u8>, String> {
        match t.strip_prefix("hex:") {
            Some(h) if h.len() % 2 == 0 => (0..h.len()).step_by(2).map(|k| u8::from_str_radix(&h[k..k + 2], 16).map_err(|e| e.to_string())).collect(),
            Some(_) => Err("a hex row of an odd count of digits".into()),
            None => Ok(t.replace("\\n", "\n").into_bytes()),
        }
    };
    let mut rows: Vec<Vec<usize>> = Vec::new();
    for line in table.lines() {
        let w: Vec<&str> = line.split('\t').collect();
        let [_, known, next] = w[..] else { return Err("a row that is not its label, its known text and its next symbol".into()) };
        let mut classes = codec.encode(&unescape(known)?)?;
        classes.extend(codec.encode(&unescape(next)?)?.into_iter().take(1));
        rows.push(classes);
    }
    let field = &learner.field;
    let read: Vec<Option<(Vec<usize>, Vec<i64>)>> = rows.par_iter().map(|c| field.strand_epochs(c, true).map_err(|e| e.to_string())).collect::<std::result::Result<_, _>>()?;
    std::fs::create_dir_all(out)?;
    let mut text = String::new();
    for (r, (classes, e)) in rows.iter().zip(&read).enumerate() {
        let Some((anchors, _)) = e else { return Err("epochs read on a state without a level".into()) };
        text.push_str(&format!("{r}\t{}\t{}\n", classes.len(), anchors.iter().map(usize::to_string).collect::<Vec<_>>().join(",")));
    }
    std::fs::write(out.join("cut.tsv"), text)?;
    println!("READ_EPOCHS rows={} units={} ms={}", rows.len(), field.units().map_or(0, |u| u.founded.iter().map(|&c| c as usize).sum()), started.elapsed().as_millis());
    Ok(())
}

/// [definition; the lead, November 27, the review's build step 1] `found-units UNITS UNITS_SHA CODEC CODEC_SHA ROWS ROWS_SHA STATE
/// STATE_SHA CIRCLES LONGEST FADE CHARGE OUT`: **a crossing's founding of the level's units**
/// ([`holonics_engine::field::Constitution::found_units`]). Each row of `ROWS` (`read-far`'s table: a label, its text escaped or `hex:`, its
/// next symbol) is read whole as a passage by two streams through the state (`Constitution::strand_epochs`, on the host's threads), and
/// its places charge the level's rise store with her code at each (its peaks then cut each row again), and its closed epochs under that
/// cut, each with her code over its places, found the level's units in the rows' order: the store founded where the level has none (its rings on the two largest primes under `CIRCLES`, units of 2 to `LONGEST` symbols), every store leaking by `FADE` thousandths
/// first, and a unit founded where its saving passes `CHARGE` (`pool`: `log₂|P| + 1`; `spelled`: `L log₂ A + log₂|P|`, October's). Every
/// other line of the state is kept. Written and read back.
pub fn found_units(args: &[String]) -> Result<()> {
    if args.len() != 14 {
        return Err("found-units UNITS UNITS_SHA CODEC CODEC_SHA ROWS ROWS_SHA STATE STATE_SHA CIRCLES LONGEST FADE CHARGE OUT".into());
    }
    use rayon::prelude::*;
    let started = std::time::Instant::now();
    let units = units_of(&args[1], &args[2])?;
    let codec = Codec::from_text(&String::from_utf8(pinned_read(&args[3], &args[4], READ_BUDGET as usize)?)?, units)?;
    let table = String::from_utf8(pinned_read(&args[5], &args[6], READ_BUDGET as usize)?)?;
    let text = pinned_read(&args[7], &args[8], STATE_BUDGET)?;
    let mut learner = Learner::from_text(std::str::from_utf8(&text)?).map_err(|e| e.to_string())?;
    if learner.field.declaration.alphabet != codec.alphabet() {
        return Err("a state whose alphabet is not its codec's".into());
    }
    let (circles, longest, fade): (usize, usize, i64) = (args[9].parse()?, args[10].parse()?, args[11].parse()?);
    let spelled = match args[12].as_str() {
        "pool" => false,
        "spelled" => true,
        _ => return Err("a founding's charge that is not pool or spelled".into()),
    };
    let out = Path::new(&args[13]);
    if out.exists() {
        return Err("a founded state's path that exists".into());
    }
    let unescape = |t: &str| -> std::result::Result<Vec<u8>, String> {
        match t.strip_prefix("hex:") {
            Some(h) if h.len() % 2 == 0 => (0..h.len()).step_by(2).map(|k| u8::from_str_radix(&h[k..k + 2], 16).map_err(|e| e.to_string())).collect(),
            Some(_) => Err("a hex row of an odd count of digits".into()),
            None => Ok(t.replace("\\n", "\n").into_bytes()),
        }
    };
    let mut rows: Vec<Vec<usize>> = Vec::new();
    for line in table.lines() {
        let w: Vec<&str> = line.split('\t').collect();
        let [_, known, next] = w[..] else { return Err("a row that is not its label, its known text and its next symbol".into()) };
        let mut classes = codec.encode(&unescape(known)?)?;
        classes.extend(codec.encode(&unescape(next)?)?.into_iter().take(1));
        if classes.len() >= 2 {
            rows.push(classes);
        }
    }
    let field = &learner.field;
    let read: Vec<Option<(Vec<usize>, Vec<i64>)>> = rows.par_iter().map(|c| field.strand_epochs(c, true).map_err(|e| e.to_string())).collect::<std::result::Result<_, _>>()?;
    let mut sample: Vec<(Vec<usize>, Vec<usize>, Vec<i64>)> = Vec::new();
    for (classes, r) in rows.into_iter().zip(read) {
        let Some((anchors, codes)) = r else { return Err("founded units on a state without a level".into()) };
        sample.push((classes, anchors, codes));
    }
    let ((founded, held, runs, met), epochs) = learner.field.found_units(&sample, circles, longest, fade, spelled).map_err(|e| e.to_string())?;
    // a receipt of the crossing, never read by the machine: the runs it founded, their octets in hex a line (private, beside the state)
    let receipt: String = runs.iter().map(|r| format!("{}\n", codec.decode(r).iter().map(|b| format!("{b:02x}")).collect::<String>())).collect();
    std::fs::write(format!("{}.founded.tsv", out.display()), receipt)?;
    let store = learner.field.units().ok_or("a founding that left no store")?;
    // beside it, the units the crossing met already held, a line each in the same form
    let kept: String = met.iter().map(|r| format!("{}\n", codec.decode(r).iter().map(|b| format!("{b:02x}")).collect::<String>())).collect();
    std::fs::write(format!("{}.held.tsv", out.display()), kept)?;
    let written = learner.to_text();
    if Learner::from_text(&written).map_err(|e| e.to_string())?.to_text() != written {
        return Err("a learner that does not read back as itself".into());
    }
    std::fs::write(out, &written)?;
    println!("FOUND_UNITS rows={} epochs={epochs} founded={founded} held={held} units_met={} by_length={} rise_periods={},{} charge={} ms={}", sample.len(), met.len(), store.founded.iter().map(u32::to_string).collect::<Vec<_>>().join(","), store.periods[0], store.periods[1], args[12], started.elapsed().as_millis());
    Ok(())
}

/// [definition; the lead, November 27, the formal thread's slow store of 08:51 UTC] `found-bank STATE STATE_SHA PERIODS MILLI OUT`: **the state
/// whose level holds a slow store** ([`holonics_engine::field::Learner::with_bank`]): the bank's rings on the periods `PERIODS` (comma-joined,
/// in sections of news on the level's clock), each ring's fade at `2^(MILLI/1000)` e-folds a radian (one e-fold a turn is `MILLI = −2651`),
/// its block `B_bank` at zero, so every face is the source's bit for bit and the state differs from its source by the bank alone. Written and
/// read back.
pub fn found_bank(args: &[String]) -> Result<()> {
    if args.len() != 6 && !(args.len() == 7 && args[6] == "face") {
        return Err("found-bank STATE STATE_SHA PERIODS MILLI OUT [face]".into());
    }
    let text = pinned_read(&args[1], &args[2], STATE_BUDGET)?;
    let end = Learner::from_text(std::str::from_utf8(&text)?).map_err(|e| e.to_string())?;
    if end.to_text().as_bytes() != text.as_slice() {
        return Err("a state that does not read and write back byte for byte".into());
    }
    let periods: Vec<u32> = args[3].split(',').map(str::parse).collect::<std::result::Result<_, _>>()?;
    let ell = i32::try_from(holonics_engine::field::div_nearest(i128::from(args[4].parse::<i64>()?) << holonics_engine::field::MATERIAL_BITS, 1000)).map_err(|_| "a fade past its chart")?;
    let out = Path::new(&args[5]);
    if out.exists() {
        return Err("a founded state's path that exists".into());
    }
    // [the lead, November 29] With the last word `face`, the face reads the bank too (`Learner::with_face_bank`, `B_face` at zero).
    let mut founded = end.with_bank(&periods, ell).map_err(|e| e.to_string())?;
    if args.get(6).map(String::as_str) == Some("face") {
        founded = founded.with_face_bank().map_err(|e| e.to_string())?;
    }
    let written = founded.to_text();
    if Learner::from_text(&written).map_err(|e| e.to_string())?.to_text() != written {
        return Err("a learner that does not read back as itself".into());
    }
    std::fs::write(out, &written)?;
    println!("FOUND_BANK periods={} fade={ell} entries={} lattice={}", args[3], founded.field.material_len(), founded.lattice.is_some());
    Ok(())
}

/// [definition; step (b) of the formal thread's order of November 28 20:44 UTC] `found-rowless STATE STATE_SHA OUT`: **the state whose
/// level adds nothing into her states** ([`holonics_engine::field::Scale::rowless`]): the word `rowless` on the level's line and nothing
/// else, every entry the source's (the prolongation's blocks stand, read by nothing). Written and read back.
pub fn found_rowless(args: &[String]) -> Result<()> {
    if args.len() != 4 {
        return Err("found-rowless STATE STATE_SHA OUT".into());
    }
    let text = pinned_read(&args[1], &args[2], STATE_BUDGET)?;
    let mut end = Learner::from_text(std::str::from_utf8(&text)?).map_err(|e| e.to_string())?;
    if end.to_text().as_bytes() != text.as_slice() {
        return Err("a state that does not read and write back byte for byte".into());
    }
    let out = Path::new(&args[3]);
    if out.exists() {
        return Err("a founded state's path that exists".into());
    }
    let s = end.field.scale.as_deref_mut().ok_or("a state with no level")?;
    if s.rowless {
        return Err("a level whose row is out already".into());
    }
    s.rowless = true;
    let written = end.to_text();
    if Learner::from_text(&written).map_err(|e| e.to_string())?.to_text() != written {
        return Err("a learner that does not read back as itself".into());
    }
    std::fs::write(out, &written)?;
    println!("FOUND_ROWLESS entries={} lattice={}", end.field.material_len(), end.lattice.is_some());
    Ok(())
}

/// [definition; step (a) of the formal thread's order of November 28 20:44 UTC] `found-through STATE STATE_SHA OUT`: **the state whose
/// face's covector reaches the level's own loci** ([`holonics_engine::field::Scale::face_through`]): the word `through` on the level's line
/// and nothing else, so every face and every entry is the source's and only the return changes. Written and read back.
pub fn found_through(args: &[String]) -> Result<()> {
    if args.len() != 4 {
        return Err("found-through STATE STATE_SHA OUT".into());
    }
    let text = pinned_read(&args[1], &args[2], STATE_BUDGET)?;
    let mut end = Learner::from_text(std::str::from_utf8(&text)?).map_err(|e| e.to_string())?;
    if end.to_text().as_bytes() != text.as_slice() {
        return Err("a state that does not read and write back byte for byte".into());
    }
    let out = Path::new(&args[3]);
    if out.exists() {
        return Err("a founded state's path that exists".into());
    }
    let s = end.field.scale.as_deref_mut().ok_or("a state with no level")?;
    if s.face.is_none() || s.face_through {
        return Err("a level with no face, or one whose face's covector reaches its loci already".into());
    }
    s.face_through = true;
    let written = end.to_text();
    if Learner::from_text(&written).map_err(|e| e.to_string())?.to_text() != written {
        return Err("a learner that does not read back as itself".into());
    }
    std::fs::write(out, &written)?;
    println!("FOUND_THROUGH entries={} lattice={}", end.field.material_len(), end.lattice.is_some());
    Ok(())
}

/// [measurement; the lead, November 29] `read-budget STATE STATE_SHA`: **what the chain's budget does to each map's step**, from the
/// state's moments alone (`holonics_engine::field::budget_reading`): a line a material map, its entries, its columns, the step's expected
/// first-order gain under the entry's own divisor and under its chain's (their ratio), the share of entries the chain's divisor enlarges
/// and the mean `log₂ (own / pooled)`, and the whole material's. A reading.
pub fn read_budget(args: &[String]) -> Result<()> {
    if args.len() != 3 {
        return Err("read-budget STATE STATE_SHA".into());
    }
    let learner = Learner::from_text(std::str::from_utf8(&pinned_read(&args[1], &args[2], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
    let rows = holonics_engine::field::budget_reading(&learner);
    let (mut a, mut b, mut n, mut e) = (0i128, 0i128, 0usize, 0usize);
    let (mut pa, mut pe) = (0i128, 0usize);
    for &(start, len, cols, fa, fb, enlarged, octaves, fp, present_enlarged) in &rows {
        println!("READ_BUDGET start={start} entries={len} cols={cols} gain_own={fa} gain_pooled={fb} ratio_milli={} enlarged_milli={} mean_octaves_milli={} present_ratio_milli={} present_enlarged_milli={}", if fa > 0 { fb * 1000 / fa } else { 0 }, enlarged * 1000 / len.max(1), octaves * 1000 / ((len.max(1) as i128) << holonics_engine::field::FACE_BITS), if fa > 0 { fp * 1000 / fa } else { 0 }, present_enlarged * 1000 / len.max(1));
        (a, b, n, e, pa, pe) = (a + fa, b + fb, n + len, e + enlarged, pa + fp, pe + present_enlarged);
    }
    println!("READ_BUDGET_ALL maps={} entries={n} ratio_milli={} enlarged_milli={} present_ratio_milli={} present_enlarged_milli={}", rows.len(), if a > 0 { b * 1000 / a } else { 0 }, e * 1000 / n.max(1), if a > 0 { pa * 1000 / a } else { 0 }, pe * 1000 / n.max(1));
    // [the run-time thread's test of November 29 22:24 UTC] gain and travel under the own divisor and the signed budget
    let (mut go, mut to, mut gs, mut ts, mut cr, mut nn) = (0i128, 0i128, 0i128, 0i128, 0usize, 0usize);
    for &(start, len, cols, g_own, t_own, g_signed, t_signed, crossings) in &holonics_engine::field::signed_budget_reading(&learner) {
        let milli = |a: i128, b: i128| if b > 0 { a * 1000 / b } else { 0 };
        println!("READ_SIGNED start={start} entries={len} cols={cols} gain_milli={} travel_milli={} crossings_milli={}", milli(g_signed, g_own), milli(t_signed, t_own), crossings * 1000 / len.max(1));
        (go, to, gs, ts, cr, nn) = (go + g_own, to + t_own, gs + g_signed, ts + t_signed, cr + crossings, nn + len);
    }
    let milli = |a: i128, b: i128| if b > 0 { a * 1000 / b } else { 0 };
    println!("READ_SIGNED_ALL entries={nn} gain_milli={} travel_milli={} crossings_milli={}", milli(gs, go), milli(ts, to), cr * 1000 / nn.max(1));
    Ok(())
}

/// [definition; the formal thread's law of November 29 19:25 UTC, Brandon's limb lens of 19:03 UTC] `set-budget STATE STATE_SHA OUT`: **the
/// learner whose step's budget is its chain's** ([`holonics_engine::field::Learner::budget`]): every other line of the state kept, the
/// `budget` line added after the leak's. Written and read back. Refused on a learner that holds it already.
pub fn set_budget(args: &[String]) -> Result<()> {
    // [the lead, November 29 21:50 and 22:30 UTC] With the last word `present` the map's budget goes by its chains' present activity, with
    // `signed` by the sign of its second moment's remainder ([`holonics_engine::field::BudgetLaw`]).
    let law = match args.last().map(String::as_str) {
        Some("present") => holonics_engine::field::BudgetLaw::Present,
        Some("signed") => holonics_engine::field::BudgetLaw::Signed,
        _ => holonics_engine::field::BudgetLaw::Moments,
    };
    let args = if law != holonics_engine::field::BudgetLaw::Moments { &args[..args.len() - 1] } else { args };
    if args.len() != 4 {
        return Err("set-budget STATE STATE_SHA OUT [present]".into());
    }
    let text = pinned_read(&args[1], &args[2], STATE_BUDGET)?;
    let mut learner = Learner::from_text(std::str::from_utf8(&text)?).map_err(|e| e.to_string())?;
    if learner.to_text().as_bytes() != text.as_slice() {
        return Err("a state that does not read and write back byte for byte".into());
    }
    let out = Path::new(&args[3]);
    if out.exists() {
        return Err(format!("{} exists", out.display()).into());
    }
    if learner.budget.is_some() {
        return Err("a learner whose step's budget is its chain's already".into());
    }
    learner.budget = Some(law);
    let written = learner.to_text();
    if Learner::from_text(&written).map_err(|e| e.to_string())?.to_text() != written {
        return Err("a learner that does not read back as itself".into());
    }
    let before: Vec<&str> = std::str::from_utf8(&text)?.lines().collect();
    let after: Vec<&str> = written.lines().collect();
    if after.len() != before.len() + 1 || after.iter().filter(|l| l.starts_with("budget")).count() != 1 {
        return Err("a written budget that changes a line other than its own".into());
    }
    std::fs::write(out, &written)?;
    println!("SET_BUDGET lines={}", after.len());
    Ok(())
}

/// [definition; the lead, November 29, Brandon's direction of 19:15 UTC] `set-sentences STATE STATE_SHA OUT`: **the state whose terrain
/// meets the sentence world too** ([`holonics_engine::field::PassTerrain::sentences`]): its pass's terrain line with the word `sentences`,
/// every other line kept byte for byte. Refused on a state whose pass has no terrain or meets it already.
pub fn set_sentences(args: &[String]) -> Result<()> {
    // [the lead, November 30] With the word `plain` the sentence world is written as plain sentences, every place compared
    // (`PassTerrain::plain`); on a terrain that meets the world already, `plain` changes its frame alone.
    let plain = args.get(4).map(String::as_str) == Some("plain");
    // [the lead, November 30] With the word `off` the terrain stops meeting the sentence world (an arm that reads what the world's
    // presence costs the arithmetic writes, beside a control that keeps it).
    let off = args.get(4).map(String::as_str) == Some("off");
    // [the run-time thread, November 30 02:36 UTC] With the word `worlds` a terrain that meets the sentence world takes one tension a world
    // (`PassTerrain::worlds`), the sentence world's opened at the terrain's present tension and its count at zero.
    let worlds = args.get(4).map(String::as_str) == Some("worlds");
    if args.len() != 4 && !(args.len() == 5 && (plain || off || worlds)) {
        return Err("set-sentences STATE STATE_SHA OUT [plain|off|worlds]".into());
    }
    let text = String::from_utf8(pinned_read(&args[1], &args[2], STATE_BUDGET)?)?;
    let out = Path::new(&args[3]);
    if out.exists() {
        return Err(format!("{} exists", out.display()).into());
    }
    let learner = Learner::from_text(&text).map_err(|e| e.to_string())?;
    let mut pass = learner.pass.clone().ok_or("a state with no pass line")?;
    let mut terrain = pass.terrain.clone().ok_or("a state whose pass has no terrain")?;
    if (off || worlds) && !terrain.sentences {
        return Err("a terrain that does not meet the sentence world".into());
    }
    if worlds {
        if terrain.worlds.is_some() {
            return Err("a terrain that holds one tension a world already".into());
        }
        let old = terrain.to_line();
        terrain.worlds = Some((terrain.tension_world, 0));
        let new = terrain.to_line();
        pass.terrain = Some(terrain);
        let mut next = learner.clone();
        next.pass = Some(pass);
        let written = next.to_text();
        let expected: Vec<String> = text.lines().map(|l| if l == old { new.clone() } else { l.to_string() }).collect();
        if written.lines().collect::<Vec<_>>() != expected.iter().map(String::as_str).collect::<Vec<_>>() {
            return Err("a written terrain that changes a line other than its own".into());
        }
        std::fs::write(out, &written)?;
        println!("SET_SENTENCES {new}");
        return Ok(());
    }
    if !off && terrain.sentences && (terrain.plain || !plain) {
        return Err("a terrain that meets the sentence world already in that frame".into());
    }
    let old = terrain.to_line();
    terrain.sentences = !off;
    terrain.plain = plain;
    let new = terrain.to_line();
    pass.terrain = Some(terrain);
    let mut next = learner.clone();
    next.pass = Some(pass);
    let written = next.to_text();
    let expected: Vec<String> = text.lines().map(|l| if l == old { new.clone() } else { l.to_string() }).collect();
    if written.lines().collect::<Vec<_>>() != expected.iter().map(String::as_str).collect::<Vec<_>>() {
        return Err("a written terrain that changes a line other than its own".into());
    }
    std::fs::write(out, &written)?;
    println!("SET_SENTENCES {new}");
    Ok(())
}

/// [definition; the run-time thread, November 30 05:07 UTC] `set-terrain-count STATE STATE_SHA RECORDS OUT [drawn] [cross [shown] [mixed [unmarked]] [lengths] [unfolded|worked [rules]|[rules] [tables]] [binary]] [wide] [products] [code]`: **the state
/// whose terrain's regions hold `RECORDS` records, or a count drawn under `RECORDS`** ([`holonics_engine::field::PassTerrain::drawn`]): its
/// pass's terrain line with that count and, with the word `drawn`, the word last (without it the count is fixed and the word leaves);
/// with the word `cross` (the lead, November 30), the cross world's records in place of the arithmetic world's
/// ([`holonics_engine::field::PassTerrain::cross`]), and without it the arithmetic world's; with `cross shown`, the cross world with its
/// held pair written ([`holonics_engine::field::PassTerrain::shown`]); with `wide`, the wide products' world
/// ([`holonics_engine::field::PassTerrain::wide`]); with `products`, products in every arithmetic region
/// ([`holonics_engine::field::PassTerrain::products`]); with `cross … mixed`, the cross world with mixed lines
/// ([`holonics_engine::field::PassTerrain::mixed`]); with `cross … lengths`, moves at every length
/// ([`holonics_engine::field::PassTerrain::lengths`]); with `cross … unfolded`, products as the chains of their states
/// ([`holonics_engine::field::PassTerrain::unfolded`]); with `cross … worked`, products as their worked chains
/// ([`holonics_engine::field::PassTerrain::worked`]); with `cross … rules`, a product's record as the rules world's, beside `worked`
/// at the even keys alone ([`holonics_engine::field::PassTerrain::rules`]); with `cross … tables`, a product's record as the table world's, beside `rules`
/// at the odd keys alone ([`holonics_engine::field::PassTerrain::tables`]); with `cross … binary`, a quarter of the sums, differences and
/// products as the binary world's records, at one key in four ([`holonics_engine::field::PassTerrain::binary`]); with `code`, the code world's kinds beside the arithmetic
/// ([`holonics_engine::field::PassTerrain::code`]; a terrain that holds it and its kinds keeps it);
/// the terrain's records met and its tensions stand, and every other line is kept byte for byte. Refused on a state whose pass has no
/// terrain, where the line would not change, and where a drawn count's bound is not a power of two, two or more.
pub fn set_terrain_count(args: &[String]) -> Result<()> {
    // [the lead, November 30] The words after OUT, each the terrain's as given: `drawn` (`PassTerrain::drawn`) and `cross`
    // (`PassTerrain::cross`, the cross world's records in place of the arithmetic world's).
    let words: Vec<&str> = args.get(5..).unwrap_or(&[]).iter().map(String::as_str).collect();
    let (drawn, cross, wide, shown, products, mixed, unmarked, code) = (words.contains(&"drawn"), words.contains(&"cross"), words.contains(&"wide"), words.contains(&"shown"), words.contains(&"products"), words.contains(&"mixed"), words.contains(&"unmarked"), words.contains(&"code"));
    let (lengths, unfolded, worked, rules, tables, binary) = (words.contains(&"lengths"), words.contains(&"unfolded"), words.contains(&"worked"), words.contains(&"rules"), words.contains(&"tables"), words.contains(&"binary"));
    if args.len() < 5 || words.iter().any(|w| !matches!(*w, "drawn" | "cross" | "wide" | "shown" | "products" | "mixed" | "unmarked" | "lengths" | "unfolded" | "worked" | "rules" | "tables" | "binary" | "code")) || words.len() != usize::from(drawn) + usize::from(cross) + usize::from(wide) + usize::from(shown) + usize::from(products) + usize::from(mixed) + usize::from(unmarked) + usize::from(lengths) + usize::from(unfolded) + usize::from(worked) + usize::from(rules) + usize::from(tables) + usize::from(binary) + usize::from(code) {
        return Err("set-terrain-count STATE STATE_SHA RECORDS OUT [drawn] [cross [shown] [mixed [unmarked]] [lengths] [unfolded|worked [rules]|[rules] [tables]] [binary]] [wide] [products] [code]".into());
    }
    let text = String::from_utf8(pinned_read(&args[1], &args[2], STATE_BUDGET)?)?;
    let out = Path::new(&args[4]);
    if out.exists() {
        return Err(format!("{} exists", out.display()).into());
    }
    let learner = Learner::from_text(&text).map_err(|e| e.to_string())?;
    let mut pass = learner.pass.clone().ok_or("a state with no pass line")?;
    let mut terrain = pass.terrain.clone().ok_or("a state whose pass has no terrain")?;
    let old = terrain.to_line();
    terrain.records = positive(&args[3])? as u64;
    terrain.drawn = drawn;
    terrain.cross = cross;
    terrain.wide = wide;
    terrain.shown = shown;
    terrain.products = products;
    terrain.mixed = mixed;
    terrain.unmarked = unmarked;
    terrain.lengths = lengths;
    terrain.unfolded = unfolded;
    terrain.worked = worked;
    terrain.rules = rules;
    terrain.tables = tables;
    terrain.binary = binary;
    if code && !terrain.code && terrain.kinds.is_some() {
        return Err("the code world on a terrain whose kinds hold their tensions already: found its kinds after the word (set-terrain-kinds)".into());
    }
    terrain.code = code;
    let new = terrain.to_line();
    if new == old {
        return Err("a terrain that holds that count and those words already".into());
    }
    // the line is read back by the terrain's own law, which refuses a drawn count's bound that is no power of two
    let terrain = holonics_engine::field::PassTerrain::from_line(&new).map_err(|e| e.to_string())?;
    pass.terrain = Some(terrain);
    let mut next = learner.clone();
    next.pass = Some(pass);
    let written = next.to_text();
    let expected: Vec<String> = text.lines().map(|l| if l == old { new.clone() } else { l.to_string() }).collect();
    if written.lines().collect::<Vec<_>>() != expected.iter().map(String::as_str).collect::<Vec<_>>() {
        return Err("a written terrain that changes a line other than its own".into());
    }
    let back = Learner::from_text(&written).map_err(|e| e.to_string())?;
    if back.field != learner.field || back.pass != next.pass {
        return Err("a written terrain whose state does not read back as the source's field and pass".into());
    }
    std::fs::write(out, &written)?;
    println!("SET_TERRAIN_COUNT {new}");
    Ok(())
}

/// [definition; the run-time thread, November 30 05:27 UTC] `set-terrain-kinds STATE STATE_SHA OUT [answers]`: **the state whose terrain
/// holds one tension a kind** ([`holonics_engine::field::PassTerrain::kinds`]): each kind founded at its world's tension as it stands
/// (the terrain's one tension where it holds no tension a world), its store on no place and no site owed, so the first section meets
/// the kinds alike; with the word `answers` the tensions are read at the comparison's own face over the places the worlds' laws fix
/// ([`holonics_engine::field::PassTerrain::answers`]). The terrain's counts and every other line are kept byte for byte. Refused on a
/// state whose pass has no terrain and on one whose terrain holds its kinds already.
pub fn set_terrain_kinds(args: &[String]) -> Result<()> {
    let answers = args.get(4).map(String::as_str) == Some("answers");
    if args.len() != 4 && !(args.len() == 5 && answers) {
        return Err("set-terrain-kinds STATE STATE_SHA OUT [answers]".into());
    }
    let text = String::from_utf8(pinned_read(&args[1], &args[2], STATE_BUDGET)?)?;
    let out = Path::new(&args[3]);
    if out.exists() {
        return Err(format!("{} exists", out.display()).into());
    }
    let learner = Learner::from_text(&text).map_err(|e| e.to_string())?;
    let mut pass = learner.pass.clone().ok_or("a state with no pass line")?;
    let mut terrain = pass.terrain.clone().ok_or("a state whose pass has no terrain")?;
    if terrain.kinds.is_some() {
        return Err("a terrain that holds one tension a kind already".into());
    }
    let old = terrain.to_line();
    let mut tensions = vec![terrain.tension_world; crate::world::KINDS.len()];
    if terrain.sentences {
        tensions.extend(std::iter::repeat_n(terrain.worlds.map_or(terrain.tension_world, |w| w.0), crate::sentences::KINDS.len()));
    }
    // [the lead, November 30] the code world's kinds, each founded at the world's tension (`PassTerrain::code`)
    if terrain.code {
        tensions.extend(std::iter::repeat_n(terrain.tension_world, crate::code::KINDS.len()));
    }
    terrain.kinds = Some(holonics_engine::field::TerrainKinds::founded(&tensions));
    terrain.answers = answers;
    let new = terrain.to_line();
    // the line is read back by the terrain's own law
    pass.terrain = Some(holonics_engine::field::PassTerrain::from_line(&new).map_err(|e| e.to_string())?);
    let mut next = learner.clone();
    next.pass = Some(pass);
    let written = next.to_text();
    let expected: Vec<String> = text.lines().map(|l| if l == old { new.clone() } else { l.to_string() }).collect();
    if written.lines().collect::<Vec<_>>() != expected.iter().map(String::as_str).collect::<Vec<_>>() {
        return Err("a written terrain that changes a line other than its own".into());
    }
    let back = Learner::from_text(&written).map_err(|e| e.to_string())?;
    if back.field != learner.field || back.pass != next.pass {
        return Err("a written terrain whose state does not read back as the source's field and pass".into());
    }
    std::fs::write(out, &written)?;
    println!("SET_TERRAIN_KINDS {new}");
    Ok(())
}

/// [measurement; the lead, November 29] `write-sentence-panel OUT`: **the sentence world's held panel**, as `terrain_panel.py` writes the
/// arithmetic world's: for each of its kinds, 16 held records ([`crate::sentences::held_record`]), each after three unheld records of its
/// kind, a row `terrain:KIND:hN`, the known text (`\n` for a line feed) ending in the held expression and ` = `, and its answer. A
/// ruler's input; the records are generated, so nothing in it derives from private text.
pub fn write_sentence_panel(args: &[String]) -> Result<()> {
    // [the lead, November 29] An optional count of rows a kind (16 by default, the panel her writes are scored on); a larger count is a
    // ruler's rows, its first 16 a kind the panel's own.
    // [the lead, November 30] With the word `plain` last, the records are plain sentences (`PassTerrain::plain`): the context records
    // whole with their full stops, the held one's expression and a space, its answer and full stop the row's next.
    let plain = args.last().map(String::as_str) == Some("plain");
    let args = if plain { &args[..args.len() - 1] } else { args };
    if args.len() != 2 && args.len() != 3 {
        return Err("write-sentence-panel OUT [ROWS_A_KIND] [plain]".into());
    }
    let out = Path::new(&args[1]);
    if out.exists() {
        return Err(format!("{} exists", out.display()).into());
    }
    let count: u64 = args.get(2).map_or(Ok(16), |a| a.parse())?;
    let mut text = String::new();
    for (k, name) in crate::sentences::KINDS.iter().enumerate() {
        for n in 0..count {
            let mut known = String::new();
            for c in 0..3u64 {
                let (e, a) = crate::sentences::record(k, crate::world::mix(n * 3 + c) ^ 0x7061_6e65_6c);
                let cap = |b: &[u8]| -> String {
                    let mut v = b.to_vec();
                    if let Some(c) = v.first_mut() {
                        c.make_ascii_uppercase();
                    }
                    String::from_utf8_lossy(&v).into_owned()
                };
                if plain {
                    known.push_str(&format!("{} {}.\\n", cap(&e), String::from_utf8_lossy(&a)));
                } else {
                    known.push_str(&format!("{} = {}\\n", String::from_utf8_lossy(&e), String::from_utf8_lossy(&a)));
                }
            }
            let (e, a) = crate::sentences::held_record(k, crate::world::mix(n) ^ 0x6865_6c64);
            if plain {
                let mut held = e.clone();
                if let Some(c) = held.first_mut() {
                    c.make_ascii_uppercase();
                }
                text.push_str(&format!("terrain:{name}:h{n}\t{known}{} \t{}.\n", String::from_utf8_lossy(&held), String::from_utf8_lossy(&a)));
            } else {
                text.push_str(&format!("terrain:{name}:h{n}\t{known}{} = \t{}\n", String::from_utf8_lossy(&e), String::from_utf8_lossy(&a)));
            }
        }
    }
    std::fs::write(out, &text)?;
    println!("SENTENCE_PANEL rows={}", text.lines().count());
    Ok(())
}

/// [measurement; the lead, December 2] `write-cross-rows OUT COUNT KEY [lengths|worked|code|tables|shown|rules]`: **the cross world's own records as a panel's rows**, `COUNT`
/// of each kind drawn as a section's mixed lines draw them (`athena::world::cross_record_mixed`, from the key `KEY` on; with `lengths`, its
/// moves at every length, `athena::world::cross_record_lengths`, the formal thread's G62), a row a line
/// `train:KIND:N<TAB>EXPRESSION = <TAB>ANSWER`: the rows a line trains on (no held record among them), for a founding read made on the line's
/// own material rather than on a held panel (the switch's founding, `tools/switch_ruler.py found=`). A ruler's rows.
pub fn write_cross_rows(args: &[String]) -> Result<()> {
    use crate::world::{cross_record_lengths, cross_record_mixed, worked, KINDS};
    let lengths = args.len() == 5 && args[4] == "lengths";
    // [the lead, December 2, the formal thread's E1] with `worked`, a product's answer is its worked chain (the terrain's word `worked`)
    let worked_rows = args.len() == 5 && args[4] == "worked";
    // [the lead, December 3, the lead thread's mix read] with `code` the code world's records (each of its kinds), with `tables` the table
    // world's (`athena::world::table_record`), each laid as a section lays it: the expression, ` = ` (a line feed for code), the answer
    let (code_rows, table_rows) = (args.len() == 5 && args[4] == "code", args.len() == 5 && args[4] == "tables");
    // [the Opus lead's ask of December 4, 03:12 UTC (R1e)] with `shown` each kind's records as a section of `cross shown mixed` lays them
    // (`athena::world::cross_record_mixed` with its held pair shown); with `rules` the rules world's records (`athena::world::rules_record`:
    // the table and the product as its expression, the worked chain as its answer)
    let (shown_rows, rules_rows) = (args.len() == 5 && args[4] == "shown", args.len() == 5 && args[4] == "rules");
    if args.len() != 4 && !lengths && !worked_rows && !code_rows && !table_rows && !shown_rows && !rules_rows {
        return Err("write-cross-rows OUT COUNT KEY [lengths|worked|code|tables|shown|rules]".into());
    }
    let out = Path::new(&args[1]);
    if out.exists() {
        return Err(format!("{} exists", out.display()).into());
    }
    let count: u64 = args[2].parse()?;
    let key: u64 = args[3].parse()?;
    let mut text = String::new();
    let esc = |b: &[u8]| String::from_utf8_lossy(b).replace('\n', "\\n");
    if rules_rows {
        for n in 0..count {
            let (e, a, _) = crate::world::rules_record(key + n, false);
            text.push_str(&format!("train:rules:{n}\t{} = \t{}\n", esc(&e), esc(&a)));
        }
        write_new(out, text.as_bytes())?;
        println!("CROSS_ROWS rows={count}");
        return Ok(());
    }
    if code_rows || table_rows {
        let mut rows = 0u64;
        if code_rows {
            for (kind, name) in crate::code::KINDS.iter().enumerate() {
                for n in 0..count {
                    let (e, a) = crate::code::record(kind, key + n);
                    text.push_str(&format!("train:code-{name}:{n}\t{}\\n\t{}\n", esc(&e), esc(&a)));
                    rows += 1;
                }
            }
        } else {
            for n in 0..count {
                let (e, a) = crate::world::table_record(key + n, false);
                text.push_str(&format!("train:table:{n}\t{} = \t{}\n", esc(&e), esc(&a)));
                rows += 1;
            }
        }
        write_new(out, text.as_bytes())?;
        println!("CROSS_ROWS rows={rows}");
        return Ok(());
    }
    for (kind, name) in KINDS.iter().enumerate() {
        for n in 0..count {
            let (e, a) = if lengths { cross_record_lengths(kind, key + n, false, true, true) } else { cross_record_mixed(kind, key + n, shown_rows) };
            let a = if worked_rows { worked(&e).unwrap_or(a) } else { a };
            text.push_str(&format!("train:{name}:{n}\t{} = \t{}\n", String::from_utf8_lossy(&e), String::from_utf8_lossy(&a).replace('\n', "\\n")));
        }
    }
    write_new(out, text.as_bytes())?;
    println!("CROSS_ROWS kinds={} rows={}", KINDS.len(), KINDS.len() as u64 * count);
    Ok(())
}

/// [measurement; the lead, December 2, Brandon's lens of 18:12 UTC and the formal thread's U1] `write-unfold-panel OUT LINES`: **the
/// unfolded products' held panels**: `OUT`, a row a held product `unfold:product-wW:hN<TAB>A * m = <TAB>CHAIN` (the chain the unfolded
/// world writes after `= `, `athena::world::unfolded`, its line ends written `\n`), 32 rows a width of the first operand from one to
/// seven: widths 1, 2, 3 and 5 held by their key (`athena::world::cross_record_held`), width 4 by its width (the world never trains it),
/// widths 6 and 7 past every width the world draws; and `LINES`, a row a line of those chains, `unfold:product-wW:hN:lK<TAB>A * m = …
/// LINE_K\n<TAB>LINE_K+1`: the question and the chain through its `K`th line as the prompt and its next line (or the answer) as the
/// reference, so a write of one line reads whether her lines follow the world's line by line. A ruler's rows: no section writes one.
pub fn write_unfold_panel(args: &[String]) -> Result<()> {
    use crate::world::{cross_record_held, unfolded};
    if args.len() != 3 {
        return Err("write-unfold-panel OUT LINES".into());
    }
    let (out, lines_out) = (Path::new(&args[1]), Path::new(&args[2]));
    if out.exists() || lines_out.exists() {
        return Err("an output that exists".into());
    }
    let (mut text, mut lines_text) = (String::new(), String::new());
    let esc = |b: &[u8]| String::from_utf8_lossy(b).replace('\n', "\\n");
    for width in 1..=7usize {
        for n in 0..32u64 {
            let why = if width == 4 { "width" } else { "key" };
            let (e, _) = cross_record_held(2, Some(width), why, n);
            let chain = unfolded(&e).ok_or("a product the unfolded world does not write")?;
            let question = format!("{} = ", String::from_utf8_lossy(&e));
            text.push_str(&format!("unfold:product-w{width}:h{n}\t{question}\t{}\n", esc(&chain)));
            // the chain's lines after the line end `= ` opens with; a one-place operand's record is its answer alone
            let parts: Vec<&[u8]> = chain.split(|&b| b == b'\n').collect();
            if parts.len() > 2 {
                for k in 1..parts.len() - 1 {
                    let mut prompt = question.clone().into_bytes();
                    for part in &parts[..=k] {
                        prompt.extend_from_slice(part);
                        prompt.push(b'\n');
                    }
                    lines_text.push_str(&format!("unfold:product-w{width}:h{n}:l{k}\t{}\t{}\n", esc(&prompt), esc(parts[k + 1])));
                }
            }
        }
    }
    write_new(out, text.as_bytes())?;
    write_new(lines_out, lines_text.as_bytes())?;
    println!("UNFOLD_PANEL rows={} lines={}", text.lines().count(), lines_text.lines().count());
    Ok(())
}

/// [measurement; the lead, December 2, the formal thread's A1 and U3] `write-worked-panel OUT ASKS`: **the worked products' held panels**:
/// `OUT`, a row a held product `worked:product-wW:hN<TAB>A * m = <TAB>CHAIN` (the worked chain after `= `, `athena::world::worked`, its
/// line ends written `\n`), 8 rows a width of the first operand from one to seven, the same held products as `write-unfold-panel`'s
/// first eight; and `ASKS`, a row a place where a chain of width two or more asks a plain record's answer (`athena::world::worked_asks`
/// over the question and its chain): the text before it as the prompt and the answer to its line end as the reference, so a write of
/// a few places reads her tables apart from every move (the formal thread's A1). A ruler's rows: no section writes one.
pub fn write_worked_panel(args: &[String]) -> Result<()> {
    use crate::world::{cross_record_held, worked, worked_asks};
    if args.len() != 3 {
        return Err("write-worked-panel OUT ASKS".into());
    }
    let (out, asks_out) = (Path::new(&args[1]), Path::new(&args[2]));
    if out.exists() || asks_out.exists() {
        return Err("an output that exists".into());
    }
    let (mut text, mut asks_text) = (String::new(), String::new());
    let esc = |b: &[u8]| String::from_utf8_lossy(b).replace('\n', "\\n");
    for width in 1..=7usize {
        for n in 0..8u64 {
            let why = if width == 4 { "width" } else { "key" };
            let (e, _) = cross_record_held(2, Some(width), why, n);
            let chain = worked(&e).ok_or("a product the worked world does not write")?;
            let question = format!("{} = ", String::from_utf8_lossy(&e));
            text.push_str(&format!("worked:product-w{width}:h{n}\t{question}\t{}\n", esc(&chain)));
            if width >= 2 {
                let mut whole = question.into_bytes();
                whole.extend_from_slice(&chain);
                for (k, r) in worked_asks(&whole).into_iter().enumerate() {
                    asks_text.push_str(&format!("worked:product-w{width}:h{n}:a{k}\t{}\t{}\n", esc(&whole[..r.start]), esc(&whole[r])));
                }
            }
        }
    }
    write_new(out, text.as_bytes())?;
    write_new(asks_out, asks_text.as_bytes())?;
    println!("WORKED_PANEL rows={} asks={}", text.lines().count(), asks_text.lines().count());
    Ok(())
}

/// [measurement; the lead, November 30] `write-cross-panel OUT [BEFORE]`: **the cross world's held panel** (`athena::world::cross_record`),
/// a row a line `terrain:LABEL:hN<TAB>PROMPT<TAB>REFERENCE` as the terrain panel's (`tools/terrain_panel.py score` reads it), each held
/// record after `BEFORE` records of its kind as a section writes them (one where not given): 16 held sums and 16 held differences (by
/// their key); products eight a width of their first operand, one to five digits (`product-w4` held by its width, the rest by key); and
/// closes, copies and reversals eight a set (`close-digits` …), the lowercase rows held by their set, `reverse-capitals` by its pair and
/// the rest by key. A ruler's rows: no section writes one of them.
pub fn write_cross_panel(args: &[String]) -> Result<()> {
    use crate::world::{cross_record, cross_record_held, mix, KINDS, SETS};
    if !(2..=4).contains(&args.len()) {
        return Err("write-cross-panel OUT [BEFORE [SCALE]]".into());
    }
    // [the lead, December 1] SCALE times each set's held rows (one where not given), so a gap the day's arms showed stands over the panel's scatter.
    let scale: u64 = args.get(3).map_or(Ok(1), |a| a.parse())?;
    let out = Path::new(&args[1]);
    if out.exists() {
        return Err(format!("{} exists", out.display()).into());
    }
    let before: u64 = args.get(2).map_or(Ok(1), |a| a.parse())?;
    let mut text = String::new();
    let mut row = 0u64;
    let mut write = |label: String, kind: usize, n: u64, (e, a): (Vec<u8>, Vec<u8>), text: &mut String| {
        let known: String = (0..before).map(|c| {
            let (ce, ca) = cross_record(kind, mix(row * 8 + c) ^ 0x7061_6e65_6c);
            format!("{} = {}\\n", String::from_utf8_lossy(&ce), String::from_utf8_lossy(&ca))
        }).collect();
        text.push_str(&format!("terrain:{label}:h{n}\t{known}{} = \t{}\n", String::from_utf8_lossy(&e), String::from_utf8_lossy(&a)));
        row += 1;
    };
    for kind in 0..2 {
        for n in 0..16 * scale {
            write(KINDS[kind].to_string(), kind, n, cross_record_held(kind, None, "key", n), &mut text);
        }
    }
    for width in 1..=5usize {
        for n in 0..8 * scale {
            write(format!("product-w{width}"), 2, n, cross_record_held(2, Some(width), if width == 4 { "width" } else { "key" }, n), &mut text);
        }
    }
    for kind in 3..KINDS.len() {
        for (set, name) in SETS.iter().enumerate() {
            let why = if set == 1 { "set" } else if KINDS[kind] == "reverse" && set == 2 { "pair" } else { "key" };
            for n in 0..8 * scale {
                write(format!("{}-{name}", KINDS[kind]), kind, n, cross_record_held(kind, Some(set), why, n), &mut text);
            }
        }
    }
    std::fs::write(out, &text)?;
    println!("CROSS_PANEL rows={} before={before}", text.lines().count());
    Ok(())
}

/// [measurement; the lead, November 30] `write-code-panel OUT [PER_KIND]`: **the code world's held panel** (`athena::code::record_held`):
/// for each of its eight kinds, `PER_KIND` held records (eight where not given) with none before, each row `code:KIND:hN`, the prompt `>>> EXPRESSION` and its line feed, and the
/// interpreter's value. A ruler's table for `write-next`; the records are generated, nothing private.
pub fn write_code_panel(args: &[String]) -> Result<()> {
    if args.len() != 2 && args.len() != 3 {
        return Err("write-code-panel OUT [PER_KIND]".into());
    }
    let out = Path::new(&args[1]);
    if out.exists() {
        return Err(format!("{} exists", out.display()).into());
    }
    // [the lead, December 1] PER_KIND records a kind (eight where not given): a panel of 64 rows scatters by about 4 at one half, where the
    // day's arms differed by 3 to 5.
    let per: u64 = args.get(2).map_or(Ok(8), |a| a.parse())?;
    let mut text = String::new();
    for (kind, name) in crate::code::KINDS.iter().enumerate() {
        for n in 0..per {
            let (e, a) = crate::code::record_held(kind, n);
            text.push_str(&format!("code:{name}:h{n}\t{}\\n\t{}\n", String::from_utf8_lossy(&e), String::from_utf8_lossy(&a)));
        }
    }
    std::fs::write(out, &text)?;
    println!("CODE_PANEL rows={}", text.lines().count());
    Ok(())
}

/// [definition; the formal thread's law of November 29 13:07 UTC and its chart of 18:05 UTC] `found-count STATE STATE_SHA OUT [LOCATED
/// LOCATED_SHA]`: **the state whose face counts the units met in the passage** ([`holonics_engine::field::Learner::with_count`]): the
/// slopes' logarithms after the join's slopes, each octave off (every face reads as before), or each `η_o` from a ruler's located file
/// (`tools/count_tension.py`: a line `eta η_1 … η_10` on `2^(−16)` bits, `off` for an octave the tension founds nothing at). Every other
/// line of the state is kept. Written and read back.
pub fn found_count(args: &[String]) -> Result<()> {
    use holonics_engine::field::unit_count::{COUNT_OCTAVES, COUNT_OFF};
    if args.len() != 4 && args.len() != 6 {
        return Err("found-count STATE STATE_SHA OUT [LOCATED LOCATED_SHA]".into());
    }
    let mut eta = [COUNT_OFF; COUNT_OCTAVES];
    if args.len() == 6 {
        let located = String::from_utf8(pinned_read(&args[4], &args[5], READ_BUDGET as usize)?)?;
        let line = located.lines().find(|l| l.starts_with("eta ")).ok_or("a located file with no eta line")?;
        let words: Vec<&str> = line.split_whitespace().skip(1).collect();
        if words.len() != COUNT_OCTAVES {
            return Err("an eta line that is not the count's ten octaves".into());
        }
        for (slot, w) in eta.iter_mut().zip(words) {
            *slot = if w == "off" { COUNT_OFF } else { w.parse::<i32>().map_err(|e| e.to_string())? };
        }
    }
    let text = pinned_read(&args[1], &args[2], STATE_BUDGET)?;
    let end = Learner::from_text(std::str::from_utf8(&text)?).map_err(|e| e.to_string())?;
    if end.to_text().as_bytes() != text.as_slice() {
        return Err("a state that does not read and write back byte for byte".into());
    }
    let out = Path::new(&args[3]);
    if out.exists() {
        return Err("a founded state's path that exists".into());
    }
    let founded = end.with_count(&eta).map_err(|e| e.to_string())?;
    let written = founded.to_text();
    if Learner::from_text(&written).map_err(|e| e.to_string())?.to_text() != written {
        return Err("a learner that does not read back as itself".into());
    }
    std::fs::write(out, &written)?;
    let s = founded.field.scale.as_deref().ok_or("a counting state with no level")?;
    println!("FOUND_COUNT count_at={:?} glue={} entries={} lattice={} eta={}", s.count_at(), s.glue.len(), founded.field.material_len(), founded.lattice.is_some(), eta.iter().map(|&e| if e == COUNT_OFF { "off".to_string() } else { e.to_string() }).collect::<Vec<_>>().join(","));
    Ok(())
}

/// [definition; the run-time thread's gate rate of November 30 00:18 UTC] `set-bank-gate-rate STATE STATE_SHA BITS OUT`: **the unit bank's
/// gates on a rate of their own**: every entry keeps the rate it steps at ([`holonics_engine::field::Learner::entry_rates`]), written as
/// the state's own rates line, and the bank's gate weights `A` and biases `ℓ_b` step at `2^(−BITS)`. Why: a gate's chart `ℓ = A·ŵ` moves at
/// most `w · 0.8 · 2^(−rate)` bits a section with every entry stepping one way, 0.0125 at the line's twelve bits, so a contrast of four bits
/// takes at least 320 sections; at nine bits the cap is 0.1 bits a section, and the chart's walk over 256 sections stays under 0.07 bits.
/// Every other line of the state is kept. Written and read back.
pub fn set_bank_gate_rate(args: &[String]) -> Result<()> {
    // [the run-time thread, November 30 01:45 UTC] With the word `read` the readout `R` steps at the gates' rate too: a gate opens on a
    // word only where the readout already reads its drive better than the charge it displaces, and at the gates' 2^(-9) against the
    // readout's 2^(-12) the gates shut words eight times faster than the readout learns them.
    let with_read = args.get(5).map(String::as_str) == Some("read");
    if args.len() != 5 && !(args.len() == 6 && with_read) {
        return Err("set-bank-gate-rate STATE STATE_SHA BITS OUT [read]".into());
    }
    let text = pinned_read(&args[1], &args[2], STATE_BUDGET)?;
    let mut learner = Learner::from_text(std::str::from_utf8(&text)?).map_err(|e| e.to_string())?;
    let bits: u32 = args[3].parse()?;
    if bits == 0 || bits >= 32 {
        return Err("a rate under one bit or past thirty-one".into());
    }
    let out = Path::new(&args[4]);
    if out.exists() {
        return Err(format!("{} exists", out.display()).into());
    }
    let s = learner.field.scale.as_deref().ok_or("a state with no level")?;
    let off = s.unit_bank_offsets().ok_or("a state whose level holds no unit bank")?;
    let base = learner.field.theta.len() + s.coarse.theta.len();
    let mut rates = learner.entry_rates();
    if rates.len() != learner.field.material_len() {
        return Err("a state whose rates are not one an entry".into());
    }
    for r in &mut rates[base + off.gate_w..base + off.read] {
        *r = bits;
    }
    if with_read {
        for r in &mut rates[base + off.read..base + off.ask_w] {
            *r = bits;
        }
    }
    learner.own_rates = Some(rates);
    let written = learner.to_text();
    if Learner::from_text(&written).map_err(|e| e.to_string())?.to_text() != written {
        return Err("a learner that does not read back as itself".into());
    }
    std::fs::write(out, &written)?;
    println!("SET_BANK_GATE_RATE bits={bits} entries={} at={}..{} read={with_read} base_rate={}", off.read - off.gate_w, base + off.gate_w, base + off.read, learner.rate_bits);
    Ok(())
}

/// [definition; the lead, November 30] `found-heard STATE STATE_SHA OUT TICK HEAD RATE [shares]`: **the state whose open places hear their
/// sources' encodings in the lift** (`Learner::with_heard`): the gate `a`, `b` laid last at zero, so every face reads as before, at `RATE`
/// bits where the state carries its entries' own rates; every other line kept, read back. The term's forward and returns are the pass's.
/// [the run-time thread, November 30] With the word `shares` the same block joins the head's shares by symbol as a second face under one
/// budget (`HeardJoin::Shares`, the heard module's second law): founded at zero every face reads as before, and the gate opens by its own
/// covector where the head's share of the written symbol passes hers.
/// [the lead, November 30] With `shares weave T:H,T:H,…` the strings at those ticks and heads are woven with the block's own
/// ([`holonics_engine::field::heard::HeardRows::weave`]), founded on its own string: its grip one, every woven string's zero.
pub fn found_heard(args: &[String]) -> Result<()> {
    let usage = "found-heard STATE STATE_SHA OUT TICK HEAD RATE [shares [weave T:H,T:H,…] | fovea]";
    if !(args.len() == 7 || (args.len() == 8 && (args[7] == "shares" || args[7] == "fovea")) || (args.len() == 10 && args[7] == "shares" && args[8] == "weave")) {
        return Err(usage.into());
    }
    // [the lead, December 1] `fovea`: the fovea's shares joined with her face under a budget of their own (`HeardJoin::Fovea`)
    let join = match args.get(7).map(String::as_str) {
        Some("fovea") => holonics_engine::field::heard::HeardJoin::Fovea,
        Some(_) => holonics_engine::field::heard::HeardJoin::Shares,
        None => holonics_engine::field::heard::HeardJoin::Rows,
    };
    let weave: Vec<(usize, usize)> = match args.get(9) {
        Some(list) => list.split(',').map(|th| th.split_once(':').and_then(|(t, h)| Some((t.parse().ok()?, h.parse().ok()?))).ok_or(usage)).collect::<std::result::Result<_, _>>()?,
        None => Vec::new(),
    };
    let text = pinned_read(&args[1], &args[2], STATE_BUDGET)?;
    let end = Learner::from_text(std::str::from_utf8(&text)?).map_err(|e| e.to_string())?;
    if end.to_text().as_bytes() != text.as_slice() {
        return Err("a state that does not read and write back byte for byte".into());
    }
    let out = Path::new(&args[3]);
    if out.exists() {
        return Err("a founded state's path that exists".into());
    }
    let (tick, head, rate): (usize, usize, u32) = (args[4].parse()?, args[5].parse()?, args[6].parse()?);
    let founded = end.with_heard_woven(tick, head, rate, join, weave).map_err(|e| e.to_string())?;
    let written = founded.to_text();
    if Learner::from_text(&written).map_err(|e| e.to_string())?.to_text() != written {
        return Err("a learner that does not read back as itself".into());
    }
    std::fs::write(out, &written)?;
    println!("FOUND_HEARD tick={tick} head={head} join={join:?} weave={:?} at={:?} entries={} own_rates={} lattice={}", founded.field.heard.as_ref().map(|h| h.weave.clone()).unwrap_or_default(), founded.field.heard_at(), founded.field.material_len(), founded.own_rates.is_some(), founded.lattice.is_some());
    Ok(())
}

/// [measurement; the lead, November 30, the second face's arm] `drop-bank STATE STATE_SHA OUT`: **the state with its level's unit bank taken
/// out** ([`holonics_engine::field::Learner::without_unit_bank`]): the bank's blocks removed from the level's glue with their moments, own
/// rates, remainders, carried grains and families' spreads, every other line kept and the state read back. Every face is unchanged where the
/// bank's readout stands at zero (`hold-bank-read`); the readout's count of entries off zero and the largest are printed, since a readout held
/// at its rate still moves by its remainders (DS's at section 1,200: 65,788 of 65,792 entries, the largest 8,192 on `2^(−24)`), and an arm and
/// its control both start from the state written. Why: the heard shares' second face is refused where a unit bank's join meets it.
pub fn drop_bank(args: &[String]) -> Result<()> {
    if args.len() != 4 {
        return Err("drop-bank STATE STATE_SHA OUT".into());
    }
    let text = pinned_read(&args[1], &args[2], STATE_BUDGET)?;
    let learner = Learner::from_text(std::str::from_utf8(&text)?).map_err(|e| e.to_string())?;
    let out = Path::new(&args[3]);
    if out.exists() {
        return Err(format!("{} exists", out.display()).into());
    }
    let s = learner.field.scale.as_deref().ok_or("a state with no level")?;
    let off = s.unit_bank_offsets().ok_or("a state whose level holds no unit bank")?;
    let (read, ask) = (off.read, off.ask_w);
    // what the readout holds is printed: where it is not zero, taking the bank out changes her face by its product, and an arm and its
    // control both start from the state written here
    let held = s.glue[read..ask].iter().filter(|&&v| v != 0).count();
    let top = s.glue[read..ask].iter().map(|v| v.unsigned_abs()).max().unwrap_or(0);
    let dropped = learner.without_unit_bank().map_err(|e| e.to_string())?;
    let written = dropped.to_text();
    if Learner::from_text(&written).map_err(|e| e.to_string())?.to_text() != written {
        return Err("a learner that does not read back as itself".into());
    }
    std::fs::write(out, &written)?;
    println!("DROP_BANK entries_before={} entries_after={} families_before={} families_after={} readout_entries={} readout_held={held} readout_largest={top}", learner.field.material_len(), dropped.field.material_len(), learner.field.families_all().len(), dropped.field.families_all().len(), ask - read);
    Ok(())
}

/// [measurement; the lead, November 30, the run-time thread's arm DC0 of 09:10 UTC] `hold-bank-read STATE STATE_SHA OUT`: **the state whose
/// unit bank's readout stands at zero and at rest**: `R` (the block `read..ask_w` of the level's glue) set to zero with its remainders and
/// carried grains, and its entries' own rates at the held rate (`HELD_RATE`; their moments kept, inert at that rate), so the bank's
/// reading is out of her face (a readout at zero forms no product) and its covector moves nothing. Every other line kept; read back.
pub fn hold_bank_read(args: &[String]) -> Result<()> {
    if args.len() != 4 {
        return Err("hold-bank-read STATE STATE_SHA OUT".into());
    }
    let text = pinned_read(&args[1], &args[2], STATE_BUDGET)?;
    let mut learner = Learner::from_text(std::str::from_utf8(&text)?).map_err(|e| e.to_string())?;
    let out = Path::new(&args[3]);
    if out.exists() {
        return Err(format!("{} exists", out.display()).into());
    }
    let s = learner.field.scale.as_deref().ok_or("a state with no level")?;
    let off = s.unit_bank_offsets().ok_or("a state whose level holds no unit bank")?;
    let base = learner.field.theta.len() + s.coarse.theta.len();
    let (from, to) = (base + off.read, base + off.ask_w);
    let mut rates = learner.entry_rates();
    if rates.len() != learner.field.material_len() {
        return Err("a state whose rates are not one an entry".into());
    }
    rates[from..to].fill(holonics_engine::field::HELD_RATE);
    learner.own_rates = Some(rates);
    if let Some(sc) = learner.field.scale.as_deref_mut() {
        sc.glue[off.read..off.ask_w].fill(0);
    }
    if let Some(r) = learner.remainder.as_mut() {
        r[from..to].fill(0);
    }
    if let Some((a, b)) = learner.carried.as_mut() {
        a[from..to].fill(0);
        b[from..to].fill(0);
    }
    let written = learner.to_text();
    if Learner::from_text(&written).map_err(|e| e.to_string())?.to_text() != written {
        return Err("a learner that does not read back as itself".into());
    }
    std::fs::write(out, &written)?;
    println!("HOLD_BANK_READ entries={} at={from}..{to} rate={}", to - from, holonics_engine::field::HELD_RATE);
    Ok(())
}

/// [definition; the run-time thread's build of November 29 23:04 UTC] `found-unit-bank STATE STATE_SHA OUT`: **the state whose unit bank
/// joins her face** ([`holonics_engine::field::Learner::with_unit_bank`]): the bank's blocks laid last in the level's glue as founded
/// (the drive rows drawn, the gates' weights at zero and their biases an octave apart, the readout at zero), so every face is hers bit
/// for bit. Every other line of the state is kept. Written and read back.
pub fn found_unit_bank(args: &[String]) -> Result<()> {
    if args.len() != 4 {
        return Err("found-unit-bank STATE STATE_SHA OUT".into());
    }
    let text = pinned_read(&args[1], &args[2], STATE_BUDGET)?;
    let end = Learner::from_text(std::str::from_utf8(&text)?).map_err(|e| e.to_string())?;
    if end.to_text().as_bytes() != text.as_slice() {
        return Err("a state that does not read and write back byte for byte".into());
    }
    let out = Path::new(&args[3]);
    if out.exists() {
        return Err("a founded state's path that exists".into());
    }
    let founded = end.with_unit_bank().map_err(|e| e.to_string())?;
    let written = founded.to_text();
    if Learner::from_text(&written).map_err(|e| e.to_string())?.to_text() != written {
        return Err("a learner that does not read back as itself".into());
    }
    std::fs::write(out, &written)?;
    let s = founded.field.scale.as_deref().ok_or("a banked state with no level")?;
    println!("FOUND_UNIT_BANK offsets={:?} glue={} bank={} entries={} lattice={}", s.unit_bank_offsets(), s.glue.len(), s.unit_bank_len(), founded.field.material_len(), founded.lattice.is_some());
    Ok(())
}

/// [definition; the lead, November 30] `found-word STATE STATE_SHA OUT PERIODS RATE [project] [pure] [five] [key:PATH:SHA]`: **the state whose encodings are the
/// symbol's word at first order** (`Learner::with_symbol_word`): the rings' rows on `PERIODS` (comma-separated, pairwise coprime, e.g.
/// `5,7,8,9`) laid last at zero, so every face reads as before, at `RATE` bits where the state carries its entries' own rates; with
/// `project` the tables' rows read onto the word first (every face changes, each table's share of its power kept printed); with `pure`
/// the rows take no step of their own; with `five` the two moment tables are tied too, with `six` the unit bank's readout as well; with `key:PATH:SHA` each symbol's residues are
/// the file's (`(A + 1) · J` numbers), not the byte's own. Every other line kept, read back.
pub fn found_word(args: &[String]) -> Result<()> {
    // [the lead, November 30] The words `project` (the rows read onto the word, every face changed) and `pure` (the rows take no step of
    // their own) after RATE.
    // [the lead, November 30] And `five` (the moment tables tied too) and `key:PATH:SHA` (a key file: `(A + 1) · J` residues, symbol by
    // symbol, whitespace between).
    let words: Vec<&str> = args.get(6..).unwrap_or(&[]).iter().map(String::as_str).collect();
    let (project, pure, five, six) = (words.contains(&"project"), words.contains(&"pure"), words.contains(&"five"), words.contains(&"six"));
    let count = if six { 6 } else if five { 5 } else { 3 };
    let keyed: Vec<&str> = words.iter().copied().filter(|w| w.starts_with("key:")).collect();
    if args.len() < 6 || words.iter().any(|w| !matches!(*w, "project" | "pure" | "five" | "six") && !w.starts_with("key:")) || keyed.len() > 1 || (five && six) || words.len() != usize::from(project) + usize::from(pure) + usize::from(five) + usize::from(six) + keyed.len() {
        return Err("found-word STATE STATE_SHA OUT PERIODS RATE [project] [pure] [five|six] [key:PATH:SHA|key:likeness|key:code:N]".into());
    }

    let text = pinned_read(&args[1], &args[2], STATE_BUDGET)?;
    let end = Learner::from_text(std::str::from_utf8(&text)?).map_err(|e| e.to_string())?;
    if end.to_text().as_bytes() != text.as_slice() {
        return Err("a state that does not read and write back byte for byte".into());
    }
    let out = Path::new(&args[3]);
    if out.exists() {
        return Err("a founded state's path that exists".into());
    }
    let periods: Vec<usize> = args[4].split(',').map(|w| w.parse::<usize>()).collect::<std::result::Result<_, _>>()?;
    let rate: u32 = args[5].parse()?;
    let key: Option<Vec<usize>> = match keyed.first() {
        // [the lead, November 30] `key:likeness`: the key located from the state's own rows (`symbol_word::locate_key`).
        // [the lead, November 30] `key:code:N`: a key that is a code on the first N classes (`symbol_word::locate_code`).
        Some(k) if k.starts_with("key:code:") => {
            let distinct: usize = k["key:code:".len()..].parse()?;
            let tables = end.field.word_tables(count).ok_or("a word's tables over a level with no unit bank")?;
            let material: Vec<i32> = end.field.material().copied().collect();
            let (k, residual, opening) = holonics_engine::field::symbol_word::locate_code(&tables, end.field.declaration.alphabet, &periods, &material, distinct).ok_or("a code on more classes than the rings hold addresses")?;
            let n = periods.len();
            let held: std::collections::BTreeSet<&[usize]> = k.chunks(n).take(distinct).collect();
            println!("FOUND_WORD_KEY code distinct={distinct} addresses_held={} residual={residual} opening_residual={opening}", held.len());
            Some(k)
        }
        Some(&"key:likeness") => {
            let tables = end.field.word_tables(count).ok_or("a word's tables over a level with no unit bank")?;
            let material: Vec<i32> = end.field.material().copied().collect();
            let (k, residual, opening) = holonics_engine::field::symbol_word::locate_key(&tables, end.field.declaration.alphabet, &periods, &material);
            println!("FOUND_WORD_KEY located residual={residual} opening_residual={opening}");
            Some(k)
        }
        Some(k) => {
            let (path, sha) = k.strip_prefix("key:").and_then(|r| r.rsplit_once(':')).ok_or("a key word that is not key:PATH:SHA")?;
            let text = String::from_utf8(pinned_read(path, sha, READ_BUDGET as usize)?)?;
            Some(text.split_whitespace().map(|w| w.parse::<usize>()).collect::<std::result::Result<_, _>>()?)
        }
        None => None,
    };
    let (founded, powers) = end.with_symbol_word(&periods, rate, project, pure, count, key).map_err(|e| e.to_string())?;
    for (t, (before, kept)) in powers.iter().enumerate() {
        println!("FOUND_WORD_KEPT table={} power_before={before} power_kept={kept} share_kept_micro={}", ["enc", "before", "after", "moment_before", "moment_after", "bank_read"][t], if *before > 0 { kept * 1_000_000 / before } else { 0 });
    }
    let written = founded.to_text();
    if Learner::from_text(&written).map_err(|e| e.to_string())?.to_text() != written {
        return Err("a learner that does not read back as itself".into());
    }
    std::fs::write(out, &written)?;
    let w = founded.field.word.as_ref().ok_or("a founded state with no word")?;
    println!("FOUND_WORD periods={:?} rows={} at={:?} tables={} keyed={} pure={} entries={} own_rates={} lattice={}", w.periods, w.rows.len(), founded.field.word_at().map(|(b, _)| b), w.tables, w.key.is_some(), w.pure, founded.field.material_len(), founded.own_rates.is_some(), founded.lattice.is_some());
    Ok(())
}

/// [measurement; the formal thread's chart of November 29 18:05 UTC] `read-count-tension UNITS UNITS_SHA CODEC CODEC_SHA ROWS ROWS_SHA
/// STATE STATE_SHA OUT`: **the count's tension on held rows** (`Constitution::strand_count_tension`): each row's descent covector in the
/// count's slopes as the state holds them (zero on a state that does not count; on `2^(−48)`), its curvature (on `2^(−72)`) and its held
/// code (on `2^(−20)` bits), written to `OUT/count_tension.tsv` (row, held epochs, the ten covector entries, the hundred curvature entries
/// row-major, the held code) for `tools/count_tension.py`, which steps `κ` on one half while its code falls and reads it on the other.
/// The rows as `read-face` reads them. A reading.
pub fn read_count_tension(args: &[String]) -> Result<()> {
    if args.len() != 10 {
        return Err("read-count-tension UNITS UNITS_SHA CODEC CODEC_SHA ROWS ROWS_SHA STATE STATE_SHA OUT".into());
    }
    use rayon::prelude::*;
    let started = std::time::Instant::now();
    let units = units_of(&args[1], &args[2])?;
    let codec = Codec::from_text(&String::from_utf8(pinned_read(&args[3], &args[4], READ_BUDGET as usize)?)?, units)?;
    let table = String::from_utf8(pinned_read(&args[5], &args[6], READ_BUDGET as usize)?)?;
    let learner = Learner::from_text(std::str::from_utf8(&pinned_read(&args[7], &args[8], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
    let out = Path::new(&args[9]);
    if out.exists() {
        return Err(format!("{} exists", out.display()).into());
    }
    let unescape = |t: &str| -> std::result::Result<Vec<u8>, String> {
        match t.strip_prefix("hex:") {
            Some(h) if h.len() % 2 == 0 => (0..h.len()).step_by(2).map(|k| u8::from_str_radix(&h[k..k + 2], 16).map_err(|e| e.to_string())).collect(),
            Some(_) => Err("a hex row of an odd count of digits".into()),
            None => Ok(t.replace("\\n", "\n").into_bytes()),
        }
    };
    let mut rows: Vec<Vec<usize>> = Vec::new();
    for line in table.lines() {
        let w: Vec<&str> = line.split('\t').collect();
        let [_, known, next] = w[..] else { return Err("a row that is not its label, its known text and its next symbol".into()) };
        let mut classes = codec.encode(&unescape(known)?)?;
        classes.extend(codec.encode(&unescape(next)?)?.into_iter().take(1));
        rows.push(classes);
    }
    let field = &learner.field;
    let read = rows.par_iter().map(|c| field.strand_count_tension(c, true).map_err(|e| e.to_string())).collect::<std::result::Result<Vec<_>, _>>()?;
    std::fs::create_dir_all(out)?;
    let mut text = String::new();
    let mut epochs = 0;
    for (r, t) in read.iter().enumerate() {
        let Some((g, h, n, code)) = t else { return Err("a count's tension read on a state whose level has no face".into()) };
        let join = |v: &mut dyn Iterator<Item = &i128>| v.map(|x| x.to_string()).collect::<Vec<_>>().join("\t");
        text.push_str(&format!("{r}\t{n}\t{}\t{}\t{code}\n", join(&mut g.iter()), join(&mut h.iter().flatten())));
        epochs += n;
    }
    std::fs::write(out.join("count_tension.tsv"), text)?;
    println!("READ_COUNT_TENSION rows={} held_epochs={epochs} ms={}", rows.len(), started.elapsed().as_millis());
    Ok(())
}

/// [definition; the review's step 3, the lead, November 28] `found-join STATE STATE_SHA OUT`: **the state whose level joins her face**
/// ([`holonics_engine::field::Learner::with_join`]): the join's slopes after the face's blocks at `g = a = 0`, so its exponent opens at
/// zero and every face is hers. Every other line of the state is kept. Written and read back.
pub fn found_join(args: &[String]) -> Result<()> {
    if args.len() != 4 {
        return Err("found-join STATE STATE_SHA OUT".into());
    }
    let text = pinned_read(&args[1], &args[2], STATE_BUDGET)?;
    let end = Learner::from_text(std::str::from_utf8(&text)?).map_err(|e| e.to_string())?;
    if end.to_text().as_bytes() != text.as_slice() {
        return Err("a state that does not read and write back byte for byte".into());
    }
    let out = Path::new(&args[3]);
    if out.exists() {
        return Err("a founded state's path that exists".into());
    }
    let founded = end.with_join().map_err(|e| e.to_string())?;
    let written = founded.to_text();
    if Learner::from_text(&written).map_err(|e| e.to_string())?.to_text() != written {
        return Err("a learner that does not read back as itself".into());
    }
    std::fs::write(out, &written)?;
    let s = founded.field.scale.as_deref().ok_or("a joined state with no level")?;
    println!("FOUND_JOIN join_at={:?} glue={} entries={} lattice={}", s.join_at(), s.glue.len(), founded.field.material_len(), founded.lattice.is_some());
    Ok(())
}

/// [definition; the review's step 2, the lead, November 28] `found-face STATE STATE_SHA HELD EPOCHS OUT`: **the state whose level has its
/// face** ([`holonics_engine::field::Learner::with_face`]): the face's blocks on the unit store's rings, its lanes at zero, each ring's bias
/// at half the logarithm of its residue's leaky count, the escape at `log₂ (EPOCHS − HELD)/HELD` (the founding crossing's closed epochs and
/// those it met held, from its `FOUND_UNITS` line), so the face opens at the escaped unigram. Every other line of the state is kept.
/// Written and read back.
pub fn found_face(args: &[String]) -> Result<()> {
    if args.len() != 6 {
        return Err("found-face STATE STATE_SHA HELD EPOCHS OUT".into());
    }
    let text = pinned_read(&args[1], &args[2], STATE_BUDGET)?;
    let end = Learner::from_text(std::str::from_utf8(&text)?).map_err(|e| e.to_string())?;
    if end.to_text().as_bytes() != text.as_slice() {
        return Err("a state that does not read and write back byte for byte".into());
    }
    let (held, epochs): (u64, u64) = (args[3].parse()?, args[4].parse()?);
    let out = Path::new(&args[5]);
    if out.exists() {
        return Err("a founded state's path that exists".into());
    }
    let founded = end.with_face(held, epochs).map_err(|e| e.to_string())?;
    let written = founded.to_text();
    if Learner::from_text(&written).map_err(|e| e.to_string())?.to_text() != written {
        return Err("a learner that does not read back as itself".into());
    }
    std::fs::write(out, &written)?;
    let s = founded.field.scale.as_deref().ok_or("a faced state with no level")?;
    println!("FOUND_FACE periods={:?} glue={} entries={} lattice={}", s.face, s.glue.len(), founded.field.material_len(), founded.lattice.is_some());
    Ok(())
}

/// [measurement; the review's step 2, the lead, November 28] `read-face UNITS UNITS_SHA CODEC CODEC_SHA ROWS ROWS_SHA STATE STATE_SHA OUT`:
/// **the level's face's code of each next unit** on rows read as passages by two streams (one-sided, as the line trains), from one host
/// pass a row ([`holonics_engine::field::Constitution::strand_face_codes`]): `OUT/face.tsv` a line a compared epoch (`row`, the epoch,
/// the successor's held index or `-` where it escapes, its code on `2^(−20)` bits), and a `READ_FACE` line with the code an epoch in bits,
/// over every compared epoch and over the held and the escaped apart. On the host's threads; the state is read, never written.
pub fn read_face(args: &[String]) -> Result<()> {
    // [measurement; the review's step 2] With the last word `shuffle`, each epoch's successor is also coded from another epoch's state.
    let shuffle = args.last().map(String::as_str) == Some("shuffle");
    let args = if shuffle { &args[..args.len() - 1] } else { args };
    if args.len() != 10 {
        return Err("read-face UNITS UNITS_SHA CODEC CODEC_SHA ROWS ROWS_SHA STATE STATE_SHA OUT [shuffle]".into());
    }
    use rayon::prelude::*;
    let started = std::time::Instant::now();
    let units = units_of(&args[1], &args[2])?;
    let codec = Codec::from_text(&String::from_utf8(pinned_read(&args[3], &args[4], READ_BUDGET as usize)?)?, units)?;
    let table = String::from_utf8(pinned_read(&args[5], &args[6], READ_BUDGET as usize)?)?;
    let learner = Learner::from_text(std::str::from_utf8(&pinned_read(&args[7], &args[8], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
    let out = Path::new(&args[9]);
    if out.exists() {
        return Err(format!("{} exists", out.display()).into());
    }
    let unescape = |t: &str| -> std::result::Result<Vec<u8>, String> {
        match t.strip_prefix("hex:") {
            Some(h) if h.len() % 2 == 0 => (0..h.len()).step_by(2).map(|k| u8::from_str_radix(&h[k..k + 2], 16).map_err(|e| e.to_string())).collect(),
            Some(_) => Err("a hex row of an odd count of digits".into()),
            None => Ok(t.replace("\\n", "\n").into_bytes()),
        }
    };
    let mut rows: Vec<Vec<usize>> = Vec::new();
    for line in table.lines() {
        let w: Vec<&str> = line.split('\t').collect();
        let [_, known, next] = w[..] else { return Err("a row that is not its label, its known text and its next symbol".into()) };
        let mut classes = codec.encode(&unescape(known)?)?;
        classes.extend(codec.encode(&unescape(next)?)?.into_iter().take(1));
        rows.push(classes);
    }
    let field = &learner.field;
    let read: Vec<Option<Vec<(usize, Option<usize>, i64, usize, usize)>>> = rows.par_iter().map(|c| field.strand_face_spans(c, true).map_err(|e| e.to_string())).collect::<std::result::Result<_, _>>()?;
    std::fs::create_dir_all(out)?;
    let mut text = String::new();
    let (mut all, mut held, mut esc) = ((0i128, 0usize), (0i128, 0usize), (0i128, 0usize));
    for (r, f) in read.iter().enumerate() {
        let Some(f) = f else { return Err("a face read on a state whose level has no face".into()) };
        for &(j, t, code, start, end) in f {
            // row, epoch, its successor's held index or `-`, the face's code, and the successor's span [start, end)
            text.push_str(&format!("{r}\t{j}\t{}\t{code}\t{start}\t{end}\n", t.map_or("-".to_string(), |u| u.to_string())));
            all = (all.0 + code as i128, all.1 + 1);
            if t.is_some() { held = (held.0 + code as i128, held.1 + 1) } else { esc = (esc.0 + code as i128, esc.1 + 1) }
        }
    }
    std::fs::write(out.join("face.tsv"), text)?;
    // [measurement; the lead, November 29, the run-time thread's premise of 23:04 UTC] Each held unit's own rows on the face's two rings,
    // `w(u) = W₀[w_u mod p₀] + W₁[w_u mod p₁]` on the material's grain (`units.tsv`: the held index as `face.tsv` names it, the unit's
    // length, its two residues, then the level's width of entries), so a ruler reads what a drive of a unit's own rows would carry to a
    // later place. A reading: the state is read, never written.
    if let Some(s) = field.scale.as_deref() {
        if let (Some(u), Some(off)) = (s.units.as_ref(), s.face_offsets()) {
            let d1 = s.coarse.declaration.width;
            let fu = holonics_engine::field::unit_face::FaceUnits::of(u);
            let (listed, _) = u.held_units();
            let mut t = String::new();
            for (n, (&(k, _), slot)) in listed.iter().zip(&fu.unit).enumerate() {
                let r = [fu.residues[0][slot[0]], fu.residues[1][slot[1]]];
                let row: Vec<String> = (0..d1).map(|c| (s.glue[off.w[0] + r[0] * d1 + c] as i64 + s.glue[off.w[1] + r[1] * d1 + c] as i64).to_string()).collect();
                t.push_str(&format!("{n}\t{k}\t{}\t{}\t{}\n", r[0], r[1], row.join("\t")));
            }
            // the escape's lane `w_esc`, the row a drive of a unit no cell holds would read
            let esc: Vec<String> = s.glue[off.we..off.we + d1].iter().map(|v| v.to_string()).collect();
            t.push_str(&format!("esc\t0\t0\t0\t{}\n", esc.join("\t")));
            std::fs::write(out.join("units.tsv"), t)?;
        }
    }
    // in millionths of a bit an epoch
    let bits = |(s, n): (i128, usize)| micro_signed(s, n);
    println!("READ_FACE rows={} epochs={} micro_bits={} held={} held_micro_bits={} escaped={} escaped_micro_bits={} ms={}", rows.len(), all.1, bits(all), held.1, bits(held), esc.1, bits(esc), started.elapsed().as_millis());
    if shuffle {
        let read: Vec<Option<Vec<(usize, Option<usize>, i64)>>> = rows.par_iter().map(|c| field.strand_face_codes_shuffled(c, true).map_err(|e| e.to_string())).collect::<std::result::Result<_, _>>()?;
        let (mut all, mut held) = ((0i128, 0usize), (0i128, 0usize));
        let mut text = String::new();
        for (r, f) in read.iter().enumerate() {
            for &(j, t, code) in f.iter().flatten() {
                text.push_str(&format!("{r}\t{j}\t{}\t{code}\n", t.map_or("-".to_string(), |u| u.to_string())));
                all = (all.0 + code as i128, all.1 + 1);
                if t.is_some() {
                    held = (held.0 + code as i128, held.1 + 1);
                }
            }
        }
        std::fs::write(out.join("face_shuffled.tsv"), text)?;
        println!("READ_FACE_SHUFFLED epochs={} micro_bits={} held={} held_micro_bits={} ms={}", all.1, bits(all), held.1, bits(held), started.elapsed().as_millis());
    }
    // [measurement; the lead, November 29] Where the level holds a unit bank, each closed epoch's span and its circles' kept shares
    // (`bank.tsv`: row, epoch, start, end, spelled 0 or 1, then the shares on 2^(-30)), for tools/bank_gate_roles.py.
    if field.scale.as_deref().is_some_and(|s| s.unit_bank.is_some()) {
        let gates: Vec<Option<(Vec<usize>, Vec<bool>, Vec<i64>)>> = rows.par_iter().map(|c| field.strand_bank_gates(c, true).map_err(|e| e.to_string())).collect::<std::result::Result<_, _>>()?;
        let c = holonics_engine::field::unit_bank::BANK_CIRCLES;
        let mut text = String::new();
        for (r, g) in gates.iter().enumerate() {
            let Some((anchors, spelled, keep)) = g else { continue };
            for (e, sp) in spelled.iter().enumerate() {
                let shares: Vec<String> = keep[e * c..(e + 1) * c].iter().map(i64::to_string).collect();
                text.push_str(&format!("{r}\t{e}\t{}\t{}\t{}\t{}\n", anchors[e], anchors[e + 1], u8::from(*sp), shares.join("\t")));
            }
        }
        std::fs::write(out.join("bank.tsv"), text)?;
    }
    // [the review's step 3] Her own code and, where the level joins her face, the joined code at every compared place (`join.tsv`: row,
    // place, her code, the joined code or `-`), over every place and over the places the join reaches.
    {
        let joined: Vec<Vec<Option<(i64, Option<i64>)>>> = rows.par_iter().map(|c| field.strand_join_codes(c, true).map_err(|e| e.to_string())).collect::<std::result::Result<_, _>>()?;
        let mut text = String::new();
        let (mut own, mut both, mut own_at, mut joined_at) = ((0i128, 0usize), (0i128, 0usize), (0i128, 0usize), (0i128, 0usize));
        for (r, j) in joined.iter().enumerate() {
            for (t, p) in j.iter().enumerate() {
                let Some((h, c)) = p else { continue };
                text.push_str(&format!("{r}\t{t}\t{h}\t{}\n", c.map_or("-".to_string(), |c| c.to_string())));
                own = (own.0 + *h as i128, own.1 + 1);
                both = (both.0 + c.unwrap_or(*h) as i128, both.1 + 1);
                if let Some(c) = c {
                    own_at = (own_at.0 + *h as i128, own_at.1 + 1);
                    joined_at = (joined_at.0 + *c as i128, joined_at.1 + 1);
                }
            }
        }
        std::fs::write(out.join("join.tsv"), text)?;
        println!("READ_JOIN places={} her_micro_bits={} joined_micro_bits={} reached={} her_there={} joined_there={} ms={}", own.1, bits(own), bits(both), own_at.1, bits(own_at), bits(joined_at), started.elapsed().as_millis());
    }
    Ok(())
}

/// [definition; the lead, November 27, the formal thread's slow store] `found-level-fade STATE STATE_SHA FROM TO MILLI OUT`: **the state whose
/// level's rings hold their fades** ([`holonics_engine::field::Learner::with_level_fade`]), founded at `2^(MILLI/1000)` of the skin's fade on
/// the level's rings of period `FROM` to `TO` and at the skin's on the others (one e-fold a turn is `MILLI = −2651`, `log₂ 1/2π`). Every other
/// line of the state is kept, so it differs from its source by the level's fades alone. At `MILLI = 0` every face is the source's bit for
/// bit. Written and read back.
pub fn found_level_fade(args: &[String]) -> Result<()> {
    if args.len() != 7 {
        return Err("found-level-fade STATE STATE_SHA FROM TO MILLI OUT".into());
    }
    let text = pinned_read(&args[1], &args[2], STATE_BUDGET)?;
    let end = Learner::from_text(std::str::from_utf8(&text)?).map_err(|e| e.to_string())?;
    if end.to_text().as_bytes() != text.as_slice() {
        return Err("a state that does not read and write back byte for byte".into());
    }
    let (from, to): (usize, usize) = (args[3].parse()?, args[4].parse()?);
    let ell = i32::try_from(holonics_engine::field::div_nearest(i128::from(args[5].parse::<i64>()?) << holonics_engine::field::MATERIAL_BITS, 1000)).map_err(|_| "a fade past its chart")?;
    let out = Path::new(&args[6]);
    if out.exists() {
        return Err("a founded state's path that exists".into());
    }
    let founded = end.with_level_fade(from, to, ell).map_err(|e| e.to_string())?;
    let written = founded.to_text();
    if Learner::from_text(&written).map_err(|e| e.to_string())?.to_text() != written {
        return Err("a learner that does not read back as itself".into());
    }
    std::fs::write(out, &written)?;
    let c = &founded.field.scale.as_deref().ok_or("a state with no level")?.coarse;
    let at = c.layout().fade;
    let fades: Vec<String> = c.rings().iter().enumerate().filter(|(s, _)| c.theta[at + s] != 0).map(|(s, (n, _))| format!("{n}:{}", c.theta[at + s])).collect();
    println!("FOUND_LEVEL_FADE rings={} faded={} [{}] entries={} lattice={}", c.rings().len(), fades.len(), fades.join(" "), founded.field.material_len(), founded.lattice.is_some());
    Ok(())
}

/// [definition; the lead, November 25, Neon's audit relayed by Brandon] `found-fade-rate STATE STATE_SHA OUT`: **the state whose classes fade
/// at their own rates** ([`holonics_engine::field::Declaration::fade_rate`], [`holonics_engine::field::Learner::with_fade_rate`]), founded at
/// zero: every face is the source's bit for bit and every other line of the state is kept, so it differs from its source by the rows alone
/// and runs as an arm beside the source's control. Written and read back.
pub fn found_fade_rate(args: &[String]) -> Result<()> {
    if args.len() != 4 {
        return Err("found-fade-rate STATE STATE_SHA OUT".into());
    }
    let text = pinned_read(&args[1], &args[2], STATE_BUDGET)?;
    let end = Learner::from_text(std::str::from_utf8(&text)?).map_err(|e| e.to_string())?;
    if end.to_text().as_bytes() != text.as_slice() {
        return Err("a state that does not read and write back byte for byte".into());
    }
    let out = Path::new(&args[3]);
    if out.exists() {
        return Err("a founded state's path that exists".into());
    }
    let founded = end.with_fade_rate().map_err(|e| e.to_string())?;
    let written = founded.to_text();
    if Learner::from_text(&written).map_err(|e| e.to_string())?.to_text() != written {
        return Err("a learner that does not read back as itself".into());
    }
    std::fs::write(out, &written)?;
    let d = &founded.field.declaration;
    println!("FOUND_FADE_RATE paced={} rows={} entries={} lattice={}", d.paced_heads(), d.paced_heads() * (d.alphabet + 1), founded.field.material_len(), founded.lattice.is_some());
    Ok(())
}

/// [the lead, November 25 (the fade record §11)] `found-twin STATE STATE_SHA MILLI OUT`: the line's state with every turned ring's second fade
/// founded at `MILLI` thousandths of an octave of its skin and their chart at zero (`Learner::with_twin`), every other line kept, so the founded
/// state reads every face of its source bit for bit; the record founds it where a ring keeps half of itself over its turn (`log₂(ln 2 / 2π)`,
/// −3180).
pub fn found_twin(args: &[String]) -> Result<()> {
    if args.len() != 5 {
        return Err("found-twin STATE STATE_SHA MILLI OUT".into());
    }
    let text = pinned_read(&args[1], &args[2], STATE_BUDGET)?;
    let end = Learner::from_text(std::str::from_utf8(&text)?).map_err(|e| e.to_string())?;
    if end.to_text().as_bytes() != text.as_slice() {
        return Err("a state that does not read and write back byte for byte".into());
    }
    let ell = i32::try_from(holonics_engine::field::div_nearest(i128::from(args[3].parse::<i64>()?) << holonics_engine::field::MATERIAL_BITS, 1000)).map_err(|_| "a second fade past its chart")?;
    let out = Path::new(&args[4]);
    if out.exists() {
        return Err("a founded state's path that exists".into());
    }
    let founded = end.with_twin(ell).map_err(|e| e.to_string())?;
    let written = founded.to_text();
    if Learner::from_text(&written).map_err(|e| e.to_string())?.to_text() != written {
        return Err("a learner that does not read back as itself".into());
    }
    std::fs::write(out, &written)?;
    let d = &founded.field.declaration;
    println!("FOUND_TWIN slots={} chart={} ell={ell} entries={} lattice={}", d.turned_slots(), d.width * 2 * d.complex(), founded.field.material_len(), founded.lattice.is_some());
    Ok(())
}

/// [the lead, November 25 (the fade record §14)] `drop-fades STATE STATE_SHA OUT`: the line's state without its rings' fades, fade rates
/// and second fades (`Learner::without_fades`), every other line kept, so every ring's skin stands at the skin's constant.
pub fn drop_fades(args: &[String]) -> Result<()> {
    if args.len() != 4 {
        return Err("drop-fades STATE STATE_SHA OUT".into());
    }
    let text = pinned_read(&args[1], &args[2], STATE_BUDGET)?;
    let end = Learner::from_text(std::str::from_utf8(&text)?).map_err(|e| e.to_string())?;
    if end.to_text().as_bytes() != text.as_slice() {
        return Err("a state that does not read and write back byte for byte".into());
    }
    let out = Path::new(&args[3]);
    if out.exists() {
        return Err("a state's path that exists".into());
    }
    let bare = end.without_fades().map_err(|e| e.to_string())?;
    let written = bare.to_text();
    if Learner::from_text(&written).map_err(|e| e.to_string())?.to_text() != written {
        return Err("a learner that does not read back as itself".into());
    }
    std::fs::write(out, &written)?;
    println!("DROP_FADES entries={} from={} lattice={}", bare.field.material_len(), end.field.material_len(), bare.lattice.is_some());
    Ok(())
}

pub fn found_lane(args: &[String]) -> Result<()> {
    if args.len() != 6 {
        return Err("found-lane STATE STATE_SHA KEYS KEYS_SHA OUT".into());
    }
    let started = std::time::Instant::now();
    let text = pinned_read(&args[1], &args[2], STATE_BUDGET)?;
    let learner = Learner::from_text(std::str::from_utf8(&text)?).map_err(|e| e.to_string())?;
    if learner.to_text().as_bytes() != text.as_slice() {
        return Err("a state that does not read and write back byte for byte".into());
    }
    let keys = pinned_read(&args[3], &args[4], STATE_BUDGET)?;
    let out = Path::new(&args[5]);
    if out.exists() {
        return Err("a founded state's path that exists".into());
    }
    let founded = learner.laned(&keys).map_err(|e| e.to_string())?;
    let rest = keys.get(learner.drawn..).ok_or("fewer key bytes than the learner has drawn")?;
    let (field, from) = learner.field.laned(rest).map_err(|e| e.to_string())?;
    if field != founded.field {
        return Err("the learner's founding and the field's differ".into());
    }
    let (old_d, new_d) = (learner.field.declaration, founded.field.declaration);
    let (old_m, new_m) = (learner.field.material_len(), founded.field.material_len());
    let (old_fine, new_fine) = (learner.field.theta.len(), founded.field.theta.len());
    let glue_lens = (learner.field.scale.as_ref().map(|s| s.glue.len()), founded.field.scale.as_ref().map(|s| s.glue.len()));
    let glue_at = (old_m - glue_lens.0.unwrap_or(0), new_m - glue_lens.1.unwrap_or(0));
    let (a, b) = (learner.to_text(), founded.to_text());
    let (la, lb): (Vec<&str>, Vec<&str>) = (a.lines().collect(), b.lines().collect());
    if la.len() != lb.len() {
        return Err(format!("a founding that wrote {} lines for {}", lb.len(), la.len()).into());
    }
    // A line of words over the material's indices `[lo, hi)` (old) and `[nlo, nhi)` (new): every standing word at its mapped place.
    let mapped = |wx: &[&str], wy: &[&str], lo: usize, nlo: usize| -> bool {
        wy.iter().enumerate().all(|(n, w)| match from[nlo + n] {
            Some(o) if (lo..lo + wx.len()).contains(&o) => *w == wx[o - lo],
            Some(_) => false,
            None => true,
        })
    };
    let mut judged = [0usize; 6];
    for (k, (x, y)) in la.iter().zip(&lb).enumerate() {
        let (wx, wy): (Vec<&str>, Vec<&str>) = (x.split(' ').collect(), y.split(' ').collect());
        if x.is_empty() || y.is_empty() {
            return Err(format!("line {k} is empty in the source or the founded state").into());
        }
        let verdict = if x == y {
            judged[0] += 1;
            "equal".to_string()
        } else if k == 0 && wx.len() == wy.len() && wx.iter().zip(&wy).enumerate().all(|(i, (p, q))| i == 2 || p == q) {
            judged[1] += 1;
            format!("head draws {} to {}", wx[2], wy[2])
        } else if k == 1 && wx.len() == wy.len() && wx.iter().zip(&wy).enumerate().all(|(i, (p, q))| i == 2 || i == 10 || p == q) && wy[2] == new_d.width.to_string() && wy[10] == new_d.lanes.to_string() {
            judged[2] += 1;
            format!("declaration width {} to {} lanes {} to {}", old_d.width, new_d.width, old_d.lanes, new_d.lanes)
        } else if wx.len() == old_fine && wy.len() == new_fine && mapped(&wx, &wy, 0, 0) {
            judged[3] += 1;
            format!("fine material {} words to {}", old_fine, new_fine)
        } else if Some(wx.len()) == glue_lens.0 && Some(wy.len()) == glue_lens.1 && mapped(&wx, &wy, glue_at.0, glue_at.1) {
            judged[4] += 1;
            format!("glue {} words to {}", wx.len(), wy.len())
        } else if wx.len() == old_m && wy.len() == new_m && mapped(&wx, &wy, 0, 0) {
            judged[5] += 1;
            format!("moments {} words to {}", old_m, new_m)
        } else {
            return Err(format!("line {k}: a change the founding of a lane does not make").into());
        };
        println!("FOUND_LANE_LINE k={k} {verdict}");
    }
    if judged[2] != 1 || judged[3] != 1 || judged[5] != 2 || (glue_lens.0.is_some() && judged[4] != 1) {
        return Err(format!("a founding whose lines were judged {judged:?}").into());
    }
    std::fs::write(out, b.as_bytes())?;
    println!("FOUND_LANE lines={} equal={} width={} lanes={} material={} founded_material={} lane_entries={} ms={}", la.len(), judged[0], new_d.width, new_d.lanes, old_m, new_m, from.iter().filter(|o| o.is_none()).count(), started.elapsed().as_millis());
    Ok(())
}

/// [definition; Brandon, November 15 02:06Z] **`found-loud STATE STATE_SHA OUT`**: the learner `STATE` whose face reads its sites' loudness
/// ([`Learner::with_loud`]: `κ` and `b` appended at zero, so every face is the source's), written to `OUT`. Before it writes, every line is
/// judged (`FOUND_LOUD_LINE`): the fine field's declaration only its head line's loudness (read back as the source's with the loudness on); the
/// fine field's material and the two moment lines keep every standing word at the place the founding's map gives it, the new words zero; the
/// parts line only one more octave, zero; every other line equal. Anything else is refused and nothing is written. Reads no realization: that
/// every face is kept is read on the card by the line's own held read of the founded state.
pub fn found_loud(args: &[String]) -> Result<()> {
    if args.len() != 4 {
        return Err("found-loud STATE STATE_SHA OUT".into());
    }
    let started = std::time::Instant::now();
    let text = pinned_read(&args[1], &args[2], STATE_BUDGET)?;
    let learner = Learner::from_text(std::str::from_utf8(&text)?).map_err(|e| e.to_string())?;
    if learner.to_text().as_bytes() != text.as_slice() {
        return Err("a state that does not read and write back byte for byte".into());
    }
    let out = Path::new(&args[3]);
    if out.exists() {
        return Err("a founded state's path that exists".into());
    }
    let founded = learner.with_loud().map_err(|e| e.to_string())?;
    let (field, from) = learner.field.with_loud().map_err(|e| e.to_string())?;
    if field != founded.field {
        return Err("the learner's founding and the field's differ".into());
    }
    let old_d = learner.field.declaration;
    let (old_m, new_m) = (learner.field.material_len(), founded.field.material_len());
    let (old_fine, new_fine) = (learner.field.theta.len(), founded.field.theta.len());
    let (a, b) = (learner.to_text(), founded.to_text());
    let (la, lb): (Vec<&str>, Vec<&str>) = (a.lines().collect(), b.lines().collect());
    if la.len() != lb.len() {
        return Err(format!("a founding that wrote {} lines for {}", lb.len(), la.len()).into());
    }
    let mapped = |wx: &[&str], wy: &[&str]| -> bool {
        wy.iter().enumerate().all(|(n, w)| match from[n] {
            Some(o) => o < wx.len() && *w == wx[o],
            None => *w == "0",
        })
    };
    let mut judged = [0usize; 5];
    for (k, (x, y)) in la.iter().zip(&lb).enumerate() {
        let (wx, wy): (Vec<&str>, Vec<&str>) = (x.split(' ').collect(), y.split(' ').collect());
        let verdict = if x == y {
            judged[0] += 1;
            "equal".to_string()
        } else if k == 1 && wy[0] == "hnn-field-v14l" && wx.len() >= 12 && wy.len() == 18 && wx[1..12] == wy[1..12] && wy[17] == "1" && founded.field.declaration == (holonics_engine::field::Declaration { loud: true, ..old_d }) {
            judged[1] += 1;
            format!("declaration {} to {}", wx[0], wy[0])
        } else if wx.len() == old_fine && wy.len() == new_fine && mapped(&wx, &wy) {
            judged[2] += 1;
            format!("fine material {old_fine} words to {new_fine}")
        } else if wx.len() == old_m && wy.len() == new_m && mapped(&wx, &wy) {
            judged[3] += 1;
            format!("moments {old_m} words to {new_m}")
        } else if x.starts_with("parts ") && *y == format!("{x} 0") {
            judged[4] += 1;
            "parts one more octave, zero".to_string()
        } else {
            return Err(format!("line {k}: a change the loudness's founding does not make").into());
        };
        println!("FOUND_LOUD_LINE k={k} {verdict}");
    }
    if judged[1] != 1 || judged[2] != 1 || judged[3] != 2 || (learner.rate_parts.is_some() && judged[4] != 1) {
        return Err(format!("a founding whose lines were judged {judged:?}").into());
    }
    std::fs::write(out, b.as_bytes())?;
    println!("FOUND_LOUD lines={} equal={} material={old_m} founded_material={new_m} loud_entries={} ms={}", la.len(), judged[0], from.iter().filter(|o| o.is_none()).count(), started.elapsed().as_millis());
    Ok(())
}

/// [definition; the lead, November 19 (G-1119-7)] **`found-pump STATE STATE_SHA OUT`**: the learner `STATE` whose carry circles are pumped
/// ([`Learner::with_pump`]: the pump's chart `P` and `p_b` appended at zero, so every face is the source's), written to `OUT`. Before it
/// writes, every line is judged (`FOUND_PUMP_LINE`): the fine field's declaration only its head line's pump (read back as the source's with
/// the pump on, the eleven counts kept); the fine field's material and the first moments keep every standing word at the place the founding's
/// map gives it, the new words zero; the second moments the same, the new words at most two values (the means the chart's rows and its bias
/// open at); every other line equal (the parts line among them: the chart is the `carry` part's). Anything else is refused and nothing is
/// written. Reads no realization: that every face is kept is read on the card by the line's own held read of the founded state.
pub fn found_pump(args: &[String]) -> Result<()> {
    if args.len() != 4 {
        return Err("found-pump STATE STATE_SHA OUT".into());
    }
    let started = std::time::Instant::now();
    let text = pinned_read(&args[1], &args[2], STATE_BUDGET)?;
    let learner = Learner::from_text(std::str::from_utf8(&text)?).map_err(|e| e.to_string())?;
    if learner.to_text().as_bytes() != text.as_slice() {
        return Err("a state that does not read and write back byte for byte".into());
    }
    let out = Path::new(&args[3]);
    if out.exists() {
        return Err("a founded state's path that exists".into());
    }
    let founded = learner.with_pump().map_err(|e| e.to_string())?;
    let (field, from) = learner.field.with_pump().map_err(|e| e.to_string())?;
    if field != founded.field {
        return Err("the learner's founding and the field's differ".into());
    }
    let old_d = learner.field.declaration;
    let (old_m, new_m) = (learner.field.material_len(), founded.field.material_len());
    let (old_fine, new_fine) = (learner.field.theta.len(), founded.field.theta.len());
    let (a, b) = (learner.to_text(), founded.to_text());
    let (la, lb): (Vec<&str>, Vec<&str>) = (a.lines().collect(), b.lines().collect());
    if la.len() != lb.len() {
        return Err(format!("a founding that wrote {} lines for {}", lb.len(), la.len()).into());
    }
    // Every standing word at its mapped place; the new words zero, or (`opened`) at most two values.
    let mapped = |wx: &[&str], wy: &[&str], opened: bool| -> bool {
        let mut fresh = std::collections::BTreeSet::new();
        let kept = wy.iter().enumerate().all(|(n, w)| match from[n] {
            Some(o) => o < wx.len() && *w == wx[o],
            None => {
                fresh.insert(*w);
                opened || *w == "0"
            }
        });
        kept && fresh.len() <= 2
    };
    let mut judged = [0usize; 4];
    for (k, (x, y)) in la.iter().zip(&lb).enumerate() {
        let (wx, wy): (Vec<&str>, Vec<&str>) = (x.split(' ').collect(), y.split(' ').collect());
        let verdict = if x == y {
            judged[0] += 1;
            "equal".to_string()
        } else if k == 1 && wy[0] == "hnn-field-v14p" && wx.len() >= 12 && wy.len() == 21 && wx[1..12] == wy[1..12] && wy[20] == "1" && founded.field.declaration == (holonics_engine::field::Declaration { pump: true, ..old_d }) {
            judged[1] += 1;
            format!("declaration {} to {}", wx[0], wy[0])
        } else if wx.len() == old_fine && wy.len() == new_fine && mapped(&wx, &wy, false) {
            judged[2] += 1;
            format!("fine material {old_fine} words to {new_fine}")
        } else if wx.len() == old_m && wy.len() == new_m && mapped(&wx, &wy, true) {
            judged[3] += 1;
            format!("moments {old_m} words to {new_m}")
        } else {
            return Err(format!("line {k}: a change the pump's founding does not make").into());
        };
        println!("FOUND_PUMP_LINE k={k} {verdict}");
    }
    if judged[1] != 1 || judged[2] != 1 || judged[3] != 2 {
        return Err(format!("a founding whose lines were judged {judged:?}").into());
    }
    std::fs::write(out, b.as_bytes())?;
    println!("FOUND_PUMP lines={} equal={} material={old_m} founded_material={new_m} pump_entries={} ms={}", la.len(), judged[0], from.iter().filter(|o| o.is_none()).count(), started.elapsed().as_millis());
    Ok(())
}

/// [definition; the lead, November 21, the reach] **`found-friction STATE STATE_SHA OUT`**: the learner `STATE` whose heads carry a friction of
/// distance ([`Learner::with_friction`]: `ψ`, two a head, appended at zero, so every face and every standing covector is the source's),
/// written to `OUT`. Before it writes, every line is judged (`FOUND_FRICTION_LINE`): the fine field's declaration only its head line's friction
/// (read back as the source's with the friction on, the eleven counts kept); the fine field's material, the moments and the carried
/// remainders keep every standing word at the place the founding's map gives it, the new words zero; the parts line, where the learner has
/// one, the source's with the friction's octave, zero, appended; every other line equal. Anything else is refused and nothing is written.
/// Reads no realization: that every face is kept is read on the card by the line's own read of the founded state.
pub fn found_friction(args: &[String]) -> Result<()> {
    // [the lead, November 21, the reach §6] With the word `gate`, the friction read from the receivers' state is founded too
    // ([`Learner::with_friction_gate`]), on a learner with the friction or without it.
    let gate = args.len() == 5 && args[4] == "gate";
    if args.len() != 4 && !gate {
        return Err("found-friction STATE STATE_SHA OUT [gate]".into());
    }
    let started = std::time::Instant::now();
    let text = pinned_read(&args[1], &args[2], STATE_BUDGET)?;
    let learner = Learner::from_text(std::str::from_utf8(&text)?).map_err(|e| e.to_string())?;
    if learner.to_text().as_bytes() != text.as_slice() {
        return Err("a state that does not read and write back byte for byte".into());
    }
    let out = Path::new(&args[3]);
    if out.exists() {
        return Err("a founded state's path that exists".into());
    }
    let had = learner.field.declaration.friction;
    let base = if had { learner.clone() } else { learner.with_friction().map_err(|e| e.to_string())? };
    let founded = if gate { base.with_friction_gate().map_err(|e| e.to_string())? } else { base.clone() };
    if !gate && had {
        return Err("a learner that has the friction founds only its gate (the word `gate`)".into());
    }
    let (field, from) = {
        let (f1, from1): (holonics_engine::field::Constitution, Vec<Option<usize>>) = if had { (learner.field.clone(), (0..learner.field.material_len()).map(Some).collect()) } else { learner.field.with_friction().map_err(|e| e.to_string())? };
        if gate {
            let (f2, from2) = f1.with_friction_gate().map_err(|e| e.to_string())?;
            (f2, from2.iter().map(|o| o.and_then(|i| from1[i])).collect::<Vec<_>>())
        } else {
            (f1, from1)
        }
    };
    if field != founded.field {
        return Err("the learner's founding and the field's differ".into());
    }
    let old_d = learner.field.declaration;
    let (old_m, new_m) = (learner.field.material_len(), founded.field.material_len());
    let (old_fine, new_fine) = (learner.field.theta.len(), founded.field.theta.len());
    let (a, b) = (learner.to_text(), founded.to_text());
    let (la, lb): (Vec<&str>, Vec<&str>) = (a.lines().collect(), b.lines().collect());
    if la.len() != lb.len() {
        return Err(format!("a founding that wrote {} lines for {}", lb.len(), la.len()).into());
    }
    let mapped = |wx: &[&str], wy: &[&str], skip: usize| -> bool { wy.iter().enumerate().all(|(n, w)| if n < skip { wx.get(n) == Some(w) } else { match from[n - skip] { Some(o) => o + skip < wx.len() && *w == wx[o + skip], None => *w == "0" } }) };
    let mut judged = [0usize; 5];
    for (k, (x, y)) in la.iter().zip(&lb).enumerate() {
        let (wx, wy): (Vec<&str>, Vec<&str>) = (x.split(' ').collect(), y.split(' ').collect());
        let verdict = if x == y {
            judged[0] += 1;
            "equal".to_string()
        } else if k == 1 && wy[0] == "hnn-field-v14r" && wx.len() >= 12 && wy.len() == 23 && wx[1..12] == wy[1..12] && wy[22] == if gate { "2" } else { "1" } && founded.field.declaration == (holonics_engine::field::Declaration { friction: true, friction_gate: gate, ..old_d }) {
            judged[1] += 1;
            format!("declaration {} to {}", wx[0], wy[0])
        } else if wx.len() == old_fine && wy.len() == new_fine && mapped(&wx, &wy, 0) {
            judged[2] += 1;
            format!("fine material {old_fine} words to {new_fine}")
        } else if wx.len() == old_m && wy.len() == new_m && mapped(&wx, &wy, 0) {
            judged[3] += 1;
            format!("moments {old_m} words to {new_m}")
        } else if wx[0] == "remainder" && wx.len() == old_m + 1 && wy.len() == new_m + 1 && mapped(&wx, &wy, 1) {
            judged[3] += 1;
            "remainders".to_string()
        } else if wx[0] == "parts" && wy[0] == "parts" && wy.len() == wx.len() + 1 && wy[..wx.len()] == wx[..] && wy[wx.len()] == "0" {
            judged[4] += 1;
            "parts, the friction's octave appended at zero".to_string()
        } else {
            return Err(format!("line {k}: a change the friction's founding does not make").into());
        };
        println!("FOUND_FRICTION_LINE k={k} {verdict}");
    }
    let moments = 2 + usize::from(learner.remainder.is_some());
    if judged[1] != 1 || judged[2] != 1 || judged[3] != moments || (learner.rate_parts.is_some() && !had && judged[4] != 1) || (had && judged[4] != 0) {
        return Err(format!("a founding whose lines were judged {judged:?}").into());
    }
    std::fs::write(out, b.as_bytes())?;
    println!("FOUND_FRICTION gate={gate} lines={} equal={} material={old_m} founded_material={new_m} friction_entries={} ms={}", la.len(), judged[0], from.iter().filter(|o| o.is_none()).count(), started.elapsed().as_millis());
    Ok(())
}

/// A state's text with its pass line replaced by `pass`'s, every other line byte for byte: the written text, its count of lines and the one
/// line that differs (counted from 1), read back and checked (its field the source's, its count of stretches kept). Refused where any other
/// line would differ. The one tool under [`next_pass`] and [`own_states`].
fn with_pass(text: &str, learner: &Learner, pass: StorePass) -> Result<(String, usize, usize)> {
    let stretches = pass.stretches;
    let mut next = learner.clone();
    next.pass = Some(pass);
    let written = next.to_text();
    let (old_lines, new_lines): (Vec<&str>, Vec<&str>) = (text.lines().collect(), written.lines().collect());
    if old_lines.len() != new_lines.len() {
        return Err("a written pass whose state has a different count of lines".into());
    }
    let differing: Vec<usize> = (0..old_lines.len()).filter(|&i| old_lines[i] != new_lines[i]).collect();
    // [the lead, November 25] The pass's own lines after it (its slices' tensions, clocks, walk and trail, one a slice) move with it: a pass
    // set afresh sets each slice's afresh. Until that day only the pass line could differ, which refused a join of any state with a walk.
    let own = |l: &str| ["pass ", "tension ", "clock ", "walk ", "trail "].iter().any(|p| l.starts_with(p)) || l == "joined";
    if differing.is_empty() || !old_lines[differing[0]].starts_with("pass ") || differing.iter().any(|&i| !own(old_lines[i]) || !own(new_lines[i])) {
        return Err(format!("a written pass that changes lines other than the pass's own ({:?})", differing).into());
    }
    let back = Learner::from_text(&written).map_err(|e| e.to_string())?;
    if back.pass.as_ref().map(|p| p.stretches) != Some(stretches) || back.field != learner.field || back.pass != next.pass {
        return Err("a written pass whose state does not read back as the source's field, count and pass".into());
    }
    Ok((written, old_lines.len(), differing[0] + 1))
}

/// [definition; the lead, November 25, Fable's construction] **A section's consecutive stretches of a slice joined into one passage**: in
/// the order drawn, each stretch read by two streams joins the open passage of its slice where the last stretch joined did not end its
/// piece (so the two follow each other in the slice's text), both are read alike (the same words and both compared with targets or
/// neither), and the passage, staged as its two streams, stays within `reach` sites and the section's bound of pairs (`pairs`, the bound a
/// stretch is drawn under); its first place is then a stretch start ([`holonics_engine::field::Region::stretches`]). Every other region
/// stands as drawn. Returns the regions, each one's slice and the places each compares.
/// [the lead, November 25] Why the pairs: the card holds a region's rows whole (a receiver's row is its region's sites long, a head each), so a
/// passage joined to 2,590 places, staged as 5,180 sites, asked 14.7 GB of the card's 10.9 (W119j's first section); within the bound each
/// region is one the card already holds; and the card's resident skins hold a distance up to the reach between any two of a region's sites,
/// so a strand staged past the reach outruns them (W119j's second section, a passage of 1,975 places staged as 3,950 sites).
pub(crate) fn join_stretches(regions: Vec<OwnedRegion>, slices: &[usize], done: &[bool], counted: &[usize], reach: usize, pairs: u64, whole: bool) -> (Vec<OwnedRegion>, Vec<usize>, Vec<usize>) {
    let mut out: Vec<OwnedRegion> = Vec::with_capacity(regions.len());
    let mut out_slices: Vec<usize> = Vec::with_capacity(regions.len());
    let mut out_counted: Vec<usize> = Vec::with_capacity(regions.len());
    let mut open: std::collections::HashMap<usize, usize> = std::collections::HashMap::new();
    for (((region, &slice), &ends), &places) in regions.into_iter().zip(slices).zip(done).zip(counted) {
        let joins = open.get(&slice).copied().filter(|&k| {
            let j = &out[k];
            let n = j.classes.len() + region.classes.len();
            region.strand && j.strand && (j.past, j.second, j.targets.is_some()) == (region.past, region.second, region.targets.is_some()) && 2 * n <= reach && ((2 * n) as u64).pow(2) <= pairs
        });
        match joins {
            Some(k) => {
                // A joined stretch's places are compared as before, and its first place too: it now has a place before it.
                out_counted[k] += places + 1;
                let j = &mut out[k];
                // Heard whole ([`StorePass::joined_whole`]), the passage keeps no cut between its stretches.
                if !whole {
                    j.stretches.push(j.classes.len());
                }
                j.classes.extend_from_slice(&region.classes);
                j.unresolved.extend_from_slice(&region.unresolved);
                if let (Some(t), Some(rt)) = (j.targets.as_mut(), region.targets.as_ref()) {
                    t.extend_from_slice(rt);
                }
            }
            None => {
                if region.strand {
                    open.insert(slice, out.len());
                }
                out.push(region);
                out_slices.push(slice);
                out_counted.push(places);
            }
        }
        if ends {
            open.remove(&slice);
        }
    }
    (out, out_slices, out_counted)
}

/// A pass's slices as `NAME:PIECE:TAKEN`, joined by commas.
/// [definition; the lead, November 21; drawn out of `train-store` on November 22 so the store's tension read meets the same terrain] **A
/// section's terrain** ([`holonics_engine::field::PassTerrain`]): as many regions of `records` records of one kind (or of a count drawn a
/// region, [`holonics_engine::field::PassTerrain::drawn`]) as the terrain's share of the section's sites holds, every expression known and every answer and its line feed open (read by two streams where the terrain says
/// so), a region's kind turning with the terrain's count of records; the count moves in `pass`.
#[derive(Default)]
pub(crate) struct TerrainSection {
    pub(crate) regions: Vec<(OwnedRegion, usize)>,
    /// Each region's last record's first place and the terrain's count of records met before its first (its key), beside `regions`.
    pub(crate) last: Vec<(usize, u64)>,
    /// Each region's kind, beside `regions`: the arithmetic world's kinds first, then the sentence world's (a ruler's read of a world's
    /// own regions, `read-world-covectors`).
    pub(crate) kinds: Vec<usize>,
    pub(crate) budget: u64,
    pub(crate) sites: u64,
    pub(crate) pairs: u64,
    pub(crate) count: usize,
    pub(crate) records: u64,
    /// Where the terrain holds one tension a world ([`holonics_engine::field::PassTerrain::worlds`]), the count of the arithmetic world's
    /// regions, laid first; every region otherwise.
    pub(crate) arith_regions: usize,
    /// Each region's answers, beside `regions`: the places its world's law fixes (an answer's places and its line feed), each as its
    /// count among the region's compared places, in order ([`holonics_engine::field::PassTerrain::answers`]: where a tension is read).
    pub(crate) answers: Vec<Vec<usize>>,
}

pub(crate) fn terrain_section(pass: &mut StorePass, codec: &Codec, seed: u64) -> Result<TerrainSection> {
    let mut out = TerrainSection::default();
    let Some(t) = pass.terrain.clone() else { return Ok(out) };
    let (arith, sentence_kinds) = (crate::world::KINDS.len(), crate::sentences::KINDS.len());
    // [the lead, November 30] The code world's kinds stand after the arithmetic world's and the sentence world's (`PassTerrain::code`).
    let code_at = arith + if t.sentences { sentence_kinds } else { 0 };
    let code_kinds = if t.code { crate::code::KINDS.len() } else { 0 };
    let (past, second) = (pass.past, pass.second);
    // A region of `kind` whose first record is the terrain's `met`th: the region, its compared places, its last record's first place,
    // its answers among its compared places and its count of records.
    // [the run-time thread, November 30] Where the terrain's count is drawn (`PassTerrain::drawn`) the region's count of records is drawn
    // at its first record's key; undrawn it is `records`, as before.
    let region_of = |kind: usize, met: u64| -> Result<(OwnedRegion, usize, usize, Vec<usize>, u64)> {
        let records = t.region_records(seed, met);
        let (mut classes, mut open, mut counted, mut last_start) = (Vec::new(), Vec::new(), 0usize, 0usize);
        // [the lead, December 2] each record's answer is an act ([`holonics_engine::field::Region::acts`]): its places with its line feed
        let mut acts: Vec<(usize, usize, usize)> = Vec::new();
        for r in 0..records {
            last_start = classes.len();
            let (expression, answered) = match kind.checked_sub(arith) {
                // [the lead, November 30] the code world's records where the terrain is declared `code`
                Some(_) if t.code && kind >= code_at => crate::code::record(kind - code_at, seed ^ (met + r)),
                Some(s) => crate::sentences::record(s, seed ^ (met + r)),
                // [the lead, November 30] the cross world's records where the terrain is declared `cross` (`PassTerrain::cross`)
                // [the lead, November 30] the cross world with its held pair shown where the terrain is declared `cross shown`
                // [the lead, November 30] the cross world with mixed lines where the terrain is declared `cross … mixed`
                // [the formal thread's G62] moves at every length
                None if t.cross && t.lengths => crate::world::cross_record_lengths(kind, seed ^ (met + r), t.shown, t.mixed, !t.unmarked),
                None if t.cross && t.mixed && t.unmarked => crate::world::cross_record_mixed_unmarked(kind, seed ^ (met + r), t.shown),
                None if t.cross && t.mixed => crate::world::cross_record_mixed(kind, seed ^ (met + r), t.shown),
                None if t.cross && t.shown => crate::world::cross_record_shown(kind, seed ^ (met + r)),
                None if t.cross => crate::world::cross_record(kind, seed ^ (met + r)),
                // [the lead, November 30] products in every arithmetic region where the terrain is declared `products`
                None if t.products => crate::world::product_record(kind, seed ^ (met + r)),
                // [the lead, November 30] the wide products' world where the terrain is declared `wide` (`PassTerrain::wide`)
                None if t.wide => crate::world::wide_record(kind, seed ^ (met + r)),
                None => crate::world::record(kind, seed ^ (met + r)),
            };
            // [the formal thread's V1] a product's record as the rules world's where the terrain is `rules`: the table and the product as its
            // expression, the worked chain in the draw's radix as its answer
            // [the formal thread, December 3] a product's record as the table world's where the terrain is `tables`
            // (`PassTerrain::tables`): the table of letters drawn at the record's key and its expressions as its expression, the last
            // question's chain as its answer; beside `rules` the rules world's record stands at an even key and the table world's at an odd
            // [the lead, December 3, the geometry record §7] beside `worked` the rules world's record stands at an even key and the plain
            // product with its worked chain at an odd key (`PassTerrain::rules`)
            let (product, key) = (t.cross && kind < arith && crate::world::KINDS[kind % crate::world::KINDS.len()] == "product", seed ^ (met + r));
            let ruled = product && t.rules && !(t.tables && key & 1 == 1) && !(t.worked && key & 1 == 1);
            let (expression, answered) = if product && t.tables && (!t.rules || key & 1 == 1) {
                crate::world::table_record(key, false)
            } else if ruled {
                let (passage, chain, _) = crate::world::rules_record(key, false);
                (passage, chain)
            } else {
                (expression, answered)
            };
            // [Brandon's lens of 18:12 UTC, the unfolding] a product's answer as the chain of its states where the terrain is `unfolded`
            let answered = match (t.unfolded && kind < arith && t.cross).then(|| crate::world::unfolded(&expression)).flatten() {
                Some(chain) => chain,
                None => answered,
            };
            // [the formal thread's worked chain] a product's answer as its worked chain where the terrain is `worked`
            let answered = match (t.worked && kind < arith && t.cross && !ruled).then(|| crate::world::worked(&expression)).flatten() {
                Some(chain) => chain,
                None => answered,
            };
            // [the lead, December 3, the Opus lead's order of 18:55 UTC (the binary diet)] a sum's, a difference's or a product's record
            // as the binary world's at one key in four (`world::binary_at`) where the terrain is `binary` (`PassTerrain::binary`): its
            // operands in radix two and its worked chain as its answer
            let binary = (t.binary && t.cross && kind < arith && crate::world::binary_at(key))
                .then(|| match crate::world::KINDS[kind % crate::world::KINDS.len()] {
                    "sum" => Some(b'+'),
                    "difference" => Some(b'-'),
                    "product" => Some(b'*'),
                    _ => None,
                })
                .flatten();
            let (expression, answered) = match binary {
                Some(op) => crate::world::binary_record(key, false, Some(op)),
                None => (expression, answered),
            };
            // [the lead, November 30] A plain sentence record is its expression, a space, its answer and a full stop
            // (`PassTerrain::plain`); every other record its expression, ` = `, its answer.
            let plain = t.plain && kind >= arith && kind < code_at;
            // [the lead, November 30] a code record is its prompt and expression, a line feed, the printed value
            let coded = t.code && kind >= code_at;
            let mut known = expression;
            // a plain sentence opens with a capital, as her prose opens a line (its first byte coded 8.3 bits lowercase, the lead's
            // premise read of November 30)
            if plain {
                if let Some(c) = known.first_mut() {
                    c.make_ascii_uppercase();
                }
            }
            known.extend_from_slice(if plain { b" " } else if coded { b"\n" } else { b" = " });
            let mut answered = answered;
            if plain {
                answered.push(b'.');
            }
            answered.push(b'\n');
            let (k, a) = (codec.encode(&known)?, codec.encode(&answered)?);
            // [the lead, December 2] the record's expression is its question
            let question = classes.len();
            // [definition; the lead, November 21] In the writer's state every record but the last is known whole, and the last one's
            // answer is open from a keyed place to its line feed (`PassTerrain::suffix`).
            let from = match (t.suffix, r + 1 == records) {
                (false, _) => 0,
                (true, false) => a.len(),
                (true, true) => usize::try_from(crate::world::mix(seed ^ (met + r) ^ 0x7375_6666_6978) % a.len() as u64).unwrap_or(0),
            };
            open.extend(std::iter::repeat_n(false, k.len() + from));
            open.extend(std::iter::repeat_n(true, a.len() - from));
            counted += a.len() - from;
            classes.extend(k);
            acts.push((question, classes.len(), classes.len() + a.len()));
            classes.extend(a);
        }
        // [definition; the lead, November 21] Read by two streams (`PassTerrain::strand`): every site known, every place past the
        // first compared at its own frontier, as the pass reads its frontier.
        let (region, answers) = if t.strand && kind >= arith && kind < code_at && !t.plain {
            // [definition; the lead, November 29 22:40 UTC] A sentence region read by two streams compares its answers' places alone: the
            // expressions stand known, so they condition the answers and the answers' covector runs back through them, and their words
            // train nothing. Why: with every place compared, the sentence world's 60-word language, about 17% of a section's text, moved
            // the entries her prose shares, and her cut-row code rose +0.037 nats a place in 200 sections (the record of November 28 §22).
            let targets: Vec<usize> = classes.iter().zip(&open).enumerate().map(|(i, (&c, &o))| if o && i > 0 { c } else { holonics_engine::field::UNCOMPARED }).collect();
            counted = targets.iter().filter(|&&t| t != holonics_engine::field::UNCOMPARED).count();
            (OwnedRegion { strand: true, past, second, targets: Some(targets), acts, ..OwnedRegion::plain(classes, vec![false; open.len()]) }, (0..counted).collect())
        } else if t.strand {
            counted = classes.len() - 1;
            // every place past the first is compared, so place `i` is the `i − 1`th of them
            let answers = open.iter().enumerate().skip(1).filter(|&(_, &o)| o).map(|(i, _)| i - 1).collect();
            (OwnedRegion { strand: true, past, second, acts, ..OwnedRegion::plain(classes, vec![false; open.len()]) }, answers)
        } else {
            (OwnedRegion::plain(classes, open), (0..counted).collect())
        };
        Ok((region, counted, last_start, answers, records))
    };
    if let Some(mut kinds) = t.kinds.clone() {
        // [definition; the run-time thread's law of November 30 05:27 UTC, its schedule rebuilt at 06:50 UTC] One tension a kind
        // (`PassTerrain::kinds`): the terrain's share is granted among the kinds by their weights, the kind whose turn it is first
        // brought to its region's sites (`TerrainKinds::grant`); the turn's region is laid first where its kind is owed it, then a
        // region of the kind owed the most while one is owed its region. A kind that is not owed its next region is done for the
        // section and keeps what it is owed; one the section's bounds refuse keeps under that region's sites, since what a bound
        // refuses is not carried. A world's records are keyed by its own count where the terrain holds one a world, by the terrain's
        // otherwise.
        let streams: Vec<usize> = if t.worlds.is_some() { vec![arith, sentence_kinds] } else { vec![code_at + code_kinds] };
        let weights = kinds.weights(&streams).ok_or("a terrain whose kinds are not its worlds' kinds: found them again (set-terrain-kinds)")?;
        let share = t.share(pass.sites);
        out.budget = share + kinds.owed.iter().sum::<u64>();
        let (mut met, mut met_sentences) = (t.met, t.worlds.map(|w| w.1));
        let (turn, mut open, mut first) = (kinds.turn_kind(), vec![true; kinds.codes.len()], true);
        loop {
            let kind = if first {
                turn
            } else {
                match kinds.most_owed(&open) {
                    Some(k) => k,
                    None => break,
                }
            };
            let own = met_sentences.filter(|_| kind >= arith);
            let (region, counted, last_start, answers, records) = region_of(kind, own.unwrap_or(met))?;
            let n = region.classes.len() as u64;
            if first {
                kinds.grant(share, n, &weights);
            }
            let bound = out.sites + n > pass.sites || out.pairs + n * n > pass.pairs;
            if bound || kinds.owed[kind] < n {
                if bound {
                    kinds.owed[kind] = kinds.owed[kind].min(n.saturating_sub(1));
                }
                (open[kind], first) = (false, false);
                continue;
            }
            kinds.owed[kind] -= n;
            if first {
                (kinds.turn, first) = (kinds.turn + 1, false);
            }
            (out.pairs, out.sites) = (out.pairs + n * n, out.sites + n);
            out.regions.push((region, counted));
            out.last.push((last_start, own.unwrap_or(met)));
            out.kinds.push(kind);
            out.answers.push(answers);
            match own {
                Some(m) => met_sentences = Some(m + records),
                None => met += records,
            }
            (out.count, out.records) = (out.count + 1, out.records + records);
            out.arith_regions += usize::from(kind < arith);
        }
        if let Some(t) = pass.terrain.as_mut() {
            t.met = met;
            if let (Some(w), Some(m)) = (t.worlds.as_mut(), met_sentences) {
                w.1 = m;
            }
            t.kinds = Some(kinds);
        }
        return Ok(out);
    }
    out.budget = t.share(pass.sites);
    // [the run-time thread's law of November 30 02:36 UTC] With one tension a world (`PassTerrain::worlds`) each world draws its regions
    // in its own turn of kinds up to its own share, the arithmetic world's first; with one tension the kinds turn over both worlds.
    let plans: Vec<(u64, u64, usize, usize)> = match t.worlds {
        Some((_, met_s)) => {
            let (ba, bs) = t.world_shares(pass.sites);
            vec![(ba, t.met, 0, arith), (bs, met_s, arith, sentence_kinds)]
        }
        None => vec![(out.budget, t.met, 0, code_at + code_kinds)],
    };
    let mut mets = Vec::with_capacity(plans.len());
    for (world_at, &(world_budget, met_open, offset, kinds)) in plans.iter().enumerate() {
        let mut met = met_open;
        let cap = out.sites + world_budget;
        loop {
            // [the lead, November 29] With the word `sentences` the kinds turn over the arithmetic world's and then the sentence world's.
            // [the run-time thread, November 30] Where the terrain's count is drawn (`PassTerrain::drawn`) the region's kind is drawn at
            // its first record's key; undrawn it is the regions' turn, as before.
            let kind = offset + usize::try_from(t.region_kind(seed, met, kinds as u64)).unwrap_or(0);
            let (region, counted, last_start, answers, records) = region_of(kind, met)?;
            let n = region.classes.len() as u64;
            if out.sites + n > cap || out.pairs + n * n > pass.pairs {
                break;
            }
            (out.pairs, out.sites) = (out.pairs + n * n, out.sites + n);
            out.regions.push((region, counted));
            out.last.push((last_start, met));
            out.kinds.push(kind);
            out.answers.push(answers);
            (met, out.count, out.records) = (met + records, out.count + 1, out.records + records);
        }
        if world_at == 0 {
            out.arith_regions = out.count;
        }
        mets.push(met);
    }
    if let Some(t) = pass.terrain.as_mut() {
        t.met = mets[0];
        if let (Some(w), Some(&m)) = (t.worlds.as_mut(), mets.get(1)) {
            w.1 = m;
        }
    }
    Ok(out)
}

fn slices_text(pass: &StorePass) -> String {
    pass.slices.iter().map(|s| format!("{}:{}:{}", s.name, s.piece, s.taken)).collect::<Vec<_>>().join(",")
}

/// [definition; agent-inferred, November 13] `next-pass STATE STATE_SHA OUT`: **a state's next pass over its role**: the state with its pass line's
/// slices set back to their first piece (piece, cursor and places taken zero), its count of stretches kept, so the next pass's cuts and masks
/// are drawn afresh from the key stream (a stretch's length and mask are keyed by that count, [`Cut::next`]) over the same documents, and
/// every other line of the state byte for byte. Refused where the state's pass has not ended (a slice short of its last piece). The written state
/// is read back and checked: its every line but the pass line equal to the source's. Why: the line's first pass over the store's training
/// documents ended at lap 6 (November 13), and a second pass is the same law over the same passage at new states.
pub fn next_pass(args: &[String]) -> Result<()> {
    if args.len() != 4 {
        return Err("next-pass STATE STATE_SHA OUT".into());
    }
    let text = String::from_utf8(pinned_read(&args[1], &args[2], STATE_BUDGET)?)?;
    let out = Path::new(&args[3]);
    if out.exists() {
        return Err(format!("{} exists", out.display()).into());
    }
    let learner = Learner::from_text(&text).map_err(|e| e.to_string())?;
    let before = learner.pass.clone().ok_or("a state with no pass line")?;
    let mut pass = before.clone();
    for slice in &mut pass.slices {
        (slice.piece, slice.cursor, slice.taken) = (0, 0, 0);
    }
    let after = slices_text(&pass);
    let (written, lines, differing) = with_pass(&text, &learner, pass)?;
    std::fs::write(out, &written)?;
    println!("NEXT_PASS stretches={} before={} after={after} lines={lines} differing_line={differing}", before.stretches, slices_text(&before));
    Ok(())
}

/// [definition; agent-inferred, November 16, the theory thread's Build A] `join-store STATE STATE_SHA STORE STORE_SHA OUT`: **a state's pass
/// joined to a grown store**: the state with its pass line set to the store `STORE` (`STORE_SHA` its `STORE.tsv`'s), its slices those of the
/// store's role in the store's order, every slice at its first piece (piece, cursor and places taken zero), its count of stretches kept, and every
/// other line of the state byte for byte (read back and checked, as [`next_pass`]). Refused where the state's slices are not the first of the
/// grown store's, in order. A store with the state's slices and no more is a redrawn store (`tools/store_dwell.py`: named slices held K
/// times, so their quotas grow and nothing else changes) and joins at a new pass for the same reason (the lead, November 23: the dwell read
/// alone forgot the old registers by 0.13 to 0.29 nats a place in one lap, and its share is read mixed from the first section). Why at a new pass: the cut draws the slice whose places taken stand least against its
/// quota ([`holonics_engine::passage::Cut::next`]), so a slice joined in the middle of a pass is drawn alone until it reaches the others' share,
/// or, set to their share, is drawn alone once theirs end: on November 16 the line stood at 0.609 of its pass, and either join would have run
/// some five laps on the joined slices alone. Joined at a new pass, every slice is drawn at its quota from the first section, and the pass ends
/// for all of them together. What the old slices had left of their pass is read on the next one, the same law over the same passage.
/// [the lead, November 25, the wave slice] `join-store STATE STATE_SHA STORE STORE_SHA OUT UNITS UNITS_SHA CODEC CODEC_SHA CODEC_OUT`: the
/// same join, with the letters the grown store holds and the codec lacks grown as the crossing grows them: every octet some slice of the
/// store holds and the codec does not takes a class after the last (`Codec::extended`, written to `CODEC_OUT`), and the state takes as many
/// letters (`Learner::lettered`: each fresh class's rows and rates at zero, its bias at the least standing one, every standing entry and the
/// lattice, grains and remainders kept), so the joined state reads every standing class as it stood and differs from its source by the
/// letters and the pass alone.
pub fn join_store(args: &[String]) -> Result<()> {
    if args.len() != 6 && args.len() != 11 {
        return Err("join-store STATE STATE_SHA STORE STORE_SHA OUT [UNITS UNITS_SHA CODEC CODEC_SHA CODEC_OUT]".into());
    }
    let text = String::from_utf8(pinned_read(&args[1], &args[2], STATE_BUDGET)?)?;
    let store = Path::new(&args[3]);
    let counts = store_counts(std::str::from_utf8(&pinned_read(&store.join("STORE.tsv").to_string_lossy(), &args[4], READ_BUDGET as usize)?)?)?;
    let out = Path::new(&args[5]);
    if out.exists() {
        return Err(format!("{} exists", out.display()).into());
    }
    let mut learner = Learner::from_text(&text).map_err(|e| e.to_string())?;
    // The letters the grown store holds and the codec lacks, grown as the crossing grows them.
    let mut grown_text: Option<String> = None;
    if args.len() == 11 {
        let units = units_of(&args[6], &args[7])?;
        let codec = Codec::from_text(&String::from_utf8(pinned_read(&args[8], &args[9], READ_BUDGET as usize)?)?, units)?;
        let codec_out = Path::new(&args[10]);
        if codec_out.exists() {
            return Err(format!("{} exists", codec_out.display()).into());
        }
        if learner.field.declaration.alphabet != codec.alphabet() {
            return Err("a state whose alphabet is not its codec's".into());
        }
        let bytes = bytes_held(store)?;
        let standing: Vec<bool> = (0..256usize).map(|b| codec.encode(&[b as u8]).is_ok()).collect();
        let fresh: Vec<u32> = (0..256u32).filter(|&b| bytes[b as usize] && !standing[b as usize]).collect();
        let grown = codec.extended(&fresh)?;
        learner = learner.lettered(fresh.len()).map_err(|e| e.to_string())?;
        println!("JOIN_LETTERS fresh={} octets={} alphabet={} void={} material={}", fresh.len(), fresh.iter().map(|b| format!("{b:02X}")).collect::<Vec<_>>().join(","), grown.alphabet(), grown.void(), learner.field.material_len());
        std::fs::write(codec_out, grown.to_text())?;
        grown_text = Some(learner.to_text());
    }
    let text = grown_text.unwrap_or(text);
    let before = learner.pass.clone().ok_or("a state with no pass line")?;
    let names = role_names(&counts, &before.role);
    let held: Vec<&str> = before.slices.iter().map(|s| s.name.as_str()).collect();
    if names.len() < held.len() || names[..held.len()] != held[..] {
        return Err(format!("a store whose {} slices ({}) do not extend the state's ({})", before.role, names.join(","), held.join(",")).into());
    }
    let mut pass = before.clone();
    pass.store = args[4].clone();
    pass.slices = names.iter().map(|n| PassSlice { name: n.to_string(), piece: 0, cursor: 0, taken: 0 }).collect();
    // A pass held by its slices' tensions reads its new slices afresh: one reading a slice, none yet.
    pass.slice_tension = pass.slice_tension.as_ref().map(|_| vec![0; names.len()]);
    pass.slice_clock = pass.slice_tension.as_ref().map(|_| vec![0; names.len()]);
    pass.slice_walk = pass.slice_walk.as_ref().map(|_| vec![0; names.len()]);
    pass.slice_trail = pass.slice_trail.as_ref().map(|_| (vec![0; names.len()], vec![0; names.len()]));
    let after = slices_text(&pass);
    let (written, lines, differing) = with_pass(&text, &learner, pass)?;
    std::fs::write(out, &written)?;
    println!(
        "JOIN_STORE stretches={} store_before={} store_after={} before={} after={after} lines={lines} differing_line={differing}",
        before.stretches,
        before.store,
        args[4],
        slices_text(&before)
    );
    Ok(())
}

/// [definition; agent-inferred, the lead, November 16] `move-store STATE STATE_SHA STORE STORE_SHA SLICE OUT`: **a state's pass moved to a
/// store whose slice `SLICE` was redrawn**: the state with its pass line's store set to `STORE` (`STORE_SHA` its `STORE.tsv`'s), the same
/// slices in the same order, every other slice's place kept, and `SLICE` set to the start of the first piece that begins at or past the
/// places the pass has taken of it (its cursor zero, its places taken kept), so the slice goes on at the share of its octets it stood at
/// and ends its pass with the others; every other line of the state byte for byte (read back and checked, as [`next_pass`]). Refused where
/// the store's slices of the role are not the state's. Why not [`join_store`]: it adds slices at a new pass and sets every slice back to
/// its first piece; a slice redrawn at the same octets changes no quota, and its pieces' lengths alone change, so a kept cursor could
/// stand past its piece's places. Where the pass has taken more than the redrawn slice holds, the slice stands at its end.
pub fn move_store(args: &[String]) -> Result<()> {
    if args.len() != 7 {
        return Err("move-store STATE STATE_SHA STORE STORE_SHA SLICE OUT".into());
    }
    let text = String::from_utf8(pinned_read(&args[1], &args[2], STATE_BUDGET)?)?;
    let store = Path::new(&args[3]);
    let counts = store_counts(std::str::from_utf8(&pinned_read(&store.join("STORE.tsv").to_string_lossy(), &args[4], READ_BUDGET as usize)?)?)?;
    let out = Path::new(&args[6]);
    if out.exists() {
        return Err(format!("{} exists", out.display()).into());
    }
    let learner = Learner::from_text(&text).map_err(|e| e.to_string())?;
    let before = learner.pass.clone().ok_or("a state with no pass line")?;
    let names = role_names(&counts, &before.role);
    if before.slices.iter().map(|s| s.name.as_str()).ne(names.iter().copied()) {
        return Err(format!("a store whose {} slices ({}) are not the state's", before.role, names.join(",")).into());
    }
    let at = before.slices.iter().position(|s| s.name == args[5]).ok_or_else(|| format!("a pass with no slice {}", args[5]))?;
    let pieces = open_slice(store, &before.role, &args[5], &counts)?.pieces;
    let taken = before.slices[at].taken;
    let piece = pieces.partition_point(|p| p.offset < taken);
    let mut pass = before.clone();
    pass.store = args[4].clone();
    (pass.slices[at].piece, pass.slices[at].cursor) = (piece as u64, 0);
    let (written, lines, differing) = with_pass(&text, &learner, pass)?;
    std::fs::write(out, &written)?;
    println!(
        "MOVE_STORE stretches={} store_before={} store_after={} slice={} pieces={} taken={taken} piece_before={} cursor_before={} piece_after={piece} piece_offset={} lines={lines} differing_line={differing}",
        before.stretches,
        before.store,
        args[4],
        args[5],
        pieces.len(),
        before.slices[at].piece,
        before.slices[at].cursor,
        pieces.get(piece).map_or("end".to_string(), |p| p.offset.to_string())
    );
    Ok(())
}

/// [definition; agent-inferred, November 16, the theory thread's Build B] `set-world STATE STATE_SHA SLICE EVERY RECORDS RUN OUT`: **a world
/// joined to a state's pass** ([`holonics_engine::field::PassWorld`]): the state with its pass line's world clause set (one stretch in
/// `EVERY` of `SLICE` an act, its last `RECORDS` whole lines the prompt, `RUN` places released), its place in the pass kept, and every
/// other line byte for byte (read back and checked, as [`next_pass`]). Refused where the pass holds no slice `SLICE`. `RECORDS` zero is a draft
/// world (the lead, November 23; [`holonics_engine::field::PassWorld::records`]): the act is the stretch, its last `RUN` places drafted.
pub fn set_world(args: &[String]) -> Result<()> {
    if args.len() != 8 && args.len() != 9 {
        return Err("set-world STATE STATE_SHA SLICE EVERY RECORDS RUN OUT [REFINE]".into());
    }
    let text = String::from_utf8(pinned_read(&args[1], &args[2], STATE_BUDGET)?)?;
    let out = Path::new(&args[7]);
    if out.exists() {
        return Err(format!("{} exists", out.display()).into());
    }
    let learner = Learner::from_text(&text).map_err(|e| e.to_string())?;
    let before = learner.pass.clone().ok_or("a state with no pass line")?;
    if !before.slices.iter().any(|s| s.name == args[3]) && !(args[3] == TERRAIN_WORLD && before.terrain.is_some()) {
        return Err(format!("a pass with no slice {}", args[3]).into());
    }
    if args[3] == TERRAIN_WORLD && args[5] == "0" {
        return Err("the terrain's world answers her acts: RECORDS is one or more".into());
    }
    let refine = match args.get(8) { Some(r) => r.parse::<u64>().map_err(|_| "REFINE is a count")?, None => 0 };
    if refine > 1 && args[5] != "0" {
        return Err("REFINE is zero or one for a world of records (a draft world's is its count of passes)".into());
    }
    let world = holonics_engine::field::PassWorld { slice: args[3].clone(), every: positive(&args[4])? as u64, records: args[5].parse::<u64>().map_err(|_| "RECORDS is a count (zero: a draft world)")?, run: positive(&args[6])? as u64, refine };
    let pass = StorePass { world: Some(world), ..before.clone() };
    let line = pass.to_line();
    let (written, lines, differing) = with_pass(&text, &learner, pass)?;
    std::fs::write(out, &written)?;
    println!("SET_WORLD stretches={} lines={lines} differing_line={differing} pass_tail={}", before.stretches, line.rsplit(" world ").next().map_or(String::new(), |w| format!("world {w}")));
    Ok(())
}

/// [definition; the lead, November 21] `set-terrain STATE STATE_SHA RECORDS OUT [suffix|strand]`: **a terrain joined to a state's pass**
/// ([`holonics_engine::field::PassTerrain`]): the state with a terrain line after its pass line, `RECORDS` records of one kind a region, no
/// record met and no reading yet, every other line byte for byte (read back and checked). Refused on a state with no pass or one with a
/// terrain.
pub fn set_terrain(args: &[String]) -> Result<()> {
    if args.len() != 5 && args.len() != 6 {
        return Err("set-terrain STATE STATE_SHA RECORDS OUT [suffix|strand]".into());
    }
    let text = String::from_utf8(pinned_read(&args[1], &args[2], STATE_BUDGET)?)?;
    let out = Path::new(&args[4]);
    if out.exists() {
        return Err(format!("{} exists", out.display()).into());
    }
    let learner = Learner::from_text(&text).map_err(|e| e.to_string())?;
    let before = learner.pass.clone().ok_or("a state with no pass line")?;
    if before.terrain.is_some() {
        return Err("a state whose pass has a terrain".into());
    }
    let (suffix, strand) = match args.get(5).map(String::as_str) {
        None => (false, false),
        Some("suffix") => (true, false),
        Some("strand") if before.strand => (false, true),
        Some(_) => return Err("the opening word is `suffix`, `strand` (on a pass read by two streams) or nothing".into()),
    };
    let terrain = holonics_engine::field::PassTerrain { records: positive(&args[3])? as u64, met: 0, tension_world: 0, tension_passage: 0, suffix, strand, sentences: false, plain: false, worlds: None, drawn: false, kinds: None, answers: false, cross: false, wide: false, shown: false, products: false, mixed: false, unmarked: false, lengths: false, unfolded: false, worked: false, rules: false, tables: false, binary: false, code: false };
    let line = terrain.to_line();
    let mut next = learner.clone();
    next.pass = Some(StorePass { terrain: Some(terrain), ..before });
    let written = next.to_text();
    let pass_line = written.lines().position(|l| l.starts_with("pass ")).ok_or("a written state with no pass line")?;
    let mut expected: Vec<&str> = text.lines().collect();
    expected.insert(pass_line + 1, &line);
    if written.lines().collect::<Vec<_>>() != expected {
        return Err("a written terrain that changes a line other than its own".into());
    }
    let back = Learner::from_text(&written).map_err(|e| e.to_string())?;
    if back.field != learner.field || back.pass != next.pass {
        return Err("a written terrain whose state does not read back as the source's field and pass".into());
    }
    std::fs::write(out, &written)?;
    println!("SET_TERRAIN lines={} {line}", expected.len());
    Ok(())
}

/// [definition; [`holonics_engine::field::PassTerrain::kinds`]] **Each kind's code and places over a section's terrain regions**, the
/// regions the section's first (`read`: a region's kind and its answers among its compared places): with `answers` the comparison's own
/// code at each region's answers ([`holonics_engine::field::Receipt::final_places`], a region's places the `finals[r].1` after those
/// before it), otherwise the opening's code over the region's compared places, as the terrain's one tension reads it.
fn kind_codes(receipt: &holonics_engine::field::Receipt, read: &[(usize, Vec<usize>)], kinds: usize, answers: bool) -> Result<Vec<(i128, usize)>> {
    let mut sums = vec![(0i128, 0usize); kinds];
    let mut at = 0usize;
    for (r, (kind, own)) in read.iter().enumerate() {
        let sum = sums.get_mut(*kind).ok_or("a terrain region of a kind the terrain holds no tension for")?;
        if answers {
            let &(_, places) = receipt.finals.get(r).ok_or("a receipt with no code for a terrain region")?;
            let codes = receipt.final_places.get(at..at + places).ok_or("a receipt whose places end before a terrain region's")?;
            for &i in own {
                sum.0 += i128::from(*codes.get(i).ok_or("a terrain region's answer past its compared places")?);
            }
            sum.1 += own.len();
            at += places;
        } else if let Some(&(code, places)) = receipt.opening.get(r) {
            (sum.0, sum.1) = (sum.0 + i128::from(code), sum.1 + places);
        }
    }
    Ok(sums)
}

/// A code on `2^(−20)` bits over `places` places, in millionths of a bit a place (a tension's reading: the terrain's and the slices'),
/// a negative sum read as zero.
fn micro_a_place(code: i128, places: usize) -> u64 {
    u64::try_from(micro_signed(code.max(0), places)).unwrap_or(u64::MAX)
}

/// A code on `2^(−20)` bits in millionths of a bit, floored, a negative sum read as zero (what a kind's store is charged with).
fn micro_bits(code: i128) -> u128 {
    u128::try_from(micro_signed(code.max(0), 1)).unwrap_or(0)
}

/// A code on `2^(−20)` bits over `places`, in millionths of a bit a place, its sign kept (zero over no place).
fn micro_signed(code: i128, places: usize) -> i128 {
    if places == 0 { 0 } else { (code * 1_000_000) / ((places as i128) << 20) }
}

/// [definition; the lead, November 25, Brandon's 05:32Z and 06:14Z] `set-trail STATE STATE_SHA OUT`: **a state's slices read by their
/// trails** ([`holonics_engine::field::StorePass::slice_trail`]): the state with a `trail` line after its pass's lines, every trail and
/// look at zero (the pass's octaves for every slice until a reading charges one), every other line byte for byte (read back and checked).
/// Refused on a state with no pass or one whose pass already holds its trails.
pub fn set_trail(args: &[String]) -> Result<()> {
    if args.len() != 4 {
        return Err("set-trail STATE STATE_SHA OUT".into());
    }
    let text = String::from_utf8(pinned_read(&args[1], &args[2], STATE_BUDGET)?)?;
    let out = Path::new(&args[3]);
    if out.exists() {
        return Err(format!("{} exists", out.display()).into());
    }
    let learner = Learner::from_text(&text).map_err(|e| e.to_string())?;
    let before = learner.pass.clone().ok_or("a state with no pass line")?;
    if before.slice_trail.is_some() {
        return Err("a state whose pass already holds its trails".into());
    }
    let k = before.slices.len();
    let line = format!("trail {} looks {}", vec!["0"; k].join(" "), vec!["0"; k].join(" "));
    let mut next = learner.clone();
    let after = usize::from(before.terrain.is_some()) + usize::from(before.slice_tension.is_some()) + usize::from(before.slice_clock.is_some()) + usize::from(before.slice_walk.is_some());
    next.pass = Some(StorePass { slice_trail: Some((vec![0; k], vec![0; k])), ..before });
    let written = next.to_text();
    let pass_line = written.lines().position(|l| l.starts_with("pass ")).ok_or("a written state with no pass line")?;
    let mut expected: Vec<&str> = text.lines().collect();
    expected.insert(pass_line + 1 + after, &line);
    if written.lines().collect::<Vec<_>>() != expected {
        return Err("a written trail that changes a line other than its own".into());
    }
    let back = Learner::from_text(&written).map_err(|e| e.to_string())?;
    if back.field != learner.field || back.pass != next.pass {
        return Err("a written trail whose state does not read back as the source's field and pass".into());
    }
    std::fs::write(out, &written)?;
    println!("SET_TRAIL lines={} slices={k}", expected.len());
    Ok(())
}

/// [definition; the lead, November 25, Gemini Neon's audit relayed by Brandon] `set-walk STATE STATE_SHA OUT`: **a state's slices walked on
/// their golden strides from where each stands** ([`holonics_engine::field::StorePass::slice_walk`]): the state with a `walk` line after its
/// pass's lines, each slice's place the count of pieces it has finished (and the piece it is inside, which it finishes first), every other
/// line byte for byte (read back and checked). Refused on a state with no pass or one whose pass already walks.
/// [the lead, November 25, Fable's construction] `set-joined STATE STATE_SHA OUT`: the line's state with its pass reading a slice's
/// consecutive stretches as one passage ([`StorePass::joined`]), every other line kept.
pub fn set_joined(args: &[String]) -> Result<()> {
    // [the lead, November 26] `set-joined STATE STATE_SHA OUT whole`: the joined passage heard whole ([`StorePass::joined_whole`]).
    if args.len() != 4 && !(args.len() == 5 && args[4] == "whole") {
        return Err("set-joined STATE STATE_SHA OUT [whole]".into());
    }
    let whole = args.len() == 5;
    let text = String::from_utf8(pinned_read(&args[1], &args[2], STATE_BUDGET)?)?;
    let out = Path::new(&args[3]);
    if out.exists() {
        return Err(format!("{} exists", out.display()).into());
    }
    let learner = Learner::from_text(&text).map_err(|e| e.to_string())?;
    let before = learner.pass.clone().ok_or("a state with no pass line")?;
    if before.joined {
        return Err("a state whose pass already reads its stretches joined".into());
    }
    let mut next = learner.clone();
    next.pass = Some(StorePass { joined: true, joined_whole: whole, ..before });
    let written = next.to_text();
    let line = if whole { "joined whole" } else { "joined" };
    let (old, new): (Vec<&str>, Vec<&str>) = (text.lines().collect(), written.lines().collect());
    if new.len() != old.len() + 1 || new.iter().filter(|&&l| l == line).count() != 1 || new.iter().filter(|&&l| l != line).ne(old.iter()) {
        return Err("a written joined pass that changes a line other than its own".into());
    }
    if Learner::from_text(&written).map_err(|e| e.to_string())?.to_text() != written {
        return Err("a learner that does not read back as itself".into());
    }
    std::fs::write(out, &written)?;
    println!("SET_JOINED lines={}", new.len());
    Ok(())
}

pub fn set_walk(args: &[String]) -> Result<()> {
    if args.len() != 4 {
        return Err("set-walk STATE STATE_SHA OUT".into());
    }
    let text = String::from_utf8(pinned_read(&args[1], &args[2], STATE_BUDGET)?)?;
    let out = Path::new(&args[3]);
    if out.exists() {
        return Err(format!("{} exists", out.display()).into());
    }
    let learner = Learner::from_text(&text).map_err(|e| e.to_string())?;
    let before = learner.pass.clone().ok_or("a state with no pass line")?;
    if before.slice_walk.is_some() {
        return Err("a state whose pass already walks its slices".into());
    }
    let walk: Vec<u64> = before.slices.iter().map(|s| s.piece + u64::from(s.cursor > 0)).collect();
    let line = format!("walk {}", walk.iter().map(u64::to_string).collect::<Vec<_>>().join(" "));
    let mut next = learner.clone();
    let after = usize::from(before.terrain.is_some()) + usize::from(before.slice_tension.is_some()) + usize::from(before.slice_clock.is_some());
    next.pass = Some(StorePass { slice_walk: Some(walk), ..before });
    let written = next.to_text();
    let pass_line = written.lines().position(|l| l.starts_with("pass ")).ok_or("a written state with no pass line")?;
    let mut expected: Vec<&str> = text.lines().collect();
    expected.insert(pass_line + 1 + after, &line);
    if written.lines().collect::<Vec<_>>() != expected {
        return Err("a written walk that changes a line other than its own".into());
    }
    let back = Learner::from_text(&written).map_err(|e| e.to_string())?;
    if back.field != learner.field || back.pass != next.pass {
        return Err("a written walk whose state does not read back as the source's field and pass".into());
    }
    std::fs::write(out, &written)?;
    println!("SET_WALK lines={} {line}", expected.len());
    Ok(())
}

/// [definition; the lead, November 24, Brandon's 21:57Z] `set-tension STATE STATE_SHA OUT`: **a state's pass held by its slices' tensions**
/// ([`holonics_engine::field::StorePass::slice_tension`]): the state with a `tension` line after its pass line (and its terrain line), no
/// reading yet (the cut then reads the quotas as before until a section reads a slice), every other line byte for byte (read back and
/// checked). Refused on a state with no pass or one whose pass already holds its tensions.
pub fn set_tension(args: &[String]) -> Result<()> {
    if args.len() != 4 {
        return Err("set-tension STATE STATE_SHA OUT".into());
    }
    let text = String::from_utf8(pinned_read(&args[1], &args[2], STATE_BUDGET)?)?;
    let out = Path::new(&args[3]);
    if out.exists() {
        return Err(format!("{} exists", out.display()).into());
    }
    let learner = Learner::from_text(&text).map_err(|e| e.to_string())?;
    let before = learner.pass.clone().ok_or("a state with no pass line")?;
    if before.slice_tension.is_some() {
        return Err("a state whose pass already holds its slices' tensions".into());
    }
    let tension = vec![0u64; before.slices.len()];
    let line = format!("tension {}", tension.iter().map(u64::to_string).collect::<Vec<_>>().join(" "));
    let mut next = learner.clone();
    let terrain = usize::from(before.terrain.is_some());
    let clock_line = format!("clock {}", vec!["0"; before.slices.len()].join(" "));
    let clocks = vec![0u128; before.slices.len()];
    next.pass = Some(StorePass { slice_tension: Some(tension), slice_clock: Some(clocks), ..before });
    let written = next.to_text();
    let pass_line = written.lines().position(|l| l.starts_with("pass ")).ok_or("a written state with no pass line")?;
    let mut expected: Vec<&str> = text.lines().collect();
    expected.insert(pass_line + 1 + terrain, &line);
    expected.insert(pass_line + 2 + terrain, &clock_line);
    if written.lines().collect::<Vec<_>>() != expected {
        return Err("a written tension that changes a line other than its own".into());
    }
    let back = Learner::from_text(&written).map_err(|e| e.to_string())?;
    if back.field != learner.field || back.pass != next.pass {
        return Err("a written tension whose state does not read back as the source's field and pass".into());
    }
    std::fs::write(out, &written)?;
    println!("SET_TENSION lines={} {line}", expected.len());
    Ok(())
}

/// [definition; theory, November 16 19:10Z, the crossing triad] `grow-crossings STATE STATE_SHA KEYS KEYS_SHA TRIADS OUT`: **the learner with crossing
/// triads** ([`holonics_engine::field::Learner::with_crossings`]): `TRIADS` triads whose legs stand at the site, their charts drawn from the key
/// stream past the learner's draws, their return `W_T` at zero, so every face the grown field reads is the field's before it, bit for bit; every
/// standing entry keeps its value, its moments and its rate at its new index, and the pass is kept. Refused on a learner that has triads.
pub fn grow_crossings(args: &[String]) -> Result<()> {
    if args.len() != 7 {
        return Err("grow-crossings STATE STATE_SHA KEYS KEYS_SHA TRIADS OUT".into());
    }
    let text = String::from_utf8(pinned_read(&args[1], &args[2], STATE_BUDGET)?)?;
    let keys = pinned_read(&args[3], &args[4], READ_BUDGET as usize)?;
    let triads = positive(&args[5])?;
    let out = Path::new(&args[6]);
    if out.exists() {
        return Err(format!("{} exists", out.display()).into());
    }
    let learner = Learner::from_text(&text).map_err(|e| e.to_string())?;
    let grown = learner.with_crossings(triads, &keys).map_err(|e| e.to_string())?;
    let written = grown.to_text();
    let back = Learner::from_text(&written).map_err(|e| e.to_string())?;
    if back.to_text() != written || back.field != grown.field || back.pass != learner.pass {
        return Err("a grown learner that does not read back as itself with its pass".into());
    }
    std::fs::write(out, &written)?;
    let (old, new) = (learner.field.material_len(), grown.field.material_len());
    let d = grown.field.declaration;
    println!("GROW_CROSSINGS triads={} crossing={} material_before={old} material_after={new} drawn_before={} drawn_after={}", d.triads, d.crossing, learner.drawn, grown.drawn);
    Ok(())
}

/// [measurement; theory, November 16 19:10Z, G-tr2] `zero-triad-return STATE STATE_SHA OUT`: **a control for the triads**: the state with its
/// triads' return `W_T` set to zero (every other entry, moment and line as it stands), so a reading of it is the field's faces with the
/// triads' products unread. A ruler's state: never trained from. Refused on a state with no triads.
pub fn zero_triad_return(args: &[String]) -> Result<()> {
    if args.len() != 4 {
        return Err("zero-triad-return STATE STATE_SHA OUT".into());
    }
    let text = String::from_utf8(pinned_read(&args[1], &args[2], STATE_BUDGET)?)?;
    let out = Path::new(&args[3]);
    if out.exists() {
        return Err(format!("{} exists", out.display()).into());
    }
    let mut learner = Learner::from_text(&text).map_err(|e| e.to_string())?;
    let d = learner.field.declaration;
    if d.triads == 0 {
        return Err("a state with no triads".into());
    }
    let l = learner.field.layout().clone();
    let span = l.w_triad..l.w_triad + d.width * 2 * d.triads;
    let moved = learner.field.theta[span.clone()].iter().filter(|&&v| v != 0).count();
    learner.field.theta[span].fill(0);
    std::fs::write(out, learner.to_text())?;
    println!("ZERO_TRIAD_RETURN triads={} crossing={} entries={} nonzero_before={moved}", d.triads, d.crossing, d.width * 2 * d.triads);
    Ok(())
}

/// [measurement; the lead, November 17 01:26Z] `read-pace UNITS UNITS_SHA CODEC CODEC_SHA STATE STATE_SHA`: **the turned heads' located rates,
/// by symbol**: for each paced head, its clock's rate `κ = 1 + c_h[u]` (`Loci::pace`, on the material's grain) at the ten digits, the
/// space, the signs `+ - * =`, the line feed and the letters `a e t`, in thousandths. A ruler: it names symbols by their bytes, outside the
/// machine, and reads a state. Why: a digit that advanced a ring by its own value would show rates rising with the digit, and a clock in
/// a number's own frame would stand still on digits and step at separators; this reads where deposition has put them.
pub fn read_pace(args: &[String]) -> Result<()> {
    if args.len() != 7 {
        return Err("read-pace UNITS UNITS_SHA CODEC CODEC_SHA STATE STATE_SHA".into());
    }
    let units = units_of(&args[1], &args[2])?;
    let codec = Codec::from_text(&String::from_utf8(pinned_read(&args[3], &args[4], READ_BUDGET as usize)?)?, units)?;
    let learner = Learner::from_text(std::str::from_utf8(&pinned_read(&args[5], &args[6], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
    let d = learner.field.declaration;
    let (at, rows) = (learner.field.layout().pace, d.alphabet + 1);
    let named: Vec<(String, u8)> = (b'0'..=b'9').map(|b| ((b as char).to_string(), b)).chain([("space".to_string(), b' '), ("+".to_string(), b'+'), ("-".to_string(), b'-'), ("*".to_string(), b'*'), ("=".to_string(), b'='), ("feed".to_string(), b'\n'), ("a".to_string(), b'a'), ("e".to_string(), b'e'), ("t".to_string(), b't')]).collect();
    // The rings a turned head's modes stand on: slot `l (frames − still) + (head − still)` of the solenoid's periods, mode `l` of the head.
    let periods = holonics_engine::field::ring_periods(d.turned_slots(), d.reach);
    println!("PACE_RINGS slots={} reach={} periods={}", d.turned_slots(), d.reach, periods.iter().map(usize::to_string).collect::<Vec<_>>().join(","));
    for p in 0..d.paced_heads() {
        let mine: Vec<String> = (0..d.modes).map(|l| periods[l * (d.frames - d.still) + p].to_string()).collect();
        println!("PACE_HEAD paced_head={p} modes_on_rings={}", mine.join(","));
    }
    for p in 0..d.paced_heads() {
        let mut line = format!("PACE paced_head={p}");
        for (name, byte) in &named {
            let class = codec.encode(&[*byte])?[0];
            let c = learner.field.theta[at + p * rows + class] as i128;
            let kappa = (1i128 << holonics_engine::field::MATERIAL_BITS) + c;
            line.push_str(&format!(" {name}={}", (kappa * 1000) >> holonics_engine::field::MATERIAL_BITS));
        }
        println!("{line}");
    }
    Ok(())
}

/// [measurement; the lead, November 17 09:50Z] `read-triads STATE STATE_SHA`: **the triads' material as it stands, by triad**: for each of the
/// `J` triads the root mean square of its return's two columns of `W_T` (`Loci::w_triad`, the real and the imaginary product's) and of its
/// three legs' rows of the charts `A`, `B` and `G` (`Loci::triad`), in millionths of the material's unit, with its legs' biases in thousandths
/// of the face's; and beside them the root mean square of the pairs' return `W`. A ruler reading a state. Why: a founding that sets a triad's
/// legs where the tension leads releases what that triad's return holds, so what each standing triad carries is read before any is founded
/// again.
pub fn read_triads(args: &[String]) -> Result<()> {
    if args.len() != 3 {
        return Err("read-triads STATE STATE_SHA".into());
    }
    let learner = Learner::from_text(std::str::from_utf8(&pinned_read(&args[1], &args[2], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
    let d = learner.field.declaration;
    let l = learner.field.layout();
    let (dw, f, j, j2) = (d.width, d.contacts, d.triads, 2 * d.triads);
    let theta = &learner.field.theta;
    // The root mean square of a list of entries on the material's grain, in millionths of its unit.
    let rms = |values: &mut dyn Iterator<Item = i64>| -> u128 {
        let (mut sum, mut n) = (0u128, 0u128);
        for v in values {
            sum += (v as i128 * v as i128) as u128;
            n += 1;
        }
        if n == 0 {
            return 0;
        }
        ((sum / n).isqrt() * 1_000_000) >> holonics_engine::field::MATERIAL_BITS
    };
    println!("TRIADS triads={j} width={dw} crossing={} pairs_return_rms_millionths={}", d.crossing, rms(&mut theta[l.w..l.w + dw * f].iter().map(|&v| v as i64)));
    for k in 0..j {
        let ret = rms(&mut (0..dw).flat_map(|o| [theta[l.w_triad + o * j2 + k] as i64, theta[l.w_triad + o * j2 + j + k] as i64]));
        let leg = |chart: usize| rms(&mut [k, j + k].into_iter().flat_map(|row| theta[l.triad + (chart * j2 + row) * dw..l.triad + (chart * j2 + row + 1) * dw].iter().map(|&v| v as i64)));
        let bias = |chart: usize| -> String { [k, j + k].iter().map(|row| ((theta[l.triad_bias + chart * j2 + row] as i128 * 1000) >> holonics_engine::field::FACE_BITS).to_string()).collect::<Vec<_>>().join(",") };
        println!("TRIAD k={k} return_rms={ret} leg_a_rms={} leg_b_rms={} leg_g_rms={} bias_a={} bias_b={} bias_g={}", leg(0), leg(1), leg(2), bias(0), bias(1), bias(2));
    }
    Ok(())
}

/// [measurement; the lead, November 16 23:58Z; atlas `contact.row-heat-keys-short`] `ruler-temper STATE STATE_SHA HEAD MILLI OUT`: **a ruler's
/// state with one head's listener cooled**: the state with `MILLI` thousandths of an octave added to head `HEAD`'s listener temperature
/// (`Loci::temper`, `[h][1]`, the logarithm of the row's gain on the material's grain), every other entry, moment and line kept. A ruler's
/// state for a reading of what a row would gather at another gain with its present keys; never trained from, and no law reads it. Why a state
/// and not a reading's argument: a temperature is a store's state (CLAUDE.md), so the ruler moves the store and the reads stay the engine's own.
pub fn ruler_temper(args: &[String]) -> Result<()> {
    if args.len() != 6 {
        return Err("ruler-temper STATE STATE_SHA HEAD MILLI OUT".into());
    }
    let text = String::from_utf8(pinned_read(&args[1], &args[2], STATE_BUDGET)?)?;
    let out = Path::new(&args[5]);
    if out.exists() {
        return Err(format!("{} exists", out.display()).into());
    }
    let mut learner = Learner::from_text(&text).map_err(|e| e.to_string())?;
    let d = learner.field.declaration;
    let head: usize = args[3].parse().map_err(|_| "HEAD is a head's count")?;
    if head >= d.heads {
        return Err(format!("a state of {} heads", d.heads).into());
    }
    let milli: i64 = args[4].parse().map_err(|_| "MILLI is thousandths of an octave")?;
    let at = learner.field.layout().temper + 2 * head + 1;
    let before = learner.field.theta[at];
    let delta = (milli as i128 * (1i128 << holonics_engine::field::MATERIAL_BITS)) / 1000;
    let after = i32::try_from(before as i128 + delta).map_err(|_| "a temperature past its entry")?;
    learner.field.theta[at] = after;
    std::fs::write(out, learner.to_text())?;
    println!("RULER_TEMPER head={head} milli={milli} before={before} after={after} grain_bits={}", holonics_engine::field::MATERIAL_BITS);
    Ok(())
}

/// [definition; the lead, November 16 21:40Z; atlas `contact.pool-founding`] `found-crossing STATE STATE_SHA LEGS LEGS_SHA OUT [RETURN RETURN_SHA]`:
/// **the triads' legs founded where the tension leads** ([`holonics_engine::field::Learner::with_located_legs`]). `LEGS` holds the charts `A`, `B`
/// and `G` and then their biases as the state lays them (`6J × D + 6J` entries, little-endian 32-bit integers on the material's grain), read by
/// a ruler on the host from `read-tension`'s rows (`tools/tension_ruler.py`). Without `RETURN` the triads' return `W_T` is set to zero, so every
/// face reads bit for bit as the state's before it: a founding, and a lap may train from it. With `RETURN` (`D × 2J` entries, the same form) the
/// return is the ruler's regression too: a ruler's state for a capacity read, never trained from. Every other entry, moment, rate and line is
/// kept; the triads' moments open as a growth opens them.
pub fn found_crossing(args: &[String]) -> Result<()> {
    if args.len() != 6 && args.len() != 8 {
        return Err("found-crossing STATE STATE_SHA LEGS LEGS_SHA OUT [RETURN RETURN_SHA]".into());
    }
    let text = String::from_utf8(pinned_read(&args[1], &args[2], STATE_BUDGET)?)?;
    let words = |bytes: Vec<u8>| -> Result<Vec<i32>> {
        if bytes.len() % 4 != 0 {
            return Err("a material file that is not whole 32-bit words".into());
        }
        Ok(bytes.chunks_exact(4).map(|w| i32::from_le_bytes([w[0], w[1], w[2], w[3]])).collect())
    };
    let legs = words(pinned_read(&args[3], &args[4], READ_BUDGET as usize)?)?;
    let out = Path::new(&args[5]);
    if out.exists() {
        return Err(format!("{} exists", out.display()).into());
    }
    let ret = match args.get(6) {
        Some(path) => Some(words(pinned_read(path, &args[7], READ_BUDGET as usize)?)?),
        None => None,
    };
    let learner = Learner::from_text(&text).map_err(|e| e.to_string())?;
    let founded = learner.with_located_legs(&legs, ret.as_deref()).map_err(|e| e.to_string())?;
    let written = founded.to_text();
    let back = Learner::from_text(&written).map_err(|e| e.to_string())?;
    if back.to_text() != written || back.field != founded.field || back.pass != learner.pass {
        return Err("a founded learner that does not read back as itself with its pass".into());
    }
    std::fs::write(out, &written)?;
    let d = founded.field.declaration;
    let l = founded.field.layout().clone();
    let moved = learner.field.theta[l.triad..l.triad + 6 * d.triads * d.width].iter().zip(&founded.field.theta[l.triad..l.triad + 6 * d.triads * d.width]).filter(|(a, b)| a != b).count();
    let standing = founded.field.theta[l.w_triad..l.w_triad + d.width * 2 * d.triads].iter().filter(|&&v| v != 0).count();
    println!("FOUND_CROSSING triads={} crossing={} legs_entries={} legs_moved={moved} return={} return_nonzero={standing}", d.triads, d.crossing, legs.len(), if ret.is_some() { "ruler" } else { "zero" });
    Ok(())
}

/// [measurement; the lead, November 17, the record of the step back §7] `hold-families STATE STATE_SHA OUT FAMILY…`: **a learner whose
/// deposit moves the named families alone**: every entry outside them takes its own rate of 100 bits, at which a step releases to zero,
/// and every entry inside them the learner's rate (each entry's own rate, [`Learner::own_rates`], written as the state's `rates` line).
/// The families are named as the layout names them (`q`, `q_bias`, `probe`, `probe_bias`, `temper`, `read`, `read_bias`, `lift_bias`,
/// `v`, `v_bias`, `out`, `out_bias`, `closed_odds`, `closed_odds_bias`, `enc`). Why: the lap law finishes a block's bridge with the rest
/// of the constitution held (the staircase record of October 25, §1: a block pass that held every family but the readouts kept what was
/// founded, and a full stepped pass eroded it). A study's tool: it writes a new state and changes no law.
pub fn hold_families(args: &[String]) -> Result<()> {
    if args.len() < 5 {
        return Err("hold-families STATE STATE_SHA OUT FAMILY…".into());
    }
    let text = String::from_utf8(pinned_read(&args[1], &args[2], STATE_BUDGET)?)?;
    let out = Path::new(&args[3]);
    if out.exists() {
        return Err(format!("{} exists", out.display()).into());
    }
    let mut learner = Learner::from_text(&text).map_err(|e| e.to_string())?;
    let d = learner.field.declaration;
    let l = learner.field.layout().clone();
    let (dw, m2, a, h) = (d.width, 2 * d.heads * d.modes, d.alphabet, d.heads);
    let mut rates = vec![100u32; learner.field.material_len()];
    let mut moved = 0usize;
    for name in &args[4..] {
        let (start, len) = match name.as_str() {
            "enc" => (l.enc, (a + 1) * dw),
            "q" => (l.q, m2 * dw),
            "q_bias" => (l.q_bias, m2),
            "v" => (l.v, m2 * dw),
            "v_bias" => (l.v_bias, m2),
            "out" => (l.out, dw * m2),
            "out_bias" => (l.out_bias, dw),
            "probe" => (l.probe, m2 * dw),
            "probe_bias" => (l.probe_bias, m2),
            "temper" => (l.temper, 2 * h),
            "read" => (l.read, dw * dw),
            "read_bias" => (l.read_bias, a),
            "lift_bias" => (l.lift_bias, dw),
            "closed_odds" => (l.closed_odds, usize::from(d.closed > 0) * h * dw),
            "closed_odds_bias" => (l.closed_odds_bias, usize::from(d.closed > 0) * h),
            _ => return Err(format!("hold-families knows no family {name}").into()),
        };
        rates[start..start + len].fill(learner.rate_bits);
        moved += len;
    }
    learner.own_rates = Some(rates);
    let written = learner.to_text();
    if Learner::from_text(&written).map_err(|e| e.to_string())?.to_text() != written {
        return Err("a held learner that does not read back as itself".into());
    }
    std::fs::write(out, &written)?;
    println!("HOLD_FAMILIES moving={} entries_moving={moved} entries_held={} rate_bits={}", args[4..].join(","), learner.field.material_len() - moved, learner.rate_bits);
    Ok(())
}

/// [definition; the lead, November 17, the step back's record §11] `set-leak STATE STATE_SHA BITS OUT`: **a learner with the store's leak
/// set** ([`Learner::leak`]): every material entry relaxes by `2^(−BITS)` of itself after each section's step; `BITS` of zero clears it.
/// The leak is law and is carried in the learner's state, never in a run's switch. It writes a new state.
pub fn set_leak(args: &[String]) -> Result<()> {
    if args.len() != 5 {
        return Err("set-leak STATE STATE_SHA BITS OUT".into());
    }
    let text = String::from_utf8(pinned_read(&args[1], &args[2], STATE_BUDGET)?)?;
    let bits: u32 = args[3].parse()?;
    let out = Path::new(&args[4]);
    if out.exists() {
        return Err(format!("{} exists", out.display()).into());
    }
    let mut learner = Learner::from_text(&text).map_err(|e| e.to_string())?;
    learner.leak = (bits > 0).then_some(bits);
    let written = learner.to_text();
    if Learner::from_text(&written).map_err(|e| e.to_string())?.to_text() != written {
        return Err("a leaking learner that does not read back as itself".into());
    }
    std::fs::write(out, &written)?;
    println!("SET_LEAK bits={bits} rate_bits={} entries={}", learner.rate_bits, learner.field.material_len());
    Ok(())
}

/// [definition; the lead, November 23] `set-receipt STATE STATE_SHA OUT [inside]`: **a learner whose level is compared at its own grain**
/// ([`holonics_engine::field::Scale::receipt`]): the state with its level's line carrying the word `receipt` (and `inside`, where given,
/// so the receipt's pull stays in the level: [`holonics_engine::field::Scale::inside`]; the lead, November 26), every other line as it
/// stands (read back and checked). Refused on a state with no level, with a level that has no one-sided block (the receipt is a
/// strand's), or whose level already carries it. It writes a new state.
pub fn set_receipt(args: &[String]) -> Result<()> {
    let inside = match args.get(4).map(String::as_str) {
        None => false,
        Some("inside") => true,
        Some(_) => return Err("set-receipt STATE STATE_SHA OUT [inside]".into()),
    };
    if args.len() != 4 && args.len() != 5 {
        return Err("set-receipt STATE STATE_SHA OUT [inside]".into());
    }
    let text = String::from_utf8(pinned_read(&args[1], &args[2], STATE_BUDGET)?)?;
    let out = Path::new(&args[3]);
    if out.exists() {
        return Err(format!("{} exists", out.display()).into());
    }
    let mut learner = Learner::from_text(&text).map_err(|e| e.to_string())?;
    let width = learner.field.declaration.width;
    let s = learner.field.scale.as_deref_mut().ok_or("a state with no level")?;
    if s.before_offsets(width).is_none() {
        return Err("a level with no one-sided block (the receipt is a passage read by two streams')".into());
    }
    if s.receipt {
        return Err("a level already compared at its own grain".into());
    }
    s.receipt = true;
    s.inside = inside;
    let written = learner.to_text();
    if Learner::from_text(&written).map_err(|e| e.to_string())?.to_text() != written {
        return Err("a learner that does not read back as itself".into());
    }
    let (old, new): (Vec<&str>, Vec<&str>) = (text.lines().collect(), written.lines().collect());
    let differing: Vec<usize> = (0..old.len().max(new.len())).filter(|&i| old.get(i) != new.get(i)).collect();
    if differing.len() != 1 || !new[differing[0]].starts_with("level ") {
        return Err(format!("a receipt that changed lines {differing:?}, not the level's alone").into());
    }
    std::fs::write(out, &written)?;
    println!("SET_RECEIPT lines={} differing_line={} level_line={}", new.len(), differing[0], new[differing[0]]);
    Ok(())
}

/// [definition; the lead, November 27] `set-strand STATE STATE_SHA OUT`: **a learner whose level's unit is its epoch's strand face**
/// ([`holonics_engine::field::Scale::strand`]): the state with its level's line carrying the word `strand`, every other line as it stands
/// (read back and checked). Refused on a state with no level, with a level that has no one-sided block (the strand face is a strand's),
/// or whose level already carries it. It writes a new state.
pub fn set_strand(args: &[String]) -> Result<()> {
    if args.len() != 4 {
        return Err("set-strand STATE STATE_SHA OUT".into());
    }
    let text = String::from_utf8(pinned_read(&args[1], &args[2], STATE_BUDGET)?)?;
    let out = Path::new(&args[3]);
    if out.exists() {
        return Err(format!("{} exists", out.display()).into());
    }
    let mut learner = Learner::from_text(&text).map_err(|e| e.to_string())?;
    let width = learner.field.declaration.width;
    let s = learner.field.scale.as_deref_mut().ok_or("a state with no level")?;
    if s.before_offsets(width).is_none() {
        return Err("a level with no one-sided block (the strand face is a passage read by two streams')".into());
    }
    if s.strand {
        return Err("a level whose unit is already its strand face".into());
    }
    s.strand = true;
    let written = learner.to_text();
    if Learner::from_text(&written).map_err(|e| e.to_string())?.to_text() != written {
        return Err("a learner that does not read back as itself".into());
    }
    let (old, new): (Vec<&str>, Vec<&str>) = (text.lines().collect(), written.lines().collect());
    let differing: Vec<usize> = (0..old.len().max(new.len())).filter(|&i| old.get(i) != new.get(i)).collect();
    if differing.len() != 1 || !new[differing[0]].starts_with("level ") {
        return Err(format!("a strand face that changed lines {differing:?}, not the level's alone").into());
    }
    std::fs::write(out, &written)?;
    println!("SET_STRAND lines={} differing_line={} level_line={}", new.len(), differing[0], new[differing[0]]);
    Ok(())
}

/// [measurement; the lead, November 23, the level's receipt record §5, the formal thread's G-H10 (b)] `splice-level FINE FINE_SHA LEVEL
/// LEVEL_SHA OUT`: **a learner with one state's fine field and another's level**: `FINE`'s every line but the level's, which is
/// `LEVEL`'s with its receipt off (its field and its glue). Both must hold a level of one declaration on fine fields of one declaration.
/// It writes a state for a reading: which of two laps' parts carries a difference of their codes is read on the two splices; nothing
/// trains from it.
pub fn splice_level(args: &[String]) -> Result<()> {
    if args.len() != 6 {
        return Err("splice-level FINE FINE_SHA LEVEL LEVEL_SHA OUT".into());
    }
    let mut fine = Learner::from_text(&String::from_utf8(pinned_read(&args[1], &args[2], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
    let level = Learner::from_text(&String::from_utf8(pinned_read(&args[3], &args[4], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
    let out = Path::new(&args[5]);
    if out.exists() {
        return Err(format!("{} exists", out.display()).into());
    }
    if fine.field.declaration != level.field.declaration {
        return Err("two fine fields of different declarations".into());
    }
    let (Some(a), Some(b)) = (fine.field.scale.as_deref(), level.field.scale.as_deref()) else { return Err("a state with no level".into()) };
    if a.coarse.declaration != b.coarse.declaration || a.harmonics != b.harmonics || a.split != b.split || a.glue.len() != b.glue.len() {
        return Err("two levels of different declarations".into());
    }
    let mut s = b.clone();
    s.receipt = false;
    s.inside = false;
    s.strand = false;
    fine.field.scale = Some(Box::new(s));
    let written = fine.to_text();
    if Learner::from_text(&written).map_err(|e| e.to_string())?.to_text() != written {
        return Err("a learner that does not read back as itself".into());
    }
    std::fs::write(out, &written)?;
    println!("SPLICE_LEVEL lines={}", written.lines().count());
    Ok(())
}

/// [definition; the lead, November 18, the audit of that day §1.1 and §1.8] `set-rate STATE STATE_SHA BITS OUT [remainder]`: **a learner
/// with the deposit's rate set** to `2^(−BITS)` (every moment, entry and line as it stands; the moments are the covector's and do not
/// read the rate), and with the word `remainder` its steps' remainders carried from zero ([`Learner::remainder`]), without which a cooler
/// rate's step truncates to nothing on the face-grain entries. The rate and the remainder are law and are carried in the learner's state.
/// It writes a new state.
pub fn set_rate(args: &[String]) -> Result<()> {
    // [the lead, November 21, E4 of #1088] With the word `moments` the moments' remainders are carried too ([`Learner::carried`], at zero).
    let words: Vec<&str> = args.iter().skip(5).map(String::as_str).collect();
    let (with_remainder, with_moments) = (words.contains(&"remainder"), words.contains(&"moments"));
    if args.len() < 5 || words.len() != usize::from(with_remainder) + usize::from(with_moments) {
        return Err("set-rate STATE STATE_SHA BITS OUT [remainder] [moments]".into());
    }
    let text = String::from_utf8(pinned_read(&args[1], &args[2], STATE_BUDGET)?)?;
    let bits: u32 = args[3].parse()?;
    let out = Path::new(&args[4]);
    if out.exists() {
        return Err(format!("{} exists", out.display()).into());
    }
    let mut learner = Learner::from_text(&text).map_err(|e| e.to_string())?;
    if bits == 0 || bits >= 32 {
        return Err("a rate under one bit or past thirty-one".into());
    }
    let before = learner.rate_bits;
    learner.rate_bits = bits;
    if with_remainder && learner.remainder.is_none() {
        learner.remainder = Some(vec![0; learner.field.material_len()]);
    }
    if with_moments && learner.carried.is_none() {
        let n = learner.field.material_len();
        learner.carried = Some((vec![0; n], vec![0; n]));
    }
    let written = learner.to_text();
    if Learner::from_text(&written).map_err(|e| e.to_string())?.to_text() != written {
        return Err("a learner that does not read back as itself".into());
    }
    std::fs::write(out, &written)?;
    println!("SET_RATE rate_bits={bits} before={before} remainder={} moments_carried={} entries={}", learner.remainder.is_some(), learner.carried.is_some(), learner.field.material_len());
    Ok(())
}

/// [definition; the lead, November 22, the second precision pass] At a save under a lattice: the whole words' mean since the save before
/// written as `OUT/WHOLE.k` (a learner whose material is that mean, with no lattice), and the lattice re-founded from the end's whole words
/// against it ([`Learner::refound_lattice`]); `None` where no lattice is set.
/// [definition; the run-time thread, November 30] Where the lattice holds its own window ([`holonics_engine::field::LatticeWindow`]) the
/// save writes `WHOLE.k` and re-founds nothing (`None`): the lattice is re-founded where the state's own count closes
/// ([`Learner::lattice_tick`]), so the saves' cadence changes no bit of the training.
fn save_whole(learner: &mut Learner, whole: Option<&MaterialMean>, out: &Path, done: usize) -> Result<Option<usize>> {
    let Some(w) = whole else { return Ok(None) };
    if w.states() == 0 {
        return Ok(None);
    }
    let values = w.values().map_err(|e| e.to_string())?;
    let mut at_mean = learner.clone();
    at_mean.lattice = None;
    for (slot, &v) in at_mean.field.material_mut().zip(&values) {
        *slot = i32::try_from(v).map_err(|_| "a whole word's mean past its 32-bit word")?;
    }
    write_new(&out.join(format!("WHOLE.{done}")), at_mean.to_text().as_bytes())?;
    if learner.lattice.as_ref().is_some_and(|l| l.window.is_some()) {
        return Ok(None);
    }
    Ok(Some(learner.refound_lattice(&values).map_err(|e| e.to_string())?))
}

/// The lattice's places by family, for a save's line (`-` a family read whole).
fn lattice_line(learner: &Learner) -> String {
    learner.lattice.as_ref().map_or(String::new(), |l| format!("places={}", l.places().iter().map(|p| p.map_or("-".to_string(), |p| p.to_string())).collect::<Vec<_>>().join(",")))
}

/// [definition; the lead, November 21, E5 of #1088; re-founded November 22, the second precision pass (G-R5)] `set-lattice END END_SHA MEAN
/// MEAN_SHA OUT`: **a learner whose forward reads each family's read part on a lattice one place under its own spread**
/// ([`Learner::with_lattice_from`]): the spread is the root mean square of `END`'s whole words less `MEAN`'s (a save's end and the mean of
/// the states since the save before), read by family. Every entry of `END` is split into its read part and its rest, so the whole word is
/// `END`'s; every other line is kept. One `SET_LATTICE_FAMILY` line a family (its index, entries, grain, spread on `2^(−24)`, places below
/// the point, the places dropped from the forward, and the largest read part in bits with its sign) and a `SET_LATTICE` line; the written
/// state reads back as itself. No tolerance enters: the unit is the store's own.
pub fn set_lattice(args: &[String]) -> Result<()> {
    if args.len() != 6 {
        return Err("set-lattice END END_SHA MEAN MEAN_SHA OUT".into());
    }
    let end = Learner::from_text(&String::from_utf8(pinned_read(&args[1], &args[2], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
    let mean = Learner::from_text(&String::from_utf8(pinned_read(&args[3], &args[4], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
    let out = Path::new(&args[5]);
    if out.exists() {
        return Err(format!("{} exists", out.display()).into());
    }
    let latticed = end.with_lattice_from(&mean).map_err(|e| e.to_string())?;
    let lattice = latticed.lattice.as_ref().ok_or("a lattice founded with none")?;
    let families = latticed.field.families_all();
    let material: Vec<i32> = latticed.field.material().copied().collect();
    let (mut dropped, mut widest) = (0usize, 0u32);
    for (k, (&(start, len, grain), places)) in families.iter().zip(lattice.places()).enumerate() {
        let drop = places.map_or(0, |p| grain.saturating_sub(p));
        dropped += if drop > 0 { len } else { 0 };
        // The read part's count: the largest entry over its lattice's unit, in bits with its sign.
        let most = material[start..start + len].iter().map(|&v| (i64::from(v) >> drop).unsigned_abs()).max().unwrap_or(0);
        let bits = 65 - most.leading_zeros();
        widest = widest.max(bits);
        println!("SET_LATTICE_FAMILY family={k} start={start} entries={len} grain={grain} spread={} places={} dropped={drop} read_bits={bits}", lattice.spread[k], places.map_or("whole".to_string(), |p| p.to_string()));
    }
    let written = latticed.to_text();
    if Learner::from_text(&written).map_err(|e| e.to_string())?.to_text() != written {
        return Err("a learner that does not read back as itself".into());
    }
    if latticed.whole_material() != end.whole_material() {
        return Err("a lattice that did not keep every whole word".into());
    }
    std::fs::write(out, &written)?;
    println!("SET_LATTICE families={} entries_read_coarser={dropped} of {} widest_read_bits={widest}", families.len(), latticed.field.material_len());
    Ok(())
}

/// [definition; the run-time thread, November 30] `set-lattice-window STATE STATE_SHA EVERY OUT`: **a learner whose lattice holds its own
/// window** ([`Learner::with_lattice_window`]): the states its spread is read over are counted in the state, `EVERY` sections a window,
/// opened with no state joined, and the trainer re-founds the lattice where that count closes and nowhere else; `off` takes the window
/// off, and the trainer re-founds at its saves again. Every other line byte for byte, read back and checked. The window is law and is
/// carried in the learner's state. It writes a new state.
/// Reason: until this day the trainer re-founded at every save from the states since the save before, so a run's `SAVE` set when each
/// family's unit was read and over how many sections, and two runs that differed in their saves alone trained apart (the record of
/// November 30). With `EVERY` the count between the line's own saves, a state saved where a window opens trains to the bits it did.
pub fn set_lattice_window(args: &[String]) -> Result<()> {
    if args.len() != 5 {
        return Err("set-lattice-window STATE STATE_SHA EVERY OUT (EVERY a count of sections, or off)".into());
    }
    let text = String::from_utf8(pinned_read(&args[1], &args[2], STATE_BUDGET)?)?;
    let before = Learner::from_text(&text).map_err(|e| e.to_string())?;
    let every = match args[3].as_str() {
        "off" => None,
        v => Some(v.parse::<u64>().ok().filter(|&e| e >= 1 && i64::try_from(e).is_ok()).ok_or("EVERY is a count of sections, one or more, or off")?),
    };
    let out = Path::new(&args[4]);
    if out.exists() {
        return Err(format!("{} exists", out.display()).into());
    }
    let had = before.lattice.as_ref().and_then(|l| l.window.as_ref()).map(|w| (w.every, w.mean.states()));
    let next = before.with_lattice_window(every).map_err(|e| e.to_string())?;
    let written = next.to_text();
    let back = Learner::from_text(&written).map_err(|e| e.to_string())?;
    if back.to_text() != written {
        return Err("a learner that does not read back as itself".into());
    }
    if back.with_lattice_window(None).map_err(|e| e.to_string())?.to_text() != before.with_lattice_window(None).map_err(|e| e.to_string())?.to_text() {
        return Err("a lattice's window that changed another line".into());
    }
    std::fs::write(out, &written)?;
    println!(
        "SET_LATTICE_WINDOW every={} before={} entries={} {}",
        every.map_or("off".to_string(), |e| e.to_string()),
        had.map_or("off".to_string(), |(e, n)| format!("{e}:{n}")),
        next.field.material_len(),
        lattice_line(&next)
    );
    Ok(())
}

/// [definition; the lead, November 18, the audit of that day §1.4] `set-frontier STATE STATE_SHA EIGHTHS OUT`: **a learner whose pass reads
/// a share of its stretches at the frontier** ([`holonics_engine::field::StorePass::frontier`]): `EIGHTHS` of every eight stretches, keyed by
/// the stretch's count, are the context known and the next place alone open ([`holonics_engine::passage::frontier_state_of`]), the state
/// a writer in place order meets; zero takes the share off. Every other line byte for byte, read back and checked. The share is law and
/// is carried in the learner's state. It writes a new state.
pub fn set_frontier(args: &[String]) -> Result<()> {
    // [the lead, November 18, the frontier record §6] With the word `before` last, the frontier's stretches are read as known streams
    // ([`holonics_engine::field::StorePass::before`]); without it they are read as the law reads any region.
    // With the word `strand` last they are read by two streams ([`holonics_engine::field::StorePass::strand`]): every place compared.
    // A last word `past` after either: their odd strand contacts face the past ([`holonics_engine::field::StorePass::past`]).
    // [the record of the two streams §15] A last word `second` after either, or after `past`: their row of the site after reads the second
    // site before ([`holonics_engine::field::StorePass::second`]).
    let second = (args.len() == 7 || args.len() == 8) && args[args.len() - 1] == "second";
    let words = args.len() - usize::from(second);
    let past = words == 7 && args[6] == "past";
    let reading = if words == 6 || past { args.get(5).map(String::as_str) } else { None };
    let (known, strand) = (reading == Some("before"), reading == Some("strand"));
    if words != 5 && !known && !strand {
        return Err("set-frontier STATE STATE_SHA EIGHTHS OUT [before | strand [past] [second]]".into());
    }
    let text = String::from_utf8(pinned_read(&args[1], &args[2], STATE_BUDGET)?)?;
    let share: u64 = args[3].parse()?;
    let out = Path::new(&args[4]);
    if out.exists() {
        return Err(format!("{} exists", out.display()).into());
    }
    if share > 8 {
        return Err("a frontier's share past eight of every eight stretches".into());
    }
    let learner = Learner::from_text(&text).map_err(|e| e.to_string())?;
    let before = learner.pass.clone().ok_or("a state with no pass line")?;
    if before.frontier == share && before.before == known && before.strand == strand && before.past == past && before.second == second {
        return Err("a state whose frontier share and reading are already those".into());
    }
    if (known || strand) && share == 0 {
        return Err("known streams and two streams read the frontier's stretches: a share of zero has none".into());
    }
    let (written, lines, differing) = with_pass(&text, &learner, StorePass { frontier: share, before: known, strand, past, second, ..before.clone() })?;
    std::fs::write(out, &written)?;
    println!("SET_FRONTIER share={share} known_streams={known} two_streams={strand} past={past} second={second} before={} before_known_streams={} before_two_streams={} stretches={} slices={} lines={lines} differing_line={differing}", before.frontier, before.before, before.strand, before.stretches, slices_text(&before));
    Ok(())
}

/// [definition; the lead, November 18, the record of the two streams §11] `open-level STATE STATE_SHA OUT`: **the learner whose level is
/// opened to one-sided streams** ([`Learner::level_before`]): the block a passage read by two streams takes the epoch before each place
/// through, at zero, so every face reads as before. Before it writes, the founded text is read back as itself, and its lines are judged:
/// the glue's line and the lines that hold a word an entry (the two moments', and where the state carries them the entries' rates and the
/// step's remainder) each keep every standing word and end in the block's zeros (the rates' in the base rate); every other line is
/// equal. Anything else is refused and nothing is written. The block is law and is carried in the learner's state.
pub fn open_level(args: &[String]) -> Result<()> {
    if args.len() != 4 {
        return Err("open-level STATE STATE_SHA OUT".into());
    }
    let text = String::from_utf8(pinned_read(&args[1], &args[2], STATE_BUDGET)?)?;
    let out = Path::new(&args[3]);
    if out.exists() {
        return Err(format!("{} exists", out.display()).into());
    }
    let learner = Learner::from_text(&text).map_err(|e| e.to_string())?;
    if learner.to_text() != text {
        return Err("a state that does not read and write back byte for byte".into());
    }
    let founded = learner.level_before().map_err(|e| e.to_string())?;
    let written = founded.to_text();
    if Learner::from_text(&written).map_err(|e| e.to_string())?.to_text() != written {
        return Err("a founded learner that does not read back as itself".into());
    }
    let (old_m, new_m) = (learner.field.material_len(), founded.field.material_len());
    let block = new_m - old_m;
    let (la, lb): (Vec<&str>, Vec<&str>) = (text.lines().collect(), written.lines().collect());
    if la.len() != lb.len() {
        return Err(format!("a founding that wrote {} lines for {}", lb.len(), la.len()).into());
    }
    let (mut grown, mut equal) = (0usize, 0usize);
    for (n, (x, y)) in la.iter().zip(&lb).enumerate() {
        if x == y {
            equal += 1;
            continue;
        }
        // A grown line: the standing words, then the block's words, each the same (zero, or the base rate on the rates' line).
        let rest = y.strip_prefix(x).ok_or_else(|| format!("line {}: a founded line that does not keep its standing words", n + 1))?;
        let added: Vec<&str> = rest.split(' ').filter(|w| !w.is_empty()).collect();
        let rate = learner.rate_bits.to_string();
        if added.len() != block || !(added.iter().all(|w| *w == "0") || added.iter().all(|w| *w == rate)) {
            return Err(format!("line {}: a founded line that grew by {} words where the block holds {block}, or by words that are not its opening", n + 1, added.len()).into());
        }
        grown += 1;
    }
    if grown < 3 {
        return Err(format!("a founding that grew {grown} lines: the glue's and the two moments' are three").into());
    }
    std::fs::write(out, &written)?;
    println!("OPEN_LEVEL entries_before={old_m} entries={new_m} block={block} lines={} grown={grown} equal={equal}", la.len());
    Ok(())
}

/// [measurement; the lead, November 18, the audit of that day (decide the level)] `zero-level-return STATE STATE_SHA OUT`: **a control for
/// the level**: the state with its level's prolongation, `B` and `b_B`, set to zero (every other entry, moment and line as it stands), so a
/// reading of it is the field's faces with the level unheard. A ruler's state: never trained from. Refused on a state with no level.
pub fn zero_level_return(args: &[String]) -> Result<()> {
    if args.len() != 4 {
        return Err("zero-level-return STATE STATE_SHA OUT".into());
    }
    let text = String::from_utf8(pinned_read(&args[1], &args[2], STATE_BUDGET)?)?;
    let out = Path::new(&args[3]);
    if out.exists() {
        return Err(format!("{} exists", out.display()).into());
    }
    let mut learner = Learner::from_text(&text).map_err(|e| e.to_string())?;
    let width = learner.field.declaration.width;
    let scale = learner.field.scale.as_deref_mut().ok_or("a state with no level")?;
    let (_, _, b, _, len) = scale.glue_offsets(width);
    let moved = scale.glue[b..len].iter().filter(|&&v| v != 0).count();
    scale.glue[b..len].fill(0);
    std::fs::write(out, learner.to_text())?;
    println!("ZERO_LEVEL_RETURN entries={} nonzero_before={moved}", len - b);
    Ok(())
}

/// [definition; the lead, November 17, the founding records] `found-closed STATE STATE_SHA CLOSED CLOSED_SHA OUT`: **the closed characters
/// founded from a ruler's words** ([`Learner::with_closed`]). `CLOSED` is little-endian 32-bit words: `E`, then the keys (`A × 2E` on
/// `2^(−16)`: a class's `E` real parts, then its `E` imaginary parts), then the odds (`heads` rows of `D` on `2^(−24)`, then a bias a head
/// on `2^(−16)`). The card refuses the founded state until the closed face's realization is built.
pub fn found_closed(args: &[String]) -> Result<()> {
    if args.len() != 6 {
        return Err("found-closed STATE STATE_SHA CLOSED CLOSED_SHA OUT".into());
    }
    let text = String::from_utf8(pinned_read(&args[1], &args[2], STATE_BUDGET)?)?;
    let bytes = pinned_read(&args[3], &args[4], READ_BUDGET as usize)?;
    if bytes.len() % 4 != 0 || bytes.len() < 4 {
        return Err("a closed characters' file that is not whole 32-bit words".into());
    }
    let words: Vec<i32> = bytes.chunks_exact(4).map(|w| i32::from_le_bytes([w[0], w[1], w[2], w[3]])).collect();
    let out = Path::new(&args[5]);
    if out.exists() {
        return Err(format!("{} exists", out.display()).into());
    }
    let learner = Learner::from_text(&text).map_err(|e| e.to_string())?;
    let d = learner.field.declaration;
    let closed = usize::try_from(words[0]).map_err(|_| "a count of closed characters below zero")?;
    let keys_len = d.alphabet * 2 * closed;
    if words.len() != 1 + keys_len + d.heads * (d.width + 1) {
        return Err("a closed characters' file that is not its count, its keys and its odds".into());
    }
    let founded = learner.with_closed(closed, &words[1..1 + keys_len], &words[1 + keys_len..]).map_err(|e| e.to_string())?;
    let written = founded.to_text();
    let back = Learner::from_text(&written).map_err(|e| e.to_string())?;
    if back.to_text() != written || back.field != founded.field || back.pass != learner.pass {
        return Err("a founded learner that does not read back as itself with its pass".into());
    }
    std::fs::write(out, &written)?;
    let l = founded.field.layout().clone();
    let on_ring = (0..d.alphabet).filter(|a| founded.field.theta[l.closed_key + a * 2 * closed..l.closed_key + (a + 1) * 2 * closed].iter().any(|&v| v != 0)).count();
    let standing = founded.field.theta[l.closed_odds..l.closed_odds + d.heads * d.width].iter().filter(|&&v| v != 0).count();
    println!("FOUND_CLOSED closed={closed} classes_on_ring={on_ring} odds_rows_nonzero={standing} odds_biases={:?} material_before={} material_after={}", &founded.field.theta[l.closed_odds_bias..l.closed_odds_bias + d.heads], learner.field.material_len(), founded.field.material_len());
    Ok(())
}

/// [definition; the lead, November 30, Brandon's message of 19:24 UTC] `found-circle-bank STATE STATE_SHA KEYS KEYS_SHA LO HI OUT`: **the
/// state with a bank of circles** at the prime periods from `LO` to `HI` samples, each the first prime past the one before times
/// `1 + 1/(2π)` ([`holonics_engine::carry::bank_periods`]), two circles a period (one scanning from each side), each a free turn that
/// closes in its period and holds two of its turns ([`holonics_engine::field::Learner::with_circle_bank`]); every face the state's before
/// it, bit for bit, every other line kept and the state read back.
pub fn found_circle_bank(args: &[String]) -> Result<()> {
    // [the lead, November 30, GUESS_B1 (e)] With the word `held` the bank's form (each circle's turn and leak rows and biases, and its pump's
    // where the field is pumped) stands at the held rate (`HELD_RATE`, the state's own rates line), every other entry at the rate it had:
    // the gene's periods and group are handed at founding and held, and the deposit locates only what drives each circle and what her face
    // reads from it. Why: founded free, the per-sample deposit moved the bank's periods (41..307 to 29..80) and spent its memory (two turns
    // to 8..36 samples) within 1,000 sections (`agent-inferred` from that read and the symbol word's gene clause).
    let held = args.get(10).map(String::as_str) == Some("held");
    // [the lead, November 30, GUESS_B2's miss read by the orchestration record's pins (§5): the held bank is a warp with no stress on the
    // face, its columns of W founded at zero] With `readout=BITS` after `held`, the bank's own contacts (their drives a, b and biases and
    // their columns of W) step at 2^(−BITS), every other entry at the rate it had: the arm's one change is how fast the face takes up the
    // bank. A rate is a learner's state and changes as an arm (CLAUDE.md, a line's lap).
    let readout: Option<u32> = match args.get(11).and_then(|w| w.strip_prefix("readout=")) {
        Some(b) => Some(b.parse()?),
        None => None,
    };
    if !(args.len() == 10 || (args.len() == 11 && held) || (args.len() == 12 && held && readout.is_some())) {
        return Err("found-circle-bank STATE STATE_SHA MEAN MEAN_SHA KEYS KEYS_SHA LO HI OUT [held [readout=BITS]]".into());
    }
    if readout.is_some_and(|b| b == 0 || b >= 32) {
        return Err("a readout rate under one bit or past thirty-one".into());
    }
    let read = |path: &str, sha: &str| -> Result<Learner> {
        let text = pinned_read(path, sha, STATE_BUDGET)?;
        let learner = Learner::from_text(std::str::from_utf8(&text)?).map_err(|e| e.to_string())?;
        if learner.to_text().as_bytes() != text.as_slice() {
            return Err("a state that does not read and write back byte for byte".into());
        }
        Ok(learner)
    };
    let (end, mean) = (read(&args[1], &args[2])?, read(&args[3], &args[4])?);
    let keys = pinned_read(&args[5], &args[6], STATE_BUDGET)?;
    let (lo, hi): (u32, u32) = (args[7].parse()?, args[8].parse()?);
    let out = Path::new(&args[9]);
    if out.exists() {
        return Err("a founded state's path that exists".into());
    }
    let periods = holonics_engine::carry::bank_periods(lo, hi);
    // A lattice is folded back, the bank founded on the end and on the mean alike, and the lattice founded again from the banked mean
    // (`found-level-lane`'s order); the lattice's window keeps its count and opens again over the grown material.
    let latticed = end.lattice.is_some();
    let window = end.lattice.as_ref().and_then(|l| l.window.as_ref()).map(|w| w.every);
    let founded = end.unlatticed().map_err(|e| e.to_string())?.with_circle_bank(&periods, &keys).map_err(|e| e.to_string())?;
    let founded = if latticed {
        let banked_mean = mean.unlatticed().map_err(|e| e.to_string())?.with_circle_bank(&periods, &keys).map_err(|e| e.to_string())?;
        let founded = founded.with_lattice_from(&banked_mean).map_err(|e| e.to_string())?;
        if window.is_some() { founded.with_lattice_window(window).map_err(|e| e.to_string())? } else { founded }
    } else {
        founded
    };
    // Each bank circle's chart as its read part holds it: the turn's and the leak's largest distance from the chart, in grains.
    let (c0, c1) = (end.field.declaration.carry, founded.field.declaration.carry);
    let whole = founded.whole_material();
    let off = founded.field.carry_bias_at();
    let mut far = (0i64, 0i64);
    for (i, &p) in periods.iter().enumerate() {
        let (q, ell) = holonics_engine::carry::bank_chart(p).map_err(|e| e.to_string())?;
        for c in [c0 + 2 * i, c0 + 2 * i + 1] {
            let (rq, rl) = (founded.field.theta[off + c], founded.field.theta[off + c1 + c]);
            far = (far.0.max((i64::from(rq) - i64::from(q)).abs()), far.1.max((i64::from(rl) - i64::from(ell)).abs()));
            if whole[off + c] != i64::from(q) || whole[off + c1 + c] != i64::from(ell) {
                return Err("a bank circle whose whole word is not its chart".into());
            }
        }
    }
    let mut founded = founded;
    let mut held_entries = 0usize;
    if held {
        // the held rate the unit bank's readout is held at (`hold-bank-read`): a step releases to zero and the leak passes it by
        let mut rates = founded.entry_rates();
        if rates.len() != founded.field.material_len() {
            return Err("a state whose rates are not one an entry".into());
        }
        let dw = founded.field.declaration.width;
        let (rows, biases) = (founded.field.carry_rows_at(), off);
        let pump = founded.field.pump_at();
        for c in c0..c1 {
            for k in (rows + c * dw..rows + (c + 1) * dw).chain(rows + (c1 + c) * dw..rows + (c1 + c + 1) * dw).chain([biases + c, biases + c1 + c]) {
                rates[k] = holonics_engine::field::HELD_RATE;
                held_entries += 1;
            }
            if let Some((prow, pbias)) = pump {
                for k in (prow + c * dw..prow + (c + 1) * dw).chain(prow + (c1 + c) * dw..prow + (c1 + c + 1) * dw).chain([pbias + c, pbias + c1 + c]) {
                    rates[k] = holonics_engine::field::HELD_RATE;
                    held_entries += 1;
                }
            }
        }
        if let Some(bits) = readout {
            let d = founded.field.declaration;
            let (f, half) = (d.contacts, d.contacts / 2);
            let first = d.carry_first();
            let (a, a_bias, b, b_bias, w) = founded.field.contact_charts_at();
            for c in c0..c1 {
                for e in [first + c, half + first + c] {
                    for k in (a + e * dw..a + (e + 1) * dw).chain(b + e * dw..b + (e + 1) * dw).chain([a_bias + e, b_bias + e]).chain((0..dw).map(|r| w + r * f + e)) {
                        rates[k] = bits;
                    }
                }
            }
        }
        founded.own_rates = Some(rates);
    }
    let written = founded.to_text();
    if Learner::from_text(&written).map_err(|e| e.to_string())?.to_text() != written {
        return Err("a founded learner that does not read back as itself".into());
    }
    std::fs::write(out, &written)?;
    println!("FOUND_CIRCLE_BANK_HELD held={held} entries={held_entries}");
    println!(
        "FOUND_CIRCLE_BANK periods={} circles_before={c0} circles_after={c1} material_before={} material_after={} lattice={latticed} read_turn_off={} read_leak_off={}",
        periods.iter().map(u32::to_string).collect::<Vec<_>>().join(","),
        end.field.material_len(),
        founded.field.material_len(),
        far.0,
        far.1
    );
    Ok(())
}

/// [definition; the lead, November 18, the record of the two streams §19] `grow-carry STATE STATE_SHA KEYS KEYS_SHA CIRCLES OUT`: **a state
/// with `CIRCLES` more carry circles** ([`holonics_engine::field::Learner::more_carry`]), founded as its first were, the draws read from
/// the key stream past every draw the learner has read. The state is read and must write back byte for byte; the founded learner must read
/// back as itself with the passage's place, the parts' rates, the laps and the rate it stood at; every standing entry of the material is
/// carried once with its value (checked here against the field's own founding). Its line `GROW_CARRY` gives the circles, the contacts, the
/// material's entries and the drawn key bytes before and after. On the host: it opens no card and trains nothing. That the founding keeps
/// every face is the engine's test's (`more_carry_circles_keep_every_face_every_standing_circle_and_a_towers_level`) and, on a line's
/// state, a held read of the founded state set against the same state's read before it.
pub fn grow_carry(args: &[String]) -> Result<()> {
    if args.len() != 7 {
        return Err("grow-carry STATE STATE_SHA KEYS KEYS_SHA CIRCLES OUT".into());
    }
    let text = pinned_read(&args[1], &args[2], STATE_BUDGET)?;
    let learner = Learner::from_text(std::str::from_utf8(&text)?).map_err(|e| e.to_string())?;
    if learner.to_text().as_bytes() != text.as_slice() {
        return Err("a state that does not read and write back byte for byte".into());
    }
    let keys = pinned_read(&args[3], &args[4], STATE_BUDGET)?;
    let circles: usize = args[5].parse().map_err(|_| "a count of carry circles that is no number")?;
    let out = Path::new(&args[6]);
    if out.exists() {
        return Err("a founded state's path that exists".into());
    }
    let founded = learner.more_carry(circles, &keys).map_err(|e| e.to_string())?;
    let rest = keys.get(learner.drawn..).ok_or("fewer key bytes than the learner has drawn")?;
    let (field, from) = learner.field.more_carry(circles, rest).map_err(|e| e.to_string())?;
    if field != founded.field {
        return Err("the learner's founding and the field's differ".into());
    }
    let (old_all, new_all): (Vec<i32>, Vec<i32>) = (learner.field.material().copied().collect(), founded.field.material().copied().collect());
    let mut carried = vec![0u8; old_all.len()];
    for (k, o) in from.iter().enumerate() {
        if let Some(i) = *o {
            if new_all[k] != old_all[i] {
                return Err("a standing entry that the founding did not carry with its value".into());
            }
            carried[i] = carried[i].saturating_add(1);
        }
    }
    if from.len() != new_all.len() || carried.iter().any(|&n| n != 1) {
        return Err("a founding that did not carry every standing entry once".into());
    }
    let written = founded.to_text();
    let back = Learner::from_text(&written).map_err(|e| e.to_string())?;
    if back.to_text() != written || back.field != founded.field || back.pass != learner.pass || back.rate_parts != learner.rate_parts || back.laps != learner.laps || back.rate_bits != learner.rate_bits {
        return Err("a founded learner that does not read back as itself with its pass, its parts' rates, its laps and its rate".into());
    }
    std::fs::write(out, &written)?;
    let (od, nd) = (learner.field.declaration, founded.field.declaration);
    println!(
        "GROW_CARRY circles_before={} circles_after={} contacts_before={} contacts_after={} material_before={} material_after={} fine_before={} fine_after={} drawn_before={} drawn_after={} new_entries={}",
        od.carry,
        nd.carry,
        od.contacts,
        nd.contacts,
        old_all.len(),
        new_all.len(),
        learner.field.theta.len(),
        founded.field.theta.len(),
        learner.drawn,
        founded.drawn,
        from.iter().filter(|o| o.is_none()).count()
    );
    Ok(())
}

/// [definition; agent-inferred, November 16, Athena alpha's cold-restart box (#404)] `restore-store STATE STATE_SHA`: **a saved state restored
/// cold**: the state read into a learner in a fresh process and written back as text, its bytes compared with the file's. A reading: it writes
/// nothing. Its line `STORE_RESTORE` gives the state's octets, its learner's laps, drawn keys and material entries, and whether the restored
/// state writes the same bytes. With gate 3's reproduction (a cold process from a saved state codes the line's sections and reads the
/// line's cavity table byte for byte), it is the engine's receipt that a restart keeps what the line learned.
pub fn restore(args: &[String]) -> Result<()> {
    if args.len() != 3 {
        return Err("restore-store STATE STATE_SHA".into());
    }
    let started = std::time::Instant::now();
    let bytes = pinned_read(&args[1], &args[2], STATE_BUDGET)?;
    let text = std::str::from_utf8(&bytes)?;
    let learner = Learner::from_text(text).map_err(|e| e.to_string())?;
    let written = learner.to_text();
    let equal = written.as_bytes() == bytes.as_slice();
    let first = written.as_bytes().iter().zip(bytes.iter()).position(|(a, b)| a != b).map_or("-".to_string(), |k| k.to_string());
    println!(
        "STORE_RESTORE octets={} written_octets={} laps={} drawn={} entries={} equal={equal} first_unequal_octet={first} ms={}",
        bytes.len(),
        written.len(),
        learner.laps,
        learner.drawn,
        learner.field.material_len(),
        started.elapsed().as_millis()
    );
    if !equal {
        return Err("the restored state does not write the saved bytes".into());
    }
    Ok(())
}

/// [definition; agent-inferred, November 15, the record of the states a field trains on, §5 item 1] `own-states STATE STATE_SHA OUT`: **a
/// state whose training states are the field's own**: the state with its pass line's word `own` set ([`StorePass`]), its place in the pass
/// kept, so the cut goes on over the same stretches and each stretch's state is the release's own at a crossing of its octaves
/// ([`holonics_engine::passage::own_state_of`]); every other line byte for byte, read back and checked. Refused where the state's states
/// are already its own.
pub fn own_states(args: &[String]) -> Result<()> {
    if args.len() != 4 {
        return Err("own-states STATE STATE_SHA OUT".into());
    }
    let text = String::from_utf8(pinned_read(&args[1], &args[2], STATE_BUDGET)?)?;
    let out = Path::new(&args[3]);
    if out.exists() {
        return Err(format!("{} exists", out.display()).into());
    }
    let learner = Learner::from_text(&text).map_err(|e| e.to_string())?;
    let before = learner.pass.clone().ok_or("a state with no pass line")?;
    if before.own {
        return Err("a state whose training states are already its own".into());
    }
    let (written, lines, differing) = with_pass(&text, &learner, StorePass { own: true, ..before.clone() })?;
    std::fs::write(out, &written)?;
    println!("OWN_STATES stretches={} slices={} lines={lines} differing_line={differing}", before.stretches, slices_text(&before));
    Ok(())
}

/// [measurement; theory, November 12, P49 item 4] `write-store UNITS UNITS_SHA STORE STORE_SHA KEYS KEYS_SHA CODEC CODEC_SHA DOCUMENTS PROMPT RUN
/// OUT STATE STATE_SHA`: **the release from held prompts**. On the store's held role, for each slice in the store's order, its first
/// `DOCUMENTS` pieces that open their document and hold at least `PROMPT + RUN` places; a problem is the piece's first `PROMPT` places and
/// `RUN` open places. The release is the tower's as it stands, its law fixed here: [`holonics_engine::field::Constitution::sample_runs`] over
/// every problem at once with `sweeps = RUN` (one place a read), `refine = REFINE` (0 where none is given), the codec's void, the key file's seed, `run_bound = 0`, the
/// near tail, the keyed order within an octave, no given lengths, no one-end draw, a sweep that always goes on and no observer: the store's
/// writer state run from `k = 0` upward, by octaves of distance from the prompt. `OUT` is created new; each problem writes three files of
/// raw bytes (`SLICE_NN.prompt`, `SLICE_NN.written`, the codec's decode up to the first void, and `SLICE_NN.reference`, the piece's next
/// `RUN` places), and one line (`STORE_WRITE`: its slice, its document, the places written before a void and the release's reads); a closing
/// line holds the card's counters and the time. A reading: the state is not touched.
/// The held problems the writer and the prompt's reading meet: `DOCUMENTS` held pieces a slice that open and hold `PROMPT + RUN` places, each
/// its slice, its document, its prompt's classes, its prompt's bytes and its reference continuation's bytes.
#[allow(clippy::type_complexity, reason = "a problem's five parts, named at the one place they are built")]
fn held_problems<'n>(store: &Path, counts: &HashMap<(String, String), (u64, u128)>, names: &[&'n str], codec: &Codec, documents: usize, prompt: usize, run: usize) -> Result<Vec<(&'n str, u64, Vec<usize>, Vec<u8>, Vec<u8>)>> {
    let mut problems: Vec<(&str, u64, Vec<usize>, Vec<u8>, Vec<u8>)> = Vec::new();
    for &name in names {
        let mut slice = open_slice(store, "held", name, counts)?;
        let chosen: Vec<usize> = (0..slice.pieces.len()).filter(|&k| slice.pieces[k].opens && slice.pieces[k].places() >= (prompt + run) as u64).take(documents).collect();
        for k in chosen {
            let bytes = slice.bytes(k, 0, (prompt + run) as u64)?;
            let classes = codec.encode(&bytes[..prompt])?;
            if classes.len() != prompt {
                return Err("a prompt whose bytes are not one class each".into());
            }
            problems.push((name, slice.pieces[k].document, classes, bytes[..prompt].to_vec(), bytes[prompt..].to_vec()));
        }
    }
    if problems.is_empty() {
        return Err("no held piece holds the prompt and the run".into());
    }
    Ok(problems)
}

/// [measurement; agent-inferred, November 16, Athena alpha's answer box (#404) and the theory thread's acceptance (d) of 16:02 UTC]
/// `read-prompt UNITS UNITS_SHA STORE STORE_SHA KEYS KEYS_SHA CODEC CODEC_SHA DOCUMENTS PROMPT RUN STATE STATE_SHA`: **whether a continuation
/// is read from its own prompt.** For each of the writer's held problems the reference continuation is coded with every one of its places
/// open, beside its own prompt and beside a foil, the next problem's prompt of the same slice (the last takes the first's), the region the
/// writer's first read meets (the prompt resolved, the run open). A continuation that depends on its prompt codes lower beside its own. Each
/// problem's line gives both codes over the run in millionths of a bit a place and their difference, and by octave of the place's distance
/// from the prompt (`1`, `2–3`, `4–7`, … places in), so the nearest places, where a prompt can reach first, stand beside the far ones; each
/// slice's line sums its problems. A reading: the state is read, never written; the texts stay unprinted (the held documents are private).
pub fn read_prompt(args: &[String], realization: &mut dyn Realization) -> Result<()> {
    if args.len() != 14 {
        return Err("read-prompt UNITS UNITS_SHA STORE STORE_SHA KEYS KEYS_SHA CODEC CODEC_SHA DOCUMENTS PROMPT RUN STATE STATE_SHA".into());
    }
    let started = std::time::Instant::now();
    refuse_variables("read-prompt")?;
    let units = units_of(&args[1], &args[2])?;
    if !units.merges().is_empty() {
        return Err("the store's cut is on bytes: a units file of merges is refused".into());
    }
    let store = Path::new(&args[3]);
    let counts = store_counts(std::str::from_utf8(&pinned_read(&store.join("STORE.tsv").to_string_lossy(), &args[4], READ_BUDGET as usize)?)?)?;
    let _keys = pinned_read(&args[5], &args[6], READ_BUDGET as usize)?;
    let codec = Codec::from_text(&String::from_utf8(pinned_read(&args[7], &args[8], READ_BUDGET as usize)?)?, units)?;
    let (documents, prompt, run) = (positive(&args[9])?, positive(&args[10])?, positive(&args[11])?);
    let learner = Learner::from_text(std::str::from_utf8(&pinned_read(&args[12], &args[13], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
    if learner.field.declaration.alphabet != codec.alphabet() {
        return Err("a state whose alphabet is not its codec's".into());
    }
    let law = learner.pass.clone().ok_or("a state with no pass line: read-prompt reads a state of the store's line")?;
    let names = role_names(&counts, "held");
    let problems = held_problems(store, &counts, &names, &codec, documents, prompt, run)?;
    // The continuation's classes (a byte a class, as the prompt's).
    let runs: Vec<Vec<usize>> = problems.iter().map(|p| codec.encode(&p.4)).collect::<std::result::Result<Vec<_>, _>>()?;
    if runs.iter().any(|r| r.len() != run) {
        return Err("a continuation whose bytes are not one class each".into());
    }
    // Each problem's foil: the next problem of its slice, the slice's last taking its first.
    let foil_of: Vec<usize> = (0..problems.len())
        .map(|k| {
            let name = problems[k].0;
            let same: Vec<usize> = (0..problems.len()).filter(|&j| problems[j].0 == name).collect();
            let at = same.iter().position(|&j| j == k).unwrap_or(0);
            same[(at + 1) % same.len()]
        })
        .collect();
    println!("PROMPT_LAW problems={} documents={documents} prompt={prompt} run={run} alphabet={} pairs_bound={} sites_bound={} ms={}", problems.len(), codec.alphabet(), law.pairs, law.sites, started.elapsed().as_millis());
    // The regions: for problem `k`, its own (`2k`) and its foil's (`2k + 1`) prompt with its continuation open.
    let regions: Vec<OwnedRegion> = (0..problems.len())
        .flat_map(|k| {
            [k, foil_of[k]].into_iter().map(move |p| (k, p))
        })
        .map(|(k, p)| {
            let mut classes = problems[p].2.clone();
            classes.extend_from_slice(&runs[k]);
            let mut open = vec![false; prompt];
            open.extend(std::iter::repeat_n(true, run));
            OwnedRegion::plain(classes, open)
        })
        .collect();
    const OCTAVES: usize = 9;
    let octave = |d: usize| -> usize { ((usize::BITS - 1 - d.leading_zeros()) as usize).min(OCTAVES - 1) };
    // Per problem: [own, foil] codes summed by octave, on `2^(−20)` bits, and the places in each octave.
    let mut sums: Vec<[[i128; OCTAVES]; 2]> = vec![[[0; OCTAVES]; 2]; problems.len()];
    let mut in_octave = [0usize; OCTAVES];
    for d in 1..=run {
        in_octave[octave(d)] += 1;
    }
    let mut at = 0usize;
    let mut batches = 0usize;
    while at < regions.len() {
        let (mut in_pairs, mut in_sites, mut end) = (0u64, 0u64, at);
        while end < regions.len() {
            let s = regions[end].classes.len() as u64;
            if in_sites > 0 && (in_pairs + s * s > law.pairs || in_sites + s > law.sites) {
                break;
            }
            (in_pairs, in_sites, end) = (in_pairs + s * s, in_sites + s, end + 1);
        }
        let faces = realization.read_faces(&learner.field, &views_of(&regions[at..end])).map_err(|e| e.to_string())?;
        for (r, faces) in (at..end).zip(faces) {
            let (k, side) = (r / 2, r % 2);
            for (t, face) in faces.iter().enumerate().skip(prompt) {
                let face = face.as_ref().ok_or("an open place without a face")?;
                sums[k][side][octave(t - prompt + 1)] += face.code(runs[k][t - prompt]) as i128;
            }
        }
        batches += 1;
        at = end;
    }
    let micro = |code: i128, places: usize| -> i128 { if places == 0 { 0 } else { code * 1_000_000 / ((places as i128) << 20) } };
    let mut index: HashMap<&str, usize> = HashMap::new();
    let mut by_slice: Vec<(&str, [[i128; OCTAVES]; 2], usize)> = Vec::new();
    for (k, p) in problems.iter().enumerate() {
        let i = index.entry(p.0).or_insert(0);
        let stem = format!("{}_{:02}", p.0, *i);
        *i += 1;
        let total = |side: usize| sums[k][side].iter().sum::<i128>();
        let octaves: Vec<String> = (0..OCTAVES).filter(|&o| in_octave[o] > 0).map(|o| format!("{}", micro(sums[k][1][o] - sums[k][0][o], in_octave[o]))).collect();
        println!("PROMPT problem={stem} document={} foil={} own={} foil_code={} foil_less_own={} by_octave_foil_less_own={}", p.1, foil_of[k], micro(total(0), run), micro(total(1), run), micro(total(1) - total(0), run), octaves.join(","));
        match by_slice.iter_mut().find(|e| e.0 == p.0) {
            Some(e) => {
                for side in 0..2 {
                    for o in 0..OCTAVES {
                        e.1[side][o] += sums[k][side][o];
                    }
                }
                e.2 += 1;
            }
            None => by_slice.push((p.0, sums[k], 1)),
        }
    }
    for (name, s, n) in &by_slice {
        let total = |side: usize| s[side].iter().sum::<i128>();
        let octaves: Vec<String> = (0..OCTAVES).filter(|&o| in_octave[o] > 0).map(|o| format!("{}", micro(s[1][o] - s[0][o], in_octave[o] * n))).collect();
        println!("PROMPT_SLICE slice={name} problems={n} own={} foil_code={} foil_less_own={} by_octave_foil_less_own={}", micro(total(0), run * n), micro(total(1), run * n), micro(total(1) - total(0), run * n), octaves.join(","));
    }
    println!("PROMPT_DONE problems={} batches={batches} {} ms={}", problems.len(), counters_text(realization), started.elapsed().as_millis());
    Ok(())
}

/// [measurement; agent-inferred, November 16, the theory thread's writer guesses W1 of 16:37 UTC] `read-writes UNITS UNITS_SHA STORE STORE_SHA
/// KEYS KEYS_SHA CODEC CODEC_SHA DOCUMENTS PROMPT RUN WRITES STATE STATE_SHA`: **a write's code beside its reference's.** For each of the
/// writer's held problems (the same choice as `write-store`'s), the written run read from `WRITES/{problem}.written` and the reference
/// continuation are each coded after the problem's prompt two ways: every place of the run open alone among the run's other places (the
/// one-place receiver, both sides known), and every place of the run open at once (the receiver of the writer's first read). A write that
/// the field reads as its own codes lower than the reference under the first; how the two receivers part says where the writer's draft
/// stands. Codes in millionths of a bit a place, over the written places before the first void (a write that voids early is coded on what
/// it wrote), the reference over its whole run; each slice's line sums its problems. A reading: nothing is written, the texts unprinted.
pub fn read_writes(args: &[String], realization: &mut dyn Realization) -> Result<()> {
    if args.len() != 15 {
        return Err("read-writes UNITS UNITS_SHA STORE STORE_SHA KEYS KEYS_SHA CODEC CODEC_SHA DOCUMENTS PROMPT RUN WRITES STATE STATE_SHA".into());
    }
    let started = std::time::Instant::now();
    refuse_variables("read-writes")?;
    let units = units_of(&args[1], &args[2])?;
    if !units.merges().is_empty() {
        return Err("the store's cut is on bytes: a units file of merges is refused".into());
    }
    let store = Path::new(&args[3]);
    let counts = store_counts(std::str::from_utf8(&pinned_read(&store.join("STORE.tsv").to_string_lossy(), &args[4], READ_BUDGET as usize)?)?)?;
    let _keys = pinned_read(&args[5], &args[6], READ_BUDGET as usize)?;
    let codec = Codec::from_text(&String::from_utf8(pinned_read(&args[7], &args[8], READ_BUDGET as usize)?)?, units)?;
    let (documents, prompt, run) = (positive(&args[9])?, positive(&args[10])?, positive(&args[11])?);
    let writes = Path::new(&args[12]);
    let learner = Learner::from_text(std::str::from_utf8(&pinned_read(&args[13], &args[14], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
    if learner.field.declaration.alphabet != codec.alphabet() {
        return Err("a state whose alphabet is not its codec's".into());
    }
    let law = learner.pass.clone().ok_or("a state with no pass line: read-writes reads a state of the store's line")?;
    let names = role_names(&counts, "held");
    let problems = held_problems(store, &counts, &names, &codec, documents, prompt, run)?;
    let mut index: HashMap<&str, usize> = HashMap::new();
    // Each problem: its stem, its write's classes and its reference's classes.
    let mut runs: Vec<(String, Vec<usize>, Vec<usize>)> = Vec::new();
    for p in &problems {
        let i = index.entry(p.0).or_insert(0);
        let stem = format!("{}_{:02}", p.0, *i);
        *i += 1;
        let written = std::fs::read(writes.join(format!("{stem}.written")))?;
        let w = codec.encode(&written)?;
        let r = codec.encode(&p.4)?;
        if r.len() != run {
            return Err("a reference whose bytes are not one class each".into());
        }
        runs.push((stem, w.into_iter().take(run).collect(), r));
    }
    println!("WRITES_LAW problems={} documents={documents} prompt={prompt} run={run} alphabet={} ms={}", problems.len(), codec.alphabet(), started.elapsed().as_millis());
    // The regions: for problem `k` and side `s` (0 the write, 1 the reference), the whole-open region, then one region a place.
    let mut jobs: Vec<(usize, usize, Option<usize>)> = Vec::new();
    for (k, (_, w, r)) in runs.iter().enumerate() {
        for (s, len) in [(0usize, w.len()), (1usize, r.len())] {
            if len == 0 {
                continue;
            }
            jobs.push((k, s, None));
            jobs.extend((0..len).map(|t| (k, s, Some(t))));
        }
    }
    let region_of = |&(k, s, at): &(usize, usize, Option<usize>)| -> OwnedRegion {
        let body = if s == 0 { &runs[k].1 } else { &runs[k].2 };
        let mut classes = problems[k].2.clone();
        classes.extend_from_slice(body);
        let mut open = vec![false; prompt];
        match at {
            None => open.extend(std::iter::repeat_n(true, body.len())),
            Some(t) => open.extend((0..body.len()).map(|u| u == t)),
        }
        OwnedRegion::plain(classes, open)
    };
    // Per problem and side: [one-place, all-open] codes on `2^(−20)` bits.
    let mut sums: Vec<[[i128; 2]; 2]> = vec![[[0; 2]; 2]; runs.len()];
    let mut at = 0usize;
    let mut batches = 0usize;
    while at < jobs.len() {
        let (mut in_pairs, mut in_sites, mut end) = (0u64, 0u64, at);
        while end < jobs.len() {
            let (k, s, _) = jobs[end];
            let n = (prompt + if s == 0 { runs[k].1.len() } else { runs[k].2.len() }) as u64;
            if in_sites > 0 && (in_pairs + n * n > law.pairs || in_sites + n > law.sites) {
                break;
            }
            (in_pairs, in_sites, end) = (in_pairs + n * n, in_sites + n, end + 1);
        }
        let regions: Vec<OwnedRegion> = jobs[at..end].iter().map(region_of).collect();
        let faces = realization.read_faces(&learner.field, &views_of(&regions)).map_err(|e| e.to_string())?;
        for (&(k, s, place), (faces, region)) in jobs[at..end].iter().zip(faces.iter().zip(&regions)) {
            for (t, face) in faces.iter().enumerate().skip(prompt) {
                if !region.unresolved[t] {
                    continue;
                }
                let face = face.as_ref().ok_or("an open place without a face")?;
                sums[k][s][usize::from(place.is_none())] += face.code(region.classes[t]) as i128;
            }
        }
        batches += 1;
        at = end;
    }
    let micro = |code: i128, places: usize| -> i128 { if places == 0 { 0 } else { code * 1_000_000 / ((places as i128) << 20) } };
    let mut by_slice: Vec<(&str, [[i128; 2]; 2], usize, usize)> = Vec::new();
    for (k, (stem, w, r)) in runs.iter().enumerate() {
        println!(
            "WRITES problem={stem} written_places={} write_one={} reference_one={} write_open={} reference_open={}",
            w.len(),
            micro(sums[k][0][0], w.len()),
            micro(sums[k][1][0], r.len()),
            micro(sums[k][0][1], w.len()),
            micro(sums[k][1][1], r.len())
        );
        let name = problems[k].0;
        match by_slice.iter_mut().find(|e| e.0 == name) {
            Some(e) => {
                for s in 0..2 {
                    for m in 0..2 {
                        e.1[s][m] += sums[k][s][m];
                    }
                }
                e.2 += w.len();
                e.3 += r.len();
            }
            None => by_slice.push((name, sums[k], w.len(), r.len())),
        }
    }
    for (name, s, wp, rp) in &by_slice {
        println!("WRITES_SLICE slice={name} written_places={wp} write_one={} reference_one={} write_open={} reference_open={}", micro(s[0][0], *wp), micro(s[1][0], *rp), micro(s[0][1], *wp), micro(s[1][1], *rp));
    }
    println!("WRITES_DONE problems={} regions={} batches={batches} {} ms={}", runs.len(), jobs.len(), counters_text(realization), started.elapsed().as_millis());
    Ok(())
}

/// [measurement; agent-inferred, November 16, the theory thread's anchor and answer reads of Build A] `read-forms UNITS UNITS_SHA KEYS
/// KEYS_SHA CODEC CODEC_SHA FORMS FORMS_SHA STATE STATE_SHA`: **a continuation coded after its own prompt.** `FORMS` is a table of rows
/// `label<TAB>prompt<TAB>run` (a line feed in a prompt or a run written `\n`), made by a ruler on the host from the arithmetic world's held
/// files (`tools/forms_table.py`): the same sum after `a + b = `, `a plus b equals ` and the foil `a plux b eqvals `, or a held record cut
/// after its `= `. Each row's region is its prompt resolved and its run open, the region the writer's first read meets, and each open place
/// is coded under its written byte. Each row's line gives the run's code in millionths of a bit a place and each place's code in order, so a
/// ruler sums them by form, by the operands' lengths, by the digit's place and by whether a carry entered it. A reading: the state is read,
/// never written. It runs on the card (`train`) or on the host's threads (`host`, beside the card's runs: it opens no card).
pub fn read_forms(args: &[String], realization: &mut dyn Realization) -> Result<()> {
    // [measurement; the theory thread's R1 of 19:12 UTC] With `one`, each place of the run is coded open alone, the rest of the run known
    // (the one-place receiver: the state a training mask meets where a digit's neighbours are known).
    // [measurement; the lead, November 16 23:00Z] With `carry=MILLI`, every open row carries its lock along the ticks at `γ = MILLI/1000`
    // ([`holonics_engine::field::Constitution::lock_carry`]), on the host's realization: a ruler's forward, read before the stage is a law.
    let (one, carry) = match (args.len(), args.get(11).map(String::as_str), args.get(12).and_then(|w| w.strip_prefix("carry="))) {
        (11, None, None) => (false, None),
        (12, Some("one"), None) => (true, None),
        (13, Some("one"), Some(m)) => (true, Some(crate::ruler::tension::carry_of(m)?)),
        _ => return Err("read-forms UNITS UNITS_SHA KEYS KEYS_SHA CODEC CODEC_SHA FORMS FORMS_SHA STATE STATE_SHA [one [carry=MILLI]]".into()),
    };
    let started = std::time::Instant::now();
    refuse_variables("read-forms")?;
    let units = units_of(&args[1], &args[2])?;
    if !units.merges().is_empty() {
        return Err("the store's cut is on bytes: a units file of merges is refused".into());
    }
    let _keys = pinned_read(&args[3], &args[4], READ_BUDGET as usize)?;
    let codec = Codec::from_text(&String::from_utf8(pinned_read(&args[5], &args[6], READ_BUDGET as usize)?)?, units)?;
    let table = String::from_utf8(pinned_read(&args[7], &args[8], READ_BUDGET as usize)?)?;
    let mut learner = Learner::from_text(std::str::from_utf8(&pinned_read(&args[9], &args[10], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
    if learner.field.declaration.alphabet != codec.alphabet() {
        return Err("a state whose alphabet is not its codec's".into());
    }
    learner.field.lock_carry = carry;
    let law = learner.pass.clone().ok_or("a state with no pass line: read-forms reads a state of the store's line")?;
    let unescape = |t: &str| t.replace("\\n", "\n");
    let mut rows: Vec<(String, usize, Vec<usize>)> = Vec::new();
    let mut regions: Vec<OwnedRegion> = Vec::new();
    for line in table.lines() {
        let w: Vec<&str> = line.split('\t').collect();
        let [label, prompt, run] = w[..] else { return Err("a forms row that is not three fields".into()) };
        let (p, r) = (codec.encode(unescape(prompt).as_bytes())?, codec.encode(unescape(run).as_bytes())?);
        if p.is_empty() || r.is_empty() {
            return Err("a forms row with an empty prompt or run".into());
        }
        let mut classes = p.clone();
        classes.extend_from_slice(&r);
        if one {
            for j in 0..r.len() {
                let mut open = vec![false; classes.len()];
                open[p.len() + j] = true;
                regions.push(OwnedRegion::plain(classes.clone(), open));
            }
        } else {
            let mut open = vec![false; p.len()];
            open.extend(std::iter::repeat_n(true, r.len()));
            regions.push(OwnedRegion::plain(classes, open));
        }
        rows.push((label.to_string(), p.len(), r));
    }
    if rows.is_empty() {
        return Err("a forms table of no rows".into());
    }
    println!("FORMS_LAW rows={} receiver={} alphabet={} pairs_bound={} sites_bound={} ms={}", rows.len(), if one { "one" } else { "open" }, codec.alphabet(), law.pairs, law.sites, started.elapsed().as_millis());
    let micro = |code: i128, places: usize| -> i128 { if places == 0 { 0 } else { code * 1_000_000 / ((places as i128) << 20) } };
    let (mut at, mut batches) = (0usize, 0usize);
    // Each region's row and its first open place: a row's places in order, one region a place under `one`.
    let owner: Vec<(usize, usize)> = rows.iter().enumerate().flat_map(|(k, r)| if one { (0..r.2.len()).map(|j| (k, j)).collect::<Vec<_>>() } else { vec![(k, 0)] }).collect();
    let mut codes_of: Vec<Vec<i128>> = rows.iter().map(|r| vec![0; r.2.len()]).collect();
    while at < regions.len() {
        let (mut in_pairs, mut in_sites, mut end) = (0u64, 0u64, at);
        while end < regions.len() {
            let s = regions[end].classes.len() as u64;
            if in_sites > 0 && (in_pairs + s * s > law.pairs || in_sites + s > law.sites) {
                break;
            }
            (in_pairs, in_sites, end) = (in_pairs + s * s, in_sites + s, end + 1);
        }
        let faces = realization.read_faces(&learner.field, &views_of(&regions[at..end])).map_err(|e| e.to_string())?;
        for (r, faces) in (at..end).zip(faces) {
            let (k, j0) = owner[r];
            let (_, prompt, run) = &rows[k];
            let places: Vec<usize> = if one { vec![j0] } else { (0..run.len()).collect() };
            for j in places {
                codes_of[k][j] = faces[prompt + j].as_ref().map(|f| f.code(run[j]) as i128).ok_or("an open place without a face")?;
            }
        }
        batches += 1;
        at = end;
    }
    for ((label, _, run), codes) in rows.iter().zip(&codes_of) {
        let total: i128 = codes.iter().sum();
        println!("FORMS_ROW label={label} prompt_places={} run_places={} code={} by_place={}", rows.iter().find(|r| &r.0 == label).map_or(0, |r| r.1), run.len(), micro(total, run.len()), codes.iter().map(|&c| micro(c, 1).to_string()).collect::<Vec<_>>().join(","));
    }
    println!("FORMS_DONE rows={} batches={batches} {} ms={}", rows.len(), counters_text(realization), started.elapsed().as_millis());
    Ok(())
}

/// [measurement; agent-inferred, November 16, Brandon's 17:06Z: how the words warp around the problems] `write-forms UNITS UNITS_SHA KEYS
/// KEYS_SHA CODEC CODEC_SHA FORMS FORMS_SHA RUN OUT STATE STATE_SHA [REFINE]`: **the writer after each prompt of a forms table** (the table
/// `read-forms` reads: `label<TAB>prompt<TAB>run`, a line feed written `\n`). Each row's prompt is released with `RUN` places open, by the
/// writer `write-store` runs (`sample_runs`: as many sweeps as places, `REFINE` passes after them, zero by default), the key file's seed.
/// `OUT/forms.written` holds a row a problem, `label<TAB>prompt<TAB>written<TAB>reference` with line feeds written `\n`, the written run
/// decoded up to its first void. A writing: the state is read, never written. It runs on the card (`train`) or on the host's threads
/// (`host`). The arithmetic world's tables are synthetic and GSM8K's test split is public, so `OUT` may be shown; a table made from a
/// private passage keeps its `OUT` private.
pub fn write_forms(args: &[String], realization: &mut dyn Realization) -> Result<()> {
    // [measurement; the lead, November 17] With `place` after `REFINE`, each octave's places are drawn in place order (the run written
    // left to right, each place on a read whose every earlier place is resolved), where the law draws them in a keyed order: a ruler's
    // comparison of what the order within an octave costs a write, read before any change of the release's law.
    let place_order = args.len() == 15 && args[14] == "place";
    if args.len() != 13 && args.len() != 14 && !place_order {
        return Err("write-forms UNITS UNITS_SHA KEYS KEYS_SHA CODEC CODEC_SHA FORMS FORMS_SHA RUN OUT STATE STATE_SHA [REFINE [place]]".into());
    }
    let started = std::time::Instant::now();
    refuse_variables("write-forms")?;
    let units = units_of(&args[1], &args[2])?;
    if !units.merges().is_empty() {
        return Err("the store's cut is on bytes: a units file of merges is refused".into());
    }
    let keys = pinned_read(&args[3], &args[4], READ_BUDGET as usize)?;
    let seed = u64::from_be_bytes(keys.get(keys.len().saturating_sub(8)..).filter(|w| w.len() == 8).ok_or("a key file of fewer than eight bytes")?.try_into()?);
    let codec = Codec::from_text(&String::from_utf8(pinned_read(&args[5], &args[6], READ_BUDGET as usize)?)?, units)?;
    let table = String::from_utf8(pinned_read(&args[7], &args[8], READ_BUDGET as usize)?)?;
    let run = positive(&args[9])?;
    let out = Path::new(&args[10]);
    let learner = Learner::from_text(std::str::from_utf8(&pinned_read(&args[11], &args[12], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
    let refine = match args.get(13) { Some(r) => r.parse::<usize>().map_err(|_| "REFINE is a count")?, None => 0 };
    if learner.field.declaration.alphabet != codec.alphabet() {
        return Err("a state whose alphabet is not its codec's".into());
    }
    let unescape = |t: &str| t.replace("\\n", "\n");
    let escape = |b: &[u8]| String::from_utf8_lossy(b).replace('\n', "\\n").replace('\t', "\\t");
    // [the lead, November 26] A row's prompt and reference may be `hex:` and their octets, two hex digits each, for a passage of any
    // octets (the wave's held documents); such a row's prompt, write and reference are written back as `hex:` too.
    let unhex = |h: &str| -> std::result::Result<Vec<u8>, String> {
        if h.len() % 2 != 0 {
            return Err("a hex row of an odd count of digits".into());
        }
        (0..h.len()).step_by(2).map(|k| u8::from_str_radix(&h[k..k + 2], 16).map_err(|e| e.to_string())).collect()
    };
    let hexed = |b: &[u8]| format!("hex:{}", b.iter().map(|o| format!("{o:02x}")).collect::<String>());
    let mut rows: Vec<(String, Vec<u8>, Vec<usize>, Vec<u8>)> = Vec::new();
    let mut hex_rows: Vec<bool> = Vec::new();
    for line in table.lines() {
        let w: Vec<&str> = line.split('\t').collect();
        let [label, prompt, reference] = w[..] else { return Err("a forms row that is not three fields".into()) };
        let hex = prompt.starts_with("hex:");
        hex_rows.push(hex);
        let field = |t: &str| -> std::result::Result<Vec<u8>, String> { if hex { unhex(t.strip_prefix("hex:").unwrap_or(t)) } else { Ok(unescape(t).into_bytes()) } };
        let bytes = field(prompt)?;
        let classes = codec.encode(&bytes)?;
        if classes.is_empty() {
            return Err("a forms row with an empty prompt".into());
        }
        rows.push((label.to_string(), bytes, classes, field(reference)?));
    }
    std::fs::create_dir(out)?;
    println!("FORMS_WRITE_LAW rows={} run={run} sweeps={run} refine={refine} alphabet={} void={} ms={}", rows.len(), codec.alphabet(), codec.void(), started.elapsed().as_millis());
    let release: Vec<(&[usize], usize)> = rows.iter().map(|r| (r.2.as_slice(), run)).collect();
    let written = learner
        .field
        .sample_runs(&release, run, refine, codec.void(), seed, 0, true, place_order, None, false, realization, &mut |_, _| true, &mut |_| {})
        .map_err(|e| e.to_string())?;
    let mut text = String::new();
    for (((label, prompt, _, reference), w), &hex) in rows.iter().zip(&written).zip(&hex_rows) {
        let before_void = w.iter().position(|&c| c == codec.void()).unwrap_or(w.len());
        let decoded = codec.decode(&w[..before_void]);
        let out_of = |b: &[u8]| if hex { hexed(b) } else { escape(b) };
        text.push_str(&format!("{label}\t{}\t{}\t{}\n", out_of(prompt), out_of(&decoded), out_of(reference)));
    }
    write_new(&out.join("forms.written"), text.as_bytes())?;
    println!("FORMS_WRITE_DONE rows={} {} ms={}", rows.len(), counters_text(realization), started.elapsed().as_millis());
    Ok(())
}

/// [measurement; agent-inferred, November 16, the theory thread's R2 of 19:12 UTC] `read-junction UNITS UNITS_SHA KEYS KEYS_SHA CODEC
/// CODEC_SHA FORMS FORMS_SHA STATE STATE_SHA`: **where an answer digit's contact weight goes.** For each held sum or difference of two
/// operands in its symbols form (`anchor:LENGTHS:OP:symbols:N` rows of the forms table: `a OP b = ` and the value), each digit of the value
/// is opened alone, the rest of the record known (R1's receiver), and each tick and head's row at that digit is read for the shares of its
/// contact weight on the operands' digits: the aligned ones (`a_k` and `b_k`, the digits at the same place counted from each number's
/// last digit) and the others. Each line gives, by the operands' lengths, tick and head, the mean share an aligned digit takes and the mean
/// share another operand digit takes, in millionths of the row's weight, and their ratio in thousandths. A reading on the host's threads
/// (it opens no card): the state is read, never written. A ruler: it names places by the world's own layout, outside the machine.
pub fn read_junction(args: &[String]) -> Result<()> {
    use rayon::prelude::*;
    if args.len() != 11 {
        return Err("read-junction UNITS UNITS_SHA KEYS KEYS_SHA CODEC CODEC_SHA FORMS FORMS_SHA STATE STATE_SHA".into());
    }
    let started = std::time::Instant::now();
    refuse_variables("read-junction")?;
    let units = units_of(&args[1], &args[2])?;
    let _keys = pinned_read(&args[3], &args[4], READ_BUDGET as usize)?;
    let codec = Codec::from_text(&String::from_utf8(pinned_read(&args[5], &args[6], READ_BUDGET as usize)?)?, units)?;
    let table = String::from_utf8(pinned_read(&args[7], &args[8], READ_BUDGET as usize)?)?;
    let learner = Learner::from_text(std::str::from_utf8(&pinned_read(&args[9], &args[10], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
    if learner.field.declaration.alphabet != codec.alphabet() {
        return Err("a state whose alphabet is not its codec's".into());
    }
    // (lengths, region, aligned places, other operand places, the first operand's aligned place, the second's)
    let mut work: Vec<(String, OwnedRegion, Vec<usize>, Vec<usize>, Vec<usize>, Vec<usize>)> = Vec::new();
    for line in table.lines() {
        let w: Vec<&str> = line.split('\t').collect();
        let [label, prompt, run] = w[..] else { return Err("a forms row that is not three fields".into()) };
        let parts: Vec<&str> = label.split(':').collect();
        if parts.len() != 5 || parts[0] != "anchor" || parts[3] != "symbols" || !(parts[2] == "+" || parts[2] == "-") {
            continue;
        }
        let toks: Vec<&str> = prompt.split(' ').collect();
        let (a, b) = (toks[0], toks[2]);
        let (a_at, b_at) = (0usize, a.len() + 3);
        let value = run.replace("\\n", "\n");
        let bytes = format!("{prompt}{value}").into_bytes();
        let classes = codec.encode(&bytes)?;
        let digits = value.trim_end_matches('\n').trim_start_matches('-');
        let v_at = prompt.len() + value.len() - 1 - digits.len();
        for k in 0..digits.len() {
            let place = v_at + digits.len() - 1 - k;
            let mut aligned = Vec::new();
            let (mut a_k, mut b_k) = (Vec::new(), Vec::new());
            if k < a.len() {
                aligned.push(a_at + a.len() - 1 - k);
                a_k.push(a_at + a.len() - 1 - k);
            }
            if k < b.len() {
                aligned.push(b_at + b.len() - 1 - k);
                b_k.push(b_at + b.len() - 1 - k);
            }
            let others: Vec<usize> = (a_at..a_at + a.len()).chain(b_at..b_at + b.len()).filter(|j| !aligned.contains(j)).collect();
            if aligned.is_empty() || others.is_empty() {
                continue;
            }
            let mut open = vec![false; classes.len()];
            open[place] = true;
            work.push((parts[1].to_string(), OwnedRegion::plain(classes.clone(), open), aligned, others, a_k, b_k));
        }
    }
    let (ticks, heads) = (learner.field.declaration.ticks, learner.field.declaration.heads);
    println!("JUNCTION_LAW digits={} ticks={ticks} heads={heads} ms={}", work.len(), started.elapsed().as_millis());
    let micro = |p: u128| -> u128 { (p * 1_000_000) >> holonics_engine::width::SHARE_BITS };
    // Per digit and tick and head: the aligned digits' mean share, the others' mean share, and the first and second operand's aligned digit's
    // share apart (the second's aligned digit stands at a fixed offset from the answer digit, `len(" = ") + len(value) − len(b)`, so its share
    // alone cannot tell an address from a fixed reach; the first's offset moves with the second operand's length).
    type Cell = (usize, usize, u128, u128, Option<u128>, Option<u128>);
    let read: Vec<std::result::Result<(String, Vec<Cell>), String>> = work
        .par_iter()
        .map(|(lengths, region, aligned, others, a_k, b_k)| {
            let rows = learner.field.open_sources(&holonics_engine::region::view_of(region)).map_err(|e| e.to_string())?;
            Ok((lengths.clone(), rows.into_iter().map(|(t, h, _, srcs)| {
                let on = |set: &[usize]| srcs.iter().filter(|(j, _)| set.contains(j)).map(|&(_, p)| micro(p)).sum::<u128>() / set.len().max(1) as u128;
                (t, h, on(aligned), on(others), (!a_k.is_empty()).then(|| on(a_k)), (!b_k.is_empty()).then(|| on(b_k)))
            }).collect()))
        })
        .collect();
    let mut acc: std::collections::BTreeMap<(String, usize, usize), [u128; 7]> = std::collections::BTreeMap::new();
    for r in read {
        let (lengths, cells) = r?;
        for (t, h, al, ot, a, b) in cells {
            let e = acc.entry((lengths.clone(), t, h)).or_insert([0; 7]);
            e[0] += 1;
            e[1] += al;
            e[2] += ot;
            if let Some(a) = a {
                (e[3], e[4]) = (e[3] + 1, e[4] + a);
            }
            if let Some(b) = b {
                (e[5], e[6]) = (e[5] + 1, e[6] + b);
            }
        }
    }
    for ((lengths, t, h), e) in &acc {
        let (am, om) = (e[1] / e[0], e[2] / e[0]);
        let (a, b) = (e[4] / e[3].max(1), e[6] / e[5].max(1));
        let milli = |x: u128| if om == 0 { 0 } else { x * 1000 / om };
        println!("JUNCTION_HEAD lengths={lengths} tick={t} head={h} digits={} aligned_share={am} other_share={om} ratio_milli={} first_share={a} first_milli={} second_share={b} second_milli={}", e[0], milli(am), milli(a), milli(b));
    }
    println!("JUNCTION_DONE ms={}", started.elapsed().as_millis());
    Ok(())
}

/// [measurement; the lead, November 30, the run-time thread's ask of 10:29 UTC] `read-copy-heads UNITS UNITS_SHA CODEC CODEC_SHA PANEL
/// PANEL_SHA STATE STATE_SHA`: **where a copy's answer item looks.** For each copy row of a cross panel (`write-cross-panel`; labels
/// `terrain:copy-SET:hN`), each item of the reference answer is opened alone, the prompt and the rest of the answer known, and each tick
/// and head's row at that place is read for the share of its contact weight on the expression's item it copies (the source) and the mean
/// share on the expression's other items. Each line gives, by set, tick and head, the places read, the source's mean share and the others'
/// in millionths of the row's weight. A reading on the host's threads (it opens no card); the state is read, never written. A ruler.
pub fn read_copy_heads(args: &[String]) -> Result<()> {
    use rayon::prelude::*;
    if args.len() != 9 {
        return Err("read-copy-heads UNITS UNITS_SHA CODEC CODEC_SHA PANEL PANEL_SHA STATE STATE_SHA".into());
    }
    let started = std::time::Instant::now();
    let units = units_of(&args[1], &args[2])?;
    let codec = Codec::from_text(&String::from_utf8(pinned_read(&args[3], &args[4], READ_BUDGET as usize)?)?, units)?;
    let table = String::from_utf8(pinned_read(&args[5], &args[6], READ_BUDGET as usize)?)?;
    let learner = Learner::from_text(std::str::from_utf8(&pinned_read(&args[7], &args[8], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
    // (set, region, the source item's place, the other items' places)
    let mut work: Vec<(String, OwnedRegion, usize, Vec<usize>)> = Vec::new();
    for line in table.lines() {
        let w: Vec<&str> = line.split('\t').collect();
        let [label, prompt, reference] = w[..] else { return Err("a panel row that is not three fields".into()) };
        let Some(set) = label.split(':').nth(1).and_then(|k| k.strip_prefix("copy-")) else { continue };
        let prompt = prompt.replace("\\n", "\n");
        let start = prompt.rfind('\n').map_or(0, |i| i + 1);
        let expression = &prompt[start..];
        let Some(rest) = expression.strip_prefix("copy ") else { continue };
        let items: Vec<&str> = rest.trim_end_matches("= ").trim_end().split(' ').collect();
        let item_at: Vec<usize> = (0..items.len()).map(|k| start + 5 + 2 * k).collect();
        let bytes = format!("{prompt}{reference}\n").into_bytes();
        let classes = codec.encode(&bytes)?;
        if classes.len() != bytes.len() {
            return Err("a codec that does not encode a byte a symbol".into());
        }
        for k in 0..items.len() {
            let place = prompt.len() + 2 * k;
            let mut open = vec![false; classes.len()];
            open[place] = true;
            let others: Vec<usize> = item_at.iter().copied().filter(|&j| j != item_at[k]).collect();
            work.push((set.to_string(), OwnedRegion::plain(classes.clone(), open), item_at[k], others));
        }
    }
    let (ticks, heads) = (learner.field.declaration.ticks, learner.field.declaration.heads);
    println!("COPY_HEADS_LAW places={} ticks={ticks} heads={heads} ms={}", work.len(), started.elapsed().as_millis());
    let micro = |p: u128| -> u128 { (p * 1_000_000) >> holonics_engine::width::SHARE_BITS };
    let read: Vec<std::result::Result<(String, Vec<(usize, usize, u128, u128)>), String>> = work
        .par_iter()
        .map(|(set, region, source, others)| {
            let rows = learner.field.open_sources(&holonics_engine::region::view_of(region)).map_err(|e| e.to_string())?;
            Ok((set.clone(), rows.into_iter().map(|(t, h, _, srcs)| {
                let on = |set: &[usize]| srcs.iter().filter(|(j, _)| set.contains(j)).map(|&(_, p)| micro(p)).sum::<u128>() / set.len().max(1) as u128;
                (t, h, on(std::slice::from_ref(source)), on(others))
            }).collect()))
        })
        .collect();
    let mut acc: std::collections::BTreeMap<(String, usize, usize), [u128; 3]> = std::collections::BTreeMap::new();
    for r in read {
        let (set, cells) = r?;
        for (t, h, src, ot) in cells {
            let e = acc.entry((set.clone(), t, h)).or_insert([0; 3]);
            e[0] += 1;
            e[1] += src;
            e[2] += ot;
        }
    }
    for ((set, t, h), e) in &acc {
        println!("COPY_HEADS set={set} tick={t} head={h} places={} source_share={} other_item_share={}", e[0], e[1] / e[0].max(1), e[2] / e[0].max(1));
    }
    println!("COPY_HEADS_DONE ms={}", started.elapsed().as_millis());
    Ok(())
}

/// [measurement; the lead, November 30, GUESS_P3's miss] `read-product-heads UNITS UNITS_SHA CODEC CODEC_SHA PANEL PANEL_SHA STATE STATE_SHA`:
/// **where a product's answer digit looks.** For each product row of a cross panel (`write-cross-panel`; labels `terrain:product-wN:hK`)
/// whose second operand is 2 to 9, each digit of the reference answer is opened alone, the prompt and the rest of the answer known, and
/// each tick and head's row at that place is read for the share of its contact weight on four sites of the expression: the first
/// operand's digit aligned with the answer's place from the right (`a_p`, the place's own single-digit product), the digit below it
/// (`a_(p−1)`, whose product's tens is the carry the place takes), the second operand, and the mean of the first operand's other digits.
/// Each line gives, by width, the place's kind (`units`, the answer's last digit; `lead`, its first; `inner`, the rest) and tick and head,
/// the places read and each share in millionths of the row's weight. A reading on the host's threads (it opens no card); the state is
/// read, never written. A ruler.
pub fn read_product_heads(args: &[String]) -> Result<()> {
    use rayon::prelude::*;
    if args.len() != 9 {
        return Err("read-product-heads UNITS UNITS_SHA CODEC CODEC_SHA PANEL PANEL_SHA STATE STATE_SHA".into());
    }
    let started = std::time::Instant::now();
    let units = units_of(&args[1], &args[2])?;
    let codec = Codec::from_text(&String::from_utf8(pinned_read(&args[3], &args[4], READ_BUDGET as usize)?)?, units)?;
    let table = String::from_utf8(pinned_read(&args[5], &args[6], READ_BUDGET as usize)?)?;
    let learner = Learner::from_text(std::str::from_utf8(&pinned_read(&args[7], &args[8], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
    // (width, the place's kind, region, the aligned digit's place, the digit below's, the second operand's, the other digits' places)
    let mut work: Vec<(String, &'static str, OwnedRegion, Option<usize>, Option<usize>, usize, Vec<usize>)> = Vec::new();
    for line in table.lines() {
        let w: Vec<&str> = line.split('\t').collect();
        let [label, prompt, reference] = w[..] else { return Err("a panel row that is not three fields".into()) };
        let Some(width) = label.split(':').nth(1).and_then(|k| k.strip_prefix("product-")) else { continue };
        let prompt = prompt.replace("\\n", "\n");
        let start = prompt.rfind('\n').map_or(0, |i| i + 1);
        let expression = &prompt[start..];
        let Some((a, rest)) = expression.split_once(" * ") else { continue };
        let b = rest.trim_end_matches("= ").trim_end();
        if b.len() != 1 || matches!(b, "0" | "1") || !a.bytes().all(|c| c.is_ascii_digit()) || !reference.bytes().all(|c| c.is_ascii_digit()) {
            continue;
        }
        let bytes = format!("{prompt}{reference}\n").into_bytes();
        let classes = codec.encode(&bytes)?;
        if classes.len() != bytes.len() {
            return Err("a codec that does not encode a byte a symbol".into());
        }
        let b_at = start + a.len() + 3;
        let digit_at = |p: usize| (p < a.len()).then(|| start + a.len() - 1 - p);
        for k in 0..reference.len() {
            let p = reference.len() - 1 - k;
            let kind = if p == 0 { "units" } else if k == 0 { "lead" } else { "inner" };
            let (own, below) = (digit_at(p), p.checked_sub(1).and_then(digit_at));
            let others: Vec<usize> = (0..a.len()).map(|i| start + i).filter(|&j| Some(j) != own && Some(j) != below).collect();
            let mut open = vec![false; classes.len()];
            open[prompt.len() + k] = true;
            work.push((width.to_string(), kind, OwnedRegion::plain(classes.clone(), open), own, below, b_at, others));
        }
    }
    let (ticks, heads) = (learner.field.declaration.ticks, learner.field.declaration.heads);
    println!("PRODUCT_HEADS_LAW places={} ticks={ticks} heads={heads} ms={}", work.len(), started.elapsed().as_millis());
    let micro = |p: u128| -> u128 { (p * 1_000_000) >> holonics_engine::width::SHARE_BITS };
    type Cells = Vec<(usize, usize, Option<u128>, Option<u128>, u128, Option<u128>)>;
    let read: Vec<std::result::Result<(String, &'static str, Cells), String>> = work
        .par_iter()
        .map(|(width, kind, region, own, below, b_at, others)| {
            let rows = learner.field.open_sources(&holonics_engine::region::view_of(region)).map_err(|e| e.to_string())?;
            Ok((width.clone(), *kind, rows.into_iter().map(|(t, h, _, srcs)| {
                let on = |set: &[usize]| srcs.iter().filter(|(j, _)| set.contains(j)).map(|&(_, p)| micro(p)).sum::<u128>() / set.len().max(1) as u128;
                let one = |j: &Option<usize>| j.map(|j| on(&[j]));
                (t, h, one(own), one(below), on(&[*b_at]), (!others.is_empty()).then(|| on(others)))
            }).collect()))
        })
        .collect();
    // (places, the aligned digit's sum and count, the digit below's, the second operand's, the others')
    let mut acc: std::collections::BTreeMap<(String, &'static str, usize, usize), [u128; 8]> = std::collections::BTreeMap::new();
    for r in read {
        let (width, kind, cells) = r?;
        for (t, h, own, below, b, others) in cells {
            let e = acc.entry((width.clone(), kind, t, h)).or_insert([0; 8]);
            e[0] += 1;
            if let Some(v) = own { e[1] += v; e[2] += 1; }
            if let Some(v) = below { e[3] += v; e[4] += 1; }
            e[5] += b;
            if let Some(v) = others { e[6] += v; e[7] += 1; }
        }
    }
    let mean = |s: u128, n: u128| if n == 0 { "-".to_string() } else { (s / n).to_string() };
    for ((width, kind, t, h), e) in &acc {
        println!("PRODUCT_HEADS width={width} place={kind} tick={t} head={h} places={} aligned_share={} below_share={} multiplier_share={} other_digit_share={}", e[0], mean(e[1], e[2]), mean(e[3], e[4]), mean(e[5], e[0]), mean(e[6], e[7]));
    }
    println!("PRODUCT_HEADS_DONE ms={}", started.elapsed().as_millis());
    Ok(())
}

/// [measurement; theory, November 16 20:39Z, G-B3a] `write-acts UNITS UNITS_SHA KEYS KEYS_SHA CODEC CODEC_SHA FORMS FORMS_SHA RUN REFINE SEED STATE
/// STATE_SHA`: **the trainer's acts, off the line**: each row's prompt of a forms table (`forms_table.py acts`) released `RUN` places as the
/// trainer's act path releases them, its draft redrawn once where `REFINE` is one ([`holonics_engine::field::Constitution::refine_drafts`]),
/// and the world's reaction (`crate::world::react`). Prints each act's draft and reaction (`ACT`; the world is synthetic) and the share of
/// drafts the world read (`ACTS_DONE`). `SEED` keys the release as the trainer's count of stretches does. A writing: the state is read,
/// never written. On the card (`train`) or the host's threads (`host`).
pub fn write_acts(args: &[String], realization: &mut dyn Realization) -> Result<()> {
    if args.len() != 14 {
        return Err("write-acts UNITS UNITS_SHA KEYS KEYS_SHA CODEC CODEC_SHA FORMS FORMS_SHA RUN REFINE SEED STATE STATE_SHA".into());
    }
    let started = std::time::Instant::now();
    refuse_variables("write-acts")?;
    let units = units_of(&args[1], &args[2])?;
    let keys = pinned_read(&args[3], &args[4], READ_BUDGET as usize)?;
    let seed = u64::from_be_bytes(keys.get(keys.len().saturating_sub(8)..).filter(|w| w.len() == 8).ok_or("a key file of fewer than eight bytes")?.try_into()?);
    let codec = Codec::from_text(&String::from_utf8(pinned_read(&args[5], &args[6], READ_BUDGET as usize)?)?, units)?;
    let table = String::from_utf8(pinned_read(&args[7], &args[8], READ_BUDGET as usize)?)?;
    let (run, refine, count) = (positive(&args[9])?, args[10].parse::<u64>().map_err(|_| "REFINE is zero or one")?, args[11].parse::<u64>().map_err(|_| "SEED is a count")?);
    let learner = Learner::from_text(std::str::from_utf8(&pinned_read(&args[12], &args[13], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
    let mut prompts: Vec<Vec<usize>> = Vec::new();
    for line in table.lines() {
        let w: Vec<&str> = line.split('\t').collect();
        let [_, prompt, _] = w[..] else { return Err("a forms row that is not three fields".into()) };
        prompts.push(codec.encode(prompt.replace("\\n", "\n").as_bytes())?);
    }
    let act_seed = seed ^ count.wrapping_mul(0x9E37_79B9_7F4A_7C15);
    let release: Vec<(&[usize], usize)> = prompts.iter().map(|p| (p.as_slice(), run)).collect();
    let mut drafts = learner.field.sample_runs(&release, run, 0, codec.void(), act_seed, 0, true, false, None, false, realization, &mut |_, _| true, &mut |_| {}).map_err(|e| e.to_string())?;
    if refine > 0 {
        let lens: Vec<usize> = drafts.iter().map(|d| draft_places(&codec.decode(&d[..d.iter().position(|&c| c == codec.void()).unwrap_or(d.len())]))).collect();
        let views: Vec<&[usize]> = prompts.iter().map(Vec::as_slice).collect();
        drafts = learner.field.refine_drafts(&views, &drafts, &lens, codec.void(), act_seed ^ 0x7265_6669_6E65, realization).map_err(|e| e.to_string())?;
    }
    let escape = |b: &[u8]| String::from_utf8_lossy(b).replace('\n', "\\n");
    let mut read_ok = 0usize;
    for (k, d) in drafts.iter().enumerate() {
        let written = codec.decode(&d[..d.iter().position(|&c| c == codec.void()).unwrap_or(d.len())]);
        let reaction = crate::world::react(&written);
        let ok = reaction.appended != b"?\n" && reaction.appended != b"\n?\n";
        read_ok += usize::from(ok);
        println!("ACT k={k} read={} draft={} world={}", u8::from(ok), escape(&written[..reaction.read.min(written.len())]), escape(&reaction.appended));
    }
    println!("ACTS_DONE acts={} read={read_ok} refine={refine} run={run} {} ms={}", drafts.len(), counters_text(realization), started.elapsed().as_millis());
    Ok(())
}

pub fn write(args: &[String], realization: &mut dyn Realization) -> Result<()> {
    if args.len() != 15 && args.len() != 16 {
        return Err("write-store UNITS UNITS_SHA STORE STORE_SHA KEYS KEYS_SHA CODEC CODEC_SHA DOCUMENTS PROMPT RUN OUT STATE STATE_SHA [REFINE]".into());
    }
    let started = std::time::Instant::now();
    refuse_variables("write-store")?;
    let units = units_of(&args[1], &args[2])?;
    if !units.merges().is_empty() {
        return Err("the store's cut is on bytes: a units file of merges is refused".into());
    }
    let store = Path::new(&args[3]);
    let counts = store_counts(std::str::from_utf8(&pinned_read(&store.join("STORE.tsv").to_string_lossy(), &args[4], READ_BUDGET as usize)?)?)?;
    let keys = pinned_read(&args[5], &args[6], READ_BUDGET as usize)?;
    let seed = u64::from_be_bytes(keys.get(keys.len().saturating_sub(8)..).filter(|w| w.len() == 8).ok_or("a key file of fewer than eight bytes")?.try_into()?);
    let codec = Codec::from_text(&String::from_utf8(pinned_read(&args[7], &args[8], READ_BUDGET as usize)?)?, units)?;
    let (documents, prompt, run) = (positive(&args[9])?, positive(&args[10])?, positive(&args[11])?);
    // [agent-inferred, November 14, the mark's record §3] `REFINE` passes after the sweeps, each revisiting the written run one place a read in
    // the writer's order and drawing each place again on the region as it stands (a place reopened is silent, so on a field that reads twice
    // its first read marks it): the draft reheard as the field's own. A pass costs as many reads as the run has places. Zero, the default, is
    // the writer as it stood. (Read first as a count of reads: 256 passes passed a 300 s deadline on November 14.)
    let refine = match args.get(15) { Some(r) => r.parse::<usize>().map_err(|_| "REFINE is a count")?, None => 0 };
    let out = Path::new(&args[12]);
    let learner = Learner::from_text(std::str::from_utf8(&pinned_read(&args[13], &args[14], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
    if learner.field.declaration.alphabet != codec.alphabet() {
        return Err("a state whose alphabet is not its codec's".into());
    }
    let names = role_names(&counts, "held");
    let problems = held_problems(store, &counts, &names, &codec, documents, prompt, run)?;
    std::fs::create_dir(out)?;
    println!("STORE_WRITE_LAW problems={} documents={documents} prompt={prompt} run={run} sweeps={run} refine={refine} run_bound=0 near_tail=true place_order=false lengths=none one_end=false alphabet={} void={} ms={}", problems.len(), codec.alphabet(), codec.void(), started.elapsed().as_millis());
    let release: Vec<(&[usize], usize)> = problems.iter().map(|p| (p.2.as_slice(), run)).collect();
    // The release's reads, from the realization's own count (the sweep is not asked on the release's last read, so its calls fall one short).
    let reads_before = realization.counters().map(|c| c.reads);
    let mut asked = 0usize;
    let written = learner
        .field
        .sample_runs(&release, run, refine, codec.void(), seed, 0, true, false, None, false, realization, &mut |_, _| {
            asked += 1;
            true
        }, &mut |_| {})
        .map_err(|e| e.to_string())?;
    let reads = match (reads_before, realization.counters()) {
        (Some(b), Some(a)) => (a.reads - b) as usize,
        _ => asked + 1,
    };
    let mut index: HashMap<&str, usize> = HashMap::new();
    for ((name, document, _, prompt_bytes, reference), written) in problems.iter().zip(&written) {
        let i = index.entry(name).or_insert(0);
        let stem = format!("{name}_{:02}", *i);
        *i += 1;
        let before_void = written.iter().position(|&c| c == codec.void()).unwrap_or(written.len());
        let text = codec.decode(written);
        write_new(&out.join(format!("{stem}.prompt")), prompt_bytes)?;
        write_new(&out.join(format!("{stem}.written")), &text)?;
        write_new(&out.join(format!("{stem}.reference")), reference)?;
        println!("STORE_WRITE slice={name} problem={stem} document={document} written_places={before_void} written_octets={} reads={reads}", text.len());
    }
    println!("STORE_WRITE_DONE problems={} reads={reads} {} ms={}", problems.len(), counters_text(realization), started.elapsed().as_millis());
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use holonics_engine::field::NEAR;

    /// [definition; Build B] An act's prompt is the stretch's last whole lines, never its first partial line; and one stretch in `every` acts.
    #[test]
    fn an_acts_prompt_is_its_stretchs_last_whole_lines() {
        assert_eq!(world_prompt(b"7 = 9\n1 + 1 = 2\n2 * 3 = 6\n4 - ", 3), Some(b"1 + 1 = 2\n2 * 3 = 6\n".to_vec()), "the partial first line is no record");
        assert_eq!(world_prompt(b"7 = 9\n1 + 1 = 2\n2 * 3 = 6\n4 - ", 1), Some(b"2 * 3 = 6\n".to_vec()));
        assert_eq!(world_prompt(b"x\na\nb\nc\nd\n", 2), Some(b"c\nd\n".to_vec()));
        assert_eq!(world_prompt(b"half a record", 3), None);
        assert_eq!(world_prompt(b"half\nno whole line", 3), None, "a line feed with no whole line after it");
        for every in [1u64, 4, 8] {
            let hits = (1..80_001u64).filter(|&d| acts_here(0x5EED, d, every)).count() as u64;
            assert!(hits * every > 76_000 && hits * every < 84_000, "every={every} hits={hits}");
        }
    }
    use holonics_engine::passage::{cut_of, lengths_of, state_of, Kind};

    /// [definition; `PassTerrain::drawn`, the run-time thread, November 30] **A terrain's regions hold `records` records, or a count
    /// drawn a region**: undrawn, every region holds `records` records of the kind the regions' turn gives, as before; drawn under eight,
    /// a region holds one to seven records of one kind, its count and kind the terrain's draws at its first record's key, its records
    /// the world's at the keys that follow, and the terrain's count of records met moves by what the section laid.
    #[test]
    fn a_terrains_regions_hold_their_count_of_records_fixed_or_drawn() {
        use holonics_engine::field::PassTerrain;
        let every: Vec<u8> = (b' '..=b'~').collect();
        let codec = Codec::found(holonics_engine::units::Units::bytes(), &[(every.clone(), every)]).unwrap();
        let seed = 0x5EED_u64;
        let pass_of = |line: &str| StorePass { terrain: Some(PassTerrain::from_line(line).unwrap()), ..StorePass::from_line(&format!("pass prefix {} 0 4 7 15606223 41490 code 0 0 0 frontier 6 strand past", "0".repeat(64))).unwrap() };
        let kinds = crate::world::KINDS.len() as u64;
        for (line, drawn, world) in [("terrain 2 600 1 1 strand", false, 0), ("terrain 8 600 1 1 strand drawn", true, 0), ("terrain 8 600 1 1 strand drawn cross", true, 1), ("terrain 8 600 1 1 strand drawn wide", true, 2)] {
            let mut pass = pass_of(line);
            let t = pass.terrain.clone().unwrap();
            let section = terrain_section(&mut pass, &codec, seed).unwrap();
            assert!(section.count > 100, "{line}: {} regions", section.count);
            let (mut met, mut counts) = (600u64, std::collections::BTreeMap::<u64, usize>::new());
            for (((region, counted), &kind), &(last_start, first)) in section.regions.iter().zip(&section.kinds).zip(&section.last) {
                let text = codec.decode(&region.classes);
                let records = text.iter().filter(|&&b| b == b'\n').count() as u64;
                assert_eq!((first, records, kind as u64), (met, t.region_records(seed, met), t.region_kind(seed, met, kinds)), "{line}: the region at record {met}");
                assert!(if drawn { (1..8).contains(&records) } else { records == 2 && kind as u64 == (met / 2) % kinds });
                let lines: Vec<u8> = (0..records).flat_map(|r| {
                    let (e, a) = match world { 1 => crate::world::cross_record(kind, seed ^ (met + r)), 2 => crate::world::wide_record(kind, seed ^ (met + r)), _ => crate::world::record(kind, seed ^ (met + r)) };
                    [e, b" = ".to_vec(), a, b"\n".to_vec()].concat()
                }).collect();
                assert_eq!(text, lines, "{line}: the region's records are the world's at its keys");
                assert_eq!((*counted, region.strand), (region.classes.len() - 1, true), "every place past the first compared");
                assert_eq!(text[..last_start].iter().filter(|&&b| b == b'\n').count() as u64, records - 1, "the last record's first place");
                *counts.entry(records).or_default() += 1;
                met += records;
            }
            assert_eq!((pass.terrain.as_ref().unwrap().met, section.records), (met, met - 600));
            if drawn {
                assert_eq!(counts.keys().copied().collect::<Vec<_>>(), (1..8).collect::<Vec<_>>(), "every count from one to seven is met: {counts:?}");
                assert!(section.kinds.iter().collect::<std::collections::BTreeSet<_>>().len() == kinds as usize, "every kind is met");
            }
        }
    }

    /// [definition; `PassTerrain::rules` and `PassTerrain::tables`, the formal thread, December 3] **A product's record is the rules
    /// world's or the table world's by the terrain's words and its key's parity**: under `rules` alone a product-kind region's records
    /// are the rules world's at their keys, as they were before the word `tables`; under `tables` alone they are the table world's, so
    /// the region opens on a line of a table of drawn letters; under both the rules world's stand at the even keys and the table
    /// world's at the odd ones. Every other kind's records are the cross world's, and a region's answers spell each record's chain and
    /// its line feed.
    #[test]
    fn a_products_record_is_the_rules_worlds_or_the_table_worlds_by_the_terrains_words_and_its_keys_parity() {
        use holonics_engine::field::PassTerrain;
        let every: Vec<u8> = (b' '..=b'~').collect();
        let codec = Codec::found(holonics_engine::units::Units::bytes(), &[(every.clone(), every)]).unwrap();
        let seed = 0x5EED_u64;
        let pass_of = |line: &str| StorePass { terrain: Some(PassTerrain::from_line(line).unwrap()), ..StorePass::from_line(&format!("pass prefix {} 0 4 7 15606223 41490 code 0 0 0 frontier 6 strand past", "0".repeat(64))).unwrap() };
        let kinds = crate::world::KINDS.len() as u64;
        let product = crate::world::KINDS.iter().position(|&k| k == "product").unwrap();
        let held = crate::world::table_held_letters();
        let letter = |b: u8| b.is_ascii_lowercase() && !held.contains(&b);
        for (line, rules, tables, worked, drawn) in [
            ("terrain 2 600 1 1 strand cross rules", true, false, false, false),
            ("terrain 2 600 1 1 strand cross tables", false, true, false, false),
            ("terrain 2 600 1 1 strand cross rules tables", true, true, false, false),
            ("terrain 4 600 1 1 strand drawn cross rules tables", true, true, false, true),
            ("terrain 2 600 1 1 strand cross worked rules", true, false, true, false),
        ] {
            let mut pass = pass_of(line);
            let t = pass.terrain.clone().unwrap();
            let section = terrain_section(&mut pass, &codec, seed).unwrap();
            let (mut met, mut of_rules, mut of_tables, mut of_worked) = (600u64, 0usize, 0usize, 0usize);
            for ((((region, _), &kind), &(_, first)), answers) in section.regions.iter().zip(&section.kinds).zip(&section.last).zip(&section.answers) {
                let text = codec.decode(&region.classes);
                let count = t.region_records(seed, met);
                assert_eq!((first, kind as u64), (met, t.region_kind(seed, met, kinds)), "{line}: the region at record {met}");
                let records: Vec<(Vec<u8>, Vec<u8>)> = (0..count)
                    .map(|r| {
                        let key = seed ^ (met + r);
                        if kind != product {
                            crate::world::cross_record(kind, key)
                        } else if tables && (!rules || key % 2 == 1) {
                            of_tables += 1;
                            crate::world::table_record(key, false)
                        } else if worked && key % 2 == 1 {
                            // the plain product and its worked chain in base ten
                            of_worked += 1;
                            let (expression, answered) = crate::world::cross_record(kind, key);
                            let chain = crate::world::worked(&expression).unwrap_or(answered);
                            (expression, chain)
                        } else {
                            of_rules += 1;
                            let (passage, chain, _) = crate::world::rules_record(key, false);
                            (passage, chain)
                        }
                    })
                    .collect();
                assert_eq!(text, records.iter().flat_map(|(e, a)| [e.clone(), b" = ".to_vec(), a.clone(), b"\n".to_vec()].concat()).collect::<Vec<u8>>(), "{line}: the region's records are their worlds' at its keys");
                // every place past the first is compared, so the answers' places spell each record's chain and its line feed
                let named: Vec<u8> = answers.iter().map(|&i| text[i + 1]).collect();
                assert_eq!(named, records.iter().flat_map(|(_, a)| [a.clone(), b"\n".to_vec()].concat()).collect::<Vec<u8>>(), "{line}: a region's answers are its records' chains");
                if kind == product && tables && !rules {
                    // a table's line: two drawn letters under a sign and the letter the table gives, `x s y = v`
                    let opening = text.split(|&b| b == b'\n').next().unwrap();
                    assert!(matches!(opening, [x, b' ', s, b' ', y, b' ', b'=', b' ', v] if letter(*x) && letter(*y) && letter(*v) && b"*+&|".contains(s)), "{line}: {}", String::from_utf8_lossy(opening));
                }
                met += count;
            }
            assert_eq!((pass.terrain.as_ref().unwrap().met, section.records), (met, met - 600));
            assert_eq!((rules, tables), (of_rules >= 10, of_tables >= 10), "{line}: {of_rules} records of the rules world, {of_tables} of the table world");
            assert_eq!((rules || of_rules == 0, tables || of_tables == 0), (true, true), "{line}: a world whose word the terrain lacks writes no record");
            if rules && tables && !drawn {
                // two records a region stand at one even key and one odd key
                assert_eq!(of_rules, of_tables, "{line}");
            }
            if worked {
                // two records a region stand at one even key and one odd key, and an odd key's product is a worked chain of lines
                assert_eq!((of_rules, of_worked > 0), (of_worked, true), "{line}: {of_rules} records of the rules world, {of_worked} worked chains");
            } else {
                assert_eq!(of_worked, 0, "{line}");
            }
        }
    }

    /// [definition; `PassTerrain::binary`, the lead, December 3] **Under `binary` a quarter of the arithmetic records are the binary
    /// world's**: a sum's, a difference's or a product's record at a key the world picks one time in four is the binary world's of
    /// its kind (its operands in radix two and its worked chain), and every other record is the one the terrain writes without the word,
    /// so the two terrains' regions differ only at those records.
    #[test]
    fn under_binary_a_quarter_of_the_arithmetic_records_are_the_binary_worlds() {
        use holonics_engine::field::PassTerrain;
        let every: Vec<u8> = (b' '..=b'~').collect();
        let codec = Codec::found(holonics_engine::units::Units::bytes(), &[(every.clone(), every)]).unwrap();
        let seed = 0x5EED_u64;
        let pass_of = |line: &str| StorePass { terrain: Some(PassTerrain::from_line(line).unwrap()), ..StorePass::from_line(&format!("pass prefix {} 0 4 7 15606223 41490 code 0 0 0 frontier 6 strand past", "0".repeat(64))).unwrap() };
        assert!(PassTerrain::from_line("terrain 2 600 1 1 strand binary").is_err(), "the binary world beside no cross world is refused");
        let product = crate::world::KINDS.iter().position(|&k| k == "product").unwrap();
        let line = "terrain 2 600 1 1 strand cross worked rules";
        let (mut plain, mut binary) = (pass_of(line), pass_of(&format!("{line} binary")));
        assert_eq!(binary.terrain.as_ref().unwrap().to_line(), format!("{line} binary"));
        let (a, b) = (terrain_section(&mut plain, &codec, seed).unwrap(), terrain_section(&mut binary, &codec, seed).unwrap());
        let t = plain.terrain.clone().unwrap();
        // the record the terrain writes at a key without the word: the cross world's, a product's the rules world's at an even key and
        // the plain product with its worked chain at an odd one
        let unbinary = |kind: usize, key: u64| -> (Vec<u8>, Vec<u8>) {
            if kind != product {
                crate::world::cross_record(kind, key)
            } else if key % 2 == 1 {
                let (expression, answered) = crate::world::cross_record(kind, key);
                let chain = crate::world::worked(&expression).unwrap_or(answered);
                (expression, chain)
            } else {
                let (passage, chain, _) = crate::world::rules_record(key, false);
                (passage, chain)
            }
        };
        let (mut met, mut of_binary) = (600u64, std::collections::BTreeMap::<u8, usize>::new());
        for (((ra, rb), &kind), &kb) in a.regions.iter().zip(&b.regions).zip(&a.kinds).zip(&b.kinds) {
            assert_eq!(kind, kb, "the two terrains meet the same kinds");
            let op = match crate::world::KINDS[kind % crate::world::KINDS.len()] {
                "sum" => Some(b'+'),
                "difference" => Some(b'-'),
                "product" => Some(b'*'),
                _ => None,
            };
            let (mut want_a, mut want_b) = (Vec::new(), Vec::new());
            for r in 0..t.region_records(seed, met) {
                let key = seed ^ (met + r);
                let (e, ans) = unbinary(kind, key);
                want_a.extend([e.clone(), b" = ".to_vec(), ans.clone(), b"\n".to_vec()].concat());
                let (e, ans) = match op.filter(|_| crate::world::binary_at(key)) {
                    Some(op) => {
                        *of_binary.entry(op).or_default() += 1;
                        crate::world::binary_record(key, false, Some(op))
                    }
                    None => (e, ans),
                };
                want_b.extend([e, b" = ".to_vec(), ans, b"\n".to_vec()].concat());
            }
            assert_eq!(codec.decode(&ra.0.classes), want_a, "without the word the region is the terrain's as before");
            assert_eq!(codec.decode(&rb.0.classes), want_b, "with it a binary key's arithmetic record is the binary world's of its kind");
            met += t.region_records(seed, met);
        }
        assert!(of_binary.len() == 3 && of_binary.values().all(|&n| n >= 3), "every arithmetic kind meets binary records: {of_binary:?}");
    }

    /// [definition; `PassTerrain::kinds` and `PassTerrain::answers`, the run-time thread, November 30] **A terrain with one tension a
    /// kind meets its kinds by the sites they are owed**: over many sections every kind is met in every round of the kinds, a kind's
    /// sites stand at its weight's share of its stream's beside its turns, what a kind is owed under its next region is carried so no
    /// site of a share is lost, a world's records stand at its own keys, and a region's answers are the places its world's law fixes,
    /// counted among its compared places.
    #[test]
    fn a_terrains_kinds_are_met_by_the_sites_they_are_owed_and_named_at_their_answers() {
        use holonics_engine::field::PassTerrain;
        let every: Vec<u8> = (b' '..=b'~').collect();
        let codec = Codec::found(holonics_engine::units::Units::bytes(), &[(every.clone(), every)]).unwrap();
        let seed = 0x5EED_u64;
        let pass_of = |line: &str| StorePass { terrain: Some(PassTerrain::from_line(line).unwrap()), ..StorePass::from_line(&format!("pass prefix {} 0 4 7 15606223 41490 code 0 0 0 frontier 6 strand past", "0".repeat(64))).unwrap() };
        let (arith, sentence) = (crate::world::KINDS.len(), crate::sentences::KINDS.len());
        // products (kind 2) hold a hundred times the tension of every other kind; the terrain takes a twentieth of a section
        let tensions: Vec<u64> = (0..arith + sentence).map(|k| if k == 2 { 1_000_000 } else { 10_000 }).collect();
        let words = |t: &[u64]| {
            let zeros = vec!["0"; t.len()].join(" ");
            format!("kinds {} over {zeros} owed {zeros} turn 0", t.iter().map(u64::to_string).collect::<Vec<_>>().join(" "))
        };
        for (line, worlds) in [(format!("terrain 2 600 100000 1900000 strand sentences {}", words(&tensions)), false), (format!("terrain 2 600 100000 1800000 strand sentences worlds 100000 900 {}", words(&tensions)), true)] {
            let mut pass = pass_of(&line);
            let share = pass.terrain.as_ref().unwrap().share(41_490);
            assert!((2_000..5_000).contains(&share), "{line}: a share of {share}");
            let (mut met, mut met_s, mut owed) = (600u64, 900u64, 0u64);
            let (mut sites, mut regions, mut unmet, mut longest) = (vec![0u64; arith + sentence], vec![0usize; arith + sentence], vec![0u64; arith + sentence], 0u64);
            let sections = 200u64;
            for at in 0..sections {
                let turn = pass.terrain.as_ref().unwrap().kinds.as_ref().unwrap().turn_kind();
                let section = terrain_section(&mut pass, &codec, seed).unwrap();
                assert_eq!(section.budget, share + owed, "the share and the sites owed");
                assert!(section.sites <= section.budget);
                assert_eq!((turn, section.kinds.first()), (at as usize % (arith + sentence), Some(&turn)), "{line}: a section opens with the region of the kind whose turn it is");
                for kind in 0..arith + sentence {
                    unmet[kind] = if section.kinds.contains(&kind) { 0 } else { unmet[kind] + 1 };
                    assert!(unmet[kind] < (arith + sentence) as u64, "{line}: kind {kind} is met in every round");
                }
                for ((((region, counted), &kind), &(_, first)), answers) in section.regions.iter().zip(&section.kinds).zip(&section.last).zip(&section.answers) {
                    let text = codec.decode(&region.classes);
                    let own = if worlds && kind >= arith { &mut met_s } else { &mut met };
                    assert_eq!(first, *own, "{line}: a region's records stand at its world's count");
                    let records: Vec<(Vec<u8>, Vec<u8>)> = (0..2).map(|r| if kind >= arith { crate::sentences::record(kind - arith, seed ^ (*own + r)) } else { crate::world::record(kind, seed ^ (*own + r)) }).collect();
                    assert_eq!(text, records.iter().flat_map(|(e, a)| [e.clone(), b" = ".to_vec(), a.clone(), b"\n".to_vec()].concat()).collect::<Vec<u8>>(), "{line}: the world's records at its keys");
                    // the answers' places, read back through the region's compared places, spell the answers and their line feeds
                    let compared: Vec<usize> = (1..region.classes.len()).filter(|&i| region.targets.as_ref().is_none_or(|t| t[i] != holonics_engine::field::UNCOMPARED)).collect();
                    assert_eq!(compared.len(), *counted);
                    let named: Vec<u8> = answers.iter().map(|&i| text[compared[i]]).collect();
                    assert_eq!(named, records.iter().flat_map(|(_, a)| [a.clone(), b"\n".to_vec()].concat()).collect::<Vec<u8>>(), "{line}: a region's answers");
                    *own += 2;
                    (sites[kind], regions[kind], longest) = (sites[kind] + region.classes.len() as u64, regions[kind] + 1, longest.max(region.classes.len() as u64));
                }
                let t = pass.terrain.as_ref().unwrap();
                owed = t.kinds.as_ref().unwrap().owed.iter().sum();
                assert_eq!(section.budget - section.sites, owed, "what a section leaves is owed its kinds");
                assert_eq!((t.met, t.worlds.map(|w| w.1), t.kinds.as_ref().unwrap().turn), (met, worlds.then_some(met_s), at + 1));
            }
            // no site of the share is lost, and a kind's sites stand between its weight's share of what the turns leave at most (a
            // region a section) and its weight's share of every site with a region a turn of its own
            let laid: u64 = sites.iter().sum();
            assert_eq!(laid + owed, sections * share, "{line}");
            let weights = pass.terrain.as_ref().unwrap().kinds.as_ref().unwrap().weights(&if worlds { vec![arith, sentence] } else { vec![arith + sentence] }).unwrap();
            for (k, &n) in sites.iter().enumerate() {
                let turns = u128::from((sections / (arith + sentence) as u64 + 1) * longest);
                let (least, most) = (u128::from(laid - sections * longest) * weights.0[k] / weights.1, u128::from(laid) * weights.0[k] / weights.1 + turns);
                assert!((least.saturating_sub(u128::from(longest))..=most).contains(&u128::from(n)), "{line}: kind {k} took {n} sites between {least} and {most}");
            }
            assert!(sites[2] * 10 > laid * 8, "{line}: the kind that misses takes most of its world's sites: {sites:?}");
        }
        // a share under one region is met when its grants reach one: at a five-thousandth of a section (eight sites) a section's
        // share goes to the kind whose turn it is until it is owed its region, so the kinds are met in turn; what a share leaves
        // past the turn's region goes by weight, so the kind that misses is met besides, and no site is lost
        let mut thin = pass_of(&format!("terrain 2 600 400 1999600 strand sentences {}", words(&tensions)));
        let share = thin.terrain.as_ref().unwrap().share(41_490);
        assert_eq!(share, 8);
        let (mut laid, mut turns, mut besides) = (0u64, Vec::new(), Vec::new());
        for _ in 0..400 {
            let before = thin.terrain.as_ref().unwrap().kinds.as_ref().unwrap().turn;
            let section = terrain_section(&mut thin, &codec, seed).unwrap();
            let took = (thin.terrain.as_ref().unwrap().kinds.as_ref().unwrap().turn - before) as usize;
            assert!(took <= 1 && section.count <= 2);
            laid += section.sites;
            turns.extend_from_slice(&section.kinds[..took]);
            besides.extend_from_slice(&section.kinds[took..]);
        }
        let kinds = thin.terrain.as_ref().unwrap().kinds.clone().unwrap();
        assert_eq!(laid + kinds.owed.iter().sum::<u64>(), 400 * share);
        assert!(turns.len() > 30 && turns.iter().enumerate().all(|(i, &k)| k == i % (arith + sentence)), "the kinds are met in turn: {turns:?}");
        assert!(!besides.is_empty() && besides.iter().all(|&k| k == 2), "what the turns leave goes by weight: {besides:?}");
        // a terrain whose kinds are not its worlds' is refused
        let mut short = pass_of(&format!("terrain 2 600 1 1 strand sentences {}", words(&tensions[..arith])));
        assert!(terrain_section(&mut short, &codec, seed).is_err());
    }

    /// [definition; `kind_codes`] **A kind's tension is read at its answers**: with `answers` a kind's code is the comparison's own at the
    /// places its regions name among their compared places, a region's places following those of the regions before it; without, the
    /// opening's code over its regions' compared places.
    #[test]
    fn a_kinds_code_is_read_at_its_answers() {
        let receipt = |finals: Vec<(i64, usize)>, final_places: Vec<i64>| holonics_engine::field::Receipt { sites: 8, code_before: 0, code_after: None, halvings: 0, deposited: true, next: None, predicted: None, change: None, transfer: None, external: None, predicted_parts: None, opening: vec![(700, 5), (60, 3), (9, 9)], finals, final_places };
        let r = receipt(vec![(150, 5), (6, 3), (1000, 4)], vec![10, 20, 30, 40, 50, 1, 2, 3, 250, 250, 250, 250]);
        let read = vec![(1usize, vec![3usize, 4]), (0, vec![0, 1, 2])];
        assert_eq!(kind_codes(&r, &read, 3, true).unwrap(), vec![(6, 3), (90, 2), (0, 0)]);
        assert_eq!(kind_codes(&r, &read, 3, false).unwrap(), vec![(60, 3), (700, 5), (0, 0)]);
        assert!(kind_codes(&r, &[(1, vec![5])], 3, true).is_err(), "an answer past its region's compared places");
        assert!(kind_codes(&r, &[(3, vec![0])], 3, true).is_err(), "a kind the terrain holds no tension for");
        assert!(kind_codes(&receipt(vec![(150, 5)], vec![10, 20]), &[(0, vec![0])], 1, true).is_err(), "places that end before a region's");
    }

    /// [definition; the record §4 item 1] **A stretch's draws and cut are the port's**: the draws stand on the octaves `[4, 8)` to `[256, 512)`,
    /// a stretch that would leave fewer than the least context takes the rest with its context under the rest, a true end follows only a piece
    /// that closes, and a piece's places are its title, one line feed where it opens with a title, and its text.
    #[test]
    fn a_stretchs_draws_and_cut_are_the_ports() {
        for d in 1..2000u64 {
            let (q, a) = lengths_of(0x5EED, d, LEAST, OCTAVES);
            assert!((4..512).contains(&q) && (4..512).contains(&a));
            let (q2, a2, ends, done) = cut_of(0x5EED, d, 1 << 40, true, LEAST, OCTAVES);
            assert_eq!((q2, a2, ends, done), (q, a, false, false), "a piece with no end goes on");
            let rest = q + a + 3;
            let (q3, a3, ends, done) = cut_of(0x5EED, d, rest, true, LEAST, OCTAVES);
            assert_eq!((q3 + a3, ends, done, q3 < rest), (rest, true, true, true), "fewer than the least context left: the rest taken");
            let (_, _, ends, _) = cut_of(0x5EED, d, rest, false, LEAST, OCTAVES);
            assert!(!ends, "no true end past a piece that does not close");
            let (q4, a4, _, done) = cut_of(0x5EED, d, 1, true, LEAST, OCTAVES);
            assert_eq!((q4, a4, done), (0, 1, true), "a piece of one place");
        }
        let p = Piece { document: 0, offset: 0, title: 5, text: 9, opens: true, closes: true };
        assert_eq!(p.places(), 15);
        assert_eq!(Piece { opens: false, title: 0, ..p }.places(), 9);
        assert_eq!(Piece { title: 0, ..p }.places(), 9, "a piece that opens with no title has no line feed");
    }

    /// [definition; the record §4 item 2] **A stretch's state is the port's**: the writer's state resolves its context, the first `k` of its run in
    /// the octave order and the near tail, and counts its open places; a mask state's domain is `⌊2√(mK)⌋` over the whole stretch or past the
    /// context; both kinds are met.
    #[test]
    fn a_stretchs_state_is_the_ports() {
        let (mut writers, mut masks) = (0, 0);
        for d in 1..400u64 {
            let (q, a) = (7usize, 30usize);
            let classes: Vec<usize> = (0..q + a + NEAR).map(|t| t % 5).collect();
            let Stretch { region, kind, counted, .. } = state_of(0xABCD, d, classes, q, a);
            let open = region.unresolved.iter().filter(|&&u| u).count();
            match kind {
                Kind::Writer => {
                    writers += 1;
                    assert!((0..q).all(|t| !region.unresolved[t]) && (q + a..q + a + NEAR).all(|t| !region.unresolved[t]));
                    assert_eq!((counted, region.domain), (open, None));
                    assert!(open >= 1 && open <= a);
                }
                Kind::MaskWhole | Kind::MaskRun => {
                    masks += 1;
                    let from = if kind == Kind::MaskWhole { 0 } else { q };
                    assert!((0..from).all(|t| !region.unresolved[t]));
                    assert_eq!(region.domain, Some(((4 * (q + a + NEAR - from) * open) as u128).isqrt() as usize));
                    assert_eq!(Some(counted), region.domain);
                }
                Kind::Frontier => panic!("a keyed state is never the frontier's: the cut draws that one"),
            }
        }
        assert!(writers > 100 && masks > 100, "{writers} {masks}");
    }

    /// [definition; the record of the states a field trains on, §5 item 2] **A stretch's own state is the release's at a crossing of its
    /// octaves**: its context and near tail resolved, the run's places at distances under `2^o` resolved and every farther place open, `o` the
    /// stretch's count modulo the run's crossings, its code a code of its open places with no domain; every crossing is met in turn, and
    /// the state is the line's writer state wherever that state stands at a crossing (its order within an octave does not reach it).
    #[test]
    fn a_stretchs_own_state_is_the_releases_at_a_crossing_of_its_octaves() {
        use holonics_engine::passage::own_state_of;
        for a in [4usize, 5, 7, 8, 30, 64, 255, 256, 511] {
            let q = 7usize;
            let classes: Vec<usize> = (0..q + a + NEAR).map(|t| t % 5).collect();
            let crossings = (usize::BITS - a.leading_zeros()) as u64;
            let mut met = vec![0u32; crossings as usize];
            for d in 1..3 * crossings + 1 {
                let Stretch { region, kind, counted, .. } = own_state_of(d, classes.clone(), q, a);
                let o = (d % crossings) as u32;
                met[o as usize] += 1;
                assert_eq!((kind, region.domain, counted), (Kind::Writer, None, a + 1 - (1 << o)));
                for (t, &u) in region.unresolved.iter().enumerate() {
                    assert_eq!(u, t >= q && t < q + a && t + 1 - q >= 1 << o, "a={a} d={d} t={t}");
                }
                assert_eq!(region.unresolved.iter().filter(|&&u| u).count(), counted, "the code is a code of the open places");
            }
            assert!(met.iter().all(|&m| m == 3), "a={a}: every crossing met in turn ({met:?})");
        }
        // Where the line's keyed writer state stands at a crossing (`k = 2^o − 1`), it is the own state at that crossing.
        let (q, a) = (7usize, 30usize);
        let classes: Vec<usize> = (0..q + a + NEAR).map(|t| t % 5).collect();
        let mut seen = 0;
        for d in 1..4000u64 {
            let keyed = state_of(0xABCD, d, classes.clone(), q, a);
            if keyed.kind != Kind::Writer || !(keyed.counted == a || (a + 1 - keyed.counted).is_power_of_two()) {
                continue;
            }
            let k = a - keyed.counted;
            let o = (usize::BITS - (k + 1).leading_zeros() - 1) as u64;
            let own = own_state_of(o, classes.clone(), q, a);
            assert_eq!(own.region.unresolved, keyed.region.unresolved, "d={d} k={k}");
            seen += 1;
        }
        assert!(seen > 20, "{seen}");
    }

    /// [the lead, November 25] **A section's consecutive stretches of a slice are joined into one passage** (`join_stretches`): a slice's
    /// stretches join while none ends its piece and the passage stays within the reach, each joined one's first place a stretch start;
    /// another slice's between them stands apart, and a stretch ending its piece closes its slice's passage.
    #[test]
    fn a_slices_consecutive_stretches_join_into_one_passage_within_the_reach() {
        let strand = |n: usize, c: usize| OwnedRegion { strand: true, past: true, ..OwnedRegion::plain(vec![c; n], vec![false; n]) };
        let regions = vec![strand(4, 1), strand(3, 2), strand(5, 1), strand(2, 1), strand(6, 1), strand(3, 2)];
        let slices = [0usize, 1, 0, 0, 0, 1];
        let done = [false, false, false, true, false, false];
        let (out, out_slices, counted) = join_stretches(regions, &slices, &done, &[3, 2, 4, 1, 5, 2], 40, u64::MAX, false);
        assert_eq!(counted, vec![3 + 4 + 1 + 1 + 1, 2 + 2 + 1, 5], "each later stretch's first place is compared");
        assert_eq!(out_slices, vec![0, 1, 0], "slice 0's first three joined, slice 1's two joined, slice 0's fourth after its piece ended");
        assert_eq!((out[0].classes.len(), out[0].stretches.clone()), (11, vec![4, 9]));
        assert_eq!((out[1].classes.len(), out[1].stretches.clone()), (6, vec![3]));
        assert_eq!((out[2].classes.len(), out[2].stretches.clone()), (6, vec![]));
        let (short, _, _) = join_stretches(vec![strand(4, 1), strand(5, 1), strand(3, 1)], &[0, 0, 0], &[false; 3], &[3, 4, 2], 18, u64::MAX, false);
        assert_eq!(short.iter().map(|r| (r.classes.len(), r.stretches.clone())).collect::<Vec<_>>(), vec![(9, vec![4]), (3, vec![])], "a passage staged as its two streams stays within the reach");
        let (bound, _, _) = join_stretches(vec![strand(4, 1), strand(5, 1), strand(3, 1)], &[0, 0, 0], &[false; 3], &[3, 4, 2], 40, 18 * 18, false);
        assert_eq!(bound.iter().map(|r| r.classes.len()).collect::<Vec<_>>(), vec![9, 3], "and its two streams within the section's bound of pairs");
        // Heard whole, the same passages keep no cut between their stretches, and the same places are compared.
        let regions = vec![strand(4, 1), strand(3, 2), strand(5, 1), strand(2, 1), strand(6, 1), strand(3, 2)];
        let (whole, whole_slices, whole_counted) = join_stretches(regions, &slices, &done, &[3, 2, 4, 1, 5, 2], 40, u64::MAX, true);
        assert_eq!((whole_slices, whole_counted), (out_slices, counted), "heard whole, the same passages and counts");
        assert_eq!(whole.iter().map(|r| (r.classes.len(), r.stretches.is_empty())).collect::<Vec<_>>(), vec![(11, true), (6, true), (6, true)], "and no cut between their stretches");
    }
}
