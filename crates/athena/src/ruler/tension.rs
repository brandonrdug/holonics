//! [measurement] **`read-tension`, the tension at the
//! strand's return**: what the present faces cannot bridge at a place, written out so that a ruler on the host can read it against a pool of
//! products of the place's own faces.
//!
//! Why: the crossing triad entered the line at lap 75 with drawn legs and its return at zero, and after a lap the digits of a held sum coded
//! as before, with the return zeroed or not (`receipts/2026-11-16_worldcross/`). With `W_T = 0` the legs' covectors vanish, and a law that
//! lives wholly in a product is read by no pair term (`code.triad-character-of-composition`), so drawn legs meet it only by a walk. The
//! founding law of October 24 reads the remainder against a pool instead (`contact.pool-founding`): the best face is the reduced-rank regression
//! of the covector on the pool. The engine had no reading of that covector beside the pool's operands. This is it.
//!
//! A reading on the host's threads (it opens no card): the state is read, never written. A ruler: it names places by a table's layout,
//! outside the machine.

use crate::exterior::*;
use crate::store::{open_slice, refuse_variables, role_names, store_counts};
use holonics_engine::codec::Codec;
use holonics_engine::field::Learner;
use holonics_engine::passage::{Cut, Stretch};
use holonics_engine::region::{view_of, OwnedRegion};
use rayon::prelude::*;
use std::io::Write;
use std::path::Path;

/// `read-tension UNITS UNITS_SHA KEYS KEYS_SHA CODEC CODEC_SHA FORMS FORMS_SHA STATE STATE_SHA OUT`. `FORMS` is a table of rows
/// `label<TAB>prompt<TAB>run[<TAB>places]` (a line feed written `\n`; `read-forms`' table with one field more): each named place of the run
/// (a comma list of indices into the run; every place where the field is absent) is opened alone with the rest of the record known, the
/// one-place receiver, and the region's forward and reverse are read ([`holonics_engine::field::Constitution::crossing_tension`]). For each
/// such place and each tick, `OUT` takes one row: in `rows.tsv` its `label`, `place`, `tick` and the place's code on `2^(−20)` bits, and in
/// `lambda.i64`, `read.i32`, `current.i64` and `products.i64` (little-endian, row after row) the covector the tick's reverse receives at the
/// place (`D` entries on `2^(−24)`), the pair chart `r̂′` there (`D` on `2^(−16)`), the current the tick gathered there (`2M` on `2^(−16)`) and
/// the triads' products there (`2J` on `2^(−16)`). `dims.tsv` names the four widths.
pub fn read_tension(args: &[String]) -> Result<()> {
    // [measurement] With `all`, every site of each region is written at every tick (`rows.tsv` then gives the
    // row's `site` and whether it is the open one), with the tick's opening chart beside the pair chart (`chart.i32`, what the tick's keys,
    // probes and values read) and, in `shares.tsv`, the open place's row by tick and head: each source site and its share of the row's
    // weight in millionths. A ruler traces a far symbol's way to the open place link by link from them.
    // [measurement] With `carry=MILLI`, every open row carries its lock along the ticks at `γ = MILLI/1000`
    // ([`holonics_engine::field::Constitution::lock_carry`]): a ruler's forward, read before the stage is a law.
    // [measurement] With `shares`, `shares.tsv` alone of `all`'s files is written (the open place's row by tick
    // and head), for a ruler that closes a menu of the rows on longer regions without every site's charts on disk.
    let usage = "read-tension UNITS UNITS_SHA KEYS KEYS_SHA CODEC CODEC_SHA FORMS FORMS_SHA STATE STATE_SHA OUT [all] [shares] [mixed] [carry=MILLI]";
    if args.len() < 12 || args.len() > 16 {
        return Err(usage.into());
    }
    let (mut all, mut carry, mut shares_alone) = (false, None, false);
    // [measurement] With `mixed`, each named place is opened with a keyed half of its run's other places open beside it
    // (a place joins where [`keyed_bit`] of `label:place:other` is odd), so a place is read as a release meets it, some of
    // its run written and some not; `all` then writes every open site of the region as an open row.
    let mut mixed = false;
    for word in &args[12..] {
        match (word.as_str(), word.strip_prefix("carry=")) {
            ("all", _) => all = true,
            ("mixed", _) => mixed = true,
            ("shares", _) => shares_alone = true,
            (_, Some(m)) => carry = Some(crate::ruler::tension::carry_of(m)?),
            _ => return Err(usage.into()),
        }
    }
    let started = std::time::Instant::now();
    refuse_variables("read-tension")?;
    let units = units_of(&args[1], &args[2])?;
    let _keys = pinned_read(&args[3], &args[4], READ_BUDGET as usize)?;
    let codec = Codec::from_text(&String::from_utf8(pinned_read(&args[5], &args[6], READ_BUDGET as usize)?)?, units)?;
    let table = String::from_utf8(pinned_read(&args[7], &args[8], READ_BUDGET as usize)?)?;
    let mut learner = Learner::from_text(std::str::from_utf8(&pinned_read(&args[9], &args[10], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
    if learner.field.declaration.alphabet != codec.alphabet() {
        return Err("a state whose alphabet is not its codec's".into());
    }
    learner.field.lock_carry = carry;
    let out = Path::new(&args[11]);
    let unescape = |t: &str| t.replace("\\n", "\n");
    // (label, the place's index in its run, the place's site, the region)
    let mut work: Vec<(String, usize, usize, OwnedRegion)> = Vec::new();
    for line in table.lines() {
        let w: Vec<&str> = line.split('\t').collect();
        let (label, prompt, run, places) = match w[..] {
            [label, prompt, run] => (label, prompt, run, None),
            [label, prompt, run, places] => (label, prompt, run, Some(places)),
            _ => return Err("a tension row that is not three or four fields".into()),
        };
        let (p, r) = (codec.encode(unescape(prompt).as_bytes())?, codec.encode(unescape(run).as_bytes())?);
        if p.is_empty() || r.is_empty() {
            return Err("a tension row with an empty prompt or run".into());
        }
        let places: Vec<usize> = match places {
            None => (0..r.len()).collect(),
            Some(text) => text.split(',').map(|s| s.parse::<usize>().map_err(|_| "a place that is not an index")).collect::<std::result::Result<_, _>>()?,
        };
        let mut classes = p.clone();
        classes.extend_from_slice(&r);
        for j in places {
            if j >= r.len() {
                return Err("a place past its run".into());
            }
            let mut open = vec![false; classes.len()];
            open[p.len() + j] = true;
            if mixed {
                for other in (0..r.len()).filter(|&o| o != j) {
                    open[p.len() + other] = keyed_bit(&format!("{label}:{j}:{other}")) & 1 == 1;
                }
            }
            work.push((label.to_string(), j, p.len() + j, OwnedRegion::plain(classes.clone(), open)));
        }
    }
    if work.is_empty() {
        return Err("a tension table of no places".into());
    }
    let d = learner.field.declaration;
    let (dw, m2, j2, c2, ticks) = (d.width, 2 * d.heads * d.modes, 2 * d.triads, 2 * d.carry, d.ticks);
    std::fs::create_dir(out)?;
    write_new(&out.join("dims.tsv"), format!("lambda\t{dw}\nread\t{dw}\ncurrent\t{m2}\nproducts\t{j2}\nticks\t{ticks}\ncharge\t{c2}\n").as_bytes())?;
    println!("TENSION_LAW places={} ticks={ticks} width={dw} current={m2} products={j2} circles={} carry={} threads={} ms={}", work.len(), d.carry, carry.map_or("-".to_string(), |g| g.to_string()), rayon::current_num_threads(), started.elapsed().as_millis());
    // The locks' temperatures as the state holds them: `log₂ T` on the material's grain, one a head and receiver kind (a class receiver, a listener).
    let temper = learner.field.layout().temper;
    println!("TENSION_TEMPER log2_on_2^-24 {}", (0..2 * d.heads).map(|k| learner.field.theta[temper + k].to_string()).collect::<Vec<_>>().join(" "));
    let create = |name: &str| -> Result<std::io::BufWriter<std::fs::File>> { Ok(std::io::BufWriter::new(std::fs::OpenOptions::new().write(true).create_new(true).open(out.join(name))?)) };
    let (mut rows, mut lambda, mut read, mut current, mut products) = (create("rows.tsv")?, create("lambda.i64")?, create("read.i32")?, create("current.i64")?, create("products.i64")?);
    // With `shares` the named place's opening chart is written beside its row (`chart.i32`, what the site's leg reads).
    let (mut chart, mut shares) = (if all || shares_alone { Some(create("chart.i32")?) } else { None }, if all || shares_alone { Some(create("shares.tsv")?) } else { None });
    // With `all`, each site's value word beside its chart (`value.i64`, `2M` entries on `2^(−16)`): what the site offers a row that meets it.
    let mut value = if all { Some(create("value.i64")?) } else { None };
    // The open place's whole face, a record a place in the table's order (`faces.i64`, the code of each of the `A` classes on `2^(−20)` bits).
    let mut faces = create("faces.i64")?;
    // [measurement] Each row's carry circles (`charge.i64` and `gate.i64`, `2C` entries a row, the real parts then the
    // imaginary: the charge arriving at the site on `2^(−16)` and the site's gate on `2^(−30)`), for a ruler's read of a circle's phase by its
    // harmonics; `dims.tsv` names their width as `charge`.
    let (mut charge, mut gate) = (create("charge.i64")?, create("gate.i64")?);
    let mut written = 0usize;
    // Regions in blocks, so that what is held before it is written stays bounded; rows in the table's order.
    for block in work.chunks(1024) {
        let reads: Vec<std::result::Result<holonics_engine::field::CrossingTension, String>> =
            block.par_iter().map(|(_, _, _, region)| learner.field.crossing_tension(&view_of(region)).map_err(|e| e.to_string())).collect();
        for ((label, place, site, _), tension) in block.iter().zip(reads) {
            let tension = tension?;
            let code = tension.codes[*site].ok_or("an open place without a face")?;
            for &v in tension.faces[*site].as_ref().ok_or("an open place without a face")? {
                faces.write_all(&v.to_le_bytes())?;
            }
            let sites = if all { 0..tension.codes.len() } else { *site..*site + 1 };
            for k in 0..ticks {
                for s in sites.clone() {
                    if all {
                        writeln!(rows, "{label}\t{place}\t{k}\t{code}\t{s}\t{}", u8::from(s == *site))?;
                    } else {
                        writeln!(rows, "{label}\t{place}\t{k}\t{code}")?;
                    }
                    for &v in &tension.lambda[k][s * dw..(s + 1) * dw] {
                        lambda.write_all(&v.to_le_bytes())?;
                    }
                    for &v in &tension.read[k][s * dw..(s + 1) * dw] {
                        read.write_all(&v.to_le_bytes())?;
                    }
                    for &v in &tension.current[k][s * m2..(s + 1) * m2] {
                        current.write_all(&v.to_le_bytes())?;
                    }
                    if j2 > 0 {
                        for &v in &tension.products[k][s * j2..(s + 1) * j2] {
                            products.write_all(&v.to_le_bytes())?;
                        }
                    }
                    if let Some(c) = chart.as_mut() {
                        for &v in &tension.chart[k][s * dw..(s + 1) * dw] {
                            c.write_all(&v.to_le_bytes())?;
                        }
                    }
                    if let Some(c) = value.as_mut() {
                        for &v in &tension.value[k][s * m2..(s + 1) * m2] {
                            c.write_all(&v.to_le_bytes())?;
                        }
                    }
                    if c2 > 0 {
                        for &v in &tension.charge[k][s * c2..(s + 1) * c2] {
                            charge.write_all(&v.to_le_bytes())?;
                        }
                        for &v in &tension.gate[k][s * c2..(s + 1) * c2] {
                            gate.write_all(&v.to_le_bytes())?;
                        }
                    }
                    written += 1;
                }
                if let Some(f) = shares.as_mut() {
                    for (h, i, srcs) in tension.sources[k].iter().filter(|(_, i, _)| i == site) {
                        let line: Vec<String> = srcs.iter().map(|&(j, p, s)| format!("{j}:{}:{s}", (p * 1_000_000) >> holonics_engine::width::SHARE_BITS)).collect();
                        writeln!(f, "{label}\t{place}\t{k}\t{h}\t{i}\t{}", line.join(" "))?;
                    }
                }
            }
        }
        println!("TENSION_BLOCK rows={written} ms={}", started.elapsed().as_millis());
    }
    for w in [&mut rows, &mut lambda, &mut read, &mut current, &mut products, &mut faces, &mut charge, &mut gate] {
        w.flush()?;
    }
    if let Some(c) = chart.as_mut() {
        c.flush()?;
    }
    if let Some(c) = value.as_mut() {
        c.flush()?;
    }
    if let Some(f) = shares.as_mut() {
        f.flush()?;
    }
    println!("TENSION_DONE rows={written} places={} ms={}", work.len(), started.elapsed().as_millis());
    Ok(())
}

/// `read-tension-store UNITS UNITS_SHA STORE STORE_SHA ROLE KEYS KEYS_SHA CODEC CODEC_SHA SECTIONS STATE STATE_SHA OUT [EVERY]`: **the tension
/// over the sections a lap would meet next.** The store's `ROLE` is cut from the state's own pass as `train-store` cuts it (the same keyed
/// stretches and states, under the pass's two bounds; a world's acts are not posed: every stretch is read as the passage wrote it), `SECTIONS`
/// sections, and each region's forward and reverse are read. Every open site is written at every tick, and every written site whose index in
/// its region is a multiple of `EVERY` (one by default: all of them). `rows.tsv` gives a row's `slice`, `section`, `region`, `site`, `tick`,
/// whether the site is open, its class, and an open site's code on `2^(−20)` bits (`-1` at a written one); the four files of
/// [`read_tension`] hold the row's covector, pair chart, current and triads' products. The directory is private: it holds no text, but its
/// rows are the passage's places.
pub fn read_tension_store(args: &[String]) -> Result<()> {
    if args.len() != 14 && args.len() != 15 {
        return Err("read-tension-store UNITS UNITS_SHA STORE STORE_SHA ROLE KEYS KEYS_SHA CODEC CODEC_SHA SECTIONS STATE STATE_SHA OUT [EVERY]".into());
    }
    let started = std::time::Instant::now();
    refuse_variables("read-tension-store")?;
    let units = units_of(&args[1], &args[2])?;
    if !units.merges().is_empty() {
        return Err("the store's cut is on bytes: a units file of merges is refused".into());
    }
    let store = Path::new(&args[3]);
    let counts = store_counts(std::str::from_utf8(&pinned_read(&store.join("STORE.tsv").to_string_lossy(), &args[4], READ_BUDGET as usize)?)?)?;
    let role = args[5].as_str();
    let keys = pinned_read(&args[6], &args[7], READ_BUDGET as usize)?;
    let seed = u64::from_be_bytes(keys.get(keys.len().saturating_sub(8)..).filter(|w| w.len() == 8).ok_or("a key file of fewer than eight bytes")?.try_into()?);
    let codec = Codec::from_text(&String::from_utf8(pinned_read(&args[8], &args[9], READ_BUDGET as usize)?)?, units)?;
    let sections = positive(&args[10])?;
    let learner = Learner::from_text(std::str::from_utf8(&pinned_read(&args[11], &args[12], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
    let pass = learner.pass.clone().ok_or("a state with no pass line: read-tension-store reads a state of the store's line")?;
    if learner.field.declaration.alphabet != codec.alphabet() {
        return Err("a state whose alphabet is not its codec's".into());
    }
    let out = Path::new(&args[13]);
    let every = match args.get(14) {
        Some(e) => positive(e)?,
        None => 1,
    };
    let names = role_names(&counts, role);
    if pass.role != role || pass.slices.iter().map(|s| s.name.as_str()).ne(names.iter().copied()) {
        return Err("a state whose pass is of another role or slices".into());
    }
    let mut slices = Vec::with_capacity(names.len());
    for &name in &names {
        slices.push(open_slice(store, role, name, &counts)?);
    }
    let d = learner.field.declaration;
    let (dw, m2, j2, ticks) = (d.width, 2 * d.heads * d.modes, 2 * d.triads, d.ticks);
    std::fs::create_dir(out)?;
    write_new(&out.join("dims.tsv"), format!("lambda\t{dw}\nread\t{dw}\ncurrent\t{m2}\nproducts\t{j2}\nticks\t{ticks}\n").as_bytes())?;
    println!("TENSION_LAW role={role} sections={sections} every={every} ticks={ticks} width={dw} current={m2} products={j2} threads={} ms={}", rayon::current_num_threads(), started.elapsed().as_millis());
    let create = |name: &str| -> Result<std::io::BufWriter<std::fs::File>> { Ok(std::io::BufWriter::new(std::fs::OpenOptions::new().write(true).create_new(true).open(out.join(name))?)) };
    let (mut rows, mut lambda, mut read, mut current, mut products) = (create("rows.tsv")?, create("lambda.i64")?, create("read.i32")?, create("current.i64")?, create("products.i64")?);
    // [measurement] Beside them, each row's opening chart (`chart.i32`, what a tick's probes read) and, for every
    // open site at every tick and head, its row's temperature covector as the reverse forms it before the rows are summed into the head's one
    // entry (`temper.tsv`: `slice`, `section`, `region`, `site`, `tick`, `head`, `δℓ` on `2^(−40)`): the premise of a row's own temperature.
    let (mut chart, mut temper) = (create("chart.i32")?, create("temper.tsv")?);
    let mut cut = Cut { seed, slices, pass };
    let (mut done, mut written) = (0usize, 0usize);
    while done < sections {
        let mut regions: Vec<(usize, OwnedRegion)> = Vec::new();
        let (mut in_pairs, mut in_sites) = (0u64, 0u64);
        // The section's terrain first, as `train-store` draws it ([`crate::store::terrain_section`]), its rows named
        // `terrain`: the tension a lap would meet next includes the terrain's share.
        let mut stretches = 0usize;
        if cut.pass.terrain.is_some() {
            let drawn = crate::store::terrain_section(&mut cut.pass, &codec, seed)?;
            (in_pairs, in_sites) = (drawn.pairs, drawn.sites);
            regions.extend(drawn.regions.into_iter().map(|(region, _)| (usize::MAX, region)));
        }
        while let Some(drawn) = cut.next() {
            let n = drawn.sites();
            stretches += 1;
            if in_sites > 0 && (in_pairs + n * n > cut.pass.pairs || in_sites + n > cut.pass.sites) {
                break;
            }
            let slice = drawn.slice;
            let Stretch { region, .. } = cut.take(drawn, &codec)?;
            (in_pairs, in_sites) = (in_pairs + n * n, in_sites + n);
            regions.push((slice, region));
        }
        if regions.is_empty() || stretches == 0 {
            break;
        }
        // A stretch the pass reads by two streams is read on that regime ([`Constitution::strand_tension`]): its rows are
        // its open places, every place past the first, each compared at its own frontier as the writer compares it.
        let reads: Vec<std::result::Result<holonics_engine::field::CrossingTension, String>> = regions
            .par_iter()
            .map(|(_, region)| if region.strand { learner.field.strand_tension(&region.classes, region.past, region.second) } else { learner.field.crossing_tension(&view_of(region)) }.map_err(|e| e.to_string()))
            .collect();
        for (r, ((slice, region), tension)) in regions.iter().zip(reads).enumerate() {
            let tension = tension?;
            for site in 0..region.classes.len() {
                let open = if region.strand { site > 0 } else { region.unresolved[site] };
                if region.strand && !open {
                    continue;
                }
                if !open && site % every != 0 {
                    continue;
                }
                let code = if open { tension.codes[site].ok_or("an open place without a face")? } else { -1 };
                for k in 0..ticks {
                    writeln!(rows, "{}\t{done}\t{r}\t{site}\t{k}\t{}\t{}\t{code}", if *slice == usize::MAX { "terrain" } else { names[*slice] }, u8::from(open), region.classes[site])?;
                    for &v in &tension.lambda[k][site * dw..(site + 1) * dw] {
                        lambda.write_all(&v.to_le_bytes())?;
                    }
                    for &v in &tension.read[k][site * dw..(site + 1) * dw] {
                        read.write_all(&v.to_le_bytes())?;
                    }
                    for &v in &tension.chart[k][site * dw..(site + 1) * dw] {
                        chart.write_all(&v.to_le_bytes())?;
                    }
                    for &v in &tension.current[k][site * m2..(site + 1) * m2] {
                        current.write_all(&v.to_le_bytes())?;
                    }
                    if j2 > 0 {
                        for &v in &tension.products[k][site * j2..(site + 1) * j2] {
                            products.write_all(&v.to_le_bytes())?;
                        }
                    }
                    written += 1;
                }
            }
            for (k, rows_k) in tension.temper.iter().enumerate() {
                for &(h, i, dl) in rows_k {
                    writeln!(temper, "{}\t{done}\t{r}\t{i}\t{k}\t{h}\t{dl}", if *slice == usize::MAX { "terrain" } else { names[*slice] })?;
                }
            }
        }
        done += 1;
        println!("TENSION_SECTION n={done} regions={} sites={in_sites} rows={written} ms={}", regions.len(), started.elapsed().as_millis());
    }
    for w in [&mut rows, &mut lambda, &mut read, &mut current, &mut products, &mut chart, &mut temper] {
        w.flush()?;
    }
    println!("TENSION_DONE rows={written} sections={done} ms={}", started.elapsed().as_millis());
    Ok(())
}

/// A ruler's carried-lock gain from thousandths, on `2^(−30)`: `carry=1000` is a row that keeps its whole lock.
pub fn carry_of(milli: &str) -> Result<i64> {
    let m: i64 = milli.parse().map_err(|_| "carry=MILLI is a count of thousandths")?;
    if !(0..=1000).contains(&m) {
        return Err("carry=MILLI stands between 0 and 1000".into());
    }
    Ok((m << 30) / 1000)
}

/// [measurement] `try-passes UNITS UNITS_SHA KEYS KEYS_SHA CODEC
/// CODEC_SHA FORMS FORMS_SHA STATE STATE_SHA PASSES RECORDS OUT`: **passes over a small table by the learner's own section step**: the
/// state's learner takes `PASSES` passes over a forms table (`label<TAB>prompt<TAB>run`, and `suffix` as a fourth field where a row's run
/// is opened from a keyed place to its end), `RECORDS` records a section, each record a region
/// with a keyed half of its run's places open (a place is open where [`keyed_bit`] of `label:pass:place` is odd, and one place where none
/// is), on the realization it is called through (the card under `train`, the host's threads under `host`), and the learner is
/// written to `OUT`. One line a pass: its sections, its sites and its code in nats a place.
///
/// Why: the tempering study (the record of the step back, §6) reads what many passes over little do to the machine, law by law, on tables
/// of a few thousand records. A field the card does not realize (closed characters) is tried on the host's threads as a premise's trial,
/// reported as one. The state it writes is a study's: it is no line's state and no lap trains from it.
///
/// With `READ READ_SHA EVERY SAVE` after `OUT` (the long trial of November 17, the step back's record §11): every `EVERY` passes, and before
/// the first, the rows of a second table are read with nothing deposited, gathered by the first field of their labels, and one line a
/// group is printed (`TRIAL_READ`): the code of the answer's last digit open alone (the one-place receiver), the same digit's code with
/// the whole run open (the state a free release's first read meets), and the answer's first digit open alone where the answer has two
/// digits or more, in millionths of a nat a place, with the mean density at the written last digit in thousandths. Every `SAVE` passes
/// the learner is written to `OUT.pN`. A row whose run holds no line feed past its first place is a plain row (a stretch of text): its
/// two reads are a keyed half of its run open (the key the row's label and the place, the same at every pass) and the whole run open,
/// each a mean over the open places; its third is the whole run open again, coded at the run's first place alone (the next place on
/// its left context, the state a write's first place meets). With `ROWS` after `SAVE`, each pass takes the table's next `ROWS` rows
/// and never a row twice: a stream, the arm that tells a world dwelt on from records repeated.
pub fn try_passes(args: &[String], realization: &mut dyn holonics_engine::realization::Realization) -> Result<()> {
    if args.len() != 14 && args.len() != 18 && args.len() != 19 {
        return Err("try-passes UNITS UNITS_SHA KEYS KEYS_SHA CODEC CODEC_SHA FORMS FORMS_SHA STATE STATE_SHA PASSES RECORDS OUT [READ READ_SHA EVERY SAVE [ROWS]]".into());
    }
    let started = std::time::Instant::now();
    refuse_variables("try-passes")?;
    let units = units_of(&args[1], &args[2])?;
    let _keys = pinned_read(&args[3], &args[4], READ_BUDGET as usize)?;
    let codec = Codec::from_text(&String::from_utf8(pinned_read(&args[5], &args[6], READ_BUDGET as usize)?)?, units)?;
    let table = String::from_utf8(pinned_read(&args[7], &args[8], READ_BUDGET as usize)?)?;
    let mut learner = Learner::from_text(std::str::from_utf8(&pinned_read(&args[9], &args[10], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
    if learner.field.declaration.alphabet != codec.alphabet() {
        return Err("a state whose alphabet is not its codec's".into());
    }
    let (sweeps, records): (usize, usize) = (args[11].parse()?, args[12].parse()?);
    // With `ROWS`, a pass takes the table's next `ROWS` rows where it would take the table whole, so no row is met twice (a stream).
    let stride: Option<usize> = match args.get(18) {
        Some(w) => Some(w.parse::<usize>().ok().filter(|&n| n > 0).ok_or("ROWS is a count of one or more")?),
        None => None,
    };
    let out = Path::new(&args[13]);
    if out.exists() || sweeps == 0 || records == 0 {
        return Err("try-passes writes a new state from one pass or more of one record or more a section".into());
    }
    let unescape = |t: &str| t.replace("\\n", "\n");
    // A row's fourth field, where it stands, names its opening: `suffix` opens the run from a keyed place to its end (the state a write
    // in place order meets: every earlier place known, every later one open); absent, a keyed half of the run's places.
    // `first` opens the row's prompt and holds its run known: a place compared on what stands to its right (the backward reader's state).
    // `strand` reads the row by two streams, every place compared at its own frontier.
    let mut rows: Vec<(String, Vec<usize>, Vec<usize>, u8)> = Vec::new();
    for line in table.lines() {
        let w: Vec<&str> = line.split('\t').collect();
        if w.len() < 3 {
            return Err("a forms row that is not label, prompt and run".into());
        }
        let (p, r) = (codec.encode(unescape(w[1]).as_bytes())?, codec.encode(unescape(w[2]).as_bytes())?);
        if p.is_empty() || r.is_empty() {
            return Err("a forms row with an empty prompt or run".into());
        }
        let opening = match w.get(3).copied() {
            None | Some("") => 0u8,
            Some("suffix") => 1,
            Some("first") => 2,
            // `strand`: the row read by two streams as the pass reads its frontier ([`OwnedRegion::strand`], with
            // the pass's `past` and `second`), every place compared at its own frontier: the regime the writer (`write-next`) reads a state
            // in whose pass reads so. Why: the dwell on plain rows founded the held sums' digit (0.0005 nats) and its free writes came out
            // 0 of 95, because L76's pass reads by two streams and the writer reads there.
            Some("strand") => 3,
            Some(_) => return Err("a forms row whose opening is not `suffix`, `first` or `strand`".into()),
        };
        rows.push((w[0].to_string(), p, r, opening));
    }
    if stride.is_some_and(|n| n * sweeps > rows.len()) {
        return Err("a stream of fewer rows than its passes take".into());
    }
    println!("TRIAL_PASSES records={} passes={sweeps} records_a_section={records} closed={} leak={} threads={}", rows.len(), learner.field.declaration.closed, learner.leak.map_or("none".to_string(), |k| k.to_string()), rayon::current_num_threads());
    // The read table, where one is given: each row's group, prompt, run and the place of its answer's last digit in the run.
    let mut read_rows: Vec<(String, Vec<usize>, Vec<usize>, Option<usize>, String, bool)> = Vec::new();
    let (mut every, mut save) = (0usize, 0usize);
    if args.len() >= 18 {
        let feed = codec.encode(b"\n")?;
        if feed.len() != 1 {
            return Err("a codec whose line feed is not one class".into());
        }
        for line in String::from_utf8(pinned_read(&args[14], &args[15], READ_BUDGET as usize)?)?.lines() {
            let w: Vec<&str> = line.split('\t').collect();
            if w.len() < 3 {
                return Err("a read row that is not label, prompt and run".into());
            }
            let (p, r) = (codec.encode(unescape(w[1]).as_bytes())?, codec.encode(unescape(w[2]).as_bytes())?);
            if p.is_empty() || r.is_empty() {
                return Err("a read row with an empty prompt or run".into());
            }
            let last = r.iter().position(|&c| c == feed[0]).filter(|&at| at > 0).map(|at| at - 1);
            // A read row with `first` as its fourth field is read with its prompt open and its run known, at each of its three reads.
            let first = w.get(3).copied() == Some("first");
            read_rows.push((w[0].split(':').next().unwrap_or("").to_string(), p, r, if first { None } else { last }, w[0].to_string(), first));
        }
        (every, save) = (args[16].parse()?, args[17].parse()?);
        if every == 0 || save == 0 || read_rows.is_empty() {
            return Err("try-passes reads a table of one row or more every pass or more, and saves every pass or more".into());
        }
    }
    // One read of the read table: the last digit open alone, the whole run open, the first digit open alone.
    let read_table = |learner: &Learner, realization: &mut dyn holonics_engine::realization::Realization, pass: usize| -> Result<()> {
        if read_rows.is_empty() {
            return Ok(());
        }
        let region_of = |(_, p, r, last, label, first): &(String, Vec<usize>, Vec<usize>, Option<usize>, String, bool), kind: usize| {
            let mut classes = p.clone();
            classes.extend_from_slice(r);
            let mut open = vec![false; classes.len()];
            if *first {
                open[..p.len()].fill(true);
                return OwnedRegion::plain(classes, open);
            }
            match (kind, last) {
                (0, Some(last)) => open[p.len() + last] = true,
                (0, None) => {
                    for j in 0..r.len() {
                        open[p.len() + j] = keyed_bit(&format!("{label}:read:{j}")) & 1 == 1;
                    }
                    if !open.iter().any(|&o| o) {
                        open[p.len()] = true;
                    }
                }
                (1, _) | (2, None) => open[p.len()..].fill(true),
                _ => open[p.len()] = true,
            }
            OwnedRegion::plain(classes, open)
        };
        let mut groups: std::collections::BTreeMap<String, [(i128, usize); 3]> = std::collections::BTreeMap::new();
        // The density at the written class, each place's on 2^(−20) (a reading's width), summed a group.
        let mut mass: std::collections::BTreeMap<String, u128> = std::collections::BTreeMap::new();
        for kind in 0..3usize {
            let regions: Vec<OwnedRegion> = read_rows.iter().map(|row| region_of(row, kind)).collect();
            let views: Vec<_> = regions.iter().map(view_of).collect();
            let faces = realization.read_faces(&learner.field, &views).map_err(|e| e.to_string())?;
            for ((row, face), region) in read_rows.iter().zip(&faces).zip(&regions) {
                // A plain row sums every open place of its two reads; a sum's row reads its one place.
                let places: Vec<usize> = match (kind, row.3) {
                    _ if row.5 => (0..row.1.len()).collect(),
                    (2, Some(0)) => continue,
                    // A plain row's third read: its whole run open, coded at its first place alone (the next place on its left context).
                    (2, None) => vec![row.1.len()],
                    (2, Some(_)) => vec![row.1.len()],
                    (_, Some(last)) => vec![row.1.len() + last],
                    (_, None) => (row.1.len()..region.classes.len()).filter(|&t| region.unresolved[t]).collect(),
                };
                for at in places {
                    let f = face[at].as_ref().ok_or("a read place that carries no face")?;
                    let (m, t) = (f.masses[region.classes[at]], f.total);
                    let slot = &mut groups.entry(row.0.clone()).or_insert([(0, 0); 3])[kind];
                    slot.0 += i128::from(holonics_engine::field::ratio_code(m, t));
                    slot.1 += 1;
                    if kind == 0 {
                        *mass.entry(row.0.clone()).or_insert(0) += (m << 20) / t.max(1);
                    }
                }
            }
        }
        for (group, sums) in &groups {
            let nats = |(code, n): (i128, usize)| ((code * holonics_engine::field::ln2_face() * 1_000_000) >> 50) / n.max(1) as i128;
            println!(
                "TRIAL_READ pass={pass} group={group} rows={} last_alone={} last_run_open={} first_alone={} first_rows={} density_at_last_milli={}",
                sums[0].1,
                nats(sums[0]),
                nats(sums[1]),
                nats(sums[2]),
                sums[2].1,
                (mass.get(group).copied().unwrap_or(0) * 1000 / sums[0].1.max(1) as u128) >> 20
            );
        }
        Ok(())
    };
    read_table(&learner, realization, 0)?;
    let mut section = 0usize;
    for sweep in 0..sweeps {
        let (mut sites, mut code) = (0usize, 0i128);
        let taken = match stride {
            Some(n) => &rows[sweep * n..(sweep + 1) * n],
            None => &rows[..],
        };
        for chunk in taken.chunks(records) {
            let regions: Vec<OwnedRegion> = chunk
                .iter()
                .map(|(label, p, r, opening)| {
                    let bit = |j: usize| keyed_bit(&format!("{label}:{sweep}:{j}"));
                    let mut classes = p.clone();
                    classes.extend_from_slice(r);
                    let mut open = vec![false; classes.len()];
                    if *opening == 3 {
                        let (past, second) = learner.pass.as_ref().map_or((false, false), |q| (q.past, q.second));
                        let n = classes.len();
                        return OwnedRegion { strand: true, past, second, ..OwnedRegion::plain(classes, vec![false; n]) };
                    }
                    if *opening == 2 {
                        open[..p.len()].fill(true);
                    } else if *opening == 1 {
                        let from = (bit(r.len()) % r.len() as u64) as usize;
                        open[p.len() + from..].fill(true);
                    } else {
                        for j in 0..r.len() {
                            open[p.len() + j] = bit(j) & 1 == 1;
                        }
                    }
                    if !open.iter().any(|&o| o) {
                        open[p.len() + (bit(r.len()) % r.len() as u64) as usize] = true;
                    }
                    OwnedRegion::plain(classes, open)
                })
                .collect();
            let views: Vec<_> = regions.iter().map(view_of).collect();
            let receipt = learner.section_realized(&views, realization).map_err(|e| e.to_string())?;
            sites += receipt.sites;
            code += receipt.code_before as i128;
            section += 1;
        }
        // The pass's code in millionths of a nat a place (ln 2 on 2^(−30), the code on 2^(−20) bits).
        let nats = (code * holonics_engine::field::ln2_face() * 1_000_000) >> 50;
        println!("TRIAL_PASS pass={sweep} sections={section} sites={sites} micronats_a_place={} ms={}", nats / sites.max(1) as i128, started.elapsed().as_millis());
        if every > 0 && (sweep + 1) % every == 0 {
            read_table(&learner, realization, sweep + 1)?;
        }
        if save > 0 && (sweep + 1) % save == 0 && sweep + 1 < sweeps {
            write_new(Path::new(&format!("{}.p{}", out.display(), sweep + 1)), learner.to_text().as_bytes())?;
        }
    }
    write_new(out, learner.to_text().as_bytes())?;
    println!("TRIAL_DONE sections={section} ms={}", started.elapsed().as_millis());
    Ok(())
}

/// [measurement] **A keyed draw for a ruler's openings**: the FNV-1a fold of
/// a key's bytes, finished by a 64-bit mixer (the SplitMix64 finalizer). Why the finish: the openings of the first trials took bit 17 of
/// the bare fold, and a fold whose last multiplication takes adjacent ASCII digits gives adjacent places nearly the same bit, so 97.8% of
/// the regions opened one place or the whole run where a half was meant (19,024 whole, 19,347 one place and 859 between, of 39,230; the
/// runs of `receipts/2026-11-17_founding` and `2026-11-17_tempering` were made with that draw and are read as such).
fn keyed_bit(key: &str) -> u64 {
    let mut x = key.bytes().fold(0xcbf29ce484222325u64, |h, b| (h ^ u64::from(b)).wrapping_mul(0x100000001b3));
    x = (x ^ (x >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
    x = (x ^ (x >> 27)).wrapping_mul(0x94d049bb133111eb);
    x ^ (x >> 31)
}

/// The key stream's word at `counter` from `seed` (the splitmix finalizer), the writer's and her acts' draws.
pub(crate) fn key_mix(seed: u64, counter: u64) -> u64 {
    let mut z = seed.wrapping_add(counter.wrapping_mul(0x9E37_79B9_7F4A_7C15));
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

/// [definition] **A keyed draw from a face at its own temperature**:
/// a uniform under the letters' mass (`letters`, the void left out unless `stop`) from two draws of the key stream `mix` at the row `k` and
/// the step, and the class whose cumulative mass passes it. The writer's draw (`write_next`) and her acts' (`store::write_strand`).
pub(crate) fn keyed_draw(f: &holonics_engine::field::TowerFace, void: usize, stop: bool, letters: u128, mix: &dyn Fn(u64) -> u64, k: usize, step: usize) -> Option<usize> {
    // A keyed uniform under the letters' mass: two draws make its 128 bits.
    let u = ((u128::from(mix(((k as u64) << 24) ^ step as u64)) << 64) | u128::from(mix(((k as u64) << 24) ^ step as u64 ^ (1 << 60)))) % letters;
    let mut acc = 0u128;
    (0..f.masses.len()).filter(|&c| stop || c != void).find(|&c| {
        acc += f.masses[c];
        acc > u
    })
}

/// [measurement] `write-next UNITS UNITS_SHA KEYS KEYS_SHA CODEC CODEC_SHA FORMS FORMS_SHA RUN
/// OUT STATE STATE_SHA [WINDOW]`: **a write of one place a read, each place the last of its region**: after each prompt `RUN` places are
/// written one at a time, the place written being the single open site of a region that ends there (the prompt and what was written
/// before it known, nothing to its right), drawn from its face over the letters by a keyed uniform (the key file's last eight bytes, the
/// row and the place). With `WINDOW`, the region keeps the last `WINDOW` known places. It writes `OUT/forms.written` in `write-forms`'
/// form. Why: a field compared only on the next place of a region that ends there (the trial's rows of a one-place run) is read by the
/// law's writer in a state it was never compared on, a place with a run of open places to its right, and its first panel came out as
/// marks (the record of the night's run); this writer meets the compared state place for place. A ruler's writer on a study's states:
/// the release's law is unchanged. A state whose pass reads its frontier as known streams
/// ([`holonics_engine::field::StorePass::before`]) is written so: each region's known places hear only what stands before them.
pub fn write_next(args: &[String], realization: &mut dyn holonics_engine::realization::Realization) -> Result<()> {
    // [measurement] With the last word `stop`, the writer draws the void like any symbol and a
    // row's write ends where the void is drawn: where she would stop if she were let.
    let stop = args.last().map(String::as_str) == Some("stop");
    let args = if stop { &args[..args.len() - 1] } else { args };
    // [definition] With the last word `grip`, she gets a grip on the material before
    // she writes: sections of the panel's prompts alone (every place of each compared, the news of each deposited at the line's own
    // rate) until the prompts' own code stops falling, then the write from the state that stands.
    let grip = args.last().map(String::as_str) == Some("grip");
    let args = if grip { &args[..args.len() - 1] } else { args };
    // With the last word `departs`, a row's write ends at its first
    // place that departs from its reference, or once it has written the reference whole: what a scored panel reads (the rows written whole
    // and each row's first departure) is unchanged, and the places after a departure are not computed. A row that has ended leaves the
    // batch. Before (December 3, R1's arm, e5wl): the rules panel 792 s of a step's 1,480.
    let departs = args.last().map(String::as_str) == Some("departs");
    let args = if departs { &args[..args.len() - 1] } else { args };
    if args.len() != 13 && args.len() != 14 {
        return Err("write-next UNITS UNITS_SHA KEYS KEYS_SHA CODEC CODEC_SHA FORMS FORMS_SHA RUN OUT STATE STATE_SHA [WINDOW] [stop] [grip] [departs]".into());
    }
    let started = std::time::Instant::now();
    refuse_variables("write-next")?;
    let units = units_of(&args[1], &args[2])?;
    let keys = pinned_read(&args[3], &args[4], READ_BUDGET as usize)?;
    let seed = u64::from_be_bytes(keys.get(keys.len().saturating_sub(8)..).filter(|w| w.len() == 8).ok_or("a key file of fewer than eight bytes")?.try_into()?);
    let codec = Codec::from_text(&String::from_utf8(pinned_read(&args[5], &args[6], READ_BUDGET as usize)?)?, units)?;
    let table = String::from_utf8(pinned_read(&args[7], &args[8], READ_BUDGET as usize)?)?;
    let run = positive(&args[9])?;
    let out = Path::new(&args[10]);
    let mut learner = Learner::from_text(std::str::from_utf8(&pinned_read(&args[11], &args[12], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
    let window = match args.get(13) {
        Some(w) => Some(positive(w)?),
        None => None,
    };
    if learner.field.declaration.alphabet != codec.alphabet() {
        return Err("a state whose alphabet is not its codec's".into());
    }
    // A row's prompt and reference may be `hex:` and their octets, two hex digits each, for a passage of any
    // octets (the wave's held documents); such a row's prompt, write and reference are written back as `hex:` too.
    let unhex = |h: &str| -> std::result::Result<Vec<u8>, String> {
        if h.len() % 2 != 0 {
            return Err("a hex row of an odd count of digits".into());
        }
        (0..h.len()).step_by(2).map(|k| u8::from_str_radix(&h[k..k + 2], 16).map_err(|e| e.to_string())).collect()
    };
    let unescape = |t: &str| -> std::result::Result<String, String> { Ok(t.replace("\\n", "\n")) };
    let escape = |b: &[u8]| String::from_utf8_lossy(b).replace('\n', "\\n").replace('\t', "\\t");
    let hexed = |b: &[u8]| format!("hex:{}", b.iter().map(|o| format!("{o:02x}")).collect::<String>());
    let mut rows: Vec<(String, Vec<u8>, Vec<usize>, Vec<u8>)> = Vec::new();
    let mut hex_rows: Vec<bool> = Vec::new();
    // each row's known acts before her own, where the panel is lined (`tools/lined_panel.py`)
    let mut known_acts: Vec<Vec<(usize, usize, usize)>> = Vec::new();
    for line in table.lines() {
        let w: Vec<&str> = line.split('\t').collect();
        let (label, prompt, reference, lined) = match w[..] {
            [label, prompt, reference] => (label, prompt, reference, None),
            [label, prompt, reference, lined] => (label, prompt, reference, Some(lined)),
            _ => return Err("a forms row that is not three fields (and its lined acts)".into()),
        };
        let hex = prompt.starts_with("hex:");
        hex_rows.push(hex);
        let field = |t: &str| -> std::result::Result<Vec<u8>, String> { if hex { unhex(t.strip_prefix("hex:").unwrap_or(t)) } else { unescape(t).map(String::into_bytes) } };
        let bytes = field(prompt)?;
        let classes = codec.encode(&bytes)?;
        if classes.is_empty() {
            return Err("a forms row with an empty prompt".into());
        }
        // her own act's question: the prompt's first place, or where a lined row's own record begins
        let acts = lined_acts(&codec, &bytes, lined, classes.len(), classes.len() + 1)?;
        known_acts.push(acts);
        rows.push((label.to_string(), bytes, classes, field(reference)?));
    }
    std::fs::create_dir(out)?;
    if grip {
        let (past, second) = learner.pass.as_ref().map_or((true, false), |p| (p.past, p.second));
        let prompts: Vec<OwnedRegion> = rows.iter().map(|(_, _, classes, _)| OwnedRegion { strand: true, past, second, ..OwnedRegion::plain(classes.clone(), vec![false; classes.len()]) }).collect();
        let views: Vec<_> = prompts.iter().map(view_of).collect();
        let mut last: Option<i64> = None;
        let mut sections = 0usize;
        // a guard, never the law: a grip that has not settled in as many sections as the panel has rows stops there
        while sections < rows.len().max(1) {
            let receipt = learner.section_realized(&views, realization).map_err(|e| e.to_string())?;
            sections += 1;
            println!("GRIP section={sections} code_before={} deposited={}", receipt.code_before, receipt.deposited);
            if last.is_some_and(|l| receipt.code_before >= l) {
                break;
            }
            last = Some(receipt.code_before);
        }
        // the gripped state beside the write, for a reading of what the grip moved
        write_new(&out.join("STATE.grip"), learner.to_text().as_bytes())?;
        println!("GRIP_DONE sections={sections} ms={}", started.elapsed().as_millis());
    }
    let learner = learner;
    let void = codec.void();
    let mix = |counter: u64| -> u64 { key_mix(seed, counter) };
    let known = learner.pass.as_ref().is_some_and(|p| p.before);
    // A state whose pass reads its frontier by two streams ([`holonics_engine::field::StorePass::strand`]) is
    // written by them: the region is the known places and one more site holding the void (heard by no one: a known site hears only what
    // stands before it), and the face read is the open place's at that last place, which hears every known place.
    let strand = learner.pass.as_ref().is_some_and(|p| p.strand);
    let past = learner.pass.as_ref().is_some_and(|p| p.past);
    let second = learner.pass.as_ref().is_some_and(|p| p.second);
    let mut written: Vec<Vec<usize>> = vec![Vec::new(); rows.len()];
    let mut voids: Vec<Vec<u64>> = vec![Vec::new(); rows.len()];
    let mut stopped: Vec<Option<usize>> = vec![None; rows.len()];
    let mut spreads: Vec<Vec<i128>> = vec![Vec::new(); rows.len()];
    // each row's reference as classes, where the write ends at its departure
    let refs: Vec<Vec<usize>> = if departs { rows.iter().map(|r| codec.encode(&r.3)).collect::<std::result::Result<_, _>>()? } else { Vec::new() };
    for step in 0..run {
        let active: Vec<usize> = (0..rows.len()).filter(|&k| stopped[k].is_none()).collect();
        if active.is_empty() {
            break;
        }
        let regions: Vec<OwnedRegion> = active
            .iter()
            .map(|&row_at| (row_at, &rows[row_at], &written[row_at]))
            .map(|(row_at, row, w)| {
                let mut classes: Vec<usize> = row.2.iter().chain(w.iter()).copied().collect();
                // her act begins at her first written place (where a window drops it, the act is out of view)
                let mut act = Some(row.2.len());
                if let Some(n) = window {
                    let from = classes.len().saturating_sub(n);
                    classes.drain(..from);
                    act = act.and_then(|a| a.checked_sub(from));
                }
                classes.push(void);
                let mut open = vec![false; classes.len()];
                *open.last_mut().expect("a region of one place or more") = true;
                if strand {
                    let n = classes.len();
                    // a lined row's known record stands as an act before her own, her own from its question (none in a window)
                    let lined = known_acts.get(row_at).filter(|a| a.len() > 1 && window.is_none());
                    let acts: Vec<(usize, usize, usize)> = match (lined, act) {
                        (Some(a), Some(at)) => vec![a[0], (a[1].0, at, n)],
                        (_, act) => act.map(|a| (0, a, n)).into_iter().collect(),
                    };
                    return OwnedRegion { strand: true, past, second, acts, ..OwnedRegion::plain(classes, vec![false; n]) };
                }
                OwnedRegion { before: known, past: known && past, second: known && second, ..OwnedRegion::plain(classes, open) }
            })
            .collect();
        let views: Vec<_> = regions.iter().map(view_of).collect();
        let faces = realization.read_faces(&learner.field, &views).map_err(|e| e.to_string())?;
        for (face, &k) in faces.iter().zip(&active) {
            let w = &mut written[k];
            let f = face.last().and_then(|f| f.as_ref()).ok_or("a written place that carries no face")?;
            let letters = if stop { f.total } else { f.total - f.masses[void] };
            if letters == 0 {
                return Err("a face with no mass on a letter".into());
            }
            // [measurement] The face's share on
            // the void at each written place, in millionths, beside the draw (`OUT/void.tsv`); the draw itself is unchanged.
            voids[k].push(u64::try_from(f.masses[void].saturating_mul(1_000_000) / f.total.max(1)).unwrap_or(u64::MAX));
            // [measurement] The face's spread at the place, its entropy
            // `Σ p·code(p)` on `2^(−20)` bits (each class's code by the face's own law, its mass on `2^(−40)` of the total), beside the draw.
            let spread: i128 = (0..f.masses.len()).filter(|&c| f.masses[c] > 0).map(|c| (i128::try_from((f.masses[c] << 20) / f.total.max(1)).unwrap_or(0) * i128::from(f.code(c))) >> 20).sum();
            spreads[k].push(spread);
            let class = keyed_draw(f, void, stop, letters, &mix, k, step).ok_or("a draw past the letters' mass")?;
            if class == void {
                stopped[k] = Some(step);
                continue;
            }
            w.push(class);
            // the write has departed from its reference, or has written it whole
            if departs && (refs[k].get(w.len() - 1) != Some(&class) || w.len() >= refs[k].len()) {
                stopped[k] = Some(step + 1);
            }
        }
    }
    let mut text = String::new();
    for (((label, prompt, _, reference), w), &hex) in rows.iter().zip(&written).zip(&hex_rows) {
        let out_of = |b: &[u8]| if hex { hexed(b) } else { escape(b) };
        text.push_str(&format!("{label}\t{}\t{}\t{}\n", out_of(prompt), out_of(&codec.decode(w)), out_of(reference)));
    }
    write_new(&out.join("forms.written"), text.as_bytes())?;
    let mut void_text = String::from("label\tplace\twritten\tvoid_ppm\tspread_millibits\n");
    for (((label, ..), (w, v)), e) in rows.iter().zip(written.iter().zip(&voids)).zip(&spreads) {
        for (t, ((&c, &share), &h)) in w.iter().zip(v).zip(e).enumerate() {
            void_text.push_str(&format!("{label}\t{t}\t{}\t{share}\t{}\n", escape(&codec.decode(&[c])), (h * 1000) >> 20));
        }
    }
    write_new(&out.join("void.tsv"), void_text.as_bytes())?;
    if stop {
        let stops: String = rows.iter().zip(&stopped).map(|((label, ..), s)| format!("{label}\t{}\n", s.map_or("-".to_string(), |t| t.to_string()))).collect();
        write_new(&out.join("stops.tsv"), stops.as_bytes())?;
    }
    println!("NEXT_WRITE_DONE rows={} run={run} window={} ms={}", rows.len(), window.map_or("-".to_string(), |n| n.to_string()), started.elapsed().as_millis());
    Ok(())
}

/// A row's text as its octets: escaped (`\\n` a line's end), or `hex:` and its octets two hex digits each, for a
/// passage of any octets (the wave's held documents), as `read-reach` reads its rows.
fn row_octets(t: &str) -> std::result::Result<Vec<u8>, String> {
    match t.strip_prefix("hex:") {
        Some(h) if h.len() % 2 == 0 => (0..h.len()).step_by(2).map(|k| u8::from_str_radix(&h[k..k + 2], 16).map_err(|e| e.to_string())).collect(),
        Some(_) => Err("a hex row of an odd count of digits".into()),
        None => Ok(t.replace("\\n", "\n").into_bytes()),
    }
}

/// [measurement] `read-strand-states UNITS UNITS_SHA KEYS KEYS_SHA CODEC CODEC_SHA
/// ROWS ROWS_SHA STATE STATE_SHA OUT [past]`: **what a strand's sites hold, written out for a ruler**. Each row of `ROWS` (`read-far`'s
/// table: `label<TAB>known text<TAB>next symbol`) is read whole as a passage by two streams, every place known
/// ([`holonics_engine::field::Constitution::strand_reads`]), with the word `past` its odd contacts facing the past. `OUT/rows.tsv` takes a
/// line a place (`row`, `group`, `place`, `class`); `OUT/known.i32` each known site's read after the last tick and `OUT/open_K.i32`
/// each open place's read after tick `K` (little-endian, `D` words a place, in the lines' order); `OUT/gates_K.i64` each known site's
/// gate on every carry circle at tick `K` (`2C` words a place, real parts then imaginary, on `2^(−30)`;
/// [`holonics_engine::field::Constitution::strand_gates`]); `OUT/dims.tsv` names `D`, the ticks and the carry circles. On the host's
/// threads; the state is read, never written. The directory is private: its rows are the passage's places. [the lead, November 19, the
/// frontier record §23] With the word `carries` (after `past` where both are given) it writes, in place of the gates and the open places'
/// reads (at 512 circles they are 4 KB a place a tick), `OUT/carries.i32`: each known site's carried product before it at the last tick
/// on every sixteenth circle (`k = 0, 16, 32, …`), real parts then imaginary, on `2^(−16)`
/// ([`holonics_engine::field::Constitution::strand_carries`]), `OUT/open_last.i32` each open place's read after the last tick (`D` words
/// a place, the operand its face is linear in), and `dims.tsv` names the circles written and `D`. With the
/// word `rows` (after `past` where both are given) it writes, in place of the known reads and the gates, `OUT/shares.tsv`: each open
/// place's row at every tick and head (`row`, `tick`, `head`, `place`, the source's place, its share in millionths, the sources under a
/// thousandth left out; [`holonics_engine::field::Constitution::strand_open_rows`]), beside `OUT/open_K.i32`.
pub fn read_strand_states(args: &[String]) -> Result<()> {
    let words: Vec<&str> = args.iter().skip(12).map(String::as_str).collect();
    let (past, carries, open_rows) = (words.contains(&"past"), words.contains(&"carries"), words.contains(&"rows"));
    if args.len() < 12
        || words.len() != usize::from(past) + usize::from(carries) + usize::from(open_rows)
        || (past && carries && words != ["past", "carries"])
        || (open_rows && carries)
        || (past && open_rows && words != ["past", "rows"])
    {
        return Err("read-strand-states UNITS UNITS_SHA KEYS KEYS_SHA CODEC CODEC_SHA ROWS ROWS_SHA STATE STATE_SHA OUT [past] [carries | rows]".into());
    }
    let started = std::time::Instant::now();
    refuse_variables("read-strand-states")?;
    let units = units_of(&args[1], &args[2])?;
    let _keys = pinned_read(&args[3], &args[4], READ_BUDGET as usize)?;
    let codec = Codec::from_text(&String::from_utf8(pinned_read(&args[5], &args[6], READ_BUDGET as usize)?)?, units)?;
    let table = String::from_utf8(pinned_read(&args[7], &args[8], READ_BUDGET as usize)?)?;
    let learner = Learner::from_text(std::str::from_utf8(&pinned_read(&args[9], &args[10], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
    if learner.field.declaration.alphabet != codec.alphabet() {
        return Err("a state whose alphabet is not its codec's".into());
    }
    let out = Path::new(&args[11]);
    if out.exists() {
        return Err(format!("{} exists", out.display()).into());
    }
    let mut rows: Vec<(String, Vec<usize>)> = Vec::new();
    for line in table.lines() {
        let w: Vec<&str> = line.split('\t').collect();
        let [label, known, next] = w[..] else { return Err("a row that is not its label, its known text and its next symbol".into()) };
        let mut classes = codec.encode(&row_octets(known)?)?;
        classes.extend(codec.encode(&row_octets(next)?)?.into_iter().take(1));
        if classes.len() < 2 {
            return Err("a row of fewer than two places".into());
        }
        rows.push((label.splitn(3, ':').take(2).collect::<Vec<_>>().join(":"), classes));
    }
    let field = &learner.field;
    if carries {
        let circles = field.declaration.carry;
        let every: Vec<usize> = (0..circles).step_by(16).collect();
        let products: Vec<Vec<i64>> = rows.par_iter().map(|(_, classes)| field.strand_carries(classes, past).map_err(|e| e.to_string())).collect::<std::result::Result<_, _>>()?;
        let opens: Vec<Vec<i32>> = rows.par_iter().map(|(_, classes)| field.strand_reads(classes, past).map(|(_, o)| o.last().cloned().unwrap_or_default()).map_err(|e| e.to_string())).collect::<std::result::Result<_, _>>()?;
        let open_bytes: Vec<u8> = opens.iter().flat_map(|o| o.iter().flat_map(|v| v.to_le_bytes())).collect();
        std::fs::create_dir_all(out)?;
        let mut lines = String::new();
        let mut bytes: Vec<u8> = Vec::new();
        for (r, ((group, classes), q)) in rows.iter().zip(&products).enumerate() {
            for (t, class) in classes.iter().enumerate() {
                lines.push_str(&format!("{r}\t{group}\t{t}\t{class}\n"));
                for part in 0..2 {
                    for &k in &every {
                        let v = i32::try_from(q[t * 2 * circles + part * circles + k]).map_err(|_| "a carried product past 32 bits")?;
                        bytes.extend(v.to_le_bytes());
                    }
                }
            }
        }
        write_new(&out.join("rows.tsv"), lines.as_bytes())?;
        write_new(&out.join("carries.i32"), &bytes)?;
        write_new(&out.join("open_last.i32"), &open_bytes)?;
        write_new(&out.join("dims.tsv"), format!("circles\t{circles}\nwritten\t{}\nevery\t16\nread\t{}\n", every.len(), field.declaration.width).as_bytes())?;
        println!("STRAND_CARRIES rows={} places={} circles_written={} past={past} ms={}", rows.len(), rows.iter().map(|(_, c)| c.len()).sum::<usize>(), every.len(), started.elapsed().as_millis());
        return Ok(());
    }
    if open_rows {
        // Each open place's row at every tick and head, each source's place and its share in millionths, the
        // sources under a thousandth of the row left out, beside each open place's read after every tick.
        let reads: Vec<(Vec<i32>, Vec<Vec<i32>>)> = rows.par_iter().map(|(_, classes)| field.strand_reads(classes, past).map_err(|e| e.to_string())).collect::<std::result::Result<_, _>>()?;
        let opened: Vec<Vec<Vec<Vec<Vec<(u32, u64)>>>>> = rows.par_iter().map(|(_, classes)| field.strand_open_rows(classes, past).map_err(|e| e.to_string())).collect::<std::result::Result<_, _>>()?;
        std::fs::create_dir_all(out)?;
        let ticks = field.declaration.ticks;
        let (mut lines, mut shares) = (String::new(), String::new());
        let mut open: Vec<Vec<u8>> = vec![Vec::new(); ticks];
        for (r, (((group, classes), (_, o)), by_tick)) in rows.iter().zip(&reads).zip(&opened).enumerate() {
            for (t, class) in classes.iter().enumerate() {
                lines.push_str(&format!("{r}\t{group}\t{t}\t{class}\n"));
            }
            for (tick, slot) in open.iter_mut().enumerate() {
                slot.extend(o[tick].iter().flat_map(|v| v.to_le_bytes()));
            }
            for (tick, by_head) in by_tick.iter().enumerate() {
                for (h, by_place) in by_head.iter().enumerate() {
                    for (p, row) in by_place.iter().enumerate() {
                        for &(j, share) in row {
                            let milli = (u128::from(share) * 1_000_000) >> holonics_engine::field::SHARE_BITS;
                            if milli >= 1_000 {
                                shares.push_str(&format!("{r}\t{tick}\t{h}\t{p}\t{j}\t{milli}\n"));
                            }
                        }
                    }
                }
            }
        }
        write_new(&out.join("rows.tsv"), lines.as_bytes())?;
        write_new(&out.join("shares.tsv"), shares.as_bytes())?;
        for (tick, bytes) in open.iter().enumerate() {
            write_new(&out.join(format!("open_{tick}.i32")), bytes)?;
        }
        write_new(&out.join("dims.tsv"), format!("read\t{}\nticks\t{ticks}\nheads\t{}\nstill\t{}\nframes\t{}\n", field.declaration.width, field.declaration.heads, field.declaration.still, field.declaration.frames).as_bytes())?;
        println!("STRAND_ROWS rows={} places={} past={past} ms={}", rows.len(), rows.iter().map(|(_, c)| c.len()).sum::<usize>(), started.elapsed().as_millis());
        return Ok(());
    }
    let reads: Vec<(Vec<i32>, Vec<Vec<i32>>)> = rows.par_iter().map(|(_, classes)| field.strand_reads(classes, past).map_err(|e| e.to_string())).collect::<std::result::Result<_, _>>()?;
    let gates: Vec<Vec<Vec<i64>>> = rows.par_iter().map(|(_, classes)| field.strand_gates(classes, past).map_err(|e| e.to_string())).collect::<std::result::Result<_, _>>()?;
    let pumps: Vec<Vec<Vec<i64>>> = rows.par_iter().map(|(_, classes)| field.strand_pumps(classes, past).map_err(|e| e.to_string())).collect::<std::result::Result<_, _>>()?;
    std::fs::create_dir_all(out)?;
    let ticks = field.declaration.ticks;
    let mut lines = String::new();
    let mut known: Vec<u8> = Vec::new();
    let mut open: Vec<Vec<u8>> = vec![Vec::new(); ticks];
    for (r, ((group, classes), (k, o))) in rows.iter().zip(&reads).enumerate() {
        for (t, class) in classes.iter().enumerate() {
            lines.push_str(&format!("{r}\t{group}\t{t}\t{class}\n"));
        }
        known.extend(k.iter().flat_map(|v| v.to_le_bytes()));
        for (tick, slot) in open.iter_mut().enumerate() {
            slot.extend(o[tick].iter().flat_map(|v| v.to_le_bytes()));
        }
    }
    write_new(&out.join("rows.tsv"), lines.as_bytes())?;
    write_new(&out.join("known.i32"), &known)?;
    for (tick, bytes) in open.iter().enumerate() {
        write_new(&out.join(format!("open_{tick}.i32")), bytes)?;
    }
    for tick in 0..ticks {
        let bytes: Vec<u8> = gates.iter().flat_map(|g| g[tick].iter().flat_map(|v| v.to_le_bytes())).collect();
        write_new(&out.join(format!("gates_{tick}.i64")), &bytes)?;
        let bytes: Vec<u8> = pumps.iter().flat_map(|g| g[tick].iter().flat_map(|v| v.to_le_bytes())).collect();
        if !bytes.is_empty() {
            write_new(&out.join(format!("pumps_{tick}.i64")), &bytes)?;
        }
    }
    write_new(&out.join("dims.tsv"), format!("read\t{}\nticks\t{ticks}\ncircles\t{}\n", field.declaration.width, field.declaration.carry).as_bytes())?;
    println!("STRAND_STATES rows={} places={} past={past} ms={}", rows.len(), rows.iter().map(|(_, c)| c.len()).sum::<usize>(), started.elapsed().as_millis());
    Ok(())
}

/// [measurement] `read-section-covectors UNITS UNITS_SHA STORE STORE_SHA ROLE KEYS KEYS_SHA
/// CODEC CODEC_SHA SECTIONS STATE STATE_SHA`: **how long a block's covector stays coherent**. The store's `ROLE` is cut from the state's own pass
/// as [`read_tension_store`] cuts it (no world's acts, no terrain's records), `SECTIONS` sections, and each section's material covector is read
/// on the host at the state (`Constitution::read_and_return`, the deposit's operand, every section at the same state). One `SECTION_COSINE` line a
/// pair of successive sections: the cosine of the whole covector, and by family the cosine and its entries. A ruler: nothing is deposited.
pub fn read_section_covectors(args: &[String]) -> Result<()> {
    if args.len() != 13 {
        return Err("read-section-covectors UNITS UNITS_SHA STORE STORE_SHA ROLE KEYS KEYS_SHA CODEC CODEC_SHA SECTIONS STATE STATE_SHA".into());
    }
    let started = std::time::Instant::now();
    refuse_variables("read-section-covectors")?;
    let units = units_of(&args[1], &args[2])?;
    let store = Path::new(&args[3]);
    let counts = store_counts(std::str::from_utf8(&pinned_read(&store.join("STORE.tsv").to_string_lossy(), &args[4], READ_BUDGET as usize)?)?)?;
    let role = args[5].as_str();
    let keys = pinned_read(&args[6], &args[7], READ_BUDGET as usize)?;
    let seed = u64::from_be_bytes(keys.get(keys.len().saturating_sub(8)..).filter(|w| w.len() == 8).ok_or("a key file of fewer than eight bytes")?.try_into()?);
    let codec = Codec::from_text(&String::from_utf8(pinned_read(&args[8], &args[9], READ_BUDGET as usize)?)?, units)?;
    let sections = positive(&args[10])?;
    let learner = Learner::from_text(std::str::from_utf8(&pinned_read(&args[11], &args[12], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
    let pass = learner.pass.clone().ok_or("a state with no pass line")?;
    let names = role_names(&counts, role);
    let mut slices = Vec::with_capacity(names.len());
    for &name in &names {
        slices.push(open_slice(store, role, name, &counts)?);
    }
    let families = learner.field.families_all();
    let mut cut = Cut { seed, slices, pass };
    let mut last: Option<Vec<i128>> = None;
    for done in 0..sections {
        let mut regions: Vec<OwnedRegion> = Vec::new();
        let (mut in_pairs, mut in_sites) = (0u64, 0u64);
        while let Some(drawn) = cut.next() {
            let n = drawn.sites();
            if in_sites > 0 && (in_pairs + n * n > cut.pass.pairs || in_sites + n > cut.pass.sites) {
                break;
            }
            let Stretch { region, .. } = cut.take(drawn, &codec)?;
            (in_pairs, in_sites) = (in_pairs + n * n, in_sites + n);
            regions.push(region);
        }
        if regions.is_empty() {
            break;
        }
        let views: Vec<holonics_engine::field::Region> = regions.iter().map(view_of).collect();
        let (_, g) = learner.field.read_and_return(&views).map_err(|e| e.to_string())?;
        if let Some(prev) = &last {
            // A cosine read at the host's exterior: floats are a ruler's here.
            #[allow(clippy::float_arithmetic, clippy::cast_precision_loss)]
            let cos = |a: &[i128], b: &[i128]| -> String {
                let (mut ab, mut aa, mut bb) = (0f64, 0f64, 0f64);
                for (&x, &y) in a.iter().zip(b) {
                    let (x, y) = (x as f64, y as f64);
                    ab += x * y;
                    aa += x * x;
                    bb += y * y;
                }
                if aa == 0.0 || bb == 0.0 { "-".to_string() } else { format!("{:.4}", ab / (aa * bb).sqrt()) }
            };
            let by: Vec<String> = families.iter().enumerate().filter(|(_, f)| f.1 > 0).map(|(k, &(start, len, _))| format!("{k}:{len}:{}", cos(&prev[start..start + len], &g[start..start + len]))).collect();
            println!("SECTION_COSINE section={done} regions={} sites={in_sites} all={} families={} ms={}", regions.len(), cos(prev, &g), by.join(","), started.elapsed().as_millis());
        }
        last = Some(g);
    }
    Ok(())
}

/// [measurement]
/// `read-world-covectors UNITS UNITS_SHA STORE STORE_SHA ROLE KEYS KEYS_SHA CODEC CODEC_SHA SECTIONS STATE STATE_SHA`: **which stream moves
/// which stream's cost at a state, by its push and by its scatter.** `SECTIONS` sections (a multiple of [`WORLD_GROUPS`]) are drawn from the
/// state's own pass as `train-store` draws them (the terrain first, [`crate::store::terrain_section`], then the passage's stretches under
/// the pass's two bounds, joined where the pass joins them; a world's acts are not posed: every region is read as the terrain and the
/// passage wrote it), and each section's regions are read and returned a stream at a time, nothing deposited. A stream's covector is summed
/// by group, a section's group its count modulo [`WORLD_GROUPS`]. The streams ([`WORLD_STREAMS`]):
///
/// - `answers_1`, `answers_2`: the arithmetic world's regions with their answers' places alone compared (each record's places after its
///   ` = ` through its line feed; the rest [`holonics_engine::field::UNCOMPARED`], read and returning nothing), in two halves. A kind's
///   regions go to the halves in turn by that kind's own count, so each half holds every kind alike.
/// - `expressions_1`, `expressions_2`: the same regions with their other places compared, whose operands no reader can know. A place read
///   and not compared changes no other place's reading, so the two parts sum to the stream as the terrain wrote it; the first section's
///   first half is also read whole, and `WORLD_PARTS` prints the power of whole less parts beside the whole's (the split's planted law).
///   A region not read by two streams compares its answers alone as the terrain wrote it, and stands whole in its answers' half.
/// - `held`: as many regions as the section's arithmetic ones, of records whose expressions no section ever writes
///   ([`crate::world::record_held`]: the terrain panel's kind of record), posed as the terrain poses its own, their answers' places alone
///   compared. It is read and never part of a section's deposit: its covector is what a deposit on the unseen records would ask for.
/// - `sentences`, `passage`: the sentence world's regions and the passage's, as written.
///
/// The metric is the deposit's step. An entry moves by `2^(−rate) m / (⌊√v⌋ + 1)` a section, `m` its first moment of the streams'
/// summed covector on the deposit's grain and `v` its second ([`holonics_engine::deposit::deposit_step`]), so the product
/// `C(X, Y) = Σ_i X_i Y_i 2^(−rate_i) / √(v_i + 1)`, every covector on the deposit's grain
/// ([`holonics_engine::deposit::on_step_grain`]), is what stream `Y`'s push moves stream `X`'s own cost by in a section, in one unit
/// for every family and on `2^(−32)` bits (the pooled divisor of a map under its chain's budget is read as its entries' own). An entry
/// whose moments are both zero opens, at its first section, at that section's own covector and its square
/// ([`holonics_engine::deposit`]), so its `v` is read here as the mean square of the read's own summed covector there; the entries so
/// read are counted a family (`unopened`). Why: on November 30 a state whose bank had been grown at zero moments read three families of
/// zero second moment at the whole weight `2^(−rate)`, and they carried the row (the state `AB200` of that day's receipts).
///
/// Why two orders, and the step the state holds. Near rest a section's covector is `H x + ξ`, `x` the state's place against the rest
/// position and `ξ` the section's draw (covariance `C`, a new draw a section). A frozen state's standing covector is `H x`, so a
/// stream's descent `Σ_k C(X, k)` reads `xᵀ H_X P H x`: at rest the power of the standing spread, `F_X = tr(H_X P H Σ)`, with a drift
/// `D_X` beside it where the stream still travels. The deposit carries its step: the first moment moves toward a section's covector by
/// `a = 2^(−FIRST_RATE)` and the entry steps by the moved moment ([`holonics_engine::deposit::FIRST_RATE`]; the move of
/// `HNN/DepositMove`). At rest that gives, for every stream and whatever entries the streams share, a price of the step held before a
/// section of `−(a / (2 − a)) F_X` and a heat of `(a / (2 − a)) F_X` a section (`HNN/StreamHeat`: `rest_carried`): the held step prices
/// at minus the heat, and a frozen state's push stands `(2 − a) / a = 15` times over the heat its line pays. With both read,
/// `F_X = (2 − a)(descent − fall) / 2` and `D_X = (a · descent + (2 − a) · fall) / 2` (`spread_and_drift`). The scatter reads the spread
/// a second way: to first order in the step `F_X = ½ tr(H_X P C P)` (atlas `deposition.rate-temperature-standing-spread`,
/// `P H Σ + Σ H P = P C P`), and where a stream's scatter is its curvature (`C_X = H_X`, the Fisher case: her shares calibrated at its
/// places, the generated worlds') that is a product of covectors as well: with `q = ⟨X_g − X_g′, k_h − k_h′⟩` over four unlike groups
/// of `n` sections, `E[q²] = 4 n² tr(C_X P C_k P)`. A passage's scatter holds its content's variance beside its curvature and reads
/// over it. The first read of November 30 took rest for the push's cancelling and found that no stream cancels the arithmetic world's
/// covector at five states; the second took the push for the fall and met a state whose section lines fall by a sixth of it.
///
/// One `WORLD_GRAM` line a family of [`holonics_engine::field::Constitution::families_all`]: the products of every group's and stream's
/// sum with every other's, the upper triangle row by row, a sum's index `group · STREAMS + stream`. `tools/world_covectors.py` reads a
/// product of two streams from the pairs of unlike groups alone, so the scatter of a finite count of sections, independent between
/// groups, leaves its mean, and takes each reading's spread from the groups left out one at a time. One `WORLD_STREAMS` line gives each
/// stream's regions, sites and compared places, in the streams' order. One `WORLD_CODE` line a stream and kind gives its compared places
/// and their mean code in bits a place, whole and by group; where its places are answers, its records (an answer through its line feed),
/// `whole`, the mean over records of `2^(−the answer's bits)` (the share of records a draw at the face's own temperature writes whole,
/// each place read with the reference before it), and `first`, the same at the answer's first place: the arithmetic world's answers by
/// kind, seen and held, beside the terrain panel's whole and first counts of sixteen a kind. One `WORLD_DEPTH` line a stream of answers
/// (the arithmetic world's, the held ones, the sentence world's) and a count of records before the answer in its region
/// ([`WORLD_DEPTHS`]): its records, `whole` and `first`, an answer's code by the depth of its chain. The held regions hold the
/// terrain's own count of records, drawn where the terrain draws it ([`holonics_engine::field::PassTerrain::drawn`]), so the read
/// poses a held record as the line poses its own. Why by depth: the terrain panel of November 21 set a held record fourth in its
/// region while the line's regions held two, and wrote 53 of 96 whole where the same writer wrote 89 and 91 with one record before
/// and none; a code over all the places a region poses does not show which places it poses.
///
/// One `WORLD_STEP` line a stream: the fall of its cost in bits a section along the step the state holds
/// (`Σ_i X̄_i 2^(−rate_i) m_i / (⌊√v_i⌋ + 1)`, `m` the state's own first moment), by group. `C(X, k)` reads what a first moment equal
/// to the standing covector would carry; this reads what the state's first moment does carry. `WORLD_POWER` gives the read's own
/// power beside the state's second moment over the opened entries, and the first moment's rate the reader takes `a` from.
///
/// The planted laws: the answers' two halves and the expressions' two halves are each one stream, so each pair's product over the root
/// of its own powers reads one wherever the read reaches a standing covector; the first section's parts sum to its whole; and the held
/// step's fall summed over the deposited streams is the `external` of the state's own section lines. A ruler's floats at the host's
/// exterior; the state is never written.
#[allow(clippy::float_arithmetic, clippy::cast_precision_loss, clippy::cast_possible_truncation)]
pub fn read_world_covectors(args: &[String], realization: &mut dyn holonics_engine::realization::Realization) -> Result<()> {
    use holonics_engine::field::UNCOMPARED;
    if args.len() != 13 {
        return Err("read-world-covectors UNITS UNITS_SHA STORE STORE_SHA ROLE KEYS KEYS_SHA CODEC CODEC_SHA SECTIONS STATE STATE_SHA".into());
    }
    let started = std::time::Instant::now();
    refuse_variables("read-world-covectors")?;
    let units = units_of(&args[1], &args[2])?;
    let store = Path::new(&args[3]);
    let counts = store_counts(std::str::from_utf8(&pinned_read(&store.join("STORE.tsv").to_string_lossy(), &args[4], READ_BUDGET as usize)?)?)?;
    let role = args[5].as_str();
    let keys = pinned_read(&args[6], &args[7], READ_BUDGET as usize)?;
    let seed = u64::from_be_bytes(keys.get(keys.len().saturating_sub(8)..).filter(|w| w.len() == 8).ok_or("a key file of fewer than eight bytes")?.try_into()?);
    let codec = Codec::from_text(&String::from_utf8(pinned_read(&args[8], &args[9], READ_BUDGET as usize)?)?, units)?;
    let sections = positive(&args[10])?;
    if !sections.is_multiple_of(WORLD_GROUPS) {
        return Err(format!("read-world-covectors reads a multiple of {WORLD_GROUPS} sections: a product is of one group's sum with another's").into());
    }
    let learner = Learner::from_text(std::str::from_utf8(&pinned_read(&args[11], &args[12], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
    let pass = learner.pass.clone().ok_or("a state with no pass line")?;
    let terrain = pass.terrain.clone().ok_or("a state whose pass holds no terrain")?;
    if learner.field.declaration.alphabet != codec.alphabet() {
        return Err("a state whose alphabet is not its codec's".into());
    }
    let names = role_names(&counts, role);
    if pass.role != role || pass.slices.iter().map(|s| s.name.as_str()).ne(names.iter().copied()) {
        return Err("a state whose pass is of another role or slices".into());
    }
    let mut slices = Vec::with_capacity(names.len());
    for &name in &names {
        slices.push(open_slice(store, role, name, &counts)?);
    }
    let field = &learner.field;
    let (families, len) = (field.families_all(), field.material_len());
    let arithmetic = crate::world::KINDS.len();
    const STREAMS: usize = WORLD_STREAMS.len();
    // a stream's index in `WORLD_STREAMS` (the answers' and the expressions' first halves; a second half stands one after its first)
    const ANSWERS: usize = 0;
    const EXPRESSIONS: usize = 2;
    const HELD: usize = 4;
    const SENTENCES: usize = 5;
    const PASSAGE: usize = 6;
    let sums_count = WORLD_GROUPS * STREAMS;
    let mut grain_of = vec![0u32; len];
    for &(start, flen, grain) in &families {
        grain_of[start..start + flen].fill(grain);
    }
    // Each group's and stream's covector on the deposit's grain, unweighed (an entry's weight waits on the read's own power where its
    // moments are unopened); the section's deposited streams summed, and that sum's square summed over the sections.
    let mut sums: Vec<Vec<f32>> = vec![vec![0f32; len]; sums_count];
    let (mut section, mut power) = (vec![0f64; len], vec![0f64; len]);
    // each stream's regions, sites and compared places
    let mut met = [[0u64; 3]; STREAMS];
    // The codes' slots: the seen answers by kind, the seen expressions, the held answers by kind, the sentence world's, the passage's.
    let (expression_slot, sentence_slot, passage_slot, slots) = (arithmetic, 2 * arithmetic + 1, 2 * arithmetic + 2, 2 * arithmetic + 3);
    let mut codes = vec![vec![WorldCode::default(); slots]; WORLD_GROUPS];
    let (mut massless, mut sentence_answers) = (0u64, false);
    // A record is `expression = answer` and a line feed: the places after ` = ` through the line feed, where a class is a byte.
    let answer_places = |region: &OwnedRegion| -> Option<Vec<bool>> {
        let text = codec.decode(&region.classes);
        if text.len() != region.classes.len() {
            return None;
        }
        let (mut out, mut inside, mut i) = (vec![false; text.len()], false, 0usize);
        while i < text.len() {
            if !inside && text[i..].starts_with(b" = ") {
                (inside, i) = (true, i + 3);
                continue;
            }
            if inside {
                out[i] = true;
                inside = text[i] != b'\n';
            }
            i += 1;
        }
        Some(out)
    };
    // A held region: the terrain's count of records of one kind, none ever written into a section, posed as the terrain poses its own.
    let (strand_past, strand_second) = (pass.past, pass.second);
    let held_region = |kind: usize, at: u64, records: u64| -> Result<(OwnedRegion, usize)> {
        let (mut classes, mut open) = (Vec::new(), Vec::new());
        for r in 0..records {
            let (mut known, mut answered) = crate::world::record_held(kind, seed ^ HELD_STREAM ^ (at + r));
            known.extend_from_slice(b" = ");
            answered.push(b'\n');
            let (k, a) = (codec.encode(&known)?, codec.encode(&answered)?);
            open.extend(std::iter::repeat_n(false, k.len()));
            open.extend(std::iter::repeat_n(true, a.len()));
            classes.extend(k);
            classes.extend(a);
        }
        let counted = open.iter().filter(|&&o| o).count();
        Ok(if terrain.strand {
            let targets: Vec<usize> = classes.iter().zip(&open).enumerate().map(|(i, (&c, &o))| if o && i > 0 { c } else { UNCOMPARED }).collect();
            (OwnedRegion { strand: true, past: strand_past, second: strand_second, targets: Some(targets), ..OwnedRegion::plain(classes, vec![false; open.len()]) }, counted)
        } else {
            (OwnedRegion::plain(classes, open), counted)
        })
    };
    let mut cut = Cut { seed, slices, pass };
    let (mut done, mut turns, mut held_met, mut held_at) = (0usize, vec![0usize; arithmetic], 0u64, 0u64);
    // An answer's code by the count of records before it in its region ([`WORLD_DEPTHS`], the last slot that count or more): the
    // arithmetic world's answers, the held ones and the sentence world's.
    let mut depths = [[WorldCode::default(); WORLD_DEPTHS]; 3];
    // The split's planted law, read once: the first section's first half whole, against its two parts.
    let mut parts_read = false;
    while done < sections {
        let drawn = crate::store::terrain_section(&mut cut.pass, &codec, seed)?;
        let (mut in_pairs, mut in_sites) = (drawn.pairs, drawn.sites);
        // each stream's regions, with their compared places and their codes' slot
        let mut by: [Vec<(OwnedRegion, usize, usize)>; STREAMS] = Default::default();
        let mut whole: Vec<OwnedRegion> = Vec::new();
        for ((region, counted), &kind) in drawn.regions.into_iter().zip(&drawn.kinds) {
            if kind >= arithmetic {
                sentence_answers |= region.targets.is_some();
                by[SENTENCES].push((region, counted, sentence_slot));
                continue;
            }
            let half = turns[kind] % 2;
            turns[kind] += 1;
            if !region.strand || region.targets.is_some() {
                by[ANSWERS + half].push((region, counted, kind));
                continue;
            }
            let answers = answer_places(&region).ok_or("an arithmetic region whose classes are not its text's bytes: its answers' places are not parted")?;
            for (stream, keep, slot) in [(ANSWERS, true, kind), (EXPRESSIONS, false, expression_slot)] {
                let targets: Vec<usize> = region.classes.iter().enumerate().map(|(i, &c)| if i > 0 && answers[i] == keep { c } else { UNCOMPARED }).collect();
                let compared = targets.iter().filter(|&&t| t != UNCOMPARED).count();
                by[stream + half].push((OwnedRegion { targets: Some(targets), ..region.clone() }, compared, slot));
            }
            if !parts_read && half == 0 {
                whole.push(region);
            }
        }
        for _ in 0..by[ANSWERS].len() + by[ANSWERS + 1].len() {
            let kind = usize::try_from(held_met % arithmetic as u64).unwrap_or(0);
            // the held regions' counts are the terrain's own: `records`, or drawn at the region's first record where the terrain draws
            let records = terrain.region_records(seed ^ HELD_STREAM, held_at);
            let (region, counted) = held_region(kind, held_at, records)?;
            by[HELD].push((region, counted, arithmetic + 1 + kind));
            (held_met, held_at) = (held_met + 1, held_at + records);
        }
        let (mut passage, mut slice_of, mut ends_of, mut counted_of) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
        while let Some(d) = cut.next() {
            // A stretch read by two streams is staged as its known stream's sites and as many open places, as `train-store` bounds it.
            let n = if d.frontier && cut.pass.strand { 2 * d.sites() } else { d.sites() };
            if in_sites > 0 && (in_pairs + n * n > cut.pass.pairs || in_sites + n > cut.pass.sites) {
                break;
            }
            let (slice, ends) = (d.slice, d.done);
            let Stretch { region, counted, .. } = cut.take(d, &codec)?;
            (in_pairs, in_sites) = (in_pairs + n * n, in_sites + n);
            passage.push(region);
            slice_of.push(slice);
            ends_of.push(ends);
            counted_of.push(counted);
        }
        // A pass ends with its passage (`train-store`): a section that draws no stretch is not read.
        if passage.is_empty() {
            break;
        }
        by[PASSAGE] = if cut.pass.joined {
            let (joined, _, counted) = crate::store::join_stretches(passage, &slice_of, &ends_of, &counted_of, field.declaration.reach, cut.pass.pairs, cut.pass.joined_whole);
            joined.into_iter().zip(counted).map(|(r, c)| (r, c, passage_slot)).collect()
        } else {
            passage.into_iter().zip(counted_of).map(|(r, c)| (r, c, passage_slot)).collect()
        };
        let group = done % WORLD_GROUPS;
        // the first half's two parts, kept whole words for the planted law
        let mut parts: Vec<i128> = Vec::new();
        for (s, regions) in by.iter().enumerate() {
            if regions.is_empty() {
                continue;
            }
            let views: Vec<holonics_engine::field::Region> = regions.iter().map(|(r, _, _)| view_of(r)).collect();
            let (at_class, g) = realization.read_and_return_at_class(field, &views).map_err(|e| e.to_string())?;
            for (i, (x, &y)) in sums[group * STREAMS + s].iter_mut().zip(&g).enumerate() {
                let on = holonics_engine::deposit::on_step_grain(grain_of[i], y);
                *x += on as f32;
                // the held stream is read and never deposited
                if s != HELD {
                    section[i] += on as f64;
                }
            }
            if !whole.is_empty() && (s == ANSWERS || s == EXPRESSIONS) {
                if parts.is_empty() {
                    parts = g.clone();
                } else {
                    parts.iter_mut().zip(&g).for_each(|(p, &y)| *p += y);
                }
            }
            // An answer is a run of compared places; the expressions' and the passage's places are counted alone.
            let records = s == ANSWERS || s == ANSWERS + 1 || s == HELD || (s == SENTENCES && sentence_answers);
            let depth_of = if s == HELD { 1 } else if s == SENTENCES { 2 } else { 0 };
            for ((region, _, slot), faces) in regions.iter().zip(&at_class) {
                let code = &mut codes[group][*slot];
                // the open run: its bits, its first place's bits, and whether every place of it had a mass
                let mut run: Option<(f64, f64, bool)> = None;
                // the answers this region has closed: the count of records before the open one
                let mut before = 0usize;
                for t in 0..=region.classes.len() {
                    let compared = t < region.classes.len() && faces.get(t).is_some_and(Option::is_some) && region.targets.as_ref().is_none_or(|tg| tg[t] != UNCOMPARED);
                    if !compared {
                        if let Some((bits, first, massed)) = run.take().filter(|_| records) {
                            let deep = &mut depths[depth_of][before.min(WORLD_DEPTHS - 1)];
                            code.records += 1;
                            deep.records += 1;
                            if massed {
                                code.whole += (-bits).exp2();
                                code.first += (-first).exp2();
                                deep.whole += (-bits).exp2();
                                deep.first += (-first).exp2();
                            }
                            before += 1;
                        }
                        continue;
                    }
                    let Some(Some((mass, total))) = faces.get(t).copied() else { continue };
                    if mass == 0 {
                        massless += 1;
                        run = Some(run.map_or((0.0, 0.0, false), |(b, f, _)| (b, f, false)));
                        continue;
                    }
                    let bits = (total as f64 / mass as f64).log2();
                    code.bits += bits;
                    code.places += 1;
                    run = Some(run.map_or((bits, bits, true), |(b, f, m)| (b + bits, f, m)));
                }
            }
            met[s][0] += regions.len() as u64;
            met[s][1] += views.iter().map(|v| v.classes.len() as u64).sum::<u64>();
            met[s][2] += regions.iter().map(|(_, c, _)| *c as u64).sum::<u64>();
        }
        if !whole.is_empty() {
            let views: Vec<holonics_engine::field::Region> = whole.iter().map(view_of).collect();
            let (_, g) = realization.read_and_return_at_class(field, &views).map_err(|e| e.to_string())?;
            let (mut differing, mut whole_power, mut difference_power) = (0usize, 0f64, 0f64);
            for (i, (&w, &p)) in g.iter().zip(&parts).enumerate() {
                let (w, d) = (holonics_engine::deposit::on_step_grain(grain_of[i], w) as f64, holonics_engine::deposit::on_step_grain(grain_of[i], w - p) as f64);
                differing += usize::from(d != 0.0);
                whole_power += w * w;
                difference_power += d * d;
            }
            println!("WORLD_PARTS regions={} entries={len} differing={differing} whole_power={whole_power:.6e} difference_power={difference_power:.6e}", whole.len());
            parts_read = true;
        }
        for (p, x) in power.iter_mut().zip(section.iter_mut()) {
            *p += *x * *x;
            *x = 0.0;
        }
        done += 1;
        println!("WORLD_SECTION n={done} sites={in_sites} arithmetic={} held={} sentences={} passage={} ms={}", by[ANSWERS].len() + by[ANSWERS + 1].len(), by[HELD].len(), by[SENTENCES].len(), by[PASSAGE].len(), started.elapsed().as_millis());
    }
    if done == 0 || !done.is_multiple_of(WORLD_GROUPS) {
        return Err(format!("the pass ended after {done} sections: the groups hold unlike counts").into());
    }
    println!("WORLD_STREAMS sections={done} groups={WORLD_GROUPS} regions:sites:compared {}", WORLD_STREAMS.iter().enumerate().map(|(s, name)| format!("{name}={}:{}:{}", met[s][0], met[s][1], met[s][2])).collect::<Vec<_>>().join(" "));
    let kinds = |from: usize| (0..arithmetic).map(|k| from + k).collect::<Vec<_>>();
    let mut lines: Vec<(&str, String, Vec<usize>)> = vec![
        ("arithmetic", "answers".into(), kinds(0)),
        ("arithmetic", "expressions".into(), vec![expression_slot]),
        ("held", "answers".into(), kinds(arithmetic + 1)),
        ("sentences", if sentence_answers { "answers" } else { "places" }.into(), vec![sentence_slot]),
        ("passage", "places".into(), vec![passage_slot]),
    ];
    for (stream, from) in [("answers", 0), ("held", arithmetic + 1)] {
        for (k, name) in crate::world::KINDS.iter().enumerate() {
            lines.push((stream, (*name).into(), vec![from + k]));
        }
    }
    for (stream, kind, of) in &lines {
        let by: Vec<WorldCode> = (0..WORLD_GROUPS).map(|g| of.iter().fold(WorldCode::default(), |acc, &x| acc.with(&codes[g][x]))).collect();
        let all = by.iter().fold(WorldCode::default(), |acc, c| acc.with(c));
        if all.places == 0 {
            continue;
        }
        let groups = by.iter().map(|b| if b.places == 0 { "-".to_string() } else { format!("{:.5}", b.bits / b.places as f64) }).collect::<Vec<_>>().join(",");
        let answers = if all.records == 0 { String::new() } else { format!(" records={} whole={:.4} first={:.4}", all.records, all.whole / all.records as f64, all.first / all.records as f64) };
        println!("WORLD_CODE stream={stream} kind={kind} places={} bits={:.5}{answers} groups={groups}", all.places, all.bits / all.places as f64);
    }
    if massless > 0 {
        println!("WORLD_CODE massless={massless}");
    }
    for (stream, deep) in ["answers", "held", "sentences"].iter().zip(&depths) {
        for (before, d) in deep.iter().enumerate().filter(|(_, d)| d.records > 0) {
            println!("WORLD_DEPTH stream={stream} before={before} records={} whole={:.4} first={:.4}", d.records, d.whole / d.records as f64, d.first / d.records as f64);
        }
    }
    // Each entry's weight, the deposit's step for a unit first moment, `2^(−rate) / √(v + 1)`: `v` its second moment, or, where its
    // moments are unopened, the mean square of the read's own summed covector there, as its first section would open it.
    let (first, second) = learner.moments();
    let rates = learner.entry_rates();
    let unopened: Vec<bool> = (0..len).map(|i| first.get(i).copied().unwrap_or(0) == 0 && second.get(i).copied().unwrap_or(0) == 0).collect();
    let weights: Vec<f64> = (0..len).map(|i| 0.5f64.powi(rates[i] as i32) / (if unopened[i] { power[i] / done as f64 } else { second.get(i).copied().unwrap_or(0).max(0) as f64 } + 1.0).sqrt()).collect();
    // The step the state holds, on the entry's unit: `2^(−rate) m / (⌊√v⌋ + 1)`, the deposit's own divisor
    // ([`holonics_engine::deposit::deposit_root`]). Its price on a stream's cost is that stream's mean covector along it, on `2^(−32)`
    // bits: summed over the deposited streams it is the section line's `external`, the planted law of the read's scale.
    let held_step: Vec<f64> = (0..len).map(|i| 0.5f64.powi(rates[i] as i32) * first.get(i).copied().unwrap_or(0) as f64 / holonics_engine::deposit::deposit_root(second.get(i).copied().unwrap_or(0)) as f64).collect();
    let per_group = (done / WORLD_GROUPS) as f64;
    for (s, name) in WORLD_STREAMS.iter().enumerate() {
        let falls: Vec<f64> = (0..WORLD_GROUPS).into_par_iter().map(|g| sums[g * STREAMS + s].iter().zip(&held_step).map(|(&x, &step)| f64::from(x) * step).sum::<f64>() / (per_group * 4_294_967_296.0)).collect();
        println!("WORLD_STEP stream={name} fall={:.6e} groups={}", falls.iter().sum::<f64>() / WORLD_GROUPS as f64, falls.iter().map(|f| format!("{f:.6e}")).collect::<Vec<_>>().join(","));
    }
    // The read's own power against the state's second moment over the opened entries: one where a section of the read is a section
    // of the state's training.
    let (read_power, state_power) = (0..len).filter(|&i| !unopened[i]).fold((0f64, 0f64), |(p, v), i| (p + power[i] / done as f64, v + second.get(i).copied().unwrap_or(0).max(0) as f64));
    println!("WORLD_POWER read={read_power:.6e} second={state_power:.6e} unopened={} first_rate={}", unopened.iter().filter(|&&u| u).count(), holonics_engine::deposit::FIRST_RATE);
    let pairs: Vec<(usize, usize)> = (0..sums_count).flat_map(|a| (a..sums_count).map(move |b| (a, b))).collect();
    for (k, &(start, flen, grain)) in families.iter().enumerate() {
        if flen == 0 {
            continue;
        }
        let w = &weights[start..start + flen];
        let gram: Vec<String> = pairs
            .par_iter()
            .map(|&(a, b)| {
                let dot: f64 = sums[a][start..start + flen].iter().zip(&sums[b][start..start + flen]).zip(w).map(|((&x, &y), &w)| f64::from(x) * f64::from(y) * w).sum();
                format!("{dot:.6e}")
            })
            .collect();
        println!("WORLD_GRAM family={k} start={start} entries={flen} grain={grain} unopened={} products={}", unopened[start..start + flen].iter().filter(|&&u| u).count(), gram.join(","));
    }
    println!("WORLD_DONE sections={done} entries={len} ms={}", started.elapsed().as_millis());
    Ok(())
}

/// [measurement] **The streams `read-world-covectors` reads a section in**, in the order of a sum's index:
/// the arithmetic world's answers' places in two halves, its other places in two halves, the held records' answers, the sentence world,
/// the passage.
pub const WORLD_STREAMS: [&str; 7] = ["answers_1", "answers_2", "expressions_1", "expressions_2", "held", "sentences", "passage"];

/// A key apart from the terrain's own draws for the ruler's held stream (the octets of `held`): its records are drawn at
/// `seed ^ HELD_STREAM ^ count`, so no count of the terrain's own stream is spent.
const HELD_STREAM: u64 = 0x6865_6C64;

/// A group's code at one slot of `read-world-covectors`: its compared places and their bits, and, where its places are answers, its
/// records, the sum of `2^(−a record's bits)` and the sum of `2^(−its first place's bits)`. A ruler's floats.
#[derive(Clone, Copy, Default)]
struct WorldCode {
    bits: f64,
    places: u64,
    records: u64,
    whole: f64,
    first: f64,
}

impl WorldCode {
    #[allow(clippy::float_arithmetic)]
    fn with(self, o: &Self) -> Self {
        Self { bits: self.bits + o.bits, places: self.places + o.places, records: self.records + o.records, whole: self.whole + o.whole, first: self.first + o.first }
    }
}

/// [measurement] **The counts of records before an answer `read-world-covectors` reads its code by**:
/// none to six, and seven or more: the counts a terrain whose regions hold under eight records poses, the panel's fourth place among
/// them (`WORLD_DEPTH`).
const WORLD_DEPTHS: usize = 8;

/// [measurement] **The groups `read-world-covectors` sums a stream's covector in**: eight, so a product
/// of two streams is read from 56 ordered pairs of unlike groups and its spread from eight reads that each leave one group out.
pub const WORLD_GROUPS: usize = 8;

/// [measurement] `read-kind-covectors UNITS UNITS_SHA
/// STORE STORE_SHA ROLE KEYS KEYS_SHA CODEC CODEC_SHA SECTIONS A A_SHA B B_SHA TO TO_SHA FROM FROM_SHA FAMILIES PANEL PANEL_SHA LABEL`:
/// **which kinds of place move a block, and toward what**. Draws `SECTIONS` sections of B's pass as `read-world-covectors` draws them (the
/// terrain's regions and the passage's stretches, nothing deposited), parts their regions by kind of place (`product` the arithmetic
/// world's products; `digit`, `capital` and `bracket` moves by the symbols a close, copy or reverse moves; `sumdiff` the sums and the
/// differences; `sentence` and `code` those worlds' regions; `prose` the passage), and returns each kind's covector on state A and on
/// state B (two states of one material, read alone). Over the named fine families (`FAMILIES`, comma-separated names as `read-widths`
/// prints them) a covector `X` steps the entries by `−2^(−rate) X / √(v + 1)` (B's rates and second moment, as `read-world-covectors`
/// weighs an entry). Each kind's step is projected onto `Δ = TO − FROM` (two states' whole words), with its cosine, and onto the panel's
/// own direction: `d_P` the covector of the panel rows whose label begins with `LABEL`, their answers compared, under B, so a step `δ`
/// moves their code by `C(d_P, δ)` to first order (`read-world-covectors`' product: the attribution of the panel's rise to each kind's
/// difference of steps). Printed a section (`KIND_SECTION`) and over every section (`KIND_COVECTOR`), with each kind's covector power
/// under A and B; `entries` is the count of entries read, so a cosine of chance stands near `1/√entries`. A ruler's floats at the host's
/// exterior; no state is written.
#[allow(clippy::float_arithmetic, clippy::cast_precision_loss, clippy::cast_possible_truncation)]
pub fn read_kind_covectors(args: &[String], realization: &mut dyn holonics_engine::realization::Realization) -> Result<()> {
    use holonics_engine::field::UNCOMPARED;
    if args.len() != 23 {
        return Err("read-kind-covectors UNITS UNITS_SHA STORE STORE_SHA ROLE KEYS KEYS_SHA CODEC CODEC_SHA SECTIONS A A_SHA B B_SHA TO TO_SHA FROM FROM_SHA FAMILIES PANEL PANEL_SHA LABEL".into());
    }
    let started = std::time::Instant::now();
    refuse_variables("read-kind-covectors")?;
    let units = units_of(&args[1], &args[2])?;
    let store = Path::new(&args[3]);
    let counts = store_counts(std::str::from_utf8(&pinned_read(&store.join("STORE.tsv").to_string_lossy(), &args[4], READ_BUDGET as usize)?)?)?;
    let role = args[5].as_str();
    let keys = pinned_read(&args[6], &args[7], READ_BUDGET as usize)?;
    let seed = u64::from_be_bytes(keys.get(keys.len().saturating_sub(8)..).filter(|w| w.len() == 8).ok_or("a key file of fewer than eight bytes")?.try_into()?);
    let codec = Codec::from_text(&String::from_utf8(pinned_read(&args[8], &args[9], READ_BUDGET as usize)?)?, units)?;
    let sections = positive(&args[10])?;
    let read_state = |at: usize| -> Result<Learner> { Learner::from_text(std::str::from_utf8(&pinned_read(&args[at], &args[at + 1], STATE_BUDGET)?)?).map_err(|e| e.to_string().into()) };
    let (a, b) = (read_state(11)?, read_state(13)?);
    let len = b.field.material_len();
    // TO and FROM are read for their whole words alone, and a path that is B's is B (on December 2 at 19:09 UTC
    // the four states held 26 GB of the host's 32, half of it in swap, where three were one state)
    let whole_of = |at: usize| -> Result<Vec<i64>> { if args[at] == args[13] { Ok(b.whole_material()) } else { Ok(read_state(at)?.whole_material()) } };
    let (wt, wf) = (whole_of(15)?, whole_of(17)?);
    if a.field.material_len() != len || wt.len() != b.whole_material().len() || wf.len() != wt.len() {
        return Err("states of different material".into());
    }
    let pass = b.pass.clone().ok_or("a state with no pass line")?;
    let terrain = pass.terrain.clone().ok_or("a state whose pass holds no terrain")?;
    let names = role_names(&counts, role);
    if pass.role != role || pass.slices.iter().map(|s| s.name.as_str()).ne(names.iter().copied()) {
        return Err("a state whose pass is of another role or slices".into());
    }
    let mut slices = Vec::with_capacity(names.len());
    for &name in &names {
        slices.push(open_slice(store, role, name, &counts)?);
    }
    // the named fine families' entries
    let wanted: Vec<&str> = args[19].split(',').collect();
    let layout = b.field.layout().clone();
    let mut entries: Vec<usize> = Vec::new();
    for (start, flen, _) in b.field.families_all() {
        if start + flen > b.field.theta.len() {
            continue;
        }
        let name = family_names(&layout).into_iter().filter(|&(o, _)| o == start).map(|(_, n)| n).next_back().unwrap_or("?");
        if wanted.contains(&name) && flen > 0 {
            entries.extend(start..start + flen);
        }
    }
    // [the formal thread's G57] `switch` names the fovea's switch's entries (its slopes and its biases)
    if wanted.contains(&"switch") {
        if let (Some(f), Some(at)) = (b.field.fovea.as_ref(), b.field.fovea_at()) {
            let start = at + f.k.len() + f.prior.len() + f.weigh.len();
            entries.extend(start..start + f.switch.len());
        }
    }
    if entries.is_empty() {
        return Err("no family of that name".into());
    }
    let mut grain_of = vec![0u32; len];
    for &(start, flen, grain) in &b.field.families_all() {
        grain_of[start..start + flen].fill(grain);
    }
    let (_, second) = b.moments();
    let rates = b.entry_rates();
    let weight: Vec<f64> = entries.iter().map(|&i| 0.5f64.powi(rates[i] as i32) / (second.get(i).copied().unwrap_or(0).max(0) as f64 + 1.0).sqrt()).collect();
    let delta: Vec<f64> = entries.iter().map(|&i| (wt[i] - wf[i]) as f64).collect();
    let on_entries = |g: &[i128]| -> Vec<f64> { entries.iter().map(|&i| holonics_engine::deposit::on_step_grain(grain_of[i], g[i]) as f64).collect() };
    // the panel's own direction under B: its rows of the label, each its answer compared
    let unescape = |t: &str| -> std::result::Result<Vec<u8>, String> {
        match t.strip_prefix("hex:") {
            Some(h) if h.len() % 2 == 0 => (0..h.len()).step_by(2).map(|k| u8::from_str_radix(&h[k..k + 2], 16).map_err(|e| e.to_string())).collect(),
            Some(_) => Err("a hex row of an odd count of digits".into()),
            None => Ok(t.replace("\\n", "\n").into_bytes()),
        }
    };
    let panel = String::from_utf8(pinned_read(&args[20], &args[21], READ_BUDGET as usize)?)?;
    let mut panel_regions: Vec<OwnedRegion> = Vec::new();
    for line in panel.lines() {
        let w: Vec<&str> = line.split('\t').collect();
        let (Some(&label), Some(&prompt), Some(&reference)) = (w.first(), w.get(1), w.get(2)) else { return Err("a panel row that is not its label, its prompt and its reference".into()) };
        if !label.starts_with(args[22].as_str()) {
            continue;
        }
        let mut classes = codec.encode(&unescape(prompt)?)?;
        let at = classes.len();
        classes.extend(codec.encode(&unescape(reference)?)?);
        let n = classes.len();
        let targets: Vec<usize> = classes.iter().enumerate().map(|(t, &c)| if t >= at.max(1) { c } else { UNCOMPARED }).collect();
        panel_regions.push(OwnedRegion { strand: true, past: pass.past, second: pass.second, targets: Some(targets), acts: vec![(0, at, n)], ..OwnedRegion::plain(classes, vec![false; n]) });
    }
    if panel_regions.is_empty() {
        return Err("no panel row of that label".into());
    }
    let views: Vec<holonics_engine::field::Region> = panel_regions.iter().map(view_of).collect();
    let (_, gp) = realization.read_and_return_at_class(&b.field, &views).map_err(|e| e.to_string())?;
    let dp = on_entries(&gp);
    drop(views);
    const KINDS: [&str; 8] = ["product", "digit", "capital", "bracket", "sumdiff", "sentence", "code", "prose"];
    let (arith, sentence_kinds) = (crate::world::KINDS.len(), crate::sentences::KINDS.len());
    let code_at = arith + if terrain.sentences { sentence_kinds } else { 0 };
    let mut x = [vec![vec![0f64; entries.len()]; KINDS.len()], vec![vec![0f64; entries.len()]; KINDS.len()]];
    let mut met = [[0u64; 2]; KINDS.len()];
    // the read's products: a step's move along Δ (in Δ's units) and of the panel's code (on the product's 2^(−32) bits)
    let along = |v: &[f64], dir: &[f64]| -> f64 { v.iter().zip(&weight).zip(dir).map(|((&x, &w), &d)| -x * w * d).sum() };
    let norm = |v: &[f64]| -> f64 { v.iter().zip(&weight).map(|(&x, &w)| (x * w).powi(2)).sum::<f64>().sqrt() };
    let power = |v: &[f64]| -> f64 { v.iter().map(|x| x * x).sum::<f64>() };
    let dn = delta.iter().map(|d| d * d).sum::<f64>().sqrt();
    let cosine = |v: &[f64]| -> f64 { if norm(v) > 0.0 { along(v, &delta) / (norm(v) * dn) } else { 0.0 } };
    let mut cut = Cut { seed, slices, pass };
    let mut done = 0usize;
    while done < sections {
        let drawn = crate::store::terrain_section(&mut cut.pass, &codec, seed)?;
        let (mut in_pairs, mut in_sites) = (drawn.pairs, drawn.sites);
        let mut by: [Vec<OwnedRegion>; KINDS.len()] = Default::default();
        let mut section_met = [[0u64; 2]; KINDS.len()];
        for ((region, counted), &kind) in drawn.regions.into_iter().zip(&drawn.kinds) {
            let k = match crate::world::KINDS.get(kind).copied() {
                Some("product") => 0,
                Some("close" | "copy" | "reverse") => {
                    let text = codec.decode(&region.classes);
                    if text.iter().any(u8::is_ascii_uppercase) {
                        2
                    } else if text.iter().any(|c| b"([{".contains(c)) {
                        3
                    } else {
                        1
                    }
                }
                Some(_) => 4,
                None if kind >= code_at => 6,
                None => 5,
            };
            section_met[k][0] += 1;
            section_met[k][1] += counted as u64;
            by[k].push(region);
        }
        let (mut passage, mut slice_of, mut ends_of, mut counted_of) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
        while let Some(d) = cut.next() {
            let n = if d.frontier && cut.pass.strand { 2 * d.sites() } else { d.sites() };
            if in_sites > 0 && (in_pairs + n * n > cut.pass.pairs || in_sites + n > cut.pass.sites) {
                break;
            }
            let (slice, ends) = (d.slice, d.done);
            let Stretch { region, counted, .. } = cut.take(d, &codec)?;
            (in_pairs, in_sites) = (in_pairs + n * n, in_sites + n);
            passage.push(region);
            slice_of.push(slice);
            ends_of.push(ends);
            counted_of.push(counted);
        }
        if passage.is_empty() {
            break;
        }
        let prose: Vec<(OwnedRegion, usize)> = if cut.pass.joined {
            let (joined, _, counted) = crate::store::join_stretches(passage, &slice_of, &ends_of, &counted_of, b.field.declaration.reach, cut.pass.pairs, cut.pass.joined_whole);
            joined.into_iter().zip(counted).collect()
        } else {
            passage.into_iter().zip(counted_of).collect()
        };
        for (r, c) in prose {
            section_met[7][0] += 1;
            section_met[7][1] += c as u64;
            by[7].push(r);
        }
        done += 1;
        for (k, regions) in by.iter().enumerate() {
            met[k][0] += section_met[k][0];
            met[k][1] += section_met[k][1];
            if regions.is_empty() {
                continue;
            }
            let views: Vec<holonics_engine::field::Region> = regions.iter().map(view_of).collect();
            let mut here = [Vec::new(), Vec::new()];
            for (st, field) in [&a.field, &b.field].into_iter().enumerate() {
                let (_, g) = realization.read_and_return_at_class(field, &views).map_err(|e| e.to_string())?;
                here[st] = on_entries(&g);
                x[st][k].iter_mut().zip(&here[st]).for_each(|(s, v)| *s += v);
            }
            let diff: Vec<f64> = here[0].iter().zip(&here[1]).map(|(p, q)| p - q).collect();
            println!(
                "KIND_SECTION section={done} kind={} regions={} compared={} along_delta_difference={:.6e} cosine_delta={:.5} along_panel_difference={:.6e} power_A={:.6e} power_B={:.6e}",
                KINDS[k], section_met[k][0], section_met[k][1], along(&diff, &delta), cosine(&diff), along(&diff, &dp), power(&here[0]), power(&here[1])
            );
        }
        eprintln!("KIND_COVECTOR_SECTION {done} ms={}", started.elapsed().as_millis());
    }
    let diffs: Vec<Vec<f64>> = (0..KINDS.len()).map(|k| x[0][k].iter().zip(&x[1][k]).map(|(p, q)| p - q).collect()).collect();
    let total_delta: f64 = diffs.iter().map(|v| along(v, &delta)).sum();
    let total_panel: f64 = diffs.iter().map(|v| along(v, &dp)).sum();
    for (k, name) in KINDS.iter().enumerate() {
        let (pd, pp) = (along(&diffs[k], &delta), along(&diffs[k], &dp));
        println!(
            "KIND_COVECTOR kind={name} regions={} compared={} along_delta difference={pd:.6e} share={:.4} cosine={:.5} along_panel A={:.6e} B={:.6e} difference={pp:.6e} share={:.4} power A={:.6e} B={:.6e} ratio={:.4}",
            met[k][0], met[k][1], if total_delta != 0.0 { pd / total_delta } else { 0.0 }, cosine(&diffs[k]), along(&x[0][k], &dp), along(&x[1][k], &dp), if total_panel != 0.0 { pp / total_panel } else { 0.0 }, power(&x[0][k]), power(&x[1][k]), if power(&x[1][k]) > 0.0 { power(&x[0][k]) / power(&x[1][k]) } else { 0.0 }
        );
    }
    // the summed covector of every kind of place, under A and under B
    let summed = |st: usize| -> Vec<f64> { (0..entries.len()).map(|j| (0..KINDS.len()).map(|k| x[st][k][j]).sum()).collect() };
    println!("KIND_COVECTOR_TOTAL power A={:.6e} B={:.6e}", power(&summed(0)), power(&summed(1)));
    println!(
        "KIND_COVECTOR_ALL sections={done} entries={} chance_cosine={:.5} families={} panel_rows={} delta_norm={dn:.6e} difference_along_delta={total_delta:.6e} difference_along_panel={total_panel:.6e} ms={}",
        entries.len(), 1.0 / (entries.len() as f64).sqrt(), args[19], panel_regions.len(), started.elapsed().as_millis()
    );
    Ok(())
}

/// [measurement] `read-slice-fades UNITS UNITS_SHA STORE STORE_SHA ROLE KEYS KEYS_SHA CODEC CODEC_SHA
/// SECTIONS STATE STATE_SHA`: **each ring's fade covector summed slice by slice**. The pass's own cut draws `SECTIONS` sections from the state's
/// place as training draws them; each section's regions are read and returned on the host a slice at a time (`read_and_return` on that slice's
/// regions alone, nothing deposited), and each turned ring's fade covector (`2^40 ∂L/∂ℓ_s`, the skin's homogeneity) and second fade's, where the
/// rings hold them, are summed by slice with the slice's sites. A positive sum asks the ring to fade more slowly there (the deposit descends it, `γ = 2^ℓ`), a negative one faster.
/// One `SLICE_FADES` line a slice and kind (`fade`, `twin`): its sites and `period:sum` for every turned ring; one `RINGS` line first with the
/// rings' periods by slot. A ruler's read of a saved state; nothing is written back.
pub fn read_slice_fades(args: &[String]) -> Result<()> {
    if args.len() != 13 && !(args.len() == 14 && args[13] == "breaks") {
        return Err("read-slice-fades UNITS UNITS_SHA STORE STORE_SHA ROLE KEYS KEYS_SHA CODEC CODEC_SHA SECTIONS STATE STATE_SHA [breaks]".into());
    }
    let halves = args.len() == 14;
    let started = std::time::Instant::now();
    refuse_variables("read-slice-fades")?;
    let units = units_of(&args[1], &args[2])?;
    let store = Path::new(&args[3]);
    let counts = store_counts(std::str::from_utf8(&pinned_read(&store.join("STORE.tsv").to_string_lossy(), &args[4], READ_BUDGET as usize)?)?)?;
    let role = args[5].as_str();
    let keys = pinned_read(&args[6], &args[7], READ_BUDGET as usize)?;
    let seed = u64::from_be_bytes(keys.get(keys.len().saturating_sub(8)..).filter(|w| w.len() == 8).ok_or("a key file of fewer than eight bytes")?.try_into()?);
    let codec = Codec::from_text(&String::from_utf8(pinned_read(&args[8], &args[9], READ_BUDGET as usize)?)?, units)?;
    let sections = positive(&args[10])?;
    let learner = Learner::from_text(std::str::from_utf8(&pinned_read(&args[11], &args[12], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
    let pass = learner.pass.clone().ok_or("a state with no pass line")?;
    let names = role_names(&counts, role);
    let mut slices = Vec::with_capacity(names.len());
    for &name in &names {
        slices.push(open_slice(store, role, name, &counts)?);
    }
    let (d, l) = (learner.field.declaration, learner.field.layout().clone());
    if !d.fade && !d.twin {
        return Err("a state whose rings hold no fade".into());
    }
    let slots = d.turned_slots();
    let periods: Vec<usize> = learner.field.rings().iter().map(|(n, _)| *n).collect();
    println!("RINGS slots={slots} periods={}", periods.iter().map(|p| p.to_string()).collect::<Vec<_>>().join(","));
    let breaks: Vec<usize> = [&b" "[..], &b"\n"[..]].iter().filter_map(|t| codec.encode(t).ok().filter(|c| c.len() == 1).map(|c| c[0])).collect();
    if halves {
        println!("BREAKS classes={breaks:?}");
    }
    let mut cut = Cut { seed, slices, pass };
    let (mut fade, mut twin, mut sites) = (vec![vec![0i128; slots]; names.len()], vec![vec![0i128; slots]; names.len()], vec![0u64; names.len()]);
    for done in 0..sections {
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
        // [measurement] With `breaks`, each slice's regions of the section are parted at
        // the slice's median count of breaks a place (a space or a line's end, as the codec writes them) into its sparser and denser
        // half, each half read and returned alone: a ring's fade covector against the count of breaks a passage holds.
        if halves {
            for s in 0..names.len() {
                let mut views: Vec<(u64, u64, holonics_engine::field::Region)> = regions
                    .iter()
                    .filter(|(k, _)| *k == s)
                    .map(|(_, r)| {
                        let v = view_of(r);
                        let b = v.classes.iter().filter(|c| breaks.contains(c)).count() as u64;
                        (b, v.classes.len() as u64, v)
                    })
                    .collect();
                if views.len() < 2 {
                    continue;
                }
                // The order is by breaks a place, `b_1 n_2 < b_2 n_1`, ties by place count: a partition of the section's regions.
                views.sort_by(|a, b| (a.0 * b.1).cmp(&(b.0 * a.1)).then(a.1.cmp(&b.1)));
                let half = views.len() / 2;
                for (name_h, part) in [("sparse", &views[..half]), ("dense", &views[half..])] {
                    let (b, n) = (part.iter().map(|v| v.0).sum::<u64>(), part.iter().map(|v| v.1).sum::<u64>());
                    let rs: Vec<holonics_engine::field::Region> = part.iter().map(|v| v.2.clone()).collect();
                    let (_, g) = learner.field.read_and_return(&rs).map_err(|e| e.to_string())?;
                    for (kind, base, on) in [("fade", l.fade, d.fade), ("twin", l.twin_fade, d.twin)] {
                        if on {
                            println!("SLICE_FADES_HALF section={done} slice={} half={name_h} regions={} sites={n} breaks={b} kind={kind} {}", names[s], part.len(), (0..slots).map(|slot| format!("{}:{}", periods[slot], g[base + slot])).collect::<Vec<_>>().join(" "));
                        }
                    }
                }
            }
            println!("SLICE_FADES_SECTION section={done} regions={} sites={in_sites} ms={}", regions.len(), started.elapsed().as_millis());
            continue;
        }
        for s in 0..names.len() {
            let views: Vec<holonics_engine::field::Region> = regions.iter().filter(|(k, _)| *k == s).map(|(_, r)| view_of(r)).collect();
            if views.is_empty() {
                continue;
            }
            sites[s] += views.iter().map(|v| v.classes.len() as u64).sum::<u64>();
            let (_, g) = learner.field.read_and_return(&views).map_err(|e| e.to_string())?;
            for slot in 0..slots {
                if d.fade {
                    fade[s][slot] += g[l.fade + slot];
                }
                if d.twin {
                    twin[s][slot] += g[l.twin_fade + slot];
                }
            }
        }
        println!("SLICE_FADES_SECTION section={done} regions={} sites={in_sites} ms={}", regions.len(), started.elapsed().as_millis());
    }
    for (s, name) in names.iter().enumerate() {
        for (kind, sums, on) in [("fade", &fade, d.fade), ("twin", &twin, d.twin)] {
            if on {
                println!("SLICE_FADES slice={name} kind={kind} sites={} {}", sites[s], (0..slots).map(|slot| format!("{}:{}", periods[slot], sums[s][slot])).collect::<Vec<_>>().join(" "));
            }
        }
    }
    Ok(())
}

/// The fine field's families by their first entry and name ([`holonics_engine::field::Loci`]), as `read-widths` and
/// `read-kind-covectors` name them.
fn family_names(l: &holonics_engine::field::Loci) -> Vec<(usize, &'static str)> {
    vec![(l.enc, "enc"), (l.before, "before"), (l.after, "after"), (l.q, "q"), (l.q_bias, "q_bias"), (l.v, "v"), (l.v_bias, "v_bias"), (l.out, "out"), (l.out_bias, "out_bias"), (l.a, "a"), (l.a_bias, "a_bias"), (l.b, "b"), (l.b_bias, "b_bias"), (l.w, "w"), (l.w_bias, "w_bias"), (l.read, "read"), (l.read_bias, "read_bias"), (l.moment_before, "moment_before"), (l.moment_after, "moment_after"), (l.temper, "temper"), (l.probe, "probe"), (l.probe_bias, "probe_bias"), (l.pace, "pace"), (l.moment_face, "moment_face"), (l.moment_face_bias, "moment_face_bias"), (l.lift_bias, "lift_bias"), (l.carry, "carry"), (l.carry_bias, "carry_bias"), (l.triad, "triad"), (l.triad_bias, "triad_bias"), (l.w_triad, "w_triad"), (l.opening, "opening"), (l.opening_bias, "opening_bias"), (l.junction, "junction"), (l.junction_bias, "junction_bias"), (l.mark, "mark"), (l.loud, "loud"), (l.closed_key, "closed_key"), (l.closed_odds, "closed_odds"), (l.closed_odds_bias, "closed_odds_bias"), (l.pump, "pump"), (l.pump_bias, "pump_bias"), (l.lane_leak, "lane_leak"), (l.friction, "friction"), (l.friction_gate, "friction_gate")]
}

/// [measurement] `read-widths END END_SHA MEAN MEAN_SHA OUT`: **each family's
/// words, their spread and their silent steps**. `OUT/families.tsv` takes a line a family of the whole material (fine, level and glue): its
/// name, entries, grain, the 50th, 99th and 99.9th hundredths and the largest of `|θ|` at the end (on `2^(−24)` whatever the grain), the root
/// mean square of the end less the mean (on `2^(−24)`), and of the entries with a nonzero first moment the count whose deposit step
/// releases to zero at rates 12, 16 and 20 (`deposit_over` on the end's moments). A ruler's read of saved states; nothing is written back.
/// [measurement] Each family's line also takes the mean of
/// `deposit_root` of the end's second moment over its moving entries (`root_mean`, in the second moment's own units, rounded down), and the
/// moving entries whose step remainder is nonzero at the end (`rest_nonzero`, `-` where the end carries none); `OUT/rows.tsv` takes a line
/// a row of every family whose fan-in is over one and divides its entries (`Constitution::fan_ins`; a map's row is one output): the
/// family, its name, the row and the row's root mean square of the end less the mean (on `2^(−24)`). Every entry is read as its whole word
/// (its read part plus its rest where a lattice is set), so a lattice's end is read against its whole words' mean (`WHOLE.k`).
pub fn read_widths(args: &[String]) -> Result<()> {
    if args.len() != 6 {
        return Err("read-widths END END_SHA MEAN MEAN_SHA OUT".into());
    }
    let started = std::time::Instant::now();
    refuse_variables("read-widths")?;
    let end = Learner::from_text(std::str::from_utf8(&pinned_read(&args[1], &args[2], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
    let mean = Learner::from_text(std::str::from_utf8(&pinned_read(&args[3], &args[4], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
    let out = Path::new(&args[5]);
    if out.exists() {
        return Err(format!("{} exists", out.display()).into());
    }
    if end.field.material_len() != mean.field.material_len() {
        return Err("an end and a mean of different material".into());
    }
    let named = family_names;
    let field = &end.field;
    let fine = field.theta.len();
    let level_at = fine;
    let glue_at = fine + field.scale.as_ref().map_or(0, |s| s.coarse.theta.len());
    let name_of = |start: usize, len: usize| -> String {
        let pick = |l: &holonics_engine::field::Loci, at: usize| named(l).into_iter().filter(|&(o, _)| o == at).map(|(_, n)| n).last().unwrap_or("?").to_string();
        if start < fine {
            pick(field.layout(), start)
        } else if start < glue_at {
            format!("level:{}", field.scale.as_ref().map_or("?".to_string(), |s| pick(s.coarse.layout(), start - level_at)))
        } else {
            format!("glue:{}:{len}", start - glue_at)
        }
    };
    // Each entry's whole word (its read part plus its rest under a lattice, `Learner::whole_material`).
    let ve: Vec<i64> = end.whole_material();
    let vm: Vec<i64> = mean.whole_material();
    let (first, second) = end.moments();
    let fan_ins = field.fan_ins();
    let mut rows = String::from("family\tname\trow\trms_end_less_mean\n");
    let mut lines = String::from("family\tname\tentries\tgrain\tp50\tp99\tp999\tmax\trms_end_less_mean\tmoving\tsilent12\tsilent16\tsilent20\troot_mean\trest_nonzero\n");
    for (k, &(start, len, grain)) in field.families_all().iter().enumerate() {
        if len == 0 {
            continue;
        }
        let up = |v: i64| -> i64 { if grain < MATERIAL_BITS_ { v << (MATERIAL_BITS_ - grain) } else { v } };
        let mut mags: Vec<i64> = ve[start..start + len].iter().map(|&v| up(v.abs())).collect();
        mags.sort_unstable();
        let q = |f: usize| mags[((len - 1) * f) / 1000];
        let sq: i128 = (start..start + len).map(|i| { let d = i128::from(up(ve[i] - vm[i])); d * d }).sum();
        let rms = (sq / len as i128).max(0) as u128;
        let rms = rms.isqrt();
        let (mut moving, mut silent, mut roots, mut rested) = (0usize, [0usize; 3], 0i128, 0usize);
        for i in start..start + len {
            if first[i] == 0 {
                continue;
            }
            moving += 1;
            let root = holonics_engine::field::deposit_root(second[i]);
            roots += root;
            rested += usize::from(end.remainder.as_ref().is_some_and(|r| r[i] != 0));
            for (s, rate) in silent.iter_mut().zip([12u32, 16, 20]) {
                *s += usize::from(holonics_engine::field::deposit_over(first[i], root, grain, rate) == 0);
            }
        }
        let root_mean = if moving == 0 { 0 } else { roots / moving as i128 };
        let rest_nonzero = if end.remainder.is_some() { rested.to_string() } else { "-".to_string() };
        lines.push_str(&format!("{k}\t{}\t{len}\t{grain}\t{}\t{}\t{}\t{}\t{rms}\t{moving}\t{}\t{}\t{}\t{root_mean}\t{rest_nonzero}\n", name_of(start, len), q(500), q(990), q(999), mags[len - 1], silent[0], silent[1], silent[2]));
        let x = usize::try_from(fan_ins.get(k).copied().unwrap_or(1)).unwrap_or(1);
        if x > 1 && len % x == 0 {
            for (row, at) in (start..start + len).step_by(x).enumerate() {
                let sq: i128 = (at..at + x).map(|i| { let d = i128::from(up(ve[i] - vm[i])); d * d }).sum();
                rows.push_str(&format!("{k}\t{}\t{row}\t{}\n", name_of(start, len), ((sq / x as i128).max(0) as u128).isqrt()));
            }
        }
    }
    std::fs::create_dir_all(out)?;
    write_new(&out.join("families.tsv"), lines.as_bytes())?;
    write_new(&out.join("rows.tsv"), rows.as_bytes())?;
    println!("WIDTHS families={} material={} rate={} ms={}", field.families_all().len(), field.material_len(), end.rate_bits, started.elapsed().as_millis());
    Ok(())
}

const MATERIAL_BITS_: u32 = holonics_engine::field::MATERIAL_BITS;

/// [measurement] `read-reach UNITS UNITS_SHA KEYS KEYS_SHA CODEC CODEC_SHA ROWS ROWS_SHA STATE STATE_SHA OUT
/// SETTINGS…`: **the code of every place by two streams under a ruler's friction of distance**. Each row of `ROWS` (`read-far`'s table) is
/// read whole as a passage by two streams with its odd contacts facing the past, every place at its own frontier
/// ([`holonics_engine::field::Constitution::strand_codes`]), once a setting. A setting is `law` (none) or a list `h:kind:milli,…`, head `h`'s
/// receivers of kind `kind` (one a listener) scoring a source `milli` thousandths of a bit lower an octave of its distance
/// ([`holonics_engine::field::Constitution::ruler_friction`]). `OUT/codes.tsv` takes a line a place (`row`, `group`, `place`, then each
/// setting's code on `2^(−20)` bits); one `REACH` line a setting and group gives the code in millionths of a nat a place. A ruler's forward:
/// the state is read, never written. `cut:C:MASK` reads every place from `C` on as the region that begins there, but for the stores `MASK`
/// lets across the cut, and `from:C` the places from `C` on as a passage of their own (what a region hands the next, November 25).
pub fn read_reach(args: &[String]) -> Result<()> {
    if args.len() < 13 {
        return Err("read-reach UNITS UNITS_SHA KEYS KEYS_SHA CODEC CODEC_SHA ROWS ROWS_SHA STATE STATE_SHA OUT SETTINGS…".into());
    }
    let started = std::time::Instant::now();
    refuse_variables("read-reach")?;
    let units = units_of(&args[1], &args[2])?;
    let _keys = pinned_read(&args[3], &args[4], READ_BUDGET as usize)?;
    let codec = Codec::from_text(&String::from_utf8(pinned_read(&args[5], &args[6], READ_BUDGET as usize)?)?, units)?;
    let table = String::from_utf8(pinned_read(&args[7], &args[8], READ_BUDGET as usize)?)?;
    let learner = Learner::from_text(std::str::from_utf8(&pinned_read(&args[9], &args[10], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
    if learner.field.declaration.alphabet != codec.alphabet() {
        return Err("a state whose alphabet is not its codec's".into());
    }
    let out = Path::new(&args[11]);
    if out.exists() {
        return Err(format!("{} exists", out.display()).into());
    }
    let heads = learner.field.declaration.heads;
    let mut settings: Vec<(String, Option<Vec<i64>>)> = Vec::new();
    for word in &args[12..] {
        if word == "law" || word == "lanes" || word == "moves" || word == "hands" || word == "faces" || word == "faces:all" || word == "gates" || word.starts_with("round:") || word.starts_with("state:") || word.starts_with("places:") || word.starts_with("lane:") || word.starts_with("lanept:") || word.starts_with("fade:") || word == "skin:places" || word.starts_with("cut:") || word.starts_with("from:") || word.starts_with("heard:") {
            settings.push((word.clone(), None));
            continue;
        }
        let mut f = vec![0i64; 2 * heads];
        for part in word.split(',') {
            let w: Vec<&str> = part.split(':').collect();
            let [h, kind, milli] = w[..] else { return Err("a setting that is not h:kind:milli,…".into()) };
            let (h, kind, milli): (usize, usize, i64) = (h.parse()?, kind.parse()?, milli.parse()?);
            if h >= heads || kind > 1 {
                return Err("a setting past the field's heads or kinds".into());
            }
            f[2 * h + kind] = holonics_engine::field::div_nearest(i128::from(milli) << holonics_engine::field::FACE_BITS, 1000) as i64;
        }
        settings.push((word.clone(), Some(f)));
    }
    // A row's text is escaped (`\\n` a line's end), or `hex:` and its octets two hex digits each, for a passage of any octets (the
    // lead, November 26: the wave's held rows).
    let unescape = |t: &str| -> std::result::Result<Vec<u8>, String> {
        match t.strip_prefix("hex:") {
            Some(h) if h.len() % 2 == 0 => (0..h.len()).step_by(2).map(|k| u8::from_str_radix(&h[k..k + 2], 16).map_err(|e| e.to_string())).collect(),
            Some(_) => Err("a hex row of an odd count of digits".into()),
            None => Ok(t.replace("\\n", "\n").into_bytes()),
        }
    };
    let mut rows: Vec<(String, Vec<usize>)> = Vec::new();
    for line in table.lines() {
        let w: Vec<&str> = line.split('\t').collect();
        let [label, known, next] = w[..] else { return Err("a row that is not its label, its known text and its next symbol".into()) };
        let mut classes = codec.encode(&unescape(known)?)?;
        classes.extend(codec.encode(&unescape(next)?)?.into_iter().take(1));
        if classes.len() < 2 {
            return Err("a row of fewer than two places".into());
        }
        rows.push((label.splitn(3, ':').take(2).collect::<Vec<_>>().join(":"), classes));
    }
    // The word `faces` among the settings: the law's face whole at every place that
    // follows a space or a line's end (a word's first place), every class's code on `2^(−20)` bits (`OUT/faces.i32`, `[place][class]`,
    // little-endian), the places in `OUT/faces.tsv` (`row`, `place`, the written class) and each class's octets in `OUT/classes.tsv`
    // (`class`, hex), so a ruler outside the machine can read her face over a part of the alphabet; `faces:all` every place from the
    // second (the formal thread's G-Z35, 15:55 UTC: her face at each place of a word). No other setting is read with it.
    if let Some(at) = settings.iter().position(|(n, _)| n == "faces" || n == "faces:all") {
        let every = settings.remove(at).0 == "faces:all";
        let starts: Vec<usize> = [b" ".as_slice(), b"\n".as_slice()].iter().map(|s| codec.encode(s)).collect::<std::result::Result<Vec<_>, _>>()?.into_iter().flatten().collect();
        let faces: Vec<Vec<holonics_engine::face::TowerFace>> = rows.par_iter().map(|(_, classes)| learner.field.strand_faces_read(classes, true).map_err(|e| e.to_string())).collect::<std::result::Result<_, _>>()?;
        std::fs::create_dir_all(out)?;
        let (mut index, mut octets) = (String::new(), Vec::new());
        for (r, ((_, classes), fs)) in rows.iter().zip(&faces).enumerate() {
            for t in 1..classes.len() {
                if !every && !starts.contains(&classes[t - 1]) {
                    continue;
                }
                index.push_str(&format!("{r}\t{t}\t{}\n", classes[t]));
                for &m in &fs[t].masses {
                    let c = i32::try_from(holonics_engine::face::face_code(m, fs[t].total)).map_err(|_| "a code past its chart")?;
                    octets.extend_from_slice(&c.to_le_bytes());
                }
            }
        }
        write_new(&out.join("faces.tsv"), index.as_bytes())?;
        write_new(&out.join("faces.i32"), &octets)?;
        let alphabet = learner.field.declaration.alphabet;
        let names: String = (0..alphabet).map(|k| format!("{k}\t{}\n", codec.decode(&[k]).iter().map(|b| format!("{b:02x}")).collect::<String>())).collect();
        write_new(&out.join("classes.tsv"), names.as_bytes())?;
        println!("REACH_FACES places={} classes={alphabet} ms={}", index.lines().count(), started.elapsed().as_millis());
        return Ok(());
    }
    // The word `heard:TICK:HEAD` among the settings: at every open place
    // whose row at that tick and head met a source, the place's logits and each class's pairing with that row's three paths
    // ([`holonics_engine::field::Constitution::strand_heard_forms`]), a line a place in `OUT/heard.tsv`: `row`, `place`, the written
    // class, the face's sharpness (`-` where none), the row's sources (`site:class:share` on `2^(−63)`), then the logits and the three
    // paths' pairings, each a list of one figure a class, then the place's own read r̂ (`D` words on 2^(−16), the lead's column of 12:20 UTC),
    // and last the place's gate on the heard rows (one figure; zero where the field holds none).
    // No other setting is read with it.
    if let Some(at) = settings.iter().position(|(n, _)| n.starts_with("heard:")) {
        let word = settings.remove(at).0;
        let w: Vec<&str> = word.split(':').collect();
        let [_, tick, head] = w[..] else { return Err("a setting that is not heard:TICK:HEAD".into()) };
        let (tick, head): (usize, usize) = (tick.parse()?, head.parse()?);
        let forms: Vec<Vec<Option<holonics_engine::field::HeardForms>>> = rows.par_iter().map(|(_, classes)| learner.field.strand_heard_forms(classes, true, tick, head).map_err(|e| e.to_string())).collect::<std::result::Result<_, _>>()?;
        std::fs::create_dir_all(out)?;
        let list = |v: &[i128]| v.iter().map(i128::to_string).collect::<Vec<_>>().join(" ");
        let mut text = String::new();
        for (r, ((_, classes), fs)) in rows.iter().zip(&forms).enumerate() {
            for (t, f) in fs.iter().enumerate() {
                let Some(f) = f else { continue };
                let sources: String = f.sources.iter().map(|&(j, p)| format!("{j}:{}:{p}", classes[j as usize])).collect::<Vec<_>>().join(" ");
                let logits: Vec<i128> = f.logits.iter().map(|&z| i128::from(z)).collect();
                // the place's own read `r̂` (`HeardForms::read`, `D` words on `2^(−16)`), and last its gate.
                let read: Vec<i128> = f.read.iter().map(|&v| i128::from(v)).collect();
                text.push_str(&format!("{r}\t{t}\t{}\t{}\t{sources}\t{}\t{}\t{}\t{}\t{}\t{}\n", classes[t], f.beta.map_or("-".to_string(), |b| b.to_string()), list(&logits), list(&f.rows), list(&f.value), list(&f.out), list(&read), f.gate));
            }
        }
        write_new(&out.join("heard.tsv"), text.as_bytes())?;
        println!("REACH_HEARD places={} tick={tick} head={head} ms={}", text.lines().count(), started.elapsed().as_millis());
        return Ok(());
    }
    // The word `gates` among the settings: every known site's gate on every carry circle at
    // the last tick (`OUT/gates.i32`, `[place][2C]` row after row, real parts then imaginary on `2^(−30)`, little-endian; `OUT/gates.tsv` a
    // line a row, its places), so a ruler outside the machine can compose a unit's turns on her own circles. No other setting is read with it.
    if let Some(at) = settings.iter().position(|(n, _)| n == "gates") {
        settings.remove(at);
        let gates: Vec<Vec<i64>> = rows.par_iter().map(|(_, classes)| learner.field.strand_carry_gates(classes, true).map_err(|e| e.to_string())).collect::<std::result::Result<_, _>>()?;
        std::fs::create_dir_all(out)?;
        let (mut index, mut octets) = (String::new(), Vec::new());
        for (r, ((_, classes), g)) in rows.iter().zip(&gates).enumerate() {
            index.push_str(&format!("{r}\t{}\n", classes.len()));
            for &v in g {
                octets.extend_from_slice(&i32::try_from(v).map_err(|_| "a gate past its chart")?.to_le_bytes());
            }
        }
        write_new(&out.join("gates.tsv"), index.as_bytes())?;
        write_new(&out.join("gates.i32"), &octets)?;
        println!("REACH_GATES rows={} circles={} ms={}", rows.len(), learner.field.declaration.carry, started.elapsed().as_millis());
        return Ok(());
    }
    // The word `hands` among the settings: the circles' hands along their scans
    // summed over every row ([`holonics_engine::field::Constitution::strand_chirality`]), printed as `REACH_HANDS` lines and each circle's
    // line in `OUT/hands.tsv` (`circle`, `scan`, `turns`, `s_positive`, `bias` and `spread` of the turn chart on its `2^(−16)`), no code read.
    if let Some(at) = settings.iter().position(|(n, _)| n == "hands") {
        settings.remove(at);
        let parts: Vec<holonics_engine::field::Chirality> = rows.par_iter().map(|(_, classes)| learner.field.strand_chirality(classes, true).map_err(|e| e.to_string())).collect::<std::result::Result<_, _>>()?;
        let c = learner.field.declaration.carry;
        let mut all = holonics_engine::field::Chirality { circle_turns: vec![0; c], circle_right: vec![0; c], circle_square: vec![0; c], circle_count: vec![0; c], ..Default::default() };
        for p in &parts {
            (all.pairs, all.s_agree, all.os_agree) = (all.pairs + p.pairs, all.s_agree + p.s_agree, all.os_agree + p.os_agree);
            (all.left_turns, all.left_right, all.right_turns, all.right_right) = (all.left_turns + p.left_turns, all.left_right + p.left_right, all.right_turns + p.right_turns, all.right_right + p.right_right);
            for k in 0..c {
                all.circle_turns[k] += p.circle_turns[k];
                all.circle_right[k] += p.circle_right[k];
                all.circle_square[k] += p.circle_square[k];
                all.circle_count[k] += p.circle_count[k];
            }
        }
        let thousandths = |a: u64, b: u64| if b == 0 { 0 } else { a * 1000 / b };
        println!("REACH_HANDS pairs={} s_agree_milli={} os_agree_milli={} left_turns={} left_right_milli={} right_turns={} right_right_milli={}", all.pairs, thousandths(all.s_agree, all.pairs), thousandths(all.os_agree, all.pairs), all.left_turns, thousandths(all.left_right, all.left_turns), all.right_turns, thousandths(all.right_right, all.right_turns));
        std::fs::create_dir_all(out)?;
        let (l, first) = (learner.field.layout(), learner.field.declaration.carry_first());
        let mut text = String::from("circle\tscan\tturns\ts_positive\tbias\tspread\n");
        for k in 0..c {
            let spread = if all.circle_count[k] == 0 { 0 } else { (all.circle_square[k] / u128::from(all.circle_count[k])).isqrt() };
            text.push_str(&format!("{k}\t{}\t{}\t{}\t{}\t{spread}\n", if (first + k) % 2 == 0 { "left" } else { "right" }, all.circle_turns[k], all.circle_right[k], learner.field.theta[l.carry_bias + k]));
        }
        write_new(&out.join("hands.tsv"), text.as_bytes())?;
        // Each circle's row of the turn chart `Q` (`D` words on the material's grain,
        // little-endian), so a ruler reads which circles' rows stand near which.
        let dw = learner.field.declaration.width;
        let rows_q: Vec<u8> = learner.field.theta[l.carry..l.carry + c * dw].iter().flat_map(|v| v.to_le_bytes()).collect();
        write_new(&out.join("carry_rows.i32"), &rows_q)?;
    }
    // The word `moves` among the settings: each known site's pumped-circle moves by kind and hand
    // ([`holonics_engine::field::Constitution::strand_moves`]), written to `OUT/moves.tsv` (`row`, `group`, `place`, `class`, then turn+,
    // turn−, shear+, shear−, lock+, lock−, flip+, flip− over every tick and circle), no code read.
    if let Some(at) = settings.iter().position(|(n, _)| n == "moves") {
        settings.remove(at);
        let moves: Vec<Vec<[u32; 8]>> = rows.par_iter().map(|(_, classes)| learner.field.strand_moves(classes, true).map_err(|e| e.to_string())).collect::<std::result::Result<_, _>>()?;
        std::fs::create_dir_all(out)?;
        let mut text = String::new();
        for (r, ((group, classes), m)) in rows.iter().zip(&moves).enumerate() {
            for (t, counts) in m.iter().enumerate() {
                text.push_str(&format!("{r}\t{group}\t{t}\t{}\t{}\n", classes[t], counts.iter().map(u32::to_string).collect::<Vec<_>>().join("\t")));
            }
        }
        write_new(&out.join("moves.tsv"), text.as_bytes())?;
        println!("REACH_MOVES rows={} ms={}", rows.len(), started.elapsed().as_millis());
    }
    // The word `lanes` among the settings: each lane's root mean square in the states after every tick, over
    // every site of every row, one `REACH_LANE` line a tick and lane (on the state's `2^(−16)`, and its power of two's place), no code read.
    if let Some(at) = settings.iter().position(|(n, _)| n == "lanes") {
        settings.remove(at);
        let squares: Vec<Vec<Vec<(u128, u64)>>> = rows.par_iter().map(|(_, classes)| learner.field.strand_lane_squares(classes, true).map_err(|e| e.to_string())).collect::<std::result::Result<_, _>>()?;
        let (ticks, lanes) = (squares.first().map_or(0, Vec::len), learner.field.declaration.lanes);
        for t in 0..ticks {
            for j in 0..lanes {
                let (sq, n) = squares.iter().fold((0u128, 0u64), |(a, b), r| (a + r[t][j].0, b + r[t][j].1));
                let rms = (sq / u128::from(n.max(1))).isqrt();
                println!("REACH_LANE tick={t} lane={j} coordinates={n} rms={rms} rms_place={}", if rms == 0 { "-".to_string() } else { rms.ilog2().to_string() });
            }
        }
    }
    let mut codes: Vec<Vec<Vec<i64>>> = Vec::new();
    for (name, friction) in &settings {
        let mut field = learner.field.clone();
        field.ruler_friction = friction.clone();
        // `round:g`: every material entry on its family's grain `b` rounded to `2^(−g)` where `b > g`
        // (G-W1); `state:g`: every state rounded to `2^(−g)` after each tick (G-W3, [`holonics_engine::field::Constitution::ruler_state_grain`]).
        if let Some(g) = name.strip_prefix("round:") {
            let g: u32 = g.parse()?;
            let families = field.families_all();
            let mut grain = vec![0u32; field.material_len()];
            for &(start, len, b) in &families {
                grain[start..start + len].fill(b);
            }
            for (v, &b) in field.material_mut().zip(&grain) {
                if b > g {
                    let k = b - g;
                    *v = i32::try_from(holonics_engine::field::release(i128::from(*v), k) << k).map_err(|_| "a rounded entry past 32 bits")?;
                }
            }
        }
        // `places:g₀,g₁,…`: one count a family of `families_all`, each entry on its
        // family's grain `b` rounded to `2^(−g)` where `b > g`, and a family whose count is `-` kept as it is.
        if let Some(list) = name.strip_prefix("places:") {
            let families = field.families_all();
            let counts: Vec<&str> = list.split(',').collect();
            if counts.len() != families.len() {
                return Err("a places setting that is not one count a family".into());
            }
            let mut drop = vec![0u32; field.material_len()];
            for (&(start, len, b), c) in families.iter().zip(&counts) {
                if *c != "-" {
                    drop[start..start + len].fill(b.saturating_sub(c.parse::<u32>()?));
                }
            }
            for (v, &k) in field.material_mut().zip(&drop) {
                if k > 0 {
                    *v = i32::try_from(holonics_engine::field::release(i128::from(*v), k) << k).map_err(|_| "a rounded entry past 32 bits")?;
                }
            }
        }
        if let Some(g) = name.strip_prefix("state:") {
            field.ruler_state_grain = Some(g.parse()?);
        }
        // `fade:FROM:MILLI`: every turned ring of
        // period `FROM` or more faded at `γ = 2^(MILLI/1000)` e-folds a radian of its own turn ([`holonics_engine::field::Constitution::set_ruler_fade`]),
        // the others at one; on the host, where this read runs.
        if name == "skin:places" {
            field.ruler_skin_places = true;
        }
        // `cut:C:MASK`: every place from `C` on read as the region that begins at `C`
        // would read it, but for what `MASK` lets across the cut ([`holonics_engine::field::Constitution::ruler_cut`]: 1 the rings' moments
        // and the opening's rows, 2 the carry circles' charges, 4 the near field and the strand mates, 8 a definite receiver's octave
        // crowds, 16 the level's epochs, 32 the sites in a receiver's probed classes, 64 every site to an open place, 128 the octave crowds
        // to an open place, 256 the sites before the cut held at their opening, 512 the class hairs: each probed class's definite sites before the cut heard as
        // one term at no fade, 1024 at the law's weights, 2048 only where coherent, the rest by address); a row of fewer than `C + 2` places is read by the law.
        // `from:C`: the row's places from `C` on read as a passage of their own, the places before it coded zero: the control `cut:C:0`
        // is held to (`cut:C:95` is the law's bits).
        let mut from = 0usize;
        if let Some(cm) = name.strip_prefix("cut:") {
            let (c, mask) = cm.split_once(':').ok_or("a cut setting that is not cut:C:MASK")?;
            field.ruler_cut = Some((c.parse()?, mask.parse()?));
        }
        if let Some(c) = name.strip_prefix("from:") {
            from = c.parse()?;
        }
        if let Some(fm) = name.strip_prefix("fade:") {
            let words: Vec<&str> = fm.split(':').collect();
            let (from, milli, to) = match words[..] {
                [f, m] => (f, m, None),
                [f, m, t] => (f, m, Some(t)),
                _ => return Err("a fade setting that is not fade:FROM:MILLI or fade:FROM:MILLI:TO".into()),
            };
            let ell = holonics_engine::field::div_nearest(i128::from(milli.parse::<i64>()?) << holonics_engine::field::MATERIAL_BITS, 1000);
            let to = to.map_or(Ok(usize::MAX), str::parse)?;
            field.set_ruler_fade_between(from.parse()?, to, i32::try_from(ell).map_err(|_| "a fade past its chart")?).map_err(|e| e.to_string())?;
        }
        // `lane:j:h`: lane `j` of every site's state rounded after each tick to the power of two `h` places under
        // that site's own lane's root mean square; `lanept:j:k`: the same lane with `k` places dropped from the state's `2^(−16)`. The other
        // lanes are kept.
        for (prefix, relative) in [("lane:", true), ("lanept:", false)] {
            if let Some(jh) = name.strip_prefix(prefix) {
                let (j, h) = jh.split_once(':').ok_or("a lane setting that is not lane:j:h or lanept:j:k")?;
                field.ruler_lane_grain = Some((j.parse()?, h.parse()?, relative));
            }
        }
        // [measurement] The pairs a cut lets across, counted over the setting's forwards (every tick's row): its sites heard one by one
        // past the near field, and its hairs.
        holonics_engine::field::CUT_PAIRS_FAR.store(0, std::sync::atomic::Ordering::Relaxed);
        holonics_engine::field::CUT_PAIRS_HAIR.store(0, std::sync::atomic::Ordering::Relaxed);
        let c: Vec<Vec<i64>> = rows
            .par_iter()
            .map(|(_, classes)| {
                // A row too short for the cut, or for a passage of its own past `from`, is read by the law.
                let mut field = field.clone();
                field.ruler_cut = field.ruler_cut.filter(|&(c, _)| c >= 1 && c + 2 <= classes.len());
                let from = if from + 2 <= classes.len() { from } else { 0 };
                let codes = field.strand_codes(&classes[from..], true).map_err(|e| e.to_string())?;
                Ok::<_, String>(std::iter::repeat_n(0, from).chain(codes).collect())
            })
            .collect::<std::result::Result<_, _>>()?;
        let mut by: std::collections::BTreeMap<String, (i128, usize)> = std::collections::BTreeMap::new();
        for ((group, _), cs) in rows.iter().zip(&c) {
            for g in [group.split(':').next().unwrap_or("").to_string(), "all".to_string()] {
                let e = by.entry(g).or_insert((0, 0));
                e.0 += cs.iter().skip(1).map(|&v| i128::from(v)).sum::<i128>();
                e.1 += cs.len() - 1;
            }
        }
        for (g, (sum, n)) in &by {
            println!("REACH setting={name} group={g} places={n} nats_millionths={} ms={}", ((*sum * holonics_engine::field::ln2_face() * 1_000_000) >> (holonics_engine::field::READ_BITS + holonics_engine::field::LN2_BITS)) / (*n).max(1) as i128, started.elapsed().as_millis());
        }
        if field.ruler_cut.is_some() {
            println!("REACH_PAIRS setting={name} far={} hairs={}", holonics_engine::field::CUT_PAIRS_FAR.load(std::sync::atomic::Ordering::Relaxed), holonics_engine::field::CUT_PAIRS_HAIR.load(std::sync::atomic::Ordering::Relaxed));
        }
        codes.push(c);
    }
    std::fs::create_dir_all(out)?;
    let mut lines = String::new();
    for (r, (group, classes)) in rows.iter().enumerate() {
        for t in 0..classes.len() {
            lines.push_str(&format!("{r}\t{group}\t{t}"));
            for c in &codes {
                lines.push_str(&format!("\t{}", c[r][t]));
            }
            lines.push('\n');
        }
    }
    write_new(&out.join("codes.tsv"), lines.as_bytes())?;
    write_new(&out.join("settings.tsv"), settings.iter().map(|(n, _)| format!("{n}\n")).collect::<String>().as_bytes())?;
    println!("REACH_DONE rows={} settings={} ms={}", rows.len(), settings.len(), started.elapsed().as_millis());
    Ok(())
}

/// [measurement] `read-far UNITS UNITS_SHA KEYS KEYS_SHA CODEC CODEC_SHA ROWS ROWS_SHA STATE
/// STATE_SHA`: **what a place at the frontier takes from the far field, by what it hears there**. Each row of `ROWS`
/// (`group:known:n<TAB>known text<TAB>next symbol`) is a region whose places are known but its last, the next symbol's, which alone is
/// open (the frontier's state, [`holonics_engine::passage::frontier_state_of`]). The rows are read three times on the host's realization:
/// with the law (an open receiver hears every definite site past its near field), with a definite receiver's far field in its place
/// (its probe's classes sharply and each octave's crowd), and with the near field alone; then with the law's hearing in one read and the
/// level unheard (`4`), and the same with every known place hearing only what stands before it (`3`)
/// ([`holonics_engine::field::Constitution::ruler_far`]). One line a setting and a group (the label up to its second colon): the rows and
/// the written symbol's code in millionths of a nat a place. A ruler's forward: the state is read, never written, and nothing is returned.
/// Why: a read that compares every place of a region at its own frontier needs a second, open place at every place; what that place must
/// hear far (every site before it, or a few crowds) sets the read's cost, and this reads it before the read is built.
pub fn read_far(args: &[String]) -> Result<()> {
    let only = args.len() == 12 && args[11] == "strand";
    let level = args.len() == 12 && args[11] == "level";
    if args.len() != 11 && !only && !level {
        return Err("read-far UNITS UNITS_SHA KEYS KEYS_SHA CODEC CODEC_SHA ROWS ROWS_SHA STATE STATE_SHA [strand | level]".into());
    }
    let started = std::time::Instant::now();
    refuse_variables("read-far")?;
    let units = units_of(&args[1], &args[2])?;
    let _keys = pinned_read(&args[3], &args[4], READ_BUDGET as usize)?;
    let codec = Codec::from_text(&String::from_utf8(pinned_read(&args[5], &args[6], READ_BUDGET as usize)?)?, units)?;
    let table = String::from_utf8(pinned_read(&args[7], &args[8], READ_BUDGET as usize)?)?;
    let mut learner = Learner::from_text(std::str::from_utf8(&pinned_read(&args[9], &args[10], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
    if learner.field.declaration.alphabet != codec.alphabet() {
        return Err("a state whose alphabet is not its codec's".into());
    }
    let unescape = |t: &str| t.replace("\\n", "\n");
    let mut rows: Vec<(String, OwnedRegion)> = Vec::new();
    for line in table.lines() {
        let w: Vec<&str> = line.split('\t').collect();
        let [label, known, next] = w[..] else { return Err("a row that is not its label, its known text and its next symbol".into()) };
        let mut classes = codec.encode(unescape(known).as_bytes())?;
        let target = codec.encode(unescape(next).as_bytes())?;
        if classes.is_empty() || target.is_empty() {
            return Err("a row with no known place or no next symbol".into());
        }
        classes.push(target[0]);
        let mut open = vec![false; classes.len()];
        *open.last_mut().expect("a region of two places or more") = true;
        let group: String = label.splitn(3, ':').take(2).collect::<Vec<_>>().join(":");
        rows.push((group, OwnedRegion::plain(classes, open)));
    }
    if rows.is_empty() {
        return Err("no row".into());
    }
    let nats = |code: i128, n: usize| ((code * holonics_engine::field::ln2_face() * 1_000_000) >> 50) / n.max(1) as i128;
    // A last pair of lines reads the law (printed as far=10) and the known stream (far=13) with the open place's
    // clock left bare at every tick (`Constitution::bare_stretch`): what its re-read from its own face is worth at the frontier.
    // The lines far=7 and far=8 read the known stream with its carry circles at rest and with its plain strand
    // contacts unmet: what the strand's own contacts carry to the frontier. The line far=9 reads it with its odd contacts and its circles
    // from the right facing the past (`Region::past`). A last word `strand` reads these three and the known stream alone.
    // A last word `level` reads by which path the level reaches the frontier ([`Constitution::ruler_level`]): the
    // law's hearing in one read without the level and with it (far=4, far=5); with no open place taking a prolonged row (far=21), every
    // place reading the epoch before its own (far=22), the open places alone doing so (far=23); the known stream (far=3), with the level
    // made one-sided as designed (far=24) and with the law's level over its ticks (far=25).
    for setting in if only { vec![3u8, 7, 8, 9] } else if level { vec![4u8, 5, 21, 22, 23, 3, 24, 25] } else { vec![0u8, 1, 2, 3, 4, 5, 6, 7, 8, 10, 13] } {
        let far = setting;
        (learner.field.ruler_far, learner.field.ruler_level, learner.field.bare_stretch) = match setting {
            21..=23 => (5, setting - 20, false),
            24 | 25 => (3, setting - 20, false),
            s => (s % 10, 0, s >= 10),
        };
        let mut groups: std::collections::BTreeMap<String, (i128, usize)> = std::collections::BTreeMap::new();
        // (a few hundred regions a call, so no call holds every region's forward at once)
        for chunk in rows.chunks(256) {
            let views: Vec<_> = chunk.iter().map(|(_, r)| view_of(r)).collect();
            let faces = holonics_engine::realization::Realization::read_faces(&mut holonics_engine::realization::Host, &learner.field, &views).map_err(|e| e.to_string())?;
            for ((group, region), face) in chunk.iter().zip(&faces) {
                let at = region.classes.len() - 1;
                let f = face[at].as_ref().ok_or("a frontier place that carries no face")?;
                let slot = groups.entry(group.clone()).or_insert((0, 0));
                slot.0 += i128::from(holonics_engine::field::ratio_code(f.masses[region.classes[at]], f.total));
                slot.1 += 1;
            }
        }
        for (group, &(code, n)) in &groups {
            println!("FAR far={far} group={group} rows={n} code={}", nats(code, n));
        }
        let (code, n) = groups.values().fold((0i128, 0usize), |(c, k), &(gc, gn)| (c + gc, k + gn));
        println!("FAR far={far} group=all rows={n} code={} ms={}", nats(code, n), started.elapsed().as_millis());
    }
    Ok(())
}

/// [measurement] `read-chart UNITS UNITS_SHA KEYS KEYS_SHA CODEC CODEC_SHA ROWS ROWS_SHA STATE
/// STATE_SHA [KNOWN]`: **a passage read at its boundary, every place at once** ([`holonics_engine::field::Constitution::chart_faces`]).
/// Each row of `ROWS` (`group:known:n<TAB>known text<TAB>next symbol`, [`read_far`]'s table) whose `known` is `KNOWN` (448 where none is
/// given) is one passage, its known text and its next symbol; the chart's forward reads the density at every place from what stands
/// before it. One line a group and an octave of places known (the written symbol's code in millionths of a nat a place, and the places),
/// and one a group for the passage's last place alone, the place [`read_far`] reads as a frontier's region. On the host's threads; the
/// state is read, never written. Why: before anything is compared under the chart, this is what a state compared two-sidedly and at
/// the frontier reads through it, the level a first pass under it starts from.
pub fn read_chart(args: &[String]) -> Result<()> {
    if args.len() != 11 && args.len() != 12 {
        return Err("read-chart UNITS UNITS_SHA KEYS KEYS_SHA CODEC CODEC_SHA ROWS ROWS_SHA STATE STATE_SHA [KNOWN]".into());
    }
    let started = std::time::Instant::now();
    refuse_variables("read-chart")?;
    let units = units_of(&args[1], &args[2])?;
    let _keys = pinned_read(&args[3], &args[4], READ_BUDGET as usize)?;
    let codec = Codec::from_text(&String::from_utf8(pinned_read(&args[5], &args[6], READ_BUDGET as usize)?)?, units)?;
    let table = String::from_utf8(pinned_read(&args[7], &args[8], READ_BUDGET as usize)?)?;
    let learner = Learner::from_text(std::str::from_utf8(&pinned_read(&args[9], &args[10], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
    if learner.field.declaration.alphabet != codec.alphabet() {
        return Err("a state whose alphabet is not its codec's".into());
    }
    let known = args.get(11).map_or("448", String::as_str);
    let unescape = |t: &str| t.replace("\\n", "\n");
    let mut rows: Vec<(String, Vec<usize>)> = Vec::new();
    for line in table.lines() {
        let w: Vec<&str> = line.split('\t').collect();
        let [label, text, next] = w[..] else { return Err("a row that is not its label, its known text and its next symbol".into()) };
        let parts: Vec<&str> = label.splitn(3, ':').collect();
        if parts.get(1).copied() != Some(known) {
            continue;
        }
        let mut classes = codec.encode(unescape(text).as_bytes())?;
        classes.push(*codec.encode(unescape(next).as_bytes())?.first().ok_or("a row with no next symbol")?);
        rows.push((parts[0].to_string(), classes));
    }
    if rows.is_empty() {
        return Err("no row of that count of known places".into());
    }
    use rayon::prelude::*;
    let field = &learner.field;
    // Each passage's codes by place, on the host's threads (a reading; each passage its own forward).
    let codes: Vec<std::result::Result<Vec<i64>, String>> = rows
        .par_iter()
        .map(|(_, classes)| {
            let faces = field.chart_faces(classes).map_err(|e| e.to_string())?;
            Ok(faces.iter().zip(classes).map(|(f, &c)| holonics_engine::field::ratio_code(f.masses[c], f.total)).collect())
        })
        .collect();
    let nats = |code: i128, n: usize| ((code * holonics_engine::field::ln2_face() * 1_000_000) >> 50) / n.max(1) as i128;
    let octave = |t: usize| if t == 0 { 0 } else { usize::BITS - t.leading_zeros() };
    let mut by: std::collections::BTreeMap<(String, u32), (i128, usize)> = std::collections::BTreeMap::new();
    let mut last: std::collections::BTreeMap<String, (i128, usize)> = std::collections::BTreeMap::new();
    for ((group, _), row) in rows.iter().zip(codes) {
        let row = row?;
        for (t, &c) in row.iter().enumerate() {
            for g in [group.as_str(), "all"] {
                let slot = by.entry((g.to_string(), octave(t))).or_insert((0, 0));
                (slot.0, slot.1) = (slot.0 + i128::from(c), slot.1 + 1);
            }
        }
        for g in [group.as_str(), "all"] {
            let slot = last.entry(g.to_string()).or_insert((0, 0));
            (slot.0, slot.1) = (slot.0 + i128::from(*row.last().expect("a passage of a place or more")), slot.1 + 1);
        }
    }
    for ((group, o), &(code, n)) in &by {
        let span = match *o {
            0 => "0".to_string(),
            1 => "1".to_string(),
            o => format!("{}-{}", 1usize << (o - 1), (1usize << o) - 1),
        };
        println!("CHART group={group} known={span} places={n} code={}", nats(code, n));
    }
    for (group, &(code, n)) in &last {
        println!("CHART_LAST group={group} known={known} rows={n} code={}", nats(code, n));
    }
    println!("CHART_DONE passages={} ms={}", rows.len(), started.elapsed().as_millis());
    Ok(())
}

/// [measurement] `read-level UNITS UNITS_SHA KEYS KEYS_SHA CODEC CODEC_SHA FORMS
/// FORMS_SHA STATE STATE_SHA OUT [links]`: **a region's level, written out for a ruler**. Each row of `FORMS` (`label<TAB>prompt<TAB>run`) is
/// one region, its prompt known and its run open. `OUT/level.tsv` takes a line a region: its label, its sites, the epochs' anchors and
/// each place's news on the code's grain (`2^(−20)` bits); `OUT/coarse.i32` takes each epoch's read after the level's last tick, epoch
/// after epoch in the regions' order (`D₁` entries on `2^(−16)`); `OUT/dims.tsv` names `D₁`. On the host's threads; the state is read,
/// never written.
///
/// [measurement] With `links`, every link of the level's own equation is written
/// beside them ([`holonics_engine::field::Constitution::level_links`]), place after place and epoch after epoch in the regions' order:
/// `phase.i64` (`H` a place, on `2^(−30)`), `read.i32` (the place's read at the split, `D₀` on `2^(−16)`), `moment.i64` (`H D₀` an epoch),
/// `restricted.i64` (`D₁` an epoch, before the level's ticks), `prolonged.i64` (`D₀` a place) and `covector.i64` (`D₀` a place on
/// `2^(−24)`, what the region's reverse holds at the level's locus); `dims.tsv` then names `H` and `D₀` too.
pub fn read_level(args: &[String]) -> Result<()> {
    let usage = "read-level UNITS UNITS_SHA KEYS KEYS_SHA CODEC CODEC_SHA FORMS FORMS_SHA STATE STATE_SHA OUT [links]";
    let links = match args.len() {
        12 => false,
        13 if args[12] == "links" => true,
        _ => return Err(usage.into()),
    };
    let started = std::time::Instant::now();
    refuse_variables("read-level")?;
    let units = units_of(&args[1], &args[2])?;
    let _keys = pinned_read(&args[3], &args[4], READ_BUDGET as usize)?;
    let codec = Codec::from_text(&String::from_utf8(pinned_read(&args[5], &args[6], READ_BUDGET as usize)?)?, units)?;
    let table = String::from_utf8(pinned_read(&args[7], &args[8], READ_BUDGET as usize)?)?;
    let learner = Learner::from_text(std::str::from_utf8(&pinned_read(&args[9], &args[10], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
    let out = Path::new(&args[11]);
    let unescape = |t: &str| t.replace("\\n", "\n");
    let mut work: Vec<(String, OwnedRegion)> = Vec::new();
    for line in table.lines() {
        let w: Vec<&str> = line.split('\t').collect();
        if w.len() < 3 {
            return Err("a level row that is not label, prompt and run".into());
        }
        let (p, r) = (codec.encode(unescape(w[1]).as_bytes())?, codec.encode(unescape(w[2]).as_bytes())?);
        let mut classes = p.clone();
        classes.extend_from_slice(&r);
        let mut open = vec![false; classes.len()];
        open[p.len()..].fill(true);
        work.push((w[0].to_string(), OwnedRegion::plain(classes, open)));
    }
    std::fs::create_dir(out)?;
    let create = |name: &str| -> Result<std::io::BufWriter<std::fs::File>> { Ok(std::io::BufWriter::new(std::fs::OpenOptions::new().write(true).create_new(true).open(out.join(name))?)) };
    let (mut lines, mut coarse) = (create("level.tsv")?, create("coarse.i32")?);
    let mut link_files = if links { Some((create("phase.i64")?, create("read.i32")?, create("moment.i64")?, create("restricted.i64")?, create("prolonged.i64")?, create("covector.i64")?)) } else { None };
    let (mut width, mut harmonics, mut fine) = (0usize, 0usize, 0usize);
    // Regions in blocks, so that what is held before it is written stays bounded; rows in the table's order.
    for block in work.chunks(2048) {
        let traces: Vec<_> = block
            .par_iter()
            .map(|(_, region)| if links { learner.field.level_links(&view_of(region)) } else { learner.field.level_trace(&view_of(region)) }.map_err(|e| e.to_string()))
            .collect();
        for ((label, region), trace) in block.iter().zip(traces) {
            let t = trace?.ok_or("a field without a level")?;
            let (sites, epochs) = (region.classes.len(), t.anchors.len().max(1));
            width = t.coarse_read.len() / epochs;
            let list = |v: &mut dyn Iterator<Item = String>| v.collect::<Vec<_>>().join(",");
            writeln!(lines, "{label}\t{sites}\t{}\t{}", list(&mut t.anchors.iter().map(usize::to_string)), list(&mut t.news.iter().map(i64::to_string)))?;
            for v in &t.coarse_read {
                coarse.write_all(&v.to_le_bytes())?;
            }
            if let Some((phase, read, moment, restricted, prolonged, covector)) = link_files.as_mut() {
                harmonics = t.phase.len() / sites;
                fine = t.read.len() / sites;
                if t.covector.len() != sites * fine || t.prolonged.len() != sites * fine || t.moment.len() != epochs * harmonics * fine || t.restricted.len() != epochs * width {
                    return Err("a level's links of another shape than its region".into());
                }
                for v in &t.phase {
                    phase.write_all(&v.to_le_bytes())?;
                }
                for v in &t.read {
                    read.write_all(&v.to_le_bytes())?;
                }
                for v in &t.moment {
                    moment.write_all(&v.to_le_bytes())?;
                }
                for v in &t.restricted {
                    restricted.write_all(&v.to_le_bytes())?;
                }
                for v in &t.prolonged {
                    prolonged.write_all(&v.to_le_bytes())?;
                }
                for v in &t.covector {
                    covector.write_all(&v.to_le_bytes())?;
                }
            }
        }
    }
    lines.flush()?;
    coarse.flush()?;
    if let Some((mut a, mut b, mut c, mut d, mut e, mut f)) = link_files {
        a.flush()?;
        b.flush()?;
        c.flush()?;
        d.flush()?;
        e.flush()?;
        f.flush()?;
    }
    write_new(&out.join("dims.tsv"), if links { format!("coarse\t{width}\nharmonics\t{harmonics}\nfine\t{fine}\n") } else { format!("coarse\t{width}\n") }.as_bytes())?;
    println!("LEVEL_DONE regions={} links={links} threads={} ms={}", work.len(), rayon::current_num_threads(), started.elapsed().as_millis());
    Ok(())
}

/// [measurement] `read-strand-cut ... OUT moments`: each open place's retarded
/// cavity moment `[n][2M]` (`OUT/moments.i64`, rows in the table's order) and each mode's ring period (`OUT/periods.tsv`), with `OUT/dims.tsv`
/// naming `M` ([`holonics_engine::field::Constitution::strand_open_moments`]). The moments are the known stream's alone, so `past` does not
/// enter. On the host's threads; the state is read, never written. The directory is private.
fn read_strand_moments(args: &[String]) -> Result<()> {
    let started = std::time::Instant::now();
    refuse_variables("read-strand-cut")?;
    let units = units_of(&args[1], &args[2])?;
    let _keys = pinned_read(&args[3], &args[4], READ_BUDGET as usize)?;
    let codec = Codec::from_text(&String::from_utf8(pinned_read(&args[5], &args[6], READ_BUDGET as usize)?)?, units)?;
    let table = String::from_utf8(pinned_read(&args[7], &args[8], READ_BUDGET as usize)?)?;
    let learner = Learner::from_text(std::str::from_utf8(&pinned_read(&args[9], &args[10], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
    let out = Path::new(&args[11]);
    if out.exists() {
        return Err(format!("{} exists", out.display()).into());
    }
    let unescape = |t: &str| t.replace("\\n", "\n");
    let mut rows: Vec<Vec<usize>> = Vec::new();
    for line in table.lines() {
        let w: Vec<&str> = line.split('\t').collect();
        let [_, known, next] = w[..] else { return Err("a row that is not its label, its known text and its next symbol".into()) };
        let mut classes = codec.encode(unescape(known).as_bytes())?;
        classes.extend(codec.encode(unescape(next).as_bytes())?.into_iter().take(1));
        rows.push(classes);
    }
    let field = &learner.field;
    let read: Vec<(Vec<i64>, Vec<usize>)> = rows.par_iter().map(|classes| field.strand_open_moments(classes).map_err(|e| e.to_string())).collect::<std::result::Result<_, _>>()?;
    std::fs::create_dir_all(out)?;
    let bytes: Vec<u8> = read.iter().flat_map(|(m, _)| m.iter().flat_map(|v| v.to_le_bytes())).collect();
    write_new(&out.join("moments.i64"), &bytes)?;
    let periods = read.first().map(|(_, p)| p.clone()).unwrap_or_default();
    write_new(&out.join("periods.tsv"), periods.iter().map(|p| format!("{p}\n")).collect::<String>().as_bytes())?;
    write_new(&out.join("dims.tsv"), format!("modes\t{}\n", periods.len()).as_bytes())?;
    println!("STRAND_MOMENTS rows={} places={} modes={} ms={}", rows.len(), rows.iter().map(Vec::len).sum::<usize>(), periods.len(), started.elapsed().as_millis());
    Ok(())
}

/// [measurement] `read-strand-cut UNITS UNITS_SHA KEYS KEYS_SHA CODEC CODEC_SHA ROWS
/// ROWS_SHA STATE STATE_SHA OUT [past] [links] [face]`: **which epoch each place of a strand reads, written out for a ruler**. Each row of `ROWS`
/// (`read-far`'s table, as [`read_strand_states`] reads it) is read whole as a passage by two streams; `OUT/cut.tsv` takes a line a row:
/// its index, its places, the known stream's anchors, and the epoch each open place reads (`-` where it reads none), comma-separated;
/// `OUT/powers.tsv` a line a site (`row`, `site` of the `2n`, the squared length of the row the level added there, of the state it was
/// added to; [`holonics_engine::field::Constitution::strand_cut_read`]). With `links`, the level link by link
/// ([`holonics_engine::field::Constitution::strand_level_links`]): `OUT/restricted.i64` and `OUT/coarse.i32` each epoch's restricted state
/// before the level's ticks and its read after them (`D₁` an epoch, epochs in the cut's order), `OUT/row.i32` and `OUT/joined.i32` each
/// open place's added row and the state it made (`D₀` a place, lane charts on `2^(−16)`), `OUT/lambda.i64` the covector the reverse
/// holds at that state (`D₀` a place on `2^(−24)`), and `OUT/dims.tsv` names `D₀` and `D₁`. On the host's threads; the state is read, never written. The directory
/// is private: its rows are the passage's places.
pub fn read_strand_cut(args: &[String]) -> Result<()> {
    let words: Vec<&str> = args.iter().skip(12).map(String::as_str).collect();
    // `past face`: each open place's code at the level's own face beside the cut (`OUT/face.tsv`).
    let face = words.last() == Some(&"face");
    let words: Vec<&str> = if face { words[..words.len() - 1].to_vec() } else { words };
    let (past, links) = match words[..] {
        [] => (false, false),
        ["past"] => (true, false),
        ["links"] => (false, true),
        ["past", "links"] => (true, true),
        ["moments"] => {
            return read_strand_moments(args);
        }
        _ => return Err("read-strand-cut UNITS UNITS_SHA KEYS KEYS_SHA CODEC CODEC_SHA ROWS ROWS_SHA STATE STATE_SHA OUT [past] [links]".into()),
    };
    if args.len() < 12 {
        return Err("read-strand-cut UNITS UNITS_SHA KEYS KEYS_SHA CODEC CODEC_SHA ROWS ROWS_SHA STATE STATE_SHA OUT [past] [links]".into());
    }
    let started = std::time::Instant::now();
    refuse_variables("read-strand-cut")?;
    let units = units_of(&args[1], &args[2])?;
    let _keys = pinned_read(&args[3], &args[4], READ_BUDGET as usize)?;
    let codec = Codec::from_text(&String::from_utf8(pinned_read(&args[5], &args[6], READ_BUDGET as usize)?)?, units)?;
    let table = String::from_utf8(pinned_read(&args[7], &args[8], READ_BUDGET as usize)?)?;
    let learner = Learner::from_text(std::str::from_utf8(&pinned_read(&args[9], &args[10], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
    if learner.field.declaration.alphabet != codec.alphabet() {
        return Err("a state whose alphabet is not its codec's".into());
    }
    let out = Path::new(&args[11]);
    if out.exists() {
        return Err(format!("{} exists", out.display()).into());
    }
    let mut rows: Vec<Vec<usize>> = Vec::new();
    for line in table.lines() {
        let w: Vec<&str> = line.split('\t').collect();
        let [_, known, next] = w[..] else { return Err("a row that is not its label, its known text and its next symbol".into()) };
        let mut classes = codec.encode(&row_octets(known)?)?;
        classes.extend(codec.encode(&row_octets(next)?)?.into_iter().take(1));
        if classes.len() < 2 {
            return Err("a row of fewer than two places".into());
        }
        rows.push(classes);
    }
    let field = &learner.field;
    #[allow(clippy::type_complexity)]
    let cuts: Vec<(Vec<usize>, Vec<Option<usize>>, Vec<(u128, u128)>)> = rows
        .par_iter()
        .map(|classes| field.strand_cut_read(classes, past).map_err(|e| e.to_string()).and_then(|c| c.ok_or_else(|| "a field whose level does not hear a strand".to_string())))
        .collect::<std::result::Result<_, _>>()?;
    std::fs::create_dir_all(out)?;
    let list = |v: &mut dyn Iterator<Item = String>| v.collect::<Vec<_>>().join(",");
    let (mut lines, mut powers) = (String::new(), String::new());
    for (r, (classes, (anchors, source, p))) in rows.iter().zip(&cuts).enumerate() {
        let n = classes.len();
        lines.push_str(&format!("{r}\t{n}\t{}\t{}\n", list(&mut anchors.iter().map(usize::to_string)), list(&mut source[n..].iter().map(|s| s.map_or("-".to_string(), |j| j.to_string())))));
        for (site, (row, state)) in p.iter().enumerate() {
            powers.push_str(&format!("{r}\t{site}\t{row}\t{state}\n"));
        }
    }
    write_new(&out.join("cut.tsv"), lines.as_bytes())?;
    write_new(&out.join("powers.tsv"), powers.as_bytes())?;
    if face {
        // The level read at its own face: each open place
        // that reads an epoch, its site of the `2n`, its symbol's code at the prolonged row alone and from the row at rest, the level's
        // mean row (on `2^(−20)` bits), on a copy of the field with the receipt's read set; the state is the same.
        let mut faced = learner.field.clone();
        if let Some(sc) = faced.scale.as_deref_mut() {
            sc.receipt = true;
        }
        // The row at rest is the level's standing state: the mean of
        // its compared rows over every passage of the table, summed whole and divided once.
        #[allow(clippy::type_complexity)]
        let sums: Vec<(Vec<i128>, usize)> = rows
            .par_iter()
            .map(|classes| faced.strand_level_rows(classes, past).map_err(|e| e.to_string()).and_then(|c| c.ok_or_else(|| "a field whose level does not hear a strand".to_string())))
            .collect::<std::result::Result<_, _>>()?;
        let dw = faced.declaration.width;
        let count: usize = sums.iter().map(|(_, k)| k).sum();
        let mut mean = vec![0i128; dw];
        for (sum, _) in &sums {
            for (m, &v) in mean.iter_mut().zip(sum) {
                *m += v;
            }
        }
        let mean: Vec<i64> = mean.iter().map(|&v| i64::try_from(holonics_engine::field::div_nearest(v, count.max(1) as i128)).map_err(|_| "a mean row outgrew its carrier".to_string())).collect::<std::result::Result<_, _>>()?;
        #[allow(clippy::type_complexity)]
        let read: Vec<Vec<(usize, i64, i64)>> = rows
            .par_iter()
            .map(|classes| faced.strand_level_face(classes, past, Some(&mean)).map_err(|e| e.to_string()).and_then(|c| c.map(|(_, _, f)| f).ok_or_else(|| "a field whose level does not hear a strand".to_string())))
            .collect::<std::result::Result<_, _>>()?;
        let mut text = String::new();
        for (r, f) in read.iter().enumerate() {
            for (site, code, rest) in f {
                text.push_str(&format!("{r}\t{site}\t{code}\t{rest}\n"));
            }
        }
        write_new(&out.join("face.tsv"), text.as_bytes())?;
    }
    if links {
        // Each epoch's restricted state and its read after the level's ticks, and each open place's row and the
        // state it made, row after row in the table's order.
        #[allow(clippy::type_complexity)]
        let traced: Vec<(Vec<i64>, Vec<i32>, Vec<i32>, Vec<i32>, Vec<i64>)> = rows
            .par_iter()
            .map(|classes| field.strand_level_links(classes, past).map_err(|e| e.to_string()).and_then(|c| c.ok_or_else(|| "a field whose level does not hear a strand".to_string())))
            .collect::<std::result::Result<_, _>>()?;
        let mut files: Vec<Vec<u8>> = vec![Vec::new(); 5];
        for (restricted, coarse, row, joined, locus) in &traced {
            files[4].extend(locus.iter().flat_map(|v| v.to_le_bytes()));
            files[0].extend(restricted.iter().flat_map(|v| v.to_le_bytes()));
            files[1].extend(coarse.iter().flat_map(|v| v.to_le_bytes()));
            files[2].extend(row.iter().flat_map(|v| v.to_le_bytes()));
            files[3].extend(joined.iter().flat_map(|v| v.to_le_bytes()));
        }
        for (name, bytes) in ["restricted.i64", "coarse.i32", "row.i32", "joined.i32", "lambda.i64"].iter().zip(&files) {
            write_new(&out.join(name), bytes)?;
        }
        // What the restriction reads and sums: each known site's read at the split, each epoch's harmonics of
        // its places' reads and each known site's harmonics of its news phase, row after row in the table's order (`known.i32`,
        // `moment.i64`, `harmonics.i64`), and the encoding's rows (`enc.i32`).
        #[allow(clippy::type_complexity)]
        let summed: Vec<(Vec<usize>, Vec<i32>, Vec<i64>, Vec<i64>, Vec<i64>, Vec<i64>)> = rows
            .par_iter()
            .map(|classes| field.strand_level_moment(classes, past).map_err(|e| e.to_string()).and_then(|c| c.ok_or_else(|| "a field whose level does not hear a strand".to_string())))
            .collect::<std::result::Result<_, _>>()?;
        let (mut known, mut moment, mut phases, mut clock, mut open_phases) = (Vec::new(), Vec::new(), Vec::new(), Vec::new(), Vec::new());
        for (_, read, m, hk, tau, oh) in &summed {
            open_phases.extend(oh.iter().flat_map(|v| v.to_le_bytes()));
            known.extend(read.iter().flat_map(|v| v.to_le_bytes()));
            moment.extend(m.iter().flat_map(|v| v.to_le_bytes()));
            phases.extend(hk.iter().flat_map(|v| v.to_le_bytes()));
            clock.extend(tau.iter().flat_map(|v| v.to_le_bytes()));
        }
        write_new(&out.join("tau.i64"), &clock)?;
        // Each open place's harmonics of its news phase (`[n][H]` on `2^(−30)`), the phase the prolongation reads it at.
        write_new(&out.join("open_harmonics.i64"), &open_phases)?;
        write_new(&out.join("known.i32"), &known)?;
        write_new(&out.join("moment.i64"), &moment)?;
        write_new(&out.join("harmonics.i64"), &phases)?;
        // Each symbol's encoding row `E(u)` (`[A][D₀]` on the material's grain), the term the formal thread's strand face sums.
        let (l, dw) = (field.layout(), field.declaration.width);
        let enc: Vec<u8> = field.theta[l.enc..l.enc + field.declaration.alphabet * dw].iter().flat_map(|v| v.to_le_bytes()).collect();
        write_new(&out.join("enc.i32"), &enc)?;
        let coarse_width = field.scale.as_deref().map_or(0, |s| s.coarse.declaration.width);
        let harmonics = field.scale.as_deref().map_or(0, |s| s.harmonics);
        write_new(&out.join("dims.tsv"), format!("read\t{}\ncoarse\t{coarse_width}\nharmonics\t{harmonics}\n", field.declaration.width).as_bytes())?;
    }
    println!("STRAND_CUT rows={} places={} past={past} ms={}", rows.len(), rows.iter().map(Vec::len).sum::<usize>(), started.elapsed().as_millis());
    Ok(())
}

/// [definition] `found-chart UNITS UNITS_SHA CODEC CODEC_SHA ROWS ROWS_SHA STATE STATE_SHA LEVELS CIRCLES
/// HELD_FROM OUT`: **the state whose last `CIRCLES` circles are read through the levels' chart, founded by one tension read.** `LEVELS`
/// is the boundary codec's level line, its octets in order (`c0,c1,f5,…`); each level's class takes the chart value of its place on the
/// line, centred (`χ = (2i − (L − 1)) 2^15`, half a level a grain), every other class zero. The columns are founded at zero, the tension
/// at them read over `ROWS` (each row its known text and its next symbol, as `read-reach` reads them) from the places before `HELD_FROM`,
/// and the columns set along the tension's descent to the point the rows' code from `HELD_FROM` on is least: a golden-section search of
/// the largest column's size from zero to four levels a unit of charge, twelve evaluations. No section is trained. Every other line of
/// the state is kept (the founded learner's, [`holonics_engine::field::Learner::with_chart`]). Why: the bank read through free rows
/// carried no period (GUESS_B3) where a ruler read through the level's chart, founded by one tension read, held it within 4% (#1314).
pub fn found_chart(args: &[String]) -> Result<()> {
    // With `size=N` after OUT the columns are set at that size along the tension and no search runs: a parity's
    // state, its columns off zero (a ruler's founding, never the line's).
    let given: Option<i64> = match args.get(13).and_then(|w| w.strip_prefix("size=")) {
        Some(n) => Some(n.parse()?),
        None => None,
    };
    if args.len() != 13 && !(args.len() == 14 && given.is_some()) {
        return Err("found-chart UNITS UNITS_SHA CODEC CODEC_SHA ROWS ROWS_SHA STATE STATE_SHA LEVELS CIRCLES HELD_FROM OUT [size=N]".into());
    }
    let started = std::time::Instant::now();
    let units = units_of(&args[1], &args[2])?;
    let codec = Codec::from_text(&String::from_utf8(pinned_read(&args[3], &args[4], READ_BUDGET as usize)?)?, units)?;
    let table = String::from_utf8(pinned_read(&args[5], &args[6], READ_BUDGET as usize)?)?;
    let learner = Learner::from_text(std::str::from_utf8(&pinned_read(&args[7], &args[8], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
    let levels: Vec<u8> = args[9].split(',').map(|h| u8::from_str_radix(h, 16).map_err(|e| e.to_string())).collect::<std::result::Result<_, _>>()?;
    let (circles, held_from): (usize, usize) = (args[10].parse()?, args[11].parse()?);
    let out = Path::new(&args[12]);
    if out.exists() {
        return Err(format!("{} exists", out.display()).into());
    }
    // The chart is the level's place and its square: `χ_1 = u 2^15`, `χ_2 = −u² 2^15 / (L − 1)`, `u = 2i − (L − 1)`
    // (half a level a grain), so the bank sets a centre (`s_1/s_2`) and a sharpness (`s_2`) on the line: a peak at the level the cycle
    // returns to. The first run's line alone (J = 1) could only tilt her face toward the line's ends: every step along its tension
    // raised the held code (157, 255, 413 against 0).
    let alphabet = learner.field.declaration.alphabet;
    let lc = levels.len() as i64;
    let width = 2usize;
    let mut chi = vec![0i32; alphabet * width];
    for (i, &o) in levels.iter().enumerate() {
        let cls = codec.encode(&[o])?;
        let [c] = cls[..] else { return Err("a level octet the codec does not read as one class".into()) };
        let u = 2 * i as i64 - (lc - 1);
        chi[c * width] = i32::try_from(u << (holonics_engine::field::FACE_BITS - 1)).map_err(|_| "a chart value past its word")?;
        chi[c * width + 1] = i32::try_from(-((u * u) << (holonics_engine::field::FACE_BITS - 1)) / (lc - 1).max(1)).map_err(|_| "a chart value past its word")?;
    }
    let rows = facet_rows(&codec, &table)?;
    let (past, second) = learner.pass.as_ref().map_or((true, false), |p| (p.past, p.second));
    let founded = learner.with_chart(circles, width, chi).map_err(|e| e.to_string())?;
    let g = founded.field.chart_tension(&rows, held_from, past, second).map_err(|e| e.to_string())?;
    println!("FOUND_CHART_TENSION ms={}", started.elapsed().as_millis());
    let top = g.iter().map(|v| v.unsigned_abs()).max().unwrap_or(0);
    if top == 0 {
        return Err("a chart whose tension is zero at every column".into());
    }
    // the columns along the descent at size `size` (the largest column's, on 2^-16)
    let at_size = |size: i64| -> Result<Learner> {
        let mut l = founded.clone();
        let c = l.field.chart.as_mut().ok_or("no chart")?;
        for (wk, &gk) in c.w.iter_mut().zip(&g) {
            *wk = i32::try_from(holonics_engine::field::div_nearest(-gk * i128::from(size), top as i128)).map_err(|_| "a column past its word")?;
        }
        Ok(l)
    };
    let code_at = |size: i64| -> Result<i64> {
        let c = at_size(size)?.field.strand_code_from(&rows, held_from, past, second).map_err(|e| e.to_string())?;
        println!("FOUND_CHART_EVAL size={size} code={c} ms={}", started.elapsed().as_millis());
        Ok(c)
    };
    if let Some(size) = given {
        let written = at_size(size)?.to_text();
        write_new(out, written.as_bytes())?;
        println!("FOUND_CHART circles={circles} size={size} given ms={}", started.elapsed().as_millis());
        return Ok(());
    }
    let base = code_at(0)?;
    // The search's range read from the bank and the chart, never set by hand: the size at which the chart's term
    // can move a symbol's logit by the line's own entropy (log2 of its levels, in bits) at the bank's largest charge,
    // size_hi = log2(L) 2^16 2^16 2^16 / (max|chi| B max|Q|). (A first run searched to four levels a unit of charge, where the code
    // stood 26 times its founding's at the first point, and was stopped.)
    let qtop = founded.field.chart_charge_top(&rows, past, second).map_err(|e| e.to_string())?;
    let chi_top = founded.field.chart.as_ref().map_or(1, |c| c.chi.iter().map(|v| i64::from(v.unsigned_abs())).max().unwrap_or(1)).max(1);
    let entropy_bits = (64 - (levels.len() as u64).leading_zeros()) as i128; // the levels' count in bits, rounded up
    let hi_size = ((entropy_bits << (3 * holonics_engine::field::FACE_BITS)) / (i128::from(chi_top) * circles as i128 * i128::from(qtop.max(1)))).clamp(1, i128::from(i32::MAX)) as i64;
    println!("FOUND_CHART_RANGE charge_top={qtop} chi_top={chi_top} size_hi={hi_size} ms={}", started.elapsed().as_millis());
    let (mut lo, mut hi) = (0i64, hi_size);
    let phi = |a: i64, b: i64| -> (i64, i64) { let d = (b - a) * 382 / 1000; (a + d, b - d) };
    let (mut x1, mut x2) = phi(lo, hi);
    let (mut f1, mut f2) = (code_at(x1)?, code_at(x2)?);
    for _ in 0..10 {
        if f1 <= f2 {
            hi = x2;
            (x2, f2) = (x1, f1);
            x1 = lo + (hi - lo) * 382 / 1000;
            f1 = code_at(x1)?;
        } else {
            lo = x1;
            (x1, f1) = (x2, f2);
            x2 = hi - (hi - lo) * 382 / 1000;
            f2 = code_at(x2)?;
        }
    }
    let (size, best) = if f1 <= f2 { (x1, f1) } else { (x2, f2) };
    let (size, best) = if best < base { (size, best) } else { (0, base) };
    let written = at_size(size)?.to_text();
    if Learner::from_text(&written).map_err(|e| e.to_string())?.to_text() != written {
        return Err("a learner that does not read back as itself".into());
    }
    write_new(out, written.as_bytes())?;
    println!("FOUND_CHART circles={circles} levels={} rows={} held_from={held_from} tension_top={top} size={size} code_at_zero={base} code_founded={best} ms={}", levels.len(), rows.len(), started.elapsed().as_millis());
    Ok(())
}

/// [measurement] **The chart's tension at every symbol**: `read-chart-tension
/// UNITS UNITS_SHA CODEC CODEC_SHA ROWS ROWS_SHA STATE STATE_SHA CIRCLES HELD_FROM OUT`. The chart is founded at the identity (one column
/// a symbol, so its columns are the whole readout from the field's last `CIRCLES` circles to the face), and the columns' tension is read
/// four ways from one pass a row: over every row's places before `HELD_FROM` and from it on, and over the even and the odd rows whole. OUT holds the four
/// `[B][2][A]` tensions, one a line after its name. A facet that the machine grows is located from such a tension (its symbol side and its
/// circle side together); a ruler reads whether the facet located on one part presses on the other (`tools/chart_facet_ruler.py`).
pub fn read_chart_tension(args: &[String]) -> Result<()> {
    if args.len() != 12 {
        return Err("read-chart-tension UNITS UNITS_SHA CODEC CODEC_SHA ROWS ROWS_SHA STATE STATE_SHA CIRCLES HELD_FROM OUT".into());
    }
    let started = std::time::Instant::now();
    let units = units_of(&args[1], &args[2])?;
    let codec = Codec::from_text(&String::from_utf8(pinned_read(&args[3], &args[4], READ_BUDGET as usize)?)?, units)?;
    let table = String::from_utf8(pinned_read(&args[5], &args[6], READ_BUDGET as usize)?)?;
    let learner = Learner::from_text(std::str::from_utf8(&pinned_read(&args[7], &args[8], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
    let (circles, held_from): (usize, usize) = (args[9].parse()?, args[10].parse()?);
    let out = Path::new(&args[11]);
    if out.exists() {
        return Err(format!("{} exists", out.display()).into());
    }
    let alphabet = learner.field.declaration.alphabet;
    let mut chi = vec![0i32; alphabet * alphabet];
    for a in 0..alphabet {
        chi[a * alphabet + a] = 1 << holonics_engine::field::FACE_BITS;
    }
    let rows = facet_rows(&codec, &table)?;
    let (past, second) = learner.pass.as_ref().map_or((true, false), |p| (p.past, p.second));
    let founded = learner.with_chart(circles, alphabet, chi).map_err(|e| e.to_string())?;
    let parts = founded.field.chart_tension_split(&rows, held_from, past, second).map_err(|e| e.to_string())?;
    println!("READ_CHART_TENSION rows={} ms={}", rows.len(), started.elapsed().as_millis());
    // the columns' tension alone (the split carries the read bias's after it)
    let len = parts.first().map_or(0, |p| p.0.len() - alphabet);
    let sum = |keep: &dyn Fn(usize) -> bool, early: bool, late: bool| -> Vec<i128> {
        let mut g = vec![0i128; len];
        for (_, (b, f)) in parts.iter().enumerate().filter(|(i, _)| keep(*i)) {
            for k in 0..len {
                g[k] += if early { b[k] } else { 0 } + if late { f[k] } else { 0 };
            }
        }
        g
    };
    let mut text = format!("circles {circles} alphabet {alphabet} rows {} held_from {held_from}\n", rows.len());
    for (name, g) in [
        ("before", sum(&|_| true, true, false)),
        ("from", sum(&|_| true, false, true)),
        ("evens", sum(&|i| i % 2 == 0, true, true)),
        ("odds", sum(&|i| i % 2 == 1, true, true)),
    ] {
        text.push_str(name);
        for v in g {
            text.push(' ');
            text.push_str(&v.to_string());
        }
        text.push('\n');
    }
    write_new(out, text.as_bytes())?;
    println!("READ_CHART_TENSION_DONE ms={}", started.elapsed().as_millis());
    Ok(())
}

/// The integer square root (`⌊√x⌋`), Newton's from above.
fn isqrt(x: u128) -> u128 {
    if x < 2 {
        return x;
    }
    let mut r = 1u128 << (x.ilog2() / 2 + 1);
    loop {
        let next = (r + x / r) / 2;
        if next >= r {
            return r;
        }
        r = next;
    }
}

/// `M = K̃ᵀ K̃` over the symbols (`[A][A]`), `K̃` `[P][A]` row-major.
fn gram(k: &[i128], parts: usize, a: usize) -> Vec<i128> {
    let mut m = vec![0i128; a * a];
    for p in 0..parts {
        let row = &k[p * a..(p + 1) * a];
        for i in 0..a {
            if row[i] == 0 {
                continue;
            }
            for j in 0..a {
                m[i * a + j] += row[i] * row[j];
            }
        }
    }
    m
}

/// The leading `count` eigenvectors of a symmetric `M` (`[n][n]`, nonnegative definite) by power iteration with deflation, each on
/// the moves' grain (`2^30`) at its largest entry, with each one's Rayleigh quotient. Each starts from `M`'s row of its largest
/// diagonal entry (a vector in `M`'s range) and iterates until no coordinate moves by more than one grain in a turn, up to eight turns
/// a coordinate (a Rayleigh quotient read at the grain can stand still for a turn while the vector still moves, which deflated a facet
/// half found on December 1); a facet `keep` refuses ends the list.
fn facets_of(mut m: Vec<i128>, n: usize, count: usize, keep: &dyn Fn(&[i128]) -> bool) -> Vec<(Vec<i128>, i128)> {
    let unit: i128 = 1 << holonics_engine::width::MOVE_BITS;
    let normed = |y: &[i128]| -> Option<Vec<i128>> {
        let top = y.iter().map(|v| v.unsigned_abs()).max().unwrap_or(0);
        (top > 0).then(|| y.iter().map(|&v| crate::ruler::tension::nearest(v * unit, top as i128)).collect())
    };
    let rayleigh = |m: &[i128], u: &[i128]| -> i128 {
        let uu: i128 = u.iter().map(|v| v * v).sum::<i128>() >> holonics_engine::width::MOVE_BITS;
        let mu: i128 = (0..n).map(|i| u[i] * (0..n).map(|j| m[i * n + j] * u[j] >> holonics_engine::width::MOVE_BITS).sum::<i128>()).sum::<i128>();
        if uu > 0 { mu / uu } else { 0 }
    };
    let mut out = Vec::new();
    for _ in 0..count {
        let Some(i0) = (0..n).filter(|&i| m[i * n + i] > 0).max_by_key(|&i| m[i * n + i]) else { break };
        let Some(mut u) = normed(&m[i0 * n..(i0 + 1) * n]) else { break };
        let mut lambda = rayleigh(&m, &u);
        for _ in 0..8 * n {
            let y: Vec<i128> = (0..n).map(|i| (0..n).map(|j| m[i * n + j] * u[j]).sum::<i128>()).collect();
            let Some(next) = normed(&y) else { break };
            // still at the grain: no coordinate moved by more than the grain's rounding of one turn
            let still = next.iter().zip(&u).all(|(a, b)| (a - b).abs() <= 1);
            u = next;
            lambda = lambda.max(rayleigh(&m, &u));
            if still {
                break;
            }
        }
        let uu: i128 = u.iter().map(|v| v * v).sum::<i128>() >> holonics_engine::width::MOVE_BITS;
        if uu == 0 || lambda <= 0 || !keep(&u) {
            break;
        }
        // deflation: M ← M − λ u uᵀ / |u|²
        for i in 0..n {
            for j in 0..n {
                m[i * n + j] -= crate::ruler::tension::nearest(lambda * ((u[i] * u[j]) >> holonics_engine::width::MOVE_BITS), uu);
            }
        }
        out.push((u, lambda));
    }
    out
}

fn nearest(x: i128, k: i128) -> i128 {
    holonics_engine::field::div_nearest(x, k)
}

/// The rows a facet's tension and readings are taken over: each line its label, its known text and its next symbol.
fn facet_rows(codec: &Codec, table: &str) -> Result<Vec<Vec<usize>>> {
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
    Ok(rows)
}

/// `read-held-facets UNITS UNITS_SHA CODEC CODEC_SHA ROWS ROWS_SHA STATE STATE_SHA n=PLACES`: what each facet a state holds removes now,
/// the rows' code with it against the code with its columns at zero (its read and its drive both gone), beside the upkeep of its
/// coordinates over the places until the next grip. A reading: the state's bytes are the same after it, and no step waits on it.
pub fn read_held_facets(args: &[String]) -> Result<()> {
    let horizon: u128 = match args.get(9).and_then(|w| w.strip_prefix("n=")) {
        Some(n) => n.parse()?,
        None => 0,
    };
    if args.len() != 10 || horizon < 2 {
        return Err("read-held-facets UNITS UNITS_SHA CODEC CODEC_SHA ROWS ROWS_SHA STATE STATE_SHA n=PLACES".into());
    }
    let started = std::time::Instant::now();
    let units = units_of(&args[1], &args[2])?;
    let codec = Codec::from_text(&String::from_utf8(pinned_read(&args[3], &args[4], READ_BUDGET as usize)?)?, units)?;
    let table = String::from_utf8(pinned_read(&args[5], &args[6], READ_BUDGET as usize)?)?;
    let learner = Learner::from_text(std::str::from_utf8(&pinned_read(&args[7], &args[8], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
    let (circles, held_width) = learner.field.chart.as_ref().map(|c| (c.circles, c.width)).ok_or("a state that holds no facet")?;
    let alphabet = learner.field.declaration.alphabet;
    let rows = facet_rows(&codec, &table)?;
    let (past, second) = learner.pass.as_ref().map_or((true, false), |p| (p.past, p.second));
    // each held facet's removal now: the rows' code with it and with its columns at zero (its read and its drive both gone)
    {
        let with: i64 = learner.field.strand_code_from(&rows, 1, past, second).map_err(|e| e.to_string())?;
        let places: u64 = rows.iter().map(|r| r.len().saturating_sub(1) as u64).sum();
        let coords = (alphabet + 2 * circles) as u128;
        let n_places = places.max(1) as u128;
        for f in 0..held_width {
            let mut without = learner.clone();
            let c = without.field.chart.as_mut().ok_or("no chart")?;
            let width = c.width;
            for kp in 0..2 * circles {
                c.w[kp * width + f] = 0;
            }
            let code: i64 = without.field.strand_code_from(&rows, 1, past, second).map_err(|e| e.to_string())?;
            // bits a place on 2^-24 (the code on 2^-20), against the coordinates' upkeep alone (no choice: it is held)
            let removes = ((i128::from(code - with)) << (holonics_engine::field::COVECTOR_BITS - holonics_engine::field::READ_BITS)) / n_places as i128;
            let upkeep = ((coords * u128::from(horizon.ilog2())) << holonics_engine::field::COVECTOR_BITS) / (2 * horizon);
            // a held facet is never retired by a ledger: what it removes now is read and reported, and it
            // stays; it settles toward dormancy by what it meets, never by a test
            println!("HELD_FACET {f} removes={removes} upkeep={upkeep} (bits a place on 2^-24, a reading) kept ms={}", started.elapsed().as_millis());
        }
    }
    Ok(())
}

/// [definition] **Her facets founded from her own tension** (`found-facets UNITS
/// UNITS_SHA CODEC CODEC_SHA ROWS ROWS_SHA STATE STATE_SHA CIRCLES OUT`): the pool founding (atlas `contact.pool-founding`,
/// `contact.tension-founds-face`) run on the machine's own state. The pool is her last `CIRCLES` circles' charges (`all` for every
/// circle she holds), each part about its mean and in its own unit (the root of its mean square about that mean over the rows' open
/// places); the remainder is her face's covector, the mutual loss, after the face that reads every place alike (its read bias), so a
/// facet is no offset the bias already carries. The tension `K` (`[2B][A]`) between them is read at the identity chart over the even and the odd rows apart. A facet is a
/// leading direction of `K̃ᵀK̃` over the symbols (its symbol side `u`; its circle side `K̃u`), located on one half and kept while it
/// presses the same way on the other (`(K̃_even u)·(K̃_odd u) > 0`, both halves' facets read so): its coherence over the material. The founded
/// chart holds the facets of the whole `K` up to that count, each symbol side at one at its largest entry, its columns at zero, so every
/// face is the state's before it, bit for bit, and deposition folds both sides from the first section. Refused where no facet presses on
/// both halves.
pub fn found_facets(args: &[String]) -> Result<()> {
    // `n=PLACES`: the places a founded part is read and paid over until the next grip
    // (the line's sections to it times the open places a section reads, read from the line's log).
    let horizon: u128 = match args.get(13).and_then(|w| w.strip_prefix("n=")) {
        Some(n) => n.parse()?,
        None => 0,
    };
    if args.len() != 14 || horizon < 2 {
        return Err("found-facets UNITS UNITS_SHA CODEC CODEC_SHA ROWS ROWS_SHA READ_STATE READ_SHA FOUND_STATE FOUND_SHA CIRCLES OUT n=PLACES".into());
    }
    let started = std::time::Instant::now();
    let units = units_of(&args[1], &args[2])?;
    let codec = Codec::from_text(&String::from_utf8(pinned_read(&args[3], &args[4], READ_BUDGET as usize)?)?, units)?;
    let table = String::from_utf8(pinned_read(&args[5], &args[6], READ_BUDGET as usize)?)?;
    // the tension is read on READ_STATE (a lap's mean, where the standing spread is shed) and the facets are founded on FOUND_STATE
    let learner = Learner::from_text(std::str::from_utf8(&pinned_read(&args[7], &args[8], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
    let target = Learner::from_text(std::str::from_utf8(&pinned_read(&args[9], &args[10], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
    if target.field.declaration != learner.field.declaration {
        return Err("a founding state whose declaration is not the read state's".into());
    }
    // A state that holds facets is a grip: each facet stays (what it removes now, its columns
    // zeroed, is read beside it), and new facets are read from what remains and founded as tries.
    let existing = learner.field.chart.as_ref().map(|c| (c.circles, c.width));
    let circles: usize = match existing {
        Some((b, _)) => b,
        None if args[11] == "all" => learner.field.declaration.carry,
        None => args[11].parse()?,
    };
    let out = Path::new(&args[12]);
    if out.exists() {
        return Err(format!("{} exists", out.display()).into());
    }
    let alphabet = learner.field.declaration.alphabet;
    let rows = facet_rows(&codec, &table)?;
    let (past, second) = learner.pass.as_ref().map_or((true, false), |p| (p.past, p.second));
    let mut chi = vec![0i32; alphabet * alphabet];
    for a in 0..alphabet {
        chi[a * alphabet + a] = 1 << holonics_engine::field::FACE_BITS;
    }
    let held_width = existing.map_or(0, |(_, j)| j);
    let probe = match existing {
        Some(_) => learner.with_chart_regrown(&vec![true; held_width], &chi).map_err(|e| e.to_string())?,
        None => learner.with_chart(circles, alphabet, chi).map_err(|e| e.to_string())?,
    };
    // every held facet stays (play: none is retired)
    let keep = vec![true; held_width];
    // what each held facet removes now is a reading (`read-held-facets`), run beside the line and never in
    // its step: at 1,800 sections twelve held facets cost twelve host passes of about 155 s each and the grip ran past its deadline
    let pool = probe.field.chart_pool_read(&rows, past, second).map_err(|e| e.to_string())?;
    println!("FOUND_FACETS_TENSION rows={} ms={}", rows.len(), started.elapsed().as_millis());
    let parts = 2 * circles;
    let count: u64 = pool.iter().map(|r| r.count).sum();
    if count == 0 || pool.iter().any(|r| r.sums.len() != parts) {
        return Err("a pool whose charges are not the chart's circles".into());
    }
    let (mut sums, mut power) = (vec![0i128; parts], vec![0u128; parts]);
    for r in &pool {
        for k in 0..parts {
            sums[k] += r.sums[k];
            power[k] += r.squares[k];
        }
    }
    // each part's mean charge (on 2^-16) and its unit: the root of its mean square about that mean
    let at_part = |p: usize| (p % 2) * circles + p / 2;
    let mean: Vec<i128> = (0..parts).map(|p| nearest(sums[at_part(p)], i128::from(count))).collect();
    let unit: Vec<i128> = (0..parts)
        .map(|p| {
            let square = power[at_part(p)] / u128::from(count);
            let m2 = (mean[p] * mean[p]) as u128;
            isqrt(square.saturating_sub(m2)).max(1) as i128
        })
        .collect();
    // each half's K̃ `[2B][A]`: the chart's columns' covector `[B][2][A]` is the tension's transpose, each part in its own unit
    let whiten = |keep: &dyn Fn(usize) -> bool| -> Vec<i128> {
        let mut k = vec![0i128; parts * alphabet];
        let mut bias = vec![0i128; alphabet];
        for (_, r) in pool.iter().enumerate().filter(|(i, _)| keep(*i)) {
            let wide = held_width + alphabet;
            for p in 0..parts {
                for x in 0..alphabet {
                    k[p * alphabet + x] += r.tension[p * wide + held_width + x];
                }
            }
            for (bv, &v) in bias.iter_mut().zip(&r.bias) {
                *bv += v;
            }
        }
        // the remainder after the present face that reads every place alike (its read bias), the partial regression of the founding
        // law: `K − (Σ_t δz_t) m̄ᵀ`, each part's charge about its mean
        for p in 0..parts {
            for a in 0..alphabet {
                k[p * alphabet + a] -= nearest(bias[a] * mean[p], 1 << holonics_engine::field::FACE_BITS);
            }
        }
        for p in 0..parts {
            for a in 0..alphabet {
                k[p * alphabet + a] = nearest(k[p * alphabet + a] << holonics_engine::field::FACE_BITS, unit[p]);
            }
        }
        k
    };
    let (ke, ko, kw) = (whiten(&|i| i % 2 == 0), whiten(&|i| i % 2 == 1), whiten(&|_| true));
    // one shift for all three, so the gram's entries stay inside their word
    let top = kw.iter().chain(&ke).chain(&ko).map(|v| v.unsigned_abs()).max().unwrap_or(0);
    if top == 0 {
        return Err("a tension that is zero at every part".into());
    }
    let shift = top.ilog2().saturating_sub(holonics_engine::width::MOVE_BITS + 1);
    let fit = |k: &[i128]| -> Vec<i128> { k.iter().map(|&v| v >> shift).collect() };
    let (ke, ko, kw) = (fit(&ke), fit(&ko), fit(&kw));
    let side = |k: &[i128], u: &[i128]| -> Vec<i128> { (0..parts).map(|p| (0..alphabet).map(|a| k[p * alphabet + a] * u[a] >> holonics_engine::width::MOVE_BITS).sum()).collect() };
    let agree = |x: &[i128], y: &[i128]| -> i128 { x.iter().zip(y).map(|(a, b)| (a >> holonics_engine::field::FACE_BITS) * (b >> holonics_engine::field::FACE_BITS)).sum() };
    let reach = alphabet.min(parts);
    let kept = |located: &[i128], other: &[i128]| -> usize {
        facets_of(gram(located, parts, alphabet), alphabet, reach, &|u| agree(&side(located, u), &side(other, u)) > 0).len()
    };
    let (je, jo) = (kept(&ke, &ko), kept(&ko, &ke));
    let j = je.min(jo);
    println!("FOUND_FACETS_AGREE evens->odds={je} odds->evens={jo} ms={}", started.elapsed().as_millis());
    if j == 0 {
        // Play founds what her mutual loss points at; a grip where nothing presses the same way on both
        // halves founds nothing and holds every facet as it stands, and the line goes on (on FP's grip at 1,800 the refusal here stopped it).
        if held_width == 0 {
            return Err("no facet of her mutual loss presses the same way on both halves".into());
        }
        let held = target.with_chart_regrown(&vec![true; held_width], &[]).map_err(|e| e.to_string())?;
        write_new(out, held.to_text().as_bytes())?;
        println!("FOUND_FACETS circles={circles} kept={held_width} founded=0 facets={held_width} ms={}", started.elapsed().as_millis());
        return Ok(());
    }
    // each agreeing facet's two sides: its symbols' side `u` (one at its largest entry) and its circles' side, the regression's
    // direction in raw units `v_p ∝ (K̃ u)_p / σ_p` (the whitened tension carried back through each part's unit), in the charges' order
    let candidates = facets_of(gram(&kw, parts, alphabet), alphabet, j, &|_| true);
    let mut sides: Vec<(Vec<i32>, Vec<i64>, Vec<i128>, i128)> = Vec::new();
    for (u, lambda) in &candidates {
        let big = u.iter().map(|v| v.unsigned_abs()).max().unwrap_or(1).max(1) as i128;
        let chi: Vec<i32> = u.iter().map(|&x| i32::try_from(nearest(x << holonics_engine::field::FACE_BITS, big))).collect::<std::result::Result<_, _>>().map_err(|_| "a facet past its word")?;
        let raw: Vec<i128> = side(&kw, u).iter().zip(&unit).map(|(&g, &s)| nearest(g, s)).collect();
        let top = raw.iter().map(|v| v.unsigned_abs()).max().unwrap_or(1).max(1) as i128;
        let tension_order: Vec<i128> = raw.iter().map(|&g| nearest(g << holonics_engine::field::FACE_BITS, top)).collect();
        let mut charges = vec![0i64; parts];
        for (p, &v) in tension_order.iter().enumerate() {
            charges[at_part(p)] = v as i64;
        }
        sides.push((chi, charges, tension_order, *lambda));
    }
    let facets_in: Vec<(Vec<i32>, Vec<i64>)> = sides.iter().map(|(c, v, _, _)| (c.clone(), v.clone())).collect();
    let (gh, places) = probe.field.chart_facet_removal(&rows, &facets_in, past, second).map_err(|e| e.to_string())?;
    println!("FOUND_FACETS_REMOVAL places={places} ms={}", started.elapsed().as_millis());
    // readings beside each try (the expression record §2's terms): its coordinates' description, ½ log₂ n over n bits a place each
    // (A + 2B of them), and its choice among the A candidates, log₂ A over n; never a gate (Brandon, December 1 05:43 UTC: play)
    let ln2 = holonics_engine::ratio::ln2_face();
    let lb = holonics_engine::ratio::LN2_BITS;
    let coords = (alphabet + parts) as u128;
    let log2n = u128::from(horizon.ilog2());
    // on 2^-24 bits a place
    let cb = holonics_engine::field::COVECTOR_BITS;
    let upkeep = ((coords * log2n) << cb) / (2 * horizon) + ((u128::from(alphabet.ilog2()) << cb) / horizon);
    let mut width = 0usize;
    for (f, ((g, h), (chi, _, _, lambda))) in gh.iter().zip(&sides).enumerate() {
        // G² / (2 ln 2 H') bits over the places read (the quotient kept at the code's grain), a place on 2^-24
        let rb = holonics_engine::field::READ_BITS;
        let removal = if *h > 0 { ((g * g) << rb) / h } else { 0 };
        let per_place = ((removal as u128) << (cb + lb - rb)) / (2 * ln2 as u128) / u128::from(places.max(1));
        let mut order: Vec<usize> = (0..alphabet).filter(|&a| chi[a] != 0).collect();
        order.sort_by_key(|&a| std::cmp::Reverse(chi[a]));
        let show = |ids: &[usize]| -> String { ids.iter().map(|&a| format!("{:?}", String::from_utf8_lossy(&codec.decode(&[a])))).collect::<Vec<_>>().join(" ") };
        let lo: Vec<usize> = order.iter().rev().take(6).copied().collect();
        // growth is play: every facet her mutual loss points at the same way on both halves is founded, small
        // (its columns at zero, so every face is the state's), as a try; what it meets grows it or lets it settle. Its removal at the
        // regression's size and the upkeep are readings beside it, never a gate.
        println!("FOUND_FACET {f} power={lambda} removes={per_place} upkeep={upkeep} (bits a place on 2^-24, readings) founded high {} | low {}", show(&order[..order.len().min(6)]), show(&lo));
        width += 1;
    }
    let kept = keep.iter().filter(|&&k| k).count();
    if width == 0 && kept == 0 {
        return Err("no facet of her mutual loss presses the same way on both halves".into());
    }
    let mut chi = vec![0i32; alphabet * width];
    for (f, (c, _, _, _)) in sides.iter().take(width).enumerate() {
        for a in 0..alphabet {
            chi[a * width + f] = c[a];
        }
    }
    let mut founded = match existing {
        Some(_) => target.with_chart_regrown(&keep, &chi).map_err(|e| e.to_string())?,
        None => target.with_chart(circles, width, chi).map_err(|e| e.to_string())?,
    };
    // A try founded at zero emits nothing: its read adds
    // nothing to her face and its drive nothing to her circles, so nothing answers it, and it grows only as any entry grows by the gradient.
    // That was the term of play the grips of 1,800 to 3,000 misread (GUESS_F7 missed). A try is an act: its columns stand at the held
    // facets' own standing spread (the root mean square of the found state's columns less the read mean's, one draw of the spread the
    // deposit's rate holds), along its circles' side, turned the way her mutual loss descends along it (against the sign of `G`). Its
    // drive then moves her circles at once and its read her face, and the deposit answers both. A first founding has no held columns and
    // so no spread of its own: it founds at zero.
    let spread: i128 = match (learner.field.chart.as_ref(), target.field.chart.as_ref()) {
        (Some(r), Some(t)) if r.w.len() == t.w.len() && !r.w.is_empty() => {
            let sq: u128 = r.w.iter().zip(&t.w).map(|(&a, &b)| ((i128::from(b) - i128::from(a)).unsigned_abs()).pow(2)).sum();
            isqrt(sq / r.w.len() as u128) as i128
        }
        _ => 0,
    };
    if spread > 0 {
        let c = founded.field.chart.as_mut().ok_or("no chart")?;
        let cols = c.width;
        for (f, ((g, _), (_, _, order, _))) in gh.iter().zip(&sides).take(width).enumerate() {
            let n = order.len().max(1) as u128;
            let rms = isqrt(order.iter().map(|&v| v.unsigned_abs().pow(2)).sum::<u128>() / n).max(1) as i128;
            let turn: i128 = if *g > 0 { -1 } else { 1 };
            for (kp, &v) in order.iter().enumerate() {
                c.w[kp * cols + kept + f] = i32::try_from(nearest(turn * v * spread, rms)).map_err(|_| "an act past its word")?;
            }
        }
    }
    let held_rms = learner.field.chart.as_ref().map_or(0, |r| isqrt(r.w.iter().map(|&v| i128::from(v).unsigned_abs().pow(2)).sum::<u128>() / r.w.len().max(1) as u128));
    println!("FOUND_FACETS_ACT spread={spread} held_rms={held_rms} (the held columns' standing spread and their own size, on 2^-16; the tries' columns at the spread)");
    let (all, first) = (kept + width, kept);
    let _ = (all, first);
    write_new(out, founded.to_text().as_bytes())?;
    println!("FOUND_FACETS circles={circles} kept={kept} founded={width} facets={all} ms={}", started.elapsed().as_millis());
    Ok(())
}

/// [measurement] **The terrain's own rows a line trains on** (`draw-terrain-rows STATE STATE_SHA KEYS KEYS_SHA
/// CODEC CODEC_SHA UNITS UNITS_SHA SECTIONS OUT`): the terrain's regions of `SECTIONS` sections as the line's pass draws them from
/// `STATE` (its worlds' records: arithmetic, sentences, code), each written as a founding's row (its kind, its text but the last symbol,
/// the last symbol), so a founding reads the mutual loss on the material the line learns from. A reading: nothing is trained.
pub fn draw_terrain_rows(args: &[String]) -> Result<()> {
    if args.len() != 11 {
        return Err("draw-terrain-rows STATE STATE_SHA KEYS KEYS_SHA CODEC CODEC_SHA UNITS UNITS_SHA SECTIONS OUT".into());
    }
    let learner = Learner::from_text(std::str::from_utf8(&pinned_read(&args[1], &args[2], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
    let keys = pinned_read(&args[3], &args[4], READ_BUDGET as usize)?;
    let seed = u64::from_be_bytes(keys.get(keys.len().saturating_sub(8)..).filter(|w| w.len() == 8).ok_or("a key file of fewer than eight bytes")?.try_into()?);
    let units = units_of(&args[7], &args[8])?;
    let codec = Codec::from_text(&String::from_utf8(pinned_read(&args[5], &args[6], READ_BUDGET as usize)?)?, units)?;
    let sections: usize = args[9].parse()?;
    let out = Path::new(&args[10]);
    if out.exists() {
        return Err(format!("{} exists", out.display()).into());
    }
    let mut pass = learner.pass.clone().ok_or("a state with no pass line")?;
    if pass.terrain.is_none() {
        return Err("a state whose pass draws no terrain".into());
    }
    let mut text = String::new();
    let mut count = 0usize;
    for s in 0..sections {
        let drawn = crate::store::terrain_section(&mut pass, &codec, seed)?;
        for ((region, _), &kind) in drawn.regions.iter().zip(&drawn.kinds) {
            let bytes = codec.decode(&region.classes);
            let Some((&last, known)) = bytes.split_last() else { continue };
            text.push_str(&format!("terrain:{s}:{kind}\thex:{}\thex:{:02x}\n", known.iter().map(|b| format!("{b:02x}")).collect::<String>(), last));
            count += 1;
        }
    }
    write_new(out, text.as_bytes())?;
    println!("DRAW_TERRAIN_ROWS sections={sections} rows={count}");
    Ok(())
}

/// [measurement] **The reference answers' own code on a panel** (`read-panel-code UNITS UNITS_SHA CODEC CODEC_SHA
/// TABLE TABLE_SHA STATE STATE_SHA OUT`): each row of a write's table (`label<TAB>prompt<TAB>reference`, a line feed written `\n`, or
/// `hex:` rows) read by two streams with its reference after its prompt, and the reference's places' code summed (on `2^(−20)` bits, the
/// code's grain); OUT holds a line a row (its label, its code, its places). Two states are compared row by row on the same answers: the
/// scatter is the rows', where a panel of writes adds each draw's. A reading: nothing is trained.
pub fn read_panel_code(args: &[String]) -> Result<()> {
    // with `edges`, each row's act takes its operand at the offsets its own text gives (the
    // question's word and its space before it, ` = ` after it), where no earlier act maps it: a ruler standing in for a held offset
    // ([`holonics_engine::field::Constitution::ruler_edges`])
    if args.len() != 10 && !(args.len() == 11 && args[10] == "edges") {
        return Err("read-panel-code UNITS UNITS_SHA CODEC CODEC_SHA TABLE TABLE_SHA STATE STATE_SHA OUT [edges]".into());
    }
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
    let mut labels = Vec::new();
    let mut rows: Vec<(Vec<usize>, usize, Vec<(usize, usize, usize)>)> = Vec::new();
    let mut offsets: Vec<(usize, usize)> = Vec::new();
    for line in table.lines() {
        let w: Vec<&str> = line.split('\t').collect();
        let (label, prompt, reference, lined) = match w[..] {
            [label, prompt, reference] => (label, prompt, reference, None),
            [label, prompt, reference, lined] => (label, prompt, reference, Some(lined)),
            _ => return Err("a row that is not its label, its prompt and its reference (and its lined acts)".into()),
        };
        let bytes = unescape(prompt)?;
        let mut classes = codec.encode(&bytes)?;
        let from = classes.len();
        classes.extend(codec.encode(&unescape(reference)?)?);
        let acts = lined_acts(&codec, &bytes, lined, from, classes.len())?;
        // the question's own offsets: its first word and the space after it where the word is letters, and ` = ` where it ends so
        let question = bytes.rsplit(|&b| b == b'\n').next().unwrap_or(&bytes);
        let word = question.iter().position(|&b| b == b' ').filter(|&k| k > 0 && question[..k].iter().all(u8::is_ascii_alphabetic));
        let h = match word {
            Some(k) => codec.encode(&question[..=k])?.len(),
            None => 0,
        };
        let l = if question.ends_with(b" = ") { codec.encode(b" = ")?.len() } else { 0 };
        offsets.push((h, l));
        labels.push(label.to_string());
        rows.push((classes, from, acts));
    }
    let (past, second) = learner.pass.as_ref().map_or((true, false), |p| (p.past, p.second));
    // with the switch's mean ρ over the row's answer places (on 2^-16) where it stands
    let codes = if args.len() == 11 {
        // each set of rows of one pair of offsets read by a field holding them
        let mut out: Vec<(i64, usize, i64)> = vec![(0, 0, 0); rows.len()];
        let mut kinds: Vec<(usize, usize)> = offsets.clone();
        kinds.sort_unstable();
        kinds.dedup();
        for hl in kinds {
            let at: Vec<usize> = (0..rows.len()).filter(|&i| offsets[i] == hl).collect();
            let mut field = learner.field.clone();
            // a question that gives no offset (no word before its operand, no ` = ` after it) keeps the change points
            field.ruler_edges = (hl != (0, 0)).then_some(hl);
            let these: Vec<(Vec<usize>, usize, Vec<(usize, usize, usize)>)> = at.iter().map(|&i| rows[i].clone()).collect();
            for (&i, c) in at.iter().zip(field.strand_codes_switched(&these, past, second).map_err(|e| e.to_string())?) {
                out[i] = c;
            }
            println!("PANEL_EDGES head={} tail={} rows={}", hl.0, hl.1, at.len());
        }
        out
    } else {
        learner.field.strand_codes_switched(&rows, past, second).map_err(|e| e.to_string())?
    };
    let switched = learner.field.fovea.as_ref().is_some_and(|f| !f.switch.is_empty());
    let mut text = String::new();
    for (label, (code, n, rho)) in labels.iter().zip(&codes) {
        match switched {
            true => text.push_str(&format!("{label}\t{code}\t{n}\t{}\n", rho / (*n).max(1) as i64)),
            false => text.push_str(&format!("{label}\t{code}\t{n}\n")),
        }
    }
    write_new(out, text.as_bytes())?;
    let (total, places): (i64, usize) = codes.iter().fold((0, 0), |(a, b), (c, n, _)| (a + c, b + n));
    println!("PANEL_CODE rows={} places={places} code={total} ms={}", rows.len(), started.elapsed().as_millis());
    Ok(())
}

/// [measurement] `read-place-shares UNITS UNITS_SHA CODEC CODEC_SHA TABLE TABLE_SHA STATE
/// STATE_SHA PREFIX`: **her face at every place of a reference, teacher-forced**: each row of `TABLE` whose label begins with `PREFIX`
/// (its prompt, its reference and a lined field `A2,Q` where it holds one, `tools/lined_panel.py`) read by two streams with its reference
/// as her act, and at each of the reference's places a line `PLACE label k x joined her rho top fovea`: the place's index in the reference, the
/// written class, the joined face's share of it and her own face's (thousandths of a share are not cut: six places), the switch's `ρ`
/// there, whether the joined face's top is the written class (a ruler's top, named one), and the reader's (the fovea's) own share of the
/// written class; then ([the formal thread, 22:22 UTC]) who paid it, each kind's share of the written class in the reader's: the held lags,
/// the mirrors, the runs begun at an edge, the keys, the centres, the close, the run from the head edge, the units' first places and their
/// last, and ([the formal thread's F1]) the slips (`held mirror run key centre close headedge begin end slip`, each a share of the whole
/// read). A ruler reads the places by kind
/// (`tools/unfold_world.py`'s `worked_sources`). A reading: nothing is trained.
#[allow(clippy::float_arithmetic, clippy::cast_precision_loss)]
pub fn read_place_shares(args: &[String]) -> Result<()> {
    if args.len() != 10 {
        return Err("read-place-shares UNITS UNITS_SHA CODEC CODEC_SHA TABLE TABLE_SHA STATE STATE_SHA PREFIX".into());
    }
    use rayon::prelude::*;
    let units = units_of(&args[1], &args[2])?;
    let codec = Codec::from_text(&String::from_utf8(pinned_read(&args[3], &args[4], READ_BUDGET as usize)?)?, units)?;
    let table = String::from_utf8(pinned_read(&args[5], &args[6], READ_BUDGET as usize)?)?;
    let learner = Learner::from_text(std::str::from_utf8(&pinned_read(&args[7], &args[8], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
    let prefix = args[9].as_str();
    let unescape = |t: &str| -> Vec<u8> { t.replace("\\n", "\n").into_bytes() };
    let rows: Vec<(String, Vec<u8>, Vec<u8>, Option<String>)> = table
        .lines()
        .filter_map(|line| {
            let w: Vec<&str> = line.split('\t').collect();
            (w.len() >= 3 && w[0].starts_with(prefix)).then(|| (w[0].to_string(), unescape(w[1]), unescape(w[2]), w.get(3).map(|s| s.to_string())))
        })
        .collect();
    let (past, second) = learner.pass.as_ref().map_or((true, false), |p| (p.past, p.second));
    let field = &learner.field;
    let share = |f: &holonics_engine::field::TowerFace, c: usize| -> f64 { f.masses.get(c).copied().unwrap_or(0) as f64 / f.total.max(1) as f64 };
    let lines: Vec<String> = rows
        .par_iter()
        .map(|(label, prompt, reference, lined)| -> std::result::Result<String, String> {
            let mut classes = codec.encode(prompt).map_err(|e| e.to_string())?;
            let from = classes.len();
            classes.extend(codec.encode(reference).map_err(|e| e.to_string())?);
            let acts = lined_acts(&codec, prompt, lined.as_deref(), from, classes.len())?;
            let (joined, rho, fov, kinds, priors) = field.strand_reads_acted(&classes, past, second, &acts).map_err(|e| e.to_string())?;
            let hers = field.strand_faces_of(&classes, past, second).map_err(|e| e.to_string())?;
            // the centres' indices (`h`, the kind's index less two): the centres, the close, the run from the head edge, then the units' edges
            let (centres, ub) = field.fovea.as_ref().map_or((0, 2), |f| (f.prior.len(), f.unit_base()));
            // the kinds' places in each read's shares by class: the held lags, the mirrors, then where the units stand the runs begun at an
            // edge, the keys and the slips, each where it stands
            let (keyed, slipped) = field.fovea.as_ref().map_or((false, false), |f| (f.keyed, f.slipped));
            let (key_at, slip_at) = (keyed.then_some(3), slipped.then_some(3 + usize::from(keyed)));
            let depth = holonics_engine::field::fovea::UNIT_DEPTH;
            let mut out = String::new();
            for t in from..classes.len() {
                let x = classes[t];
                let top = joined[t].masses.iter().enumerate().max_by_key(|&(_, &m)| m).map(|(c, _)| c) == Some(x);
                let r = rho.get(t).copied().unwrap_or(0) as f64 / 65536.0;
                // [the formal thread, 21:51 UTC] and the reader's own share of the written class (the fovea's shares there)
                let fx = fov.get(t).and_then(|v| v.iter().find(|&&(c, _)| c == x)).map_or(0.0, |&(_, sh)| sh as f64 / 65536.0);
                let by_kind = |k: Option<usize>| k.and_then(|k| kinds.get(t).and_then(|v| v.get(k))).and_then(|v| v.iter().find(|&&(c, _)| c == x)).map_or(0.0, |&(_, sh)| sh as f64 / 65536.0);
                // (an empty sum of floats is negative zero, so zero is added)
                let by_h = |keep: &dyn Fn(usize) -> bool| priors.get(t).map_or(0.0, |v| v.iter().filter(|&&(h, c, _)| c == x && keep(h)).map(|&(_, _, sh)| sh as f64 / 65536.0).sum::<f64>() + 0.0);
                let parts = [
                    by_kind(Some(0)),
                    by_kind(Some(1)),
                    by_kind(Some(2)),
                    by_kind(key_at),
                    by_h(&|h| h < centres),
                    by_h(&|h| h == centres),
                    by_h(&|h| h == centres + 1 && centres + 1 < ub - 2),
                    by_h(&|h| h >= ub - 2 && h < ub - 2 + depth),
                    by_h(&|h| h >= ub - 2 + depth),
                    by_kind(slip_at),
                ];
                let parts: Vec<String> = parts.iter().map(|v| format!("{v:.6}")).collect();
                out.push_str(&format!("PLACE\t{label}\t{}\t{x}\t{:.6}\t{:.6}\t{r:.4}\t{}\t{fx:.6}\t{}\n", t - from, share(&joined[t], x), share(&hers[t], x), u8::from(top), parts.join("\t")));
            }
            Ok(out)
        })
        .collect::<std::result::Result<_, _>>()?;
    print!("{}", lines.concat());
    println!("PLACE_ROWS rows={}", rows.len());
    Ok(())
}

/// [measurement] `read-item-faces UNITS UNITS_SHA CODEC CODEC_SHA PLAIN PLAIN_SHA LINED
/// LINED_SHA STATE STATE_SHA PREFIX`: **a row's items read plain and lined**. For each row whose label begins with `PREFIX`, read from the
/// plain panel (its reference her act) and from the lined panel (its kind's previous row laid before it as a known record,
/// `tools/lined_panel.py`), at each item of the answer (its places two apart from the answer's first, the items a move's answer writes
/// between spaces) one `ITEM` line: the label, the item, the written symbol and the earlier record's answer's symbol at the same item (its
/// class, `-` where that answer is shorter), the joined face's code of the written symbol plain and lined (bits), the switch's `ρ` plain and
/// lined, and her own face's share (the strand pass with no act, the fovea's switch shut) of the earlier answer's symbol and of the written
/// symbol, plain and lined; then ([the formal thread's G60]) her own face's share of the line end, plain and lined, and the fovea's share of
/// the written symbol, plain and lined. A ruler's floats at the host's exterior; nothing is trained.
#[allow(clippy::float_arithmetic, clippy::cast_precision_loss)]
pub fn read_item_faces(args: &[String]) -> Result<()> {
    if args.len() != 12 {
        return Err("read-item-faces UNITS UNITS_SHA CODEC CODEC_SHA PLAIN PLAIN_SHA LINED LINED_SHA STATE STATE_SHA PREFIX".into());
    }
    use rayon::prelude::*;
    let units = units_of(&args[1], &args[2])?;
    let codec = Codec::from_text(&String::from_utf8(pinned_read(&args[3], &args[4], READ_BUDGET as usize)?)?, units)?;
    let plain = String::from_utf8(pinned_read(&args[5], &args[6], READ_BUDGET as usize)?)?;
    let lined = String::from_utf8(pinned_read(&args[7], &args[8], READ_BUDGET as usize)?)?;
    let learner = Learner::from_text(std::str::from_utf8(&pinned_read(&args[9], &args[10], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
    let prefix = args[11].as_str();
    let unescape = |t: &str| -> Vec<u8> { t.replace("\\n", "\n").into_bytes() };
    let mut plain_rows: std::collections::HashMap<String, (Vec<u8>, Vec<u8>)> = std::collections::HashMap::new();
    for line in plain.lines() {
        let w: Vec<&str> = line.split('\t').collect();
        if w.len() >= 3 && w[0].starts_with(prefix) {
            plain_rows.insert(w[0].to_string(), (unescape(w[1]), unescape(w[2])));
        }
    }
    let mut jobs: Vec<(String, Vec<u8>, Vec<u8>, Vec<u8>, Vec<u8>, Option<String>)> = Vec::new();
    for line in lined.lines() {
        let w: Vec<&str> = line.split('\t').collect();
        if w.len() < 3 || !w[0].starts_with(prefix) {
            continue;
        }
        let Some((pp, pr)) = plain_rows.get(w[0]) else { continue };
        jobs.push((w[0].to_string(), pp.clone(), pr.clone(), unescape(w[1]), unescape(w[2]), w.get(3).map(|s| s.to_string())));
    }
    let (past, second) = learner.pass.as_ref().map_or((true, false), |p| (p.past, p.second));
    let field = &learner.field;
    let line_end = codec.encode(b"\n")?.first().copied().ok_or("a codec with no line end")?;
    let share = |f: &holonics_engine::field::TowerFace, c: usize| -> f64 { f.masses.get(c).copied().unwrap_or(0) as f64 / f.total.max(1) as f64 };
    let lines: Vec<String> = jobs
        .par_iter()
        .map(|(label, pp, pr, lp, lr, lf)| -> std::result::Result<String, String> {
            // the plain row
            let mut pc = codec.encode(pp).map_err(|e| e.to_string())?;
            let pfrom = pc.len();
            pc.extend(codec.encode(pr).map_err(|e| e.to_string())?);
            let pacts = vec![(0, pfrom, pc.len())];
            // the lined row and its earlier record's answer (octets A2 to Q, its line end dropped)
            let mut lc = codec.encode(lp).map_err(|e| e.to_string())?;
            let lfrom = lc.len();
            lc.extend(codec.encode(lr).map_err(|e| e.to_string())?);
            let lacts = lined_acts(&codec, lp, lf.as_deref(), lfrom, lc.len())?;
            let earlier: Vec<usize> = match lf.as_deref().map(|f| f.split(',').map(str::parse::<usize>).collect::<std::result::Result<Vec<_>, _>>()) {
                Some(Ok(v)) if v.len() == 2 && v[0] < v[1] && v[1] <= lp.len() => codec.encode(&lp[v[0]..v[1] - 1]).map_err(|e| e.to_string())?,
                _ => Vec::new(),
            };
            let (pj, prho, pf) = field.strand_faces_rho_acted(&pc, past, second, &pacts).map_err(|e| e.to_string())?;
            let (lj, lrho, lfv) = field.strand_faces_rho_acted(&lc, past, second, &lacts).map_err(|e| e.to_string())?;
            // [the formal thread's G60] the fovea's share of a class at a place, and the line end's class
            let fshare = |fv: &[Vec<(usize, i64)>], t: usize, c: usize| -> f64 { fv.get(t).and_then(|v| v.iter().find(|&&(k, _)| k == c)).map_or(0.0, |&(_, s)| s as f64 / 65536.0) };
            let ph = field.strand_faces_of(&pc, past, second).map_err(|e| e.to_string())?;
            let lh = field.strand_faces_of(&lc, past, second).map_err(|e| e.to_string())?;
            let mut out = String::new();
            let mut k = 0usize;
            while pfrom + 2 * k < pc.len() && lfrom + 2 * k < lc.len() {
                let (tp, tl) = (pfrom + 2 * k, lfrom + 2 * k);
                let x = pc[tp];
                let prev = earlier.get(2 * k).copied();
                let code = |f: &holonics_engine::field::TowerFace, c: usize| -> f64 { -share(f, c).max(f64::MIN_POSITIVE).log2() };
                let rho = |v: &[i64], t: usize| -> f64 { v.get(t).copied().unwrap_or(0) as f64 / 65536.0 };
                let (hp_prev, hl_prev) = prev.map_or((f64::NAN, f64::NAN), |c| (share(&ph[tp], c), share(&lh[tl], c)));
                out.push_str(&format!(
                    "ITEM\t{label}\t{k}\t{x}\t{}\t{:.4}\t{:.4}\t{:.4}\t{:.4}\t{hp_prev:.5}\t{hl_prev:.5}\t{:.5}\t{:.5}\t{:.5}\t{:.5}\t{:.5}\t{:.5}\n",
                    prev.map_or("-".to_string(), |c| c.to_string()),
                    code(&pj[tp], x),
                    code(&lj[tl], x),
                    rho(&prho, tp),
                    rho(&lrho, tl),
                    share(&ph[tp], x),
                    share(&lh[tl], x),
                    share(&ph[tp], line_end),
                    share(&lh[tl], line_end),
                    fshare(&pf, tp, x),
                    fshare(&lfv, tl, x)
                ));
                // the separator after the item: where a write ends its line, the line end stands in the
                // separator's place, so the joined face's and her own face's shares of the reference separator and of the line end there
                // with ρ and the fovea's shares of the separator and of the line end there
                let sep = |c: &[usize], j: &[holonics_engine::field::TowerFace], h: &[holonics_engine::field::TowerFace], r: &[i64], fv: &[Vec<(usize, i64)>], t: usize| -> String {
                    c.get(t).map_or("-\t-\t-\t-\t-\t-\t-".to_string(), |&y| {
                        format!(
                            "{:.5}\t{:.5}\t{:.5}\t{:.5}\t{:.4}\t{:.5}\t{:.5}",
                            share(&j[t], y),
                            share(&j[t], line_end),
                            share(&h[t], y),
                            share(&h[t], line_end),
                            rho(r, t),
                            fshare(fv, t, y),
                            fshare(fv, t, line_end)
                        )
                    })
                };
                if let Some(line) = out.strip_suffix('\n').map(str::to_string) {
                    out = format!("{line}\t{}\t{}\n", sep(&pc, &pj, &ph, &prho, &pf, tp + 1), sep(&lc, &lj, &lh, &lrho, &lfv, tl + 1));
                }
                k += 1;
            }
            Ok(out)
        })
        .collect::<std::result::Result<_, _>>()?;
    print!("{}", lines.concat());
    println!("ITEM_ROWS rows={}", jobs.len());
    Ok(())
}

/// [measurement] **A panel row's acts**: with no lined field, her act alone, `(0, from,
/// end)`; with `A2,Q` (`tools/lined_panel.py`: the known record's answer and the row's own question, octets of the prompt), the known
/// record's act `(0, A2, Q)` and her own `(Q, from, end)`, each octet offset read in classes by encoding the prompt's octets before it.
pub(crate) fn lined_acts(codec: &Codec, prompt: &[u8], lined: Option<&str>, from: usize, end: usize) -> std::result::Result<Vec<(usize, usize, usize)>, String> {
    let Some(field) = lined else { return Ok(if from < end { vec![(0, from, end)] } else { Vec::new() }) };
    let parts: Vec<usize> = field.split(',').map(str::parse::<usize>).collect::<std::result::Result<_, _>>().map_err(|e| e.to_string())?;
    let [a2, q] = parts[..] else { return Err("a lined field that is not A2,Q".into()) };
    if a2 > q || q > prompt.len() {
        return Err("a lined field past its prompt".into());
    }
    let at = |k: usize| -> std::result::Result<usize, String> { Ok(codec.encode(&prompt[..k]).map_err(|e| e.to_string())?.len()) };
    Ok(vec![(0, at(a2)?, at(q)?), (at(q)?, from, end)])
}

/// [definition] `found-balance STATE STATE_SHA OUT [planted]`: **the state whose
/// chart reads the balance** ([`holonics_engine::field::Learner::with_chart_balance`]): each chart circle's period read from its bank
/// founding, the balance's columns at zero (every face kept). With `planted`, the balance's columns are set off zero in turn (a parity's
/// state, a ruler's founding, never the line's).
pub fn found_balance(args: &[String]) -> Result<()> {
    if args.len() != 4 && !(args.len() == 5 && args[4] == "planted") {
        return Err("found-balance STATE STATE_SHA OUT [planted]".into());
    }
    let learner = Learner::from_text(std::str::from_utf8(&pinned_read(&args[1], &args[2], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
    let out = Path::new(&args[3]);
    if out.exists() {
        return Err(format!("{} exists", out.display()).into());
    }
    let mut balanced = learner.with_chart_balance().map_err(|e| e.to_string())?;
    if args.len() == 5 {
        let c = balanced.field.chart.as_mut().ok_or("no chart")?;
        let one = 1i32 << holonics_engine::field::FACE_BITS;
        for (k, v) in c.bal.iter_mut().enumerate() {
            *v = if k % 2 == 0 { one >> 4 } else { -(one >> 5) };
        }
    }
    let c = balanced.field.chart.as_ref().ok_or("no chart")?;
    println!("FOUND_BALANCE circles={} periods={}", c.circles, c.periods.iter().map(u32::to_string).collect::<Vec<_>>().join(","));
    write_new(out, balanced.to_text().as_bytes())?;
    Ok(())
}

/// [definition] `found-opening UNITS UNITS_SHA CODEC CODEC_SHA STATE STATE_SHA OUT`: **the
/// state whose fovea closes a question that opens its passage**: the fovea's opening ([`holonics_engine::field::fovea::FoveaRows::opening`])
/// set to the boundary chart's opening unit ([`Codec::opening`]), every other line as it stood. Refused on a fovea without its edges.
pub fn found_opening(args: &[String]) -> Result<()> {
    if args.len() != 8 {
        return Err("found-opening UNITS UNITS_SHA CODEC CODEC_SHA STATE STATE_SHA OUT".into());
    }
    let units = units_of(&args[1], &args[2])?;
    let codec = Codec::from_text(&String::from_utf8(pinned_read(&args[3], &args[4], READ_BUDGET as usize)?)?, units)?;
    let mut learner = Learner::from_text(std::str::from_utf8(&pinned_read(&args[5], &args[6], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
    let out = Path::new(&args[7]);
    if out.exists() {
        return Err(format!("{} exists", out.display()).into());
    }
    let opening = codec.opening().ok_or("a codec that declares no opening unit")?;
    let f = learner.field.fovea.as_mut().ok_or("a state with no fovea")?;
    if !f.edged {
        return Err("a fovea without its edges has no close".into());
    }
    f.opening = Some(opening);
    println!("FOUND_OPENING class={opening}");
    write_new(out, learner.to_text().as_bytes())?;
    Ok(())
}

/// [definition] `found-ground UNITS UNITS_SHA CODEC CODEC_SHA STATE STATE_SHA OUT`: **the
/// slip, with the chart's ground**: on a state whose fovea's units stand, the slip laid at zero ([`holonics_engine::field::fovea::FoveaRows::slipped`])
/// with the codec's ground (its word break, [`Codec::ground`]) declared.
pub fn found_ground(args: &[String]) -> Result<()> {
    if args.len() != 8 {
        return Err("found-ground UNITS UNITS_SHA CODEC CODEC_SHA STATE STATE_SHA OUT".into());
    }
    let units = units_of(&args[1], &args[2])?;
    let codec = Codec::from_text(&String::from_utf8(pinned_read(&args[3], &args[4], READ_BUDGET as usize)?)?, units)?;
    let learner = Learner::from_text(std::str::from_utf8(&pinned_read(&args[5], &args[6], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
    let out = Path::new(&args[7]);
    if out.exists() {
        return Err(format!("{} exists", out.display()).into());
    }
    let ground = codec.ground().ok_or("a codec that writes no ground as one class")?;
    let next = learner.with_fovea_slip(ground).map_err(|e| e.to_string())?;
    let f = next.field.fovea.as_ref().ok_or("no fovea")?;
    println!("FOUND_GROUND class={ground} kinds={} biases={}", f.kinds(), f.bias_count());
    write_new(out, next.to_text().as_bytes())?;
    Ok(())
}

/// [definition] `found-figures UNITS UNITS_SHA CODEC CODEC_SHA STATE STATE_SHA OUT`: **the
/// figures' addresses, with the chart's ground**: on a state whose fovea's units stand, the figures laid at zero
/// ([`holonics_engine::field::fovea::FoveaRows::figured`]) with the codec's ground (its word break, [`Codec::ground`]) declared.
pub fn found_figures(args: &[String]) -> Result<()> {
    if args.len() != 8 {
        return Err("found-figures UNITS UNITS_SHA CODEC CODEC_SHA STATE STATE_SHA OUT".into());
    }
    let units = units_of(&args[1], &args[2])?;
    let codec = Codec::from_text(&String::from_utf8(pinned_read(&args[3], &args[4], READ_BUDGET as usize)?)?, units)?;
    let learner = Learner::from_text(std::str::from_utf8(&pinned_read(&args[5], &args[6], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
    let out = Path::new(&args[7]);
    if out.exists() {
        return Err(format!("{} exists", out.display()).into());
    }
    let ground = codec.ground().ok_or("a codec that writes no ground as one class")?;
    let next = learner.with_fovea_figured(ground).map_err(|e| e.to_string())?;
    let f = next.field.fovea.as_ref().ok_or("no fovea")?;
    println!("FOUND_FIGURES class={ground} kinds={} biases={} grades_from={}", f.kinds(), f.bias_count(), f.grade_base().unwrap_or(0));
    write_new(out, next.to_text().as_bytes())?;
    Ok(())
}

/// [definition] `found-walkers UNITS UNITS_SHA CODEC CODEC_SHA STATE STATE_SHA RATES RATES_SHA SHARE OUT
/// [own [closes]] [potential]`: with `potential` the particles' chemical potential over an act joins their entering and leaving
/// ([`holonics_engine::field::walkers::WalkerRows::potential`]; the lead thread, December 3). **The learner whose reader is one
/// walk** ([`holonics_engine::field::walkers`]): the walkers' rows founded from a ruler's fitted rates (`RATES`, the text
/// [`holonics_engine::field::walkers::WalkerRows::founded_from`] reads; entries through the fovea's
/// kinds where the text says so) at `SHARE`, with the chart's opening unit as the unit's mark ([`Codec::opening`]) and its word break as
/// the ground ([`Codec::ground`]), laid last in the material ([`Learner::with_walkers`]); `own` lets the walk's own code credit its
/// reading moves ([`holonics_engine::field::walkers::WalkerRows::own`]), and `own closes` also its readers' choice between the hold and
/// the mark at their joint share ([`holonics_engine::field::walkers::WalkerRows::closes`]). Refused on a state whose fovea's shares do not join her face
/// under its own budget. On the card the walk's scan runs on the host inside the card run (the walk's record §13.7), under the vote alone.
pub fn found_walkers(args: &[String]) -> Result<()> {
    let words = &args[args.len().min(11)..];
    let (own, closes) = (words.first().is_some_and(|w| w == "own"), words.get(1).is_some_and(|w| w == "closes"));
    let potential = words.last().is_some_and(|w| w == "potential");
    if args.len() < 11 || words.len() != usize::from(own) + usize::from(closes) + usize::from(potential) {
        return Err("found-walkers UNITS UNITS_SHA CODEC CODEC_SHA STATE STATE_SHA RATES RATES_SHA SHARE OUT [own [closes]] [potential]".into());
    }
    let units = units_of(&args[1], &args[2])?;
    let codec = Codec::from_text(&String::from_utf8(pinned_read(&args[3], &args[4], READ_BUDGET as usize)?)?, units)?;
    let learner = Learner::from_text(std::str::from_utf8(&pinned_read(&args[5], &args[6], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
    let rates = String::from_utf8(pinned_read(&args[7], &args[8], READ_BUDGET as usize)?)?;
    let out = Path::new(&args[10]);
    if out.exists() {
        return Err(format!("{} exists", out.display()).into());
    }
    let mark = codec.opening().ok_or("a codec that declares no opening unit")?;
    let ground = codec.ground().ok_or("a codec that writes no ground as one class")?;
    let f = learner.field.fovea.as_ref().ok_or("a state with no fovea")?;
    let mut rows = holonics_engine::field::walkers::WalkerRows::founded_from(&rates, learner.field.declaration.alphabet, mark, ground, &args[9], Some(f)).map_err(|e| e.to_string())?;
    (rows.own, rows.closes, rows.potential) = (own, closes, potential);
    let next = learner.with_walkers(rows).map_err(|e| e.to_string())?;
    let w = next.field.walkers.as_ref().ok_or("no walkers")?;
    println!("FOUND_WALKERS mark={mark} ground={ground} width={} rows={} agree={} own={own} closes={closes} potential={potential}", w.width, w.len(), w.agree.is_some());
    write_new(out, next.to_text().as_bytes())?;
    Ok(())
}

/// [definition] `found-ring UNITS UNITS_SHA CODEC CODEC_SHA STATE STATE_SHA OUT [ROWS ROWS_SHA]`:
/// **the state with the ring** ([`holonics_engine::field::ring`], `Learner::with_ring`), the boundary chart's opening unit as the unit's
/// mark and its ground as the ground; its rows at zero (every face the state's, bit for bit), or the rows a ruler fitted (`ROWS`, the
/// ring's text, `ring A D mark M ground G` and its five lines of integers on the engine's grains, its head the state's and the chart's).
pub fn found_ring(args: &[String]) -> Result<()> {
    if args.len() != 8 && args.len() != 10 {
        return Err("found-ring UNITS UNITS_SHA CODEC CODEC_SHA STATE STATE_SHA OUT [ROWS ROWS_SHA]".into());
    }
    let units = units_of(&args[1], &args[2])?;
    let codec = Codec::from_text(&String::from_utf8(pinned_read(&args[3], &args[4], READ_BUDGET as usize)?)?, units)?;
    let learner = Learner::from_text(std::str::from_utf8(&pinned_read(&args[5], &args[6], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
    let out = Path::new(&args[7]);
    if out.exists() {
        return Err(format!("{} exists", out.display()).into());
    }
    let mark = codec.opening().ok_or("a codec that declares no opening unit")?;
    let ground = codec.ground().ok_or("a codec that writes no ground as one class")?;
    let d = &learner.field.declaration;
    let rows = if args.len() == 10 {
        let text = String::from_utf8(pinned_read(&args[8], &args[9], STATE_BUDGET)?)?;
        let mut lines = text.lines().peekable();
        let head = lines.next().ok_or("a ring's rows with no head")?;
        let rows = holonics_engine::field::ring::RingRows::from_text(head, &mut lines).map_err(|e| e.to_string())?;
        if (rows.alphabet, rows.width, rows.mark, rows.ground) != (d.alphabet, d.width, mark, ground) {
            return Err("a ring's rows over another alphabet, read, mark or ground than the state's and the chart's".into());
        }
        rows
    } else {
        holonics_engine::field::ring::RingRows::founded(d.alphabet, d.width, mark, ground).map_err(|e| e.to_string())?
    };
    let next = learner.with_ring(rows).map_err(|e| e.to_string())?;
    let r = next.field.ring.as_ref().ok_or("no ring")?;
    println!("FOUND_RING mark={mark} ground={ground} width={} rows={} at={}", r.width, r.len(), next.field.ring_at().unwrap_or(0));
    write_new(out, next.to_text().as_bytes())?;
    Ok(())
}

/// [measurement] `read-ring-covectors UNITS UNITS_SHA CODEC
/// CODEC_SHA TABLE TABLE_SHA STATE STATE_SHA OUT`: **what the ring's closures would be asked for**: each row of a table read as one passage
/// (its prompt, then its reference) by the state's strand pass, with her face's comparison withheld at the ring's closing places (the
/// ground and the mark), and for each closing site of the ring a line of `OUT`: the row's label, its number, the place, the medium's
/// covector at the ticks' start there (`D` integers on `2^(−24)`, the known site's and the open place's summed) and the closed figure's
/// news (`q (P − P₀)` a ring, 40 integers on `2^(−30)`) ([`holonics_engine::field::Constitution::ring_closure_covectors`]). The state holds a
/// written ring (found with a `news` or `write` line). A ruler: nothing is trained.
pub fn read_ring_covectors(args: &[String]) -> Result<()> {
    if args.len() != 10 {
        return Err("read-ring-covectors UNITS UNITS_SHA CODEC CODEC_SHA TABLE TABLE_SHA STATE STATE_SHA OUT".into());
    }
    use rayon::prelude::*;
    let units = units_of(&args[1], &args[2])?;
    let codec = Codec::from_text(&String::from_utf8(pinned_read(&args[3], &args[4], READ_BUDGET as usize)?)?, units)?;
    let table = String::from_utf8(pinned_read(&args[5], &args[6], READ_BUDGET as usize)?)?;
    let learner = Learner::from_text(std::str::from_utf8(&pinned_read(&args[7], &args[8], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
    let out = Path::new(&args[9]);
    if out.exists() {
        return Err(format!("{} exists", out.display()).into());
    }
    let rg = learner.field.ring.as_ref().filter(|r| r.writes()).ok_or("a state whose ring writes nothing into the medium")?;
    let (mark, ground) = (rg.mark, rg.ground);
    let mut rows: Vec<(String, Vec<usize>)> = Vec::new();
    for line in table.lines() {
        let w: Vec<&str> = line.split('\t').collect();
        let (label, prompt, reference) = match w[..] {
            [label, prompt, reference] | [label, prompt, reference, _] => (label, prompt, reference),
            _ => return Err("a row that is not its label, its prompt and its reference".into()),
        };
        let mut classes = codec.encode(&prompt.replace("\\n", "\n").into_bytes())?;
        classes.extend(codec.encode(&reference.replace("\\n", "\n").into_bytes())?);
        rows.push((label.to_string(), classes));
    }
    let past = learner.pass.as_ref().map_or(true, |p| p.past);
    let lines: Vec<String> = rows
        .par_iter()
        .enumerate()
        .map(|(k, (label, classes))| -> std::result::Result<String, String> {
            let withheld: Vec<bool> = classes.iter().map(|&c| c == mark || c == ground).collect();
            let sites = learner.field.ring_closure_covectors(classes, &withheld, past).map_err(|e| e.to_string())?;
            let mut text = String::new();
            for (t, g, n) in sites {
                let gs: Vec<String> = g.iter().map(i64::to_string).collect();
                let ns: Vec<String> = n.iter().map(i128::to_string).collect();
                text.push_str(&format!("{label}\t{k}\t{t}\t{}\t{}\n", gs.join(" "), ns.join(" ")));
            }
            Ok(text)
        })
        .collect::<std::result::Result<_, _>>()?;
    let body: String = lines.concat();
    let count = body.lines().count();
    write_new(out, body.as_bytes())?;
    println!("RING_COVECTORS rows={} sites={count}", rows.len());
    Ok(())
}

/// [measurement] `read-ring-parts UNITS UNITS_SHA CODEC CODEC_SHA TABLE TABLE_SHA STATE STATE_SHA OUT`:
/// **what the ring's founding is fitted on**: each row of a table read as one passage (its prompt, then its reference), its figures as
/// the ring reads them (a maximal run of places off the boundary chart's ground inside a unit, the unit closed by its opening unit), and
/// for each figure a line of `OUT`: the row's label, the figure's number in the row, its first and last places, the place the reference
/// begins, its classes, the figures its unit had closed before it (the last four, the most recent first, `-` where none), and her read
/// `r̂` at its first place (`D` integers on `2^(−16)`), each read by the state's strand pass (`strand_reads_at`). With `opening` (the Opus
/// thread's order of December 4), the medium `x⁰` at its first place in place of her read, read as her read is (`strand_openings_at`); with
/// `before`, the medium at the place before its first place (the ground or the mark that closed the figure before it, where the ring's
/// write-back stands; the passage's first place where nothing stands before it).
/// A ruler: nothing is trained, and no ring is read (the state need hold none).
pub fn read_ring_parts(args: &[String]) -> Result<()> {
    read_ring_parts_with(args, None)
}

/// `read-strand-tension UNITS UNITS_SHA CODEC CODEC_SHA TABLE TABLE_SHA STATE STATE_SHA OUT [known]`: **her tension where she writes**, on
/// the realization it is called through (the card under `train`, the CPU under `host`). Each table row (label, prompt, reference) is read
/// whole as one passage by two streams (its prompt and reference escaped or `hex:` octets, [`row_octets`]), as the state's pass reads its
/// frontier, and at every open place past the first, at each tick: the
/// covector that tick's reverse receives and the pair chart `r̂′` ([`holonics_engine::realization::Realization::read_strand_tension`]).
/// A table row's fourth field `at=P,P,…`, where it stands, names the places written (by default every open place). `rows.tsv` gives a
/// row's label, place, tick, the place's class, the reference's first place and the place's code of its class on `2^(−20)` bits;
/// `lambda.i64` holds its covector (`D` words on `2^(−24)`) and `read.i32` its pair chart (`D` words on `2^(−16)`), with `dims.tsv`;
/// `records.tsv` gives each record's label, its reference's first place and its classes. With `known`, the known stream's sites are
/// written too, every place of every row (`known_rows.tsv`: label, place, tick, class; `known_lambda.i64`, `known_read.i32`): every open
/// place reads them, so a part acts there as at the open places. Why: the founding law locates a part's legs from the tension a place meets against products of her own charts; this read
/// gives that tension on the writer's own regime at any place of a table. A reading: no state changes; the directory holds a private
/// table's places.
pub fn read_strand_tension(args: &[String], realization: &mut dyn holonics_engine::realization::Realization) -> Result<()> {
    if args.len() != 10 && !(args.len() == 11 && args[10] == "known") {
        return Err("read-strand-tension UNITS UNITS_SHA CODEC CODEC_SHA TABLE TABLE_SHA STATE STATE_SHA OUT [known]".into());
    }
    let with_known = args.len() == 11;
    let started = std::time::Instant::now();
    let units = units_of(&args[1], &args[2])?;
    let codec = Codec::from_text(&String::from_utf8(pinned_read(&args[3], &args[4], READ_BUDGET as usize)?)?, units)?;
    let table = String::from_utf8(pinned_read(&args[5], &args[6], READ_BUDGET as usize)?)?;
    let learner = Learner::from_text(std::str::from_utf8(&pinned_read(&args[7], &args[8], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
    if learner.field.declaration.alphabet != codec.alphabet() {
        return Err("a state whose alphabet is not its codec's".into());
    }
    let out = Path::new(&args[9]);
    let mut rows: Vec<(String, Vec<usize>, usize)> = Vec::new();
    let mut kept: Vec<Option<Vec<usize>>> = Vec::new();
    for line in table.lines() {
        let w: Vec<&str> = line.split('\t').collect();
        let (label, prompt, reference, at) = match w[..] {
            [label, prompt, reference] => (label, prompt, reference, None),
            [label, prompt, reference, at] => (label, prompt, reference, at.strip_prefix("at=")),
            _ => return Err("a row that is not its label, its prompt and its reference".into()),
        };
        let mut classes = codec.encode(&row_octets(prompt)?)?;
        let from = classes.len();
        classes.extend(codec.encode(&row_octets(reference)?)?);
        let at: Option<Vec<usize>> = match at {
            None => None,
            Some(a) => Some(a.split(',').map(|p| p.parse::<usize>().ok().filter(|&p| p > 0 && p < classes.len())).collect::<Option<Vec<usize>>>().ok_or("an `at=` place that is not an open place past the first")?),
        };
        rows.push((label.to_string(), classes, from));
        kept.push(at);
    }
    let (past, second) = learner.pass.as_ref().map_or((true, false), |p| (p.past, p.second));
    let d = learner.field.declaration;
    let (dw, ticks) = (d.width, d.ticks);
    std::fs::create_dir(out)?;
    write_new(&out.join("dims.tsv"), format!("lambda\t{dw}\nread\t{dw}\ncurrent\t0\nproducts\t0\nticks\t{ticks}\n").as_bytes())?;
    let create = |name: &str| -> Result<std::io::BufWriter<std::fs::File>> { Ok(std::io::BufWriter::new(std::fs::OpenOptions::new().write(true).create_new(true).open(out.join(name))?)) };
    let (mut tsv, mut lambda, mut read, mut records) = (create("rows.tsv")?, create("lambda.i64")?, create("read.i32")?, create("records.tsv")?);
    let mut known = if with_known { Some((create("known_rows.tsv")?, create("known_lambda.i64")?, create("known_read.i32")?)) } else { None };
    for (label, classes, from) in &rows {
        let cls: Vec<String> = classes.iter().map(usize::to_string).collect();
        writeln!(records, "{label}\t{from}\t{}", cls.join(" "))?;
    }
    const BATCH: usize = 64;
    let mut written = 0usize;
    for (chunk, kept) in rows.chunks(BATCH).zip(kept.chunks(BATCH)) {
        let regions: Vec<OwnedRegion> = chunk.iter().map(|(_, classes, _)| OwnedRegion { strand: true, past, second, ..OwnedRegion::plain(classes.clone(), vec![false; classes.len()]) }).collect();
        let views: Vec<_> = regions.iter().map(view_of).collect();
        let tensions = realization.read_strand_tension(&learner.field, &views).map_err(|e| e.to_string())?;
        for (((label, classes, from), t), at) in chunk.iter().zip(tensions).zip(kept) {
            let n = classes.len();
            if t.lambda.len() != ticks || t.read.len() != ticks || t.lambda.iter().any(|l| l.len() != n * dw) || t.read.iter().any(|r| r.len() != n * dw) {
                return Err(format!("a tension of {} ticks for {n} places of width {dw} and {ticks} ticks", t.lambda.len()).into());
            }
            for site in at.clone().unwrap_or_else(|| (1..n).collect()) {
                let code = t.codes.get(site).copied().flatten().ok_or("an open place without a face")?;
                for k in 0..ticks {
                    writeln!(tsv, "{label}\t{site}\t{k}\t{}\t{from}\t{code}", classes[site])?;
                    for &v in &t.lambda[k][site * dw..(site + 1) * dw] {
                        lambda.write_all(&v.to_le_bytes())?;
                    }
                    for &v in &t.read[k][site * dw..(site + 1) * dw] {
                        read.write_all(&v.to_le_bytes())?;
                    }
                    written += 1;
                }
            }
            if let Some((kt, kl, kr)) = known.as_mut() {
                if t.known_lambda.len() != ticks || t.known_read.len() != ticks || t.known_lambda.iter().any(|l| l.len() != n * dw) || t.known_read.iter().any(|r| r.len() != n * dw) {
                    return Err(format!("a known stream of {} ticks for {n} places of width {dw}", t.known_lambda.len()).into());
                }
                for site in 0..n {
                    for k in 0..ticks {
                        writeln!(kt, "{label}\t{site}\t{k}\t{}", classes[site])?;
                        for &v in &t.known_lambda[k][site * dw..(site + 1) * dw] {
                            kl.write_all(&v.to_le_bytes())?;
                        }
                        for &v in &t.known_read[k][site * dw..(site + 1) * dw] {
                            kr.write_all(&v.to_le_bytes())?;
                        }
                    }
                }
            }
        }
    }
    if let Some((kt, kl, kr)) = known.as_mut() {
        kt.flush()?;
        kl.flush()?;
        kr.flush()?;
    }
    tsv.flush()?;
    records.flush()?;
    lambda.flush()?;
    read.flush()?;
    println!("STRAND_TENSION_DONE records={} rows={written} ticks={ticks} width={dw} ms={}", rows.len(), started.elapsed().as_millis());
    Ok(())
}

/// [measurement] `read-ring-parts` on a realization: her read at each figure's first place from the
/// realization's own pass (the chart after the last tick at the open places, [`holonics_engine::realization::Realization::read_tick_charts`]),
/// the rows read in batches. The card runs the pass it trains with, so a read of thousands of rows takes the card's seconds; the medium's
/// reads (`opening`, `before`) are not built on it.
pub fn read_ring_parts_on(args: &[String], realization: &mut dyn holonics_engine::realization::Realization) -> Result<()> {
    read_ring_parts_with(args, Some(realization))
}

fn read_ring_parts_with(args: &[String], realization: Option<&mut dyn holonics_engine::realization::Realization>) -> Result<()> {
    // with `opening`, the medium `x⁰` at the figure's first place in place of her read
    // (`strand_openings_at`): what the ring's heads read where they read the medium
    // with `before`, the medium at the place before the figure's first place (the ground or the mark that closed the figure before it, where
    // the ring's write-back stands; the passage's first place itself where nothing stands before it), the Opus thread's order of 04:09 UTC
    let (opening, before) = (args.len() == 11 && matches!(args[10].as_str(), "opening" | "before"), args.len() == 11 && args[10] == "before");
    if args.len() != 10 && !opening {
        return Err("read-ring-parts UNITS UNITS_SHA CODEC CODEC_SHA TABLE TABLE_SHA STATE STATE_SHA OUT [opening|before]".into());
    }
    use rayon::prelude::*;
    let units = units_of(&args[1], &args[2])?;
    let codec = Codec::from_text(&String::from_utf8(pinned_read(&args[3], &args[4], READ_BUDGET as usize)?)?, units)?;
    let table = String::from_utf8(pinned_read(&args[5], &args[6], READ_BUDGET as usize)?)?;
    let learner = Learner::from_text(std::str::from_utf8(&pinned_read(&args[7], &args[8], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
    let out = Path::new(&args[9]);
    if out.exists() {
        return Err(format!("{} exists", out.display()).into());
    }
    let mark = codec.opening().ok_or("a codec that declares no opening unit")?;
    let ground = codec.ground().ok_or("a codec that writes no ground as one class")?;
    let mut rows: Vec<(String, Vec<usize>, usize)> = Vec::new();
    for line in table.lines() {
        let w: Vec<&str> = line.split('\t').collect();
        let (label, prompt, reference) = match w[..] {
            [label, prompt, reference] | [label, prompt, reference, _] => (label, prompt, reference),
            _ => return Err("a row that is not its label, its prompt and its reference".into()),
        };
        let mut classes = codec.encode(&prompt.replace("\\n", "\n").into_bytes())?;
        let from = classes.len();
        classes.extend(codec.encode(&reference.replace("\\n", "\n").into_bytes())?);
        rows.push((label.to_string(), classes, from));
    }
    let (past, second) = learner.pass.as_ref().map_or((true, false), |p| (p.past, p.second));
    // on a realization, her reads at every open place come from its own pass, rows in batches; the lines below take
    // each figure's first place from them
    // (with her face at each open place: its code of the place's class on 2^(−20) bits and its top class, the face that writes there)
    let carded: Option<(Vec<Vec<i32>>, Vec<Vec<Option<(i64, usize)>>>)> = match realization {
        Some(_) if opening => return Err("read-ring-parts on a realization reads her read alone (`opening` and `before` are not built there)".into()),
        Some(rz) => {
            const BATCH: usize = 64;
            let dw = learner.field.declaration.width;
            let mut all: Vec<Vec<i32>> = Vec::with_capacity(rows.len());
            let mut faced: Vec<Vec<Option<(i64, usize)>>> = Vec::with_capacity(rows.len());
            for chunk in rows.chunks(BATCH) {
                let regions: Vec<OwnedRegion> = chunk.iter().map(|(_, classes, _)| OwnedRegion { strand: true, past, second, ..OwnedRegion::plain(classes.clone(), vec![false; classes.len()]) }).collect();
                let views: Vec<_> = regions.iter().map(view_of).collect();
                let (faces, charts) = rz.read_tick_charts(&learner.field, &views).map_err(|e| e.to_string())?;
                for (((_, classes, _), stages), fs) in chunk.iter().zip(charts).zip(faces) {
                    faced.push(classes.iter().enumerate().map(|(t, &c)| fs.get(t).and_then(Option::as_ref).map(|f| (f.code(c), (0..f.masses.len()).max_by_key(|&k| f.masses[k]).unwrap_or(0)))).collect());
                    let last = stages.last().ok_or("a realization that read no stage")?;
                    if last.len() != classes.len() * dw {
                        return Err(format!("a stage of {} words for {} open places of width {dw}", last.len(), classes.len()).into());
                    }
                    all.push(last.clone());
                }
            }
            Some((all, faced))
        }
        None => None,
    };
    let dw = learner.field.declaration.width;
    let lines: Vec<String> = rows
        .par_iter()
        .enumerate()
        .map(|(i, (label, classes, from))| -> std::result::Result<String, String> {
            // the figures: (first, last), each with the figures its unit closed before it
            let mut figures: Vec<(usize, usize, Vec<Option<usize>>)> = Vec::new();
            let (mut stores, mut open): (Vec<usize>, Option<usize>) = (Vec::new(), None);
            for (t, &c) in classes.iter().enumerate() {
                if c == ground || c == mark {
                    if let Some(f) = open.take() {
                        stores.push(f);
                    }
                    if c == mark {
                        stores.clear();
                    }
                    continue;
                }
                match open {
                    Some(f) => figures[f].1 = t,
                    None => {
                        let held: Vec<Option<usize>> = (0..holonics_engine::field::ring::STORES).map(|i| stores.len().checked_sub(i + 1).map(|k| stores[k])).collect();
                        figures.push((t, t, held));
                        open = Some(figures.len() - 1);
                    }
                }
            }
            let firsts: Vec<usize> = figures.iter().map(|f| f.0).collect();
            let at: Vec<usize> = if before { firsts.iter().map(|&f| f.saturating_sub(1)).collect() } else { firsts.clone() };
            let reads = match carded.as_ref() {
                Some((all, _)) => at.iter().map(|&t| all[i][t * dw..(t + 1) * dw].to_vec()).collect(),
                None if opening => learner.field.strand_openings_at(classes, past, second, &[], &at).map_err(|e| e.to_string())?,
                None => learner.field.strand_reads_at(classes, past, second, &[], &at).map_err(|e| e.to_string())?,
            };
            let mut text = String::new();
            for (k, ((first, last, held), r)) in figures.iter().zip(&reads).enumerate() {
                let cls: Vec<String> = classes[*first..=*last].iter().map(usize::to_string).collect();
                let st: Vec<String> = held.iter().map(|s| s.map_or("-".to_string(), |f| f.to_string())).collect();
                let rr: Vec<String> = r.iter().map(i32::to_string).collect();
                // (on the card, her face at each of the figure's places: its code of that place's class and its top class, comma lists; `-`
                // where a place has no face and on the CPU path)
                let face = match carded.as_ref() {
                    Some((_, faced)) => {
                        let at: Vec<Option<(i64, usize)>> = (*first..=*last).map(|t| faced[i].get(t).copied().flatten()).collect();
                        let codes: Vec<String> = at.iter().map(|f| f.map_or("-".to_string(), |(c, _)| c.to_string())).collect();
                        let tops: Vec<String> = at.iter().map(|f| f.map_or("-".to_string(), |(_, t)| t.to_string())).collect();
                        format!("{}\t{}", codes.join(","), tops.join(","))
                    }
                    None => "-\t-".to_string(),
                };
                text.push_str(&format!("{label}\t{k}\t{first}\t{last}\t{from}\t{}\t{}\t{}\t{face}\n", cls.join(" "), st.join(" "), rr.join(" ")));
            }
            Ok(text)
        })
        .collect::<std::result::Result<_, _>>()?;
    let body: String = lines.concat();
    let figures = body.lines().count();
    write_new(out, body.as_bytes())?;
    println!("RING_PARTS rows={} figures={figures} mark={mark} ground={ground}", rows.len());
    Ok(())
}

/// [measurement] `read-routes UNITS UNITS_SHA CODEC CODEC_SHA TABLE TABLE_SHA STATE STATE_SHA`: **which route codes
/// a move's items**, each row read by two streams with its reference as her act: at each item place of the reference (its place over two,
/// the letters, by threes of items), the means of the fovea's budget's gate, the fovea's share of the written symbol, her own face's share
/// and the joined face's (thousandths), by row kind. A premise read for a price between the two routes (record §6.13): where her face
/// already writes the item and the gate is shut, the place operator is never credited. A reading: nothing is trained.
pub fn read_routes(args: &[String]) -> Result<()> {
    if args.len() != 9 {
        return Err("read-routes UNITS UNITS_SHA CODEC CODEC_SHA TABLE TABLE_SHA STATE STATE_SHA".into());
    }
    use rayon::prelude::*;
    let units = units_of(&args[1], &args[2])?;
    let codec = Codec::from_text(&String::from_utf8(pinned_read(&args[3], &args[4], READ_BUDGET as usize)?)?, units)?;
    let table = String::from_utf8(pinned_read(&args[5], &args[6], READ_BUDGET as usize)?)?;
    let learner = Learner::from_text(std::str::from_utf8(&pinned_read(&args[7], &args[8], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
    let mut rows: Vec<(String, Vec<usize>, usize)> = Vec::new();
    for line in table.lines() {
        let w: Vec<&str> = line.split('\t').collect();
        let [label, prompt, reference] = w[..] else { return Err("a row that is not its label, its prompt and its reference".into()) };
        let mut classes = codec.encode(&prompt.replace("\\n", "\n").into_bytes())?;
        let from = classes.len();
        classes.extend(codec.encode(&reference.replace("\\n", "\n").into_bytes())?);
        let kind: String = label.splitn(3, ':').take(2).collect::<Vec<_>>().join(":");
        rows.push((kind, classes, from));
    }
    let (past, second) = learner.pass.as_ref().map_or((true, false), |p| (p.past, p.second));
    const BUCKETS: usize = 6;
    // [bucket][gate, fovea, hers, joined, meet, places]; then the reference's whole code under the joined face and under the meet
    type Sums = ([[i64; 6]; BUCKETS], i64, i64);
    let per: Vec<(String, Sums)> = rows
        .par_iter()
        .map(|(kind, classes, from)| -> std::result::Result<(String, Sums), String> {
            let acts = [(0, *from, classes.len())];
            let reads = learner.field.strand_budget_at(classes, past, second, if *from < classes.len() { &acts[..] } else { &[] }).map_err(|e| e.to_string())?;
            let mut out = [[0i64; 6]; BUCKETS];
            let (mut joined, mut meet) = (0i64, 0i64);
            let one = 1u128 << holonics_engine::field::FACE_BITS;
            for t in (*from).max(1)..classes.len() {
                let r = reads[t - 1];
                joined += holonics_engine::field::ratio_code((r[3].max(1)) as u128, one);
                meet += holonics_engine::field::ratio_code((r[4].max(1)) as u128, one);
                let off = t - from;
                // the item places in the first buckets, the places after each item (the spaces between items) in the last two
                let b = if off % 2 == 1 { BUCKETS - 2 + usize::from(off / 2 >= 3) } else { (off / 2 / 3).min(BUCKETS - 3) };
                for k in 0..5 {
                    out[b][k] += r[k];
                }
                out[b][5] += 1;
            }
            Ok((kind.clone(), (out, joined, meet)))
        })
        .collect::<std::result::Result<_, _>>()?;
    let mut kinds: Vec<String> = per.iter().map(|(k, _)| k.clone()).collect();
    kinds.sort();
    kinds.dedup();
    let names = ["1..3", "4..6", "7..", "-", "after1..3", "after4.."];
    for k in &kinds {
        for (b, name) in names.iter().enumerate() {
            let mut sum = [0i64; 6];
            for (_, (o, _, _)) in per.iter().filter(|(kk, _)| kk == k) {
                for j in 0..6 {
                    sum[j] += o[b][j];
                }
            }
            if sum[5] == 0 {
                continue;
            }
            let th = |v: i64| v * 1000 / (sum[5] << holonics_engine::field::FACE_BITS);
            println!("ROUTES {k} items={name} places={} gate={} fovea_on_ref={} her_on_ref={} joined_on_ref={} meet_on_ref={} (thousandths)", sum[5], th(sum[0]), th(sum[1]), th(sum[2]), th(sum[3]), th(sum[4]));
        }
        let rows_k = per.iter().filter(|(kk, _)| kk == k).count() as i64;
        let (j, m): (i64, i64) = per.iter().filter(|(kk, _)| kk == k).map(|(_, (_, j, m))| (*j, *m)).fold((0, 0), |a, b| (a.0 + b.0, a.1 + b.1));
        let mb = |v: i64| v * 1000 / (rows_k.max(1) << holonics_engine::field::READ_BITS);
        println!("ROUTES_CODE {k} rows={rows_k} joined_millibits_a_row={} meet_millibits_a_row={}", mb(j), mb(m));
    }
    Ok(())
}

/// [measurement] `read-calibration UNITS UNITS_SHA CODEC CODEC_SHA TABLE
/// TABLE_SHA STATE STATE_SHA`: **each receiver's spread calibrated by its own code**. Each row read by two streams with its reference as her
/// act; at each reference place with the fovea's shares, her face's and the fovea's own face's entropies and realized codes. G5: where the
/// fovea's entropy is under one bit, its realized code over its entropy, by row kind and the answer's item. G6: each receiver's `τ`, its
/// realized code over its entropy summed by the octave of its entropy on the even rows, and on the odd rows the code a row of the joined
/// face, of the meet weighed `1/H` and of the meet weighed `1/(τ H)`, by row kind. A ruler: nothing is trained.
pub fn read_calibration(args: &[String]) -> Result<()> {
    if args.len() != 9 {
        return Err("read-calibration UNITS UNITS_SHA CODEC CODEC_SHA TABLE TABLE_SHA STATE STATE_SHA".into());
    }
    use rayon::prelude::*;
    let units = units_of(&args[1], &args[2])?;
    let codec = Codec::from_text(&String::from_utf8(pinned_read(&args[3], &args[4], READ_BUDGET as usize)?)?, units)?;
    let table = String::from_utf8(pinned_read(&args[5], &args[6], READ_BUDGET as usize)?)?;
    let learner = Learner::from_text(std::str::from_utf8(&pinned_read(&args[7], &args[8], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
    let mut rows: Vec<(String, Vec<usize>, usize)> = Vec::new();
    for line in table.lines() {
        let w: Vec<&str> = line.split('\t').collect();
        let [label, prompt, reference] = w[..] else { return Err("a row that is not its label, its prompt and its reference".into()) };
        let mut classes = codec.encode(&prompt.replace("\\n", "\n").into_bytes())?;
        let from = classes.len();
        classes.extend(codec.encode(&reference.replace("\\n", "\n").into_bytes())?);
        let kind: String = label.splitn(3, ':').take(2).collect::<Vec<_>>().join(":");
        rows.push((kind, classes, from));
    }
    let (past, second) = learner.pass.as_ref().map_or((true, false), |p| (p.past, p.second));
    type Place = (usize, Vec<i64>, Vec<i64>, i128, i128, i64, Vec<u128>);
    let parts: Vec<Vec<(usize, Option<Place>)>> = rows
        .par_iter()
        .map(|(_, classes, from)| -> std::result::Result<Vec<(usize, Option<Place>)>, String> {
            let acts = [(0, *from, classes.len())];
            let got = learner.field.strand_meet_parts(classes, past, second, if *from < classes.len() { &acts[..] } else { &[] }).map_err(|e| e.to_string())?;
            Ok(((*from).max(1)..classes.len()).map(|t| (t - from, got[t - 1].clone())).collect())
        })
        .collect::<std::result::Result<_, _>>()?;
    let octave = |h: i128| -> usize { (128 - (h.max(1) as u128).leading_zeros()) as usize };
    // the fit half and the read half alternate within each kind (a kind's rows in order: even fit, odd read)
    let fit: Vec<bool> = {
        let mut seen: std::collections::BTreeMap<&str, usize> = std::collections::BTreeMap::new();
        rows.iter().map(|(k, _, _)| { let c = seen.entry(k.as_str()).or_insert(0); *c += 1; *c % 2 == 1 }).collect()
    };
    // tau sums on the even rows: [receiver][octave] (realized code, entropy)
    let mut tau = vec![vec![(0i128, 0i128); 129]; 2];
    for (r, places) in parts.iter().enumerate().filter(|(r, _)| fit[*r]) {
        let _ = r;
        for (_, p) in places {
            if let Some((x, cp, cf, hp, hf, _, _)) = p {
                tau[0][octave(*hp)].0 += i128::from(cp[*x]);
                tau[0][octave(*hp)].1 += *hp;
                tau[1][octave(*hf)].0 += i128::from(cf[*x]);
                tau[1][octave(*hf)].1 += *hf;
            }
        }
    }
    let one = 1i128 << holonics_engine::field::READ_BITS;
    // G5, every row: the fovea's realized code over its entropy where its entropy is under one bit, by kind and item bucket
    let mut g5: std::collections::BTreeMap<(String, usize), (i128, i128, u64)> = std::collections::BTreeMap::new();
    for ((kind, _, _), places) in rows.iter().zip(&parts) {
        for (off, p) in places {
            if let Some((x, _, cf, _, hf, _, _)) = p {
                if *hf < one && off % 2 == 0 {
                    let e = g5.entry((kind.clone(), (off / 2 / 3).min(3))).or_insert((0, 0, 0));
                    e.0 += i128::from(cf[*x]);
                    e.1 += *hf;
                    e.2 += 1;
                }
            }
        }
    }
    for ((kind, b), (c, h, n)) in &g5 {
        println!("CALIBRATION_G5 {kind} items={} places={n} fovea_code_over_entropy_hundredths={}", ["1..3", "4..6", "7..9", "10.."][*b], if *h == 0 { 0 } else { c * 100 / h });
    }
    // G6, the odd rows: joined, meet 1/H, meet 1/(tau H), by kind (millibits a row)
    let tau_of = |r: usize, h: i128| -> (i128, i128) { let (c, s) = tau[r][octave(h)]; if s == 0 { (1, 1) } else { (c, s) } };
    // [the formal thread's G8, 06:14 UTC] the switched series: the fovea's face f' = (1 − ρ) u + ρ f, ρ by EM on the even rows of each kind
    // on the fovea's own code of the written symbol (ρ on 2^-30); a named key, so a ruler
    let rho_one: i128 = 1 << holonics_engine::field::MOVE_BITS;
    let a_len = parts.iter().flatten().find_map(|(_, p)| p.as_ref().map(|q| q.6.len())).unwrap_or(1) as i128;
    let u_num: i128 = 1 << holonics_engine::field::FACE_BITS;
    let switched = |fnum: &[u128], r: i128| -> Vec<i64> {
        let tot = (u_num as u128) * a_len as u128 * rho_one as u128;
        fnum.iter().map(|&f| holonics_engine::field::face_code(((rho_one - r) * u_num + r * f as i128).max(1) as u128, tot)).collect()
    };
    let mut rho: std::collections::BTreeMap<String, i128> = std::collections::BTreeMap::new();
    {
        let mut by: std::collections::BTreeMap<String, Vec<i128>> = std::collections::BTreeMap::new();
        for (r, ((kind, _, _), places)) in rows.iter().zip(&parts).enumerate() {
            if !fit[r] {
                continue;
            }
            for (_, p) in places {
                if let Some((x, _, _, _, _, _, fnum)) = p {
                    by.entry(kind.clone()).or_default().push(fnum[*x] as i128);
                }
            }
        }
        for (k, fx) in by {
            let mut r = rho_one / 2;
            for _ in 0..200 {
                let s: i128 = fx.iter().map(|&f| { let q = (rho_one - r) * u_num + r * f; if q == 0 { 0 } else { r * f * rho_one / q } }).sum();
                r = (s / fx.len().max(1) as i128).clamp(1, rho_one);
            }
            println!("CALIBRATION_RHO {k} places={} rho_thousandths={}", fx.len(), r * 1000 / rho_one);
            rho.insert(k, r);
        }
    }
    // the ruler's ceiling on the joint code: ρ per kind chosen from eighths by the switched series' own code on the fit half
    let mut rho_joint: std::collections::BTreeMap<String, i128> = std::collections::BTreeMap::new();
    {
        let kinds: std::collections::BTreeSet<String> = rows.iter().map(|(k, _, _)| k.clone()).collect();
        for k in kinds {
            let mut best = (i64::MAX, 0i128);
            for e in 0..=8i128 {
                let r = rho_one * e / 8;
                let code: i64 = rows
                    .par_iter()
                    .zip(&parts)
                    .enumerate()
                    .filter(|(i, ((kk, _, _), _))| fit[*i] && *kk == k)
                    .map(|(_, (_, places))| places.iter().filter_map(|(_, p)| p.as_ref()).map(|(x, cp, _, _, _, _, fnum)| learner.field.series_code(cp, &switched(fnum, r), (1, 1), (1, 1), *x)).sum::<i64>())
                    .sum();
                if code < best.0 {
                    best = (code, r);
                }
            }
            println!("CALIBRATION_RHO_JOINT {k} rho_eighths={}", best.1 * 8 / rho_one);
            rho_joint.insert(k, best.1);
        }
    }
    let codes: Vec<(String, [i64; 7])> = rows
        .par_iter()
        .zip(&parts)
        .enumerate()
        .filter(|(r, _)| !fit[*r])
        .map(|(_, ((kind, _, _), places))| {
            // joined, meet 1/H, meet 1/(tau H), series p f, series tempered p^(1/tau_p) f^(1/tau_f), switched series by the kind's rho
            let mut c = [0i64; 7];
            let r = rho.get(kind).copied().unwrap_or(rho_one / 2);
            let rj = rho_joint.get(kind).copied().unwrap_or(rho_one);
            for (_, p) in places {
                if let Some((x, cp, cf, hp, hf, joined, fnum)) = p {
                    c[5] += learner.field.series_code(cp, &switched(fnum, r), (1, 1), (1, 1), *x);
                    c[6] += learner.field.series_code(cp, &switched(fnum, rj), (1, 1), (1, 1), *x);
                    c[0] += joined;
                    c[1] += learner.field.meet_code(cp, cf, *hp, *hf, *x);
                    let ((cpn, spn), (cfn, sfn)) = (tau_of(0, *hp), tau_of(1, *hf));
                    // her spread tau_p H_p = cpn H_p / spn, the fovea's cfn H_f / sfn, over the common denominator spn sfn
                    m_calibrated(&mut c[2], &learner.field, cp, cf, cpn * *hp * sfn, cfn * *hf * spn, *x);
                    c[3] += learner.field.series_code(cp, cf, (1, 1), (1, 1), *x);
                    c[4] += learner.field.series_code(cp, cf, (spn, cpn), (sfn, cfn), *x);
                }
            }
            (kind.clone(), c)
        })
        .collect();
    let mut by: std::collections::BTreeMap<String, ([i64; 7], i64)> = std::collections::BTreeMap::new();
    for (k, c) in codes {
        let e = by.entry(k).or_insert(([0; 7], 0));
        for i in 0..7 {
            e.0[i] += c[i];
        }
        e.1 += 1;
    }
    let mb = |v: i64, n: i64| v * 1000 / (n.max(1) << holonics_engine::field::READ_BITS);
    let (mut tot, mut tn) = ([0i64; 7], 0i64);
    for (k, (c, n)) in &by {
        println!("CALIBRATION_G6 {k} rows={n} joined={} meet={} calibrated={} series={} series_tempered={} switched={} switched_joint={} (millibits a row, read half)", mb(c[0], *n), mb(c[1], *n), mb(c[2], *n), mb(c[3], *n), mb(c[4], *n), mb(c[5], *n), mb(c[6], *n));
        for i in 0..7 {
            tot[i] += c[i];
        }
        tn += n;
    }
    println!("CALIBRATION_G6_ALL rows={tn} joined={} meet={} calibrated={} series={} series_tempered={} switched={} switched_joint={} (millibits a row, read half)", mb(tot[0], tn), mb(tot[1], tn), mb(tot[2], tn), mb(tot[3], tn), mb(tot[4], tn), mb(tot[5], tn), mb(tot[6], tn));
    Ok(())
}

fn m_calibrated(acc: &mut i64, field: &holonics_engine::field::Constitution, cp: &[i64], cf: &[i64], wp: i128, wf: i128, x: usize) {
    *acc += field.meet_code(cp, cf, wp, wf, x);
}

/// [measurement] `read-switch-parts UNITS UNITS_SHA CODEC CODEC_SHA TABLE TABLE_SHA
/// STATE STATE_SHA OUT`: **the operands of a switch read from her state**, each row read by two streams with its reference as her act: at
/// each reference place where the fovea's shares hold a symbol, one line: the row's label, the place, the written symbol, her read there,
/// the question's mean read, her own face's codes (on `2^(−20)` bits), the fovea's own face's numerators (over `2^16 A`) and the question's
/// reads weighed by her own face's share of each written symbol (the formal thread's G10), tab-separated,
/// each a space-separated list. A ruler's dump for a fit on the host (`tools/switch_ruler.py`). A reading: nothing is trained.
pub fn read_switch_parts(args: &[String]) -> Result<()> {
    if args.len() != 10 {
        return Err("read-switch-parts UNITS UNITS_SHA CODEC CODEC_SHA TABLE TABLE_SHA STATE STATE_SHA OUT".into());
    }
    use rayon::prelude::*;
    let units = units_of(&args[1], &args[2])?;
    let codec = Codec::from_text(&String::from_utf8(pinned_read(&args[3], &args[4], READ_BUDGET as usize)?)?, units)?;
    let table = String::from_utf8(pinned_read(&args[5], &args[6], READ_BUDGET as usize)?)?;
    let learner = Learner::from_text(std::str::from_utf8(&pinned_read(&args[7], &args[8], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
    let out = Path::new(&args[9]);
    if out.exists() {
        return Err(format!("{} exists", out.display()).into());
    }
    // a lined row's acts (its known record's and its own, `tools/lined_panel.py`'s `A2,Q`),
    // its own act's question from the place its line field gives
    let mut rows: Vec<(String, Vec<usize>, usize, Vec<(usize, usize, usize)>)> = Vec::new();
    for line in table.lines() {
        let w: Vec<&str> = line.split('\t').collect();
        let (label, prompt, reference, lined) = match w[..] {
            [label, prompt, reference] => (label, prompt, reference, None),
            [label, prompt, reference, lined] => (label, prompt, reference, Some(lined)),
            _ => return Err("a row that is not its label, its prompt, its reference and its line field where it holds one".into()),
        };
        let prompt_bytes = prompt.replace("\\n", "\n").into_bytes();
        let mut classes = codec.encode(&prompt_bytes)?;
        let from = classes.len();
        classes.extend(codec.encode(&reference.replace("\\n", "\n").into_bytes())?);
        let acts = lined_acts(&codec, &prompt_bytes, lined, from, classes.len())?;
        rows.push((label.to_string(), classes, from, acts));
    }
    let (past, second) = learner.pass.as_ref().map_or((true, false), |p| (p.past, p.second));
    let dw = learner.field.declaration.width;
    let join = |v: &[i64]| v.iter().map(i64::to_string).collect::<Vec<_>>().join(" ");
    let lines: Vec<String> = rows
        .par_iter()
        .map(|(label, classes, from, acts)| -> std::result::Result<String, String> {
            let acts_s: &[(usize, usize, usize)] = &acts[..];
            // the question of the act the reference stands in: the passage's first place, or the lined row's own question
            let q0 = acts.last().map_or(0, |&(q, _, _)| q);
            let parts = learner.field.strand_meet_parts(classes, past, second, acts_s).map_err(|e| e.to_string())?;
            let all: Vec<usize> = (0..classes.len()).collect();
            let reads = learner.field.strand_reads_at(classes, past, second, acts_s, &all).map_err(|e| e.to_string())?;
            // [the formal thread's G55] where the keys read the head's strand face, that face in the question's column
            let q = if learner.field.fovea.as_ref().is_some_and(|f| f.head_face) {
                learner.field.strand_head_mean(classes, past, second, acts_s, q0, *from).map_err(|e| e.to_string())?.0
            } else {
                holonics_engine::field::fovea::FoveaRows::question_mean(&reads, q0, *from, dw)
            };
            let qs = join(&q.iter().map(|&v| i64::from(v)).collect::<Vec<_>>());
            // [the formal thread's G10] the question's reads weighed by her own face's share of each written symbol (on 2^-16): what every
            // set's rows share, the template, weighs most
            let budget = learner.field.strand_budget_at(classes, past, second, acts_s).map_err(|e| e.to_string())?;
            let (mut qw, mut wsum) = (vec![0i128; dw], 0i128);
            for p in q0 + 1..*from {
                let wp = i128::from(budget[p - 1][2]);
                wsum += wp;
                for (j, slot) in qw.iter_mut().enumerate() {
                    *slot += wp * i128::from(reads[p][j]);
                }
            }
            let qws = join(&qw.iter().map(|&v| if wsum == 0 { 0 } else { holonics_engine::field::div_nearest(v, wsum) as i64 }).collect::<Vec<_>>());
            let mut out = String::new();
            for t in (*from).max(1)..classes.len() {
                if let Some((x, cp, _, _, _, _, fnum)) = &parts[t - 1] {
                    let r: Vec<i64> = reads[t].iter().map(|&v| i64::from(v)).collect();
                    let f: Vec<i64> = fnum.iter().map(|&v| v as i64).collect();
                    out.push_str(&format!("{label}\t{}\t{x}\t{}\t{qs}\t{}\t{}\t{qws}\n", t - from, join(&r), join(cp), join(&f)));
                }
            }
            Ok(out)
        })
        .collect::<std::result::Result<_, _>>()?;
    write_new(out, lines.concat().as_bytes())?;
    println!("SWITCH_PARTS rows={}", rows.len());
    Ok(())
}

/// [measurement] **The news level's single change point over a question**: her own face's share of
/// each written symbol at places 1 to `from − 1` (`strand_budget_at`), its code, and the split into two runs whose mean news most
/// separates, a rise (`n1 n2 / n (m2 − m1)²` with `m2 > m1`, on the code's grain, compared as rationals): the first place of the later
/// run, 0 where no split rises. A ruler's read of where a question's template ends and its operand begins.
fn news_edge(field: &holonics_engine::field::Constitution, classes: &[usize], from: usize, past: bool, second: bool, acts: &[(usize, usize, usize)]) -> std::result::Result<usize, String> {
    let routes = field.strand_budget_at(classes, past, second, acts).map_err(|e| e.to_string())?;
    let one = 1u128 << holonics_engine::field::FACE_BITS;
    let code = |t: usize| -> i64 { holonics_engine::field::ratio_code((routes[t - 1][2].max(1)) as u128, one) };
    let c: Vec<i128> = (1..from).map(|t| i128::from(code(t))).collect();
    let total: i128 = c.iter().sum();
    let n = c.len() as i128;
    let mut best = (0i128, 1i128, 0usize);
    let mut left = 0i128;
    for k in 1..c.len() {
        left += c[k - 1];
        let (n1, n2) = (k as i128, n - k as i128);
        let diff = (total - left) * n1 - left * n2; // (m2 − m1) n1 n2
        if diff <= 0 {
            continue;
        }
        // the separation n1 n2 / n (m2 − m1)² = diff² / (n n1 n2)
        let (num, den) = (diff / 1024 * (diff / 1024), n * n1 * n2);
        if num * best.1 > best.0 * den {
            best = (num, den, k + 1);
        }
    }
    Ok(best.2)
}

/// [measurement] `read-kind-parts UNITS UNITS_SHA CODEC CODEC_SHA TABLE TABLE_SHA STATE
/// STATE_SHA OUT [head]`: **the fovea's hypotheses without the kinds' key**, each row read by two streams with its reference as her act: at each
/// reference place one line, the row's label, the place's offset from the act's first place, the written symbol, her own face's codes (on
/// `2^(−20)` bits), the question's mean read (on `2^(−16)`) and each hypothesis as `class:evidence:kind` (its evidence on `2^(−20)` bits
/// with no kind's log-weight; [`holonics_engine::field::Constitution::strand_kind_parts`]) and the kinds' log-weights the field gives the
/// place (on `2^(−16)` bits), and with `head` the question's head's mean read (her reads before G17's change point of her news), tab-separated,
/// for `tools/kind_ruler.py`. A
/// reading: nothing is trained.
pub fn read_kind_parts(args: &[String]) -> Result<()> {
    if args.len() < 10 || args[10..].iter().any(|w| w != "head" && w != "stop" && w != "lined" && w != "reads") {
        return Err("read-kind-parts UNITS UNITS_SHA CODEC CODEC_SHA TABLE TABLE_SHA STATE STATE_SHA OUT [head] [stop] [lined] [reads]".into());
    }
    let head = args[10..].iter().any(|w| w == "head");
    // with `reads`, her read at each place last on its line (the unit kinds' key reads it)
    let with_reads = args[10..].iter().any(|w| w == "reads");
    // [the formal thread's G34] with `lined`, each row laid as a training region lays its records: its kind's previous row (the kind's
    // last for its first) as a known record, its line end, then the row, each an act, the row's reference closed by its line end; the
    // edges read off the earlier act where it maps (`FoveaRows::span_by_earlier_act`), else the news change points, both printed
    let lined = args[10..].iter().any(|w| w == "lined");
    // [the formal thread's G31] with `stop`, each row read as a training stream holds it: a line end before its question (so the place
    // before the question stands) and one after its reference (the stop place), its act from the question's first place
    let stop = args[10..].iter().any(|w| w == "stop");
    use rayon::prelude::*;
    let units = units_of(&args[1], &args[2])?;
    let codec = Codec::from_text(&String::from_utf8(pinned_read(&args[3], &args[4], READ_BUDGET as usize)?)?, units)?;
    let table = String::from_utf8(pinned_read(&args[5], &args[6], READ_BUDGET as usize)?)?;
    let learner = Learner::from_text(std::str::from_utf8(&pinned_read(&args[7], &args[8], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
    let out = Path::new(&args[9]);
    if out.exists() {
        return Err(format!("{} exists", out.display()).into());
    }
    let mut rows: Vec<(String, Vec<usize>, usize, Vec<(usize, usize, usize)>)> = Vec::new();
    let table_rows: Vec<(String, String, String)> = table
        .lines()
        .map(|line| -> std::result::Result<(String, String, String), String> {
            let w: Vec<&str> = line.split('\t').collect();
            let [label, prompt, reference] = w[..] else { return Err("a row that is not its label, its prompt and its reference".into()) };
            Ok((label.to_string(), prompt.replace("\\n", "\n"), reference.replace("\\n", "\n")))
        })
        .collect::<std::result::Result<_, _>>()?;
    let kind_of = |label: &str| label.splitn(3, ':').take(2).collect::<Vec<_>>().join(":");
    for (i, (label, prompt, reference)) in table_rows.iter().enumerate() {
        if lined {
            let kind = kind_of(label);
            let same: Vec<usize> = (0..table_rows.len()).filter(|&j| kind_of(&table_rows[j].0) == kind).collect();
            let at = same.iter().position(|&j| j == i).unwrap_or(0);
            let (_, p2, r2) = &table_rows[same[(at + same.len() - 1) % same.len()]];
            let mut classes = codec.encode(p2.as_bytes())?;
            let a2 = classes.len();
            classes.extend(codec.encode(format!("{r2}\n").as_bytes())?);
            let q = classes.len();
            classes.extend(codec.encode(prompt.as_bytes())?);
            let from = classes.len();
            classes.extend(codec.encode(format!("{reference}\n").as_bytes())?);
            let acts = vec![(0, a2, q), (q, from, classes.len())];
            rows.push((label.clone(), classes, from, acts));
            continue;
        }
        let (pre, post) = if stop { ("\n", "\n") } else { ("", "") };
        let mut classes = codec.encode(format!("{pre}{prompt}").as_bytes())?;
        let from = classes.len();
        classes.extend(codec.encode(format!("{reference}{post}").as_bytes())?);
        let q0 = usize::from(stop);
        let acts = if from < classes.len() { vec![(q0, from, classes.len())] } else { Vec::new() };
        rows.push((label.clone(), classes, from, acts));
    }
    let (past, second) = learner.pass.as_ref().map_or((true, false), |p| (p.past, p.second));
    let dw = learner.field.declaration.width;
    let join = |v: &[i64]| v.iter().map(i64::to_string).collect::<Vec<_>>().join(" ");
    let lines: Vec<String> = rows
        .par_iter()
        .map(|(label, classes, from, acts)| -> std::result::Result<String, String> {
            let acts_s: &[(usize, usize, usize)] = &acts[..];
            let q0 = acts.last().map_or(0, |&(q, _, _)| q);
            let parts = learner.field.strand_kind_parts(classes, past, second, acts_s).map_err(|e| e.to_string())?;
            let all: Vec<usize> = (0..classes.len()).collect();
            let reads = learner.field.strand_reads_at(classes, past, second, acts_s, &all).map_err(|e| e.to_string())?;
            let q = holonics_engine::field::fovea::FoveaRows::question_mean(&reads, q0, *from, dw);
            let qs = join(&q.iter().map(|&v| i64::from(v)).collect::<Vec<_>>());
            // [the formal thread's G28] with `head`, the question's head's mean read: her reads at the places before the news level's change
            // point (G17's edge), zeros where no split rises; [G31] then the question's first place, the head's end and the operand's end
            let hs = if head {
                // the engine's own head (her face's codes before the fovea, `FoveaRows::head_end`)
                let (h, end, tail) = learner.field.strand_head_mean(classes, past, second, acts_s, q0, *from).map_err(|e| e.to_string())?;
                // [G34] the edges read off the earlier act where it maps, the news change points after them
                let (e2, t2) = holonics_engine::field::fovea::FoveaRows::span_by_earlier_act(classes, acts_s, acts_s.len().saturating_sub(1)).unwrap_or((end, tail));
                format!("\t{}\t{q0} {e2} {t2} {from} {end} {tail}", join(&h.iter().map(|&v| i64::from(v)).collect::<Vec<_>>()))
            } else {
                String::new()
            };
            let mut out = String::new();
            for t in (*from).max(1)..classes.len() {
                let (x, cp, lags, terms) = &parts[t - 1];
                let hy: Vec<String> = lags.iter().map(|(c, e, k, at)| format!("{c}:{e}:{k}:{at}")).collect();
                let rs = if with_reads { format!("\t{}", join(&reads[t].iter().map(|&v| i64::from(v)).collect::<Vec<_>>())) } else { String::new() };
                out.push_str(&format!("{label}\t{}\t{x}\t{}\t{qs}\t{}\t{}{hs}{rs}\n", t - from, join(cp), hy.join(" "), join(terms)));
            }
            Ok(out)
        })
        .collect::<std::result::Result<_, _>>()?;
    write_new(out, lines.concat().as_bytes())?;
    println!("KIND_PARTS rows={}", rows.len());
    Ok(())
}

/// [measurement] `read-copy-terms UNITS UNITS_SHA CODEC CODEC_SHA TABLE TABLE_SHA STATE
/// STATE_SHA`: **a copy's two terms**, each row read by two streams with its reference as her act. G15: the place of the largest rise of her
/// news over the question (`c_t − c_(t−1)`, her own face's code of each written symbol at places 2 to the act's first), against the
/// operand's first place (the place after the question's first space: a ruler's parse of the row, never the machine's), by row kind. G14:
/// at the reference's items, the held lags' own face (their shares by class over their own whole share) on the reference, and their share
/// among every kind, by row kind and the answer's item. A ruler: nothing is trained.
pub fn read_copy_terms(args: &[String]) -> Result<()> {
    if args.len() != 9 {
        return Err("read-copy-terms UNITS UNITS_SHA CODEC CODEC_SHA TABLE TABLE_SHA STATE STATE_SHA".into());
    }
    use rayon::prelude::*;
    let units = units_of(&args[1], &args[2])?;
    let codec = Codec::from_text(&String::from_utf8(pinned_read(&args[3], &args[4], READ_BUDGET as usize)?)?, units)?;
    let table = String::from_utf8(pinned_read(&args[5], &args[6], READ_BUDGET as usize)?)?;
    let learner = Learner::from_text(std::str::from_utf8(&pinned_read(&args[7], &args[8], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
    let mut rows: Vec<(String, Vec<usize>, usize, usize)> = Vec::new();
    for line in table.lines() {
        let w: Vec<&str> = line.split('\t').collect();
        let [label, prompt, reference] = w[..] else { return Err("a row that is not its label, its prompt and its reference".into()) };
        let pb = prompt.replace("\\n", "\n").into_bytes();
        let operand = pb.iter().position(|&b| b == b' ').map_or(0, |p| p + 1);
        let mut classes = codec.encode(&pb)?;
        let from = classes.len();
        classes.extend(codec.encode(&reference.replace("\\n", "\n").into_bytes())?);
        let kind: String = label.splitn(3, ':').take(2).collect::<Vec<_>>().join(":");
        rows.push((kind, classes, from, operand));
    }
    let (past, second) = learner.pass.as_ref().map_or((true, false), |p| (p.past, p.second));
    // per row: (kind, edge == operand, per item bucket (held own face on ref, held share among kinds, places))
    let per: Vec<(String, bool, [(i64, i64, i64); 3])> = rows
        .par_iter()
        .map(|(kind, classes, from, operand)| -> std::result::Result<(String, bool, [(i64, i64, i64); 3]), String> {
            let acts = [(0, *from, classes.len())];
            let acts_s: &[(usize, usize, usize)] = if *from < classes.len() { &acts[..] } else { &[] };
            let edge = news_edge(&learner.field, classes, *from, past, second, acts_s)?;
            let kinds = learner.field.strand_kind_shares(classes, past, second, acts_s).map_err(|e| e.to_string())?;
            let mut items = [(0i64, 0i64, 0i64); 3];
            for t in *from..classes.len() {
                let off = t - from;
                if off % 2 == 1 {
                    continue;
                }
                let b = (off / 2 / 3).min(2);
                let (ks, priors) = &kinds[t];
                let Some(held) = ks.first() else { continue };
                let w0: i64 = held.iter().map(|&(_, f)| f).sum();
                let wall: i64 = w0 + ks.get(1).map_or(0, |m| m.iter().map(|&(_, f)| f).sum::<i64>()) + priors.iter().map(|&(_, _, f)| f).sum::<i64>();
                let on: i64 = held.iter().filter(|&&(u, _)| u == classes[t]).map(|&(_, f)| f).sum();
                items[b].0 += if w0 == 0 { 0 } else { on * 1000 / w0 };
                items[b].1 += if wall == 0 { 0 } else { w0 * 1000 / wall };
                items[b].2 += 1;
            }
            Ok((kind.clone(), edge == *operand, items))
        })
        .collect::<std::result::Result<_, _>>()?;
    let mut kinds: Vec<String> = per.iter().map(|(k, _, _)| k.clone()).collect();
    kinds.sort();
    kinds.dedup();
    for k in &kinds {
        let rows_k: Vec<&(String, bool, [(i64, i64, i64); 3])> = per.iter().filter(|(kk, _, _)| kk == k).collect();
        let hits = rows_k.iter().filter(|(_, e, _)| *e).count();
        println!("COPY_EDGE {k} rows={} edge_at_operand={hits}", rows_k.len());
        for (b, name) in ["1..3", "4..6", "7.."].iter().enumerate() {
            let (o, w, n) = rows_k.iter().fold((0i64, 0i64, 0i64), |a, (_, _, it)| (a.0 + it[b].0, a.1 + it[b].1, a.2 + it[b].2));
            if n > 0 {
                println!("COPY_LAGS {k} items={name} places={n} held_own_on_ref={} held_among_kinds={} (thousandths)", o / n, w / n);
            }
        }
    }
    Ok(())
}

/// [measurement] `read-act-reads UNITS UNITS_SHA CODEC CODEC_SHA TABLE TABLE_SHA STATE STATE_SHA OUT`: **her read
/// at her act's first place**, each row read by two streams with its reference after its prompt (the reference her act), one line a row:
/// its label, then her read there (`D` integers on `2^(−16)`). A premise read before a part that reads her state at that place (the
/// prior's centres read from her state, GUESS_F20's miss): whether the read tells one move from another is a ruler's fit on it
/// (`tools/act_read_ruler.py`). A reading: nothing is trained.
pub fn read_act_reads(args: &[String]) -> Result<()> {
    if args.len() != 10 && !(args.len() == 11 && args[10].starts_with("question=")) {
        return Err("read-act-reads UNITS UNITS_SHA CODEC CODEC_SHA TABLE TABLE_SHA STATE STATE_SHA OUT [question=K]".into());
    }
    // `question=K`: her read at each of the question's first K places as well, one line each after the act's
    // (labelled `LABEL@q`), for a read of where the move's key stands apart from its set
    let question: usize = args.get(10).and_then(|a| a.strip_prefix("question=")).map_or(Ok(0), str::parse).map_err(|_| "question=K whose K is not a count")?;
    use rayon::prelude::*;
    let units = units_of(&args[1], &args[2])?;
    let codec = Codec::from_text(&String::from_utf8(pinned_read(&args[3], &args[4], READ_BUDGET as usize)?)?, units)?;
    let table = String::from_utf8(pinned_read(&args[5], &args[6], READ_BUDGET as usize)?)?;
    let learner = Learner::from_text(std::str::from_utf8(&pinned_read(&args[7], &args[8], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
    let out = Path::new(&args[9]);
    if out.exists() {
        return Err(format!("{} exists", out.display()).into());
    }
    let mut rows: Vec<(String, Vec<usize>, usize)> = Vec::new();
    for line in table.lines() {
        let w: Vec<&str> = line.split('\t').collect();
        let [label, prompt, reference] = w[..] else { return Err("a row that is not its label, its prompt and its reference".into()) };
        let mut classes = codec.encode(&prompt.replace("\\n", "\n").into_bytes())?;
        let from = classes.len();
        classes.extend(codec.encode(&reference.replace("\\n", "\n").into_bytes())?);
        rows.push((label.to_string(), classes, from));
    }
    let (past, second) = learner.pass.as_ref().map_or((true, false), |p| (p.past, p.second));
    let lines: Vec<String> = rows
        .par_iter()
        .map(|(label, classes, from)| -> std::result::Result<String, String> {
            let acts = [(0, *from, classes.len())];
            let mut places = vec![*from];
            places.extend((1..=question.min(from.saturating_sub(1))).map(|q| q));
            let r = learner.field.strand_reads_at(classes, past, second, &acts, &places).map_err(|e| e.to_string())?;
            let line = |v: &[i32]| v.iter().map(i32::to_string).collect::<Vec<_>>().join(" ");
            let mut out = format!("{label}\t{}\n", line(&r[0]));
            for (q, v) in places.iter().zip(&r).skip(1) {
                out.push_str(&format!("{label}@{q}\t{}\n", line(v)));
            }
            Ok(out)
        })
        .collect::<std::result::Result<_, _>>()?;
    write_new(out, lines.concat().as_bytes())?;
    println!("ACT_READS rows={}", rows.len());
    Ok(())
}

/// [measurement] **What a fovea placed by her own coincidences would read**
/// (`read-fovea UNITS UNITS_SHA CODEC CODEC_SHA TABLE TABLE_SHA STATE STATE_SHA`), a premise read before the part is built: each row read by
/// two streams with its reference after its prompt; at each answer place `i` the evidence for each lag `d` is the code her own face gave
/// the agreeing places, summed back from `i − 1` while `u_(i−k) = u_(i−k−d)` (a disagreement ends it, the fovea's release), and the
/// fovea's share of each lag is its weight `2^E_d` in the partition with the hypothesis of no source (weight one). "Her face" here is the
/// face of the strand pass with her act ([`holonics_engine::field::Constitution::strand_faces_acted`]): on a state with a fovea it is the
/// joined face, her face read through the fovea's map, and the lags' evidence is read from its codes. Two lines are printed. `FOVEA`, by
/// row kind: the mass this ruler's fovea puts on the reference's symbol, its whole share, and the mass the face puts on it, each a mean of
/// masses over the answer places (in thousandths; `−log₂` of a mean mass stands under the mean code by Jensen's gap). `FOVEA_ITEM`, by row
/// kind, by the answer's item (three to a bucket, the last open) and by side (`item` its letter, `after` the place after it):
/// `face_millibits`, the mean code the face gives the reference's symbol, and `two_receivers_millibits`, the mean code of this ruler's
/// partition, its lag shares reading their lags' symbols whole and the no-source share handed to the face. A reading: nothing is built or
/// trained.
pub fn read_fovea(args: &[String]) -> Result<()> {
    if args.len() != 9 {
        return Err("read-fovea UNITS UNITS_SHA CODEC CODEC_SHA TABLE TABLE_SHA STATE STATE_SHA".into());
    }
    let units = units_of(&args[1], &args[2])?;
    let codec = Codec::from_text(&String::from_utf8(pinned_read(&args[3], &args[4], READ_BUDGET as usize)?)?, units)?;
    let table = String::from_utf8(pinned_read(&args[5], &args[6], READ_BUDGET as usize)?)?;
    let learner = Learner::from_text(std::str::from_utf8(&pinned_read(&args[7], &args[8], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
    let unescape = |t: &str| -> std::result::Result<Vec<u8>, String> {
        match t.strip_prefix("hex:") {
            Some(h) if h.len() % 2 == 0 => (0..h.len()).step_by(2).map(|k| u8::from_str_radix(&h[k..k + 2], 16).map_err(|e| e.to_string())).collect(),
            Some(_) => Err("a hex row of an odd count of digits".into()),
            None => Ok(t.replace("\\n", "\n").into_bytes()),
        }
    };
    let mut rows: Vec<(String, Vec<usize>, usize)> = Vec::new();
    for line in table.lines() {
        let w: Vec<&str> = line.split('\t').collect();
        let [label, prompt, reference] = w[..] else { return Err("a row that is not its label, its prompt and its reference".into()) };
        let mut classes = codec.encode(&unescape(prompt)?)?;
        let from = classes.len();
        classes.extend(codec.encode(&unescape(reference)?)?);
        let kind: String = label.splitn(3, ':').take(2).collect::<Vec<_>>().join(":");
        rows.push((kind, classes, from));
    }
    let (past, second) = learner.pass.as_ref().map_or((true, false), |p| (p.past, p.second));
    use rayon::prelude::*;
    let one: u128 = 1 << holonics_engine::field::READ_BITS;
    // by the answer's item (its place over two, a letter and the space after it) and by side, her face's
    // code of the reference symbol against the code two receivers would give it, the fovea's lag shares each reading its lag's symbol
    // whole and the no-source share handed to her face (the formal record §4.3's partition, at its ceiling): `[bucket][side] (face, two, n)`
    const BUCKETS: usize = 5;
    type Items = [[(i128, i128, u64); 2]; BUCKETS];
    let per: Vec<(String, u128, u128, u128, u64, Items)> = rows
        .par_iter()
        .map(|(kind, classes, from)| -> std::result::Result<(String, u128, u128, u128, u64, Items), String> {
            let mut items: Items = [[(0, 0, 0); 2]; BUCKETS];
            let acts = [(0, *from, classes.len())];
            let faces = learner.field.strand_faces_acted(classes, past, second, if *from < classes.len() { &acts[..] } else { &[] }).map_err(|e| e.to_string())?;
            // the code her face gave each place's symbol, on the code's grain (place 0 has no face)
            let code: Vec<i64> = (0..classes.len()).map(|t| if t == 0 { 0 } else { holonics_engine::field::ratio_code(faces[t].masses[classes[t]], faces[t].total) }).collect();
            let (mut on_true, mut share_all, mut face_true, mut n) = (0u128, 0u128, 0u128, 0u64);
            for i in (*from).max(2)..classes.len() {
                // evidence a lag, in bits on the code's grain
                let mut lags: Vec<(usize, i64)> = Vec::new();
                for d in 1..i - 1 {
                    let mut e = 0i64;
                    let mut k = 1;
                    while k + d <= i && classes[i - k] == classes[i - k - d] {
                        e += code[i - k];
                        k += 1;
                    }
                    if k > 1 {
                        lags.push((d, e));
                    }
                }
                let top = lags.iter().map(|&(_, e)| e).max().unwrap_or(0).max(0);
                // weights 2^(E − top) on 2^-20, the no-source hypothesis 2^(−top)
                let weight = |e: i64| -> u128 {
                    let x = (e - top).max(-(60 << holonics_engine::field::READ_BITS));
                    let whole = (-x) >> holonics_engine::field::READ_BITS;
                    if whole >= 60 { 0 } else { one >> whole }
                };
                let none = weight(0);
                let total: u128 = none + lags.iter().map(|&(_, e)| weight(e)).sum::<u128>();
                let on: u128 = lags.iter().filter(|&&(d, _)| classes[i - d] == classes[i]).map(|&(_, e)| weight(e)).sum();
                let all: u128 = total - none;
                on_true += on * one / total.max(1);
                {
                    let face_p = faces[i].masses[classes[i]] * one / faces[i].total.max(1);
                    let two = (on * one + none * face_p) / total.max(1);
                    let code = |q: u128| -> i128 { i128::from(holonics_engine::field::ratio_code(q.max(1), one)) };
                    let off = i - from;
                    let b = (off / 2 / 3).min(BUCKETS - 1);
                    let side = off % 2;
                    let cell = &mut items[b][side];
                    cell.0 += code(face_p);
                    cell.1 += code(two);
                    cell.2 += 1;
                }
                share_all += all * one / total.max(1);
                face_true += faces[i].masses[classes[i]] * one / faces[i].total.max(1);
                n += 1;
            }
            Ok((kind.clone(), on_true, share_all, face_true, n, items))
        })
        .collect::<std::result::Result<_, String>>()?;
    let mut by: std::collections::BTreeMap<String, (u128, u128, u128, u64)> = std::collections::BTreeMap::new();
    let mut by_item: std::collections::BTreeMap<String, Items> = std::collections::BTreeMap::new();
    for (k, _, _, _, _, items) in &per {
        let e = by_item.entry(k.clone()).or_insert([[(0, 0, 0); 2]; BUCKETS]);
        for (eb, ib) in e.iter_mut().zip(items) {
            for (ec, ic) in eb.iter_mut().zip(ib) {
                ec.0 += ic.0;
                ec.1 += ic.1;
                ec.2 += ic.2;
            }
        }
    }
    for (k, a, b, c, n, _) in per {
        let e = by.entry(k).or_default();
        e.0 += a;
        e.1 += b;
        e.2 += c;
        e.3 += n;
    }
    for (k, (a, b, c, n)) in by {
        let m = |x: u128| (x * 1000) / (u128::from(n.max(1)) * one);
        println!("FOVEA {k} places={n} fovea_on_reference={} fovea_share={} face_on_reference={} (thousandths)", m(a), m(b), m(c));
    }
    for (k, items) in by_item {
        for (b, cells) in items.iter().enumerate() {
            for (side, &(face, two, n)) in cells.iter().enumerate() {
                if n > 0 {
                    let bits = |x: i128| x * 1000 / (i128::from(n) << holonics_engine::field::READ_BITS);
                    println!(
                        "FOVEA_ITEM {k} items={}..{} {} places={n} face_millibits={} two_receivers_millibits={}",
                        3 * b + 1,
                        if b + 1 == BUCKETS { "".to_string() } else { (3 * b + 3).to_string() },
                        if side == 0 { "item" } else { "after" },
                        bits(face),
                        bits(two)
                    );
                }
            }
        }
    }
    Ok(())
}

/// [definition] `found-fovea STATE STATE_SHA OUT [planted]`: **the state with a fovea** ([`holonics_engine::field::
/// Learner::with_fovea`]), its map at zero (every face kept). With `planted`, the map is set off zero (a parity's state, a ruler's
/// founding, never the line's).
pub fn found_fovea(args: &[String]) -> Result<()> {
    // `preview`: on a state whose fovea reads, the parafovea's map laid after its own at zero; `preview planted`
    // plants both maps for a parity
    let preview = args.get(4).is_some_and(|w| w == "preview");
    // `mirror`: on a state whose fovea reads, its hypotheses take the lags that grow by two beside the held ones
    if args.len() == 5 && args[4] == "mirror" {
        let mut out = Learner::from_text(std::str::from_utf8(&pinned_read(&args[1], &args[2], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
        let f = out.field.fovea.as_mut().ok_or("a mirror on a field with no fovea")?;
        f.mirror = true;
        let path = Path::new(&args[3]);
        if path.exists() {
            return Err(format!("{} exists", path.display()).into());
        }
        println!("FOUND_FOVEA_MIRROR alphabet={}", out.field.declaration.alphabet);
        write_new(path, out.to_text().as_bytes())?;
        return Ok(());
    }
    // `prior H`: on a state whose fovea's mirror reads, the prior relative to her act, `H` centres at zero; `prior H
    // planted` sets each centre off zero for a parity
    if (args.len() == 6 || args.len() == 7) && args[4] == "prior" {
        let count: usize = args[5].parse().map_err(|_| "a prior whose count is not a count")?;
        let learner = Learner::from_text(std::str::from_utf8(&pinned_read(&args[1], &args[2], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
        let mut out = learner.with_fovea_prior(count).map_err(|e| e.to_string())?;
        if args.len() == 7 {
            if args[6] != "planted" {
                return Err("found-fovea STATE STATE_SHA OUT prior H [planted]".into());
            }
            let f = out.field.fovea.as_mut().ok_or("no fovea")?;
            let one = 1i32 << holonics_engine::field::FACE_BITS;
            for (h, v) in f.prior.iter_mut().enumerate() {
                *v = if h % 2 == 0 { one * (h as i32 + 1) } else { -(one / 2) };
            }
        }
        let path = Path::new(&args[3]);
        if path.exists() {
            return Err(format!("{} exists", path.display()).into());
        }
        println!("FOUND_FOVEA_PRIOR centres={count}");
        write_new(path, out.to_text().as_bytes())?;
        return Ok(());
    }
    // `asked`: on a state whose fovea's hypotheses are weighed, the kinds read the question too, their new slopes at
    // zero; `asked planted` sets the question's slopes off zero for a parity
    if (args.len() == 5 || args.len() == 6) && args[4] == "asked" {
        let learner = Learner::from_text(std::str::from_utf8(&pinned_read(&args[1], &args[2], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
        let mut out = learner.with_fovea_asked().map_err(|e| e.to_string())?;
        if args.len() == 6 {
            if args[5] != "planted" {
                return Err("found-fovea STATE STATE_SHA OUT asked [planted]".into());
            }
            let f = out.field.fovea.as_mut().ok_or("no fovea")?;
            let (k, dw, sw) = (f.kinds(), f.width, f.slope_width());
            let one = 1i32 << holonics_engine::field::FACE_BITS;
            for kk in 0..k {
                for j in 0..dw {
                    f.weigh[kk * sw + dw + j] = (((kk * 5 + j * 3) % 7) as i32 - 3) * one * 4;
                }
            }
        }
        let path = Path::new(&args[3]);
        if path.exists() {
            return Err(format!("{} exists", path.display()).into());
        }
        println!("FOUND_FOVEA_ASKED kinds={}", out.field.fovea.as_ref().map_or(0, |f| f.kinds()));
        write_new(path, out.to_text().as_bytes())?;
        return Ok(());
    }
    // `switched [planted | FIT]`: on a state whose fovea's shares join her face under the fovea's budget, the switched
    // series in place of the meet, its switch at zero, set off zero for a parity (`planted`), or founded from a ruler's fit (`FIT`, the
    // switch's line: its slopes over the question on 2^-24 and its bias on 2^-16, `tools/switch_ruler.py … found=FIT`)
    if (args.len() == 5 || args.len() == 6) && args[4] == "switched" {
        let mut out = Learner::from_text(std::str::from_utf8(&pinned_read(&args[1], &args[2], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
        if !out.field.heard.as_ref().is_some_and(|h| h.join == holonics_engine::field::heard::HeardJoin::Fovea) {
            return Err("a switch on a field whose fovea's shares do not join her face".into());
        }
        let total = out.field.material_len();
        let f = out.field.fovea.as_ref().ok_or("a switch on a field with no fovea")?;
        let dw = f.width;
        let switch: Vec<i32> = match args.get(5).map(String::as_str) {
            None => vec![0; dw + 1],
            Some("planted") => {
                let one = 1i32 << holonics_engine::field::FACE_BITS;
                (0..=dw).map(|j| if j == dw { one / 4 } else { (((j * 5 + 2) % 7) as i32 - 3) * one * 4 }).collect()
            }
            Some(fit) => std::fs::read_to_string(fit)?.split_whitespace().map(str::parse::<i32>).collect::<std::result::Result<_, _>>().map_err(|e| e.to_string())?,
        };
        if switch.len() != dw + 1 {
            return Err("a switch's line that is not a slope over the question and a bias".into());
        }
        let mut field = out.field.clone();
        let fv = field.fovea.as_mut().ok_or("no fovea")?;
        fv.meet = false;
        fv.switch = switch;
        let from: Vec<Option<usize>> = (0..field.material_len()).map(|k| (k < total).then_some(k)).collect();
        out = out.with_field_mapped_pub(field, from).map_err(|e| e.to_string())?;
        let path = Path::new(&args[3]);
        if path.exists() {
            return Err(format!("{} exists", path.display()).into());
        }
        println!("FOUND_FOVEA_SWITCHED width={dw}");
        write_new(path, out.to_text().as_bytes())?;
        return Ok(());
    }
    // `kinds FILE`: on a state whose fovea's hypotheses are weighed with the question
    // (`weighed asked`), the kinds' key read from the question alone: the weighing set from FILE's first line (each kind's slopes over her
    // read at zero, its slopes over the question, the two biases; `tools/kind_ruler.py … found=FILE`) and each centre's bias added to its
    // prior from the second, the word `question` declared
    // `kinds FILE [head] [own-centres]`: with `head` the key reads the question's head, and
    // with `own-centres` the fovea's own comparison charges the centres
    if args.len() >= 6 && args[4] == "kinds" {
        let mut out = Learner::from_text(std::str::from_utf8(&pinned_read(&args[1], &args[2], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
        let text = std::fs::read_to_string(&args[5])?;
        let mut lines = text.lines();
        let weigh: Vec<i32> = lines.next().unwrap_or("").split_whitespace().map(str::parse::<i32>).collect::<std::result::Result<_, _>>().map_err(|e| e.to_string())?;
        let adds: Vec<i32> = lines.next().unwrap_or("").split_whitespace().map(str::parse::<i32>).collect::<std::result::Result<_, _>>().map_err(|e| e.to_string())?;
        let f = out.field.fovea.as_mut().ok_or("a kinds' key on a field with no fovea")?;
        // [the formal thread's G53] where the run from the head edge stands, the fit's last two biases are the close's (held at zero: it has
        // no slot) and the run's, which takes the weighing's third bias
        let (mut weigh, mut adds) = (weigh, adds);
        // where the units stand, the fit's biases after the run from the head edge's are the
        // unit kinds', each taking its own slot after it
        // ([the formal thread's V1] and the key's, the last, where it stands)
        let unit_n = if f.units { holonics_engine::field::fovea::UNIT_KINDS + usize::from(f.keyed) + usize::from(f.slipped) } else { 0 };
        if f.head_edge && adds.len() == f.prior.len() + 2 + unit_n && weigh.len() + 1 + unit_n == f.weigh.len() {
            if adds[f.prior.len()] != 0 {
                return Err("a close's bias with no slot to hold it".into());
            }
            weigh.extend_from_slice(&adds[f.prior.len() + 1..]);
            adds.truncate(f.prior.len());
        }
        if !f.asked || f.weigh.len() != weigh.len() || f.prior.len() != adds.len() {
            return Err("a kinds' key on a weighing that does not read the question, or of another shape".into());
        }
        if f.held_read_slopes().is_empty() && weigh.chunks(f.slope_width()).take(f.kinds()).any(|row| row[..f.width].iter().any(|&v| v != 0)) {
            return Err("a kinds' key whose slopes over her read are not at zero".into());
        }
        f.weigh = weigh;
        for (p, a) in f.prior.iter_mut().zip(&adds) {
            *p = p.checked_add(*a).ok_or("a centre's prior that outgrew its word")?;
        }
        f.question_only = true;
        for word in &args[6..] {
            match word.as_str() {
                "head" => f.head = true,
                "own-centres" if !f.own => f.own_centres = true,
                other => return Err(format!("a kinds' key's word that is not `head` or `own-centres`: {other}").into()),
            }
        }
        let path = Path::new(&args[3]);
        if path.exists() {
            return Err(format!("{} exists", path.display()).into());
        }
        println!("FOUND_FOVEA_KINDS kinds={} width={}", f.kinds(), f.width);
        write_new(path, out.to_text().as_bytes())?;
        return Ok(());
    }
    // `edged`: on a state whose fovea's hypotheses are weighed, the acts' edges and the close
    // (its row of slopes at zero)
    // `headedge`: the run from the head edge laid at zero, a kind after the close's
    // `units`: on a state whose fovea's edges stand with its opening unit declared, the
    // units' edges and the run begun at an edge laid at zero, kinds after the run from the head edge
    if args.len() == 5 && args[4] == "units" {
        let learner = Learner::from_text(std::str::from_utf8(&pinned_read(&args[1], &args[2], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
        let out = learner.with_fovea_units().map_err(|e| e.to_string())?;
        let path = Path::new(&args[3]);
        if path.exists() {
            return Err(format!("{} exists", path.display()).into());
        }
        let f = out.field.fovea.as_ref().ok_or("no fovea")?;
        println!("FOUND_FOVEA_UNITS kinds={} biases={}", f.kinds(), f.bias_count());
        write_new(path, out.to_text().as_bytes())?;
        return Ok(());
    }
    // `placed`: on a state whose fovea holds a switch, the switch read at each place laid in
    // (her read's slopes at zero, the running sum's gain at one: the line as it stood)
    if args.len() == 5 && args[4] == "placed" {
        let learner = Learner::from_text(std::str::from_utf8(&pinned_read(&args[1], &args[2], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
        let out = learner.with_fovea_placed().map_err(|e| e.to_string())?;
        let path = Path::new(&args[3]);
        if path.exists() {
            return Err(format!("{} exists", path.display()).into());
        }
        println!("FOUND_FOVEA_PLACED switch={}", out.field.fovea.as_ref().map_or(0, |f| f.switch.len()));
        write_new(path, out.to_text().as_bytes())?;
        return Ok(());
    }
    // `switchfit FILE`: on a state whose switch is read at each place, the switch's line set
    // from FILE's first line (the slopes over the question, the biases, the slopes over her read and the gain, as the state writes them;
    // `s1_switch.py`'s fit), and where FILE has a second line and the key carries its gain, the gain's upper triangle from it
    if args.len() == 6 && args[4] == "switchfit" {
        let mut out = Learner::from_text(std::str::from_utf8(&pinned_read(&args[1], &args[2], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
        let text = std::fs::read_to_string(&args[5])?;
        let mut lines = text.lines();
        let switch: Vec<i32> = lines.next().unwrap_or("").split_whitespace().map(str::parse::<i32>).collect::<std::result::Result<_, _>>().map_err(|e| e.to_string())?;
        let gain: Vec<i64> = lines.next().unwrap_or("").split_whitespace().map(str::parse::<i64>).collect::<std::result::Result<_, _>>().map_err(|e| e.to_string())?;
        let f = out.field.fovea.as_mut().ok_or("a switch's fit on a field with no fovea")?;
        if !f.placed || switch.len() != f.switch.len() {
            return Err(format!("a switch's fit of {} entries on a switch of {} not read at each place, or of another shape", switch.len(), f.switch.len()).into());
        }
        f.switch = switch;
        if !gain.is_empty() {
            if f.gain.len() != gain.len() {
                return Err("a fit's gain that is not the key's upper triangle".into());
            }
            f.gain = gain;
        }
        let path = Path::new(&args[3]);
        if path.exists() {
            return Err(format!("{} exists", path.display()).into());
        }
        println!("FOUND_FOVEA_SWITCHFIT switch={} gain={}", f.switch.len(), f.gain.len());
        write_new(path, out.to_text().as_bytes())?;
        return Ok(());
    }
    // `key`: on a state whose units stand, the key laid at zero, a kind after the units'
    if args.len() == 5 && args[4] == "key" {
        let learner = Learner::from_text(std::str::from_utf8(&pinned_read(&args[1], &args[2], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
        let out = learner.with_fovea_key().map_err(|e| e.to_string())?;
        let path = Path::new(&args[3]);
        if path.exists() {
            return Err(format!("{} exists", path.display()).into());
        }
        let f = out.field.fovea.as_ref().ok_or("no fovea")?;
        println!("FOUND_FOVEA_KEY kinds={} biases={}", f.kinds(), f.bias_count());
        write_new(path, out.to_text().as_bytes())?;
        return Ok(());
    }
    if args.len() == 5 && args[4] == "headedge" {
        let learner = Learner::from_text(std::str::from_utf8(&pinned_read(&args[1], &args[2], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
        let out = learner.with_fovea_head_edge().map_err(|e| e.to_string())?;
        let path = Path::new(&args[3]);
        if path.exists() {
            return Err(format!("{} exists", path.display()).into());
        }
        println!("FOUND_FOVEA_HEAD_EDGE kinds={}", out.field.fovea.as_ref().map_or(0, |f| f.kinds()));
        write_new(path, out.to_text().as_bytes())?;
        return Ok(());
    }
    if args.len() == 5 && args[4] == "edged" {
        let learner = Learner::from_text(std::str::from_utf8(&pinned_read(&args[1], &args[2], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
        let out = learner.with_fovea_edged().map_err(|e| e.to_string())?;
        let path = Path::new(&args[3]);
        if path.exists() {
            return Err(format!("{} exists", path.display()).into());
        }
        println!("FOUND_FOVEA_EDGED kinds={}", out.field.fovea.as_ref().map_or(0, |f| f.kinds()));
        write_new(path, out.to_text().as_bytes())?;
        return Ok(());
    }
    // `split B`: on a state whose fovea's switch stands, the bias split, the act's kept and the
    // one outside every act founded at `B` (its log-odds on 2^-16 bits, from a strand read of the passage: `tools/passage_switch_ruler.py`)
    if args.len() == 6 && args[4] == "split" {
        let mut out = Learner::from_text(std::str::from_utf8(&pinned_read(&args[1], &args[2], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
        let total = out.field.material_len();
        let b: i32 = args[5].parse().map_err(|_| "a split bias that is not a count on 2^-16 bits")?;
        let mut field = out.field.clone();
        let fv = field.fovea.as_mut().ok_or("a split bias on a field with no fovea")?;
        if fv.switch.len() != fv.width + 1 {
            return Err("a split bias on a fovea with no switch, or one already split".into());
        }
        fv.switch.push(b);
        let from: Vec<Option<usize>> = (0..field.material_len()).map(|k| (k < total).then_some(k)).collect();
        out = out.with_field_mapped_pub(field, from).map_err(|e| e.to_string())?;
        let path = Path::new(&args[3]);
        if path.exists() {
            return Err(format!("{} exists", path.display()).into());
        }
        println!("FOUND_FOVEA_SPLIT outside={b}");
        write_new(path, out.to_text().as_bytes())?;
        return Ok(());
    }
    // `gained planted | FILE`: on a state whose fovea's switch stands, the key's own gain: the
    // bias split (the act's and the one outside every act, both the founded bias) and the key's covariance `P₀` (its upper triangle by rows
    // on the key's grain squared, from `tools/switch_ruler.py … gain=FILE`, or set for a parity with `planted`)
    if args.len() == 6 && args[4] == "gained" {
        let mut out = Learner::from_text(std::str::from_utf8(&pinned_read(&args[1], &args[2], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
        let total = out.field.material_len();
        let f = out.field.fovea.as_ref().ok_or("a gain on a field with no fovea")?;
        let dw = f.width;
        // a switch whose bias is split already (the act's and the one outside every act) keeps its split
        let split = f.switch.len() == dw + 2;
        if (f.switch.len() != dw + 1 && !split) || !f.gain.is_empty() {
            return Err("a gain on a fovea with no switch, or one that carries a gain".into());
        }
        let n = dw + 1;
        let gain: Vec<i64> = match args[5].as_str() {
            "planted" => {
                // a key's counts squared: the bias's at four of its unit squared, a slope's at the material's unit times the faces', and
                // off the diagonal a sixty-fourth of that, varied
                let (face, material) = (1i64 << holonics_engine::field::FACE_BITS, 1i64 << holonics_engine::field::MATERIAL_BITS);
                (0..n).flat_map(|i| (i..n).map(move |j| if i == j { if i == dw { 4 * face * face } else { material * face } } else { ((i * 3 + j) % 5) as i64 * material * 64 - material * 128 })).collect()
            }
            file => std::fs::read_to_string(file)?.split_whitespace().map(str::parse::<i64>).collect::<std::result::Result<_, _>>().map_err(|e| e.to_string())?,
        };
        let mut field = out.field.clone();
        let fv = field.fovea.as_mut().ok_or("no fovea")?;
        if gain.len() != fv.gain_len() {
            return Err("a gain's line that is not the upper triangle of its key's square".into());
        }
        if !split {
            let b = fv.switch[dw];
            fv.switch.push(b);
        }
        fv.gain = gain;
        let from: Vec<Option<usize>> = (0..field.material_len()).map(|k| (k < total).then_some(k)).collect();
        out = out.with_field_mapped_pub(field, from).map_err(|e| e.to_string())?;
        let path = Path::new(&args[3]);
        if path.exists() {
            return Err(format!("{} exists", path.display()).into());
        }
        println!("FOUND_FOVEA_GAINED width={dw} entries={}", out.field.fovea.as_ref().map_or(0, |f| f.gain.len()));
        write_new(path, out.to_text().as_bytes())?;
        return Ok(());
    }
    // `meet`: on a state whose fovea's shares join her face under the fovea's budget, the two receivers meet by their
    // precisions in place of the budget (a word of the law, no entry)
    if args.len() == 5 && args[4] == "meet" {
        let mut out = Learner::from_text(std::str::from_utf8(&pinned_read(&args[1], &args[2], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
        if !out.field.heard.as_ref().is_some_and(|h| h.join == holonics_engine::field::heard::HeardJoin::Fovea) {
            return Err("a meet on a field whose fovea's shares do not join her face".into());
        }
        let f = out.field.fovea.as_mut().ok_or("a meet on a field with no fovea")?;
        f.meet = true;
        let path = Path::new(&args[3]);
        if path.exists() {
            return Err(format!("{} exists", path.display()).into());
        }
        println!("FOUND_FOVEA_MEET");
        write_new(path, out.to_text().as_bytes())?;
        return Ok(());
    }
    // `own-centres`: on a state whose fovea's hypotheses are weighed, the fovea's own comparison at the centres alone
    if args.len() == 5 && args[4] == "own-centres" {
        let mut out = Learner::from_text(std::str::from_utf8(&pinned_read(&args[1], &args[2], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
        let f = out.field.fovea.as_mut().ok_or("an own comparison on a field with no fovea")?;
        if f.weigh.is_empty() || f.own {
            return Err("an own comparison at the centres on a fovea not weighed, or comparing at every kind".into());
        }
        f.own_centres = true;
        let path = Path::new(&args[3]);
        if path.exists() {
            return Err(format!("{} exists", path.display()).into());
        }
        println!("FOUND_FOVEA_OWN_CENTRES kinds={}", f.kinds());
        write_new(path, out.to_text().as_bytes())?;
        return Ok(());
    }
    // `own`: on a state whose fovea's hypotheses are weighed, the fovea's own comparison (a word of the law, no entry)
    if args.len() == 5 && args[4] == "own" {
        let mut out = Learner::from_text(std::str::from_utf8(&pinned_read(&args[1], &args[2], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
        let f = out.field.fovea.as_mut().ok_or("an own comparison on a field with no fovea")?;
        if f.weigh.is_empty() {
            return Err("an own comparison on a fovea whose hypotheses are not weighed".into());
        }
        f.own = true;
        let path = Path::new(&args[3]);
        if path.exists() {
            return Err(format!("{} exists", path.display()).into());
        }
        println!("FOUND_FOVEA_OWN kinds={}", f.kinds());
        write_new(path, out.to_text().as_bytes())?;
        return Ok(());
    }
    // `weighed`: on a state whose fovea's mirror reads, its hypotheses weighed by her state, every kind's slope and
    // bias at zero; `weighed planted` sets them off zero for a parity
    if (args.len() == 5 || args.len() == 6) && args[4] == "weighed" {
        let learner = Learner::from_text(std::str::from_utf8(&pinned_read(&args[1], &args[2], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
        let mut out = learner.with_fovea_weigh().map_err(|e| e.to_string())?;
        if args.len() == 6 {
            if args[5] != "planted" {
                return Err("found-fovea STATE STATE_SHA OUT weighed [planted]".into());
            }
            let f = out.field.fovea.as_mut().ok_or("no fovea")?;
            let slopes = f.kinds() * f.width;
            let one = 1i32 << holonics_engine::field::FACE_BITS;
            for (i, v) in f.weigh.iter_mut().enumerate() {
                // a slope near a sixty-fourth of a bit a unit of her read, its sign drawn by place; the held lags' bias a bit up, the mirrors'
                // half a bit down
                *v = if i < slopes { ((i * 7 + 3) % 9) as i32 - 4 } else if i == slopes { one } else { -(one / 2) };
                if i < slopes {
                    *v *= one * 4;
                }
            }
        }
        let path = Path::new(&args[3]);
        if path.exists() {
            return Err(format!("{} exists", path.display()).into());
        }
        println!("FOUND_FOVEA_WEIGHED kinds={}", out.field.fovea.as_ref().map_or(0, |f| f.kinds()));
        write_new(path, out.to_text().as_bytes())?;
        return Ok(());
    }
    if !(args.len() == 4 || (args.len() == 5 && (args[4] == "planted" || preview)) || (args.len() == 6 && preview && args[5] == "planted")) {
        return Err("found-fovea STATE STATE_SHA OUT [planted | preview [planted] | mirror | prior H [planted] | weighed [planted] | own | asked [planted] | own-centres | meet | switched [planted | FIT]]".into());
    }
    let learner = Learner::from_text(std::str::from_utf8(&pinned_read(&args[1], &args[2], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
    let out = Path::new(&args[3]);
    if out.exists() {
        return Err(format!("{} exists", out.display()).into());
    }
    let mut founded = if preview { learner.with_fovea_preview() } else { learner.with_fovea() }.map_err(|e| e.to_string())?;
    if args.last().is_some_and(|w| w == "planted") {
        let f = founded.field.fovea.as_mut().ok_or("no fovea")?;
        // the map over the read's word planted near a sixty-fourth of the identity (an encoding's square is about sixty bits), its parity's
        let (dw, one) = (f.width, 1i32 << holonics_engine::field::FACE_BITS);
        for (k, v) in f.k.iter_mut().enumerate() {
            let fb = holonics_engine::field::FACE_BITS;
            *v = if k % (dw + 1) == 0 { one >> (fb - 10) } else if k % 7 == 0 { -(one >> (fb - 7)) } else { 0 };
        }
    }
    println!("FOUND_FOVEA alphabet={}", founded.field.declaration.alphabet);
    write_new(out, founded.to_text().as_bytes())?;
    Ok(())
}

/// [measurement] `read-weave UNITS UNITS_SHA CODEC CODEC_SHA
/// TABLE TABLE_SHA READ_STATE READ_SHA FOUND_STATE FOUND_SHA DRAWS OUT [plant=P,Q]`: **the weave, read by a joint wiggle.** Each part
/// (a family of the material, [`holonics_engine::field::Constitution::families_all`]) is wiggled at once with every other, its gain moved
/// by `ε_p s_p`, `ε_p = ±1` drawn for each row and draw apart, `s_p` the part's own standing spread over its size (the root mean square
/// of FOUND_STATE's entries less READ_STATE's, over the root mean square of READ_STATE's). Each row's code over its reference answer is
/// read at `+ε`, `−ε` and unmoved; the even part `E = (L₊ + L₋)/2 − L₀` holds every pair's coupling `Σ_(p<q) B_pq ε_p ε_q s_p s_q` and
/// no part's own slope, the odd part `O = (L₊ − L₋)/2` each part's own slope `Σ g_p ε_p s_p`. Demodulated against `ε_p ε_q` and `ε_p`,
/// each with its standard error over the units. A pair's coupling that stands while neither part's own slope does is the weave that no
/// tension read shows (§2.2). With `plant=P,Q`, a coupling of five standard errors is added to `E` at the pair (P, Q), and the ruler
/// must name it (rule 11: a ruler's null is held to a planted law). A ruler: READ_STATE's bytes are as they were.
pub fn read_weave(args: &[String]) -> Result<()> {
    if args.len() != 13 && args.len() != 14 {
        return Err("read-weave UNITS UNITS_SHA CODEC CODEC_SHA TABLE TABLE_SHA READ_STATE READ_SHA FOUND_STATE FOUND_SHA DRAWS OUT [plant=P,Q]".into());
    }
    use rayon::prelude::*;
    let started = std::time::Instant::now();
    let units = units_of(&args[1], &args[2])?;
    let codec = Codec::from_text(&String::from_utf8(pinned_read(&args[3], &args[4], READ_BUDGET as usize)?)?, units)?;
    let table = String::from_utf8(pinned_read(&args[5], &args[6], READ_BUDGET as usize)?)?;
    let learner = Learner::from_text(std::str::from_utf8(&pinned_read(&args[7], &args[8], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
    let found = Learner::from_text(std::str::from_utf8(&pinned_read(&args[9], &args[10], STATE_BUDGET)?)?).map_err(|e| e.to_string())?;
    let draws: u64 = args[11].parse()?;
    let out = Path::new(&args[12]);
    if out.exists() {
        return Err(format!("{} exists", out.display()).into());
    }
    let plant: Option<(usize, usize)> = match args.get(13).and_then(|w| w.strip_prefix("plant=")) {
        Some(pq) => {
            let (p, q) = pq.split_once(',').ok_or("plant=P,Q")?;
            Some((p.parse()?, q.parse()?))
        }
        None => None,
    };
    let unescape = |t: &str| -> std::result::Result<Vec<u8>, String> {
        match t.strip_prefix("hex:") {
            Some(h) if h.len() % 2 == 0 => (0..h.len()).step_by(2).map(|k| u8::from_str_radix(&h[k..k + 2], 16).map_err(|e| e.to_string())).collect(),
            Some(_) => Err("a hex row of an odd count of digits".into()),
            None => Ok(t.replace("\\n", "\n").into_bytes()),
        }
    };
    let mut kinds: Vec<String> = Vec::new();
    let mut rows: Vec<(Vec<usize>, usize)> = Vec::new();
    for line in table.lines() {
        let w: Vec<&str> = line.split('\t').collect();
        let [label, prompt, reference] = w[..] else { return Err("a row that is not its label, its prompt and its reference".into()) };
        let mut classes = codec.encode(&unescape(prompt)?)?;
        let from = classes.len();
        classes.extend(codec.encode(&unescape(reference)?)?);
        kinds.push(label.split(':').take(2).collect::<Vec<_>>().join(":"));
        rows.push((classes, from));
    }
    let (past, second) = learner.pass.as_ref().map_or((true, false), |p| (p.past, p.second));
    let field = &learner.field;
    if found.field.material_len() != field.material_len() {
        return Err("a found state whose material is not the read state's".into());
    }
    let mean: Vec<i32> = field.material().copied().collect();
    let end: Vec<i32> = found.field.material().copied().collect();
    // each part at its own grain: each bank circle (its turn and leak rows and their biases), each facet
    // (its chart column and its symbols' side), the carry's other circles as one, and every other family whole. Each part's own spread
    // over its own size; a part at zero has no gain to move and is left out.
    let decl = field.declaration;
    let loci = field.layout().clone();
    let (cc, dw) = (decl.carry, decl.width);
    let chart = field.chart.as_ref().map(|c| (c.circles, c.width, c.w.len(), c.chi.len()));
    let chart_at = field.chart_at();
    let mut index_parts: Vec<(String, Vec<usize>)> = Vec::new();
    let mut split: std::collections::HashSet<usize> = std::collections::HashSet::new();
    if cc > 0 {
        let bank = chart.map_or(0, |c| c.0).min(cc);
        for k in cc - bank..cc {
            let mut ix: Vec<usize> = (loci.carry + k * dw..loci.carry + (k + 1) * dw).chain(loci.carry + (cc + k) * dw..loci.carry + (cc + k + 1) * dw).collect();
            ix.extend([loci.carry_bias + k, loci.carry_bias + cc + k]);
            index_parts.push((format!("circle{}", k + bank - cc), ix));
        }
        let rest: Vec<usize> = (0..cc - bank).flat_map(|k| (loci.carry + k * dw..loci.carry + (k + 1) * dw).chain(loci.carry + (cc + k) * dw..loci.carry + (cc + k + 1) * dw)).collect();
        if !rest.is_empty() {
            index_parts.push(("carry_rest".into(), rest));
        }
        split.insert(loci.carry);
        split.insert(loci.carry_bias);
    }
    if let (Some((b, j, wl, chil)), Some(at)) = (chart, chart_at) {
        let a = chil / j.max(1);
        for f in 0..j {
            let mut ix: Vec<usize> = (0..2 * b).map(|kp| at + kp * j + f).collect();
            ix.extend((0..a).map(|x| at + wl + x * j + f));
            index_parts.push((format!("facet{f}"), ix));
        }
        split.insert(at);
        split.insert(at + wl);
    }
    for (start, len, _) in field.families_all() {
        if len == 0 || start + len > mean.len() || split.contains(&start) {
            continue;
        }
        index_parts.push((format!("@{start}"), (start..start + len).collect()));
    }
    let mut parts: Vec<(String, Vec<usize>, i128, i128)> = Vec::new();
    for (name, ix) in index_parts {
        let n = ix.len().max(1) as u128;
        let size = isqrt(ix.iter().map(|&i| i128::from(mean[i]).unsigned_abs().pow(2)).sum::<u128>() / n) as i128;
        let spread = isqrt(ix.iter().map(|&i| (i128::from(end[i]) - i128::from(mean[i])).unsigned_abs().pow(2)).sum::<u128>() / n) as i128;
        if size > 0 && spread > 0 {
            parts.push((name, ix, spread, size));
        }
    }
    let p_n = parts.len();
    // names: a family's start against the declared loci
    let loci_text = format!("{:?}", loci);
    let mut names: std::collections::HashMap<usize, String> = std::collections::HashMap::new();
    for piece in loci_text.split([',', '{']) {
        if let Some((name, value)) = piece.trim().split_once(": ") {
            if let Ok(v) = value.trim().parse::<usize>() {
                names.entry(v).or_insert_with(|| name.trim().to_string());
            }
        }
    }
    for (at, name) in [(field.fovea_at(), "fovea"), (field.heard_at(), "heard")] {
        if let Some(a) = at {
            names.insert(a, name.to_string());
        }
    }
    let name_of = |i: usize| -> String {
        let n = &parts[i].0;
        match n.strip_prefix('@').and_then(|v| v.parse::<usize>().ok()) {
            Some(v) => names.get(&v).cloned().unwrap_or_else(|| n.clone()),
            None => n.clone(),
        }
    };
    let sign = |d: u64, r: usize, p: usize| -> i128 { if crate::world::mix(crate::world::mix(crate::world::mix(d) ^ r as u64) ^ p as u64) & 1 == 0 { 1 } else { -1 } };
    let moved = |d: u64, r: usize, turn: i128| -> std::result::Result<holonics_engine::field::Constitution, String> {
        let mut f = field.clone();
        let mut m: Vec<i32> = mean.clone();
        for (p, (_, ix, spread, size)) in parts.iter().enumerate() {
            let e = turn * sign(d, r, p);
            for &i in ix {
                m[i] = i32::try_from(i128::from(m[i]) + nearest(e * i128::from(m[i]) * spread, *size)).map_err(|_| "a wiggle past its word".to_string())?;
            }
        }
        for (slot, v) in f.material_mut().zip(m) {
            *slot = v;
        }
        Ok(f)
    };
    let still: Vec<i64> = field.strand_codes_from(&rows, past, second).map_err(|e| e.to_string())?.into_iter().map(|(c, _)| c).collect();
    println!("WEAVE_OPEN parts={p_n} rows={} draws={draws} ms={}", rows.len(), started.elapsed().as_millis());
    let units: Vec<(u64, usize)> = (0..draws).flat_map(|d| (0..rows.len()).map(move |r| (d, r))).collect();
    let reads: Vec<(i64, i64)> = units
        .par_iter()
        .map(|&(d, r)| -> std::result::Result<(i64, i64), String> {
            let up = moved(d, r, 1)?.strand_codes_from(std::slice::from_ref(&rows[r]), past, second).map_err(|e| e.to_string())?[0].0;
            let down = moved(d, r, -1)?.strand_codes_from(std::slice::from_ref(&rows[r]), past, second).map_err(|e| e.to_string())?[0].0;
            Ok((up, down))
        })
        .collect::<std::result::Result<_, String>>()?;
    println!("WEAVE_READ units={} ms={}", units.len(), started.elapsed().as_millis());
    // by kind of row, and over every row; on the code's grain (2^-20 bits a row)
    let mut groups: Vec<String> = kinds.iter().map(|k| k.split(':').next().unwrap_or("").to_string()).collect();
    groups.sort();
    groups.dedup();
    groups.push("all".into());
    let mut text = String::from("group\tkind\tp\tq\tname_p\tname_q\testimate\tz\n");
    for group in &groups {
        let at: Vec<usize> = (0..units.len()).filter(|&u| group == "all" || kinds[units[u].1].starts_with(&format!("{group}:"))).collect();
        let n = at.len() as i128;
        if n < 2 {
            continue;
        }
        let even: Vec<i128> = at.iter().map(|&u| { let (up, down) = reads[u]; (i128::from(up) + i128::from(down)) / 2 - i128::from(still[units[u].1]) }).collect();
        let odd: Vec<i128> = at.iter().map(|&u| { let (up, down) = reads[u]; (i128::from(up) - i128::from(down)) / 2 }).collect();
        let stat = |xs: &[i128]| -> (i128, i128) {
            let m = nearest(xs.iter().sum(), n);
            let var = xs.iter().map(|&x| (x - m).unsigned_abs().pow(2)).sum::<u128>() / (n as u128 - 1);
            let se = (isqrt(var / n as u128) as i128).max(1);
            (m, se)
        };
        let mut even = even;
        if let Some((pp, qq)) = plant {
            let base: Vec<i128> = at.iter().map(|&u| sign(units[u].0, units[u].1, pp) * sign(units[u].0, units[u].1, qq)).collect();
            let (_, se) = stat(&even.iter().zip(&base).map(|(&e, &b)| e * b).collect::<Vec<_>>());
            for (e, b) in even.iter_mut().zip(&base) {
                *e += 5 * se * b;
            }
        }
        let mut own: Vec<(i128, i128)> = Vec::new();
        for p in 0..p_n {
            let xs: Vec<i128> = at.iter().zip(&odd).map(|(&u, &o)| o * sign(units[u].0, units[u].1, p)).collect();
            let (m, se) = stat(&xs);
            own.push((m, se));
            text.push_str(&format!("{group}\town\t{p}\t-\t{}\t-\t{m}\t{}\n", name_of(p), nearest(m * 100, se)));
        }
        let mut pairs: Vec<(usize, usize, i128, i128)> = Vec::new();
        for p in 0..p_n {
            for q in p + 1..p_n {
                let xs: Vec<i128> = at.iter().zip(&even).map(|(&u, &e)| e * sign(units[u].0, units[u].1, p) * sign(units[u].0, units[u].1, q)).collect();
                let (m, se) = stat(&xs);
                pairs.push((p, q, m, se));
                text.push_str(&format!("{group}\tpair\t{p}\t{q}\t{}\t{}\t{m}\t{}\n", name_of(p), name_of(q), nearest(m * 100, se)));
            }
        }
        pairs.sort_by_key(|&(_, _, m, se)| std::cmp::Reverse(nearest(m.abs() * 100, se)));
        let beyond = pairs.iter().filter(|&&(_, _, m, se)| m.abs() >= 3 * se).count();
        println!("WEAVE_GROUP {group} units={n} pairs_at_3se={beyond} of {} (by chance about {})", pairs.len(), pairs.len() * 27 / 10000);
        for &(p, q, m, se) in pairs.iter().take(8) {
            // z in hundredths, an integer quotient
            let z = |m: i128, se: i128| -> String { let h = nearest(m * 100, se); format!("{}{}.{:02}", if h < 0 { "-" } else { "" }, h.abs() / 100, h.abs() % 100) };
            println!("WEAVE_PAIR {group} {p}:{} x {q}:{} coupling={m} z={} own_z={},{}", name_of(p), name_of(q), z(m, se), z(own[p].0, own[p].1), z(own[q].0, own[q].1));
        }
    }
    write_new(out, text.as_bytes())?;
    println!("WEAVE_DONE ms={}", started.elapsed().as_millis());
    Ok(())
}
