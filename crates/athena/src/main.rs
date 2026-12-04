//! The engine's commands (`holonics_engine::field`, `holonics_engine_cuda::hnn::Resident`; record
//! `2026-11-01_THE_PROBLEM_IS_ONE_FIELD_EVERY_SITE_READS_EVERY_OTHER_AND_THE_ANSWER_IS_REFINED_NOT_SPOKEN`). The binary is
//! `athena`; its words are the retired `field_pass`'s, and `docs/THE_ENGINE.md` §7 lists every one with the line it prints.
//!
//! - `athena parity complete-language parity-store ARGS…`: the host's field against the card's on the store line's
//!   sections, every read asked of both and compared whole.
//! - `athena train complete-language WORD ARGS…`: the commands with every read and return on the card (`train-store`,
//!   `read-cavity`, `read-loudness`, `write-store`, `write-next` and the rest of §7's table).
//! - `athena host complete-language WORD ARGS…`: the readings and the state tools that open no card.
//!
//! Each run prints `FIELD_CARD` with the card's reads, returns, their time, the site pairs met, the landmark reads and the
//! largest batch's allocations, and the card's free memory at the open and its batch budget; with
//! `FIELD_PROFILE` set, each kernel's launches and time and the run's copies and allocations.
#![allow(dead_code, clippy::disallowed_methods, clippy::disallowed_types, reason = "explicit exterior CLI file/process boundary")]


use holonics_engine::field::Realization;
use holonics_engine_cuda::hnn::card::Card;
use holonics_engine_cuda::hnn::field::Resident;
use std::error::Error;
use std::time::Instant;

type Result<T> = std::result::Result<T, Box<dyn Error>>;

#[allow(clippy::float_arithmetic, reason = "a reading written at the exterior: printed milliseconds and rates (the precision law governs what the machinery stores and computes, not how a reading is written; October 18)")]
fn run(args: &[String]) -> Result<()> {
    let (mode, rest) = args.split_first().ok_or("field_pass parity|time|train complete-language COMMAND ARGS…")?;
    if mode == "yardstick" {
        return yardstick(rest);
    }
    if mode == "reserve" {
        return reserve(rest);
    }
    // [measurement; theory, November 13, P56 item 5] The card's attributes as the driver reports them (cuDeviceGetAttribute).
    if mode == "attributes" {
        let opened = Card::open(0)?;
        let c = opened.census();
        println!("CARD_ATTRIBUTE name={} multiprocessors={} warp={}", c.name, c.multiprocessors, c.warp);
        println!("CARD_ATTRIBUTE shared_per_block_default={}", c.shared_per_block);
        println!("CARD_ATTRIBUTE shared_per_block_optin={}", c.shared_per_block_optin);
        println!("CARD_ATTRIBUTE shared_per_multiprocessor={}", c.shared_per_multiprocessor);
        println!("CARD_ATTRIBUTE registers_per_multiprocessor={}", c.registers_per_multiprocessor);
        println!("CARD_ATTRIBUTE registers_per_block={}", c.registers_per_block);
        println!("CARD_ATTRIBUTE max_threads_per_multiprocessor={}", c.max_threads_per_multiprocessor);
        println!("CARD_ATTRIBUTE max_blocks_per_multiprocessor={}", c.max_blocks_per_multiprocessor);
        println!("CARD_ATTRIBUTE l2_octets={}", c.l2_octets);
        return Ok(());
    }
    if rest.first().map(String::as_str) != Some("complete-language") {
        return Err("field_pass parity|time|train complete-language COMMAND ARGS…".into());
    }
    println!("FIELD_COMMAND {}", rest[1..].join(" "));
    // A reading on the host's threads alone opens no card: a run on the card (a timing hold) reads the card's process list empty of it.
    if mode == "train" && rest.get(1).map(String::as_str) == Some("read-open-rows") {
        return athena::store::read_open_rows(&rest[1..]);
    }
    // [measurement; November 16] A reading of forms on the host's threads (beside the card's runs: it opens no card).
    if mode == "host" && rest.get(1).map(String::as_str) == Some("read-forms") {
        return athena::store::read_forms(&rest[1..], &mut holonics_engine::realization::Host);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("read-copy-heads") {
        return athena::store::read_copy_heads(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("read-product-heads") {
        return athena::store::read_product_heads(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("read-junction") {
        return athena::store::read_junction(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("read-cavity") {
        return athena::ruler::cavity::read_cavity(&rest[1..], &mut holonics_engine::realization::Host);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("read-tension") {
        return athena::ruler::tension::read_tension(&rest[1..]);
    }
    // [the lead, November 17] Passes over a small table on the host's threads (a study's state; it opens no card).
    if mode == "host" && rest.get(1).map(String::as_str) == Some("try-passes") {
        return athena::ruler::tension::try_passes(&rest[1..], &mut holonics_engine::realization::Host);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("read-tension-store") {
        return athena::ruler::tension::read_tension_store(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("write-acts") {
        return athena::store::write_acts(&rest[1..], &mut holonics_engine::realization::Host);
    }
    // [the lead, November 17] A study's state tool: it reads and writes a state alone, so it opens no card.
    if mode == "host" && rest.get(1).map(String::as_str) == Some("hold-families") {
        return athena::store::hold_families(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("read-level") {
        return athena::ruler::tension::read_level(&rest[1..]);
    }
    // [the lead, November 17] A ruler's writer of one place a read, on the host's threads beside the card's runs.
    if mode == "host" && rest.get(1).map(String::as_str) == Some("write-next") {
        return athena::ruler::tension::write_next(&rest[1..], &mut holonics_engine::realization::Host);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("set-leak") {
        return athena::store::set_leak(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("set-rate") {
        return athena::store::set_rate(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("set-receipt") {
        return athena::store::set_receipt(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("read-epochs") {
        return athena::store::read_epochs(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("found-rowless") {
        return athena::store::found_rowless(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("found-through") {
        return athena::store::found_through(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("read-budget") {
        return athena::store::read_budget(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("set-budget") {
        return athena::store::set_budget(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("set-sentences") {
        return athena::store::set_sentences(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("set-terrain-count") {
        return athena::store::set_terrain_count(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("set-terrain-kinds") {
        return athena::store::set_terrain_kinds(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("write-sentence-panel") {
        return athena::store::write_sentence_panel(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("write-cross-rows") {
        return athena::store::write_cross_rows(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("write-worked-panel") {
        return athena::store::write_worked_panel(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("write-unfold-panel") {
        return athena::store::write_unfold_panel(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("write-cross-panel") {
        return athena::store::write_cross_panel(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("read-count-tension") {
        return athena::store::read_count_tension(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("set-bank-gate-rate") {
        return athena::store::set_bank_gate_rate(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("found-heard") {
        return athena::store::found_heard(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("hold-bank-read") {
        return athena::store::hold_bank_read(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("drop-bank") {
        return athena::store::drop_bank(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("write-code-panel") {
        return athena::store::write_code_panel(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("found-word") {
        return athena::store::found_word(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("found-unit-bank") {
        return athena::store::found_unit_bank(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("found-count") {
        return athena::store::found_count(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("found-join") {
        return athena::store::found_join(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("found-face") {
        return athena::store::found_face(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("read-face") {
        return athena::store::read_face(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("found-units") {
        return athena::store::found_units(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("found-bank") {
        return athena::store::found_bank(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("found-level-fade") {
        return athena::store::found_level_fade(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("set-strand") {
        return athena::store::set_strand(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("splice-level") {
        return athena::store::splice_level(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("set-lattice") {
        return athena::store::set_lattice(&rest[1..]);
    }
    // [the run-time thread, November 30] The lattice's window carried in the state: a save is a write.
    if mode == "host" && rest.get(1).map(String::as_str) == Some("set-lattice-window") {
        return athena::store::set_lattice_window(&rest[1..]);
    }
    // [the lead, November 18] A ruler's forward on the host's threads: what a place at the frontier hears far.
    if mode == "host" && rest.get(1).map(String::as_str) == Some("read-strand-states") {
        return athena::ruler::tension::read_strand_states(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("read-strand-cut") {
        return athena::ruler::tension::read_strand_cut(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("read-slice-fades") {
        return athena::ruler::tension::read_slice_fades(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("read-section-covectors") {
        return athena::ruler::tension::read_section_covectors(&rest[1..]);
    }
    // [the run-time thread, November 30] The streams' covectors against each other on the host's threads; `train` reads them on the card.
    if mode == "host" && rest.get(1).map(String::as_str) == Some("read-kind-covectors") {
        return athena::ruler::tension::read_kind_covectors(&rest[1..], &mut holonics_engine::realization::Host);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("read-world-covectors") {
        return athena::ruler::tension::read_world_covectors(&rest[1..], &mut holonics_engine::realization::Host);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("read-widths") {
        return athena::ruler::tension::read_widths(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("read-reach") {
        return athena::ruler::tension::read_reach(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("read-far") {
        return athena::ruler::tension::read_far(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("read-chart") {
        return athena::ruler::tension::read_chart(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("set-frontier") {
        return athena::store::set_frontier(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("zero-level-return") {
        return athena::store::zero_level_return(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("open-level") {
        return athena::store::open_level(&rest[1..]);
    }
    // [the lead, November 18] A growth in carry circles reads and writes states alone, so it opens no card.
    if mode == "host" && rest.get(1).map(String::as_str) == Some("grow-carry") {
        return athena::store::grow_carry(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("found-chart") {
        return athena::ruler::tension::found_chart(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("found-ground") {
        return athena::ruler::tension::found_ground(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("found-figures") {
        return athena::ruler::tension::found_figures(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("found-fovea") {
        return athena::ruler::tension::found_fovea(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("found-walkers") {
        return athena::ruler::tension::found_walkers(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("found-ring") {
        return athena::ruler::tension::found_ring(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("read-ring-parts") {
        return athena::ruler::tension::read_ring_parts(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("read-ring-covectors") {
        return athena::ruler::tension::read_ring_covectors(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("read-fovea") {
        return athena::ruler::tension::read_fovea(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("read-copy-terms") {
        return athena::ruler::tension::read_copy_terms(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("read-kind-parts") {
        return athena::ruler::tension::read_kind_parts(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("read-switch-passage") {
        return athena::ruler::loudness::read_switch_passage(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("read-switch-parts") {
        return athena::ruler::tension::read_switch_parts(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("read-calibration") {
        return athena::ruler::tension::read_calibration(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("read-routes") {
        return athena::ruler::tension::read_routes(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("read-act-reads") {
        return athena::ruler::tension::read_act_reads(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("found-opening") {
        return athena::ruler::tension::found_opening(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("found-balance") {
        return athena::ruler::tension::found_balance(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("read-place-shares") {
        return athena::ruler::tension::read_place_shares(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("read-item-faces") {
        return athena::ruler::tension::read_item_faces(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("read-panel-code") {
        return athena::ruler::tension::read_panel_code(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("draw-terrain-rows") {
        return athena::ruler::tension::draw_terrain_rows(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("found-facets") {
        return athena::ruler::tension::found_facets(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("read-held-facets") {
        return athena::ruler::tension::read_held_facets(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("read-weave") {
        return athena::ruler::tension::read_weave(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("read-chart-tension") {
        return athena::ruler::tension::read_chart_tension(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("found-circle-bank") {
        return athena::store::found_circle_bank(&rest[1..]);
    }
    // [the lead, November 17] A founding from a ruler's words reads and writes states alone, so it opens no card.
    if mode == "host" && rest.get(1).map(String::as_str) == Some("found-closed") {
        return athena::store::found_closed(&rest[1..]);
    }
    if mode == "host" && rest.get(1).map(String::as_str) == Some("write-forms") {
        return athena::store::write_forms(&rest[1..], &mut holonics_engine::realization::Host);
    }
    let opened = Card::open(0)?;
    let mut card = Resident::open(&opened)?;
    // [agent-inferred, November 1] A declared reading (`FIELD_PROFILE`): every launch, transfer and
    // allocation timed alone (`Resident::profile`), printed at the end as `FIELD_PROFILE` lines.
    if std::env::var_os("FIELD_PROFILE").is_some() {
        card.profile();
    }
    if std::env::var_os("FIELD_PHASES").is_some() {
        card.trace_phases();
    }
    let memory = opened.census().memory;
    println!("FIELD_CARD_OPEN card={} free={} total={} batch_budget={}", opened.census().name, memory.free_bytes, memory.total_bytes, card.budget());
    let started = Instant::now();
    let result = match mode.as_str() {
        "parity" => parity_command(&rest[1..], &mut card),
        "train" => train_command(&rest[1..], &mut card),
        _ => Err("field_pass parity|time|train complete-language COMMAND ARGS…".into()),
    };
    let t = card.times();
    println!(
        "FIELD_CARD reads={} read_ms={} returns={} return_ms={} pairs={} batches={} peak_store={} landmarks={} landmark_ms={} elapsed_ms={}",
        t.reads,
        t.read_ns / 1_000_000,
        t.returns,
        t.return_ns / 1_000_000,
        t.pairs,
        t.batches,
        t.peak_store,
        t.landmarks,
        t.landmark_ns / 1_000_000,
        started.elapsed().as_millis()
    );
    // [measurement; theory, November 12, P50 step 1 and P51] The clock's skin store: octets a reserved entry and a site, the support entries beside the
    // dense pairs, the largest batch's, the reservation's peak and its cut, and the card's free memory at the open (P52: a split is read as the
    // desktop's use of the card, never the build's).
    println!(
        "FIELD_SKIN octets_a_entry={} octets_a_site={} clock_octets_a_site={} entries={} dense_pairs={} peak_batch_entries={} peak_batch_dense_pairs={} peak_skin_store={} peak_store={} batch_cut={} free_at_open={}",
        t.skin_entry_octets, t.skin_site_octets, t.clock_site_octets, t.skin_entries, t.skin_dense_pairs, t.skin_peak_entries, t.skin_peak_pairs, t.skin_store, t.peak_store, t.batch_cut, memory.free_bytes
    );
    // [measurement; theory, November 12, P54 item 1] The ruler build's words' bits: by array and clock, the words read, the zero share, the largest
    // magnitude's bits and the 0.999 quantile's.
    #[cfg(feature = "ruler-bits")]
    if let Some(h) = card.bits_histograms() {
        use holonics_engine_cuda::hnn::field::{BITS_BINS, BITS_NAMES, BITS_TICKS};
        for (a, name) in BITS_NAMES.iter().enumerate() {
            for k in 0..BITS_TICKS {
                let bins = &h[(a * BITS_TICKS + k) * BITS_BINS..(a * BITS_TICKS + k + 1) * BITS_BINS];
                let count: u64 = bins.iter().sum();
                if count == 0 {
                    continue;
                }
                let largest = (0..BITS_BINS).rev().find(|&b| bins[b] > 0).unwrap_or(0);
                let mut cum = 0u64;
                let q999 = (0..BITS_BINS).find(|&b| {
                    cum += bins[b];
                    cum * 1000 >= count * 999
                }).unwrap_or(largest);
                println!("FIELD_BITS array={name} clock={k} words={count} zero={} zero_ppm={} largest_bits={largest} q999_bits={q999}", bins[0], bins[0] * 1_000_000 / count);
                // [measurement; theory, November 13, P56 item 1] The shares' histograms whole: the count at every bit length 0 to 64.
                if name.starts_with("e_share") || *name == "ce" {
                    println!("FIELD_BITS_HIST array={name} clock={k} counts={}", bins[..65].iter().map(u64::to_string).collect::<Vec<_>>().join(","));
                }
            }
        }
    }
    if let Some(phases) = card.phased() {
        // [measurement; theory, November 13, P56 item 4] With the profile, each phase's timed card ms and the host's rest.
        let cards: std::collections::BTreeMap<&str, u128> = card.phase_card().into_iter().collect();
        for (name, marks, ns) in phases {
            let c = cards.get(name).copied().unwrap_or(0);
            println!("FIELD_PHASE name={name} marks={marks} ms={} us_a_mark={} card_ms={} host_ms={}", ns / 1_000_000, ns / 1_000 / (marks as u128).max(1), c / 1_000_000, ns.saturating_sub(c) / 1_000_000);
        }
    }
    if let Some(p) = card.profiled() {
        let kernels: u128 = p.kernels.values().map(|v| v.1).sum();
        for (entry, (calls, ns)) in &p.kernels {
            let threads = p.threads.get(entry).copied().unwrap_or(0);
            println!("FIELD_PROFILE entry={entry} launches={calls} ms={} us_a_launch={} grid_threads={threads} mean_grid_threads={}", ns / 1_000_000, ns / 1_000 / (*calls as u128).max(1), threads / (*calls as u128).max(1));
        }
        if p.blank_live[0] > 0 {
            let [returns, sites, live_sites, entries, live] = p.blank_live;
            println!("FIELD_BLANK_LIVE returns={returns} sites={sites} live_sites={live_sites} entries={entries} live_entries={live}");
        }
        // [measurement; theory, November 13, P61 item 3] A site's maps by launch kind, and under the trace their operands' bits and tiles.
        for ((entry, rows, cols, only_unresolved, add), (calls, ns, products)) in &p.maps {
            println!("FIELD_PROFILE_MAP entry={entry} rows={rows} cols={cols} only_unresolved={} add={} launches={calls} us={} us_a_launch={} products={products} products_a_launch={}", u8::from(*only_unresolved), u8::from(*add), ns / 1_000, ns / 1_000 / (*calls as u128).max(1), products / (*calls as u128).max(1));
        }
        for ((entry, rows, cols, only_unresolved, add), b) in &p.map_bits {
            println!(
                "FIELD_PROFILE_MAPBITS entry={entry} rows={rows} cols={cols} only_unresolved={} add={} launches={} w_bits={} bits={}/{} sites={} under31={}/{} tiles={} proved64={} proved96={} launches_all64={} launches_all96={}",
                u8::from(*only_unresolved), u8::from(*add), b.launches, b.w_bits, b.bits[0], b.bits[1], b.sites, b.under31[0], b.under31[1], b.tiles, b.proved64, b.proved96, b.launches_all64, b.launches_all96
            );
        }
        // [measurement; theory, November 12, P50 step 0] The launches made a head at a time, by head, with the head's kind and
        // the pairs its forward contact met.
        for (h, pairs) in p.pairs_by_head.iter().enumerate() {
            println!("FIELD_PROFILE_PAIRS head={h} kind={} pairs={pairs}", p.head_kinds.get(h).copied().unwrap_or("-"));
        }
        for ((entry, k), (calls, ns)) in &p.by_tick {
            let (dir, tick) = if *k >= holonics_engine_cuda::hnn::field::RETURN_TICK { ("return", k - holonics_engine_cuda::hnn::field::RETURN_TICK) } else { ("forward", *k) };
            println!("FIELD_PROFILE_TICK entry={entry} dir={dir} tick={tick} launches={calls} us={}", ns / 1_000);
        }
        for ((entry, h), (calls, ns)) in &p.by_head {
            let pairs = p.pairs_by_head.get(*h as usize).copied().unwrap_or(0);
            println!(
                "FIELD_PROFILE_HEAD entry={entry} head={h} kind={} launches={calls} us={} pairs={pairs} ns_a_pair_milli={}",
                p.head_kinds.get(*h as usize).copied().unwrap_or("-"),
                ns / 1_000,
                ns * 1_000 / pairs.max(1)
            );
        }
        // [measurement; theory, November 13, P56 item 4] Each copy and take by its call site's line in field.rs, and each zeroing by its take's.
        for ((kind, line), (calls, ns)) in &p.by_site {
            println!("FIELD_PROFILE_SITE kind={kind} line={line} calls={calls} ms={:.3}", *ns as f64 / 1e6);
        }
        // [measurement; theory, November 13, P57 item 1] The trace (`FIELD_TRACE`): every launch in order, and each entry's lowering.
        for (seq, r) in p.trace.iter().enumerate() {
            let head = r.head.map_or("-".to_string(), |h| h.to_string());
            println!(
                "FIELD_TRACE seq={seq} run={} phase={} entry={} grid={},{},{} block={} shared={} ns={} head={head}",
                r.run, r.phase, r.entry, r.grid[0], r.grid[1], r.grid[2], r.block, r.shared, r.ns
            );
        }
        for (run, lengths) in &p.trace_regions {
            let mut sorted = lengths.clone();
            sorted.sort_unstable();
            let sites: usize = sorted.iter().sum();
            println!(
                "FIELD_TRACE_REGIONS run={run} regions={} sites={sites} largest={} median={} smallest={}",
                sorted.len(),
                sorted.last().copied().unwrap_or(0),
                sorted.get(sorted.len() / 2).copied().unwrap_or(0),
                sorted.first().copied().unwrap_or(0)
            );
        }
        for ((entry, block, shared), a) in &p.attributes {
            println!(
                "FIELD_ENTRY entry={entry} block={block} shared={shared} registers={} static_shared={} local={} max_threads={} blocks_a_multiprocessor={}",
                a.registers, a.static_shared, a.local, a.max_threads, a.blocks_a_multiprocessor
            );
        }
        // [measurement; theory, November 13, G142] The takes that allocated, by line and class, with the live, kept and over-budget octets at each.
        for ((line, class), [n, live, kept, over]) in &p.pool_pressure {
            let k = (*n).max(1);
            println!("FIELD_PROFILE_POOLP line={line} class_octets={class} allocations={n} mean_live={} mean_kept={} mean_over_budget={}", live / k, kept / k, over / k);
        }
        for (class, n) in &p.pool_freed {
            println!("FIELD_PROFILE_POOLFREED class_octets={class} frees={n}");
        }
        println!("FIELD_PROFILE_POOLPEAK live={} budget={}", p.pool_peak.0, p.pool_peak.1);
        // [measurement; November 30] The card's block: what it served and held, and what it refused with how much stood free in how long a range.
        println!("FIELD_PROFILE_BLOCK octets={} served={} peak={} refused={} refused_octets={} free_at_refusal={} longest_at_refusal={}", p.block[0], p.block[1], p.block[2], p.block[3], p.block[4], p.block[5], p.block[6]);
        // [measurement; G143] The live set at its peak by take line, and each phase's largest live set.
        println!("FIELD_PROFILE_PEAK phase={} live={}", p.peak_phase, p.pool_peak.0);
        let mut lines = p.peak_by_line.clone();
        lines.sort_by_key(|&(_, v)| std::cmp::Reverse(v));
        for (line, octets) in lines {
            println!("FIELD_PROFILE_PEAK_LINE line={line} octets={octets}");
        }
        for (phase, live) in &p.phase_peak {
            println!("FIELD_PROFILE_PHASE_PEAK phase={phase} live={live}");
        }
        for ((line, class), [hits, misses, frees, freed, wide]) in &p.pool {
            println!("FIELD_PROFILE_POOL line={line} class_octets={class} hits={hits} misses={misses} frees={frees} freed_octets={freed} served_longer={wide}");
        }
        for (line, (calls, ns, octets)) in &p.zeroed {
            println!("FIELD_PROFILE_ZEROED line={line} calls={calls} ms={:.3} octets={octets}", *ns as f64 / 1e6);
        }
        println!(
            "FIELD_PROFILE_SPLIT kernels_ms={} copies={} copies_ms={} allocations={} allocations_ms={} elapsed_ms={}",
            kernels / 1_000_000,
            p.copies.0,
            p.copies.1 / 1_000_000,
            p.allocations.0,
            p.allocations.1 / 1_000_000,
            started.elapsed().as_millis()
        );
    }
    result
}

/// [measurement; theory, November 12, P50 step 0b] `field_pass yardstick [ENTRIES] [SECONDS]`: the card's yardsticks
/// ([`Resident::yardsticks`]), narrow products a second and octets a second, each timed alone to at least SECONDS (default 1.5)
/// of the card's time; ENTRIES (default 209) is a gathered row's count of entries of eight words.
#[allow(clippy::float_arithmetic, reason = "a reading written at the exterior: printed milliseconds and rates (the precision law governs what the machinery stores and computes, not how a reading is written; October 18)")]
fn yardstick(args: &[String]) -> Result<()> {
    let entries: u32 = args.first().map(|a| a.parse()).transpose()?.unwrap_or(209);
    let seconds: f64 = args.get(1).map(|a| a.parse()).transpose()?.unwrap_or(1.5);
    let opened = Card::open(0)?;
    let card = Resident::open(&opened)?;
    let y = card.yardsticks(entries, seconds)?;
    println!("YARDSTICK card={} multiprocessors={} product_blocks={} stream_blocks={} threads_a_block=256", opened.census().name, y.multiprocessors, y.product_blocks, y.stream_blocks);
    for (name, (rate, count, took)) in [("products_cell", y.cell), ("products_tile", y.tile)] {
        println!("YARDSTICK reading={name} map=64x64 products={count} seconds={took:.4} products_a_second={rate:.4e}");
    }
    for (name, (rate, count, took)) in [("read_in_order", y.read), ("write_in_order", y.write)] {
        println!("YARDSTICK reading={name} store_octets={} octets={count} seconds={took:.4} octets_a_second={rate:.4e}", y.store_octets);
    }
    let (rate, count, took) = y.gather;
    println!("YARDSTICK reading=gather_eight_words rows={} entries={} octets_a_gather=32 octets={count} seconds={took:.4} octets_a_second={rate:.4e} gathers_a_second={:.4e}", y.gather_rows, y.gather_entries, rate / 32.0);
    Ok(())
}

/// [measurement; theory, November 12, P51] `field_pass reserve KEY=VALUE…` (a STORE_DECLARATION line's fields: alphabet, lanes, lane_width, heads,
/// still, modes, contacts, carry, triads, ticks, frames, reach): the reservation of a training region (a return) as its coefficients, a region of `S`
/// sites, `D` definite, needing `pair S² + site S + region + entry S (near_slots + D) + crowd_site S` octets ([`holonics_engine_cuda::hnn::field::read_octets`],
/// [`holonics_engine_cuda::hnn::field::skin_octets`]). Host arithmetic, no card.
fn reserve(args: &[String]) -> Result<()> {
    use holonics_engine::field::Declaration;
    use holonics_engine_cuda::hnn::field::{read_octets, skin_octets};
    let kv: std::collections::HashMap<&str, usize> = args.iter().filter_map(|a| a.split_once('=')).filter_map(|(k, v)| v.parse().ok().map(|v| (k, v))).collect();
    let get = |k: &str| kv.get(k).copied().ok_or_else(|| format!("reserve: {k}= is owed"));
    let d = Declaration { alphabet: get("alphabet")?, width: get("lanes")? * get("lane_width")?, heads: get("heads")?, modes: get("modes")?, still: get("still")?, contacts: get("contacts")?, ticks: get("ticks")?, frames: get("frames")?, reach: get("reach")?, lanes: get("lanes")?, depth: kv.get("depth").copied().unwrap_or(0), carry: get("carry")?, triads: get("triads")?, opening: false, junction: false, mark: false, loud: false, crossing: false, closed: 0, pump: false, lane_leak: false, friction: false, friction_gate: false, fade: false, fade_rate: false, twin: false };
    let f = |s: usize| read_octets(&d, true, false, s);
    let (f1, f2, f3) = (f(1), f(2), f(3));
    let pair = (f3 + f1 - 2 * f2) / 2;
    let site = f2 - f1 - 3 * pair;
    let region = f1 - pair - site;
    assert_eq!(f(1000), pair * 1_000_000 + site * 1000 + region, "the reservation is quadratic in a region's sites");
    let (_, entry, crowd_site, clock_site) = skin_octets(&d, 0, 0);
    println!("RESERVE pair={pair} site={site} region={region} entry={entry} crowd_site={crowd_site} clock_site={clock_site} near_slots={}", 2 * (holonics_engine::field::NEAR - 1));
    Ok(())
}

/// The store line's commands through a realization (moved from the store line's dispatch, `complete_language.rs`, by C6 of #603).
fn train_command(args: &[String], realization: &mut dyn Realization) -> Result<()> {
    match args.first().map(String::as_str) {
        Some("train-store") => athena::store::train(args, realization),
        Some("read-cavity") => athena::ruler::cavity::read_cavity(args, realization),
        Some("read-loudness") => athena::ruler::loudness::read_loudness(args, realization),
        Some("found-lane") => athena::store::found_lane(args),
        Some("found-level-lane") => athena::store::found_level_lane(args),
        Some("found-loud") => athena::store::found_loud(args),
        Some("found-pump") => athena::store::found_pump(args),
        Some("found-friction") => athena::store::found_friction(args),
        Some("next-pass") => athena::store::next_pass(args),
        Some("join-store") => athena::store::join_store(args),
        Some("move-store") => athena::store::move_store(args),
        Some("ruler-temper") => athena::store::ruler_temper(args),
        Some("read-pace") => athena::store::read_pace(args),
        Some("read-triads") => athena::store::read_triads(args),
        Some("set-world") => athena::store::set_world(args),
        Some("set-terrain") => athena::store::set_terrain(args),
        Some("set-tension") => athena::store::set_tension(args),
        Some("set-walk") => athena::store::set_walk(args),
        Some("set-trail") => athena::store::set_trail(args),
        Some("set-joined") => athena::store::set_joined(args),
        Some("found-fade") => athena::store::found_fade(args),
        Some("found-fade-rate") => athena::store::found_fade_rate(args),
        Some("found-twin") => athena::store::found_twin(args),
        Some("drop-fades") => athena::store::drop_fades(args),
        Some("grow-crossings") => athena::store::grow_crossings(args),
        Some("zero-triad-return") => athena::store::zero_triad_return(args),
        Some("found-crossing") => athena::store::found_crossing(args),
        Some("found-closed") => athena::store::found_closed(args),
        Some("try-passes") => athena::ruler::tension::try_passes(args, realization),
        Some("write-next") => athena::ruler::tension::write_next(args, realization),
        Some("read-ring-parts") => athena::ruler::tension::read_ring_parts_on(args, realization),
        Some("read-world-covectors") => athena::ruler::tension::read_world_covectors(args, realization),
        Some("restore-store") => athena::store::restore(args),
        Some("own-states") => athena::store::own_states(args),
        Some("read-open-rows") => athena::store::read_open_rows(args),
        Some("write-store") => athena::store::write(args, realization),
        Some("read-prompt") => athena::store::read_prompt(args, realization),
        Some("read-forms") => athena::store::read_forms(args, realization),
        Some("write-forms") => athena::store::write_forms(args, realization),
        Some("write-acts") => athena::store::write_acts(args, realization),
        Some("read-writes") => athena::store::read_writes(args, realization),
        _ => Err("a store command is train-store, read-cavity, read-loudness, write-store, read-prompt, read-writes, read-forms, write-forms, found-lane, found-loud, found-pump, found-friction, next-pass, join-store or own-states".into()),
    }
}

/// The store line's parity: every read of `train-store`'s sections on the card held against the host's.
fn parity_command(args: &[String], card: &mut dyn Realization) -> Result<()> {
    match args.first().map(String::as_str) {
        Some("parity-store") => athena::parity::parity(args, card),
        _ => Err("the parity command is parity-store".into()),
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if let Err(error) = run(&args) {
        eprintln!("field_pass: {error}");
        std::process::exit(1);
    }
}
