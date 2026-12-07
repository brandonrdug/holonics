#!/usr/bin/env bash
# Gate 1 for any code change (CLAUDE.md): the workspace check, the guard lints of THE_ENGINE §9
# (no floats, no disallowed types or methods: guards 7 and 12) on the engine and on athena, and the engine's
# doctests. A guard that is not run does not hold: the lint receipt had failed unnoticed since October 1
# because gate 1 was `cargo check` alone. The October library's constructions (guards 2, 3, 10, 16, 18, 20
# to 22 and their compile_fail doctests) retired with it in C8c of #603; THE_MACHINE's table gives each
# guard's end. Run from the repository root; CARGO_TARGET_DIR should be the worktree's own.
set -u -o pipefail
status=0
run() { local name=$1; shift; local start; start=$(date +%s%3N)
  if "$@"; then printf 'gate %s: ok (%s ms)\n' "$name" "$(( $(date +%s%3N) - start ))"
  else printf 'gate %s: FAILED (%s ms)\n' "$name" "$(( $(date +%s%3N) - start ))"; status=1; fi; }
run check cargo check --workspace --all-targets
# The engine's host tests (`hnn::tower::field` and its moment's and scale's; C2 of the consolidation, #603). Gate 1 had run none of them
# until November 14. One takes about 150 s in debug against 49 s for the other 122 together (measured November 14), so it runs in gate 2,
# with the tests of a step that changes the engine: `cargo test -p holonics-engine --lib the_covector_matches_the_code_across_the_far_support`.
# Since C3 the engine is its own crate (`crates/engine`), and the guard lints and doctests run on it too.
run engine-host-tests cargo test -p holonics-engine --lib field -- --skip the_covector_matches_the_code_across_the_far_support
# `--no-deps` lints exactly the named crates: since C6 the harness's dev-dependency on athena reaches the card crate, whose
# yardsticks still owe their float lints, and clippy lints a workspace member it compiles as a dependency.
run guard-lints cargo clippy -p holonics-engine --all-targets --no-deps -- -D clippy::disallowed_types \
  -D clippy::disallowed_methods -D clippy::float_arithmetic
run guard-doctests env RUSTC_BOOTSTRAP=1 cargo test -p holonics-engine --doc
# The commands (`crates/athena`, C6 of #603): the exterior, so files and processes are lawful there by the crate's own allow,
# and the float guard runs (a reading's printed floats are allowed where they are written). `--no-deps`, because the card
# crate's yardsticks still owe their float lints (THE_CONSOLIDATION, C3).
run athena-guard-lints cargo clippy -p athena --all-targets --no-deps -- -D clippy::disallowed_types -D clippy::disallowed_methods \
  -D clippy::float_arithmetic
run athena-tests cargo test -p athena
# The recomposed machine (docs/THE_LEVEL.md, December 5): the law crate's tests and guard lints (no float, no file or process), and
# the card crate's lints (the exterior: files, processes and printed floats are allowed by its own crate attribute).
run hnn-tests cargo test -p holonics-hnn
run hnn-guard-lints cargo clippy -p holonics-hnn --lib --no-deps -- -D clippy::disallowed_types -D clippy::disallowed_methods \
  -D clippy::float_arithmetic
run hnn-card-lints cargo clippy -p holonics-hnn-card --no-deps -- -D warnings
run trunk-census-controls python3 tools/test_repo_census.py
run travel-rank-controls python3 tools/test_state_travel.py
run block-direction-controls python3 tools/test_block_directions.py
run part-rate-controls python3 tools/test_part_rates.py
run founding-strength-controls python3 tools/test_founding_strength.py
run residual-block-controls python3 tools/test_residual_blocks.py
run run-watch-controls python3 tools/test_runs.py
run lap-check-controls python3 tools/test_lap_check.py
run lap-cycle-controls python3 tools/test_lap_cycle.py
run period-panel-controls python3 tools/test_period_panel.py
run reproduction-controls python3 tools/test_reproduction.py
run state-families-controls python3 tools/test_state_families.py
run gate-engine-controls python3 tools/test_gate_engine.py
run live-set-controls python3 tools/test_live_set.py
run measure-controls python3 tools/test_measure.py
run loudness-table-controls python3 tools/test_loudness_table.py
run tension-ruler-controls python3 tools/test_tension_ruler.py
run excess-heat-controls python3 tools/test_excess_heat.py
run world-covectors-controls python3 tools/test_world_covectors.py
run terrain-panel-controls python3 tools/test_terrain_panel.py
run row-span-controls python3 tools/test_row_span.py
run copy-length-controls python3 tools/test_copy_length.py
run unfold-world-controls python3 tools/test_unfold_world.py
run human-messages-controls python3 tools/test_human_messages.py
run link-check-controls python3 tools/test_link_check.py
# The boundary chart of a sampled wave (tools/wave_passage.py): levels of equal mass, the store's form, chart and remainder returning
# every sample, no held group training, on synthetic raw sources (no decoder runs). November 25.
run wave-passage-controls python3 tools/test_wave_passage.py
# Two controls under tools/ stood outside this list until December 3. `tools/gsm8k/test_tools.py` (the partition's and the framing's
# forms) reads only the rows it writes into a temporary directory, with the standard library, so it joins. `tools/test_corpus_passage.py`
# stays outside: it writes parquet shards with `pyarrow`, which the PC's Python lacks (THE_CONSOLIDATION, C8d), so it would stop here
# at its import and read nothing. It runs under a python that holds pyarrow (its own first lines name one).
run gsm8k-tools-controls python3 tools/gsm8k/test_tools.py
# The image panels (tools/raster_panel.py): a marked slice is the unmarked one with a line end after every row, under one chart, and
# the ruler reads both forms alike, on synthetic images (no download runs). December 3.
run raster-panel-controls python3 tools/test_raster_panel.py
# The text against the tree (C9 of #603): every relative link of the root guides, docs/ and the records' README resolves, and
# every atlas owner that names the tree stands in it. A link test that nothing runs does not hold.
run guide-links python3 tools/link_check.py links
run atlas-owners python3 tools/link_check.py atlas
# The engine's guide against the code it describes (docs/THE_ENGINE.md): every command word the binary dispatches has a row in §7 and
# every row's word is dispatched; every module crates/engine/src/lib.rs declares and every file under crates/engine/src/field/ has a
# row in the table of modules. December 3: the binary dispatched 118 words and §7 listed 64, and the guide named four of the thirteen
# files under field/ and neither module called `units`. A word or a module enters with its row in the change that adds it.
run engine-guide-controls python3 tools/test_engine_guide_check.py
run engine-guide python3 tools/engine_guide_check.py
# The Lean package's files against the targets that build them (lean/lakefile.toml), read from the text: a file no target builds is
# checked by nothing. November 18: twelve modules stood outside the foundation's closure with six atlas rows on them.
run lean-census-controls python3 tools/test_lean_census.py
run lean-census python3 tools/lean_census.py
# The declared widths against their table (crates/engine/WIDTHS.tsv): every constant that sets a width, a grain, a rate, a guard
# or a carrier's bound has a row with its class and its need, a kernel's twin equals its host's, and the counts of picked,
# carrier, literal and dead widths and of literal shifts only fall. November 21: five records from October 2 had found the
# engine's grains picked by hand, and nothing that runs read them.
run width-census-controls python3 tools/test_width_census.py
run width-census python3 tools/width_census.py
# The records' index is what the file names give today; where it is behind: python3 tools/records_index.py write
run records-index-controls python3 tools/test_records_index.py
# The tree's sizes against their ceilings (SIZES.tsv): the rulebook, the crates, the tools, the guides, the atlas, the records and the
# Lean library only fall, and a ceiling rises only in a diff that says why. December 6: nothing had ever had to get smaller.
run size-check python3 tools/size_check.py
exit $status
