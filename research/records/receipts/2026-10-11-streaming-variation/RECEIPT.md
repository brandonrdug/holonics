# Receipt: the contact variation streams in the live tick (October 11)

Refs #73 #63 #62. Branch `claude/streaming-variation-20261011` from the integration pin `2a427d819`. The
[record](../../2026-10-11_THE_CONTACT_VARIATION_STREAMS_IN_THE_LIVE_TICK_THROUGH_ONE_COLUMN_OWNER.md) states the laws;
this file states what was run, on which source, and what it read. Every log has the worktree path replaced by
`<worktree>` and the home directory by `<home>`. Each source pin has a manifest (`source_<pin>.sha256`: the sha256 of
every file changed since `2a427d819`, as committed at the pin), and every run below is bound to one pin by its file name.

## Pins

| Pin | What it is | Manifest |
|---|---|---|
| `def966c7e` | the live columns through `holon::variation::TickColumns` and the Word's hook, with the recorded-tick loop kept in `run_live` as a cross-check | `source_def966c7e.sha256` |
| `34e807d3b` | the recorded loop deleted; the equality survives as a `cfg(test)` control | `source_34e807d3b.sha256` |
| `dae851e7e` | the acoustic stream on the same owner; source identity, placement, constant-workspace `receive`, full-`g` finite return; `MaterialTangent` bound to its Word's field, operands and source | `source_dae851e7e.sha256` (only its incomplete integration run is kept) |
| `8c94394cd` | **the final source pin**: the port exchange's full shapes checked (`461a1b3cb`), and the tangent bound to the full producing context of its Word with raw Words refused (`8c94394cd`) | `source_8c94394cd.sha256` |

The commits after `8c94394cd` change documents and receipts only (`CONSTRUCTION_STATE.md`, the records, this directory).

## Runs

Host: 24 cores, shared. Every command ran inside `systemd-run --user --scope -p MemoryMax=6G` with `CARGO_BUILD_JOBS=5`,
`--test-threads=4` (one thread for the single heavy test), the worktree's own `CARGO_TARGET_DIR`, one native command at a
time, no GPU, and the outer `timeout 300`. The deadline was 300 s for every command and was never raised. Peak is the
largest resident set of any single process the command waited for (`RUSAGE_CHILDREN`), not an aggregate; on a build it is
the compiler. The projection is the largest earlier measured wall time of the same command set; where there was none, it is
the CLAUDE.md plan for an unmeasured run (one to three minutes) and the deadline bounds the ratio.

| Run (log) | Pin | Projection (ms) | Wall (ms) | Measured / projected | Peak (KiB) | Outcome |
|---|---|---|---|---|---|---|
| `baseline_check_2a427d819.log` `cargo check --all-targets` on the base, dependency cache reflinked | base | unmeasured, ≤ 180,000 | 14,829 | 0.08 | not recorded | exit 0; the inherited warnings, `HeldContactVariation::advanced` among them |
| `live_equals_recorded_before_deletion_def966c7e.log` variation, material-tangent, physical-communication, enforcement tests | `def966c7e` | 61,008 (45,009 + 15,999) | 50,070 | 0.82 | 4,301,148 | 45 passed; **ten Word runs each printed `live==recorded`** |
| `gate_def966c7e.txt` `tools/gate.sh` | `def966c7e` | unmeasured, ≤ 180,000 | 50,865 | 0.28 | 2,859,860 | check ok, guard-lints ok, guard-doctests 77 passed |
| `variation_after_deletion_34e807d3b.log` `holon::variation`, `hnn::word::variation` | `34e807d3b` | 50,070 | 21,027 | 0.42 | 2,982,968 | 10 passed, including the durable live-equals-recorded test |
| `hnn_word_physical_enforcement_34e807d3b.log` `holon::variation`, `hnn::word`, material-tangent, physical-communication, enforcement, `hnn::tests::physical` | `34e807d3b` | unmeasured, ≤ 180,000 | 277,156 | 0.92 of the deadline | 230,948 | 64 passed (test time 277.00 s). **Projection error:** the filters `hnn::word` and `hnn::tests::physical` matched far more tests than the 16 s sets measured earlier; the run ended 22.8 s inside the deadline and was not repeated at the later pins |
| `gate_34e807d3b.txt` | `34e807d3b` | 50,865 | 28,156 | 0.55 | 2,607,068 | check ok, guard-lints ok, guard-doctests 77 passed |
| `material_tangent_world_incomplete_dae851e7e.log` the whole `material_tangent_world` and `world_model` binaries | `dae851e7e` | unmeasured, ≤ 300,000 | 300,014 | 1.00 (killed by the outer timeout) | 2,654,352 | **INCOMPLETE, exit 124.** 16 tests had passed; heavy tests were still running and `world_model` had not started. Not relaunched with a larger deadline: the binary was split below, and the heavy tests belong to the validation queue |
| `gate_8c94394cd.txt` `tools/gate.sh` | `8c94394cd` | 50,865 | 36,804 | 0.72 | 2,751,632 | check ok (3,115 ms), guard-lints ok (10,621 ms), guard-doctests 77 passed (23,035 ms) |
| `passage_and_globe_8c94394cd.log` `physics::fluid::medium`, `receiver::globe`, `holon::variation` | `8c94394cd` | 85,401 | 59,190 | 0.69 | 1,807,852 | 36 passed, 1 ignored (the development read) |
| `variation_material_tangent_physical_462_8c94394cd.log` `hnn::word::variation`, material-tangent (6 tests, the raw-Word, commit/opening and port-shape tests among them), physical-communication, enforcement, `hnn::reference` (the 462 grain-refinement fixture), `hnn::tests::finite_decrease` | `8c94394cd` | 61,008 | 15,972 | 0.26 | 58,032 | 69 passed |
| `world_flows_fast_8c94394cd.log` `material_tangent_world` without the loops, the 40-encounter passages and the cycles (`--skip forty_encounters --skip loop_is_read --skip cycle`) | `8c94394cd` | unmeasured, ≤ 300,000 | 90,764 | 0.30 | 2,901,392 | 20 passed (test time 69.43 s) |
| `world_flows_cycles_8c94394cd.log` `material_tangent_world` `cycle` | `8c94394cd` | unmeasured, ≤ 300,000 | 188,983 | 0.63 | 99,504 | 5 passed (test time 188.87 s) |
| `world_model_8c94394cd.log` the `world_model` binary | `8c94394cd` | unmeasured, ≤ 300,000 | 8,041 | 0.03 | 840,044 | 11 passed |
| `world_flow_per_encounter_second_8c94394cd.log` one heavy test, `the_per_encounter_loop_is_read_on_a_second_fixture`, the continuing tangent over encounters | `8c94394cd` | 167,157 (the validation queue's earlier unit) | 107,859 | 0.65 | 34,816 | 1 passed (test time 107.79 s) |

## The equations and their readings

- **Live equals recorded**, before the recorded loop was deleted (`live_equals_recorded_before_deletion_def966c7e.log`):
  ten Word runs, each requiring the columns entering every tick and the end columns to be equal as exact rationals. The
  gain fixture's two Words (12 parameters, 3 ticks): nonzero entries at the end 432 and 432, summed over the entering
  columns 432 and 1224. Eight Words of the physical-communication tests (seven with 12 parameters, one with 108): at the
  end 144, 144, 192, 144, 144, 192, 192 and 4320; summed over the entering columns 216, 414, 486, 216, 414, 552, 552 and
  6696.
- **After deletion**, the control is the test `the_live_columns_equal_the_columns_advanced_from_the_recorded_ticks`
  (`variation_after_deletion_34e807d3b.log`, and again at the final pin): the same equality against the Word's record
  (`Word::executed_at`, `cfg(test)`), the readings `(432, 432)` and `(432, 1224)` asserted, and the hook's contact states
  and midpoints equal to the record's at every tick.
- **The acoustic readings.** The passage tests print every reading of the pin line for line: all 241 reading lines of
  `join3_tests.log` (`2026-10-11-cross-medium`, the pin's own run) appear in `passage_and_globe_8c94394cd.log`, apart from
  times and the new tests' lines. Against `passage_final.log` (the earlier pin of that join) the one differing reading is
  `(e) continuation text`, 19917 bytes against 19644, which `join3_tests.log` already prints (the join-2 founding lines).
- **Source identity** (`a_source_with_equal_first_jet_is_refused_by_identity`): at `w = 1` both Codex arrivals give
  `φ = 5/72` and `g = −13/270`; at `w = 2` `17669/480200` against `19856/480200`; at `w = 3` `4409/204800` against
  `6596/204800`. `B` is refused for `A`'s comparison, a reconstructed equal source is refused, an `Arc` clone passes, a
  dropped source is named unavailable, and an arrival off the torus is a typed `FluidError::Shape`.
- **The tangent's producing context.** The raw-Word route (`a_raw_word_with_no_declared_producer_is_refused_never_identified_with_another`), equal operands at
  another commit and under another absorption (`a_tangent_refuses_equal_operands_of_another_commit_or_opening`), and the
  eight port-exchange shape cases (wrong output rows and wrong input columns of each of `F`, `G`, `P`, `Q`) are in
  `variation_material_tangent_physical_462_8c94394cd.log`; the coupled prospective passage's re-run binds, as the
  cycle, prospect, teaching and continuing-encounter tests (`world_flows_*`, `world_flow_per_encounter_second_*`) read.

## Not run

- Nine long `material_tangent_world` tests, left to the validation queue (its earlier units read 165 to 377 s each):
  `the_passage_over_forty_encounters`, `the_second_passage_over_forty_encounters`,
  `the_per_encounter_loop_is_read_against_its_twin`, `the_prospect_loop_is_read_against_its_twin`,
  `the_prospect_loop_is_read_on_a_second_fixture`, `the_schedule_loop_is_read_against_its_twin`,
  `the_schedule_loop_is_read_on_a_second_fixture`, `the_world_loop_is_read_against_its_twin_over_encounters` and
  `the_world_loop_is_read_on_a_second_fixture`. Of the binary's 35 tests, 26 ran at the final pin.
- The runs at `dae851e7e` other than the incomplete integration run were superseded by the runs at `8c94394cd` on the
  same sets and are not kept.
- The `hnn::tests::physical` family and `hnn::word` beyond the variation set were run once, at `34e807d3b` (277 s), and
  not repeated.
- The full library suite and the GPU suite, by instruction.
