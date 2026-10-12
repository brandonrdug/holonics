# The joined library with the streaming variation, at one pin: changed-source evidence (October 11)

**Pin:** integration branch `claude/library-architecture-20261011` at `bbed9e60c3020d01a12ae33e0a1965ec2bd2169a`,
with a clean tree at launch (`dirty.txt` is empty). `manifest.txt` gives the pin's tree hash. It also enumerates every
blob under `crates/`, together with `Cargo.toml`, `Cargo.lock` and `tools/gate.sh`, so every compiled input is listed.

This run replays the joined evidence of `2a427d819` (receipts `15f3b62fb`, `f2d6dcb90`) on the changed source, using
the same runner unchanged. The source changed by the merge of the streaming variation (13 files in `crates/`; worker
pins `def966c7e`, `34e807d3b`, `dae851e7e`, `461a1b3cb`, `8c94394cd`; receipts `cc1afdaaf`). That merge brought:
- one live-tick column owner (`holon::variation::{TickColumns, ColumnLaw}`), consumed by the HNN contact variation
  through `Word::run_live`. The recorded-tick column loop is deleted.
- the acoustic passage on the same owner: source identity, placement, constant-workspace `receive`, and a full-`g`
  finite return.
- `MaterialTangent` bound to its Word's full producing context: field, operands, commit, current, opening and the
  source by identity. A raw Word is refused.
- the World port's exchange, shape-checked before anything advances.

`holonics-cuda` is unchanged in source, but its parity units compare the card against the changed host Word, so
they were rerun.

## Runs (23:19:28 → 00:00:22 UTC)

The integration lane ran in one systemd scope capped at 8 GiB: at most 4 host test threads, plus 1 GPU thread under
`.local/gpu.lock`. Projections and deadlines are the `2a427d819` run's, fixed before launch. The total was about
41 minutes, inside an outer 4,200 s deadline.

| Unit | Projection | Deadline | Wall (ms) | Outcome |
|---|---|---|---|---|
| Gate | ≤ 58,767 | 300 s | 53,899 | exit 0 (`gate.log`) |
| holonics lib suite | ≤ 553,941 | 900 s | 489,899 (peak 3,503,208 KiB) | 1368 passed, 0 failed, 1 ignored (`suite.log`) |
| Test builds | ≤ 24,863 (2a read) | 600 s | 26,343 | exit 0 |
| 8 quick integration binaries, whole, 4 at a time at 1 thread | each ≤ 114,148 | 900 s each | 379 to 93,992 | all exit 0 (`it_*.log`) |
| acoustic_encoding and material_tangent_world, one unit per test, 3 workers | ≤ 1,862,761 (2a pool) | 900 s per unit, 2,400 s pool | pool 1,787,186; largest unit 641,003 | 63 of 63 passed (`long_units.log`, `long_unit_list.txt`) |
| holonics-cuda parity, one unit per test, under the GPU lock | ≤ 739,118 (2a pool) | 456 s per unit, 1,200 s pool | pool 727,359 | 45 of 45 passed (`gpu_units.log`, `gpu_unit_list.txt`) |

Measured over projected:
- suite 489,899 / 553,941;
- long pool 1,787,186 / 1,862,761;
- GPU pool 727,359 / 739,118;
- test builds 26,343 / 24,863. The test builds exceeded their earlier read, but stayed inside their 600 s deadline.

`units.log` carries every unit's exit and wall time. `long_units.log` and `gpu_units.log` are each unit's result
lines, one `1 passed` per unit, with no unit lacking a result line.

## What this evidence covers, and what it does not

**Covers:** at this one pin, every exercised test passes:
- the gate's guards;
- the library suite (1368, up from 1357: the streaming variation's tests);
- every integration binary, including the whole `world_model` binary;
- each `material_tangent_world` test as its own unit;
- the host/card parity of every return.

This replaces, for the changed source, the incomplete whole-binary read at `dae851e7e` (`keep_mt4`: exit 124 at
300,014 ms). That read stays recorded as INCOMPLETE in the streaming-variation receipts. It is not upgraded: the
present read is per test, not one whole-binary invocation.

**Does not cover:**
- The context fixture's isolated commit/opening/current refusals. Those landed after this pin, as a test-only
  change (`f97403e31`, receipts `3c40c7550` and `86894280d`), and their own targeted receipt covers them. The suite
  here ran the earlier version of that test, whose scope is source and material refusal only.
- The Word's reverse `pull_back`, which stays the named open span-local tape: the HNN is not tape-free.
- Full dormant reconstruction; the thermal, phase and moving-support joins; the charted word's carrier-aware
  refinement; the source-moment closed form; the full medium `B(u,s)`; delayed source re-reading; storage
  reopening.
- A whole-suite single-invocation GPU read, which is unmeasured: the parity is graded per test.
