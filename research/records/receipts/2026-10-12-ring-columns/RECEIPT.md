# Ring columns: receipts (October 12)

Record: [the ring element returns through its live columns](../../2026-10-12_THE_RING_ELEMENT_RETURNS_THROUGH_ITS_LIVE_COLUMNS.md).
Refs #73 #62.

## Pin 1: equality evidence (development reads)

Worktree `ring-columns-20261012` from main `95218fb0a`, built in its own target (a reflink copy of the main
checkout's, so only the changed crate rebuilt). One Rust lane; the test binary's worker threads are the
default pool (not capped). These are development reads, not the seal.

| Read | Projection | Deadline | Measured wall | Peak resident | Result |
|---|---|---|---|---|---|
| type check (`cargo check --lib --tests`, `-j 12`) | 1–3 min, unmeasured | 900 s | 16,536 ms | not read | one ambiguous trait call, fixed |
| first test build and run (`pin1_first_read.log`) | 1–3 min, unmeasured | 900 s | 37,216 ms (build 35.53 s) | not read | every entry equal; the run failed on its own nonzero assertion under the first-station mask at Rest, where both returns are zero (record §3) |
| corrected build and run (`pin1_dev_read.log`) | 37,216 ms measured | 600 s | 21,660 ms (test 10.95 s) | not read | `ok`: 9 cases × 136 coordinates equal |
| the test binary alone, in a transient service with an 8 GiB ceiling (`pin1_service_read.log`) | 11 s measured | 120 s | 11,006 ms (service runtime); CPU 72,306 ms | systemd's rounded summary `11.5M`; the reservation (8 GiB) is not the reading | `ok` |

Ratio of measured to projected: the corrected run 21,660 ms against the first read's 37,216 ms (the build
was incremental). The exact byte peak is not read here (no `/usr/bin/time` on the host; the service summary
rounds); the seal reads it exactly.

Nonzero entries per family (forward and reverse equal at every entry), of 136 coordinates:

| Opening | Stations compared | Passive | Contrast | Slice `u` | Slice `v` | Sheet |
|---|---|---|---|---|---|---|
| Rest | both | 32 | 24 | 32 | 24 | 8 |
| Rest | first | 0 | 0 | 0 | 0 | 0 |
| Rest | second | 32 | 24 | 32 | 24 | 8 |
| Received, no absorption | both | 32 | 32 | 32 | 24 | 8 |
| Received, no absorption | first | 16 | 16 | 16 | 12 | 4 |
| Received, no absorption | second | 32 | 32 | 32 | 24 | 8 |
| Received, complete absorption | both | 32 | 24 | 32 | 24 | 8 |
| Received, complete absorption | first | 0 | 0 | 0 | 0 | 0 |
| Received, complete absorption | second | 32 | 24 | 32 | 24 | 8 |

Gate 1 as a development read (`pin1_gate_tail.txt`): check 14,303 ms, guard lints 21,529 ms, guard doctests
23,026 ms (77 passed); 58,884 ms wall, under an 8 GiB scope ceiling (the reservation, not a reading).
Clippy's notes on the changed lines are the crate-wide `result_large_err` on `HnnError`, as on every other
`Result<_, HnnError>`.

The Lean counterpart `HNN/Word.reaction_stage_material_adjoint` is not checked here; its check is the sole
Lean validator's.

## Pin 2a with the covector ceiling: a failed consumer gate (development reads)

This source is preserved as it failed. Its ring covector scale is the element stream's ceiling
`c′_g = ⌈√(κ²_g‖g‖²)⌉` (`FiniteContactSpans` with an element injection).

The source was first edited past the failure, then reconstructed by inverse edits. The reconstruction
reproduces every printed line of the first read identically (`first_read.log` against
`reconstructed_read.log`: all ratios and every stepped and vanished family). Reads ran at `-j 5`, with 4 test
threads, under an 8 GiB scope.

| Read | Deadline | Measured wall | Result |
|---|---|---|---|
| ring tests, first full read (`first_read.log`) | 600 s | 25,531 ms (tests 17.21 s) | pass: oracle parity at all 6 ring compositions; landings below |
| the same, reconstructed (`reconstructed_read.log`) | 600 s | 23,548 ms (tests 17.16 s) | identical output |
| exact-word Reference modules (`exact_modules_tail.log`) | 900 s | 300,453 ms | 173 passed, 0 failed: no existing test reads ring landings, so none caught the freeze |
| two earlier reads (`earlier_reads.log`) | 600 s | 41,202 and 22,106 ms | the oracle's readings were recorded on rayon workers (fixed: recorded on the composing thread); an aeon awaiting its close stopped cycle 1 (fixed: closed between cycles) |

Ring factor-family landings over three cycles, passive and slices on 2 rings (12 family-steps):
- **A (forward, ceiling): 0 of 12.** Every ring step is certified at `η ∈ {1/128, 1/64}` and vanishes.
- **B (reverse control): 5 of 12.**
- The published element material differs from cycle 0 on. The faces and carried change differ from cycle 1
  on.
- Every ceiling over the reverse scale lies in `[2^9, 2^13)`.

## Pin 2a repaired: the element-forcing population (development reads)

The repair replaces the ceiling by the exact per-return covector scale, read from the element-forcing
population. Reads ran at `-j 5`, with 4 test threads, under an 8 GiB scope (the reservation, not a
reading).

| Read | Deadline | Measured wall | Result |
|---|---|---|---|
| ring tests (`exact_read.log`) | 600 s | 45,804 ms (tests 17.69 s) | pass: A and B equal at every cycle; ring families land 5 of 12 on both sides |
| exact-word Reference modules and every `variation::` test (`exact_modules_tail.log`) | 900 s | 296,065 ms | 188 passed, 0 failed |
| gate 1 (`gate_tail.txt`) | 900 s | 44,064 ms | check, guard lints, 77 guard doctests: ok |

The population's work at each compare of A:

| Cycle | Parameter columns | Forcing columns | Column-ticks (admitted) | Peak column bits | Station bits |
|---|---|---|---|---|---|
| 0 | 136 | 8 | 276 (432) | 220,921 | 29,186 |
| 1 | 136 | 12 | 280 (444) | 659,906 | 172,394 |
| 2 | 136 | 12 | 280 (444) | 1,362,137 | 392,666 |

The exact byte peak of the process is not read here; the seal reads it.
