# The held comparison's live return: receipts (October 12)

Record: `research/records/2026-10-12_THE_HELD_COMPARISON_RETURNS_THROUGH_ITS_LIVE_COLUMNS.md`. Refs #73.

## Pin 1: the within-Word return from zero columns

The source is the pin-1 commit, from main `f1fa07fbc`. Its only code change is one test in
`crates/holonics/src/hnn/word/variation/gain.rs`.

Each run used the worktree's own fresh target, 5 build jobs and 4 test threads, under an 8 GiB scope. These were
unmeasured development reads, planned at one to three minutes each, with a 600 s deadline.

| Run | Wall | Outcome |
|---|---|---|
| first read (all-station mask only) | 39,899 ms (fresh build included) | 3 passed |
| `hnn::word::variation::gain`, every mask (`pin1_gain_tests.log`) | 12,295 ms | 3 passed, 0 failed |
| gate (`pin1_gate_tail.txt`) | 64,511 ms | exit 0 |

The readings are the nonzero entries of the 12 returned coordinates, one read per opening and compared
partition:

| Opening | `[T,F]` | `[F,T]` | `[T,T]` |
|---|---|---|---|
| Rest | 9 | 12 | 12 |
| Received, no absorption | 9 | 12 | 12 |
| Received, complete absorption | 9 | 12 | 12 |

In every case, every coordinate equals `compose_contact`'s factor entry exactly.

## Pin 2a: the held comparison through its live columns

**Failed first pin.** `a2d71dd06` failed its gate (`failed_gate_a2d71dd06.txt`). The notebook example
`research/notebook/hnn_design/hnn_continuing_behavior.rs` printed the removed `credit.opening`, and the development
checks had compiled the library only. The run was stopped after the gate, and nothing past the gate is claimed for
`a2d71dd06`.

**Evidence pin.** `892b7bd2a` changes only that example, and the library source is identical to `a2d71dd06`. The tree
was clean at launch. `pin2a/manifest.txt` gives the tree hash and every blob under `crates/`, `Cargo.toml`,
`Cargo.lock`, `tools/gate.sh` and the notebook directory. The lane was one 8 GiB scope with 5 build jobs and 4 test
threads, from 00:39:32 to 00:49:59 UTC.

| Unit | Projection | Deadline | Wall (ms) | Outcome |
|---|---|---|---|---|
| gate | ≤ 69,229 | 300 s | 19,430 | exit 0 (`gate_tail.txt`) |
| lib suite | ≤ 553,941 | 900 s | 485,930 (peak 1,769,164 KiB) | 1370 passed, 0 failed, 1 ignored (`suite.log`) |
| test builds | ≤ 26,343 | 600 s | 26,104 | exit 0 |
| 8 quick integration binaries | each ≤ 114,148 | 900 s each | 365 to 94,052 | all exit 0 (`it_*.log`) |

**Readings on the held fixture** (targeted development reads, `pin1`-style, at the pin's source):
- the live window energies equal the reverse ones exactly;
- the stream ceiling is 8279030235/67108864 against the reverse maximum 38/297, a ratio of
  2458871979795/2550136832, in `[2^9, 2^10)`;
- the opening ceiling is 6620349061/524288 against the reverse scaled dual 37986385444874/15733084942575, a ratio
  in `[2^12, 2^13)`;
- the continuing test lands **4** factor families over three publications. Under the reverse metric at `f1fa07fbc`,
  read in its own worktree, it lands 6.

**Scope.** The pin's exercised tests pass. Its normalization is sound but more conservative, which is a failed
improvement: it lost two landings. Pin 2a′ is the repair. The producer's `Passage` stays (pin 2b).
