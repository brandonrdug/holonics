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
