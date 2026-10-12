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

## Pin 2a′: the opening costate read forward, and the run bound to its producing constitution

The evidence pin is `3a91ff534` (parents `dc64618ba`, then `892b7bd2a`), with a clean tree. `pin2a_prime/manifest.txt`
gives the tree hash and blobs. The lane was one 8 GiB scope with 5 build jobs and 4 test threads, from 00:55:28 to
01:06:03 UTC. The projections are the 892 run's measured walls.

| Unit | Projection | Deadline | Wall (ms) | Outcome |
|---|---|---|---|---|
| gate | ≤ 69,229 | 300 s | 51,979 | exit 0 (`gate_tail.txt`) |
| lib suite | ≤ 553,941 | 900 s | 461,773 (peak 1,777,084 KiB) | 1370 passed, 0 failed, 1 ignored (`suite.log`) |
| test builds | ≤ 26,343 | 600 s | 26,248 | exit 0 |
| 8 quick integration binaries | each ≤ 114,148 | 900 s each | 398 to 93,896 | all exit 0 (`it_*.log`) |

**Readings** (`targeted_readings.log`: the targeted modules at this source, 38 passed, 0 failed, 23,953 ms):
- the opening dual is read as 37986385444874/15733084942575, equal to the reverse law's; the opening costate
  equals the reverse law's entry by entry (gain test);
- the stream ceiling is 8279030235/67108864 against the reverse maximum 38/297, the only remaining ceiling;
- the continuing test lands **6** factor families over three publications, as under the reverse metric at
  `f1fa07fbc`. This closes 2a's 4-of-6 regression;
- the run refuses a Word on another material at the same commit, on `−F` with equal operands, on another receiving
  map with equal operands, on an equal separately opened source, and on other opening columns.

**Scope.** The pin's exercised tests pass. The held contact consumer reads no reverse sweep. The producer's
`Passage` stays (pin 2b). Open:
- The resource counters bound the retained columns and final matrices. They do not bound the opening basis's
  intermediate exact bits, and the declared ratio extent is not a whole transient-memory cap (review note).
- The opening basis is allocated before the extent and column-tick checks; the next pin moves it after them.

## Pin 2b: the held contact consumer on a Word that keeps no per-tick record

The evidence pin is `5d08c0cda` (parent `6afe59c77`; it carries the allocation-order change), with a clean tree. The
lane was one 8 GiB scope with 5 build jobs and 4 test threads, from 01:18:42 to 01:29:16 UTC.

| Unit | Projection | Deadline | Wall (ms) | Outcome |
|---|---|---|---|---|
| gate | ≤ 69,229 | 300 s | 49,215 | exit 0 (`gate_tail.txt`) |
| lib suite | ≤ 553,941 | 900 s | 463,502 (peak 1,780,364 KiB) | 1371 passed, 0 failed, 1 ignored (`suite.log`) |
| test builds | ≤ 26,343 | 600 s | 26,271 | exit 0 |
| 8 quick integration binaries | each ≤ 114,148 | 900 s each | 374 to 93,615 | all exit 0 (`it_*.log`) |

`targeted_readings.log` holds the affected modules at this source, 39 passed, 21,716 ms. The native held tests run
the live Word: the opening dual is read exactly and 6 factor families land.

**Source review withheld acceptance at this pin; 2b′ answers it:**
- `Word::forward` runs ticks on a live Word before its refusal;
- `partings` (and `balances`/`field_balances`) return a folded or empty slice instead of a typed refusal;
- `ContactCommunication.balances` switches between 1 and `T` entries with no declared kind;
- the live/recording control did not reach the deposit, publication, rebase and later face, nor the
  ended-at-last-junction carry.

This pin's exercised tests pass, and its reader contract is superseded by 2b′.

## Pin 2b′: the live Word's typed readers and explicit receipts; the control reaches publication

The evidence pin is `29e104d53` (parent `5d08c0cda`), with a clean tree. The lane was one 8 GiB scope with 5 build jobs
and 4 test threads, from 01:31:57 to 01:42:37 UTC.

| Unit | Projection | Deadline | Wall (ms) | Outcome |
|---|---|---|---|---|
| gate | ≤ 69,229 | 300 s | 46,853 | exit 0 (`gate_tail.txt`) |
| lib suite | ≤ 553,941 | 900 s | 470,733 (peak 1,762,128 KiB) | 1372 passed, 0 failed, 1 ignored (`suite.log`) |
| test builds | ≤ 26,343 | 600 s | 26,833 | exit 0 |
| 8 quick integration binaries | each ≤ 114,148 | 900 s each | 311 to 93,947 | all exit 0 (`it_*.log`) |

`targeted_readings.log` holds the affected modules at this source: 40 passed, 0 failed, 56,834 ms with the build.
They include:
- `a_live_word_reads_as_the_recording_word_and_keeps_no_record`, which covers the deposit, the ended carry, and
  `forward`'s refusal with count, clock, change and end compared before and after;
- `the_live_word_publishes_as_the_recording_word`, which runs the native continuing consumer live and recording through
  three publications and a later blind face, with every reading equal.

**Review.**
- The physics review accepted this source.
- The API review withheld it on one residual: `Kept::as_slice` and `as_mut_slice` returned empty history for a
  folded public receipt. 2b″ removes them.

The test builds ran 26,833 / 26,343 of their earlier read, inside their deadline.

## Pin 2b″: no untyped history at the public `Kept` boundary

The evidence pin is `9ac41be98`, with a clean tree. Its source is `abec82524`, with the 2b′ receipt cherry-picked
(`f6cb4d924`) and the test correction `9ac41be98`. The lane was one 8 GiB scope with 5 build jobs and 4 test threads,
from 01:44:57 to 01:55:36 UTC.

| Unit | Projection | Deadline | Wall (ms) | Outcome |
|---|---|---|---|---|
| gate | ≤ 69,229 | 300 s | 47,533 | exit 0 (`gate_tail.txt`) |
| lib suite | ≤ 553,941 | 900 s | 465,075 (peak 1,766,880 KiB) | 1372 passed, 0 failed, 1 ignored (`suite.log`) |
| test builds | ≤ 26,343 | 600 s | 25,569 | exit 0 |
| 8 quick integration binaries | each ≤ 114,148 | 900 s each | 385 to 99,341 | all exit 0 (`it_*.log`) |

`targeted_readings.log` holds the affected modules at this source: 40 passed, 0 failed, 23,579 ms.

**Review.** Both source lanes accept this pin: physics (carried from 2b′) and API (the public-history residual
closes).

**Scope.**
- The native held contact consumer runs on a Word that keeps no per-tick record. Its comparison returns through
  the live columns, and its stations are read in the live tick.
- Every reader of an earlier tick refuses a live Word before any state change, and its receipts say what they are.
- The non-held observed comparison, the World boundary, the recorded refine and the other reverse consumers keep
  the recording Word. The HNN is not tape-free.
