# The card's deposit carries the host's prior admission: receipts (October 11, #76)

All runs used the worktree's own target, 5 build jobs, a user systemd scope capped at the stated
memory with no swap (its `memory.peak`, which counts page cache, is the peak given), and the GPU lock
for every card command. Wall times are in ms. The base is `39c175222`; the change is `a311b09ab`
(source identity of the runs `ab377eb4732ea477`, the hash of its diff against the base and the new
module, checked unchanged before the commit).

| Run | Source | Projection | Deadline | Wall | Peak bytes | Outcome |
|---|---|---|---|---|---|---|
| GPU suite, whole (`--lib`, 1 thread) | base | 145,865 + 25% | 183 s | 142,114 | 1,239,916,544 | 31 passed, 13 failed (`gpu_base_whole_suite.log`, `base_first_differences.tsv`) |
| GPU suite, whole | change | 145,865 + 25% | 183 s | 183,036 | 608,518,144 | **incomplete** at its deadline: 13 of 45 passed, the 14th (`the_card_absorbs_each_reception_as_the_reference`) running (`gpu_whole_suite_incomplete.log`) |
| GPU suite, one test per unit | change | per unit ≤ 456 s; sequence 1,200 s | 456 s a unit, 1,200 s | 899,512 (units 849,387; the rest the lock wait) | 890,384,384 | 45 of 45 passed (`gpu_units.log`) |
| `located_ingest` and the `mount-smoke` unit tests | change | ≤ 60 s each | 60 s each | 1,348 | 48,607,232 | 1 passed, 0 tests (`gpu_other_targets.log`) |
| `holonics-cuda` doctests | change | unmeasured | 300 s | 582 | 284,315,648 | 0 doctests |
| Host library suite (4 threads) | change | 551,295 (largest measured) | 690 s | 559,240 | 1,089,069,056 | 1342 passed (`library_suite.log`) |
| Gate 1 | change | ≤ 46,084 (largest measured) | 300 s | 49,742 | 3,465,388,032 | passed; 77 doctests (`gate.log`) |

**Projection errors, reported as such.**
- The whole-suite projection came from runs in which the 13 lockstep tests stopped at their first
  difference, so it measured a shorter workload than a passing suite. The run at the change stopped
  at its deadline and is incomplete; its deadline was not raised. The next read changed the
  partition: one invocation per test, each under its own deadline, one line per unit with its time.
- The per-unit bound, 456 s, was the last complete suite (October 5, 364,670 ms for 40 tests) plus
  25%. That suite predates the reception-absorption and pump tests. Two units dominated:
  `the_card_carries_the_pump_as_the_reference` 392,775 and
  `the_card_absorbs_each_reception_as_the_reference` 244,992, both read beside the host library
  suite's 4 threads and other lanes (load average 16 to 20 on 24 cores). Measured over projected for
  the pump unit: 392,775 / 456,000, inside its deadline.
- Gate: 49,742 / 46,084, above the projection (its clippy ran fresh in this target), inside the
  deadline. Library suite: 559,240 / 551,295, above the projection, inside the deadline. The next
  projections take these as their largest measured values.
- Two reads of the package's other targets were stopped by their own 1,700,000,000-byte cap
  (`oom-kill`, each about 1.5 GB at the kill): the cap was set for running the card while the target
  set needed a compile (lesson 15). They were not rerun under a larger cap: the build was separated
  (`--no-run`, 3,062,218,752 bytes peak, 24,538 ms) and only the run kept the card's cap.

**The 13 formerly failing tests at the change** (one unit each, ms): absorbs each reception 244,992;
carries each reception 16,778; carries the pump 392,775; carries the reference on a generic
constitution 8,357; holds a rate past a word's width 2,038; across a moved receiving prior 25,254;
on a generic constitution 8,455; on campaign one 9,701; on deferred compares 2,112; on the chain
33,828; through a releasing collapse 4,527; with resonators 10,479; the loaded source with
`Y = 4` and hop two 1,994. Each passed with the full `same()` comparison of every return.
