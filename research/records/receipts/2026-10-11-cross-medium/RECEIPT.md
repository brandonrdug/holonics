# The cross-medium passage: receipts (October 11)

The law, the acceptance and the readings are in the
[cross-medium record](../../2026-10-11_THE_CROSS_MEDIUM_PASSAGE_A_FLUID_TORUS_DRIVES_A_GLOBE_THAT_LEARNS_THROUGH_THEIR_JOINT_RETURN.md).
Branch `claude/cross-medium-20261011`; base `492768b2f`, which merges the integration branch at `ed75a4fb3` with G14's
unsealed tip `f6e99bda0`.

## Runs

All runs used the worktree's own target (`.local/target`), 5 build jobs and 4 test threads. Each ran in its own
user scope under an 8 GiB aggregate memory cap, with an outer `timeout` at its deadline. Peak memory is the scope's
`memory.peak`. Wall times are in ms.

| Run | Command | Projection | Deadline | Wall | Peak | Outcome |
|---|---|---|---|---|---|---|
| `gate0` | `tools/gate.sh` on the merged base `492768b2f` | unmeasured fresh target, planned 10–15 min | 1,200 s | 56,600 | 2,482,958,336 (summed RSS samples, 2,424,764 KiB) | check ok 14,646, guard-lints ok 20,546, guard-doctests FAILED 21,396: the one failure is G14's `hnn::port::ReturnCapability` `compile_fail,E0423` guard, which compiles to E0603 (inherited from `f6e99bda0`, not a merge seam) |
| `build1` | lib-test build | unmeasured | 900 s | 16,805 | — | exit 101: a medium test still named the port's old `ring_law` |
| `build2` | lib-test build | unmeasured | 900 s | 36,042 | 4,317,745,152 | exit 0 |
| `tests1` | the changed owners and all passage tests together | planned 1–3 min (unmeasured) | 300 s | 300,030 | 167,448,576 | **incomplete** (exit 124): 19 passed; the main test finished (F9), (a) and (b) at 36 ticks and was inside its deposit; the open-residual test reached turn 6. Not relaunched with a larger deadline |
| `dev1` | the development read (ignored test, alone) | planned 1–3 min | 180 s | 39,848 | 3,363,102,720 | per tick 4–531 ms rising with the carrier (bank denominator 857 bits at tick 35); one reception 18,676 ms |
| `main1` | the main passage test alone, 24 ticks, the step read at the published material | ≤ 150 s from `dev1` | 300 s | 65,828 (test 47,470) | 4,060,254,208 | 1 passed: first reception 7,197, deposit 5,866, later reception 29,064 |
| `ef1` | the contrast, remount and relabelling tests (16 ticks) | ≤ 120 s from `dev1` | 300 s | 53,187 | 111,558,656 | 3 passed |
| `open1` | the open residual, 6 turns of the full medium | ≤ 300 s (`tests1` reached turn 6) | 300 s | 47,248 | 60,776,448 | 1 passed; turn 5 at 5,788 ms, turn 6 at 46,919 ms |
| `owners1` | the changed owners' other tests | ≤ 120 s | 180 s | 4,355 | 310,886,400 | 78 passed, 1 failed: the port's new count check ran before the Holarchy's loaded-ring refusal |
| `owners2` | the same after the repair | ≤ 120 s | 180 s | 9,435 | 2,680,975,360 | 79 passed |
| `hnn1` | the HNN tests the `Lattice` refactor and the ring's port touch | ≤ 300 s | 300 s | 2,999 | 37,367,808 | 80 passed (the 462 grain-refinement fixture among them) |
| `gate1` | `tools/gate.sh` | ≤ 77 s (`gate0`) | 300 s | 77,343 | 4,718,546,944 | check ok 15,171, guard-lints ok 26,950, guard-doctests 75 passed and the inherited G14 failure |
| `final1` | every touched test after the clippy repairs: the medium, globe, parametron, conformance, deposition and reception owners, the passage tests, and the HNN constitution, propagation, wave-digital, globe-port and rebase tests with the 462 fixture | ≤ 150 s | 300 s | 99,756 (test 74,780) | 3,612,839,936 | 164 passed, 1 ignored (the development read); the passage readings are line for line those of `main1` |
| `gate2` | `tools/gate.sh` | ≤ 77 s | 300 s | 29,228 | 4,635,136,000 | check ok, guard-lints ok, guard-doctests 75 passed and the inherited G14 failure |
| `final2` | the passage tests on the committed source (a probe's print label corrected) | ≤ 100 s | 300 s | 65,685 (test 58,420) | 2,948,673,536 | 5 passed, 1 ignored; readings identical to `main1` (`passage_final.log`) |
| `gate3` | `tools/gate.sh` after the label fix | ≤ 30 s | 300 s | 19,544 | 4,634,222,592 | check ok 3,259, guard-lints ok 9,923, guard-doctests 75 passed and the inherited G14 failure |
| `landing1` | the deposition owner's tests with the grain landing's refinement test | ≤ 60 s | 180 s | 12,242 | 2,796,204,032 | 14 passed (`landing_test.log`) |
| `gate4` | `tools/gate.sh` on the committed source | ≤ 30 s | 300 s | 22,453 | 4,702,314,496 | check ok 3,874, guard-lints ok 11,359, guard-doctests 75 passed and the inherited G14 failure (`gate_final.log`) |

Measured over projected:
- `tests1` overran its unmeasured plan. The cause is located: each probe evaluated the score at `θ + ηΔ`, whose
  stiffness carried the covector's own thousand-bit digits into every probe tick. The repair is the declared read,
  not the limit: the probe is taken at the landed material, and the passage is 24 ticks.
- `main1` ran 65,828 ms of its 150,000 ms projection.

## Files

- `passage_final.log`: the passage tests on the committed source (`final2`), the readings of (a)–(f) and the open
  residual, every exact value as printed.
- `passage_first_complete.log`: the first complete run of the main test (`main1`), identical in its readings.
- `touched_tests.log`: `final1`.
- `development_read.log`: `dev1`, the unit costs the projections read.
- `first_run_incomplete.log`: `tests1`, stopped at its deadline (incomplete).
- `owners_first_failure.log`: `owners1`, the ordering defect and its refusal text.
- `landing_test.log`: `landing1`.
- `gate_base.log`, `gate_final.log`: the gate's summary lines on the base and on the committed source (`gate4`).
- `source_final.sha256`: the changed source files of the committed tree.

Every log has the worktree path replaced by `<worktree>`.

## Second loop: the common-owner joins (October 11, after Codex's source and architecture reviews)

Same worktree and own target, 5 build jobs or 4 test threads (never both at once), one native command at a time,
each in its own user scope capped at 6 GiB (`MemoryMax=6G`, no swap), with an outer deadline of 300 s fixed once.
Peak is the largest child process's resident set (`ru_maxrss`), not the scope's sum; no run was stopped at the cap.

### Join 1: the issued comparison, and the halving law

| Run | Command | Projection | Deadline | Wall (ms) | Largest child peak | Outcome |
|---|---|---|---|---|---|---|
| `check1` | `cargo check -p holonics --all-targets` | unmeasured, incremental | 300 s | — | — | lib compiled; 2 test-only errors (a helper's lifetime capture), repaired |
| `check2` | the same | ≤ 30 s | 300 s | 9,270 | — | exit 0, no warning in the touched files |
| `gate3` | `tools/gate.sh` | ≤ 30 s (`gate4`: 22,453) | 300 s | 19,851 | 1,432,600,576 | check ok 3,310, guard-lints ok 9,963, guard-doctests 75 passed and the inherited G14 `ReturnCapability` failure (`join1_gate.log`) |
| `passage1` | the passage tests (first build of the changed source) | ≤ 150 s (`main1`: 65,828) | 300 s | 80,194 | 4,243,042,304 | 8 passed, 1 ignored; the printed readings equal `passage_final.log` line for line, apart from times and the new counterexample line |
| `touched1` | the continuation, deposition and HNN constitution and retention tests | ≤ 120 s | 300 s | 3,971 | 52,359,168 | 88 passed |
| `final1` | all of the above on the committed source (`join1_tests.log`) | ≤ 150 s | 300 s | 63,665 | 2,163,499,008 | 96 passed, 1 ignored (the development read) |

The passage's wall time is 63,665 ms over its 150,000 ms projection (the ratio of measured to projected is under
a half). The counterexample line in `join1_tests.log` gives the exact returns `[a, 4a]` and `[4a, a]`.

Files of this loop: `join1_tests.log` (`final1`), `join1_gate.log` (`gate3`), `source_join1.sha256` (the changed source
files of the join 1 tree). Every log has the worktree path replaced by `<worktree>`.

### Join 2: the continuation carries its founding declaration

| Run | Command | Projection | Deadline | Wall (ms) | Largest child peak | Outcome |
|---|---|---|---|---|---|---|
| `check` | `cargo check -p holonics --all-targets` | ≤ 30 s | 300 s | 8,928 | 1,789,710,336 | exit 0 |
| `tests1` | the passage tests, with `a_remount_refuses_another_founding_declaration` (`join2_tests.log`) | ≤ 150 s | 300 s | 73,986 | 4,317,396,992 | 9 passed, 1 ignored; every reading equals join 1's except the continuation text, 19644 → 19917 bytes |
| `gate1` | `tools/gate.sh` (`join2_gate.log`) | ≤ 30 s | 300 s | 30,876 | 2,937,516,032 | check ok, guard-lints ok, guard-doctests 75 passed and the inherited G14 `ReturnCapability` failure |

Files: `join2_tests.log`, `join2_gate.log`, `source_join2.sha256`.

### Join 3: the forward-mode stream replaces the stored trajectory and the reverse sweep

| Run | Command | Projection | Deadline | Wall (ms) | Largest child peak | Outcome |
|---|---|---|---|---|---|---|
| `equal1` | the test that equates the streamed sensitivities with the reverse sweep, with both paths in the tree (`join3_equality.log`) | ≤ 60 s (16-tick fixture, two receptions and a deposit) | 300 s | 35,374 | 4,132,757,504 | 1 passed: the streamed `g`, curvature `C₀`, pairing, first-order, cross and quadratic terms and both scores equal the reverse sweep's exactly |
| `gate1` | `tools/gate.sh` (`join3_gate.log`) | ≤ 35 s | 300 s | 33,780 | 2,898,366,464 | check ok, guard-lints ok, guard-doctests 75 passed and the inherited G14 `ReturnCapability` failure |
| `final1` | the passage, reception, deposition and HNN constitution and retention tests, after the reverse path was deleted (`join3_tests.log`) | ≤ 150 s | 300 s | 72,365 (test 57,330) | 3,786,080,256 | 99 passed, 1 ignored; every reading of (a)–(f) equals join 2's line for line |

In the main test the first reception takes 8,550 ms (7,248 before: the stream adds a primal and three columns per tick) and the
deposit 4,403 ms (6,592 before: no reverse sweep and no second tangent pass), the later reception 30,454 ms (27,335).

Files: `join3_equality.log`, `join3_tests.log`, `join3_gate.log`, `source_join3.sha256`.
