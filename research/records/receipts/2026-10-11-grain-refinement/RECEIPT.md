# The grain follows the move: receipts (October 11)

The law, its scope and the thirteen first-version failures are in the library endgame record, §6, L1 ("The repair, built"). Owners:
- `hnn::constitution::{Constitution::refined_below_grain, GrainRefinement, RefinementWithheld, DepositReading::refined}`;
- `hnn::word::continuation::ContactCut::continue_free`;
- Lean `HNN/LatticeDeposit/Rebase.rebase_lands_of_half_lt`, written; its check is queued at the sole validator.

Atlas: `hnn.grain-follows-move`, `hnn.free-continuation`. The rows `info.closed-second-law` and `heat.ideal-reservoir` are graded with G13's accepted native check.

## Runs

All runs used the integration worktree's own target, 5 build jobs and 4 test threads. Measured wall times are given in ms.

| Run | Projection | Deadline | Wall | Peak RSS | Outcome |
|---|---|---|---|---|---|
| First version, full lib suite | ≤ 602,506 ms (earlier integration suite) | 900 s | 345,402 | 1,809,664 KiB | 1306 passed, 13 failed (`suite_first_version_failures.log`) |
| Revised source, gate | ≤ 46,084 ms | 300 s | 37,419 | — | exit 0 (`gate_revised.log`) |
| Revised source, full lib suite | ≤ 602,506 ms | 900 s | 520,955 | 2,020,712 KiB | 1319 passed, 0 failed (`suite_revised.log`) |
| Final source, gate | ≤ 46,084 ms | 300 s | 20,256 | — | exit 0 (`gate_final.log`) |
| Final source, 462 and `finite_decrease` | ≤ 300 s | 300 s | — | — | 16 passed (`targeted_final.log`) |

Measured over projected: the revised full suite ran 520,955 / 602,506 of its projection, inside the 900 s deadline.

## Source binding

- `source_suite_run.sha256`: the source the revised full suite ran on. The first line is the hash of the whole working-tree diff; then one line per changed file.
- `source_final.sha256`: the committed source.
- Between the two, three files changed:
  - `constitution.rs`: docstring only. It names contact 1's stiffness Gram as the withheld form, and contact 0's `diag(13/4, 0)` as one that certifies.
  - `reference/continuation.rs`: the 462 test prints the withheld contact's storage and stiffness Grams and asserts their ranks (stiffness rank-deficient, storage full rank).
  - the endgame record: documentation only.
- `docs/atlas/physics.tsv` changed after the suite (the G13 grade), and is not compiled.
- The final source passed the gate and the two affected test groups. No law changed after the full suite.

## Exact readings (462 fixture, `targeted_final.log`)

- Contact 0 refines 13 levels, from `2^-14` to `2^-27`. Its largest carried move is `368171635246089712170059/62496268185077049818559283200000`.
- Five entries land: stiffness entries 0 and 1 take `1/2^27` each, and the factor scales take `57/2^21`, `57/2^23` and `57/2^21`.
- The applied stiffness form moves by `−335544319/2^53`.
- Contact 1 is withheld (`UncertifiedStorage`). Its stiffness Gram `[[9/4, 3/4], [3/4, 1/4]]` is rank one, and its storage Gram `diag(1/2, 1/2)` is full rank.
- The later same-family comparison differs from the free continuation (`HolonRatio` unequal). Both readings keep the grain-16 cells (carry −1, phase 15) and (carry 0, phase 0); the fibres and phases move by the exact amounts in the record.
