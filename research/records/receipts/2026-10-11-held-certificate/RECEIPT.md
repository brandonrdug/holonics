# The held-state energy certificate (F9's Rust half): receipts (October 11)

The law and its scope are in the library endgame record, §6, L1 ("A frozen point, F9"). Owners:
- `hnn::constitution::{certify_held_growth, DepositReading::held_certified}`;
- `hnn::word::finite_gain::FiniteContactSpans::{holding, held_displacements}`;
- `hnn::word::continuation::ContactCut::held_displacements`;
- Lean `Holon/Deposition.{held_committed_energy_bound, committed_energy_bound, silent_mode_reopens_only_held}`, natively checked at `ed75a4fb3` (Codex's sole validator).

Atlas: `hnn.held-energy-certificate`.

## Runs

All runs used the integration worktree's own target, 5 build jobs and 4 test threads.

| Run | Projection | Deadline | Wall | Peak RSS | Outcome |
|---|---|---|---|---|---|
| Gate | ≤ 46,084 ms | 300 s | 30,836 ms | — | exit 0 (`gate.log`) |
| Full lib suite | ≤ 520,955 ms (the previous suite) | 900 s | 551,295 ms | 2,079,532 KiB | 1319 passed, 0 failed (`suite.log`) |
| 462 fixture | ≤ 300 s | 300 s | — | — | 1 passed (`fixture_462.log`) |

Measured over projected for the suite: 551,295 / 520,955 ms. That is above the projection and inside the deadline. The receipt keeps the overrun, and the next projection takes 551,295 ms as its largest measured value.

## Source binding

`source_suite_run.sha256` is the source the suite ran on; `source_final.sha256` is the committed source. The Rust files are identical in both. After the suite, only the endgame record and `docs/atlas/objects.tsv` changed, and neither is compiled.

## Readings (the 462 fixture)

- Both contacts refine and land: contact 0 by 13 levels, five entries; contact 1 by 16 levels, four entries. Contact 1's stiffness entry 0 takes `−1/2^22`, and its scales take `771/2^22`, `193/2^22` and `771/2^22`.
- Contact 1's stiffness Gram is rank deficient, and the uniform certificate returns none.
- Contact 1's held displacement stores energy in that stiffness. The ratio after over before is `553739110987537012018849748228378757398948335696451856911789361518304841/553739317698951432902317253835534504002814567620880543834787639459840000`, below one, so it certifies at `ε = 0`.
- `held_certified = [Channel(1)]`.
