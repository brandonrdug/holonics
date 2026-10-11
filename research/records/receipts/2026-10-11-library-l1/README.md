# L1 receipts (October 11)

These are copied from the worker worktree `.local/wt/never-frozen-20261011/.local/receipts/` before its removal. The
source is `35783db02`, merged at `2a5983db2`. Large gate logs are kept as excerpts; their summaries are in the worker
record.

- `gate-baseline.excerpt.txt` and `gate-final.excerpt.txt`: the gate at `8021fbfbb` (60,174 ms) and on the committed
  source (52,921 ms; peak 2,397,204 KiB).
- `lib-tests-1.excerpt.txt` (1259 passed and 3 failed) and `suite-final.excerpt.txt` (1266 passed and 1 failed, the
  pre-existing `continuation.rs:462`; 470,539 ms; peak 2,810,368 KiB).
- `base-tests.log`: the same failure at `8021fbfbb`.
- `new-tests-1.log`: the new tests' exact readings (commit 3's forgettings, the 11 refusals, the falsifiers, the
  rebuilt address, the cold restore).
- `failing-1.excerpt.txt` and `failing-2.log`: the budget tests before and after their rewrite.
- `scratch2.log` and `measure-floor.log`: bits by owner over commits 2–6, and the 2950-bit floor after every
  forgetting.
- Not kept: the `8021fbfbb` `BudgetStop` line was printed to the terminal only; its numbers are in the record's
  section 6.
- Retired, as uncited working files: `budget-tests-baseline.log`, `measure-a1.log`, `measure-a2.log`, `scratch1.log`,
  `scratch3.log`, and the build target.
