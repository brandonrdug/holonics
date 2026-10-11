# L5a receipts (October 11)

These are copied from the worker worktree `.local/wt/holon-law-media-20261011` before its removal. The source is
commit `fa4edf0b2`, merged into `claude/library-architecture-20261011` at `35ad12c83`.

- `gate.txt`: the final gate (21,443 ms wall; peak 1,358,320 KiB).
- `full_suite_excerpt.txt`: the conformance, propagation and wave tests of the full lib suite, with its totals:
  1267 passed and 1 failed (465,483 ms wall; peak 1,641,660 KiB).
- `base_control.txt`: the same failure at the base `8021fbfbb` (`continuation.rs:462`), so it predates L5a.
