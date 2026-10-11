# Integration receipts (October 11)

## At 047297c48 (L1, L2, L3, L5a, L6, L7 merged; the L5a/L6 seam fixed)

- gate check: ok (13694 ms)
- gate guard-lints: ok (18412 ms)
- gate guard-doctests: ok (19786 ms)
- gate_exit 0

- Full library suite, `cargo test -p holonics --lib -- --test-threads=4`:
  test result: FAILED. 1300 passed; 1 failed; 0 ignored; 0 measured; 0 filtered out; finished in 519.31s
  exit 101 wall_ms 602506
- The one failure is the pre-existing `hnn::reference::continuation::reached_contact_storage_reacts_together_and_reenters_on_actual_support` (`continuation.rs:462`). It fails at `62f38ff73` and at `8021fbfbb` alike.

## Before L7 (at the seam fix)

- test result: FAILED. 1286 passed; 1 failed; 0 ignored; 0 measured; 0 filtered out; finished in 454.33s
- exit 101 wall_ms 490916
