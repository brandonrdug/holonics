# Receipts: the unfolded world, December 2

The record is
[An evaluation unfolds as a head walking a strand…](../../2026-12-02_AN_EVALUATION_UNFOLDS_AS_A_HEAD_WALKING_A_STRAND_EVERY_STEP_IS_ONE_DIVISION_WITH_REMAINDER_A_QUOTIENT_IS_THE_PRODUCTS_CHAIN_READ_UPWARD_AND_A_WRITTEN_SYMBOL_IS_THE_LOCK_HER_STORES_LACK.md).
No card was used and no state of the machine was read. The two reads of her writes are host reads of the lead's panels of
December 2 (Z5 and Z6, written on the card by the lead's line); the writes themselves are not in the tree, and each script takes
their file as its argument.

- `GUESSES.md`: U1, fixed at 18:25 UTC before any build.
- `misses.py`, `misses.out`: her writes on Z6 that differ from the reference, by panel and kind, classed by how they differ (one
  digit by one, one digit by more, several digits, another length; for code, the difference of the two numbers).
  `python3 misses.py Z6_writes.md`.
- `carry_places.py`, `carry_places.out`: every distinct sum in her writes on Z5 and Z6, the panels' and those she posed herself,
  read place by place against the place's kind (generate, propagate, kill) and the kinds of the two places below it.
  `python3 carry_places.py Z5_writes.md Z6_writes.md`.
- `sketch.out`: the reference's records for `8393 * 3`, `25179 / 3` and `12345678 * 7`, each with its census of lags
  (`python3 tools/unfold_world.py "8393 * 3"`).
- `lengths.py`, `lengths.out`: the places an unfolded product's record takes over its plain record's, by width.
- `controls.out`: the reference's controls (`python3 tools/test_unfold_world.py`, run by gate 1).

Verification, in a cloud container with no card: `bash tools/gate_nocard.sh` passed (gate 1 against the driver's stand-in, which
reads no kernel); `bash tools/lean_check.sh HolonicsResearch` built `HolonicsResearch.Mathematics.Unfolding`. The change adds
functions and a test to `crates/athena/src/world.rs`, so the PC's gate 1 is the lead's to run; no kernel and no engine source
changes, and nothing that trains calls the new functions yet.
