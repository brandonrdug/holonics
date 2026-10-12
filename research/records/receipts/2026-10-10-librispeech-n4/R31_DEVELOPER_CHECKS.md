# R3.1 developer checks (the LibriSpeech record §17, R3.1)

Source: f9e912977cdbc92150621ac0b6a0c6067c471278 (the unit-affine source df79fa07 plus the resident-ingest refusal),
with the call-site fixes committed beside this receipt. These are developer checks in the worktree's own target, not
the validator's native acceptance.

Declared budget: one Cargo job (`CARGO_BUILD_JOBS=1`), a systemd user scope with `MemoryMax` 7516192768 bytes
(7 GiB), and an outer `timeout` per stage. The gate's deadline is 98 s, from the validator's measured one-job R3 gate
of 97575 ms. The targeted tests had no prior measurement, so they were planned at one to three minutes, with a 180 s
deadline.

| Attempt | Stage | Exit | Wall (ns) | Peak child RSS (KiB) | Cause |
|---|---|---|---|---|---|
| 1 | gate | 1 | 48093095720 | 2419692 | a notebook example (`hnn_transport_loop.rs`) called `residual_code` and `read_residual` with their old argument lists; check and lints failed, doctests passed |
| 2 | gate | 1 | 40137633366 | 1885028 | one remaining `driven_patches` call in the transport tests |
| 3 | gate | 0 | 44723020846 | 1970428 | check, guard lints and doctests all ok |
| 3 | targeted tests | 0 | 94347055658 | 2599752 | 101 passed, 0 failed (filters: transport, duplex, hnn::tests::{moment, encoding, keys, receiving}) |

Each attempt changed its source; none was an unchanged retry, and no deadline was raised. The ratio of measured to
projected wall time for attempt 3's gate is 44723020846 / 97575000000, below one.

The tests that passed include:
- acceptance A, `a_unit_affine_passage_steps_the_field_by_the_retained_phase`. Its seed is the first in its declared
  range `[2026101140, 2026101172)` whose read set locates one gauge class with a multiplier other than one. That is a
  development fixture selection, never identification.
- acceptance B, `the_unit_affine_witness_escapes_the_two_successor_obstruction`;
- `the_translation_family_is_the_unit_affine_subfamily`;
- the existing located-route and moment-chart tests, unchanged.

Not run: the full test suite, the GPU suite and Lean. The card, crib, letter register, duplex and resident address
refuse a unit-affine passage; their extension is owed (#76, #62).
