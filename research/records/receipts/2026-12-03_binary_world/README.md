# The binary world: its reference, its terrain word and its entry into the line

The lead, December 3, on the Opus lead's orders of 18:50 and 18:57 UTC (the binary diet for the next arm). The paths below that start
with `.local/` are under the worktree and are not tracked.

## What was built

- **The reference** (`tools/unfold_world.py`, controls in `tools/test_unfold_world.py`):
  - `worked_chain` writes the multiplier and the carry as numerals of the radix. A one-place multiplier writes the same text as
    before; the control pins `7583 * 5`.
  - `worked_sum_chain` works a sum (`u + v = s`, `s + c = t`) and a difference (`v + c = w`, `u - w = t`, or with a place borrowed
    `u' - w = t`) in the product's form.
  - `binary_draw`, `binary_record` and `binary_panel` cover radix two: a product with an operand of one to eight places and a
    multiplier of two or three, and sums and differences of operands of one to eight places. A held expression is never drawn into a
    section.
- **The world** (`crates/athena/src/world.rs`):
  - `chain_product`: a product's worked chain with a multiplier of any number of places. `rules_product` now calls it and writes the
    same text.
  - `sum_chain`.
  - `binary_draw` and `binary_record`: the reference's draws, draw for draw (pinned in the world's test).
  - `binary_at`: one key in four, by the world's mixer.
- **The terrain word** `binary` (`PassTerrain::binary`, only beside `cross`; `set-terrain-count … binary`). A sum's, a difference's or
  a product's record at a key `binary_at` picks is the binary world's record of that kind.
  - The first pick read the key's own bits. In a terrain whose kinds cycle, it met one kind alone: every binary record was a
    difference.
  - The store test now reads both terrains' regions record for record. They differ only at the picked keys, and every arithmetic kind
    meets binary records there.

A specimen:

    1011 * 101 =
    1011 * 101 + 0
    1 * 101 = 101
    101 + 0 = 101
    1 101 * 101 + 10
    1 * 101 = 101
    101 + 10 = 111
    11 10 * 101 + 11
    0 * 101 = 0
    0 + 11 = 11
    111 1 * 101 + 1
    1 * 101 = 101
    101 + 1 = 110
    110111

The held panel (`python3 tools/unfold_world.py --binary-panel OUT`) writes 143 rows: eight a kind at every width from six places, and
fewer below, where few expressions are held.

## Gates and the entry into the line

- **Gate 1.**
  - On 644d7c08f (the reference alone): `GATE1_EXIT 0`, 43 of 43, at 18:58 UTC.
  - On ea94f642e: the width census counted 44 literal shifts in athena against a ceiling of 42. The world's test had drawn its widths by
    shifts.
  - On d285605cf, with that repaired: `GATE1_EXIT 0`, 43 of 43, at 19:33:56 UTC. The engine's host tests: 241 passed, 14 ignored.
- **The entry (rule 2).**
  - Build e5wk (ea94f642e; the repair after it touches a test alone).
  - It trained 30 sections of F2's step 4 from F2's step-3 end state with the word off, on the line's store, keys, codec and held
    passage, under the card's lock, from 19:29 UTC.
  - Its section lines, timings aside, equal F2's own step-4 log: `E5WK_REPRO EQUAL 30 sections of F2's step 4 on e5wk with the word
    off`.
- **Gate 3 was not run.** The word changes no law of the HNN or its kernels, only the records a section writes, and the reproduction
  above is the line's own check that the build with the word off is the line's machine (`agent-inferred`).

## Where a free binary chain first parts from the page

`binary_breaks.py FORMS` (the Opus lead's ask of December 3, 23:24 UTC) names the first place a write on the binary panel differs from
its reference by the field of the chain's line: a state line's settled digits, operands (an operand's last place apart, since it is the
digit the state's records take), multiplier and carry; each record's operands and answer; the answer line; a one-place product's plain
answer. On R1's control at step 3 the commonest first departures are the opening state's restated second operand of a sum (22 of 64),
form (15 of 64 sums) and the second record's first operand, its copy of the state's last digit (9 of 37 products and 9 of 42
differences).
