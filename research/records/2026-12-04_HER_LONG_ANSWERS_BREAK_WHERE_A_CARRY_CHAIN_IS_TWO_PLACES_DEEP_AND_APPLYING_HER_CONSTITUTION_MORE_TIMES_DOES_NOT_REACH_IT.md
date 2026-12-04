# Her long answers break where a carry chain is two places deep, and applying her constitution more times does not reach it

Refs #404. Status: [measured, December 4 night, the lead (PC thread); line L's plain panel read place by place, steps 70 to 84; one arm
of 10 steps beside the line, scored against a guess fixed before it ran; the arm missed and leaves]. Owners it reads: `write-next`,
`read-strand-states`, the declaration's `ticks` (`crates/engine/src/declaration.rs`). Receipts:
[`receipts/2026-12-04_depth/`](receipts/2026-12-04_depth/).

## 1. Where her answers break

She writes an answer from its leading digit down, while a carry flows up from the units, so the digit at place `k` (0 = the units)
waits on a carry chain `k` places deep that she has not yet written. Her plain panel (write-next; 64 sums, 32 products `a × b` of each
width of `a`, `b` one digit), each answer of the right length read place by place, line L's steps 70 to 84 (`depth_control.out`):

| place from the units | product-w3 | product-w5 | sum |
|---|---|---|---|
| 0, the units | 31 to 32 of 32 | 30 to 32 | 60 to 64 |
| 1, the tens (one carry deep) | 23 to 28 of 28 | 22 to 27 of 30 | 54 to 62 |
| 2 (two deep) | 11 to 20 of 28 | 6 to 12 of 30 | 31 to 36 of 38 |
| 3 | the leading digit, 21 to 23 of 23 | 6 to 12 of 30 | the leading digit |
| 4 | | 12 to 19 of 30 | |
| 5 | | the leading digit, 21 to 24 of 25 | |

The units, the tens and the leading digit (a magnitude) stand; the places that wait on a chain of two or more are guesses. Of her
wrong digits at place 2 or more, few are the place's own product with no carry (5 to 13 of 50 a step at width 5), few the carry of the
place below's own product alone, and most none of the readings tried. Step 84, whole (`writes_84.out`): `858 × 3 = 2634` (2574),
`75473 × 4 = 347392` (301892), `33799 × 5 = 164995` (168995), `435 × 3 = 1305` right.

## 2. Her constitution applied more times

- **Untrained** (`ticks.sh`; `plain_ticks_untrained.out`): her step-74 mean with its one constitution applied 6 and 8 times instead of
  4 writes the panel's sums 17 and 6 of 64 against 53, and products of width 3 at 2 and 0 of 32 against 17. Her face reads the fourth
  application's state and no other.
- **Her read settles** (`settle.sh`; `settle_t8.out`): on the 96 held sums, by the CPU reader, the step her read moves between
  applications is 13.4, 10.0, 3.3, 1.4, 0.75, 0.46 and 0.32 (a read of norm 15). It contracts toward a state about 3 from the fourth
  application's, and she writes from the fourth. The CPU reader reads another regime than her writer (the correction of earlier
  today); the contraction is a property of applying her law, the distance a reading in that regime.
- **A linear read of the digits** from her read at each application (`settle_digits.py`) named the units digit 0.34 of the time where
  she writes it 31 of 32; it does not read what her writer reads, and was dropped unused.

## 3. Arm D

Line L's step-74 state with its constitution applied 6 times, trained steps 75 to 84 on the line's own store and terrain, beside line L
at 4 applications (its own steps 75 to 77, then 78 to 84 run beside the arm); 111 to 142 s a step's training against 79 to 89 s; 35
minutes of the card (`armD.sh`, `armD.out`). The guess, fixed before any step ran (`GUESS`): recovery of the bottom places by step 80
(G-D1), then, over steps 80 to 84, product-w3 place 2 at 21 or more of 28 and product-w5 places 2 and 3 at 28 or more of 60 (G-D2).

- **G-D1 held.** One step at 6 applications brought the units and tens back: sums places 0 and 1 at 116 of 125 at step 75 and 123 of
  127 at step 80; product-w3 places 0 and 1 at 58 of 60 at step 80.
- **G-D2 missed.** Product-w3 place 2 over steps 80 to 84: 11, 12, 15, 17, 13 (mean 13.6) against the control's 17, 15, 17, 15, 20
  (16.8). Product-w5 places 2 and 3: 14, 17, 18, 17, 13 (15.8) against 18, 20, 16, 18, 20 (18.4). The store's held code at step 84:
  1.3255 against 1.3161 (`depth_armD.out`, `depth_control.out`).

## 4. What it decides

- The count of applications before she writes is not what bounds her carry at this size: trained to write from a sixth, she writes
  the same middle guesses, a little worse. The arm leaves.
- Her long answers break at a chain two places deep, from a law that reaches the units (one product) and the tens (one product and one
  carry). What she lacks there is the composition of a carry with a carry (`agent-inferred` from §1's places); the leading digit stands
  because it is a magnitude, not a chain.

## 5. What this could repeat

- **A part by command.** What differs: no part was added; the arm changed one count the declaration already holds, its premise read on
  the writes place by place, its guess fixed before any step, and it was scored and dropped at its tenth step.
- **A reader in another regime.** §2's settling and its dropped digit read came from the CPU reader; the writes and the arm's scores
  came from her own writer on the card.
