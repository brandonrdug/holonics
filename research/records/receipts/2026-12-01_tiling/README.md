# Receipts: tiling, gyrations and squares, December 1

The record is
[A square closes up to a gyration…](../../2026-12-01_A_SQUARE_CLOSES_UP_TO_A_GYRATION_A_CARRY_IS_THE_CURVATURE_OF_THE_SQUARE_TWO_TILE_AXES_MAKE_AND_ONLY_COPRIME_TILES_ARE_FLAT.md).

- `GUESSES.md`: fixed at 23:13 UTC, before `checks.py` was written.
- `checks.py`: T1 to T5, synthetic only, run with `python3 -I checks.py` (numpy).
- `checks.out`: its output, in 0.5 s wall time on one host thread of a cloud container, with no card.

## Scores

T1 to T5 hit. T1 and T4 realize identities, and their hits are the law's arithmetic. T2, T3 and T5 are readings.

- **T1, the moves' square.**
  - Place maps differ by 2d: 2,000 of 2,000 rows.
  - Content flat: 2,000 of 2,000.
  - Rotate-reverse square off by 2d: 558 of 558 rows with distinct items and 2d ≢ 0.
  - Closed once de-gyrated: 558 of 558.
- **T2, the carry's class.**
  - A coboundary exactly when coprime: 25 of 25 pairs.
  - The least multiple that is a coboundary equals the gcd: 25 of 25.
- **T3, the twiddle.**
  - Residues without twiddle: at most 6.2e-13 off.
  - Division with twiddle: at most 6.0e-13 off.
  - Division without twiddle: 6.6 to 29.9 off.
  - The residue map is not a bijection on (4, 6) or (6, 9).
- **T4, the launch chart.**
  - Division chart: two source tiles at every lag with n ∤ d, and one at every lag with n | d.
  - Residue chart: one constant shift at every lag on the three coprime tilings.
- **T5, dealing 10,000 items to 80 threads.** The most any thread strays from the mean at any prefix:
  - by residue, 0.99;
  - by the golden stride, 2.48;
  - at random, 39.2.

Guess H **missed**. The lead read it at 23:20 UTC on four arms. The open copy-reverse squares part at the stop 2, 3, 2 and 2 times,
and at a symbol inside equal-length spans 8, 6, 7 and 7 times; the defects are mostly substitutions by a neighbour, with some doubles.
The misread term was where the content defect lives: in the symbol carried, not in the place (record §2). G2 replaces it, fixed at
23:23 UTC, and is scored when the lead reads FWM against FWE7.

G2 **missed** on all three counts, on the lead's read of December 2 shortly before 00:07 UTC (FWM against FWE7 at +1,800):
substitutions 9 against 3, slips and stops 0 against 2, and 3 of 9 unequal symbols at the first item. The arm reaches no free write's
first item (record §11). G3 replaces it, fixed at 00:10 UTC before any build, and is scored at the lead's read.
