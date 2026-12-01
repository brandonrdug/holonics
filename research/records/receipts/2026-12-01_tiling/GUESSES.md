# Guesses for the tiling and gyration checks

Fixed 2026-12-01T23:13Z (read from `date -u`), before `checks.py` was written or run, and before any read of her square tables.

- **T1, a square of moves closes up to its commutator.** On 2,000 drawn spans (3 to 12 items, lags 1 to 50, middles drawn):
  - The place maps of copy-then-reverse and reverse-then-copy differ by a translation of exactly 2d in every row.
  - Their content agrees in every row, so the content square is flat.
  - On lists, rotate-by-d-then-reverse and reverse-then-rotate-by-d differ by exactly a rotation by 2d (mod the length) in every row.
  - That square closes once the 2d turn is undone, in every row.
- **T2, the carry's class.** For all 25 pairs 2 ≤ m, n ≤ 6:
  - The carry cocycle ⌊(a + b)/n⌋ mod m of the division chart is a coboundary exactly when gcd(m, n) = 1.
  - The least k ≥ 1 for which k times the carry is a coboundary is gcd(m, n).
- **T3, the twiddle is the carry's phase.** For (N₁, N₂) in (3, 4), (4, 5), (5, 7), (7, 8) and (8, 9):
  - A transform of length N₁N₂ read with the residue maps and no twiddle matches the direct transform within 1e-9.
  - So does one read with the division maps and the twiddle.
  - One read with the division maps and no twiddle misses by more than 0.1.
  - For (4, 6) and (6, 9) the residue map is not a bijection.
- **T4, the launch chart.** Work of N = mn places in m tiles of n, every lag 1 ≤ d < N:
  - In the division chart, each tile reads from two source tiles when n ∤ d, and from one when n | d.
  - In the residue chart (coprime m, n), every thread reads from the thread at one constant shift (d mod m, d mod n), for every d.
- **T5, a golden stride.** 10,000 items dealt to 80 threads:
  - Dealing by residue (k mod 80) holds every thread within 1 item of the mean at every prefix.
  - Dealing by the golden stride (thread ⌊80·{kφ}⌋) holds every thread within 5 items at every prefix.
  - A uniform random deal strays more than 15 at some prefix.
- **H, for the lead, read on her own square tables of December 1.** Of the copy-reverse squares that do not close, most differ in length (one path stops early or runs on) rather than at a symbol inside two spans of equal length.

## H read by the lead, and the guess that replaces it

The lead read H at 23:20 UTC on the squares of four arms (FWE4, FWE5, FWL and FWE6), with 9 or 10 open copy-reverse squares of 48 in
each. H **MISSED**:
- The open squares that part at the stop number 2, 3, 2 and 2.
- The open squares that part at a symbol inside two spans of equal length number 8, 6, 7 and 7.
- Of the 41 unequal symbols, 10 sit at the span's first item, 8 at its last and 23 inside.
- Most defects are substitutions, often by a neighbour in the symbol's set (M for N, Y for X, E for R). Some are doubled symbols
  (S S K for S K I).

**The misread term.** H placed the defect in the place, at the stop, where it is in the symbol carried. The move's operator on the
symbols' rows is not the identity:
- Her fovea's value map is founded at zero and learned, so it is not scalar.
- Its off-diagonal entries land on a symbol's neighbours.
- They spread over the places of a span about evenly.

The doubles are the place part, a slip of the lag by one place.

**G2**, fixed at 23:23 UTC, before the lead's arm FWM (the place-operator fovea, the symbol read whole and never mapped) is read
against FWE7 at +1,800:
- **G2a.** FWM's open copy-reverse squares that part at a substituted symbol inside equal-length spans number at most half of FWE7's.
- **G2b.** FWM's open squares that part at a doubled symbol or at the stop fall by at most one against FWE7's.
- **G2c.** Of FWM's unequal symbols inside equal-length open squares, more than a third sit at the span's first item. FWE4 to FWE6
  had a quarter.
