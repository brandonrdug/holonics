# A calibrated walk over formula trees finds recursive majority at twenty-five leaves and depth six every time, and never below

[measured, a thread of December 5, landmark 3 of the plan for the five statements] Status: step 3e, the first number, by the
search the Fable thread steered to: truth tables as 512-bit words and a walk over trees. Receipts: `fsearch.c` (leaves),
`fdepth.c` (depth), `rate.sh`, and `search_output.txt` with every run. **This is evidence, not a bound**: a walk that does not
find a formula proves nothing about formulas it did not reach. What it adds is a calibration, so the null has a size.

## 1. The question

`MAJ₃² = MAJ₃(MAJ₃(x₁, x₂, x₃), MAJ₃(x₄, x₅, x₆), MAJ₃(x₇, x₈, x₉))`. The composed formula has `5 · 5 = 25` leaves and depth
`3 + 3 = 6`. The adversary bound gives `L ≥ 4² = 16` and depth at least 4. Ueno states the range `4^h ≤ L(RecMAJ₃^h) ≤ 5^h`
("Formula decomposition into ternary majorities", RIMS Kôkyûroku 1799, 2012, read at source December 5), and [the record of the
second derivative and the signed bound](2026-12-05_TWO_RANK_TWO_CURVES_MEET_THEIR_SECOND_DERIVATIVE_TO_TEN_PLACES_WITH_THE_WHOLE_HEIGHT_TABLE_AT_THE_REAL_PLACE_AND_RECURSIVE_MAJORITY_IS_THE_FIRST_TOWER_TO_CHASE_PAST_THE_SIGNED_BOUND.md) (§2)
framed this as the first number of the chase. One formula with 24 leaves would move the
upper end of recursive majority's limit leaf price below `log₂ 5`, since `L(MAJ₃^(2h)) ≤ L(MAJ₃²)^h`. One formula of depth 5 would
move its limit depth price below 3.

## 2. The walk

A formula with `L` leaves is a binary tree of `∧`, `∨` gates over literals (`x_i`, and `¬x_i` in the De Morgan basis). Every node
holds its truth table on the 512 inputs as eight 64-bit words, and a move recomputes only the path to the root. The score is the
Hamming distance of the root's table to `MAJ₃²`. The moves are: relabel a leaf, flip a gate, and cut a subtree and graft it
above another node, which keeps `L` fixed. Each restart is simulated annealing for 2·10⁶ steps (the temperature falls from 2 to
0.004), from a random tree or from the composed formula with leaves removed down to `L`. A formula with fewer than `L` leaves pads
to exactly `L` (`x → x ∧ x`), so a search at 24 covers every size up to 24. For depth, the tree is the complete binary tree of
depth `D` with `2^D` leaves, and only relabelling and flips are used; a shallower formula pads to it.

## 3. The numbers

| Search | Result |
|---|---|
| `MAJ₃` on three inputs, 5 leaves / 4 leaves | found at once / none (best distance 1 of 8) |
| `MAJ₃²`, 25 leaves, monotone and De Morgan, 20 runs of 2 s each | found in 20 of 20, in both bases |
| `MAJ₃²`, 24 leaves, four runs of 600 s (monotone and De Morgan, random and composed starts) | none in 7,038 restarts and 1.4·10¹⁰ steps; best distance **16 of 512** in all four |
| 25-leaf solutions tested for a removable leaf (each leaf deleted, each gate set to its absorbing constant) | 0 of 9,265 (2,351 De Morgan, 6,914 monotone); the same test finds a removable leaf in 20 of 20 solutions at 26 |
| depth 6, monotone and De Morgan | found at once |
| depth 5, two runs of 600 s | none in 4,106 restarts and 1.2·10¹⁰ steps; best distance **15 of 512** in both |

The best 24-leaf miss has a reading. Cut one of the two copies of `A = MAJ₃(x₁, x₂, x₃)` in the composed formula
`(A ∧ B) ∨ (C ∧ (A ∨ B))` to its best four-leaf approximation, `(x₁ ∧ x₂) ∨ x₃`. That approximation is wrong on one of A's eight
patterns, and the error shows when `B = 1` and `C = 0`: 4 · 4 = 16 inputs. So the walk's closest 24-leaf formulas are the
composed formula minus one leaf, and nothing it reached does better.

The padding test is the sharper of the two nulls. If a 24-leaf formula existed, its paddings would be 25-leaf formulas (a leaf
`x` becomes `x ∧ x`, `x ∨ x`, or `x` joined with a literal the context makes redundant). The walk reaches 25-leaf formulas
thousands of times from random starts, and in more than one shape: block formulas split by associativity, and different
majority formulas for different copies of the same block. None of the 9,265 has a removable leaf.

## 4. What it says

- **At height two, recursive majority pays the composed price as far as a calibrated walk reaches: 25 leaves and depth 6.** The
  upper ends of the limit prices, `log₂ 5` in leaves and 3 in depth, are not moved at height two by any formula the walk can
  find. That is what the composition conjecture of Karchmer, Raz and Wigderson predicts for this pair. It contrasts with parity of
  three, whose depth is already strictly subadditive (the record of the fold past the ring).
- **The lower end is not touched.** The chase in the record of the signed bound asks whether the tower pays more than the
  adversary's two per level. A search finds formulas; it cannot raise a lower bound. The number that would move the lower end is
  a proof that `L(MAJ₃²) > 16`, and the walk's evidence says the truth is 25.
- **The next step for the lower end** is the Karchmer–Wigderson game of `MAJ₃²` as an exact computation. Monotone, it is a
  `27 × 27` relation: minterms (two variables in each of two blocks) against maxterms, each answer a common variable. Its
  protocol depth and its rectangle partition number are finite computations at this size, and a monotone depth of 6 would be a
  proof. No integer-program or SAT solver is in this environment, so the solver has to be written. The De Morgan game is
  `256 × 256`.

## 5. The lower end, read at source (added the same day)

The Fable thread's read of this record set the rectangle bound of Karchmer, Kushilevitz and Nisan on the monotone `27 × 27`
table. Rows are the minterms, columns the zero sets of the maximal zeros, and a cell's colours are the variables the two share.
Its weights, in units of `1/216`, depend on the shared set: one variable `16`; two in one block `−4`; two across blocks `−3`;
three `−6`; four `0`. The total is `3564`, and every one-colour rectangle sums to at most `216`, so `L_m(MAJ₃²) ≥ 16.5`, that is
`≥ 17`. At height one the same program gives `4.5` (weights `1` off the diagonal and `−1/2` on it). Checked independently here:
receipt `rectangle_weights.py` with its output.

That number is superseded by a known one. **Ueno, arXiv 0902.2146 (STACS 2009), read at source**, adds clique constraints to the
rectangle program and proves three things. The monotone formula size of `MAJ₃²` is at least `20`. The unbalanced tower has
`L(URecMAJ₃^h) = L_m(URecMAJ₃^h) = 4h + 1`. And `4^h + (13/36)·(8/3)^h ≤ L_m(BRecMAJ₃^h)` for every `h`, so the `4^h` lower bound is
not optimal in the monotone case. **Ueno, MFCS 2010**, introduced the quasi-additive bound and proved `QA(T) = CP(T) = L(f)`: one
more family of constraints makes the program exact. That statement is read at source through Ueno's note arXiv 1012.5130, which
also shows the program is the dual of the relaxed integer program for the protocol partition number, with no gap. The MFCS paper
itself is not read here. The exact program ranges over every rectangle of the table and every split of it, `2^27 · 2^27`
rectangles at height two, so it is not computable at this size as stated. Ueno, "Candidate Boolean functions towards super-quadratic
formula size" (IEICE Trans. E98-D(3), 2015; abstract read) discusses why majority's formula size is harder to settle than
parity's, through the structure of an optimal protocol partition.

So at height two: **monotone `20 ≤ L_m ≤ 25`**, De Morgan `16 ≤ L ≤ 25`. The walk of §3 finds nothing at 24 in either basis.
Correction to §4: "no lower bound above 16 is proved" holds for De Morgan formulas only; the monotone floor is Ueno's 20.
