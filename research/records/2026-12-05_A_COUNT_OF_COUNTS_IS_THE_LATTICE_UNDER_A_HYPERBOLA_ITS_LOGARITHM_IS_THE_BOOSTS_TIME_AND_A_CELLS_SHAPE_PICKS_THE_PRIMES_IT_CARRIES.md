# A count of counts is the lattice under a hyperbola, its logarithm is the boost's time, and a cell's shape picks the primes it carries

[derived, proved and measured; a thread of December 5, after the record on where twenty-four comes from] Status: counts and
counts of counts read as lattice points on and under conics; the logarithm read as the area a boost slides along a
hyperbola; lattice cells that are not squares (hexagonal, and the asymmetric cells of discriminant `−23` with their mirror
pair) read as the carriers that decide which primes split; and the error of every such count read in the shells `bˣ` of the
radices `2, 3, 5, 7`, where it leans exactly when the conic's boundary resonates with the lattice. Lean:
`HolonicsResearch/Geometry/ConicsInLattices`. Receipt: `conics_in_lattices.py` with its output, written from scratch.

Neighbours: the record of November 20 on a lattice, an aperture and a dilation (Ehrhart counts, the hexagon as
`(k + 1)³ − k³`), the record of December 1 on squares that close up to a gyration (a tiling's carry), `Geometry/Crystallographic`
(the turn orders), `EllipticCurve/LatticeCount` (the cell `2x² + y²` of discriminant `−8`) and `HNN/NestedEvidence` (a joint
counted twice).

## 1. A count is the lattice on a hyperbola; a count of counts is the lattice under it

The divisors of `n` are the lattice points `(d, e)` on the hyperbola `d·e = n`. Summing them over `n ≤ N` counts the lattice
points under the hyperbola `d·e ≤ N`, and reading the same set by columns gives `Σ_{d ≤ N} ⌊N/d⌋`
(`counts_of_counts_under_the_hyperbola`). So a count of counts is an area of lattice: a frequency of frequencies is the
number of cells a conic encloses.

The region under the hyperbola is the union of two strips, `d ≤ s` and `e ≤ s` with `s = ⌊√N⌋`, and they meet in the `s × s`
square. Both strips count that square, so `Σ_{d ≤ N} ⌊N/d⌋ + s² = 2·Σ_{d ≤ s} ⌊N/d⌋` (`hyperbola_joint`, Dirichlet's
method). It is the joint of `HNN/NestedEvidence` in its plainest form: two readings that share a piece count it twice, and
the correction is the piece itself.

## 2. The logarithm is the area a boost slides

The area under `uv = 1` from `1` to `x` is `log x` (`area_under_the_hyperbola`). The boost `(u, v) ↦ (λu, v/λ)` has
determinant one, keeps the hyperbola and slides every arc of area along it unchanged (`boost_keeps_area`,
`boost_slides_the_area`). So a logarithm is a hyperbolic angle, a rapidity: the number of boost steps, a clock, not a length.
That is why the count of counts grows as `N log N` and why primes thin as `1/log x`: both are areas under the same hyperbola.

On the lattice the boost is integral. `(x, y) ↦ (3x + 4y, 2x + 3y)` keeps `x² − 2y²`, with determinant one and trace six
(`pell_boost`, `pell_boost_is_a_boost`), so no power of it returns. Its orbit through `(1, 0)` is every solution of
`x² − 2y² = 1`, and the receipt reads the clock: `log x / log(3 + 2√2) = k − 0.393` at step `k` (20 solutions below `10¹⁵`).
A hyperbola's lattice points are counted by time, an ellipse's by area.

## 3. The swings a lattice allows, and the twelve they share

An integer move of determinant one is a turn, a shear or a boost by its trace (`Geometry/Crystallographic`, recovered, not
rebuilt): trace `0, ±1` turns of order `4, 6, 3`; trace `±2` a shear that returns only at rest; `|trace| > 2` a boost that
never returns. Every integer move that closes does so by the twelfth step (`closing_swing_closes_by_twelve`), with
`12 = lcm(4, 6)`: the square cell's quarter turn and the hexagonal cell's sixth turn. Every other cell, the asymmetric ones
included, keeps only `±1`.

## 4. A cell's shape picks the primes its conic carries

A cell is a binary quadratic form, its discriminant the cell's shape. The conic of the cell meets the lattice at a prime when
the prime splits in that shape.

| Cell | Shape | Carries the prime `p` when | Points on the conic at such `p` |
|---|---|---|---|
| `x² + y²` | square, discriminant `−4` | `p ≡ 1 (mod 4)` (`square_cell_splits`); never `p ≡ 3` (`square_cell_carries_no_inert_prime`) | 8 |
| `x² + xy + y²` | hexagonal, `−3` | `p ≡ 1 (mod 3)`; never `p ≡ 2` (`hexagonal_cell_carries_no_inert_prime`) | 12 |
| `x² + xy + 6y²` | symmetric, `−23` | `x³ − x − 1` splits completely mod `p` | |
| `2x² ± xy + 3y²` | chiral pair, `−23` | `(−23/p) = 1` and the cubic has no root | |

The three cells of discriminant `−23` share it (`cells_share_discriminant`). The mirror `(x, y) ↦ (x, −y)`, of determinant
`−1`, carries one chiral cell to the other (`mirror_swaps_hand`, `mirror_reverses_orientation`); the symmetric cell carries
`1` and the chiral cells never do (`chiral_cell_misses_one`), so they are different crystals
(`symmetric_and_chiral_are_different_crystals`). That the two hands are not one cell under turns of determinant one (the class
group of order three) is from training.

Measured (receipt, primes below `2²¹`, cross-checked against direct representation counts below `30000`, no mismatch):

- in every shell `[2ˣ, 2ˣ⁺¹)` the square cell carries half the primes and the hexagonal cell half;
- discriminant `−23`: inert `0.5000`, symmetric `0.1666`, chiral pair `0.3334` over all shells, against `1/2, 1/6, 1/3`;
- **no radix sees the two kinds of cell apart**: for every modulus `m` from `2` to `360`, every residue class holding at
  least `20` split primes holds primes of both kinds.

So the chiral cells take twice the symmetric cell's share, and these colors are not colors of any radix. The square and
hexagonal colors are residues (mod `4`, mod `3`). The colors of the cells of discriminant `−23` are the three ways the cubic
`x³ − x − 1` breaks at `p` (three roots, one root, none): a wheel that no clock of residues carries.

## 5. Where the error leans: the boundary resonates with the lattice

The count inside each conic is its area plus an error. Measured over the shells `bˣ` (points on the conic weighted one half),
the error over `N^(1/4)` stays small: at most `3.4` for the hyperbola in every shell to `2²⁶`, and over every `N` (points
counted whole) it is at most `4.6` (hyperbola, `N ≤ 2¹⁶`), `5.4` (square) and `7.1` (hexagon, `N ≤ 2¹⁴`). The exponent `1/4` is the lattice's form of the Riemann hypothesis's `1/2` (Hardy's
conjecture; from training).

**The lean.** Hardy's series for the circle and Voronoi's for the hyperbola (from training) write the error as a sum of waves,
one for each vector of the dual cell, with phase `2π√(nN)` (ellipses, offset `−3π/4`) or `4π√(nN)` (hyperbola, offset
`−π/4`). At `N = b·m²` the waves whose dual vectors land on whole turns all point one way, and the rest average out over `m`.
Such waves exist exactly when `b` splits or ramifies in the cell. The ellipses lean negative, the hyperbola positive.

Measured on `500` values of `m` per pair (half-weight boundary points), against a control of `500` random `N` of the same
size:

| Cell | `b = 1` | `2` | `3` | `5` | `7` | `11` | `13` |
|---|---|---|---|---|---|---|---|
| square, measured | −2.97 | −1.71 | 0.00 | −1.50 | 0.00 | 0.00 | −0.70 |
| square, resonant sum | −2.99 | −1.78 | 0 | −1.65 | 0 | 0 | −0.86 |
| hexagonal, measured | −1.53 | 0.01 | −3.91 | 0.02 | −0.52 | −0.01 | −0.29 |
| hexagonal, resonant sum | −1.70 | 0 | −3.87 | 0 | −0.75 | 0 | −0.49 |
| hyperbola, measured | 1.68 | 1.37 | 1.06 | 0.69 | 0.49 | 0.28 | 0.25 |
| hyperbola, resonant sum | 1.84 | 1.64 | 1.38 | 1.02 | 0.82 | 0.60 | 0.53 |

Standard errors are `0.04` to `0.09`; every control mean lies within `0.11` of zero. Where no wave resonates the measured lean
is zero within `0.02`. The resonant sums are truncated at `n ≤ N` and averaged over the same `m`; the ellipses match them
within `0.23`, the hyperbola within `0.34`, the measured lean always the smaller.

Read in the shells: the square cell's error leans at every shell of radix `2`, `5` and `13`, and only at the even shells of
radix `3`, `7` and `11`. The hexagonal cell's leans at every shell of radix `3`, `7` and `13`, and only at the even shells of
`2`, `5` and `11`. The hyperbola, where every prime splits, leans at every shell of every radix. The shell table itself holds
one value per shell, a single draw with a spread near `2`: there the square cell's error is negative at all `24` even shells
of the four radices and the hyperbola's positive at `54` of `58` shells, and the odd shells are read by the averages above,
not by the table. Each prime radix is an axis of its own with its own colors, and which shells lean is the prime's color in
the cell.

## 6. What it gives

- **Numbers beyond one.** A count is a set of lattice points on a conic, a count of counts the lattice under it. The
  logarithm in every such count is a boost's time, the area slid along a hyperbola.
- **Cells, not cubes.** A lattice's cell is a quadratic form. Up to scale, the square and hexagonal cells are the only ones
  with turns beyond a half turn, and `12` is the order their turns share. Asymmetric cells come as single cells or mirror pairs, and
  their primes fall in shares (`1/6` and `1/3` at `−23`) that no radix separates.
- **The Hodge chase.** The fields of its two embedded targets (`ℚ(√−3)` for `(3, 18)`, `ℚ(√−7)` for `(4, 20)`, the record of
  the twist path) are the fields of the hexagonal cell and of the cell `x² + xy + 2y²`, both single cells (class number one).
  A complex chord picks a cell.

## Limits

- The lean of section 5 is derived from Hardy's and Voronoi's series (from training) and measured; the truncation at
  `n ≤ N` is a heuristic choice and leaves the hyperbola's lean `0.16` to `0.34` above the measurement. Prior work on the
  mean of these errors at squares exists in the literature and was not read.
- "No modulus separates the cells of `−23`" is measured for `m ≤ 360`; the theorem (the Hilbert class field of `ℚ(√−23)` is
  not abelian over `ℚ`) is from training.
- The existence half of the hexagonal cell (`p ≡ 1 (mod 3)` carried) is measured below `30000`, not proved here.
