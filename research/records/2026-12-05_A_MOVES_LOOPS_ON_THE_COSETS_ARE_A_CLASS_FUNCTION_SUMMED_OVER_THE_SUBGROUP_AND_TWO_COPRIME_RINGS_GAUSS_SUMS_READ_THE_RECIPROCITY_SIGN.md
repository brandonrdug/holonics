# A move's loops on the cosets are a class function summed over the subgroup, and two coprime rings' Gauss sums read the reciprocity sign

[proved-standard, every statement in Lean; a thread of December 5, landmarks 6 and 1 of the plan for the five statements] Status:
the geometric half of step 6a (`HolonicsResearch/Geometry/GroupFold`), the finite statement on Gauss's sign that the landmark-1
record names as next (`HolonicsResearch/Geometry/RingProduct`), and three statements the Fable thread's read of the first two
pull requests asked for (§3); gate 4 passed; no `sorry`, no axiom.

## 1. The fold past the ring

A finite group `G` acts on the cosets of a subgroup `H`; the move `g` has a loop at `x·H` when `x⁻¹·g·x ∈ H` (`mem_loops_iff`).

| Statement | Lean |
|---|---|
| For every function `f` constant on conjugacy classes, `Σ_g #{x : x⁻¹·g·x ∈ H}·f(g) = |G|·Σ_(h ∈ H) f(h)`: the loops of every move, weighted by a class function, are the class function summed over the subgroup (Frobenius' reciprocity for the action on the cosets). | `loops_against_class` |
| In a commutative group a move has a loop at every point when it lies in `H` and at none otherwise: the ring's fold. | `loops_of_comm` |

This is the loop side of the trace formula of a finite group, grouped by classes, with the ring's `loops_eq_modes` and
`sum_modes_of_subgroup` (`Geometry/RingFold`) as its commutative case. The mode side, the same sum over irreducible characters with
their multiplicities, needs that the irreducible characters span the class functions. Mathlib holds their orthonormality
(`FDRep.char_orthonormal`) and not their completeness, so step 6a as the plan wrote it waits on that theorem; it is the first
missing piece of the landmark, before Hasse and Davenport.

## 2. Two coprime rings read the reciprocity sign

On a ring of `N` sites with the standard character `e_N(j) = exp(2πi·j/N)`, the quadratic Gauss sum is `G_N = Σ_x e_N(x²)`.

| Statement | Lean |
|---|---|
| For coprime `m` and `n`, the sites `n·y + m·z` of the product ring are distinct, and `G_(mn) = (Σ_y e_m(n·y²))·(Σ_z e_n(m·z²))`: the cross term `2·m·n·y·z` of a square is a whole turn. | `crt_injective`, `gauss_coprime` |
| On a prime ring with a primitive character, `Σ_k ψ(s·k²) = (s | p)·Σ_k ψ(k²)` for `s ≠ 0`. | `quad_sum_mul` |
| For two odd primes, `G_(pq) = (q | p)·(p | q)·G_p·G_q = (−1)^((p−1)/2·(q−1)/2)·G_p·G_q`. | `gauss_two_primes`, `gauss_two_primes_sign` |

The reciprocity sign is what the Gauss sums of two rings and of their product read against each other. Each `G_p` is a square
root of `(−1 | p)·p` (`Geometry/RingGroup.gauss_chirp_sq`); which root is the one statement the ring cannot decide
(`gauss_galois`), and it is a statement at the real place. Given Gauss's choice (`√p` for `p ≡ 1`, `i·√p` for `p ≡ 3 mod 4`), the
last row is quadratic reciprocity; given reciprocity, the last row fixes the sign of `G_(pq)` from those of `G_p` and `G_q`. So the
product over places of landmark 4 and the real-place sign of landmark 1 are one statement, now with its finite half in Lean.

## 3. What the read of landmarks 1, 3 and 5 turned

The Fable thread read the pull requests of landmarks 1 (#1486) and 3, 4, 5 (#1488) and compiled them. Landmark 4 stood with no
change (its own check against brute-force solvability of `a·x² + b·y² = z²` agreed). Three statements were asked, and stand:

| Read | Statement | Lean |
|---|---|---|
| Landmark 1 said the even and the odd half "need different moves". A dilation is a word in Fourier and the half shears. | The word `Q_(u⁻¹)·F·Q_u·F·Q_(u⁻¹)·F` has the table `T_(u⁻¹)·S·T_u·S·T_(u⁻¹)·S = diag(u, u⁻¹)`, so it is the dilation by `u` times a nonzero scalar; Fourier and the half shears hold the odd half whole as well. Both halves need the same moves; they differ under the triangular moves alone (the half shears and the dilations), where the odd half stays whole and the even half does not. | `RingHalves.table_word_boost`, `carries_dilWord`, `dilate_is_word`, `odd_irreducible_of_fourier` |
| Landmark 1 said the full shear's cube is a scalar where `3` divides `n`. | It is a scalar only where `n` divides `3`: `[[−4, −3], [3, 2]]` is `−1` plus `±3` in every place. | the docstring of `RingGroup.table_full_shear_cube` |
| Landmark 3 called the composition conjecture "the limit price equals the price". Past two inputs the two differ. | Parity of three inputs has price four (Khrapchenko's `9 ≤ 2^depth` forbids three, two turns give four) and limit price `2·log₂ 3 ≈ 3.17`. Parity's limit price is `2·log₂ n` at every `n`: halving gives parity of `N ≤ 2^m` inputs a formula of depth `2·m`, so the tower of height `k` costs at most `2·⌈k·log₂ n⌉`, and the rounding is lost per level. | `FormulaPrice.parity_three`, `parity_fin_depth`, `parity_depthPrice_le`, `limitPrice_parity` |
| Landmark 5's `loopSum` takes the plaquettes as independent in its definition, so the step from links was not proved. | On an `a × b` rectangle of links, `Σ` over every link value of `∏ g_(i,k)(F_(i,k))` is `n^(a(b+1)+b)·∏ Σ_y g_(i,k)(y)`, with `F` each plaquette's curvature read counterclockwise. So the loop of charge `j` around any region `S` reads `n^(a(b+1)+b)·λ_j^|S|·λ_0^(ab−|S|)`, and the curvatures of all plaquettes sum to the boundary links (Stokes). The power is the links less the plaquettes, which is the corners less one: the gauge. | `RingGauge.chain_sum`, `rect_sum`, `lattice_wilson`, `stokes_rect` |

What the parity statements change in landmark 3. The limit price is the smooth quantity and the depth is its rounding up. The
conjecture of Karchmer, Raz and Wigderson, stated on the tower, becomes `depthPrice f − c ≤ limitPrice f ≤ depthPrice f` for a
bounded loss `c`; parity of three forces `c ≥ 4 − 2·log₂ 3 ≈ 0.83`. Parity sits on the signed adversary bound in the limit at
every `n`: `ADV±(parity) = n`, the unweighted adversary on the pairs one flip apart giving at least `n` and `ADV±² ≤` formula size
`= n²` giving at most `n` (Høyer, Lee and Špalek, arXiv quant-ph/0611054, read December 5; not in Lean). So parity's limit price
is `2·log₂ ADV±` at every `n`, and the front of the landmark is a function whose limit price reads above `2·log₂ ADV±`; the
candidates stay Andreev's function and parity composed with a random function.

What the rectangle statement changes in landmark 5. Two dimensions is now a lattice statement on a rectangle: the area law with
the base computed, from the links. The step toward the gap (5b) reads `λ_j` as one transfer step on a mode; the strict gap for a
weight positive at two sites the charge tells apart stands (`norm_modeWeight_lt`).

## Owners

- Lean: `lean/HolonicsResearch/Geometry/GroupFold.lean`, `lean/HolonicsResearch/Geometry/RingProduct.lean`; §3 in
  `Geometry/RingHalves.lean`, `Geometry/RingGroup.lean`, `Computation/FormulaPrice.lean`, `Gauge/RingGauge.lean`.
- Atlas: `trace.group-loops-against-a-class-function`, `motion.gauss-sum-of-a-product-ring-is-the-product`; §3 in
  `motion.sign-splits-a-prime-ring-in-two-whole-halves`, `key.depth-of-a-tower-has-a-limit-price`,
  `ym.ring-gauge-loop-is-a-modes-multiple-to-the-area`.
- Records corrected in place by §3: `2026-12-05_A_RINGS_MOVES_ARE_ITS_TABLES_THE_CUBE_OF_THE_TURN_AND_HALF_SHEAR_IS_A_GAUSS_SUM_THE_SIGN_SPLITS_ITS_STATES_IN_TWO_AND_AN_EVEN_RING_NEEDS_ONE_TWICE_AS_LONG.md` (§3 finding 1, §6 item 2); the landmark-3 and landmark-5 records
  (`2026-12-05_A_FORMULA_PAYS_THE_SQUARE_OF_ITS_CUT_CONTACTS_DEPTH_ADDS_UNDER_COMPOSITION_AND_THE_TOWERS_PRICE_PER_LEVEL_HAS_A_LIMIT_PARITY_MEETS_AT_TWICE_ITS_LOGARITHM.md`, `2026-12-05_A_RINGS_GAUGE_THEORY_IN_TWO_DIMENSIONS_READS_EACH_LOOP_AS_A_MODES_MULTIPLE_RAISED_TO_ITS_AREA.md`) are read with §3.
- Plan: landmarks 6 and 1 of the plan for the five statements (December 5).
