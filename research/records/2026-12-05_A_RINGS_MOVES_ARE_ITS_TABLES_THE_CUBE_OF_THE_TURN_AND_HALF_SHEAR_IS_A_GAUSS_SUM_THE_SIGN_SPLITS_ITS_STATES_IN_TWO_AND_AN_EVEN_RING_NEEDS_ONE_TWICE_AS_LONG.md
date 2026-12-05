# A ring's moves are its tables, the cube of the turn and half shear is a Gauss sum, the sign splits its states in two, and an even ring needs one twice as long

[proved-standard, every statement in Lean; a thread of December 5, landmark 1 of the plan for the five statements] Status: the
group of a ring's moves, complete with its sign, in two Lean modules (`HolonicsResearch/Geometry/RingGroup`,
`HolonicsResearch/Geometry/RingHalves`); gate 4 passed; no `sorry`, no axiom. What stays open is one statement, Gauss's choice
of square root, and §4 says why it is a statement at the real place and which route reaches it.

## 1. What was asked and what stands

The plan for the five statements (the chase, December 5) puts one group under four of them: a ring's moves with their sign,
Weil's representation. The tree held its generators: Fourier exchanging the shift and the clock (`Geometry/ShiftClock`,
October), the chirp and the dilation acting on the pair (`Geometry/RingMoves`), Fourier twice as turning around
(`Geometry/RingFold`). It did not hold them as one group: that the words span every operator, that a move is fixed by its table,
the relations, the scalar the relations leave, the two halves the sign makes, or the place two. Landmark 1 asked for those five
steps, 1a to 1e. All five stand.

On a ring of `n` sites with an additive character `ψ`, an odd ring has a half of the unit step, an `h` with `2·h = 1`. The word
`W(s, c)` shifts by `s` and reads the clock `c` at the midpoint: `(W(s, c) f)(a) = ψ(c·(a − h·s))·f(a − s)`. The half shear by `t`
is the phase `ψ(h·t·a²)`. `RingMoves.chirp` is the half shear by two (`chirpBy_two`): a shear by two on the pair.

## 2. The group

| Step | Statement | Lean |
|---|---|---|
| 1a | `n` times the operator that carries the state at `b` to the site `a` is `Σ_c ψ(−c·a)·Z^c X^(a−b)`; so `n·T` is a sum of words for every linear `T`. An operator commuting with the shift by one and the clock by one is a scalar. | `words_span_single`, `operator_eq_words`, `commutes_shift_clock_scalar` |
| 1b | Fourier carries `W(s, c)` to `W(−c, s)`; the half shear by `t` to `W(s, c + t·s)`; the dilation by `u` to `W(u·s, u⁻¹·c)`; turning around to `W(−s, −c)`; no phase is left over. A word of moves has the product of their tables. Two invertible moves with one table differ by a scalar. | `fourier_weyl`, `chirpBy_weyl`, `dilate_weyl`, `turn_weyl`, `Carries.comp`, `Carries.unique` |
| 1c | Dilations multiply; a dilation by `u` carries the half shear by `t` to the one by `t·u⁻²`; Fourier carries the dilation by `u` to the one by `u⁻¹`; turning around commutes with every move. On the tables `S² = −1`, `(S·T₁)³ = 1`, `(S·T₋₁)³ = −1`. On the states `(F Q₁)³ = n·γ` and `(F Q₋₁)³ = γ̄·F²`, with `γ = Σ_k ψ(h·k²)` and `γ̄ = Σ_k ψ(−h·k²)`. | `dilate_dilate`, `dilate_chirpBy`, `fourier_dilate`, `fourier_turn`, `chirpBy_turn`, `dilate_turn`, `table_turn_sq`, `table_cube`, `table_cube_inv`, `fourier_chirp_fourier`, `fourier_chirp_cubed`, `fourier_chirpInv_cubed` |
| 1c at a prime | `γ² = (−1 | p)·p`, so `(F Q₁)⁶ = (−1 | p)·p³`; moving the character by `a ≠ 0` multiplies `γ` by `(a | p)`. | `sum_phase_sq`, `gauss_chirp_sq`, `fourier_chirp_sixth`, `gauss_galois` |
| 1d | On a prime ring the even and the odd states are each kept. A nonzero kept space of odd states is all of them; so is one of even states. Only `α + β·turn` commutes with Fourier, the half shears and the dilations, and nothing that commutes with them carries the even half into the odd. | `even_kept`, `odd_kept`, `cut_mem`, `odd_irreducible`, `even_irreducible`, `commutant_is_sign`, `no_crossing` |
| 1e | A state with `φ(a + 1) = λ·ψ(a + 1)·φ(a)` and `φ(0) ≠ 0` has `λ^(2m) = −1` on a ring of `2m` sites and `λⁿ = 1` on an odd ring; so no phase of an even ring is one, and a ring of `4m` sites carries the root of `−1` a ring of `2m` lacks. | `chirp_phase_iterate`, `chirp_phase_cycle`, `chirp_phase_even`, `chirp_phase_odd`, `no_half_shear_on_even_ring`, `double_ring_root` |

The centre of the proof of 1a is the clock's separation of sites: a primitive character takes different values at different
sites (`primitive_injective`), so an operator that commutes with the clock carries each site's state to a multiple of itself,
and commuting with the shift makes the multiples equal. Everything after it is the uniqueness this gives: a move is known by what
it does to the pair. A word of moves, of any length, is followed by one two-by-two table of residues and one scalar.

The cube comes from one completion of the square (`fourier_chirp_fourier`): Fourier, a half shear by a square root of one, then
Fourier, is the Gauss sum times the half shear by the opposite, the conjugate chart, and the half shear by the opposite again. For
the half shear by one the conjugate chart meets Fourier and returns `n`; for the half shear by minus one Fourier meets Fourier and
turns the state around.

## 3. The two halves: the smallest case of Howe's correspondence

Turning around commutes with every move, so the sign group `{1, −1}` acts beside the ring's group and each keeps the other's
spaces. On a ring of an odd prime of sites, over a field of characteristic other than two, the even half and the odd half are
each whole, the identity and the sign span everything that commutes with the moves, and the halves are not equivalent. So the two
characters of the sign group answer to two whole pieces of the ring's states, one each: Howe's correspondence for the pair
(the ring's group, the sign), at its smallest.

Two findings past the plan.

1. **Both halves need the same moves; the triangular moves alone hold only the odd half.** (Corrected the same day on the
   Fable thread's read: the first text said the halves need different moves.) Every dilation is a word in Fourier and the half
   shears: `Q_(u⁻¹)·F·Q_u·F·Q_(u⁻¹)·F` has the table `diag(u, u⁻¹)`, so by `Carries.unique` it is the dilation by `u` times a
   nonzero scalar (`table_word_boost`, `dilate_is_word`), and Fourier with the half shears holds the odd half whole too
   (`odd_irreducible_of_fourier`). The difference is under the triangular moves, the half shears and the dilations with no
   Fourier: the half shears alone cut any state to one orbit `{c, −c}` of the sign (`cut_mem`:
   `Σ_t ψ(−t·x)·Q_t f = p·(f cut to h·a² = x)`); on the odd half the dilations then carry one orbit to every other, so the odd
   half stays whole (`odd_irreducible`), and on the even half the state at the site zero is fixed by every half shear and every
   dilation, so the even half does not, and only Fourier moves that state.
2. **Characteristic two breaks the even half.** On three sites over the field of four elements the state `δ₁ + δ₋₁` is kept by
   every move (Fourier carries it to itself), so the hypothesis `2 ≠ 0` is needed and not a convenience. The same hypothesis
   enters the Gauss square (`ringChar ≠ 2`).

## 4. The sign of the scalar is read at the real place

The plan named Gauss's sign, which square root `γ` is, as the hard part. It is not a statement of the ring's algebra, and
`gauss_galois` is the Lean form of why: moving the character by `a`, which is what every automorphism of the ring of `p`-th roots
of one does to `ψ`, multiplies `γ` by `(a | p)`. A non-square turns `γ` around. So every relation that holds of `γ` in the ring's
own algebra holds of `−γ`, and only a placement of the phases in a continuum, `ψ(1)` read as the turn by `1/p` of a circle, picks
one. That placement is the real place. What algebra reaches is the square, `γ² = (−1 | p)·p`, and its reading in the six moves:
`(F Q₁)⁶ = (−1 | p)·p³`, so normalized, the six moves return the sign `(−1 | p)`, which is `−1` exactly on the rings of
`p ≡ 3 (mod 4)` sites.

**The route to the sign is the product over places** (cited at source: the product formula as Weil's Proposition 5, restated in
[arXiv 1708.09205](https://arxiv.org/abs/1708.09205), Theorem 2.8; the derivation of the Hilbert product formula and quadratic
reciprocity from Weil's quadratic exponentials and Poisson summation, in a lecture of J. Shurman at Reed College,
`people.reed.edu/~jerry/361/lectures/qrweil.pdf`). A quadratic phase has, at each place, a constant in its Fourier transform,
the Weil index at that place: at a prime ring it is `γ` normalized, at the real place it is the eighth root of one from the
Fresnel integral. The indices of one global quadratic form multiply to one over every place. So the real place's sign is what the
finite places leave over, and the statement at the real place is a statement about all the others. It is the same shape as
`kinds_of_two_rings_multiply_to_one` (`EllipticCurve/ConicPlaces`), where the place two carries the sign the odd places leave
over, and it is the join between landmark 1 and landmark 4: the chirp and Fourier, taken at every place at once, give the product
law of the symbols. The finite form to build next is a ring of `pq` sites read as the ring of `p` sites times the ring of `q`
(the Chinese remainder theorem on the square): with `g_n = Σ_k ψ_n(k²)` and the two short rings' characters read off the long
one's (`ψ_p(x) = ψ_pq(q·x)`, `ψ_q(x) = ψ_pq(p·x)`), the site `x = q·u + p·v` squares to `q²u² + p²v²`, so
`g_pq = (q | p)·(p | q)·g_p·g_q` with no continuum. With the three sums placed at the real place it is quadratic reciprocity.

## 5. The place two

An even ring has no half of its unit step, and 1e says exactly what that costs. A multiplication that shears the clock by one,
followed once around a ring of `2m` sites, comes back multiplied by `λ^(2m)·ψ(1 + 2 + ⋯ + 2m) = λ^(2m)·ψ(m) = −λ^(2m)`, because
the half-way site reads `−1` (`half_turn_reads_neg_one`). So it closes only where `λ^(2m) = −1`: a root of minus one that no phase
of the ring itself is, and that a ring of `4m` sites carries as its own step. This is the place two in the group: the reason the
tree's atlas row `radix.section-gauge` finds no symmetric reading on an even ring, and the reason Weil's representation of an even
ring's group is carried only by a cover twice as large (the metaplectic cover at two; agent-inferred as the classical name of the
same fact, not stated in Lean).

## 6. Corrections to the plan

1. **The cubic relation has two forms.** The plan wrote `(F after the half chirp)³ = γ·F²`. With the half shear by one the cube
   is `n·γ` with no `F²` (`table_cube`: `(S·T₁)³ = 1`); with the half shear by minus one it is `γ̄·F²` (`(S·T₋₁)³ = −1`). Both are
   proved; the plan's form is the second.
2. **The full shear's cube is a scalar only on rings of one or three sites.** `table_full_shear_cube`: the quarter turn after
   the shear by two cubes to `[[−4, −3], [3, 2]]`, a scalar only where `n` divides `3` (corrected the same day on the Fable
   thread's read: the first text said where `3` divides `n`); on three sites the shear by two is the half shear by minus one.
3. **Irreducibility was not the longest step;** the commutant was. The fixed guess (1a, 1b and 1d a day each, 1c longer, the
   irreducibility longest) is scored a miss on time: the five steps stood in one session of the thread.

## 7. What it gives the level

Derived, not run; sent to the lead as a review.

- **A ring's moves cost one table.** A level whose ring is moved only by the turn, the half shears and the dilations is followed,
  for any length of word, by one two-by-two table of residues and one scalar (`Carries.comp`, `Carries.unique`): the state stays
  a quadratic phase on a coset, held in a constant amount, and the steps that leave the group (a lock, a product of two rings'
  states) are where the supply is spent. On `k` rings the tables are `2k` by `2k`.
- **A ring's rows split in two halves no move mixes.** The even and the odd rows of each ring are carried apart by every move
  (`even_kept`, `odd_kept`), and only the sign commutes with the moves (`commutant_is_sign`). Read the two halves apart; turning
  around (the dilation contact at `u = −1`) reads which half a row is in.

## Owners

- Lean: `lean/HolonicsResearch/Geometry/RingGroup.lean`, `lean/HolonicsResearch/Geometry/RingHalves.lean`.
- Atlas: `motion.ring-moves-are-their-tables`, `motion.turn-and-half-shear-cube-to-a-gauss-sum`,
  `motion.sign-splits-a-prime-ring-in-two-whole-halves`, `motion.even-ring-half-shear-needs-a-double-ring`.
- Before it: the record of December 5 on the three engines, §5 and §9
  ([the ring's three moves](2026-12-05_THREE_ENGINES_FORCE_AN_ANALYTIC_THING_TO_BE_ALGEBRAIC_INVERSION_IS_CLOSURE_AND_A_RINGS_THREE_MOVES_ARE_THE_TURN_THE_NULL_LOCK_AND_THE_BOOST.md)).
