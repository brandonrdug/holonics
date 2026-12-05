# A winding is a remainder: a winding surface lies in no factorial divisor, its nodes keep the carry, and on a fourfold the order-three turn cannot close because three does not divide eight

[derived; a thread of December 5, landmark 2 of the plan for the five statements; this thread orders its own steps] Status:
the object of the record "A rank-two bundle winds exactly when it is Bogomolov-strict..." of this day, read through the
division law of November 29 (a division is a quotient with a chosen cut, the remainder is what the cut leaves, and the
carry is the cocycle that measures how cuts fail to add). Lean: `HolonicsResearch/Hodge/WindingRemainder`. Receipt:
`remainder.py` with its output. No proof of any case of the Hodge conjecture is claimed.

## 1. A winding surface is a remainder

On the general principally polarized fourfold `NS = ℤΘ`. Take a divisor `D ∈ |mΘ|` that is smooth, or only factorial.
By Grothendieck–Lefschetz every surface `S ⊂ D` is cut on `D` by some `kΘ` (up to `Pic⁰`). So its ideal has the character
of a complete intersection: `e^(−mΘ) + e^(−kΘ) − e^(−(m+k)Θ)`.

- That is three real points when `m ≠ k`. The Hankel determinant of three weighted points is
  `w₁w₂w₃((x₁ − x₂)(x₁ − x₃)(x₂ − x₃))²` (`hankel_of_three_points`), here `−(k − m)²k²m² ≠ 0`. A character on any secant has
  Hankel determinant zero (`secant_forces_hankel_zero`). So these surfaces lie on no secant
  (`complete_intersection_off_every_secant`).
- When `m = k` it is the real chord with weight 2 at `−m` and −1 at `−2m` (`equal_degrees_real_chord`).

**So a surface on a complex secant lies on no factorial divisor.** In the division law's terms, the divisor's own line
bundles divide the surface's class with a remainder, and the remainder lives at the points where the divisor stops being
factorial: its nodes, where the surface is a Weil divisor and not a Cartier one. This holds for every winding row of the
table, the even ones (`(4, 20)`, `(6, 60)`) as well as the odd ones. It does not need the surface to be smooth.

## 2. The nodes keep the carry

A member `D = {f = 0}` of `|mΘ|` through `S` is singular on `S` exactly where the normal derivative `df|_S`, a section of
`V = N_S^∨(mH)`, vanishes. Since `K_S = det N_S`, `c₁(V) = −K + 2mH` and `K + c₁(V) = 2mH` (`nodes_keep_the_carry`). The
zeros of a section of a rank-two bundle satisfy Cayley–Bacharach for `|K_S + det V|`, here `|2mH|`. Every section of `2mΘ`
through all nodes but one passes through the last. The last node is fixed by the others, and that dependence is the defect
that makes room for `S`. `|2mΘ| = |2D + K_B|` is the system Clemens' and Cynk's defect formula reads for nodal hypersurfaces
in `P⁴`, cited from training.

The receipt counts from the least `m` with `mH² > K·H`. Below that, `h²(O_S(mH)) = h⁰(K − mH)` need not vanish and the count
bounds nothing. `m = 1` is excluded anyway, because a theta divisor is smooth.

| Target `(w, χ)` | `m` | divisors of `|mΘ|` through `S` (at least) | expected nodes on `S` | Cayley–Bacharach for |
|---|---|---|---|---|
| `(3, 18)` | 3 | 9 | 162 | `|6Θ|` |
| `(4, 20)` | 4 | 44 | 480 | `|8Θ|` |
| `(5, 55)` | 4 | 41 | 470 | `|8Θ|` |
| `(6, 60)` | 4 | 4 | 600 | `|8Θ|` |
| `(7, 63)` | 5 | 72 | 1274 | `|10Θ|` |

(`first_divisors_through_the_targets` holds the first three.)

## 3. The two turns lifted to sheaves: one octave, divisible by four and not by three

In `SL₂(ℤ)`, the Fourier turn `S` has `S⁴ = 1`, the order-three turn `ST⁻¹` (twist by `−Θ`, then Fourier) has
`(ST⁻¹)³ = 1`, and `S = (ST⁻¹)T` (`turns_in_the_group`). On the sheaves of a principally polarized fourfold, Mukai's rules
(`Φ(k(0)) = O`, `Φ(O) = k(0)[−4]`, `Φ(O(Θ)) = O(−Θ)`, `Φ(O(−Θ)) = O(Θ)[−4]`) give (receipt §3):

- `Φ⁴`: `k(0) → O → k(0)[−4] → O[−4] → k(0)[−8]`.
- `(Φ ∘ (−Θ))³`: `k(0) → O → O(Θ)[−4] → k(0)[−8]`. The cusps `∞ → 0 → 1 → ∞` are turned once around the ideal triangle.

Both cycles act trivially on `A × Â`, so by Orlov each is a shift up to translation and `Pic⁰`. Read on `k(0)` and `O`,
**both are exactly `[−8]`**. The derived category tunes both cycles to one octave, the shift by `2g = 8`.

- **The Fourier turn closes.** Re-shift it by two: `(Φ[2])⁴ = [−8 + 8] = 1` (`fourier_turn_closes`).
- **The order-three turn never closes.** Re-shifting by `k` gives `[3k − 8]`, and `3k = 8` has no solution
  (`order_three_turn_never_closes`).
- **So no nonzero object is fixed by the order-three turn up to shift** (`no_fixed_object_at_the_cube_root`). Its orbit
  climbs by eight each cycle. The rank-two bundle, the `(3, 18)` ideal and its dual are three distinct objects on a spiral.
  At `i` an object can be its own transform: `Φ[2]E ≅ E`.
- On a `g`-fold, the Fourier turn closes by a shift exactly when `g` is even, and the order-three turn exactly when `3 ∣ g`
  (`lift_closes_iff`). Both close first at `g = 6`.

## 4. The twelve tones

`SL₂(ℤ)` abelianizes to `ℤ/12`. `T ↦ 1` and `S ↦ 9` respect `S⁴ = 1` and `(ST)³ = S²`, and then `ST⁻¹ ↦ 8`
(`twelve_tone_image`). The twist is a semitone, the Fourier turn a minor third (order four) and the order-three turn a major
third (order three). A semitone is a major third less a minor third. Section 3 is the same arithmetic: four minor thirds and
three major thirds both make the octave, which here is eight shift-steps. Four divides eight and three does not, so the
major-third cycle keeps a remainder, the way a cycle of just thirds misses the octave by a comma.

## 5. The triangle of chord types

Point pairs up to twist, Fourier and duality (`x ↦ −x`) are binary quadratic forms up to `GL₂(ℤ)`, that is, points of the
`(2, 3, ∞)` triangle (receipt §4, Gauss reduction).

- **The two corners are the two least windings:** `i` (`Δ = 4`, the Fourier turn's fixed point; also the `(5, 55)` row) and
  `ρ` (`Δ = 3`, the order-three turn's; also the `(3, 18)` row).
- **Walls:** `(4, 20)` (`−7`), `(4, 33)` (`−15`, the Prym W₂), `(6, 60)` (`−8`) and `(7, 63)` (`−12`) all reduce onto walls,
  where a reflection fixes them. Rank-two bundles are self-dual up to twist, so their points always lie there.
- **The interior is chiral.** The first form off every wall is `2x² + xy + 3y²` of discriminant `−23`, whose mirror is a
  different class. It is the chiral cell of the record "A count of counts is the lattice under a hyperbola..." of this day.
  A winding object there has a hand.

## 6. The next constructions

- **At `i`, a Fourier eigen-object.** The turn closes, so `Φ[2]E ≅ E` is allowed with `ch E = 2 cos Θ`. Its K-class splits
  into two Fourier-fixed brackets: `2 cos Θ = 4·[O ⊕ k(0)[−2]] − [O(Θ) ⊕ O(−Θ)[−2]]`. The construction to make is a
  Fourier-symmetric complex on those terms whose cohomology is a rank-two bundle.
- **At `ρ`, the spiral.** No fixed object exists, so the object is one member of a climbing triple. The surface frame is the
  most concrete: the `(3, 18)` surface as a Weil divisor on a non-factorial cubic theta divisor, singular at 162 nodes on it,
  which satisfy Cayley–Bacharach for `|6Θ|`.

## Limits

- §1 uses `NS = ℤΘ`, which holds on the general fourfold, not on special ones.
- The node counts are expected counts and assume `H⁰(I_S(mΘ))` generates `V` generically. The member counts assume the
  vanishing of higher cohomology of `O_S(mH)`, read off the degree of `mH − K` only.
- §3 reads Mukai's rules for a symmetric principal polarization, and Orlov's kernel (from training). The shift is
  computed on two objects. That fixes the translation and the `Pic⁰` part of the kernel.
- Defect on an abelian fourfold is stated by analogy with `P⁴` and has not been derived.
