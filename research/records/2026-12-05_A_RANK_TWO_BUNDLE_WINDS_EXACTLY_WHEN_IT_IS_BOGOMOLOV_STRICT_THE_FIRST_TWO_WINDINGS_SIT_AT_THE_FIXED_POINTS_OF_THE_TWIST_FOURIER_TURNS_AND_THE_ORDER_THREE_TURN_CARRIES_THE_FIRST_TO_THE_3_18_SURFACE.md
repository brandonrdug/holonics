# A rank-two bundle winds exactly when it is Bogomolov-strict, the first two windings sit at the fixed points of the twist-Fourier turns, and the order-three turn carries the first to the (3, 18) surface

[derived; a thread of December 5, landmark 2 of the plan for the five statements; this thread orders its own steps] Status:
the object Markman's method needs on the general principally polarized fourfold, restated after the record "A character on a
secant is a chord of the twist path..." of this day. Lean: `HolonicsResearch/Hodge/RankTwoWinding`. Receipt: `windings.py`
with its output. No proof of any case of the Hodge conjecture is claimed.

## 1. The bundle is the object

The last record ended on "a Cohen–Macaulay surface that moves with the fourfold and whose Hilbert–Burch bundle `E` is not
projectively flat". The bundle can carry the test by itself. On the general fourfold every Chern class is a multiple of a
power of `Θ`, so a rank-two bundle with `c₁ = aΘ`, `c₂ = cΘ²` has the moments `s_j = x₁^j + x₂^j` of the roots of
`x² − ax + c`: a chord with unit weights (`rank_two_is_a_chord`). It is a winding exactly when `Δ = 4c − a² > 0`, which is
Bogomolov's inequality held strictly. A projectively flat bundle has `Δ = 0`, the touch. So every Bogomolov-strict rank-two
bundle on the general fourfold already lies on a complex secant, over `ℚ(√−Δ)`. A bundle is one term at every point, so
rule 3 holds too. What is left of the four rules is rule 2 (the bundle exists on every fourfold) and rule 4 (the six
bivector directions die).

Riemann–Roch makes `c` a whole number (`rank_two_second_class_is_whole`): with `c = n/2`, `χ(E) = a⁴ − 2a²n + n²/2`. So
`Δ ≡ 0, 3 (mod 4)` and the least windings are `Δ = 3` (`c₁ = Θ`, `c₂ = Θ²`, `ℚ(√−3)`) and `Δ = 4` (`c₁ = 0`, `c₂ = Θ²`,
`ℚ(i)`) (`least_rank_two_windings`; receipt §1 lists all to `Δ = 32`).

## 2. A winding carries obstructions, a turn carries moduli

The self-pairing `χ(F, F) = ∫ ch(F^∨) ch(F) = 2s₀s₄ − 8s₁s₃ + 6s₂²` of a chord is `2w₁w₂(x₁ − x₂)⁴` (`chord_self_pairing`).

- A winding has `32|a|²(Im λ)⁴ > 0` (`winding_self_pairing`). A rank-two bundle has `χ(E, E) = 2Δ²`
  (`rank_two_self_pairing`): 18 at `Δ = 3`, 32 at `Δ = 4`.
- A real chord with weights of opposite sign, the only real chord Bogomolov's cone admits for a stable sheaf, has
  `χ(F, F) < 0` (`turn_self_pairing_negative`).
- For a simple object on an abelian fourfold, Serre duality gives `ext² = χ(F, F) − 2 + 2ext¹`
  (`obstructions_of_a_simple_object`). Since `χ(O) = 0`, the traceless part has `h²(End₀E) = 2Δ² + 2h¹(End₀E) ≥ 2Δ²`.

So the obstruction space of a winding is never empty. Rule 4 cannot pass because a group vanishes. The six bivector
obstructions must vanish for a reason. A turn's surplus is moduli.

## 3. The twist-Fourier group on the points

Twisting moves a point of the path by one. Mukai's transform sends a point `x` with weight `w` to `−1/x` with weight `w x⁴`
(`fourier_moves_a_point`). The secant test is covariant under both, so one candidate can be sought in whichever frame is
easiest. The two least windings are the two points this group fixes, the elliptic points of the ring's group of landmark 1
(`order_three_turn`).

| Winding | Points | Fixed by | Weight multiplier | Orbit of small rank |
|---|---|---|---|---|
| `Δ = 4`, `x² + 1` | `±i` | Fourier, `x ↦ −1/x` | `x⁴ = 1` | `E` alone: `2 cos Θ = (2, 0, −2, 0, 2)` is its own transform (`fourier_fixes_two_cos`) |
| `Δ = 3`, `x² − x + 1` | `(1 ± √−3)/2` | twist by `−Θ`, then Fourier: `x ↦ −1/(x − 1)` | `(x − 1)⁴ = x − 1`, a cube root of one | ranks 2, −1, −1: `E` and two rank-one objects |

`sin Θ = (0, 1, 0, −1, 0)` is Fourier-fixed too and lies on the same secant `x² + 1`. A sheaf of multiplicity one on a theta
divisor would need it, and twisting puts `s₂` at an even value that rank one on a divisor cannot reach (`s₂ = 2d − 1`).

## 4. The first rank-two winding and the first embedded surface are one object

Take `E` with `c₁ = Θ`, `c₂ = Θ²`. Twist by `−Θ`, transform, shift and twist by `−2Θ`. The character is
`(1, 0, −3, 9, −18)` (`turn_carries_the_bundle_to_the_surface`): the ideal of a smooth surface of class `3Θ²/2` with
`χ(O_S) = 18` and `K·H = 72`, the first row `(3, 18)` of the embedded table. The third member of the orbit is
`(1, 0, −3, −9, −18)`, the derived dual of that ideal. Three turns return `E` (`three_turns_return`). Outside the stabilizer the
group multiplies weights by fourth powers of size above one, and those members were not searched for small rank.

Every row of the embedded table whose polynomial is monic and integral shares its secant with a rank-two winding, up to a
twist: `(3, 18)` with `Δ = 3`, `(4, 20)` with `Δ = 7`, `(5, 55)` with `Δ = 4`, `(6, 60)` with `Δ = 8`, `(7, 63)` with
`Δ = 12` (receipt §5). The Prym W₂ row `(4, 33)` has points `(−7 ± √−15)/4`, which are not algebraic integers, and no rank-two
bundle shares its secant.

## 5. Where the object can sit

- **Sections of the untwisted bundles cut no surface of general type** (`first_sections_do_not_cut_surfaces`). A section of `E`
  vanishing on a smooth surface gives `K = aH`, `K² = 12a²w`, `χ(O_S) = 2a²w − w²/2` (`serre_surface_numbers`). At `Δ = 3`
  this is `K² = 24 > 9χ = 18`, against Miyaoka–Yau. At `Δ = 4`, `χ(O_S) = −2`.
- **The twists turn the sign of `χ`.** `χ(E(kΘ)) = 2 Re((k + λ)⁴)`. At `Δ = 4` it is `2(k⁴ − 6k² + 1)`: 2, −8, −14, 56 for
  `k = 0..3`. So `E(Θ)` and `E(2Θ)` have odd cohomology. The winding shows as a turn of `χ` under twisting.
- **A surface of odd class lies in no smooth divisor** (`where_the_first_surface_sits`). On the general fourfold `NS = ℤΘ`,
  and by Grothendieck–Lefschetz a surface inside a smooth member of `|mΘ|` is cut on it by some `kΘ`, so `w = 2km`. The
  `(3, 18)` surface lies in at least nine cubic theta divisors (`h⁰(3Θ) = 81` against `χ(O_S(3H)) = 72`). A general one is
  singular at the expected `c₂(N_S^∨(3H)) = 162` points on `S`, where `S` is a Weil divisor that is not Cartier.

## 6. The next construction

There is one object to find, in either of two frames:

- **On the bundle side:** a rank-two bundle on the general fourfold with `c₁ = Θ`, `c₂ = Θ²` (`Δ = 3`), whose six bivector
  obstructions vanish inside an `h²(End₀E) ≥ 18`.
- **On the surface side:** a Cohen–Macaulay surface of class `3Θ²/2` with `χ(O_S) = 18` and `K·H = 72`. It is a Weil divisor on
  a cubic theta divisor with nodes, the way a plane sits on a nodal quartic threefold.

The surface side is the one to search first. A cubic theta divisor whose nodes fail to impose independent conditions on
`|6Θ|` has extra Weil divisors (the defect of a nodal threefold, Clemens and Cynk for hypersurfaces in `P⁴`, cited from
training, with `2D + K` read on the fourfold as `6Θ`). A defect class of class `3Θ²/2` is the surface, and the same
construction moves with every fourfold if the nodal family does. At `Δ = 4`, the Fourier-fixed `2 cos Θ`, the
corresponding surface rows are `(5, 55)` (odd class, the same mechanism on `|5Θ|`) and the bundle itself.

## Limits

- The bundle frame assumes all Chern classes are multiples of powers of `Θ`. That holds on the general fourfold, not on
  special ones.
- Covariance of the test under the twist-Fourier group moves the six bivector directions to their transforms. "The same
  object" means that passing in one frame is passing in the other with the transformed directions, not with the same six.
- The 162 is the expected count, if `H⁰(I_S(3Θ))` generates `N_S^∨(3H)` generically. Nine is a lower bound from `χ`.
- Defect on an abelian fourfold is stated here by analogy with nodal hypersurfaces in `P⁴` and has not been derived.
