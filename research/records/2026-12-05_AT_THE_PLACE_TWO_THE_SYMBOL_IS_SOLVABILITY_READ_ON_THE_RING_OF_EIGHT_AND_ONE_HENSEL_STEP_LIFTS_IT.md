# At the place two the symbol is solvability, read on the ring of eight, and one Hensel step lifts it

[proved-standard, every statement in Lean; a thread of December 5, landmark 4 of the plan for the five statements] Status: step
4b at the place two (`HolonicsResearch/EllipticCurve/PlaceTwo`), the place the record of the symbols over every place left
unbuilt. Mathlib holds Hensel's lemma for `ℤ_p` and `χ₈`, and not this statement. Gate 4 passed; no `sorry`, no axiom.

## 1. The statement

For odd whole numbers `u` and `v`:

- `(u, v)₂ = 1` exactly when `u·x² + v·y² = z²` has a primitive point in the `2`-adic integers (`symTwo_units_iff`). The symbol
  is `−1` exactly when `u ≡ v ≡ 3 mod 4`.
- `(2·u, v)₂ = sgnFour(u, v)·χ₈(v)`, and it is one exactly when `2·u·x² + v·y² = z²` has a primitive `2`-adic point
  (`symTwo_once_iff`), which is exactly when `v ≡ 1` or `v + 2·u ≡ 1 mod 8`.

Example (`three_three_and_two_seven`): `3·x² + 3·y² = z²` has no primitive `2`-adic point, and `2·x² + 7·y² = z²` has one.

## 2. Why the reading moves to the ring of eight

At an odd prime a point on the prime's ring lifts, because the derivative `2·a·x` is a unit there (`PlaceSymbols.lift_root`).
At two the derivative of `z² − w` is `2·z`, which is never a unit, so the ring of two reads nothing. Hensel's condition
`‖F(a)‖ < ‖F'(a)‖²` asks for `‖1 − w‖ < ‖2‖² = 1/4`. A number that reads one on the ring of eight has `‖1 − w‖ ≤ 1/8`, so it is a
square (`square_of_eight_one`). Every `2`-adic question about these conics is therefore settled on the ring of eight:

| Step | Statement | Lean |
|---|---|---|
| Even | `x` reads zero on the ring of two exactly when its reading on the ring of eight is twice something. | `toZMod_eq_zero_iff_even` |
| Lift | A point of `a·x² + b·y² = 1` on the ring of eight gives a primitive `2`-adic point of `a·x² + b·y² = z²`. | `point_of_eight` |
| No point | If `u ≡ v ≡ 3 mod 4`, every point of `u·X² + v·Y² = Z²` on the ring of eight is all even. | `units_even` |
| Once | A point of `2·u·X² + v·Y² = Z²` on the ring of eight that is not all even needs `v = 1` or `v + 2·u = 1`, and either gives a point. | `once_even`, `once_point` |
| Sign | On the ring of eight, `sgnFour(u, v)·χ₈(v) = 1` exactly when `v = 1` or `v + 2·u = 1`. | `once_sign` |

The checks on the ring of eight are finite and closed by `decide` (at most 8⁵ cases each).

The receiver at two of the family descent (`EllipticCurve/GeneralTwoAdic`, atlas `bsd.two-adic-receiver`) reads one
direction: odd squares agree mod 8. The Hensel step here is the converse, that every unit which is 1 mod 8 is a square, and it is
what turns the congruence into solvability.

## 3. What it gives the landmark

The symbol is now solvability at every place for the cases read: the real place by sign, an odd prime dividing at most one
coefficient once (`PlaceSymbols`), and at two both coefficients odd, or one carrying two once. The remaining case, two in both
coefficients, reduces to these by squares and the identity `(a, b) = (a, −a·b)`. That reduction is not built, and neither is
Hasse and Minkowski's theorem.

The place two is where the sign the odd places leave is carried (the record of the symbols over every place). Here is why it
needs three places of a number where an odd prime needs one. A unit at an odd prime has two square classes, read by one Legendre
symbol. A unit at two has four, `±1` and `±5` on the ring of eight, so two independent signs: `−1`'s class (the ring of four,
`sgnFour`) and `2`'s pairing with `5`'s class (`χ₈`). The fixed guess of the plan, "symbol = solvability at every place", is a hit
at two for these two cases.

## Owners

- Lean: `lean/HolonicsResearch/EllipticCurve/PlaceTwo.lean`.
- Atlas: `bsd.symbol-at-the-place-two-is-solvability`.
- Plan: landmark 4 (step 4b) of the plan for the five statements (December 5).
