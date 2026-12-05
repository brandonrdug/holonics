# The symbols of two numbers over every place multiply to one, and the place two carries the sign the odd places leave

[proved-standard, every statement in Lean; a thread of December 5, landmark 4 of the plan for the five statements] Status: step
4a of landmark 4 and the odd-prime half of step 4b in one Lean module (`HolonicsResearch/EllipticCurve/PlaceSymbols`); gate 4
passed; no `sorry`, no axiom. Solvability at the place two and with `p` in both coefficients is not built here.

## 1. What was asked and what stands

The tree held a conic's kind at the real place, at a good odd prime, and the product law for two odd primes, with the place two
entering only as the sign `(−1)^((p/2)·(q/2))` (`EllipticCurve/ConicPlaces`, December 5). Step 4a asked for the symbol of two
nonzero whole numbers at every place, by its formulas, multiplying in each slot, with product one over every place. It stands
for every pair of nonzero whole numbers.

## 2. The symbol at each place

With `a = p^α·u` and `b = p^β·v`, `u` and `v` prime to `p`:

| Place | Symbol | Lean |
|---|---|---|
| real | `−1` exactly when `a < 0` and `b < 0` | `symInf` |
| odd prime `p` | `(−1)^(α·β·(p−1)/2) · (u | p)^β · (v | p)^α` | `symOdd` |
| two | the sign of `u` and `v` on the ring of four (`−1` exactly when both are `3 mod 4`) times `χ₈(v)^α · χ₈(u)^β` | `symTwo` |

The formulas are Serre's (*A Course in Arithmetic*, chapter III), cited from training; the module states them and proves what
follows from them, so nothing downstream rests on the citation.

## 3. The statements

| Statement | Lean |
|---|---|
| The unit part multiplies; it is prime to `p`; at `p` itself it is one. | `unitPart_mul`, `unitPart_not_dvd`, `unitPart_self` |
| Each place's symbol is symmetric and multiplies in each slot; so does their product over any set of odd primes. | `symInf_mul`, `sgnFour_mul`, `symTwo_mul`, `symOdd_mul`, `symAll_mul`, `symAll_comm` |
| At a prime dividing neither number the symbol is one. | `symOdd_eq_one` |
| The product over every place is one at the generators: `(−1, −1)`, `(−1, 2)`, `(2, 2)`, `(−1, q)` by `(−1 | q) = χ₄(q)`, `(2, q)` by `(2 | q) = χ₈(q)`, `(p, p)` where the place two and `p` both read `(−1)^((p−1)/2)`, and `(p, q)` by quadratic reciprocity. | `reciprocal_gen` and the seven cases |
| Every nonzero whole number is a sign times a product of generators, so the product over every place is one for every pair. | `reciprocal_of_gens`, `product_formula`, `product_formula'` |
| For `−1` and `3`: `−1` at the prime three, `−1` at the place two, one at the real place. | `neg_one_three` |
| Hensel's step for a square: a root of `a·x² + c` on the ring of `p` with `2·a·x₀ ≠ 0` lifts to the `p`-adic integers; so a point of `a·x² + b·y² = 1` on the ring of an odd prime lifts. | `lift_root`, `lift_conic_point` |
| At an odd prime dividing neither coefficient the symbol is one and `u·x² + v·y² = 1` has a `p`-adic point (the ring's point is `ConicPlaces.conic_point_at_good_prime`). | `symOdd_unit_point` |
| With `p` once in one coefficient, `(p·u, v)_p = (v | p)`, and it is one exactly when `p·u·x² + v·y² = z²` has a primitive `p`-adic point: reduce a point to the ring of `p`, where `v·y² = z²` forces `v` to be a square unless `p` divides all three. | `point_iff_square`, `symOdd_once_iff` |

## 4. What it says

No sign is global, in full. Every place is a receiver whose receipt is a sign, and any one receipt can be `−1`; the receipts of
one pair multiply to one. For two odd primes the odd places leave the sign `(−1)^((p−1)/2·(q−1)/2)` over and the place two carries
it; for `−1` against a prime `3 mod 4` the prime and the place two each read `−1`. This is the October and November reading of the
sign (a gauge, read only around a loop) stated over every place of the rationals, with the place two as the place that closes the
loop.

The proof is the form of every reciprocity law: show each receipt multiplies, check the generators, and multiply out. The
generators' checks are where the content is, and all of it is in Mathlib already (quadratic reciprocity and its two supplements).

## 5. Next on this landmark

The rest of step 4b: the place two (Hensel's step there needs a point modulo eight, where `2·a·x₀` is never a unit) and `p` in both
coefficients (reduced to the case above by `(a, b) = (a, −a·b)`). Then the 2×2 table of step 4d.

## Owners

- Lean: `lean/HolonicsResearch/EllipticCurve/PlaceSymbols.lean`.
- Atlas: `bsd.symbols-over-every-place-multiply-to-one`.
- Plan: landmark 4 of the plan for the five statements (December 5).
