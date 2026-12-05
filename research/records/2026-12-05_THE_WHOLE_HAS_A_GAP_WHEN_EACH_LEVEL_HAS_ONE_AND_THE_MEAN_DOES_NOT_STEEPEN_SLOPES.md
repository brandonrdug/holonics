# The whole has a gap when each level has one and the mean does not steepen slopes

[proved-standard in Lean; a thread of December 5, landmark 5 of the plan for the five statements] Status: step 5c in its
two-level form (`HolonicsResearch/Gauge/TwoLevel`). Gate 4 passed; no `sorry`, no axiom.

## 1. What is proved

| Statement | Lean |
|---|---|
| For positive weights `μ` on pairs `(x, y)`, with `ν(x) = ∑_y μ(x, y)` and `f̄(x)` the fibre's mean, `Var_μ f = ∑_x ν(x)·Var_(μ_x) f(x, ·) + Var_ν f̄`. | `total_variance` |
| If every fibre has Poincaré constant `A`, the upper level has `B`, the fibres' forms sum below the whole's, and the mean's form is at most `D` times the whole's, then `Var_μ f ≤ (A + B·D)·E(f)`. | `two_level` |
| For an edge form with `k ≥ 0`, averaging over the lower level against weights summing to one never raises it. This is Jensen's inequality for the square. | `mean_slope_le` |
| For independent levels, `μ = a ⊗ b`, the whole's constant is at most the larger of the two, for the form that adds each level's form averaged over the other. | `product_gap` |

The criterion is the two-scale one of Grunewald, Otto, Villani and Westdickenberg (2009, cited from training, not read at
source). Here it is written for finite levels from the definitions. Total variance is the whole of its arithmetic. The rest is
one hypothesis, `D`: how far the lower level's mean steepens the upper level's slopes. On a product `D = 1`, by Jensen, and the
gap tensorizes.

## 2. What it gives the landmark

The plan's guess for 5c was "in its two-level form". It holds: the whole's gap is read from each level's gap and from one
coupling constant. For a tower of `T` levels the step applies again to the pair (levels below, level above), and the constants
multiply through the `D`s. The statement 5d needs is that the `D` of every scale stays bounded while the coupling runs. That is
Bauerschmidt and Bodineau's condition in this frame: a lower bound on the second derivative of the renormalised potential at
each scale is a bound on that scale's `D`. In two dimensions the flow is the heat kernel on the group (Migdal), and carrying it
through `two_level` scale by scale is the next derivation. The `D` of a non-product level, which is the covariance between the
fibre's fluctuation and the upper move, is not computed here.

## Owners

- Lean: `lean/HolonicsResearch/Gauge/TwoLevel.lean`.
- Atlas: `ym.two-levels-give-the-whole-a-gap`.
- Plan: landmark 5 (step 5c) of the plan for the five statements (December 5).
