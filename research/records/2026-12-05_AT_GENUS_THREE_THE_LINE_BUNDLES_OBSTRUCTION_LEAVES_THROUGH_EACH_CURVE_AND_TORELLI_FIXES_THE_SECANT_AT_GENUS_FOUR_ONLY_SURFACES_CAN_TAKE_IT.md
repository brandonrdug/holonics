# At genus three the line bundle's obstruction leaves through each curve and Torelli fixes the secant; at genus four only surfaces can take it

[derived from sources read at source, with the bookkeeping in Lean; a thread of December 5, landmark 2 of the plan for the five
statements] Status: the check the Fable thread ordered at 12:43Z, before the six directions `⋀²B·(N, −T, 1)` of Markman's §12
object are computed. The lead it tests: on each term of an object, the six directions are obstructed by a known amount (a line
bundle `O(kΘ)` by `(k − λ)(k − λ̄)·β`, a point by `β`), and the question is how the obstruction of the whole object can vanish.
The test case is genus three, where Markman's theorem says it does. Read at source: Markman, arXiv 2502.03415 v2, §8.2 (Example
8.2.3) and §§8.3–8.4; arXiv 2509.23403 v2, §12. Lean: `HolonicsResearch/Hodge/TermwiseKernel`. No proof of any case of the
Hodge conjecture is claimed.

## 1. The obstruction of an ideal sheaf, term by term

Let `F = I_Z(Θ)` on a principally polarized abelian `g`-fold `X`, with `L = O_X(Θ)` and `M = O_Z(Θ)`. The triangle
`M[−1] → F → L` filters `RHom(F, F)` in three steps. The bottom step `RHom(L, M[−1])` maps quotient to sub. The middle step is
`RHom(L, L) ⊕ RHom(M, M)`. The top step `RHom(M[−1], L)` maps sub to quotient. The first differential composes with the
restriction `δ : L → M`, and sends `φ ∈ Ext²(M, L)` to `(φ∘δ, δ∘φ)`.

A direction `ξ ∈ HT²(X)` acts on every object as a natural map `id → [2]`. By naturality, `ev_F(ξ)` has no top component (the
composite `M[−1] → F → L` is zero), and its middle component is the pair `(ev_L(ξ), ev_M(ξ))`. Nothing else enters the middle
step: the longer differential goes from top to bottom past it. The bottom step in degree two is `Ext¹(L, M) = H¹(O_Z)`, and
it is killed by `H¹(O_X)` whenever restriction `H¹(O_X) → H¹(O_Z)` is onto. That holds for Abel–Jacobi curves at genus three
and for ample complete-intersection surfaces at genus four (Lefschetz). So:

**`ev_F(ξ) = 0` exactly when `(ev_L(ξ), ev_M(ξ)) = (φ∘δ, δ∘φ)` for some `φ ∈ Ext²(M, L)`.**

The joining group is `Ext²(O_Z, O_X)`. It is Serre dual to `H^(g−2)(O_Z)`, and `φ ↦ φ∘δ` is dual to restriction, so it is the
Gysin map into `H²(O_X)`. **It vanishes when every component of `Z` has codimension three or more**, because `Ext^q(O_Y, O_X) = 0`
for `q` below the codimension of `Y`. For a codimension-two lci piece, `Ext²(O_Z, O_X) = H⁰(⋀²N_Z)`, and `ψ : φ ↦ δ∘φ` is the
identity onto the top quotient `H⁰(⋀²N_Z)` of `Ext²(O_Z, O_Z)` (local Koszul computation). Write the filtration of
`Ext²(O_Z, O_Z)` from local to global as `F² = H²(O_Z) ⊂ F¹ ⊂ Ext²`, with `F¹/F² = H¹(N_Z)` and `Ext²/F¹ = H⁰(⋀²N_Z)`.

On the slice `ξ = β ⊗ (a, b, c)`, with `β ∈ ⋀²B` and `a, b, c` the coefficients on the copies in `H²(O)`, `H¹(T)` and `H⁰(⋀²T)`:

| Term | Its obstruction | Where it lies |
|---|---|---|
| `L = O(kΘ)` | `(a + bk + ck²)·β`; on the secant line `(k − λ)(k − λ̄)·β` | `H²(O_X)` |
| the `H²(O)` copy on `M` | `res(β) = β·id`, through `H²(O_Z)` | `F²` |
| the `H¹(T)` copy on `M` | `h(β)`, with image in `H¹(N_Z)` the failure of `Z` to follow `β` | `F¹` |
| the bivector copy on `M` | top part `r(β)`, the image of `β` in `H⁰(⋀²N_Z)`; defect `D(β) = ev_M(β) − ψ(r(β))` | top, and `F¹` |

The defect `D(β)` compares the bivector's action on `M` with the canonical lift through `O_X`. With it, the criterion splits on
each piece into two conditions (Lean `Killed`). The filtered part must vanish: `a·res(β) + b·h(β) + c·D(β) = 0` in `F¹`. The
trace must balance: `w·c = a + b + c`, where `w` is the class of `Z` in units of `Θ²/2`. The trace condition is the top Hankel
row of the genus-four record. On the secant line `(N, −T, 1)` the two conditions read `D = T·h − N·res` and
`w = N − T + 1 = (1 − λ)(1 − λ̄)` (`killed_on_secant_iff`).

## 2. Genus three: the check passes, and the secant is forced

`Z = C₁ ⊔ … ⊔ C_n` are `n = d + 1` translates of the Abel–Jacobi curve, each of class `Θ²/2`, so `w = n`.

- `Ext²(O_(C_i), O_X) = H⁰(K_(C_i))`. The Gysin map onto `H²(O_X)` is an isomorphism (`3 → 3`), dual to `H¹(O_X) ≅ H¹(O_C)`. So the
  line bundle's obstruction `(1 − λ)(1 − λ̄)·β = (d + 1)·β` can always be handed to the curves. That is the mechanism the lead
  asked about, and it is the first differential of the filtration.
- The count matches Markman's. The middle step in degree two has dimension `3 + 6n`, the joins are injective (rank `3n`), and
  the bottom step is zero, so `dim Ext²(F, F) = 3n + 3`. This is his Lemmas 8.3.2 and 8.3.8.
- `res = 0`, because `H²(O_C) = 0`: the `H²(O)` copy does not act on a curve.
- `h(β) ≠ 0` for every `β ≠ 0`. The kernel of `H¹(T_X) → H¹(N_C)` is the Torelli image. At genus three that image is all of
  `S²B`, so `⋀²B` maps injectively (the genus-four record, §3).
- `D = 0`. This follows from Markman's Corollary 8.3.12 (`ker ev = ker ⌋ch`, which contains `β ⊗ (d, 0, 1)`) through the
  criterion. It is the one input taken from his theorem rather than derived here.

**So the dying directions on the slice are exactly `c·(n − 1, 0, 1)`** (`genus_three_slice`). On a secant line, `T = 0` and
`N = n − 1` (`genus_three_forces_trace_zero`). Torelli forces the trace to zero: nothing on a curve can cancel the `H¹(T)` copy.
The number of curves then fixes the norm. This is Markman's `ℚ(√−d)` with `d + 1` curves, now read off the terms. The lead's
mechanism holds at genus three: the line bundle passes its share to the curves through `Ext²(O_C, O_X)`.

## 3. Genus four: what the lead gets right, and where it fails

**Right.** A line bundle carries `(k − λ)(k − λ̄)·β`. A point carries `β`, since `ev_(O_p)(β) = β|_p ∈ ⋀²T_p`, and the `H²(O)`
and `H¹(T)` copies act as zero on a point. No `Ext²` joins a point to the line bundle: `Ext*(O_p, O_X)` is concentrated in
degree four.

**Not right.** The lead proposed that the obstruction dies through a differential of length three out of `Ext⁴`. That
differential does not exist. In the filtration `O_p[−1] → F → L`, the group `Ext⁴(O_p, L)` sits in total degree three, and the
only differential from it raises the degree to four. **So a point that is a connected component of `Z` keeps its obstruction
`β`. Nothing reaches the top quotient where that obstruction lies** (`isolated_piece`). The same holds for a curve in a
fourfold. Its codimension is three, so it has no `Ext²` to `O_X`, and its top part `r(β) ∈ H⁰(⋀²N_C)` is nonzero for every
`β ≠ 0`. To vanish, `β` would have to lie in `T_xC ∧ V` at every point. That requires rank two and the tangent lines of `C`
in one plane, which a canonical curve of genus four does not allow. This top part survives the local-to-global spectral
sequence, since `H²(N_C) = 0`. Two consequences (`isolated_piece_kills_no_secant`):

- **Markman's `F_d` (Example 8.2.3 with `a₃ = 1`: `d + 1` translates of `W₂` and `2d(d + 1)` generic points) loses all six
  directions** through its isolated points. The genus-four record left this case open "up to the local computation at the
  6-point meetings". No such computation is needed for `F_d`.
- **`I_(W₂ ⊔ C)(Θ)` loses all six** through its curve, in addition to the direction off the Jacobian locus that the
  genus-four record found.

**Still open.** Markman's other object in Example 8.2.3, `[O_X → ν_*O_Z̃](Θ)` (the 4 of 6 meeting points normalized), and the
§12 object built from translates of `Θ` have no isolated pieces. Their points are cokernel points of the normalization. They
are joined to the surfaces by the class of `0 → O_Z → ν_*O_Z̃ → ⊕ O_p → 0` in `Ext¹(O_p, O_Z)`, and `Ext^q(O_p, O_Z) ≠ 0` for
`q = 2, 3, 4`. So the right term is `N = ν_*O_Z̃` as one piece.

**What a smooth surface piece must do.** On a smooth codimension-two piece at genus four:

- `res(β) ≠ 0` and lies in `F²`. Semiregularity sends it to `β ∪ [Z]`, nonzero by hard Lefschetz.
- `h(β)` is not in `F²`. Semiregularity sends it to `w·β·Θ ≠ 0` in `H^(1,3)`, so `[Z]` leaves the Hodge classes along `β`, the
  surface cannot follow, and the image in `H¹(N_Z)` is nonzero. Here `E∞^(1,1) = H¹(N_Z)`, since `H³(O_Z) = 0`.
- So `res(β)` and `h(β)` are independent. **The piece passes the six directions only if its bivector defect is
  `D(β) = T·h(β) − N·res(β) ≠ 0`.**

At genus three the defect is zero. If it is zero on smooth surfaces as well, then **no object made of `O(Θ)` and disjoint
smooth surfaces passes any secant direction** (`genus_four_no_secant`). The six directions would then have to be carried by the
gluing: the curves `Z_i ∩ Z_(i+1)` along which Markman's surfaces meet, and the normalized points. That would be the reason his
§12 object is glued rather than a disjoint union.

The one check of `D = 0` at genus four made here is a product case, and it is weak: `Z = A' × {p}` in `A' × A''`, untwisted. By
Künneth the bivector acts as `1 ⊗ β|_p` or as zero, which is `ψ(r(β))`. Restriction `H²(O_X) → H²(O_Z)` is not injective
there, so the case is not of the type that matters.

## 4. Next

1. The bivector defect `D` on one smooth surface at genus four: `W₂` in a Jacobian, or `D_i ∩ D_(i+1)`. Is it zero?
2. If it is, the defect produced at one curve of intersection `Z_i ∩ Z_(i+1)` of §12's glued surface. The local model is two
   smooth surfaces in a fourfold meeting transversally along a curve inside one divisor `D_(i+1)`.
3. The trace condition `w = N − T + 1` already holds for §12's object, since its character lies on the secant line. The open
   condition is the filtered one.

Limits: `D = 0` at genus three is taken from Markman's theorem, not derived. The identification of `ψ` with the identity on the
top quotient, the action of each copy of `⋀²B` on a filtration piece, and the survival of the top parts are standard
local-to-global facts used without proof here; none is built in Lean. Lean holds the bookkeeping only.
