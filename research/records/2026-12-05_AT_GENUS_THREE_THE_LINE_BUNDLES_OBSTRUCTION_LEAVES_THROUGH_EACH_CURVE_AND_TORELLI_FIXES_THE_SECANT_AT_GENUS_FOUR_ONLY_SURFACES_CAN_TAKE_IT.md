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

**What a smooth surface piece must do (corrected the same day, on the Fable thread's read).** The first version of this
section treated `res(β)`, `h(β)` and `D(β)` as three independent vectors in `F¹`. It concluded that a surface with `D = 0` passes
no secant. That hypothesis cannot hold. Precomposition with `δ`, `ρ = (− ∘ δ) : Ext²(M, M) → Ext²(L, M) = H²(O_Z)`, retracts onto
`F²`. By naturality `ρ(ev_M ξ) = δ ∘ ev_L ξ = (a + b + c)·β|_Z`, and `ρ(ψφ) = δ ∘ (φ∘δ)` is the same once the trace balances. So
the `F²` part of the filtered condition holds by itself, the `H²(O)` copy drops out, and **one class in `H¹(N_Z)` is left:
`b·[h(β)] + c·[D(β)] = 0`** (Lean `Passes`, `passes_on_secant_iff`). The same retraction gives `ρ(D) = (1 − w)·β|_Z`, so `D ≠ 0` on
every surface with `w ≠ 1`. The faithful analogue of genus three is `[D] = 0` in `H¹(N_Z)`, which gives `T = 0`, not "no secant".
Here `[h(β)] ≠ 0`: semiregularity sends it to `w·β·Θ ≠ 0` in `H^(1,3)`, so `[Z]` leaves the Hodge classes along `β`; and
`E∞^(1,1) = H¹(N_Z)` because `H³(O_Z) = 0`.

**Each piece fixes the trace, and the class fixes the norm.** If a piece's defect class is a fixed multiple `μ·[h]`, a secant
direction passes it exactly when `T = μ` (`piece_fixes_trace`). The trace row then gives `w = N − μk + k²` in the twist by `kΘ`.
Two values of `μ` are known, both in the twist by `Θ`:

- Abel–Jacobi curves at genus three: `μ = 0` (§2).
- A surface cut out by two theta translates, `Z = Θ_a ∩ Θ_b`: `μ = −1`. The Fable thread's computation, checked here: Koszul builds
  `I_Z(Θ)` from three line bundles of classes `−1, 0, 0`. No `Ext` joins distinct ones in degrees one to three, so
  `Ext²(F, F) = H²(O)³` and `ev_F(β ⊗ (a, b, c)) = (a − b + c, a, a)·β`. That dies on `c·(0, 1, 1)` only, so `T = −1` and `N = 0`
  (`two_line_bundle_classes`). The criterion gives the same thing with `w = 2`: `[D] = −[h]`.

**Section 12 against its pieces (receipt `secant12.py`).** Markman's object `[O_X → ν_*O_Z̃]` has `n = (d + 9)/2` surfaces
`Z_i = D_i ∩ D_(i+1)` on a cycle of theta translates. Adjacent surfaces meet in the curves `D_i ∩ D_(i+1) ∩ D_(i+2)`. Pairs at
distance two meet in 24 points on those curves, which the consecutive triples cancel. Pairs at distance three or more meet in 24
isolated points, `(d + 9)(3d − 3)` in all, of which `(d + 9)(2d − 1)` are normalized. Every local configuration is a monomial one,
so inclusion and exclusion hold. The character, untwisted, is
`s = (1, 0, −(d + 9), 6(d + 9), −(d + 9)(27 − d))`. **It lies on the secant `x² + 6x + (d + 9)`, roots `−3 ± √−d`**, with the third
recursion checked at `d = 3, 5, 7, 11, 15, 19`. After the twist by `Θ` the roots are `−2 ± √−d` (`T = −4`), and the roots `±√−d`
come after the twist by `3Θ`. Markman's text writes the twist by `Θ`; by this count it is `3Θ`. The field `ℚ(√−d)` is the same.

Its surfaces have `μ = −3` untwisted, and the object needs `T = −6` (`section_twelve_trace_gap`). The gap of `−3` is exactly the
curves' share of the character: `n` surfaces give `−6n` in the `Θ³/6` coefficient, and the `n` curves give another `−6n`. So the
surfaces alone fail the `H¹(N)` condition, and **the gluing has to carry the difference**. In the filtration the curves sit one
step further down, at `O_(C_i)[−2]`. There they have a join to `O_X` in total degree one, through `Ext³(O_C, O_X) = H¹(O_C)^*`,
and joins to the two surfaces they glue. That is the one place in these objects where a longer differential lives.

**Markman's other object of Example 8.2.3** (`d + 1` translates of `W₂`, 4 of the 6 meeting points normalized per pair, twist
`Θ`) has no curves. Its secant has `T = 0`. One `W₂` twisted by `Θ` has character `(1, 1, 0, 0, 0)` (receipt), the same shape as
one Abel–Jacobi curve at genus three, so the character puts `W₂` at `μ = 0`. If `[D] = 0` holds on `W₂` in `H¹(N)`, as on a
curve at genus three, its pieces match the object's trace. What is left is the trace row, which the character satisfies, and
the two meeting points left in each pair.

## 4. Next (rewritten with the correction)

1. The local model at `Z_i ∩ Z_(i+1)`: two smooth surfaces in a fourfold meeting transversally along a curve inside `D_(i+1)`.
   The question is whether the curve's join through `Ext³(O_C, O_X)` and to the two surfaces moves the defect class by `−3·[h]`
   per surface.
   (Answered as posed by [the record on unjoined crossings](2026-12-05_AN_UNJOINED_CROSSING_KEEPS_THE_MIXED_PART_OF_THE_BIVECTOR_SO_MARKMANS_PARTLY_JOINED_OBJECTS_LOSE_ALL_SIX_DIRECTIONS_AND_A_CURVES_SHARE_OF_THE_TRACE_IS_SET_BY_THE_WHOLE_ARRANGEMENT.md) §4: each curve carries `−3` in total, but on the chain of
   three no share fixed at the curve fits; its §2 also settles the unjoined points of Example 8.2.3 and §12: all six are lost.)
2. `[D] = 0` on `W₂` in `H¹(N)`. If it holds, it settles the pieces of Example 8.2.3's normalized object.
3. A check of the Yoneda-product route on `Θ_a ∩ Θ_b`, where the answer `μ = −1` is known. On an abelian variety
   `HH* = ⋀* HH¹` as algebras, so `ev_F` on `HT²` is the product of `ev_F` on translations and line-bundle twists.

Limits: `D = 0` at genus three is taken from Markman's theorem, not derived. The identification of `ψ` with the identity on the
top quotient, the action of each copy of `⋀²B` on a filtration piece, and the survival of the top parts are standard
local-to-global facts used without proof here; none is built in Lean. Lean holds the bookkeeping only.
