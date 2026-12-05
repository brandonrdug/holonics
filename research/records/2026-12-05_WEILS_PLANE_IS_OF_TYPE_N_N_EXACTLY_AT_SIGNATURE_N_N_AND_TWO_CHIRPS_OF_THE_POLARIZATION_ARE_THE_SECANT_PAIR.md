# Weil's plane is of type (n, n) exactly at signature (n, n), and two chirps of the polarization are the secant pair

[proved-standard in Lean, with one derivation marked; a thread of December 5, landmark 2 of the plan for the five statements]
Status: steps 2a and 2b (`HolonicsResearch/Hodge/WeilType`). Gate 4 passed; no `sorry`, no axiom.

## 1. The source, read December 5

Markman, *Cycles on abelian 2n-folds of Weil type from secant sheaves on abelian n-folds*, arXiv 2502.03415 v2 (June 2025), read
in its HTML at source:

- **Weil classes.** `K = ℚ(√−d)` acts on an abelian `2n`-fold `A`. The eigenspaces `W` and `W̄` of `√−d` each meet `H^{1,0}(A)` in
  an `n`-dimensional subspace. `⋀^{2n} W ⊕ ⋀^{2n} W̄` is a two-dimensional `Gal(K/ℚ)`-stable subspace of `H^{2n}(A, K)`, and its
  rational `(n, n)` classes are the Weil classes.
- **Spin.** For an abelian `n`-fold `X`, `V = H¹(X) ⊕ H¹(X̂)` has rank `4n`. The even and odd cohomology are the half-spin
  representations of `Spin(V)`. `w` is a pure spinor when the kernel of `V → S⁻, v ↦ v·w` is maximal isotropic. `exp(u)` for `u`
  a multiple of the polarization, defined over `K`, is a pure spinor, and its conjugate is the secant line's other point.
- **Secant sheaf.** A sheaf whose Chern character lies in a plane spanned by Hodge classes, where the line through the plane
  meets the spinor variety at two conjugate points over `K`.

The rest of the method follows. Orlov's equivalence carries a pair of secant sheaves to `X × X̂`. Semiregularity is extended to
twisted sheaves and proved for abelian varieties. The input is the genus-three curve in its Jacobian. These are stated in the
plan and not built here.

## 2. What is proved

| Step | Statement | Lean |
|---|---|---|
| Top power | Acting by `z` on `W^{1,0}` (dimension `a`) and by `z̄` on `W^{0,1}` (dimension `b`), the torus acts on the top power by its determinant `z^a·z̄^b`. | `torus_det` |
| Type is signature | `z^a·z̄^b = |z|^(2p)` for every `z ≠ 0` exactly when `a = b = p`. On the circle the reading is `z^(a−b)`, and `exp(πi/(a−b))` reads `−1`. | `type_pp_iff` |
| Weil's plane | The lines `⋀^{2n} W` (type `(a, b)`) and `⋀^{2n} W̄` (type `(b, a)`) are both of type `(p, p)` exactly when `a = b = p`. | `weil_plane_iff` |
| Graph | On `U ⊕ U*` with `⟨(x, ξ), (y, η)⟩ = ξ(y) + η(x)`, the graph of `B : U → U*` is isotropic exactly when `B` is alternating. It has dimension `dim U`, half of the whole. | `graph_isotropic_iff`, `finrank_graph`, `finrank_whole` |
| Secant pair | Two graphs meet only in zero exactly when `B − C` is injective, and then they split the whole. For `Θ` nondegenerate and `λ ≠ μ`, the graphs of `λΘ` and `μΘ` are transverse and complementary. | `graph_inf_eq_bot_iff`, `graph_sup_eq_top`, `secant_pair` |

So the Weil classes are Hodge classes at signature `(n, n)` and at no other signature. The step is Weil's, and the signature is
the whole of the condition.

## 3. The pure spinor is the chirp of the vacuum (derivation, not in Lean)

`V = U ⊕ U*` acts on forms `⋀•U*` by `(x, ξ)·φ = ι_x φ + ξ ∧ φ`. The vacuum `1` is killed by `U ⊕ 0`. For an alternating `B`,
viewed as `B ∈ ⋀²U*`, `ι_x` is an antiderivation and `B` is even, so `ι_x(B^k) = k·(ι_x B) ∧ B^(k−1)`. Hence
`(x, ξ)·exp(B) = (ξ + ι_x B) ∧ exp(B)`. Its part of degree one is `ξ + ι_x B`, so it vanishes exactly when `ξ = −ι_x B`. The
annihilator of `exp(B)` is the graph of `−B`, and by the table that graph is maximal isotropic, so `exp(B)` is a pure spinor.
Multiplying by `exp(B)` is tensoring by a line bundle with first Chern class `B`. On `V` it acts by the shear that fixes `U*` and
moves `x` to `x − ι_x B`. That is the ring's chirp, which fixes the clock and adds it to the shift (`Geometry/RingMoves`,
`chirp_shift`, `chirp_clock`). **So Markman's pure spinors `exp(λΘ)` are chirps of the vacuum,** and the secant line through
`exp(λΘ)` and `exp(λ̄Θ)` with `λ ∈ K ∖ ℚ` has, by `secant_pair`, annihilators that are transverse and split `V_K`. For `dim U ≥ 3`,
a sum of two pure spinors is pure only when their annihilators meet in dimension at least `dim U − 2` (Cartan and Chevalley,
cited from training). So for the threefold `X` of the sixfold case the line meets the spinor variety at these two points only.
That transversality is the secant condition, and it is where the two chirps of one polarization enter.

## 4. What it gives the landmark

2a is Weil's computation, with the signature as its exact condition. 2b gives the secant pair of the method as two chirps of the
polarization whose annihilators split `V`. Step 2c, reading the second paper's section 12 (dimension eight and up), stays out of
reach, because arXiv's PDF refused twice. The front stays 2d: a secant object on an abelian `n`-fold built from a curve in its
Jacobian, semiregular after a change in its class, first unknown at `n = 4`. Nothing here moves it. What stands is the frame in
which the object must sit: its Chern character lies on the secant line of two chirps of the polarization.

## Owners

- Lean: `lean/HolonicsResearch/Hodge/WeilType.lean`.
- Atlas: `hodge.weil-plane-is-type-n-n-at-signature-n-n`.
- Plan: landmark 2 (steps 2a, 2b) of the plan for the five statements (December 5).
