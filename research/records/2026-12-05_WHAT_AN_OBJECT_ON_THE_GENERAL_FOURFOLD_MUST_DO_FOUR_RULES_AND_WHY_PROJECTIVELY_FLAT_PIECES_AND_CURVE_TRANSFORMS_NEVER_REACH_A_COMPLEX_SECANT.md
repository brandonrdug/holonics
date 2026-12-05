# What an object on the general fourfold must do: four rules, and why projectively flat pieces and curve transforms never reach a complex secant

[derived; a thread of December 5, landmark 2 of the plan for the five statements; this thread now orders its own steps] Status:
the search for a secant object on the general principally polarized fourfold, stated as the rules a candidate must meet and the
families that cannot meet them. Receipt: `semihom_scan.py` with its output. Lean: `HolonicsResearch/Hodge/TermwiseKernel`,
`projectively_flat_root_real` and `curve_transform_on_a_double_root`. No proof of any case of the Hodge conjecture is claimed.

## 1. Markman's own fourfold objects are not a counterexample to the test

Markman's proof (arXiv 2502.03415) runs on genus-three Jacobians, where Abel–Jacobi curves follow every principally polarized
deformation (the genus-four record of this day). His fourfold objects, Example 8.2.3 and section 12 of 2509.23403, are examples
he leaves open: §12 ends with "It is yet to be checked if these secant objects satisfy the weaker criterion in Question 11.4".
So the termwise test rejecting them contradicts nothing. Our search is his Question 11.4 on the general fourfold.

## 2. The four rules

An object `F` on the general fourfold `X` carries Weil classes by Markman's method only if:

1. **Its character lies on a complex secant** of `exp(λΘ)`, `exp(λ̄Θ)`.
2. **It follows every principally polarized deformation** (all of `S²B`), so it is built from structures every such fourfold
   carries. A rigid surface fails here.
3. **It is two-term at every point.** A constant bivector acts on a minimal resolution of the germ by
   `Σ βⁱʲ (∂ᵢd)(∂ⱼd)`, and no homotopy reaches it, because the differentials vanish at the point. A two-term germ has no such
   term. The normalized Prym W₂ object failed here.
4. **The six bivector directions die**, and with distinct twists this splits summand by summand. Each summand `Lᵢ` needs
   `Ext²(M, Lᵢ) → Ext²(Lᵢ, Lᵢ) = H²(O)` onto, so it needs at least six joins. The top quotient `H⁰(⋀²N)` must reach the six
   Gauss sections. On every surface piece, the traceless remainder of the defect class must vanish; its alternating part is
   already the character. The rank-five object failed here.

## 3. Two families that never reach a complex secant

**Projectively flat pieces.** A projectively flat bundle of slope `μ` (a line bundle, or a simple semi-homogeneous bundle) acts
on the slice `β ⊗ (a, b, c)` by the scalar `(a + bμ + cμ²)·β`. Take a two-term complex of such bundles with no two summands alike.
Distinct slopes have cohomology in one degree only, and equal slopes with distinct twists have none. So `Ext²(F, F)` is one copy of
`H²(O)` per summand, and the spectral sequence has nothing that cancels the diagonal. On the secant `(N, −T, 1)`, every slope that
occurs must be a root of `x² − Tx + N`. A rational root forces `T² − 4N = (2μ − T)²` (`projectively_flat_root_real`). **The secant
is real.** This covers every ideal of a determinantal surface cut out by a matrix of theta functions. `Θ_a ∩ Θ_b` is the first
case, and its `T = −3`, `N = 2` has roots `−1` and `−2`. So a complex secant needs a summand that is not projectively flat: a sheaf
on a subvariety.

**Transforms of curve sheaves.** A sheaf on a curve has character `(0, 0, 0, c, χ)` with `c ≠ 0`, and its Fourier transform has
`(χ, −c, 0, 0, 0)`. On a secant the middle rows force `N = 0`, then `T = 0` (`curve_transform_on_a_double_root`). Both roots are
`0`, and any integer twist keeps them equal. Adding points or taking extensions changes only the rank. So **no object assembled
from curves on the Fourier side reaches a complex secant**, although such objects pass the pure bivector directions. Beauville's
degree-seven surface on its tangent is the first case.

## 4. Fractional slopes joined onto Beauville's surfaces

Objects `ker(W → O_S(E))` on Beauville's surfaces, where `W` mixes simple semi-homogeneous bundles (slopes `±1/2`, `−3/2`, `±1/3`,
`−2/3`, `−4/3`; ranks `16` and `81`) with up to three line bundles (slopes `1, 0, −1, −2`), and `E = aX + bH` with
`|a|, |b| ≤ 12`. **None of them lies on a complex secant** (receipt). The two remaining rows of the secant test are two
equations in `(a, b)`, and with fractional slopes they have almost no integer solutions. Once those rows hold, the `[S]`-exact
classes `O_S(2X)` and `O_S(2H − X)` are what made the line-bundle case land.

## 5. Where the search stands

Every family closed today fails one rule:

| Family | Fails |
|---|---|
| line-bundle and semi-homogeneous complexes (§3) | 1 |
| transforms of curve sheaves (§3) | 1 |
| rigid surfaces | 2 |
| normalized Prym W₂ object | 3 |
| Markman's partly joined arrangements | 4 |
| rank-one twists on Beauville's surfaces | 4 |
| rank five | 4 |
| line-bundle joins onto `Σ` | 4 |

What is left needs a summand that is a sheaf on a surface that moves with the fourfold, with a join space of six or more onto
`H²(O)`. That means surfaces with many canonical sections relative to the section class, joined by summands that are not line
bundles, or special restrictions on the Prym W₂ curve `Γ`.

## Limits

The projectively flat argument assumes a global two-term resolution with pairwise distinct summands. The local rule 3 does not
need it. The semi-homogeneous scan is numerical and bounded as stated. §5 summarizes this day's records and their own limits.
Rule 4's per-summand form assumes distinct twists.
