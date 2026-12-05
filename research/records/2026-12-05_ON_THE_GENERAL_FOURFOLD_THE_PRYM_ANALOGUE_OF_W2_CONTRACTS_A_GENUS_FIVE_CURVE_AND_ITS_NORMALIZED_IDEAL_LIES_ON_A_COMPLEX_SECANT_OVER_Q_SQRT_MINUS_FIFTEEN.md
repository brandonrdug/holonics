# On the general fourfold the Prym analogue of W₂ contracts a genus-five curve, and its normalized ideal lies on a complex secant over ℚ(√−15)

[derived, with the intersection numbers and the character in Lean and in exact arithmetic; a thread of December 5, landmark 2
of the plan for the five statements] Status: the first object on the general principally polarized fourfold whose character
lies on a complex secant and which follows every principally polarized deformation. It is a single surface, singular at one
point, and it is the window candidate `(w, χ) = (4, 33)` of
[the single-surface record](2026-12-05_A_SURFACE_NOT_CUT_OUT_BY_DIVISORS_AT_TRACE_ZERO_ONLY_A_BALL_QUOTIENT_OF_CLASS_THETA_SQUARED_IS_LEFT_AND_W2_TRANSLATES_GLUED_ALONG_CURVES_KEEP_TWO_POINTS_PER_PAIR.md).
Whether it passes the six bivector directions is not decided here. Receipt: `prym_w2.py` with its output. Lean:
`HolonicsResearch/Hodge/TermwiseKernel`, the section on the Prym analogue of `W₂`. No proof of any case of the Hodge conjecture
is claimed.

## 1. The surface

Let `π : C̃ → C` be an étale double cover of a curve of genus five, with involution `ι` and 2-torsion class `η`, and let
`P` be its Prym fourfold with principal polarization `Ξ`. The Prym map is dominant onto the moduli of principally polarized
fourfolds (cited from training), so `P` is the general fourfold. Let `AP(p) = p − ιp` be the Abel–Prym map and

`φ : Y = C̃^(2) → P`, `p + q ↦ AP(p) + AP(q)`, with image `S'`.

This is the Prym analogue of `W₂ = C^(2) ⊂ J(C)`. Because `AP(ιp) = −AP(p)`, **the curve `Γ = {p + ιp} ≅ C` of genus five is
contracted to the origin**. Away from `Γ`, a second preimage would be a linear equivalence `p + q + ιp' + ιq' ∼ p' + q' + ιp + ιq`
between distinct divisors of degree four, which needs a `g¹₄` on `C̃`. For a general cover there is none, so `φ` is birational
onto `S'`.

## 2. The numbers

Work on `C̃ × C̃` (genus `9`), which covers `Y` twice, branched along the diagonal. Use the classes `F₁, F₂` (fibres), `Δ` and the
graph `Γ_ι` of the involution, with `Δ² = Γ_ι² = −16` and `Δ·Γ_ι = 0` because `ι` has no fixed point.

- `deg AP^*Ξ = 8`. The endomorphism `1 − ι` has `(1 − ι)'(1 − ι) = 2 − 2ι`, and `tr(ι | H¹(C̃)) = 2` by Lefschetz. So
  `deg AP^*Θ_J = ½·(36 − 4) = 16`, and `Θ_J|_P = 2Ξ` (receipt §1).
- The mixed part of the pulled-back polarization is the correspondence of `1 − ι`, with the sign of the Jacobian case
  (`π^*θ = g(F₁ + F₂) − (Δ − F₁ − F₂)` on `C^(2)`). So `π^*H = 8F₁ + 8F₂ − Δ + Γ_ι`. Two independent checks confirm it. The
  contraction forces `H·Γ = 0`, which fixes the ratio `8 : 1`. The same form at genus four returns `W₂`'s numbers.
- `π^*K_Y = K_(C̃×C̃) − Δ = 16F₁ + 16F₂ − Δ`.

On `Y`: **`H² = 48`, so `w = 4`; `H·Γ = 0`; `K·H = 112`, so `κ = 14/3`; `Γ² = −8`**; `χ(O_Y) = 28`, `q(Y) = 9`
(`prym_w2_numbers`). The calibration on `W₂` of genus four (`w = 1`, `κ = 2/3`, `χ = 3`) gives `(1, 0, −1, 2, −3)` on `(x + 1)²`,
the tangent that the Fable thread's Fourier–Mukai reading predicts (receipt §2).

## 3. The contracted curve adds five points

The normal bundle of `Γ_ι` in `C̃ × C̃` is identified with the tangent bundle of `C̃` by `(a, b) ↦ b − dι(a)`. The swap that
`Y` divides by acts on it as `−dι`, the natural action with a sign. So it descends to

**`N_(Γ/Y) = T_C ⊗ η`**, of degree `−8`.

The conormal sections confirm this. The four coordinates of `T₀P` vanish on `Γ` and give sections of `K_C ⊗ η`, and
`T₀^*P = H⁰(K_C ⊗ η)` is four-dimensional. The tangent cone of `S'` at the origin is the cone over the Prym-canonical curve, of
degree eight in `ℙ³`. Since `H¹(Γ, N^(−n)) = H¹(K_C^n ⊗ η^n)` vanishes for every `n ≥ 1` (for `n = 1` it is `H⁰(η)^* = 0`), the
restriction `H¹(O_(nΓ)) → H¹(O_Γ)` is an isomorphism at every order. By the theorem on formal functions **`R¹φ_*O_Y` is a point
of length `h¹(O_C) = 5`**. Without the twist by `η` it would be six.

The Prym-canonical curve is not quadratically normal (`h⁰(O_(ℙ³)(2)) = 10 < 12 = h⁰(K_C²)`), so `S'` is not normal at the origin.
The natural object is Markman's shape, the structure sheaf of the normalization: `E_P = [O_P → φ_*O_Y]`.

## 4. The character lies on a complex secant

Two independent routes give `ch(Rφ_*O_Y) = (0, 0, 4, −14, 28)` (receipt §3). The first is Grothendieck–Riemann–Roch,
`[S'] − φ_*K_Y/2 + χ(O_Y)·pt`. The second is Fourier–Mukai. The transform of the Abel–Prym curve's structure sheaf is a bundle `V`
with `ch V = 8 + 2Θ`, from the class `2Θ³/3!` (Welters, cited from training) and `χ = −8`. The transform turns the Pontryagin
square into the tensor square, and `C̃^(2)` takes its alternating part: `ch ⋀²V = 28 + 14Θ + 2Θ²`, whose transform back is the
same vector (`prym_w2_alternating_square`). Adding the five points:

**`ch E_P = (1, 0, −4, 14, −33)`, on `T = −7/2`, `N = 4`, that is `2x² + 7x + 8`, with roots `(−7 ± √−15)/4`**
(`prym_w2_on_secant`).

The norm row holds only with the five points: `(1, 0, −4, 14, −28)` is on no secant, and six points would miss it too. The trace
`T = −3κ/w = −7/2` is the one the defect class's alternating part fixes on a smooth surface
([the defect-class record](2026-12-05_THE_DEFECT_CLASS_IN_CLOSED_FORM_ITS_ALTERNATING_PART_IS_THE_CHARACTER_AND_ON_BEAUVILLES_SURFACE_ONLY_RANK_FIVE_SURVIVES_THE_COUNT.md)
§2). The numbers `(w, χ) = (4, 33)` are the window candidate exactly: `33 = 9κ²/w − w²` and `16 ≤ 33 < 48`.

**It follows every principally polarized deformation.** `S'` is built from `(C, η)`, and every nearby fourfold is the Prym of a
nearby cover, so the surface deforms with `P` along all of `S²B`. That is the filter the ball quotient failed.

## 5. The rank-five object's transform probably lives on the same surface

On Beauville's degree-seven surface `S ⊂ P`, the divisors `X_p + X_q ≡ 2X` (`p, q ∈ C̃`) satisfy `X_p + X_(ιp) ∼ 2X = f^*ℓ`. So
`p ↦ X_p − X` is a class restricted from `P̂ ≅ P` (it comes from `J(C̃)` through the Albanese map of `S`), and it is the
Abel–Prym map up to translation. The jump locus of `O_S(2X) ⊗ P_ξ` contains
`AP(C̃) + AP(C̃) = S'`. The transform of `i_*O_S(2X)` has class `[S] = 2Θ² = [S']`. So the transform of the rank-five object of the
defect-class record §4, `e^Θ − [S'] + 4·pt`, is most likely `[O(Θ) → φ_*L]` plus four points, with `L` on `Y`,
`c₁(L)·H = K·H/2 = 56` and `χ = 0`. If so, the `(4, 20)` and `(4, 33)` candidates are two sheaves on one surface. This is the next
computation, not a result.

## 6. Next

1. **The six bivector directions on `E_P`.** On the smooth part, the alternating part of the defect class is satisfied by §4;
   the traceless remainder is the test. At the origin, the local computation is on the cone over the Prym-canonical curve. On the
   Fourier side the object has character `(33, 14, 4, 0, −1)`, the kernel of `⋀²V ⊕ O⁵ → k(0)`, and the transform swaps the
   bivector directions with `H²(O)`.
2. The transform of `i_*O_S(2X)` on the degree-seven surface, as a sheaf on `S'` (§5).

## Limits

Cited from training: the dominance of the Prym map, the Abel–Prym class `2Θ³/3!` (Welters), the Rosati trace formula for the
degree of a pulled-back polarization, Grothendieck–Riemann–Roch, the theorem on formal functions, and the Fourier transform of
Pontryagin products. That a general cover's `C̃` has no `g¹₄` is assumed, and with it the birationality of `φ` and that `Γ` is the
only contracted curve. The sign of the swap on the normal bundle is derived here, and the four conormal sections are a
consistency check on it, not an independent proof. The non-normality at the origin is read off the tangent cone. The six
bivector directions are not computed. Lean holds the intersection arithmetic and the character only.
