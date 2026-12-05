# The rank-five object dies on its joins, the Prym W₂ object dies at its cone point, and no join of line bundles onto a sheaf on the Prym W₂ survives

[derived; §1 and §2 are the Fable thread's arguments, checked here; §3 is a scan with exact second-pass counts; a thread of
December 5, landmark 2 of the plan for the five statements] Status: corrects the conclusions of
[the defect-class record](2026-12-05_THE_DEFECT_CLASS_IN_CLOSED_FORM_ITS_ALTERNATING_PART_IS_THE_CHARACTER_AND_ON_BEAUVILLES_SURFACE_ONLY_RANK_FIVE_SURVIVES_THE_COUNT.md)
§4–5 and of
[the Prym W₂ record](2026-12-05_ON_THE_GENERAL_FOURFOLD_THE_PRYM_ANALOGUE_OF_W2_CONTRACTS_A_GENUS_FIVE_CURVE_AND_ITS_NORMALIZED_IDEAL_LIES_ON_A_COMPLEX_SECANT_OVER_Q_SQRT_MINUS_FIFTEEN.md)
§4–5. Their counts and characters stand; both objects fail the six bivector directions. Receipt: `sigma_scan.py` with its output.
Lean: `HolonicsResearch/Hodge/TermwiseKernel`, the section on where the two objects fail. No proof of any case of the Hodge
conjecture is claimed.

## 1. The rank-five object dies on its joins

**The dictionary (the Fable thread's).** Let `N` be a line bundle of degree seven on the Abel–Prym curve, with
`R¹Φ(i_*N) = I_S(2Ξ)` on Beauville's degree-seven surface `S`. Let `ν : C̃^(2) → Σ = AP(C̃) + AP(C̃)` be the map of the Prym W₂
record. The transform takes Pontryagin products to tensor products, and the odd shift exchanges symmetric and alternating parts,
so

`Φ(ν_*N^(2)) = ⋀²(I_S(2Ξ))[−2] = i_*O_S(2H − X)[−2]`.

Checked here: `⋀²I_S = det N_S^∨`, so `⋀²(I_S(2Ξ)) = O_S(4H − K_S) = O_S(2H − X)`. The class `N^(2) = 7x` has `χ = 0`, and
`(7x − K/2)·H = 0`. `R¹ν_*N^(2) = 0` for general `N`, because `deg N^(2)|_Γ = 7`. On `C̃^(2)`, `χ(N^(2)(tH)) = 24t²`, which
matches `χ_S(H − X) = 24`, `χ_S(−X) = 96 = 2⁴·6` and `χ_S(−X − H) = 216 = 3⁴·(24/9)` (`mirror_chi`). So the "likely link" of the
Prym W₂ record §5 holds, with `L = N^(2)`.

**What it kills.**
- `H^k(S, O_S(H − X) ⊗ P) = H^(k−2)(C̃^(2), N^(2)(H) ⊗ P')`, so `h⁰ = h¹ = 0` for every `P` in `Pic⁰`. The join space of the
  `O(−Θ)` summand is `H⁰(H − X) = 0`. The numerical filter of the defect-class record §4 kept `H − X` because it is positive on
  `X` and `H`; it is not effective in any twist.
- `H⁰(O_S(2H − X) ⊗ P_a) = Ext²(k_a, ν_*N^(2))` is one-dimensional for `a` on `Σ` and zero off it, and the same holds for
  `O_S(2X)`.

**A sharper filter (the Fable thread's).** With distinct twists, `Ext²(W, W)` is diagonal. Each summand `L_i` must return
`n_i·β` for all six `β`, so `Ext²(M, L_i) → Ext²(L_i, L_i) = H²(O)`, `φ ↦ φ∘σ_i`, must be onto. Every summand needs a join
space of dimension six or more. The `P_a` have one, whose image is the line `⋀²T_aΣ`. **The rank-five object fails.**

## 2. The Prym W₂ object dies at its cone point

**The local test (the Fable thread's, checked).** In `Ext²(E, E)`, the `H²(O)` and `H¹(T)` parts of a direction die in
`H⁰(Ext²_sheaf)`, so only the bivector reaches that quotient. On a minimal free resolution of the germ at `p`, a constant
bivector acts by `c(β) = Σ βⁱʲ (∂ᵢd)(∂ⱼd)` at `p`. Every homotopy vanishes at `p` because the differentials do. So `c(β)(p)` must
be zero. A two-term germ has no such class, so the ideal of a Cohen–Macaulay surface passes this test everywhere. The calibrations
are the crossing results of December 5.

**At the cone point.** The graded model of `φ_*O_Y` at the origin is the section ring `S = ⊕ H⁰(C, Lⁿ)` of the Prym-canonical
curve, `L = K_C ⊗ η`, over `A = Sym H⁰(L)`. Its Hilbert series is `(1 + 2t + 5t²)/(1 − t)²`, with numerator
`1 + 2t² − 8t³ + 5t⁴` over `(1 − t)⁴`. No quadric holds the curve, because a curve of degree eight and genus five on a quadric has
type `(2, 6)` and is hyperelliptic. So `0 → A(−4)⁵ → A(−3)⁸ → A ⊕ A(−2)² → S`, and `E_P = [O_P → φ_*O_Y]` is locally
`O⁵ → O⁸ → O²` with linear maps `B(z)`, `A(z)`.

`d² = 0` makes `AᵢBⱼ` antisymmetric (`linear_strand_antisymmetric`), so `c(eᵢ ∧ eⱼ) = 2AᵢBⱼ`. Suppose every `AᵢBⱼ = 0`. Then
`A(z)` vanishes on the span of the images of the `Bⱼ`, which has dimension at least five. So `A(z)` has at most three live
columns, and its cokernel `φ_*O_Y/O_S'` has support of dimension two. But that cokernel has finite length. So **some bivector is
blocked at the cone point, and `E_P` fails.**

The two extra quadratic functions, dual to the tangent space of the Prym fibre, are what put `E_P` on the secant: the ideal of
the image, `(1, 0, −4, 14, −31)`, is on no secant (`prym_w2_image_off_secant`). The same two functions make the germ three-term.
The Fable thread's count, not checked here, gives at most three of the six directions passing.

## 3. Joins of line bundles onto a sheaf on Σ: none survives

The rule the Fable thread draws from §2 is that a candidate must be two-term at every point. On `Σ` that means an object
`[W → φ_*L]` with `W = ⊕ O(−mᵢΘ) ⊗ P_(aᵢ)`, onto everywhere including the cone point, and with each summand having six joins.

**Setup (receipt `sigma_scan.py`).** On `Y = C̃^(2)` the Néron–Severi group of a general cover is spanned by `x`, `θ̃` and
`D₀ = Γ`, with `x² = 1`, `x·θ̃ = 9`, `θ̃² = 72`, `D₀² = −8`, `D₀·x = 1`, `D₀·θ̃ = 10`, `H = θ̃ − 2x + D₀` and `K = θ̃ + 6x`.
Because `φ_*(L + D₀) = φ_*L` whenever `L·D₀ ≤ 12` and `L|_Γ` is general, each sheaf is counted once, at its reflexive
representative with `L·D₀ ∈ [5, 12]`. There `R¹φ_*L = 0` and
`ch φ_*L = (0, 0, 4, (L·H − 56)/4, χ(L))`. The joins of a summand are `h⁰(K − L − mᵢH − aᵢ)`. Generation at the cone point needs
rank at least `h⁰(L|_Γ) = L·D₀ − 4`.

**First pass** (`r ≤ 10`, `mᵢ ≤ 4`, `|α| ≤ 30`, `|β| ≤ 4`): 21 objects lie on complex secants. Six pass the numerical filters:
section classes nonnegative on `x` and `H`, joins at least six by an upper bound from restriction to the curves `x_p`, and the
rank bound.

**Second pass, exact.** All six die:

- `P_a₁ ⊕ P_a₂ → φ_*(15x − θ̃)`, `ch = (2, 0, −4, 0, 8)` on `x² + 2`: the two sections meet in `L² = 27` points, so the map is not
  onto (`sigma_rank_two_survivor`).
- Two rows (over `ℚ(√−7)` and `ℚ(√−39)`) have a `P_a` summand whose class has `M·x = 0` with `x` ample, so it has no section.
  The `ℚ(√−7)` row has the character `(5, −4, 0, 8, −20)` of the dead rank-five object, now supported on `Σ`.
- In the other four rows the `O(−Θ)` summands have join class `K − L − H` in the span of `x` and `θ̃`: `7x`, `θ̃ − 3x`, `5x`,
  `4x`, `θ̃ − 2x`. A bundle of class `αx` is `N_α^(2)`, with sections `Sym² H⁰(N_α)`. A bundle of class `αx + θ̃` is
  `N_(α+10)^(2)(−δ/2)`, with sections `⋀² H⁰(N_(α+10))`. For a general twist every degree here is at most 8 on a curve of genus
  nine, so `H⁰(N) = 0` and **the joins are zero**.

So within these bounds, with `L|_Γ` general, no object of this shape on `Σ` passes. Special restrictions to `Γ` (a theta
characteristic, the trivial bundle of `E_P`) change both `R¹` and the generators at the cone point. They are not scanned.

## 4. Next

The Fable thread orders the next step. What is left on `Σ` is special restrictions to `Γ`, and summands that are not line
bundles. Off `Σ`, the two-term rule applies to every candidate.

## Limits

§1 and §2 are the Fable thread's arguments. Here they are checked by hand and by its script, and the recurrence of
`(5, −4, 0, 8, −20)` on `Σ` is observed here. The local test of §2 runs on the graded model. The germ agrees with the cone only to first order, because
Grauert's criterion fails when `H¹(O_Γ) ≠ 0`. The linear parts survive, so `c ≠ 0` holds whenever the germ's Betti numbers
equal the cone's. "At most three of six" is not checked. The scan assumes `NS(Y)` is spanned by `x`, `θ̃` and `D₀` (rank three
for a general cover). It also assumes `L|_Γ` general, distinct twists `aᵢ`, and that surjectivity is needed at every point.
Its bounds are stated, its first pass uses upper bounds, and its second pass uses exact counts only for classes in the span of
`x` and `θ̃`.
