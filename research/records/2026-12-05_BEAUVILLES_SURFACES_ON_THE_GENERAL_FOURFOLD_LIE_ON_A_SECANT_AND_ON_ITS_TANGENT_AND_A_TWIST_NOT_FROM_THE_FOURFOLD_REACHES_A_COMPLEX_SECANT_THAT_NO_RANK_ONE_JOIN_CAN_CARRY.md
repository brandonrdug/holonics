# Beauville's surfaces on the general fourfold lie on a secant and on its tangent, and a twist not from the fourfold reaches a complex secant that no rank-one join can carry

[derived, with Beauville's class formula read at source, standard curve and surface theory cited from training, and the
arithmetic in Lean; a thread of December 5, landmark 2 of the plan for the five statements] Status: the existence step that
[the record on a single surface](2026-12-05_A_SURFACE_NOT_CUT_OUT_BY_DIVISORS_AT_TRACE_ZERO_ONLY_A_BALL_QUOTIENT_OF_CLASS_THETA_SQUARED_IS_LEFT_AND_W2_TRANSLATES_GLUED_ALONG_CURVES_KEEP_TWO_POINTS_PER_PAIR.md)
§5 left open. Receipt: `prym_surfaces.py` with its output. Lean: `HolonicsResearch/Hodge/TermwiseKernel`, the section on
Beauville's special surfaces. No proof of any case of the Hodge conjecture is claimed.

## 1. What a surface must do before its numbers matter

The object has to follow every principally polarized deformation: all of `S²B` must lie in `ker ev_F`
([the genus-four record](2026-12-05_AT_GENUS_FOUR_THE_NUMBERS_PASS_ON_EVERY_SECANT_LINE_AND_THE_ABEL_JACOBI_OBJECTS_FAIL_MARKMANS_KERNEL_EQUALITY_IN_THE_ONE_DIRECTION_OFF_THE_JACOBIAN_LOCUS.md)
§3). For a single smooth surface the obstruction along `ν ∈ S²B` is the image of `ν` in `H¹(N_S)`, through
`H¹(T_S) → H¹(T_X|_S) → H¹(N_S)`. The surface generates `X`, so `H¹(O_X) → H¹(O_S)` is injective and `H¹(T_X) → H¹(T_X|_S)` is
injective. So:

- **A rigid surface follows no direction.** A compact ball quotient has `H¹(T_S) = 0` (Calabi–Vesentini, cited from training).
  The trace-zero candidate of the single-surface record (`w = 2`, `χ = 4`, `K² = 36`) is a ball quotient, so it fails all ten
  directions of `S²B`. **Trace zero is empty.** The Fable thread reached the same filter independently.
- **The surface must exist on the general principally polarized fourfold.** Up to countably many choices `X` is a quotient of
  `Alb(S)`, so `S` must move in a family of at least ten moduli whose abelian varieties fill the moduli space.

The Fable thread adds a second filter, checked here on the surface of §4. If `q(S) = 4` and `c₁(K_S)` lifts to
`H¹(Ω_X|_S) = H^(1,1)(X)`, then hard Lefschetz with `i_*K = κΘ³` gives `K ≡ (2κ/w)·Θ|_S`, which is a real secant. So a surface on a
complex secant has a canonical class that does not come from `X`: it is not subcanonical, and it is not the zero locus of a
rank-two bundle.

## 2. Beauville's special surfaces exist on the general fourfold

The general principally polarized fourfold is the Prym variety `P` of an étale double cover `π : C̃ → C` of a curve of genus
five. Izadi's survey (arXiv math/0103213, read at source) states that every principally polarized variety of dimension at most
four is a Prym in Beauville's sense. That the Prym map from the double covers of genus-five curves is dominant is cited from
training. For a complete `g^r_d` `|L|` on `C`, Beauville (Compositio 45, 1982, read at source) takes
`S = Nm⁻¹|L| ⊂ C̃^(d)`. It has two components, and he maps each to a translate of `P` by `D̃ ↦ O(D̃)`. His Theorem 1: for
`d > 2r` each image has class `2^(d−2r−1)·ξ^c/c!`, with `c = g − 1 − r`. The map from a component to its image is birational,
and it is an isomorphism when `h⁰(D̃) = 1` for every `D̃` in it.

On a curve of genus five there are two kinds of complete nets (`r = 2`):

- **`d = 6`:** `|K_C − p − q|`, a two-parameter family. The image has class `ξ²`, so `w = 2`.
- **`d = 7`:** every non-special `L` of degree seven, a five-parameter family. The image has class `2ξ²`, so `w = 4`.

Both families move with the Prym structure, so these surfaces follow every direction of `S²B` at a general point.

## 3. The canonical class and the theta class on `S`

Write `x̃` and `θ̃` for the usual classes on `C̃^(d)`. Put `X = x̃|_S` and `H = ξ|_S`. Let `f : S → |L| = ℙ²` be the norm, of
degree `2^(d−1)` on one component, and let `ℓ` be a line.

- `K_(C^(d)) = (g − d − 1)x + θ`, and on `|L|` we have `x = ℓ` and `θ = 0` (`|L|` is a fiber of the Abel map). So
  `det N_(|L|/C^(d)) = (d − g − 2)ℓ`.
- The norm is finite and flat, so `N_S = f*N_|L|`. Also `f*ℓ = (x̃_p̃ + x̃_ιp̃)|_S ≡ 2X`. With `g̃ = 2g − 1`:
  **`K_S = (d − 6)·X + θ̃|_S`**, for every genus.
- `(1 − ι)*ξ ≡ 2Θ̃ − Nm*Θ_C` on `J(C̃)` (pull back through `J(C) × P → J(C̃)`). The map `D̃ ↦ D̃ − ιD̃` is twice
  Beauville's map up to translation. So **`H = θ̃|_S / 2`**, and `K_S = (d − 6)X + 2H`.
- Check, on the trigonal case (Recillas): this gives `deg K = 2g − 4` on a curve of genus `g − 1`, which is right. Using
  `D̃ ↦ D̃ − ιD̃` without the factor two fails that check. Check, on the Abel–Prym curve: `ξ`-degree `2(g − 1)`, which is right.

## 4. The numbers, from the cover of the plane (receipt)

`f` is branched over the dual curve `Č` of the plane model, which has `δ = (d − 1)(d − 2)/2 − 5` nodes. Plücker's formulas give
the degree of `Č`, its cusps (the flexes) and its nodes (the bitangents). The points of one component over a general point of
`Č`, over a node and over a cusp are counted from the local lifts `x̃, ιx̃`, and their parity. Hurwitz gives `K·f*ℓ`, and with
`K = (d − 6)X + 2H` that gives `H·X`.

| | `d = 6` | `d = 7` |
|---|---|---|
| degree of `f`, nodes of the model, degree of `Č`, flexes, bitangents | 32, 5, 20, 42, 124 | 64, 10, 22, 45, 160 |
| points over a general point / node / cusp of `Č` | 24 / 18 / 16 | 48 / 36 / 32 |
| `e(S)` | 72 | 240 |
| `X², X·H, H²` | 8, 16, 24 | 16, 32, 48 |
| `K²`, `K·H`, `χ(O_S)` | 96, 48, 14 | 336, 128, 48 |
| `K² − e` against `[S]² = 6w²` | 24 = 24 | 96 = 96 |

The last row is an independent check. `e` comes from the cover, `K²` from the canonical class, and their difference is the
self-intersection of the image. The double point class is zero, so the image is embedded. `χ` comes out an integer in both
cases.

- **`d = 6` has the numbers of `Θ_a ∩ Θ_b`** (`K = 2H`, `χ = 14`, `e = 72`; Krämer's values). The Fable thread identifies the
  two components with `Ξ_a ∩ Ξ_b` by parity (`144 = 2·72`). `ch(I_S) = 2e^(−Θ) − e^(−2Θ)`, the real secant with roots `−1, −2`.
- **`d = 7` is a smooth surface on the general fourfold whose canonical class does not come from the fourfold.** Hodge index
  is strict (`X²H² = 768 < 1024 = (X·H)²`), so `X` is not proportional to `H`, and `X` does not lift to `H^(1,1)(P)`: if it did,
  hard Lefschetz with `i_*X = (4/3)Θ³` would force `X ∝ H`. So the filter of §1 passes. Its character is
  **`ch(I_S) = (1, 0, −4, 16, −48) = (1 + 2Θ)·e^(−2Θ)`: it lies on the tangent line to `λ ↦ e^(λΘ)` at `λ = −2`**, with discriminant
  zero and `χ = 3w²` (`prym_seven_numbers`). This is the edge of the window `w² ≤ χ < 3w²`, between real and complex.

## 5. A twist by a class not from the fourfold reaches a complex secant

`S` carries `X`, which no line bundle of `P` restricts to. So take `F_E = [O_P → i_*O_S(E)]`, with `E = aX + bH` and the map given
by a section `s` of `O_S(E)`. This is the shape of Markman's §12 object, `[O_X → ν_*O_Z̃]`. By Grothendieck–Riemann–Roch on the
general fourfold (`H⁶` Hodge is `ℚΘ³`), the character is fixed by `i_*E`, `E²` and `E·K`. The secant condition is a conic in
`(a, b)` (`prym_six_twist_on_secant_iff`, `prym_seven_twist_on_secant_iff`). Its integer points are four on each ellipse
(`prym_six_twists`, `prym_seven_twists`):

- **`d = 6`, `E = 2X`:** `ch = (1, 0, −2, −2, 2)` on **`x² − x + 2`, over `ℚ(√−7)`** (`prym_six_seven`). Its Grothendieck dual
  `K − E = −2X + 2H` gives `x² + x + 2`. The other two points are `E = 0` and `E = K`, both real.
- **`d = 7`, `E = 3X`:** `ch = (1, 0, −4, −8, 0)` on **`x² − 2x + 4`, roots `1 ± √−3`, over `ℚ(√−3)`** (`prym_seven_eisenstein`).
  Its dual is `−2X + 2H`. The other two points are tangents.

`3X` is effective (three translates of `x̃`), and the line bundle and its section move with the family, so `F_E` follows every
direction of `S²B` at a general point. It has no isolated piece. **This is the first object in the chain that is on a complex
secant, follows every principally polarized deformation, and has no crossing.**

## 6. No rank-one join can carry the twist

The six directions `β ⊗ (N, −T, 1)` have bivector coefficient `c = 1`. In the termwise criterion
([the genus-three record](2026-12-05_AT_GENUS_THREE_THE_LINE_BUNDLES_OBSTRUCTION_LEAVES_THROUGH_EACH_CURVE_AND_TORELLI_FIXES_THE_SECANT_AT_GENUS_FOUR_ONLY_SURFACES_CAN_TAKE_IT.md)
§1), the top quotient of `Ext²(M, M)`, with `M = i_*O_S(E)`, is `H⁰(⋀²N_S) = H⁰(K_S)`. There the bivector leaves
`r(β)`, the image of `β` under `⋀²(T_X|_S → N_S)`. The only thing that reaches that quotient is the join `φ ↦ δ∘φ` from
`Ext²(M, O) = H⁰(K_S − E)`. With `δ` given by `s`, that join is multiplication by `s`. So a direction dies only if
**`r(β) ∈ s·H⁰(K_S − E)`, that is, `r(β)` vanishes on `Σ = div s`**. The six sections `r(β)` are the Plücker coordinates of the
Gauss map `S → G(2, 4)`, which is a morphism, so they have no common zero. At a point of `Σ` some `r(β)` is not zero. **Every
`[O_X → i_*O_S(E)]` with `E` not trivial loses at least one of the six directions.** The directions it can keep are those
whose Plücker hyperplane contains the Gauss image of `Σ`. Untwisted (`s = 1`) the join is the identity, as before. This holds for
every smooth surface in every abelian fourfold, not only for Beauville's.

The way out is a join of higher rank. Take `W → i_*O_S(E)` onto, with `W` built from `X`, for example `O(−mΘ)^(⊕r)` with
sections `s₁, …, s_r` of `E + mH` that have no common zero. The top condition becomes `r(β) ∈ Σ sᵢ·H⁰(K − E − mH)`, which a
large enough `r` can meet. The rank enters the character, `ch = r·e^(−mΘ) − ch(O_S(E))`, so the secant has to be found again.
The Fable thread reached "the object must leave rank one" by another road (filter B with a guessed closed form for the defect).

## 7. Next

1. The defect class `[D₀(β)]` in `H¹(N_S)` in closed form on a smooth surface, from the local Koszul model (the Fable thread's
   order). It decides whether passing forces `K` to lift, and so whether a smooth surface with `q = 4` can pass at all.
2. On the `d = 7` surface: the rank-`r` joins `O(−mΘ)^(⊕r) → O_S(E)` whose characters lie on complex secants, and whether the
   multiplication map `⊕ H⁰(E + mH) ⊗ H⁰(K − E − mH) → H⁰(K)` contains the six Gauss sections.
3. Why both of Beauville's surfaces land on the secant family untwisted, one on a secant and one on a tangent. The single-surface
   condition is one equation in `(w, κ, χ)`, and products of curves miss it. A structural reason, probably the symmetric
   product, would give the characters of every special subvariety at once.

## Limits

Beauville's class formula and his birationality statement are read at source. The dominance of the Prym map onto the moduli
of fourfolds, `K` of symmetric products, Plücker's formulas, the double point formula, Calabi–Vesentini rigidity and the
Gauss map of a subvariety of an abelian variety are cited from training. The local counts over the dual curve assume a general
net: a nodal plane model with ordinary flexes and bitangents, and no `D̃` with `h⁰(D̃) ≥ 2` (for `d = 7` a dimension count
gives `3 + 4 − 9 < 0`). The zero double-point class is read as an embedding. A curve contracted by the map would need a separate
argument. The top-quotient argument uses the filtration of the termwise criterion as stated in the genus-three record. The
defect classes of these surfaces in `H¹(N_S)` are not computed. Lean holds the arithmetic only.
