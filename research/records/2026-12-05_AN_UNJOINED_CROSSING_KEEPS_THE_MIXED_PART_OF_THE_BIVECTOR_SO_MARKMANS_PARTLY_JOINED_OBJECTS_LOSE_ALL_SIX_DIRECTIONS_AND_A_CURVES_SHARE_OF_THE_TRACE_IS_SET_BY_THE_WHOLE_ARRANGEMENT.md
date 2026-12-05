# An unjoined crossing keeps the mixed part of the bivector, so Markman's partly joined objects lose all six directions, and a curve's share of the trace is set by the whole arrangement

[derived from sources read at source, with a receipt in exact arithmetic and the bookkeeping in Lean; a thread of December 5,
landmark 2 of the plan for the five statements] Status: the local check the Fable thread ordered at 13:46Z (its items 1 and 2),
on top of [the termwise criterion](2026-12-05_AT_GENUS_THREE_THE_LINE_BUNDLES_OBSTRUCTION_LEAVES_THROUGH_EACH_CURVE_AND_TORELLI_FIXES_THE_SECANT_AT_GENUS_FOUR_ONLY_SURFACES_CAN_TAKE_IT.md).
Objects as there: `F = I_Z(kΘ)` on an abelian fourfold, the six directions `⋀²B·(N, −T, 1)` of a secant line, Markman's Example
8.2.3 (arXiv 2502.03415 v2) and §12 (arXiv 2509.23403 v2). Receipt: `crossings.py` with its output. Lean:
`HolonicsResearch/Hodge/TermwiseKernel` (the section on unjoined crossings). No proof of any case of the Hodge conjecture is
claimed.

## 1. One crossing, locally

Two smooth surfaces `Z₁, Z₂` in a fourfold `X` meet transversally at an isolated point `p`, so `T_pX = T₁ ⊕ T₂`. If the crossing
is left unjoined (not normalized), the union has `0 → O_Z → O_(Z₁) ⊕ O_(Z₂) → O_p → 0`, and `I_Z(kΘ)` has a point piece `O_p[−2]`
beside its two surface pieces. On that piece the secant direction acts by `c·β|_p ∈ ⋀²T_pX`, with `c = 1` on the secant (the
`H²(O)` and `H¹(T)` copies act as zero on a point). Something next to it has to take it.

- **The line bundle takes nothing.** `Ext^q(O_p, O_X)` lives in degree four only, so `Ext³(O_p, O_X) = 0`, as for an isolated
  point.
- **Each sheet takes its own plane.** `Ext^q_X(k(p), O_(Zᵢ)) = ⋀^(q−2)N_p ⊗ ⋀²T_pZᵢ`, of dimensions 1, 2, 1 in degrees 2, 3, 4
  (receipt, item 1: the Koszul cohomology of `x₁, …, x₄` on `k[x₁, x₂]`). The degree-two class is `e₁ ∧ e₂` with constant
  coefficient. In `Ext²(k(p), k(p)) = ⋀²T_pX` it is `⋀²T_pZᵢ`.

So the sheets reach `⋀²T₁ ⊕ ⋀²T₂`, two of the six dimensions. **The mixed part of `β|_p`, in `T₁ ⊗ T₂` (four dimensions), has
nothing to take it.** A bivector passes an unjoined crossing only if it has no mixed part there (`isolated_piece`, with `F1` the
sheets' reach).

## 2. Two crossings leave no direction, and what that removes

`β` is constant on the abelian variety, and the splitting `T₁ ⊕ T₂` moves from crossing to crossing. For two crossings in
general position the planes `⋀²T₁ ⊕ ⋀²T₂` and `⋀²T₁′ ⊕ ⋀²T₂′` meet only in zero. The receipt checks five random frames (item 2).
Lean checks one witness of determinant 2 (`two_crossings_leave_no_direction`). **So two unjoined crossings in general position
remove all six directions.**

- **Markman's other object of Example 8.2.3**, `[O_X → ν_*O_Z̃](Θ)`: `d + 1` translates of `W₂`. Each pair meets in six points,
  four of them joined, so two per pair are left, `d(d + 1)` in all. **It loses all six.** With `F_d` (isolated points, the
  earlier record), both objects of Example 8.2.3 lose all six.
- **The §12 object**, the cycle of `n = (d + 9)/2` surfaces `Dᵢ ∩ D_(i+1)`. On its secant the fourth character fixes how many
  of the `(d + 9)(3d − 3)` isolated crossings are joined: `(d + 9)(2d − 1)`. That leaves `(d + 9)(d − 2)` unjoined (12 at
  `d = 3`, 42 at `d = 5`, 476 at `d = 19`; receipt, item 3). **It loses all six for every `d ≥ 3`.** At `n = 5` (`d = 1`) the
  cycle has no isolated crossings and the count asks for 10 joins, so it is off its secant.
- **Joining every crossing takes the cycle off its secant.** Joined crossings `8n² − 38n` equal to all crossings `12n² − 60n`
  needs `n = 11/2`.

So no cycle of theta translates, joined or not, passes. The §12 object fails the criterion of Question 11.4 (2509.23403 §11.4,
as the genus-four record reads it) in all six directions.

## 3. Calibration on two arrangements resolved by line bundles

**The 4-cycle** `I = (x₁x₃, x₂x₄)` has surfaces `S₁₂, S₂₃, S₃₄, S₄₁`. Adjacent ones meet in four curves. Opposite ones meet in the
24 points `D₁D₂D₃D₄`, and the four triples and the quadruple are those same points: `−2 + 4 − 1 = +1` copy. Inclusion and
exclusion, `4u² − 4u³ + u⁴` with `u = 1 − e^(−Θ)`, gives `ch(I_Z) = (1, 0, −8, 48, −224)`, as the Koszul resolution
`O(−4) → O(−2)²` does. A first count left out the points and read `−200`. The secant is `(8, 6, 1)`: `T = −6`, `N = 8`, and the
third recursion holds. **The chain of three** `D₁D₂ ∪ D₂D₃ ∪ D₃D₄` gives `3u² − 2u³ − u⁴ + u⁴`, the same as Hilbert–Burch
`O(−3)² → O(−2)³`: `(1, 0, −6, 30, −114)`, secant `(6, 5, 1)` (`four_cycle_secant`, `chain_of_three_secant`).

Both resolutions have length one. Between line bundles of different classes, or of one class and different translates,
`Ext^q` vanishes for `0 < q < 4`. So no `Ext` in degrees one to three joins distinct terms, `Ext²(F, F)` is the diagonal
`⊕ H²(O)`, and the six directions die exactly when every class of the resolution is a root of `x² − Tx + N`. Two distinct rational
classes fix `T = k₁ + k₂` and `N = k₁k₂`, with `T² − 4N = (k₁ − k₂)² > 0` (`two_classes_fix_a_real_secant`). **An arrangement
whose ideal has a length-one resolution by line bundles lands only on a real secant, never on a complex one.** Such an
arrangement is Cohen–Macaulay, so it has no unjoined isolated crossings. The pair `D₁D₂ ∪ D₃D₄`, which has 24 of them, has a
resolution of length two with three classes `−2, −3, −4`, which no quadratic holds. That agrees with §2, but it is not a
second proof: at length two `Hom(O(−4), O(−2))` enters `Ext²`, and the diagonal reading no longer applies.

## 4. The curves' share of the trace

A theta arrangement (surfaces `DᵢDⱼ`, curves `DᵢDⱼD_k`, points only in degree four) has `s₁ = 0`, `s₂ = −2n_S` and
`s₃ = 6n_S + 6n_C`. The Hankel row gives `T = −3 − 3n_C/n_S`: one surface `−3`, the chain `−5`, the 4-cycle `−6`, §12's cycle
`−6` (receipt, item 5). Each surface alone has `μ = −3`. **So each curve carries `−3` of the trace in total**:
`n_S(T + 3) = −3n_C` (`arrangement_trace`).

**That total does not split by the curve alone.** In the chain, the end surfaces meet one curve each and the middle surface
meets two. A curve `D₁D₂D₃` looks the same from both its sheets: `D₁ ↔ D₃` swaps them. If each curve moved each of its sheets'
defect classes by one multiple `s·[h]`, the ends would need `s = −2` and the middle `2s = −2` (`chain_share_is_not_local`). Yet
the chain passes, on the real secant `(6, 5, 1)`. So the `O_C[−2]` terms cannot be calibrated as a fixed shift per sheet. Four
things form one coupled system:

- each curve's own top part in `H⁰(⋀²N_C)`, which an isolated curve keeps;
- its join to `O_X` through `Ext³(O_C, O_X) = H¹(O_C)^*`;
- its joins to the two sheets;
- the 24 points `DᵢD_(i+1)D_(i+2)D_(i+3)` where consecutive curves meet.

The whole arrangement sets the share each sheet takes. Item 1 of the earlier record's §4 asked whether the curve moves `[D]` by
`−3·[h]` per surface. As posed, that is not a local question.

## 5. Where the search goes

Fable's statement stands: the search is for an arrangement glued along curves, with every crossing joined, on a complex secant.
§3 and §2 narrow it. A length-one line-bundle resolution gives only real secants. An unjoined crossing removes the six
directions. A joined crossing breaks the line-bundle resolution, so the search leaves Hilbert–Burch. On the cycle the counts
close only at `n = 11/2`. **So the arrangement has to change shape.** The ratio of curves to surfaces moves the trace,
`T = −3 − 3n_C/n_S`. Pieces with another `μ` move it too: `W₂` sits at `μ = 0` in the twist by `Θ`. The fourth character, with
every isolated crossing joined, fixes how many of each kind there are.

## Limits

The Koszul cohomology and the general position are computed in exact arithmetic on model frames (random ones and one Lean
witness), not on the tangent planes of `W₂` or of theta translates at their actual crossings. That the sheets reach exactly
their own planes, and that each copy of `⋀²B` acts on a point piece as stated, are standard local facts used without proof. The
coupled system of §4 is not computed. Lean holds the bookkeeping only.
