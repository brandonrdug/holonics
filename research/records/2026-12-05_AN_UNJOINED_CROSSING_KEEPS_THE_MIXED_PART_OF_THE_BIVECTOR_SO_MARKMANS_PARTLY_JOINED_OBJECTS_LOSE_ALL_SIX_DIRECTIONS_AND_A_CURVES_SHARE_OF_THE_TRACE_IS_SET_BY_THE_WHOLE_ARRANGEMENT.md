# An unjoined crossing keeps the mixed part of the bivector, so Markman's partly joined objects lose all six directions, and a curve's share of the trace is set by the whole arrangement

[derived from sources read at source, with a receipt in exact arithmetic and the bookkeeping in Lean; a thread of December 5,
landmark 2 of the plan for the five statements] Status: the local check the Fable thread ordered at 13:46Z (its items 1 and 2),
on top of [the termwise criterion](2026-12-05_AT_GENUS_THREE_THE_LINE_BUNDLES_OBSTRUCTION_LEAVES_THROUGH_EACH_CURVE_AND_TORELLI_FIXES_THE_SECANT_AT_GENUS_FOUR_ONLY_SURFACES_CAN_TAKE_IT.md).
Objects as there: `F = I_Z(kΘ)` on an abelian fourfold, the six directions `⋀²B·(N, −T, 1)` of a secant line, Markman's Example
8.2.3 (arXiv 2502.03415 v2) and §12 (arXiv 2509.23403 v2). Receipts: `crossings.py`, and `joined_crossings.py` for §6, with their outputs. Lean:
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

## 5. Where the search goes (corrected the same day, on the Fable thread's read)

The first version of this section sent the search to arrangements glued along curves with every crossing joined. **A joined
crossing is not free either** (§6). So an arrangement may have no isolated crossing at all, joined or not. For theta translates
that means a graph with no induced pair of disjoint edges. Every point where four translates meet is then Cohen–Macaulay. The
Fable thread enumerated those graphs: class `Θ` on up to 8 divisors, and classes `Θ` to `4Θ` on up to 5. Every one on a secant
is on a real one. The receipt here agrees for class `Θ` on up to 8 (§6). What is left is a surface not cut out by divisors, with
no crossings: one irreducible piece, or pieces glued along curves. In the twist by `Θ` at `μ = 0` it needs
`s = (1, 1, 1 − w, 1 − w, (w − 1)²)`: the secant `T = 0`, `N = w − 1`, complex when `w > 1`. `W₂` is `w = 1`, on the double
root. The trace still moves with the curves, `T = −3 − 3n_C/n_S` (§4), and pieces with another `μ` move it too.

## 6. A joined crossing keeps the pure part (added the same day)

**The obstruction.** Near a joined crossing the sheets are separate summands, `F = [L → M₁ ⊕ M₂]`, so `ev_M` is block diagonal
and the cross term of `δφ` must vanish: `δ₁φ₂ = 0` in `Ext²(M₂, M₁) = ⋀²N_(Z₂, q)`. In codimension two `Ext²(O_(Z₂), O_X)` is
`H⁰(det N_(Z₂))` alone, so `φ₂` is its top part, and the diagonal block forces `φ₂ = c·r₂(β)`. Then `δ₁φ₂` is the value of
`c·r₂(β)` at the crossing: the `⋀²T₁` part of `c·β`. The same holds with the sheets exchanged. The Fable thread's derivation,
checked here step by step. It also gave a second route on a product of abelian surfaces `A₁ × A₂`, by Künneth, which is not
redone here. **So a joined crossing passes only bivectors with no pure part, and an unjoined one only bivectors with no mixed
part.** In the receipt (`joined_crossings.py`, item 1), one joined crossing imposes 2 conditions, two in general position 4, and
three 6: nothing is left (Lean: `three_joined_crossings_leave_no_direction`, with `pair`, the pairing `β ∧ γ`).

**Markman's objects.** The verdict of §2 stands and is stronger. `F′` of Example 8.2.3 has 4 joined and 2 unjoined crossings per
pair. The §12 object has `(d + 9)(2d − 1)` joined and `(d + 9)(d − 2)` unjoined. A fully joined cycle would lose the six
directions as well, apart from being off its secant. The Fable thread asked for a re-read at source before calling them lost.
Section 12 reads, verbatim, "the partial normalization of Z along (d + 9)(2d − 1) of its (d + 9)(3d − 3) isolated points of self
intersection". Example 8.2.3 reads "choose 4 of the 6 points of intersection … resolving the self intersection at each of the 4
chosen points". So what we join is what he joins. His §12 closes with "It is yet to be checked if these secant objects satisfy
the weaker criterion in Question 11.4": by this criterion they do not. He twists by `Θ` and names the secant
`exp(±√−d Θ)`. By our count that needs `3Θ`. A twist moves both roots by the same integer, so it changes neither the field nor
the six directions, and the mismatch does not touch the verdict.

**The count search, run before the correction arrived.** It shows where the counts open. With every isolated crossing joined,
a graph's character is `(1, 0, −2n, 6n − 6c₃, −14n + 36c₃ − 24c₄)`, grouped by vertex sets as in §3. It lies on a secant exactly
when `12nc₄ = 9c₃² − 2n²(n − 1)` (`joined_arrangement_on_secant_iff`), and the secant is complex when `9(n − c₃)² < 8n³`.

- **Cubic graphs with no triangle** need `8q = 3v(10 − v)` four-cycles, with `4v > 27` for a complex secant
  (`cubic_counts_on_secant`, `cubic_complex_iff`). Only two remain (`cubic_shapes`). The **cube** (`v = 8`, 12 surfaces, 24
  curves) lands on `x² + 9x + 24` over `ℚ(√−15)`. The **Petersen graph** (`v = 10`, 15 surfaces) lands on `x² + 9x + 30` over
  `ℚ(√−39)`. The Wagner graph has the cube's degrees but misses by two four-cycles.
- **Circulants** up to 22 vertices: 81 graphs in 11 count classes land on complex secants (receipt, item 5).
- **Every graph on up to 8 translates** (receipt, item 4): one complex count class, the cube's `(12, −24, 14)`. Every graph
  that realizes it has crossings. Every crossing-free graph on a secant is on a real one, with a square discriminant (1, 4, 9,
  16, 49). This agrees with the Fable thread's enumeration.

Every complex shape found has isolated crossings: the cube 6 four-sets, the Petersen graph 15, the circulants at least 5. So the
counts open only where the crossings close the six directions again.

## Limits

The Koszul cohomology and the general position are computed in exact arithmetic on model frames (random ones and one Lean
witness), not on the tangent planes of `W₂` or of theta translates at their actual crossings. That the sheets reach exactly
their own planes, and that each copy of `⋀²B` acts on a point piece as stated, are standard local facts used without proof. The
coupled system of §4 is not computed. The count search of §6 covers theta translates of one class only: every graph on up to 8,
and circulants up to 22. Lean holds the bookkeeping only.
