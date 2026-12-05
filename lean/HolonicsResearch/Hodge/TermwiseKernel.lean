import Mathlib

/-!
# The six directions die on an ideal sheaf term by term: at genus three Torelli forces trace zero, at genus four a smooth piece kills none

[proved-derived] Source: the record of December 5 on the genus-three check of the six-direction lead
(`research/records/2026-12-05_AT_GENUS_THREE_THE_LINE_BUNDLES_OBSTRUCTION_LEAVES_THROUGH_EACH_CURVE_AND_TORELLI_FIXES_THE_SECANT_AT_GENUS_FOUR_ONLY_SURFACES_CAN_TAKE_IT.md`),
landmark 2 of the plan for the five statements. Take `F = I_Z(Θ)` on a principally polarized abelian `g`-fold, with `Z` a union
of disjoint smooth pieces of codimension two, and a direction `ξ = β ⊗ (a, b, c)` of `HT²` in the three copies of `⋀²B`
(`H²(O)`, `H¹(T)`, `H⁰(⋀²T)`). The record shows, from the filtration `O_Z(Θ)[−1] → F → O(Θ)`, that `ev_F(ξ) = 0` exactly when
the pair `(ev_(O(Θ))(ξ), ev_(O_Z(Θ))(ξ))` is the image of a class in `Ext²(O_Z(Θ), O(Θ))`, and that this splits into two
conditions on each piece:

* in the filtered part `F¹Ext²(O_Z, O_Z)`: `a·res(β) + b·h(β) + c·D(β) = 0`, where `res(β)` is the action of the `H²(O)` copy,
  `h(β)` that of the `H¹(T)` copy, and `D(β)` the defect of the bivector copy against the canonical lift through `O_X`;
* in `H²(O_X)`, by the trace: `w·c = a + b + c`, where `a + b + c` is the line bundle's obstruction and `w` is the class of `Z`
  in units of `Θ²/2` (the pieces' Gysin images).

This file proves the bookkeeping, with `res`, `h`, `D` vectors in any rational vector space `W`.

What is proved.

1. **On the secant line** (`killed_on_secant_iff`): the direction `(N, −T, 1)` dies exactly when `D = T·h − N·res` and
   `w = N − T + 1` (the second is `(1 − λ)(1 − λ̄)`, the line bundle's obstruction).
2. **Genus three** (`genus_three_slice`, `genus_three_forces_trace_zero`): an Abel–Jacobi curve has `H²(O_C) = 0`, so `res = 0`;
   Markman's theorem gives `D = 0`; Torelli makes `h ≠ 0`. Then the dying directions are exactly `c·(w − 1, 0, 1)`, so on a secant
   line `T = 0` and `N = w − 1`: the number of curves fixes the secant.
3. **Genus four** (`genus_four_smooth_kills_only_zero`, `genus_four_no_secant`): a smooth surface has `res` injective (Lefschetz)
   and `h ≠ 0` (its class leaves the Hodge classes along `β`). If its bivector defect vanishes, as it does at genus three, and
   `res(β)`, `h(β)` are independent, the only dying direction on a secant line has `N = T = 0`, which no secant with `T² < 4N` has.
4. **Pieces of codimension three or more** (`isolated_piece`, `isolated_piece_kills_no_secant`): they have no `Ext²` to the line
   bundle, so their own obstruction must vanish, and its bivector part sits in a quotient the other two copies cannot reach. A
   connected component that is a point or a spanning curve kills every secant direction.

Limits: the reduction from `ev_F` to these two conditions is the record's argument (spectral sequence of the filtration,
Serre duality, local Ext of a codimension-two locally complete intersection); none of it is built here. That `res(β)` and `h(β)`
are independent for a given surface is not shown; the conclusion needs it.

Computational object: an obstruction on a sum of terms dies only if each term passes its share to a neighbour through the
one Ext that joins them; the share a line bundle passes is a number, the share a piece must absorb is a vector.

Consumers: atlas `hodge.six-directions-die-term-by-term`.
-/

namespace HolonicsResearch.Hodge.TermwiseKernel

variable {W : Type*} [AddCommGroup W] [Module ℚ W]

/-- The direction `β ⊗ (a, b, c)` dies on `I_Z(Θ)`: the piece's filtered defect vanishes and the trace balances. -/
def Killed (w : ℚ) (res h D : W) (a b c : ℚ) : Prop :=
  a • res + b • h + c • D = 0 ∧ w * c = a + b + c

/-- On the secant line `(N, −T, 1)`: the bivector defect must be `T·h − N·res`, and the class must be `(1 − λ)(1 − λ̄)`. -/
theorem killed_on_secant_iff (w N T : ℚ) (res h D : W) :
    Killed w res h D N (-T) 1 ↔ D = T • h - N • res ∧ w = N - T + 1 := by
  unfold Killed
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, by linarith⟩
    rw [one_smul, neg_smul] at h1
    have : D = -(N • res + -(T • h)) := eq_neg_of_add_eq_zero_right h1
    rw [this]; abel
  · rintro ⟨h1, h2⟩
    refine ⟨?_, by rw [h2]; ring⟩
    rw [one_smul, neg_smul, h1]; abel

/-- Genus three: no action of `H²(O)` on the curve, no bivector defect, Torelli's `h ≠ 0`. The dying directions are
`c·(w − 1, 0, 1)`. -/
theorem genus_three_slice (w : ℚ) (h : W) (hh : h ≠ 0) (a b c : ℚ) :
    Killed w (0 : W) h 0 a b c ↔ b = 0 ∧ a = (w - 1) * c := by
  unfold Killed
  simp only [smul_zero, zero_add, add_zero]
  constructor
  · rintro ⟨h1, h2⟩
    have hb : b = 0 := by
      rcases smul_eq_zero.mp h1 with hb | hb
      · exact hb
      · exact absurd hb hh
    refine ⟨hb, ?_⟩
    rw [hb] at h2; linarith
  · rintro ⟨hb, ha⟩
    refine ⟨by rw [hb, zero_smul], ?_⟩
    rw [hb, ha]; ring

/-- Genus three on a secant line: trace zero, and the norm is the class minus one (Markman's `d + 1` curves over `ℚ(√−d)`). -/
theorem genus_three_forces_trace_zero (w N T : ℚ) (h : W) (hh : h ≠ 0)
    (hk : Killed w (0 : W) h 0 N (-T) 1) : T = 0 ∧ N = w - 1 := by
  rcases (genus_three_slice w h hh N (-T) 1).mp hk with ⟨hT, hN⟩
  exact ⟨by linarith, by linarith⟩

/-- Genus four, a smooth piece with no bivector defect and `res(β)`, `h(β)` independent: only `N = T = 0` dies. -/
theorem genus_four_smooth_kills_only_zero (w N T : ℚ) (res h : W)
    (hind : LinearIndependent ℚ ![res, h]) (hk : Killed w res h 0 N (-T) 1) : N = 0 ∧ T = 0 := by
  have h1 := hk.1
  rw [smul_zero, add_zero] at h1
  rcases LinearIndependent.pair_iff.mp hind N (-T) h1 with ⟨hN, hT⟩
  exact ⟨hN, by linarith⟩

/-- So no secant line with `T² < 4N` dies on such a piece. -/
theorem genus_four_no_secant (w N T : ℚ) (res h : W)
    (hind : LinearIndependent ℚ ![res, h]) (hsec : T ^ 2 < 4 * N) : ¬ Killed w res h 0 N (-T) 1 := by
  intro hk
  rcases genus_four_smooth_kills_only_zero w N T res h hind hk with ⟨hN, hT⟩
  rw [hN, hT] at hsec
  norm_num at hsec

/-- A piece with no `Ext²` to the line bundle (codimension three or more: a point, or a curve in a fourfold) has no neighbour
to pass its share to, so its own obstruction must vanish. The `H²(O)` and `H¹(T)` copies act inside the filtered part `F1`; the
bivector copy's top component `r(β)` is not in it. Then the bivector coefficient must be zero. -/
theorem isolated_piece (F1 : Submodule ℚ W) (res h biv : W) (hres : res ∈ F1) (hh : h ∈ F1) (hbiv : biv ∉ F1)
    (a b c : ℚ) (hk : a • res + b • h + c • biv = 0) : c = 0 := by
  by_contra hc
  apply hbiv
  have hcb : c • biv = -(a • res + b • h) := eq_neg_of_add_eq_zero_right hk
  have hmem : c • biv ∈ F1 := by
    rw [hcb]
    exact F1.neg_mem (F1.add_mem (F1.smul_mem a hres) (F1.smul_mem b hh))
  have : biv = c⁻¹ • (c • biv) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [this]
  exact F1.smul_mem c⁻¹ hmem

/-- So no secant direction `(N, −T, 1)` dies on an object with such a piece: Markman's `F_d` of Example 8.2.3 (its `2d(d + 1)`
isolated points) and `I_(W₂ ⊔ C)(Θ)` (its curve) lose all six. -/
theorem isolated_piece_kills_no_secant (F1 : Submodule ℚ W) (res h biv : W) (hres : res ∈ F1) (hh : h ∈ F1)
    (hbiv : biv ∉ F1) (N T : ℚ) : N • res + (-T) • h + (1 : ℚ) • biv ≠ 0 := by
  intro hk
  exact one_ne_zero (isolated_piece F1 res h biv hres hh hbiv N (-T) 1 hk)

end HolonicsResearch.Hodge.TermwiseKernel
