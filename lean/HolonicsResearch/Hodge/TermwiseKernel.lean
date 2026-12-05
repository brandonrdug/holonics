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
3. **The reduced criterion** (`Passes`, `passes_on_secant_iff`, `piece_fixes_trace`, `trace_mismatch`): the `F²` part is automatic
   once the trace balances, so a codimension-two piece passes a secant direction exactly when its defect class in `H¹(N_Z)` is
   `T` times `[h]`. A piece whose defect is a fixed multiple `μ` of `[h]` fixes the trace `T = μ`, and the class fixes the norm.
   A surface cut out by two theta translates has `μ = −1` in the twist by `Θ` (`two_line_bundle_classes`, by Koszul). Section 12's
   object sits on a secant of trace `−6` untwisted, against `−3` for its surfaces (`section_twelve_trace_gap`). An earlier
   version of this file assumed the full defect `D = 0` at genus four. By the retraction, `D` has `F²` part `(1 − w)·β|_Z`, so
   that hypothesis cannot hold on a surface with `w ≠ 1`, and those theorems are removed.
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

/-! ### The reduced criterion (the Fable thread's read of December 5)

Precomposition with `δ` retracts `Ext²(M, M)` onto `F² = H²(O_Z)`, and by naturality it sends `ev_M(ξ)` to `δ ∘ ev_L(ξ)`. So
once the trace balances, the `F²` part of the filtered condition holds by itself, and what is left is one class in
`F¹/F² = H¹(N_Z)`: `b·[h] + c·[D] = 0`. The `H²(O)` copy drops out. With a twist by `kΘ` the line bundle's obstruction is
`a + b·k + c·k²`. Here `h` and `D` stand for the classes `[h(β)]` and `[D(β)]` in `H¹(N_Z)`. -/

/-- The direction `β ⊗ (a, b, c)` passes a codimension-two piece of `I_Z(kΘ)`: one class in `H¹(N_Z)` and the trace. -/
def Passes (w k : ℚ) (h D : W) (a b c : ℚ) : Prop :=
  b • h + c • D = 0 ∧ w * c = a + b * k + c * k ^ 2

/-- On the secant line `(N, −T, 1)`: the defect class is `T` times `[h]`, and the class is `(k − λ)(k − λ̄)`. -/
theorem passes_on_secant_iff (w k N T : ℚ) (h D : W) :
    Passes w k h D N (-T) 1 ↔ D = T • h ∧ w = N - T * k + k ^ 2 := by
  unfold Passes
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, by linarith⟩
    rw [one_smul, neg_smul] at h1
    have := eq_neg_of_add_eq_zero_right h1
    rw [this, neg_neg]
  · rintro ⟨h1, h2⟩
    refine ⟨by rw [h1, one_smul, neg_smul, neg_add_cancel], by rw [h2]; ring⟩

/-- **Each piece fixes the trace.** If the piece's defect class is a fixed multiple `μ` of `[h] ≠ 0`, a secant direction passes
exactly when `T = μ`, and the class then fixes the norm. -/
theorem piece_fixes_trace (w k μ N T : ℚ) (h : W) (hh : h ≠ 0) :
    Passes w k h (μ • h) N (-T) 1 ↔ T = μ ∧ w = N - μ * k + k ^ 2 := by
  rw [passes_on_secant_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have hμ : μ = T := by
      have : (μ - T) • h = 0 := by rw [sub_smul, h1, sub_self]
      rcases smul_eq_zero.mp this with h3 | h3
      · linarith
      · exact absurd h3 hh
    exact ⟨hμ.symm, by rw [h2, hμ]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [h1], by rw [h2, h1]⟩

/-- So an object whose character sits on a secant of trace `T ≠ μ` fails the condition on that piece. -/
theorem trace_mismatch (w k μ N T : ℚ) (h : W) (hh : h ≠ 0) (hT : T ≠ μ) :
    ¬ Passes w k h (μ • h) N (-T) 1 := by
  rw [piece_fixes_trace w k μ N T h hh]
  exact fun hp => hT hp.1

/-- **Line bundles alone.** An object built from line bundles of classes `kᵢ` with no `Ext` between them in degrees one to three
(Koszul on two theta translates: classes `−1, 0, 0` after the twist by `Θ`) passes `β ⊗ (N, −T, 1)` exactly when every `kᵢ` is a
root of `x² − T·x + N`. For `−1` and `0` that is `T = −1` and `N = 0`: a surface cut out by two theta translates has `μ = −1`. -/
theorem two_line_bundle_classes (N T : ℚ) :
    ((-1) ^ 2 - T * (-1) + N = 0 ∧ (0 : ℚ) ^ 2 - T * 0 + N = 0) ↔ T = -1 ∧ N = 0 := by
  constructor
  · rintro ⟨h1, h2⟩
    have hN : N = 0 := by linarith
    exact ⟨by rw [hN] at h1; linarith, hN⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]; norm_num

/-- Section 12's object, untwisted, sits on the secant `x² + 6x + (d + 9)`, roots `−3 ± √−d` (the receipt `secant12.py`).
A surface cut out by two theta translates has `μ = −3` untwisted (`−1` after the twist by `Θ`; a twist by `kΘ` moves every
trace by `2k`).
The traces differ, so the surfaces alone fail and the gluing has to carry the difference `−3`. -/
theorem section_twelve_trace_gap (w d : ℚ) (h : W) (hh : h ≠ 0) :
    ¬ Passes w 0 h ((-3 : ℚ) • h) (d + 9) (-(-6)) 1 :=
  trace_mismatch w 0 (-3) (d + 9) (-6) h hh (by norm_num)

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

/-! ### Arrangements resolved by line bundles, and crossings left unjoined

The record of December 5 on unjoined crossings. An arrangement resolved by line bundles with no `Ext` between distinct ones
dies on a secant exactly when every class of the resolution is a root of `x² − T x + N`. -/

/-- Two distinct rational classes on the secant fix it, and its discriminant is a positive square: the secant is real, never
a CM one. -/
theorem two_classes_fix_a_real_secant (k₁ k₂ T N : ℚ) (hne : k₁ ≠ k₂)
    (h₁ : k₁ ^ 2 - T * k₁ + N = 0) (h₂ : k₂ ^ 2 - T * k₂ + N = 0) :
    T = k₁ + k₂ ∧ N = k₁ * k₂ ∧ 0 < T ^ 2 - 4 * N := by
  have hsub : (k₁ - k₂) * (k₁ + k₂ - T) = 0 := by linear_combination h₁ - h₂
  have hk : k₁ - k₂ ≠ 0 := sub_ne_zero.mpr hne
  have hT : T = k₁ + k₂ := by
    have := (mul_eq_zero.mp hsub).resolve_left hk
    linarith
  have hN : N = k₁ * k₂ := by
    rw [hT] at h₁
    linear_combination h₁
  have hd : T ^ 2 - 4 * N = (k₁ - k₂) ^ 2 := by rw [hT, hN]; ring
  refine ⟨hT, hN, ?_⟩
  rw [hd]
  exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hk))

/-- The 4-cycle `I = (x₁x₃, x₂x₄)`, Koszul with classes `−2, −2 | −4`: the secant `(N, −T, 1) = (8, 6, 1)`. -/
theorem four_cycle_secant (T N : ℚ) (h₁ : (-2) ^ 2 - T * (-2) + N = 0) (h₂ : (-4) ^ 2 - T * (-4) + N = 0) :
    T = -6 ∧ N = 8 := by
  obtain ⟨hT, hN, -⟩ := two_classes_fix_a_real_secant (-2) (-4) T N (by norm_num) h₁ h₂
  norm_num at hT hN
  exact ⟨hT, hN⟩

/-- The chain of three `D₁D₂ ∪ D₂D₃ ∪ D₃D₄`, Hilbert–Burch with classes `−2, −2, −2 | −3, −3`: the secant `(6, 5, 1)`. -/
theorem chain_of_three_secant (T N : ℚ) (h₁ : (-2) ^ 2 - T * (-2) + N = 0) (h₂ : (-3) ^ 2 - T * (-3) + N = 0) :
    T = -5 ∧ N = 6 := by
  obtain ⟨hT, hN, -⟩ := two_classes_fix_a_real_secant (-2) (-3) T N (by norm_num) h₁ h₂
  norm_num at hT hN
  exact ⟨hT, hN⟩

/-- A theta arrangement (surfaces `Dᵢ ∩ Dⱼ`, curves `Dᵢ ∩ Dⱼ ∩ D_k`) has `s₁ = 0`, `s₂ = −2 n_S`, `s₃ = 6 n_S + 6 n_C`. The
Hankel row `s₃ = T s₂ − N s₁` gives `T = −3 − 3 n_C / n_S`. Each surface alone has `μ = −3` (untwisted), so the curves carry
`−3` each in total. -/
theorem arrangement_trace (nS nC T : ℚ) (h : 6 * nS + 6 * nC = T * (-2 * nS)) : nS * (T + 3) = -3 * nC := by
  linear_combination (1 / 2 : ℚ) * h

/-- The share is not local. On the chain of three the ends meet one curve and the middle surface two. A curve's local
configuration is symmetric under `D₁ ↔ D₃`. If it moved each of its sheets by one multiple `s·[h]`, the ends would need
`s = T − μ` and the middle `2s = T − μ`. No `s` does both when `T ≠ μ`. -/
theorem chain_share_is_not_local (T μ s : ℚ) (hT : T ≠ μ) : ¬ (s = T - μ ∧ 2 * s = T - μ) := by
  rintro ⟨h1, h2⟩
  exact hT (by linarith)

/-- Plücker coordinates of `u ∧ v` in `⋀²ℚ⁴`, in the order `12, 13, 14, 23, 24, 34`. -/
def wedge (u v : Fin 4 → ℚ) : Fin 6 → ℚ :=
  ![u 0 * v 1 - u 1 * v 0, u 0 * v 2 - u 2 * v 0, u 0 * v 3 - u 3 * v 0,
    u 1 * v 2 - u 2 * v 1, u 1 * v 3 - u 3 * v 1, u 2 * v 3 - u 3 * v 2]

/-- At a crossing `T_pX = T₁ ⊕ T₂` of two surfaces left unjoined, the point piece carries `c·β|_p`. The sheets' `Ext²` reaches
only `⋀²T₁ ⊕ ⋀²T₂` (the receipt computes the Koszul cohomology), and `Ext³(O_p, O_X) = 0`. So `β` passes the crossing only if
it lies in `⋀²T₁ ⊕ ⋀²T₂` (`isolated_piece`, with `F1` the sheets' reach). Two crossings in general position:
`T₁ = ⟨e₁, e₂⟩, T₂ = ⟨e₃, e₄⟩` and `T₁' = ⟨e₁ + e₃, e₂ + e₄⟩, T₂' = ⟨e₁ + e₂, e₃ − e₄⟩`. No bivector but zero lies in both. -/
theorem two_crossings_leave_no_direction (a b a' b' : ℚ)
    (h : a • wedge ![1, 0, 0, 0] ![0, 1, 0, 0] + b • wedge ![0, 0, 1, 0] ![0, 0, 0, 1] =
      a' • wedge ![1, 0, 1, 0] ![0, 1, 0, 1] + b' • wedge ![1, 1, 0, 0] ![0, 0, 1, -1]) :
    a = 0 ∧ b = 0 ∧ a' = 0 ∧ b' = 0 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  have h5 := congrFun h 5
  simp [wedge] at h0 h1 h2 h3 h5
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-! ### A joined crossing keeps the pure part (corrected the same day, on the Fable thread's read)

At a joined crossing the sheets are separate summands `M₁ ⊕ M₂` near the point, so `ev_M` is block diagonal and the cross term
`δ₁φ₂ ∈ Ext²(M₂, M₁) = ⋀²N_(Z₂, q)` must vanish. The top part forces `φ₂ = c·r₂(β)`, and `δ₁φ₂` is its value at the crossing:
the `⋀²T₁` part of `c·β`. So a joined crossing passes only bivectors with no pure part, where an unjoined one passes only
bivectors with no mixed part. -/

/-- The pairing `β ∧ γ ∈ ⋀⁴ℚ⁴ = ℚ` in Plücker coordinates `12, 13, 14, 23, 24, 34`. `β` has no `⋀²T₁` part at a crossing
`T₁ ⊕ T₂` exactly when `β ∧ w₂ = 0` for `w₂` spanning `⋀²T₂`. -/
def pair (β γ : Fin 6 → ℚ) : ℚ :=
  β 0 * γ 5 - β 1 * γ 4 + β 2 * γ 3 + β 3 * γ 2 - β 4 * γ 1 + β 5 * γ 0

/-- Three joined crossings in general position leave no bivector: the standard frame, the second frame of
`two_crossings_leave_no_direction`, and `⟨e₁ − e₂, e₂ − e₃⟩ ⊕ ⟨e₃, e₄ − e₁⟩`. One joined crossing imposes two conditions, two
impose four (the receipt). -/
theorem three_joined_crossings_leave_no_direction (β : Fin 6 → ℚ)
    (h1 : pair β (wedge ![1, 0, 0, 0] ![0, 1, 0, 0]) = 0) (h2 : pair β (wedge ![0, 0, 1, 0] ![0, 0, 0, 1]) = 0)
    (h3 : pair β (wedge ![1, 0, 1, 0] ![0, 1, 0, 1]) = 0) (h4 : pair β (wedge ![1, 1, 0, 0] ![0, 0, 1, -1]) = 0)
    (h5 : pair β (wedge ![1, -1, 0, 0] ![0, 1, -1, 0]) = 0) (h6 : pair β (wedge ![0, 0, 1, 0] ![-1, 0, 0, 1]) = 0) :
    β 0 = 0 ∧ β 1 = 0 ∧ β 2 = 0 ∧ β 3 = 0 ∧ β 4 = 0 ∧ β 5 = 0 := by
  simp [pair, wedge] at h1 h2 h3 h4 h5 h6
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- A graph of theta translates with every isolated crossing joined has the character
`(1, 0, −2n, 6n − 6c₃, −14n + 36c₃ − 24c₄)` (the receipt's inclusion and exclusion). Its Hankel determinant is
`4·(12nc₄ − 9c₃² + 2n²(n − 1))`, so it lies on a secant exactly when `12nc₄ = 9c₃² − 2n²(n − 1)`. -/
theorem joined_arrangement_on_secant_iff (n c3 c4 : ℚ) :
    (-2 * n) * (-14 * n + 36 * c3 - 24 * c4) - (6 * n - 6 * c3) ^ 2 - (-2 * n) ^ 3 = 0 ↔
      12 * n * c4 = 9 * c3 ^ 2 - 2 * n ^ 2 * (n - 1) := by
  constructor
  · intro h
    linear_combination (1 / 4 : ℚ) * h
  · intro h
    linear_combination 4 * h

/-- A cubic graph with no triangle on `v` vertices and `q` four-cycles has `n = 3v/2`, `c₃ = −3v` and `c₄ = v + q` (a star at
each vertex, each four-cycle once). On a secant: `8q = 3v(10 − v)`. -/
theorem cubic_counts_on_secant (v q : ℚ) (hv : v ≠ 0) :
    12 * (3 * v / 2) * (v + q) = 9 * (-3 * v) ^ 2 - 2 * (3 * v / 2) ^ 2 * (3 * v / 2 - 1) ↔
      8 * q = 3 * v * (10 - v) := by
  constructor
  · intro h
    have h' : v * (8 * q - 3 * v * (10 - v)) = 0 := by linear_combination (4 / 9 : ℚ) * h
    rcases mul_eq_zero.mp h' with h0 | h0
    · exact absurd h0 hv
    · linarith
  · intro h
    linear_combination (9 * v / 4) * h

/-- The secant of a cubic graph with no triangle is complex (`9(n − c₃)² < 8n³`) exactly when `4v > 27`. -/
theorem cubic_complex_iff (v : ℚ) (hv : 0 < v) :
    9 * (3 * v / 2 - (-3 * v)) ^ 2 < 8 * (3 * v / 2) ^ 3 ↔ 27 < 4 * v := by
  have e1 : 9 * (3 * v / 2 - (-3 * v)) ^ 2 = 729 / 4 * v ^ 2 := by ring
  have e2 : 8 * (3 * v / 2) ^ 3 = 27 * v ^ 3 := by ring
  rw [e1, e2]
  have hv2 : 0 < v ^ 2 := by positivity
  constructor
  · intro h
    by_contra hc
    have := mul_le_mul_of_nonneg_right (not_lt.mp hc) hv2.le
    nlinarith
  · intro h
    nlinarith [mul_lt_mul_of_pos_right h hv2]

/-- By count alone, the cubic graphs with no triangle on a complex secant are `v = 8, q = 6` (the cube) and `v = 10, q = 0`
(girth five on ten vertices: the Petersen graph). Both have isolated crossings (6 and 15 four-sets), joined or not, so the
six directions do not survive them (`three_joined_crossings_leave_no_direction`, `two_crossings_leave_no_direction`). -/
theorem cubic_shapes (v q : ℤ) (hq : 0 ≤ q) (heq : 8 * q = 3 * v * (10 - v)) (hcx : 27 < 4 * v) (hev : Even v) :
    (v = 8 ∧ q = 6) ∨ (v = 10 ∧ q = 0) := by
  have h10 : v ≤ 10 := by nlinarith
  obtain ⟨k, hk⟩ := hev
  have hv : v = 8 ∨ v = 10 := by omega
  rcases hv with rfl | rfl
  · left
    constructor <;> omega
  · right
    constructor <;> omega

/-! ### One piece not cut out by divisors (the record of December 5 on single surfaces) -/

/-- A smooth surface `S` with `[S] = wΘ²/2` and `i_*K_S = κΘ³` has, by GRR on the abelian fourfold,
`ch(I_S(Θ)) = (1, 1, 1 − w, 1 − 3w + 3κ, 1 − 6w + 12κ − χ(O_S))`. Its first two Hankel rows fix the secant:
`T·w = 2w − 3κ` and `N·w = (1 + w)·w − 3κ`. The third row then fixes `χ(O_S)`. -/
theorem single_piece_secant (w κ T N : ℚ) (h2 : 1 - w = T * 1 - N * 1)
    (h3 : 1 - 3 * w + 3 * κ = T * (1 - w) - N * 1) :
    T * w = 2 * w - 3 * κ ∧ N * w = (1 + w) * w - 3 * κ := by
  constructor
  · linear_combination h3 - h2
  · linear_combination w * h2 + h3 - h2

/-- Calibration on `W₂ ≅ C⁽²⁾` (`w = 1`, `K·H = 16`, so `κ = 2/3`): `T = N = 0`, the degenerate secant of the earlier record. -/
theorem single_piece_w_two (T N : ℚ) (h2 : 1 - 1 = T * 1 - N * 1)
    (h3 : 1 - 3 * 1 + 3 * (2 / 3 : ℚ) = T * (1 - 1) - N * 1) : T = 0 ∧ N = 0 := by
  norm_num at h2 h3
  constructor <;> linarith

/-- Calibration on `Θ_a ∩ Θ_b` (`w = 2`, `K = 2H`, `K·H = 48`, so `κ = 2`): `T = −1`, `N = 0`, as the Koszul count gave
(`two_line_bundle_classes`). -/
theorem single_piece_two_thetas (T N : ℚ) (h2 : 1 - 2 = T * 1 - N * 1)
    (h3 : 1 - 3 * 2 + 3 * (2 : ℚ) = T * (1 - 2) - N * 1) : T = -1 ∧ N = 0 := by
  norm_num at h2 h3
  constructor <;> linarith

/-- At trace zero (`μ = 0` in the twist by `Θ`): `κ = 2w/3` and `χ = 4w − w²`, so `K² = 6χ + 3w² = 24w − 3w²` by the double
point formula and Noether. Bogomolov–Miyaoka–Yau, `K² ≤ 9χ`, leaves `w ≤ 2`. At `w = 2` it is an equality: a ball quotient. -/
theorem trace_zero_bmy (w : ℚ) (hw : 0 < w)
    (hbmy : 6 * (4 * w - w ^ 2) + 3 * w ^ 2 ≤ 9 * (4 * w - w ^ 2)) : w ≤ 2 := by
  nlinarith

/-- `m` translates of `W₂` in a chain, glued along `m − 1` Abel–Jacobi curves, untwisted: `s = (1, 0, −m, 3m − 1, −6m + 3)`,
`N = m`, `T·(−m) = 3m − 1`. The third row holds only at `m = 1`: `(m − 1)³ = 0`. -/
theorem w_two_chain (m T : ℚ) (hT : T * (-m) = 3 * m - 1)
    (h4 : -6 * m + 3 = T * (3 * m - 1) - m * (-m)) : m = 1 := by
  have h : (m - 1) ^ 3 = 0 := by linear_combination (-m) * h4 + (3 * m - 1) * hT
  have := pow_eq_zero_iff (n := 3) (by norm_num) |>.mp h
  linarith

/-- `m` translates of `W₂` in a cycle, glued along `m` curves, untwisted: `s = (1, 0, −m, 3m, −6m)`, `T = −3`, `N = m`. The third
row holds only at `m = 3`: the secant `x² + 3x + 3` over `ℚ(√−3)`, if no isolated point is left between the sheets. -/
theorem w_two_cycle (m T : ℚ) (hm : m ≠ 0) (hT : T * (-m) = 3 * m)
    (h4 : -6 * m = T * (3 * m) - m * (-m)) : m = 3 := by
  have h : m * (m - 3) = 0 := by linear_combination (-1 : ℚ) * h4 + 3 * hT
  rcases mul_eq_zero.mp h with h0 | h0
  · exact absurd h0 hm
  · linarith

/-- The third row fixes `χ`: `χ·w = 9κ² − w³` (the Fable thread's form `χ = 9κ²/w − w²`). Calibrations: `W₂` gives `χ = 3`;
`Θ ∩ Θ_x` gives `χ = 14`, Krämer's value (arXiv 1309.4739). -/
theorem single_piece_chi (w κ T N χ : ℚ) (hT : T * w = 2 * w - 3 * κ) (hN : N * w = (1 + w) * w - 3 * κ)
    (h4 : 1 - 6 * w + 12 * κ - χ = T * (1 - 3 * w + 3 * κ) - N * (1 - w)) : χ * w = 9 * κ ^ 2 - w ^ 3 := by
  linear_combination (-w) * h4 - (1 - 3 * w + 3 * κ) * hT + (1 - w) * hN

/-- The discriminant of the secant: `(T² − 4N)·w² = 9κ² − 4w³`. -/
theorem single_piece_disc (w κ T N : ℚ) (hT : T * w = 2 * w - 3 * κ) (hN : N * w = (1 + w) * w - 3 * κ) :
    (T ^ 2 - 4 * N) * w ^ 2 = 9 * κ ^ 2 - 4 * w ^ 3 := by
  linear_combination (T * w + (2 * w - 3 * κ)) * hT - 4 * w * hN

/-- The Hodge index theorem on `S`, `(K·H)² ≥ K²·H²` with `K·H = 24κ`, `H² = 12w` and `K² = 6χ + 3w²`, reads `2κ² ≤ w³`. -/
theorem single_piece_hodge_index (w κ χ : ℚ) (hχ : χ * w = 9 * κ ^ 2 - w ^ 3)
    (hH : (6 * χ + 3 * w ^ 2) * (12 * w) ≤ (24 * κ) ^ 2) : 2 * κ ^ 2 ≤ w ^ 3 := by
  nlinarith [hχ, hH]

/-- Equality in the Hodge index theorem (`K` proportional to `Θ|_S`) puts the piece on a real secant: `T² − 4N = w/2`. -/
theorem single_piece_proportional_is_real (w κ T N : ℚ) (hw : 0 < w)
    (hd : (T ^ 2 - 4 * N) * w ^ 2 = 9 * κ ^ 2 - 4 * w ^ 3) (he : 2 * κ ^ 2 = w ^ 3) : T ^ 2 - 4 * N = w / 2 := by
  have h : (T ^ 2 - 4 * N) * w ^ 2 = (w / 2) * w ^ 2 := by rw [hd]; linear_combination (9 / 2 : ℚ) * he
  exact mul_right_cancel₀ (pow_ne_zero 2 hw.ne') h

/-- So a complex secant is `χ < 3w²`, and Bogomolov–Miyaoka–Yau (`K² ≤ 9χ`) is `w² ≤ χ`: the window `w² ≤ χ < 3w²`. -/
theorem single_piece_complex_iff (w κ χ : ℚ) (hw : 0 < w) (hχ : χ * w = 9 * κ ^ 2 - w ^ 3) :
    9 * κ ^ 2 < 4 * w ^ 3 ↔ χ < 3 * w ^ 2 := by
  constructor
  · intro h
    by_contra hc
    have := mul_le_mul_of_nonneg_right (not_lt.mp hc) hw.le
    nlinarith
  · intro h
    nlinarith [mul_lt_mul_of_pos_right h hw]

theorem single_piece_bmy_iff (w χ : ℚ) : 6 * χ + 3 * w ^ 2 ≤ 9 * χ ↔ w ^ 2 ≤ χ := by
  constructor <;> intro h <;> linarith

/-! ### Beauville's special surfaces on the general principally polarized fourfold

A general principally polarized fourfold is a Prym of a genus-five curve. A complete `g²_d` on the curve gives a surface
`S ⊂ Nm⁻¹|L|` of class `2^(d−5)·ξ²/2!` (Beauville). With `X` the restriction of `x̃` (`2X = f*ℓ` for `f : S → |L|`) and
`H = ξ|_S`: `K_S = (d − 6)X + 2H`. For `d = 6`: `X² = 8`, `X·H = 16`, `H² = 24`, `χ = 14` (the numbers of `Θ_a ∩ Θ_b`). For
`d = 7`: `X² = 16`, `X·H = 32`, `H² = 48`, `χ = 48`, `e = 240`. The characters below are those of `[O_A → i_*O_S(aX + bH)]`. -/

/-- `d = 7`, untwisted: `w = 4`, `K² = 336`, `e = 240`, so `K² − e = 6w²` (the double point class is zero) and `χ = 3w²`: the
character `(1, 0, −4, 16, −48) = (1 + 2Θ)·e^(−2Θ)` lies on the tangent `T = −4`, `N = 4`, discriminant zero. -/
theorem prym_seven_numbers :
    (16 + 4 * 32 + 4 * 48 : ℚ) - 240 = 6 * 4 ^ 2 ∧ ((16 + 4 * 32 + 4 * 48 : ℚ) + 240) / 12 = 3 * 4 ^ 2 ∧
    (-4 : ℚ) = (-4) * 0 - 4 * 1 ∧ (16 : ℚ) = (-4) * (-4) - 4 * 0 ∧ (-48 : ℚ) = (-4) * 16 - 4 * (-4) ∧
    ((-4 : ℚ) ^ 2 - 4 * 4 = 0) := by
  norm_num

/-- `d = 7`, twisted by `aX + bH`: the character is `(1, 0, −4, −(8a + 12b − 16), −(8a² + 32ab + 24b² − 40a − 64b + 48))`. Its
first two rows fix `N = 4`, `T = 2a + 3b − 4`; the third holds iff `2a² + 4ab + 3b² = 6a + 8b`. -/
theorem prym_seven_twist_on_secant_iff (a b T N : ℚ) (hN : (-4 : ℚ) = T * 0 - N * 1)
    (hT : -(8 * a + 12 * b - 16) = T * (-4) - N * 0) :
    (-(8 * a ^ 2 + 32 * a * b + 24 * b ^ 2 - 40 * a - 64 * b + 48) = T * (-(8 * a + 12 * b - 16)) - N * (-4)) ↔
      2 * a ^ 2 + 4 * a * b + 3 * b ^ 2 - 6 * a - 8 * b = 0 := by
  have hN' : N = 4 := by linarith
  have hT' : T = 2 * a + 3 * b - 4 := by linarith
  subst hN' hT'
  constructor
  · intro h; linear_combination (1 / 4 : ℚ) * h
  · intro h; linear_combination 4 * h

/-- The integer twists on that ellipse: `(2(a + b) − 3)² + 2(b − 1)² = 11`. -/
theorem prym_seven_twists (a b : ℤ) :
    2 * a ^ 2 + 4 * a * b + 3 * b ^ 2 - 6 * a - 8 * b = 0 ↔
      (a = 0 ∧ b = 0) ∨ (a = 3 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = -2 ∧ b = 2) := by
  constructor
  · intro h
    have h1 : (2 * (a + b) - 3) ^ 2 + 2 * (b - 1) ^ 2 = 11 := by linear_combination 2 * h
    have hb : -1 ≤ b ∧ b ≤ 3 := by constructor <;> nlinarith [sq_nonneg (2 * (a + b) - 3)]
    have hu : 0 ≤ a + b ∧ a + b ≤ 3 := by constructor <;> nlinarith [sq_nonneg (b - 1)]
    obtain ⟨hb0, hb3⟩ := hb
    have ha0 : -3 ≤ a := by omega
    have ha3 : a ≤ 4 := by omega
    interval_cases b <;> interval_cases a <;> simp_all
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-- `E = 3X` puts `d = 7` on `x² − 2x + 4`, roots `1 ± √−3`: the character `(1, 0, −4, −8, 0)`, discriminant `−12`. -/
theorem prym_seven_eisenstein :
    (-4 : ℚ) = 2 * 0 - 4 * 1 ∧ (-8 : ℚ) = 2 * (-4) - 4 * 0 ∧ (0 : ℚ) = 2 * (-8) - 4 * (-4) ∧ (2 : ℚ) ^ 2 - 4 * 4 = -12 := by
  norm_num

/-- `d = 6`, twisted by `aX + bH`: the character is `(1, 0, −2, −(4a + 6b − 6), −(4a² + 16ab + 12b² − 16a − 24b + 14))`,
`N = 2`, `T = 2a + 3b − 3`; the third row holds iff `2a² + 4ab + 3b² = 4a + 6b`. -/
theorem prym_six_twist_on_secant_iff (a b T N : ℚ) (hN : (-2 : ℚ) = T * 0 - N * 1)
    (hT : -(4 * a + 6 * b - 6) = T * (-2) - N * 0) :
    (-(4 * a ^ 2 + 16 * a * b + 12 * b ^ 2 - 16 * a - 24 * b + 14) = T * (-(4 * a + 6 * b - 6)) - N * (-2)) ↔
      2 * a ^ 2 + 4 * a * b + 3 * b ^ 2 - 4 * a - 6 * b = 0 := by
  have hN' : N = 2 := by linarith
  have hT' : T = 2 * a + 3 * b - 3 := by linarith
  subst hN' hT'
  constructor
  · intro h; linear_combination (1 / 2 : ℚ) * h
  · intro h; linear_combination 2 * h

/-- The integer twists for `d = 6`: `2(a + b − 1)² + (b − 1)² = 3`. -/
theorem prym_six_twists (a b : ℤ) :
    2 * a ^ 2 + 4 * a * b + 3 * b ^ 2 - 4 * a - 6 * b = 0 ↔
      (a = 0 ∧ b = 0) ∨ (a = 2 ∧ b = 0) ∨ (a = 0 ∧ b = 2) ∨ (a = -2 ∧ b = 2) := by
  constructor
  · intro h
    have h1 : 2 * (a + b - 1) ^ 2 + (b - 1) ^ 2 = 3 := by linear_combination h
    have hb : -1 ≤ b ∧ b ≤ 3 := by constructor <;> nlinarith [sq_nonneg (a + b - 1)]
    have hu : -1 ≤ a + b ∧ a + b ≤ 3 := by constructor <;> nlinarith [sq_nonneg (b - 1)]
    obtain ⟨hb0, hb3⟩ := hb
    have ha0 : -4 ≤ a := by omega
    have ha3 : a ≤ 4 := by omega
    interval_cases b <;> interval_cases a <;> simp_all
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-- `E = 2X` puts `d = 6` on `x² − x + 2`, roots `(1 ± √−7)/2`: the character `(1, 0, −2, −2, 2)`, discriminant `−7`. -/
theorem prym_six_seven :
    (-2 : ℚ) = 1 * 0 - 2 * 1 ∧ (-2 : ℚ) = 1 * (-2) - 2 * 0 ∧ (2 : ℚ) = 1 * (-2) - 2 * (-2) ∧ (1 : ℚ) ^ 2 - 4 * 2 = -7 := by
  norm_num

/-! ### The defect class in closed form: the rank-two identities

On a smooth surface `S` with local generators `zⁱ = B_ij zʲ` of its ideal, put `M_u = u(B_ij)·B_ij⁻¹|_S` and `t_u = tr M_u`
for a translation `u`. The Čech–Koszul model gives the `H¹(N)` part of `ū·v̄ − ψ(ū ∧ v̄)` as
`D(u, v) = (M_u v̄ − M_v ū) − 2(t_u v̄ − t_v ū)`. Write `a ∧ b = a₁b₂ − a₂b₁` on the rank-two normal bundle. -/

/-- A traceless endomorphism of a rank-two bundle drops out of every wedge: `Ma ∧ b + a ∧ Mb = tr M · (a ∧ b)`. -/
theorem rank_two_trace_wedge {R : Type*} [CommRing R] (m₁₁ m₁₂ m₂₁ m₂₂ a₁ a₂ b₁ b₂ : R) :
    ((m₁₁ * a₁ + m₁₂ * a₂) * b₂ - (m₂₁ * a₁ + m₂₂ * a₂) * b₁) +
      (a₁ * (m₂₁ * b₁ + m₂₂ * b₂) - a₂ * (m₁₁ * b₁ + m₁₂ * b₂)) = (m₁₁ + m₂₂) * (a₁ * b₂ - a₂ * b₁) := by
  ring

/-- Every alternating trilinear expression on a rank-two space vanishes: `(r∧u)(v∧w) + (r∧v)(w∧u) + (r∧w)(u∧v) = 0`. So in
`Σ_cyc t_u·(v̄ ∧ w̄)` only the tangential part of `t` survives. -/
theorem rank_two_alternating {R : Type*} [CommRing R] (r₁ r₂ u₁ u₂ v₁ v₂ w₁ w₂ : R) :
    (r₁ * u₂ - r₂ * u₁) * (v₁ * w₂ - v₂ * w₁) + (r₁ * v₂ - r₂ * v₁) * (w₁ * u₂ - w₂ * u₁) +
      (r₁ * w₂ - r₂ * w₁) * (u₁ * v₂ - u₂ * v₁) = 0 := by
  ring

/-- The weights `1 : −2` are the only ones that survive the syzygy ambiguity `B ↦ B + r ⊗ (z₂, −z₁)`. With `U, W` the normal
vectors in frame `j`, `P = B|_S` and `r = Pρ`, the change of `M_u v̄ − M_v ū` is `−2(U ∧ W)·r` and the change of
`t_u v̄ − t_v ū` is `P((ρ ∧ U)W − (ρ ∧ W)U) = −(U ∧ W)·r`, first component shown. -/
theorem defect_syzygy_invariant {R : Type*} [CommRing R] (p₁₁ p₁₂ ρ₁ ρ₂ U₁ U₂ W₁ W₂ : R) :
    let r₁ := p₁₁ * ρ₁ + p₁₂ * ρ₂
    let wedge := U₁ * W₂ - U₂ * W₁
    (-2 * wedge * r₁) - 2 * (p₁₁ * ((ρ₁ * U₂ - ρ₂ * U₁) * W₁ - (ρ₁ * W₂ - ρ₂ * W₁) * U₁) +
      p₁₂ * ((ρ₁ * U₂ - ρ₂ * U₁) * W₂ - (ρ₁ * W₂ - ρ₂ * W₁) * U₂)) = 0 := by
  intro r₁ wedge
  simp only [r₁, wedge]
  ring

/-- Calibration on a complete intersection of `D₁ ∈ |a₁Θ|` and `D₂ ∈ |a₂Θ|`: `M_u = diag(a₁, a₂)·θ_u`, so the defect on the
first summand is `−(a₁ + 2a₂)·h` and on the second `−(2a₁ + a₂)·h`. One slope exactly when `a₁ = a₂ = a`: `T₀ = −3a`. -/
theorem defect_on_split_normal {R : Type*} [CommRing R] (a₁ a₂ θu θv u₁ v₁ : R) :
    (a₁ * θu * v₁ - a₁ * θv * u₁) - 2 * ((a₁ + a₂) * θu * v₁ - (a₁ + a₂) * θv * u₁) =
      -(a₁ + 2 * a₂) * (θu * v₁ - θv * u₁) := by
  ring

/-- The alternating part of `D − T·h` is `2·Σ_cyc s_u (v̄ ∧ w̄)` with `s = −(3/2)·t − T·θ`; through `⋀³V ≅ H⁰(Ω_X)` it reads
`(3K + 2T·H) ∧ ω = 0` in `H^(2,1)(S)`. With `q(S) = 4` that is `i_*(3K + 2TH) = 0`: `3κ + T·w = 0`, the character's trace. -/
theorem alternating_part_is_the_character (w κ T : ℚ) (hw : w ≠ 0) : 3 * κ + T * w = 0 ↔ T = -3 * κ / w := by
  constructor
  · intro h; field_simp; linarith
  · intro h; rw [h]; field_simp; ring

/-- The two rank-five survivors on the degree-seven surface. `O⁴ ⊕ O(−Θ)` onto `O_S(2X)`: `(5, −1, −3, −1, 1)` on
`T = N = 1/2`. `O ⊕ O(−Θ)⁴` onto `O_S(2X − H)`: `(5, −4, 0, 8, −20)` on `T = −5/2`, `N = 2`. Both have discriminant `−7/4`. -/
theorem rank_five_survivors :
    ((-3 : ℚ) = 1 / 2 * (-1) - 1 / 2 * 5 ∧ (-1 : ℚ) = 1 / 2 * (-3) - 1 / 2 * (-1) ∧ (1 : ℚ) = 1 / 2 * (-1) - 1 / 2 * (-3) ∧
      (1 / 2 : ℚ) ^ 2 - 4 * (1 / 2) = -7 / 4) ∧
    ((0 : ℚ) = -5 / 2 * (-4) - 2 * 5 ∧ (8 : ℚ) = -5 / 2 * 0 - 2 * (-4) ∧ (-20 : ℚ) = -5 / 2 * 8 - 2 * 0 ∧
      (-5 / 2 : ℚ) ^ 2 - 4 * 2 = -7 / 4) := by
  norm_num

/-- The Gaussian object `ker(O(Θ) ⊕ O(−Θ) → O_S(2H − X))` has `ch = (2, 0, −2, 0, 2) = 2 cos Θ`, on `x² + 1`; it fails at the
top because `(2X − H)·X = 2·16 − 32 = 0` with `X` ample, so `2X − H` is never effective. -/
theorem gaussian_object :
    ((-2 : ℚ) = 0 * 0 - 1 * 2 ∧ (0 : ℚ) = 0 * (-2) - 1 * 0 ∧ (2 : ℚ) = 0 * 0 - 1 * (-2)) ∧ (2 * 16 - 32 : ℤ) = 0 := by
  norm_num

/-- A product of curves added into the fourfold is never on a secant. With `x = g₁ − 1`, `y = g₂ − 1`, `eᵢ = Θ·Cᵢ`, the
Pontryagin product gives `8w = e₁e₂` when each `[Cᵢ]` is a multiple of `Θ³/6`, and the double point formula `K² − e = 6w²` with
`K² = 8xy`, `e = 4xy` gives `4xy = 6w²`. Then `K·H = 2xe₂ + 2ye₁` has `(K·H)² ≥ 16xy·e₁e₂ = 192w³`, while a single surface on a
secant has `(K·H)² = 160w³`. -/
theorem product_of_curves_off_the_secant (x y e₁ e₂ w : ℚ) (h₁ : 0 < e₁) (h₂ : 0 < e₂)
    (hw : 8 * w = e₁ * e₂) (hχ : 4 * (x * y) = 6 * w ^ 2) : 160 * w ^ 3 < (2 * x * e₂ + 2 * y * e₁) ^ 2 := by
  have hw0 : 0 < w := by nlinarith [mul_pos h₁ h₂]
  have amgm : 16 * (x * y) * (e₁ * e₂) ≤ (2 * x * e₂ + 2 * y * e₁) ^ 2 := by
    nlinarith [sq_nonneg (2 * x * e₂ - 2 * y * e₁)]
  have : 16 * (x * y) * (e₁ * e₂) = 192 * w ^ 3 := by
    rw [← hw]; nlinarith [hχ]
  nlinarith [pow_pos hw0 3]

/-! ### The Prym analogue of `W₂`

On `C̃ × C̃` (`g(C̃) = 9`, `ι` the free involution) write a class as `(f₁, f₂, d, γ)` in `F₁ = {pt} × C̃`, `F₂ = C̃ × {pt}`, the
diagonal `Δ` and the graph `Γ_ι`: `F₁·F₂ = 1`, `Fᵢ² = 0`, `Fᵢ·Δ = Fᵢ·Γ_ι = 1`, `Δ² = Γ_ι² = 2 − 2g`, `Δ·Γ_ι = 0` (no fixed
point). -/

/-- The intersection form on `(F₁, F₂, Δ, Γ_ι)` of `C × C` for a curve of genus `g` with a free involution. -/
def curvePairForm (g : ℤ) (x y : ℤ × ℤ × ℤ × ℤ) : ℤ :=
  x.1 * y.2.1 + x.2.1 * y.1 + (x.1 + x.2.1) * (y.2.2.1 + y.2.2.2) + (x.2.2.1 + x.2.2.2) * (y.1 + y.2.1) +
    (2 - 2 * g) * (x.2.2.1 * y.2.2.1 + x.2.2.2 * y.2.2.2)

/-- `π^*H = 8F₁ + 8F₂ − Δ + Γ_ι` and `π^*K = 16F₁ + 16F₂ − Δ` on `C̃ × C̃`, halved on `C̃^(2)`: `H² = 48` (so `w = 4`),
`H·Γ = 0` (the curve `{p + ιp} ≅ C` is contracted), `K·H = 112` (so `κ = 14/3`), `Γ² = −8`. The same form at genus four with
`π^*Θ = 5F₁ + 5F₂ − Δ` and `π^*K = 6F₁ + 6F₂ − Δ` returns `W₂`'s `Θ² = 12`, `K·Θ = 16`. -/
theorem prym_w2_numbers :
    curvePairForm 9 (8, 8, -1, 1) (8, 8, -1, 1) = 2 * 48 ∧ curvePairForm 9 (8, 8, -1, 1) (0, 0, 0, 1) = 0 ∧
      curvePairForm 9 (16, 16, -1, 0) (8, 8, -1, 1) = 2 * 112 ∧ curvePairForm 9 (0, 0, 0, 1) (0, 0, 0, 1) = 2 * (-8) ∧
      curvePairForm 4 (5, 5, -1, 0) (5, 5, -1, 0) = 2 * 12 ∧ curvePairForm 4 (6, 6, -1, 0) (5, 5, -1, 0) = 2 * 16 := by
  decide

/-- `ch(Rφ_*O_Y) = (0, 0, 4, −14, 28)`; the contracted curve adds `h¹(O_C) = 5` points, so `[O_P → φ_*O_Y]` has character
`(1, 0, −4, 14, −33)`, on `T = −7/2`, `N = 4`: `2x² + 7x + 8`, discriminant `−15`. Without the five points the norm row fails. -/
theorem prym_w2_on_secant :
    ((-4 : ℚ) = -7 / 2 * 0 - 4 * 1 ∧ (14 : ℚ) = -7 / 2 * (-4) - 4 * 0 ∧ (-33 : ℚ) = -7 / 2 * 14 - 4 * (-4) ∧
      (-7 / 2 : ℚ) ^ 2 - 4 * 4 = -15 / 4 ∧ (28 + 5 : ℤ) = 33) ∧ (-28 : ℚ) ≠ -7 / 2 * 14 - 4 * (-4) := by
  norm_num

/-- The alternating square of `ch V = 8 + 2Θ`: `(ch(V)² − ψ²ch(V))/2 = 28 + 14Θ + 2Θ²`, whose transform is `(0, 0, 4, −14, 28)`. -/
theorem prym_w2_alternating_square :
    ((8 : ℚ) ^ 2 - 8) / 2 = 28 ∧ ((2 * 8 * 2 : ℚ) - 2 * 2) / 2 = 14 ∧ ((2 : ℚ) ^ 2 - 0) / 2 = 2 := by
  norm_num

/-! ### Where the rank-five object and the Prym `W₂` object fail -/

/-- The mirror's Euler characteristics: on `C̃^(2)`, `χ(N^(2)(tH)) = 28 + ((7x + tH)·(7x + tH − K))/2 = 24t²`, with
`(7x)² = 49`, `7x·H = 56`, `H² = 48`, `7x·K = 105`, `H·K = 112`. At `t = 1, 1/2, 1/3` this is `24 = χ_S(H − X)`,
`96/16 = χ_S(−X)/2⁴` and `216/81 = χ_S(−X − H)/3⁴` on Beauville's degree-seven surface. -/
theorem mirror_chi (t : ℚ) : 28 + (49 + 2 * 56 * t + 48 * t ^ 2 - 105 - 112 * t) / 2 = 24 * t ^ 2 := by
  ring

/-- On a minimal resolution with linear differentials `A(z) = Σ zᵢAᵢ`, `B(z) = Σ zⱼBⱼ`, `d² = 0` makes `AᵢBⱼ` antisymmetric,
so the local class `c(β) = Σ βⁱʲ AᵢBⱼ` of a bivector is `2·AᵢBⱼ` on `eᵢ ∧ eⱼ`: one nonzero product blocks a direction. -/
theorem linear_strand_antisymmetric {R : Type*} [Ring R] (ai aj bi bj : R) (h : (ai + aj) * (bi + bj) = 0)
    (hi : ai * bi = 0) (hj : aj * bj = 0) : ai * bj = -(aj * bi) := by
  have e : ai * bi + ai * bj + (aj * bi + aj * bj) = 0 := by
    rw [← h]; noncomm_ring
  rw [hi, hj, zero_add, add_zero] at e
  exact eq_neg_of_add_eq_zero_left e

/-- The ideal of the image itself, `O_S'` with `χ = 31` (the normalization's `33` less the two extra functions), is on no secant:
`(1, 0, −4, 14, −31)` misses the norm row of `T = −7/2`, `N = 4`. -/
theorem prym_w2_image_off_secant : (-31 : ℚ) ≠ -7 / 2 * 14 - 4 * (-4) := by
  norm_num

/-- The rank-two survivor of the scan, `P_a₁ ⊕ P_a₂ → φ_*L` with `L = 15x − θ̃`: `ch = (2, 0, −4, 0, 8)` on `x² + 2`, but the two
sections meet in `L² = 15² − 2·15·9 + 72 = 27` points. -/
theorem sigma_rank_two_survivor :
    ((-4 : ℚ) = 0 * 0 - 2 * 2 ∧ (0 : ℚ) = 0 * (-4) - 2 * 0 ∧ (8 : ℚ) = 0 * 0 - 2 * (-4)) ∧
      (15 * 15 - 2 * 15 * 9 + 72 : ℤ) = 27 := by
  norm_num

/-! ### Two ways an object can never reach a complex secant -/

/-- A projectively flat summand of slope `μ` acts by the scalar `(N − Tμ + μ²)·β`. On a two-term complex of such summands,
with no two of them alike, `Ext²(F, F)` is one `H²(O)` per summand and nothing cancels it. So a passing slope is a root of
`x² − Tx + N`, and then the discriminant is a square: the secant is real. -/
theorem projectively_flat_root_real (T N μ : ℚ) (h : μ ^ 2 - T * μ + N = 0) : T ^ 2 - 4 * N = (2 * μ - T) ^ 2 := by
  linear_combination (-4 : ℚ) * h

/-- The transform of a sheaf on a curve has character `(χ, −c, 0, 0, 0)` with `c ≠ 0`. On a secant the two middle rows force
`N = 0` and then `T = 0`: both roots are `0`, and an integer twist keeps them equal. -/
theorem curve_transform_on_a_double_root (χ c T N : ℚ) (hc : c ≠ 0) (h₂ : (0 : ℚ) = T * (-c) - N * χ)
    (h₃ : (0 : ℚ) = T * 0 - N * (-c)) : N = 0 ∧ T = 0 := by
  have hN : N = 0 := by
    have hNc : N * c = 0 := by linarith
    rcases mul_eq_zero.mp hNc with h | h
    · exact h
    · exact absurd h hc
  refine ⟨hN, ?_⟩
  have hTc : T * c = 0 := by rw [hN] at h₂; linarith
  rcases mul_eq_zero.mp hTc with h | h
  · exact h
  · exact absurd h hc

end HolonicsResearch.Hodge.TermwiseKernel
