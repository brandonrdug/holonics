import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# A character on a secant is a chord of the twist path: a turn when its points are real, a winding when they are conjugate

Landmark 2 of the plan for the five statements (Markman's secant test, `Hodge/TermwiseKernel`). On a principally polarized
abelian variety write a character as `ch = Σ_j s_j Θ^j / j!`. Twisting a line bundle by `tΘ` traces the path
`t ↦ exp(tΘ)`, whose moments are `s_j = t^j`: every line bundle is a point of it. A character on the secant through
`exp(x₁Θ)` and `exp(x₂Θ)` is `w₁ exp(x₁Θ) + w₂ exp(x₂Θ)`, a chord of that path with two weights; its moments are
`s_j = w₁ x₁^j + w₂ x₂^j`.

[proved-standard; formal-checked] What is proved.

1. **The chord obeys the secant recurrence** (`chord_recurrence`): `s_(j+2) = T s_(j+1) − N s_j` with `T = x₁ + x₂`,
   `N = x₁ x₂`, and `T² − 4N = (x₁ − x₂)²` (`chord_discriminant`). The chord is complex exactly when its two points are a
   conjugate pair.
2. **The leading block reads the separation** (`chord_leading_block`): `s₀ s₂ − s₁² = w₁ w₂ (x₁ − x₂)²`. A single line bundle
   has `s₀ s₂ − s₁² = 0` (`line_bundle_on_the_edge`). For many points with weights, `2(s₀ s₂ − s₁²) = Σ_(i,k) w_i w_k
   (x_i − x_k)²` (`many_points_leading_block`), so a direct sum of line bundles, all weights positive, has `s₀ s₂ − s₁² ≥ 0`
   (`positive_points_outside`).
3. **Bogomolov's inequality is the cone** (`bogomolov_cone_forces_a_turn`): for a torsion-free semistable sheaf, `c₁² ≥ 2 r ch₂`
   against `Θ^(n−2)` reads `s₀ s₂ − s₁² ≤ 0`. On a real chord of two distinct points this forces `w₁ w₂ ≤ 0`: the weights have
   opposite signs, a turn around. The ideal of `Θ_a ∩ Θ_b` is the first case (`koszul_ideal_chord`): weight `2` at slope `−1`
   and `−1` at slope `−2`, character `(1, 0, −2, 6, −14)`, leading block `−2`.
4. **A conjugate pair sits inside, always** (`winding_chord_inside`): for `a, λ ∈ ℂ`, the moments `s_j = a λ^j + ā λ̄^j` are
   real and `s₀ s₂ − s₁² = −4 |a|² (Im λ)²`. The normalized Prym W₂ object `(1, 0, −4, 14, −33)` on `2x² + 7x + 8` is the case
   `λ = (−7 + i√15)/4`, `|a|² = 16/15`, leading block `−4` (`prym_w2_leading_block`).
5. **Twisting moves along the path and keeps both readings** (`twist_keeps_discriminant`): twisting by `kΘ` sends
   `T ↦ T + 2k`, `N ↦ N + kT + k²` and keeps `T² − 4N`; the points move by `k` and `(x₁ − x₂)²` stays.

6. **Embedded surfaces** (`embedded_numbers`, `miyaoka_yau_is_the_lower_end`, `chord_and_hodge_index`): a smooth surface
   embedded in the fourfold has `K² − e = [S]² = 6w²`, so `K² = 6χ + 3w²` and `e = 6χ − 3w²`. Miyaoka–Yau then reads `w² ≤ χ`,
   the complex chord reads `χ < 3w²`, and the Hodge index theorem adds only `2χ ≤ 7w²`. `curve_sums_have_double_points`: a sum of
   two curves of class `2Θ³/3!` and genus nine, if it maps birationally, has `64` double points, and the multiplied sums
   `u(p) + k u(q)` have `192k⁴ − 128` (the double point formula, cited from training).

The reading: a character on a real chord is a pair of line bundles with a sign between them (a resolution); a character on a
complex chord winds, its winding `Im λ` fixed by twisting, its handedness the choice of `λ` or `λ̄`, which conjugation swaps
while the character stays real. Bogomolov's cone admits both inside; the secant's own discriminant `T² − 4N` tells them apart.

Sources, `from training`: Bogomolov's inequality for semistable sheaves; the moment form `Σ w_i w_k (x_i − x_k)²` is
Lagrange's identity. Markman's secant test is read at source (arXiv 2509.23403, §11). No proof of any case of the Hodge
conjecture is claimed.

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Holonics.Hodge.TwistChord

open Finset

/-- [definition] The moments of a chord: weights `w₁, w₂` at the points `x₁, x₂` of the twist path. -/
def chord {R : Type*} [CommRing R] (w₁ w₂ x₁ x₂ : R) (j : ℕ) : R := w₁ * x₁ ^ j + w₂ * x₂ ^ j

section Real

variable {R : Type*} [CommRing R]

/-- [proved-standard; formal-checked] **The chord obeys the secant recurrence** with `T = x₁ + x₂`, `N = x₁ x₂`. -/
theorem chord_recurrence (w₁ w₂ x₁ x₂ : R) (j : ℕ) :
    chord w₁ w₂ x₁ x₂ (j + 2) = (x₁ + x₂) * chord w₁ w₂ x₁ x₂ (j + 1) - x₁ * x₂ * chord w₁ w₂ x₁ x₂ j := by
  unfold chord
  ring

/-- [proved-standard; formal-checked] **The secant's discriminant is the squared separation of the points.** -/
theorem chord_discriminant (x₁ x₂ : R) : (x₁ + x₂) ^ 2 - 4 * (x₁ * x₂) = (x₁ - x₂) ^ 2 := by
  ring

/-- [proved-standard; formal-checked] **The leading block reads the separation:** `s₀ s₂ − s₁² = w₁ w₂ (x₁ − x₂)²`. -/
theorem chord_leading_block (w₁ w₂ x₁ x₂ : R) :
    chord w₁ w₂ x₁ x₂ 0 * chord w₁ w₂ x₁ x₂ 2 - chord w₁ w₂ x₁ x₂ 1 ^ 2 = w₁ * w₂ * (x₁ - x₂) ^ 2 := by
  unfold chord
  ring

/-- [proved-standard; formal-checked] **A line bundle is on the edge of the cone:** `(1, μ, μ²)` has `s₀ s₂ − s₁² = 0`. -/
theorem line_bundle_on_the_edge (μ : R) : 1 * μ ^ 2 - μ ^ 2 = 0 := by
  ring

/-- [proved-standard; formal-checked] **Twisting keeps the discriminant:** `T ↦ T + 2k`, `N ↦ N + kT + k²`. -/
theorem twist_keeps_discriminant (T N k : R) :
    (T + 2 * k) ^ 2 - 4 * (N + k * T + k ^ 2) = T ^ 2 - 4 * N := by
  ring

end Real

/-- [proved-standard; formal-checked] **Many points** (Lagrange): `2(s₀ s₂ − s₁²) = Σ_(i,k) w_i w_k (x_i − x_k)²`. -/
theorem many_points_leading_block {ι : Type*} (A : Finset ι) (w x : ι → ℝ) :
    2 * ((∑ i ∈ A, w i) * (∑ i ∈ A, w i * x i ^ 2) - (∑ i ∈ A, w i * x i) ^ 2)
      = ∑ i ∈ A, ∑ k ∈ A, w i * w k * (x i - x k) ^ 2 := by
  have h : ∀ i k, w i * w k * (x i - x k) ^ 2
      = w i * (w k * x k ^ 2) + (w i * x i ^ 2) * w k - 2 * ((w i * x i) * (w k * x k)) := by
    intro i k
    ring
  rw [sum_congr rfl (fun i _ => sum_congr rfl (fun k _ => h i k))]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul]
  ring

/-- [proved-standard; formal-checked] **Positive points sit outside the cone:** a direct sum of line bundles, every weight
positive, has `s₀ s₂ − s₁² ≥ 0`. -/
theorem positive_points_outside {ι : Type*} (A : Finset ι) (w x : ι → ℝ) (hw : ∀ i ∈ A, 0 ≤ w i) :
    0 ≤ (∑ i ∈ A, w i) * (∑ i ∈ A, w i * x i ^ 2) - (∑ i ∈ A, w i * x i) ^ 2 := by
  have h := many_points_leading_block A w x
  have hs : 0 ≤ ∑ i ∈ A, ∑ k ∈ A, w i * w k * (x i - x k) ^ 2 :=
    sum_nonneg (fun i hi => sum_nonneg (fun k hk => by
      have := hw i hi
      have := hw k hk
      positivity))
  linarith

/-- [proved-standard; formal-checked] **Bogomolov's cone forces a turn:** on a real chord of two distinct points, a character
inside the cone (`s₀ s₂ − s₁² ≤ 0`) has weights of opposite signs. -/
theorem bogomolov_cone_forces_a_turn (w₁ w₂ x₁ x₂ : ℝ) (hx : x₁ ≠ x₂)
    (hcone : chord w₁ w₂ x₁ x₂ 0 * chord w₁ w₂ x₁ x₂ 2 - chord w₁ w₂ x₁ x₂ 1 ^ 2 ≤ 0) :
    w₁ * w₂ ≤ 0 := by
  rw [chord_leading_block] at hcone
  have hpos : 0 < (x₁ - x₂) ^ 2 := by
    have : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    positivity
  by_contra h
  rw [not_le] at h
  have := mul_pos h hpos
  linarith

/-- [proved-standard; formal-checked] **The ideal of `Θ_a ∩ Θ_b`:** weight `2` at slope `−1` and `−1` at slope `−2`. -/
theorem koszul_ideal_chord :
    (chord (2 : ℤ) (-1) (-1) (-2) 0, chord (2 : ℤ) (-1) (-1) (-2) 1, chord (2 : ℤ) (-1) (-1) (-2) 2,
      chord (2 : ℤ) (-1) (-1) (-2) 3, chord (2 : ℤ) (-1) (-1) (-2) 4) = (1, 0, -2, 6, -14) ∧
    chord (2 : ℤ) (-1) (-1) (-2) 0 * chord (2 : ℤ) (-1) (-1) (-2) 2 - chord (2 : ℤ) (-1) (-1) (-2) 1 ^ 2 = -2 := by
  unfold chord
  norm_num

/-- [proved-standard; formal-checked] **A conjugate pair sits inside, always:** `s_j = a λ^j + ā λ̄^j` has
`s₀ s₂ − s₁² = −4 |a|² (Im λ)²`. -/
theorem winding_chord_inside (a l : ℂ) :
    chord a (starRingEnd ℂ a) l (starRingEnd ℂ l) 0 * chord a (starRingEnd ℂ a) l (starRingEnd ℂ l) 2
        - chord a (starRingEnd ℂ a) l (starRingEnd ℂ l) 1 ^ 2
      = ((-4 * Complex.normSq a * l.im ^ 2 : ℝ) : ℂ) := by
  rw [chord_leading_block, Complex.mul_conj, Complex.sub_conj]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- [proved-standard; formal-checked] **The normalized Prym W₂ object** `(1, 0, −4, 14, −33)`: leading block `−4`, and the
recurrence of `2x² + 7x + 8` (`T = −7/2`, `N = 4`, `T² − 4N = −15/4`). -/
theorem prym_w2_leading_block :
    (1 : ℚ) * (-4) - 0 ^ 2 = -4 ∧ (-4 : ℚ) = (-7 / 2) * 0 - 4 * 1 ∧ (14 : ℚ) = (-7 / 2) * (-4) - 4 * 0 ∧
      (-33 : ℚ) = (-7 / 2) * 14 - 4 * (-4) ∧ (-7 / 2 : ℚ) ^ 2 - 4 * 4 = -15 / 4 := by
  norm_num

section Embedded

/-- [proved-standard; formal-checked] **An embedded surface's numbers.** On an abelian fourfold the tangent bundle is trivial,
so an embedded smooth surface has `[S]² = c₂(N_S) = K² − e`, and `[S] = w Θ²/2` with `Θ⁴ = 24` gives `[S]² = 6w²`. With
Noether's `K² + e = 12χ`: `K² = 6χ + 3w²` and `e = 6χ − 3w²`. -/
theorem embedded_numbers (K2 e χ w : ℚ) (hself : K2 - e = 6 * w ^ 2) (hnoether : K2 + e = 12 * χ) :
    K2 = 6 * χ + 3 * w ^ 2 ∧ e = 6 * χ - 3 * w ^ 2 := by
  constructor <;> linarith

/-- [proved-standard; formal-checked] **Miyaoka–Yau is the lower end:** for an embedded surface, `K² ≤ 9χ` reads `w² ≤ χ`. -/
theorem miyaoka_yau_is_the_lower_end (K2 e χ w : ℚ) (hself : K2 - e = 6 * w ^ 2) (hnoether : K2 + e = 12 * χ)
    (hmy : K2 ≤ 9 * χ) : w ^ 2 ≤ χ := by
  have := (embedded_numbers K2 e χ w hself hnoether).1
  nlinarith

/-- [proved-standard; formal-checked] **The complex chord is the upper end:** an ideal on the secant has `9κ² = w(χ + w²)`
(`κ = K·H/24`), complex when `9κ² < 4w³`, that is `χ < 3w²`; the Hodge index theorem (`(K·H)² ≥ K²·H²`, `H² = 12w`) only gives
`2χ ≤ 7w²` for an embedded surface. -/
theorem chord_and_hodge_index (K2 e χ w κ : ℚ) (hw : 0 < w) (hself : K2 - e = 6 * w ^ 2)
    (hnoether : K2 + e = 12 * χ) (hsec : 9 * κ ^ 2 = w * (χ + w ^ 2)) (hidx : K2 * (12 * w) ≤ (24 * κ) ^ 2) :
    (9 * κ ^ 2 < 4 * w ^ 3 ↔ χ < 3 * w ^ 2) ∧ 2 * χ ≤ 7 * w ^ 2 := by
  have hK := (embedded_numbers K2 e χ w hself hnoether).1
  constructor
  · rw [hsec]
    constructor
    · intro h
      nlinarith
    · intro h
      nlinarith
  · rw [hK] at hidx
    have h576 : (24 * κ) ^ 2 = 64 * (w * (χ + w ^ 2)) := by nlinarith
    rw [h576] at hidx
    nlinarith

/-- [proved-standard; formal-checked] **Double points of a sum of two curves** of class `2Θ³/3!`: the image has `w = 8`, so
`[S]² = 384`, while `C_a × C_b` has `K² − e = (2g_a − 2)(2g_b − 2)`; the double points number `(384 − (2g_a − 2)(2g_b − 2))/2`,
`64` for two curves of genus nine (the Abel–Prym curve's genus). The multiplied sums `u(p) + k u(q)` (`w = 8k²`) have
`192k⁴ − 128`. -/
theorem curve_sums_have_double_points :
    (384 - (2 * 9 - 2) * (2 * 9 - 2)) / 2 = (64 : ℚ) ∧
      ∀ k : ℚ, (6 * (8 * k ^ 2) ^ 2 - (2 * 9 - 2) ^ 2) / 2 = 192 * k ^ 4 - 128 := by
  refine ⟨by norm_num, fun k => by ring⟩

end Embedded

end Holonics.Hodge.TwistChord
