import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic

/-!
# A center is a crossing of null lines: its boost read in imaginary time is a turn whose closure is a temperature, no center is privileged, and a horizon's constant is a count

[proved-standard] Source: the record of December 5 on horizon crossings
(`research/records/2026-12-05_A_CENTER_IS_A_CROSSING_OF_NULL_LINES_ITS_BOOST_READ_IN_IMAGINARY_TIME_IS_A_TURN_WHOSE_CLOSURE_IS_A_TEMPERATURE_AND_A_HORIZONS_CONSTANT_IS_A_COUNT.md`),
beside `Geometry/ConicsInLattices` (the boost's time is the area under the hyperbola) and `Geometry/Crystallographic`
(integer boosts never return, turns do).

What is proved.

1. **The boost and its turn** (`boost_keeps_the_interval`, `wick_turns_the_interval`, `imaginary_boost_is_a_turn`,
   `boost_returns_only_at_rest`, `turn_closes_at_two_pi`, `turn_returns_exactly_at_whole_turns`): the boost of rapidity
   `η` keeps `t² − x²`; with `t = iτ` the interval becomes `−(τ² + x²)` and the boost at rapidity `iθ` is the turn by `θ`.
   A real boost returns only at rest (`cosh η = 1 ⇒ η = 0`); the turn closes exactly at whole turns `θ ∈ 2πℤ`.
2. **Regularity at the crossing fixes the clock** (`crossing_is_regular_iff`, `near_horizon_is_a_disk`): near a
   horizon `f(r) ≈ 2κ(r − r_h)` and the proper distance `ρ = √(2(r − r_h)/κ)` turns `f` into `κ²ρ²`, so the
   imaginary-time plane is a disk of radius `ρ` and angle `κτ`; it has no cone point exactly when the imaginary period is
   `β = 2π/κ`, the inverse temperature.
3. **Two horizons** (`schwarzschild_slope`, `hawking_temperature`, `de_sitter_slope`): `f = 1 − r_s/r` has slope `1/r_s`
   at `r_s`, so `κ = 1/(2r_s)` and `T = κ/2π = 1/(8πGM)` for `r_s = 2GM`; `f = 1 − r²/ℓ²` has slope `−2/ℓ` at `ℓ`, so
   `κ = 1/ℓ` and `T = 1/(2πℓ)`.
4. **No privileged center** (`no_privileged_center_is_hubbles_law`): a continuous velocity field that every observer reads
   with the same law (`v(a + x) − v(a) = v(x) − v(0)`) is linear, `v(x) = Hx`: Hubble's law is the expansion with no
   center.
5. **The Hubble sphere is its own horizon** (`hubble_sphere_is_its_own_horizon`): at the critical density
   `3H²/(8πG)` the mass inside `R = c/H` has Schwarzschild radius `2GM/c² = R` exactly.
6. **The cosmological constant is a count** (`lambda_is_three_pi_over_the_horizon_count`): with `ℓ² = 3/Λ` and the
   horizon's count `S = πℓ²/ℓ_P²`, `Λ ℓ_P² = 3π/S`.
7. **A sound in a finite medium returns** (`finite_medium_returns`, `a_mode_returns_near_a_whole_turn`): every invertible
   move of a finite set of configurations has a power equal to the identity; a single mode of any frequency `ξ` comes
   within `1/(n + 1)` of a whole number of turns at some step `k ≤ n` (Dirichlet).

Sources, `from training`: the Euclidean section of a horizon and its regularity; the critical density and the
de Sitter count `S = A/4`; Dirichlet's approximation (Mathlib's `Real.exists_int_int_abs_mul_sub_le`). The rest is
written here.

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Holonics.Physics.Spacetime.HorizonCrossings

open Real

/-! ## 1. The boost and its turn -/

/-- [proved-standard] **The boost keeps the interval:** `t² − x²` is unchanged by the boost of rapidity `η`. -/
theorem boost_keeps_the_interval (η t x : ℝ) :
    (cosh η * t + sinh η * x) ^ 2 - (sinh η * t + cosh η * x) ^ 2 = t ^ 2 - x ^ 2 := by
  linear_combination (t ^ 2 - x ^ 2) * cosh_sq_sub_sinh_sq η

/-- [proved-standard] **Imaginary time turns the interval into a radius:** with `t = iτ`, `t² − x² = −(τ² + x²)`. -/
theorem wick_turns_the_interval (τ x : ℂ) : (Complex.I * τ) ^ 2 - x ^ 2 = -(τ ^ 2 + x ^ 2) := by
  linear_combination τ ^ 2 * Complex.I_sq

/-- [proved-standard] **A boost at imaginary rapidity is a turn:** `cosh(iθ) = cos θ`, `sinh(iθ) = i sin θ`. -/
theorem imaginary_boost_is_a_turn (θ : ℂ) :
    Complex.cosh (θ * Complex.I) = Complex.cos θ ∧ Complex.sinh (θ * Complex.I) = Complex.sin θ * Complex.I :=
  ⟨Complex.cosh_mul_I θ, Complex.sinh_mul_I θ⟩

/-- [proved-standard] **A real boost returns only at rest:** `cosh η = 1` forces `η = 0`. -/
theorem boost_returns_only_at_rest (η : ℝ) (h : cosh η = 1) : η = 0 := by
  by_contra hη
  exact (one_lt_cosh.2 hη).ne' h

/-- [proved-standard] **The turn closes at `2π`:** the boost at rapidity `2πi` is the identity. -/
theorem turn_closes_at_two_pi :
    Complex.cosh (2 * (π : ℂ) * Complex.I) = 1 ∧ Complex.sinh (2 * (π : ℂ) * Complex.I) = 0 := by
  rw [Complex.cosh_mul_I, Complex.sinh_mul_I, Complex.cos_two_pi, Complex.sin_two_pi, zero_mul]
  exact ⟨rfl, rfl⟩

/-- [proved-standard] **The turn returns exactly at whole turns:** `cos θ = 1 ↔ θ ∈ 2πℤ`. -/
theorem turn_returns_exactly_at_whole_turns (θ : ℝ) : cos θ = 1 ↔ ∃ n : ℤ, (n : ℝ) * (2 * π) = θ :=
  cos_eq_one_iff θ

/-! ## 2–3. Regularity at the crossing fixes the clock -/

/-- [proved-standard] **The crossing is regular exactly at the thermal period:** the cone `dρ² + κ²ρ² dτ²` with
`τ ~ τ + β` has angle defect `2π − κβ`, zero exactly when `β = 2π/κ`. -/
theorem crossing_is_regular_iff (κ β : ℝ) (hκ : 0 < κ) : 2 * π - κ * β = 0 ↔ β = 2 * π / κ := by
  rw [eq_div_iff hκ.ne']
  constructor
  · intro h
    linarith [mul_comm κ β]
  · intro h
    linarith [mul_comm κ β]

/-- [proved-standard] **Near a horizon the imaginary-time plane is a disk:** with `ρ = √(2x/κ)`, `x = r − r_h ≥ 0`,
`κ²ρ² = 2κx`, the first-order `f` near the horizon. -/
theorem near_horizon_is_a_disk (κ x : ℝ) (hκ : 0 < κ) (hx : 0 ≤ x) :
    κ ^ 2 * (sqrt (2 * x / κ)) ^ 2 = 2 * κ * x := by
  rw [sq_sqrt (by positivity)]
  field_simp

/-- [proved-standard] The Schwarzschild factor `1 − r_s/r` has slope `1/r_s` at its horizon. -/
theorem schwarzschild_slope (rs : ℝ) (hrs : 0 < rs) : HasDerivAt (fun r : ℝ => 1 - rs / r) (1 / rs) rs := by
  have h1 : HasDerivAt (fun r : ℝ => rs * r⁻¹) (rs * (-(rs ^ 2)⁻¹)) rs :=
    (hasDerivAt_inv hrs.ne').const_mul rs
  have h3 : (fun r : ℝ => 1 - rs / r) = (fun r => 1 - rs * r⁻¹) := by
    funext r
    rw [div_eq_mul_inv]
  rw [h3]
  refine (h1.const_sub 1).congr_deriv ?_
  rw [one_div, mul_neg, neg_neg, pow_two, mul_inv, ← mul_assoc, mul_inv_cancel₀ hrs.ne', one_mul]

/-- [proved-standard] **Hawking's temperature:** `κ = (1/r_s)/2` and `T = κ/2π`; with `r_s = 2GM`, `T = 1/(8πGM)`. -/
theorem hawking_temperature (G M : ℝ) (hG : 0 < G) (hM : 0 < M) :
    (1 / (2 * G * M)) / 2 / (2 * π) = 1 / (8 * π * G * M) := by
  field_simp
  ring

/-- [proved-standard] The de Sitter factor `1 − r²/ℓ²` has slope `−2/ℓ` at its horizon, so `κ = 1/ℓ`. -/
theorem de_sitter_slope (ℓ : ℝ) (hℓ : 0 < ℓ) : HasDerivAt (fun r : ℝ => 1 - r ^ 2 / ℓ ^ 2) (-2 / ℓ) ℓ := by
  have h1 := ((hasDerivAt_pow 2 ℓ).div_const (ℓ ^ 2)).const_sub 1
  refine h1.congr_deriv ?_
  field_simp
  ring

/-! ## 4–6. No privileged center, the Hubble sphere, and the constant as a count -/

/-- [proved-standard] **No privileged center is Hubble's law:** a continuous field that every observer reads with the same
law is linear. -/
theorem no_privileged_center_is_hubbles_law (v : ℝ → ℝ) (hv : Continuous v)
    (hsame : ∀ a x, v (a + x) - v a = v x - v 0) (h0 : v 0 = 0) : ∀ x, v x = v 1 * x := by
  have hadd : ∀ a x, v (a + x) = v a + v x := by
    intro a x
    have := hsame a x
    rw [h0] at this
    linarith
  let f : ℝ →+ ℝ := AddMonoidHom.mk' v hadd
  let L := f.toRealLinearMap hv
  intro x
  have hL : L x = x • L 1 := by rw [← L.map_smul, smul_eq_mul, mul_one]
  have hx : L x = v x := rfl
  have h1 : L 1 = v 1 := rfl
  rw [hx, h1, smul_eq_mul] at hL
  rw [hL, mul_comm]

/-- [proved-standard] **The Hubble sphere is its own horizon:** at the critical density `3H²/(8πG)` the mass inside
`R = c/H` has Schwarzschild radius `R`. -/
theorem hubble_sphere_is_its_own_horizon (G c H : ℝ) (hG : 0 < G) (hc : 0 < c) (hH : 0 < H) :
    2 * G * (4 / 3 * π * (c / H) ^ 3 * (3 * H ^ 2 / (8 * π * G))) / c ^ 2 = c / H := by
  have hπ : 0 < π := pi_pos
  field_simp
  ring

/-- [proved-standard] **The cosmological constant is three pi over a count:** with `ℓ² = 3/Λ` and `S = πℓ²/ℓ_P²`,
`Λ ℓ_P² = 3π/S`. -/
theorem lambda_is_three_pi_over_the_horizon_count (Λ ℓ lP S : ℝ) (hΛ : 0 < Λ) (hl : ℓ ^ 2 = 3 / Λ) (hlP : 0 < lP)
    (hS : S = π * ℓ ^ 2 / lP ^ 2) : Λ * lP ^ 2 = 3 * π / S := by
  have hπ : 0 < π := pi_pos
  rw [hS, hl]
  field_simp

/-! ## 7. A sound in a finite medium returns -/

/-- [proved-standard] **A finite medium returns:** every invertible move of a finite set of configurations has a power
equal to the identity. -/
theorem finite_medium_returns {α : Type*} [Finite α] (σ : Equiv.Perm α) : ∃ n : ℕ, 0 < n ∧ σ ^ n = 1 :=
  ⟨orderOf σ, orderOf_pos σ, pow_orderOf_eq_one σ⟩

/-- [proved-standard] **A mode returns near a whole turn:** for any frequency `ξ` (turns a step) and any `n ≥ 1` there is a
step `1 ≤ k ≤ n` at which the mode is within `1/(n + 1)` of a whole number of turns (Dirichlet). -/
theorem a_mode_returns_near_a_whole_turn (ξ : ℝ) (n : ℕ) (hn : 0 < n) :
    ∃ j k : ℤ, 0 < k ∧ k ≤ n ∧ |(k : ℝ) * ξ - j| ≤ 1 / (n + 1) :=
  Real.exists_int_int_abs_mul_sub_le ξ hn

end Holonics.Physics.Spacetime.HorizonCrossings
