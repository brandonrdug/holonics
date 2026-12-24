import Mathlib.Tactic

/-!
# A new conducting contact under fixed boundary conditions

The eliminated interior has a nonnegative symmetric form B. The
functional b measures a voltage difference. A unit injection at the
contact has response u when B u = b. This formulation also works with
a floating reference if that equation is solvable. All power increments
use the full quadratic form rather than the half-energy convention.
-/
set_option autoImplicit false
noncomputable section

namespace Holonics.ContactResponse

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (b : V →ₗ[ℝ] ℝ)
    (u : V) (g d : ℝ)

/-- d is the old drop. The relaxation y changes it by b y. -/
def power (y : V) : ℝ := B y y + g*(d+b y)^2

def current : ℝ := g*d/(1+g*b u)

def relax : V := (-current b u g d) • u

variable (hrep : B u = b) (hpos : ∀ y, 0 ≤ B y y)
    (hsym : ∀ x y, B x y = B y x) (hg : 0 ≤ g)

include hrep hpos hg

theorem denominator : 0 < 1+g*b u := by
  have hr : 0 ≤ b u := by rw [← hrep]; exact hpos u
  positivity

theorem drop : d + b (relax b u g d) = d/(1+g*b u) := by
  have h := denominator B b u g hrep hpos hg
  simp only [relax, current, map_smul, smul_eq_mul]
  field_simp
  ring

theorem balance (z : V) :
    B (relax b u g d) z + g*(d + b (relax b u g d))*b z = 0 := by
  rw [drop B b u g d hrep hpos hg]
  simp only [relax, current, map_smul, LinearMap.smul_apply, smul_eq_mul, hrep]
  ring

theorem at_relax :
    power B b g d (relax b u g d) = g*d^2/(1+g*b u) := by
  have h := denominator B b u g hrep hpos hg
  unfold power
  rw [drop B b u g d hrep hpos hg]
  simp only [relax, current, map_smul, LinearMap.smul_apply, smul_eq_mul, hrep]
  field_simp
  ring

include hsym in
theorem excess (z : V) :
    power B b g d (relax b u g d + z) =
      g*d^2/(1+g*b u) + B z z + g*(b z)^2 := by
  rw [← at_relax B b u g d hrep hpos hg]
  have he := balance B b u g d hrep hpos hg z
  simp only [power, map_add, LinearMap.add_apply, hsym z (relax b u g d)]
  linear_combination 2*he

include hsym in
theorem minimum (y : V) :
    g*d^2/(1+g*b u) ≤ power B b g d y := by
  have h := excess B b u g d hrep hpos hsym hg (y-relax b u g d)
  rw [add_sub_cancel] at h
  rw [h]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (hpos _))
    (mul_nonneg hg (sq_nonneg _))

omit hrep hpos hg in
/-- A remote observer can be silent at a live contact. -/
theorem remote (c : V →ₗ[ℝ] ℝ) :
    c (relax b u g d) = -g*d*c u/(1+g*b u) := by
  simp only [relax, current, map_smul, smul_eq_mul]
  ring

omit hrep hpos hg in
theorem silent_iff (c : V →ₗ[ℝ] ℝ) (hden : 0 < 1+g*b u)
    (hdrive : g*d ≠ 0) : c (relax b u g d) = 0 ↔ c u = 0 := by
  rw [remote, neg_mul, div_eq_zero_iff, mul_eq_zero]
  simp [hdrive,hden.ne']

#print axioms balance
#print axioms at_relax
#print axioms excess
#print axioms minimum
#print axioms silent_iff
end Holonics.ContactResponse
