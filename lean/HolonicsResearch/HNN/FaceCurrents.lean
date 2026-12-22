import Mathlib.Tactic

/-!
# A finite oriented boundary, viewed at returns or during a stay

The hypotheses supply a positive dual pair at a common positive
eigenvalue. There is no existence, convergence, reversibility or
diagonalizability assumption hiding in the construction.
-/

namespace Holonics.FaceCurrents
open Finset
noncomputable section

variable {I : Type*} [Fintype I]

structure Boundary (I : Type*) [Fintype I] where
  T : I → I → ℝ
  l : I → ℝ
  r : I → ℝ
  rate : ℝ
  weight : ∀ i j, 0 ≤ T i j
  living : ∀ i, 0 < r i
  incoming : ∀ i, 0 < l i
  positive : 0 < rate
  dual : ∑ i, l i * r i = 1
  right : ∀ i, ∑ j, T i j * r j = rate * r i
  left : ∀ j, ∑ i, l i * T i j = rate * l j

variable (b : Boundary I)
def π (i : I) := b.l i * b.r i
def P (i j : I) := b.T i j * b.r j / (b.rate * b.r i)
def J (i j : I) := b.l i * b.T i j * b.r j / b.rate

theorem markov (i : I) : ∑ j, P b i j = 1 := by
  unfold P
  rw [← sum_div,b.right,div_self (mul_pos b.positive (b.living i)).ne']

theorem flux (i j : I) : π b i * P b i j = J b i j := by
  have h := (b.living i).ne'
  have e := b.positive.ne'
  unfold π P J
  field_simp

theorem outflow (i : I) : ∑ j, J b i j = π b i := by
  simp_rw [← flux]
  rw [← mul_sum,markov,mul_one]

theorem inflow (j : I) : ∑ i, J b i j = π b j := by
  have e := b.positive.ne'
  unfold J π
  rw [← sum_div, ← sum_mul, b.left]
  field_simp

/-- Divergence-free need not mean zero edge by edge. -/
theorem orientation (i : I) : ∑ j, (J b i j - J b j i) = 0 := by
  rw [sum_sub_distrib,outflow,inflow,sub_self]

/-- Any consistent change of local scale cancels on the boundary. -/
theorem gauge (g : I → ℝ) (h : ∀ i, 0 < g i) (i j : I) :
    (b.l i / g i) * (g i * b.T i j / g j) * (g j * b.r j) / b.rate =
      J b i j := by
  unfold J
  have p := (h i).ne'
  have q := (h j).ne'
  field_simp

def ticks (d : I → ℝ) := ∑ i, π b i * d i
def occupied (d : I → ℝ) (i : I) := π b i * d i / ticks b d
def drift (d u : I → ℝ) (i : I) := (∑ j, P b i j * (u j - u i)) / d i

theorem elapsed (d : I → ℝ) (h : 0 < ticks b d) : ∑ i, occupied b d i = 1 := by
  unfold occupied
  rw [← sum_div,show ∑ i, π b i * d i = ticks b d from rfl,div_self h.ne']

theorem rate_of_exit (d : I → ℝ) (h : ∀ i, 0 < d i) (i j : I) :
    occupied b d i * (P b i j / d i) = J b i j / ticks b d := by
  rw [← flux]
  unfold occupied
  rw [← mul_div_mul_comm, mul_right_comm (π b i) (d i),
      mul_div_mul_right _ _ (h i).ne']

theorem square (u : I → ℝ) :
    ∑ i, ∑ j, J b i j * (u j - u i)^2 =
      -2 * ∑ i, ∑ j, J b i j * u i * (u j - u i) := by
  have cancel : (∑ i, ∑ j, J b i j * (u j ^ 2 - u i ^ 2)) = 0 := by
    simp_rw [mul_sub, sum_sub_distrib]
    rw [sum_comm]
    simp_rw [← sum_mul, inflow, outflow]
    exact sub_self _
  rw [← zero_add (-2 * _), ← cancel, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

/-- The symmetric budget dissipates exactly the squared jumps.
The oriented component cancels here even when it circulates. -/
theorem dissipation (d u : I → ℝ) (h : ∀ i, 0 < d i) :
    -2 * ∑ i, occupied b d i * u i * drift b d u i =
      (∑ i, ∑ j, J b i j * (u j - u i)^2) / ticks b d := by
  rw [square, mul_div_assoc]
  congr 1
  rw [sum_div]
  refine sum_congr rfl fun i _ => ?_
  unfold drift
  rw [sum_div, mul_sum, sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_div_right_comm, mul_right_comm (occupied b d i) _ _,
      ← mul_assoc, rate_of_exit b d h]
  ring

#print axioms markov
#print axioms flux
#print axioms outflow
#print axioms inflow
#print axioms orientation
#print axioms gauge
#print axioms elapsed
#print axioms rate_of_exit
#print axioms square
#print axioms dissipation
end
end Holonics.FaceCurrents
