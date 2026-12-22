import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Spend an admission once

On a fixed observed path, p and q give the two conditional masses
of the observed outcome, each indexed by the same past. The first
part concerns the ideal law. The second concerns integer delivery,
where the ideal telescope need no longer hold.
-/

namespace Holonics.PathWitness
open Finset
noncomputable section

def mass (b a : ℝ) (p q : ℕ → ℝ) (n : ℕ) :=
  b * ∏ i ∈ range n, p i + a * ∏ i ∈ range n, q i

theorem step (b a : ℝ) (p q : ℕ → ℝ) (n : ℕ) :
    mass b a p q (n+1) =
      (b * ∏ i ∈ range n, p i) * p n + (a * ∏ i ∈ range n, q i) * q n := by
  simp [mass, prod_range_succ, mul_assoc]

/-- The products can be unnormalized cell counts. A common
denominator at each step cancels from the two responsibilities. -/
theorem path (f : ℕ → ℝ) (n : ℕ) (h : ∀ i < n, f i ≠ 0) :
    (∏ i ∈ range n, f (i+1) / f i) * f 0 = f n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, mul_right_comm, ih (fun i hi => h i (by omega))]
    exact mul_div_cancel₀ _ (h n (by omega))

/-- On one episode, the excess cost against the base is bounded
by the admission cost. There is no per-letter tax in this law. -/
theorem insurance {b a P Q : ℝ} (hb : 0 < b) (ha : 0 ≤ a)
    (hp : 0 < P) (hq : 0 ≤ Q) :
    Real.log P - Real.log ((b*P+a*Q)/(b+a)) ≤ -Real.log (b/(b+a)) := by
  have hs : 0 < b+a := by positivity
  have h : b/(b+a)*P ≤ (b*P+a*Q)/(b+a) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hs.le
  have g := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) hp.ne'] at g
  linarith

/-- A reset can invent a path that neither witness permits. -/
theorem splice :
    let p : ℕ → ℚ := fun i => if i = 0 then 1 else 0
    let q : ℕ → ℚ := fun i => if i = 0 then 0 else 1
    ((p 0 * p 1 + q 0 * q 1)/2 = 0) ∧
    ((p 0 + q 0)/2 * ((p 1 + q 1)/2) = 1/4) := by norm_num

/-- Endpoints are rounded together in the native port order. -/
def edge (b a L U : ℕ) := (b*L + a*U) / (b+a)

theorem closes (b a W : ℕ) (h : 0 < b+a) : edge b a W W = W := by
  rw [edge, ← add_mul, Nat.mul_div_cancel_left _ h]

theorem bounds (b a L U p q : ℕ) (h : 0 < b+a) :
    min p q + edge b a L U ≤ edge b a (L+p) (U+q) ∧
    edge b a (L+p) (U+q) ≤ max p q + edge b a L U := by
  have add (k : ℕ) : k + edge b a L U = (b*L + a*U + (b+a)*k)/(b+a) := by
    rw [Nat.add_mul_div_left _ _ h, add_comm, edge]
  rw [add,add]
  unfold edge
  simp only [mul_add, add_mul]
  constructor
  · apply Nat.div_le_div_right
    have x := Nat.mul_le_mul_left b (min_le_left p q)
    have y := Nat.mul_le_mul_left a (min_le_right p q)
    omega
  · apply Nat.div_le_div_right
    have x := Nat.mul_le_mul_left b (le_max_left p q)
    have y := Nat.mul_le_mul_left a (le_max_right p q)
    omega

/-- Exact threshold test after two divisions. The first remainder
r belongs to a/(b+a), the second d to the coarse endpoint. In
particular, one may not discard r before deciding a crossing. -/
theorem cross {b a L U W k r v d : ℕ} (h : 0 < b+a) (hw : 0 < W)
    (hk : k ≤ W) (share : W*a = k*(b+a)+r)
    (part : (W-k)*L + k*U = v*W + d) (t : ℕ) :
    t ≤ edge b a L U ↔ t*W*(b+a) + r*L ≤ (v*W+d)*(b+a) + r*U := by
  have e : (v*W+d)*(b+a)+r*U = W*(b*L+a*U)+r*L := by
    have x := congrArg (· * L) share
    have y := congrArg (· * U) share
    have z := congrArg (fun j => j*L*(b+a)) (Nat.sub_add_cancel hk)
    rw [← part]
    linarith only [x,y,z]
  rw [e, Nat.add_le_add_iff_right,show t*W*(b+a)=W*(t*(b+a)) by ring,
      mul_le_mul_iff_right₀ hw, edge, Nat.le_div_iff_mul_le h]

#print axioms step
#print axioms path
#print axioms insurance
#print axioms splice
#print axioms closes
#print axioms bounds
#print axioms cross
end
end Holonics.PathWitness
