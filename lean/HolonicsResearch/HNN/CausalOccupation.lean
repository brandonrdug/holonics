import Mathlib.Tactic

/-!
# Two observations of a face

A completed passage contributes one event, but it can be encountered
at each tick it occupies. Width alone cannot specify both measures.
All identities below are finite. No stationarity or normality is
assumed of a data stream.
-/

namespace Holonics.CausalOccupation
open Finset

/-- A label-blind reading natural under every grouping has the same
share f(n) on an n-cell set in any partition (merge its complement).
The two ways to group a three-part partition force additivity.
Thus a nonlinear preference needs an additional observable. -/
theorem only_width {W : ℕ} (hw : 0 < W) (f : ℕ → ℚ)
    (unit : f W = 1)
    (glue : ∀ a b : ℕ, a+b ≤ W → f (a+b) = f a + f b) :
    ∀ n ≤ W, f n = (n : ℚ)/W := by
  have times (k : ℕ) (h : k ≤ W) : f k = (k : ℚ)*f 1 := by
    induction k with
    | zero =>
      have e := glue 0 0 (by omega)
      norm_num at e ⊢
      linarith
    | succ k ih =>
      rw [glue k 1 h,ih (by omega),Nat.cast_succ]
      ring
  have e := times W le_rfl
  rw [unit] at e
  intro n hn
  rw [times n hn, eq_div_iff (by positivity : (W : ℚ) ≠ 0)]
  calc
    _ = n * ((W : ℚ)*f 1) := by ring
    _ = _ := by rw [← e,mul_one]

/-- If the phase origins move, equal lengths alone no longer
determine the amount of contact. -/
theorem origin :
    let a := ({0,1} : Finset ℕ)
    let b := ({2,3} : Finset ℕ)
    a.card = b.card ∧ (a ∪ a).card = 2 ∧ (a ∪ b).card = 4 := by decide

variable {E : Type*}

def count (S : Finset E) (m : E → ℕ) := ∑ i ∈ S, m i
def exposure (S : Finset E) (m d : E → ℕ) := ∑ i ∈ S, m i*d i
def alive (S : Finset E) (m d : E → ℕ) (t : ℕ) :=
  ∑ i ∈ S, if t < d i then m i else 0

/-- The exact area under survival, including censoring at h. -/
theorem elapsed (S : Finset E) (m d : E → ℕ) (h : ℕ) :
    ∑ t ∈ range h, alive S m d t = exposure S m (fun i => min h (d i)) := by
  unfold alive exposure
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter,show (range h).filter (fun t => t < d i) = range (min h (d i)) by
        ext t; simp]
  simp [mul_comm]

/-- Restrict, then aggregate a tick exposure. The ratio of tick
odds to event odds is the ratio of the conditional means, even if
the two populations have different cardinalities. -/
theorem odds (a b x y : ℚ) (ha : 0 < a) (hb : 0 < b) (hy : 0 < y) :
    (x/y)/(a/b) = (x/a)/(y/b) := by
  field_simp

/-- Recording only exposure does not determine the return law.
Both pairs have two events, four ticks, different survival tails. -/
theorem equal_area :
    let a : Bool → ℕ := fun b => if b then 1 else 3
    let b : Bool → ℕ := fun _ => 2
    let m : Bool → ℕ := fun _ => 1
    exposure univ m a = exposure univ m b ∧
    alive univ m a 2 = 1 ∧ alive univ m b 2 = 0 := by decide

/-- Total visits in an interval and their occupied cells form
different measures. Split exposures by true (hidden) path type. -/
theorem partition [DecidableEq E] (A B : Finset E) (m d : E → ℕ)
    (h : Disjoint A B) :
    count (A ∪ B) m = count A m + count B m ∧
    exposure (A ∪ B) m d = exposure A m d + exposure B m d := by
  exact ⟨sum_union h,sum_union h⟩

#print axioms only_width
#print axioms origin
#print axioms elapsed
#print axioms odds
#print axioms equal_area
#print axioms partition
end Holonics.CausalOccupation
