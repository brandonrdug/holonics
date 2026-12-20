import Mathlib.Tactic

/-!
# How long a vote lasts

A separately justified name has t corroborations for the whole
unit. On n letters let one of the t cases stand open to a different
reading, and split that case into n possible positions for the first
difference. At position j the allowed fraction is 1/(tn-j).

Count positions on the free part of the text budget only. The
product below is the volume over separate choices along the
specified prefix. It is not a statement about the distribution
of a particular deterministic remainder.
-/

namespace Holonics.SpellingBudget
open Finset

/-- A finite wave can cap the divisor without changing any transfer.
At least one position has already been reserved. -/
theorem saturated {outside wave : ℕ} (small : outside < wave) (clock : ℕ) :
    outside / min clock wave = outside / clock := by
  rcases le_total clock wave with e|e
  · rw [min_eq_left e]
  · rw [min_eq_right e,Nat.div_eq_of_lt small,Nat.div_eq_of_lt (small.trans_le e)]

/-- The other exits keep the floor of their common allowance. The
remainder increases the designated exit by a known fraction. -/
theorem account {u o d : ℕ} (portion : o ≤ u) (pos : 0 < d) :
    d * (u-o/d) = (d-1)*u + (u-o) + o%d := by
  have eq := Nat.mod_add_div o d
  rw [Nat.mul_sub,Nat.sub_mul,Nat.one_mul]
  have enough := Nat.mul_le_mul_right u (show 1 ≤ d from pos)
  rw [Nat.one_mul] at enough
  omega

/-- Every side budget is allowed to differ from the preceding one.
The factors telescope on the common prefix. -/
theorem prefix_bound (u a : ℕ → ℕ) (D m : ℕ) (hm : m ≤ D)
    (step : ∀ j < m, (D-j-1)*u j ≤ (D-j)*a j) :
    (D-m)*(∏ j ∈ range m, u j) ≤ D*(∏ j ∈ range m, a j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have p := ih (by omega) (fun j hj => step j (by omega))
    have q := step m (by omega)
    rw [prod_range_succ,prod_range_succ]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < D-m by omega)
    calc
      _ = ((D-m)*(∏ j ∈ range m, u j)) * ((D-m-1)*u m) := by
        rw [show D-(m+1) = D-m-1 by omega]
        ring
      _ ≤ (D*(∏ j ∈ range m, a j)) * ((D-m)*a m) := Nat.mul_le_mul p q
      _ = _ := by ring

/-- The unreserved area of the word is at least (t-1)/t of
the full product of the unreserved text budgets. -/
theorem whole {n t : ℕ} (length : 0 < n) (tests : 0 < t) (u o : ℕ → ℕ)
    (portion : ∀ j < n, o j ≤ u j) :
    (t-1)*(∏ j ∈ range n, u j) ≤
    t*(∏ j ∈ range n, (u j-o j/(t*n-j))) := by
  have paid : n ≤ t*n := by simpa using Nat.mul_le_mul_right n (show 1 ≤ t from tests)
  have p := prefix_bound u (fun j => u j-o j/(t*n-j)) (t*n) n paid (by
    intro j hj
    rw [account (portion j hj) (by omega)]
    omega)
  apply Nat.le_of_mul_le_mul_left _ length
  calc
    _ = (t*n-n)*(∏ j ∈ range n, u j) := by rw [← mul_assoc, mul_comm n (t-1),Nat.sub_mul,one_mul]
    _ ≤ _ := p
    _ = _ := by ring

/-- All positions common to every contiguous placement of a given
width. The two extreme placements already give the exact test. -/
theorem common {width wave r : ℕ} (fits : width ≤ wave) :
    (∀ start, start+width ≤ wave → start ≤ r ∧ r < start+width) ↔
      wave-width ≤ r ∧ r < width := by
  constructor
  · intro h
    have lo := h (wave-width) (by omega)
    have hi := h 0 (by omega)
    omega
  · intro h start stop
    omega

/-- A position meeting this condition is forced no matter how all
other ports are ordered. The one at the front is the reserved cell. -/
theorem forced {u o d wave r start : ℕ}
    (fits : start + (1+(u-o/d)) ≤ wave)
    (lo : wave - (1+(u-o/d)) ≤ r) (hi : r < 1+(u-o/d)) :
    start ≤ r ∧ r < start + (1+(u-o/d)) :=
  (common (show 1+(u-o/d) ≤ wave by omega)).mpr ⟨lo,hi⟩ start fits

#print axioms common
#print axioms forced
#print axioms saturated
#print axioms account
#print axioms prefix_bound
#print axioms whole
end Holonics.SpellingBudget
