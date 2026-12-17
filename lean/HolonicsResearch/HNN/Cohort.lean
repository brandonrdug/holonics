import HolonicsResearch.HNN.Comparison
import HolonicsResearch.HNN.OrderedContact
import Mathlib.Tactic

/-!
# Reassigning an interval without replaying its past

A teacher can be nonlinear in the current constitution. It need only
return a displacement which can be withdrawn. The record keeps actual
displacements in the material coordinates. Re-evaluating a gradient at
the final state generally cannot undo a trajectory.

The analysis below concerns the algebra of updates, contacts, and a
single cut with fixed directions. The decision to split is empirical.
-/

namespace Holonics.Cohort

section History

variable {S A : Type*} [AddGroup S]

/-- State after listening once, in order. -/
def listen (step : S → A → S) (w : S) : List A → S
  | [] => w
  | x :: xs => listen step (w + step w x) xs

/-- The record is chronological. The gradient was computed at its own state. -/
def journal (step : S → A → S) (w : S) : List A → List S
  | [] => []
  | x :: xs => step w x :: journal step (w + step w x) xs

theorem withdraw (step : S → A → S) (w : S) (xs : List A) :
    (journal step w xs).reverse.foldl (· - ·) (listen step w xs) = w := by
  induction xs generalizing w with
  | nil => rfl
  | cons x xs ih =>
    simp only [journal, listen, List.reverse_cons, List.foldl_append, ih, List.foldl_cons, List.foldl_nil]
    exact add_sub_cancel_right w _

/-- Re-evaluate the retained subsequence from the restored boundary.
No commutation between updates, even on unrelated examples, is needed. -/
theorem reassign (step : S → A → S) (w : S) (xs : List A) (keep : A → Bool) :
    let back := (journal step w xs).reverse.foldl (· - ·) (listen step w xs)
    listen step back (xs.filter keep) = listen step w (xs.filter keep) := by
  simp only [withdraw]

/-- A released high digit alone is insufficient even for a fixed increment. -/
theorem incomplete {u : ℕ} (h : 1 < u) :
    (0 : ℕ) / u = (u-1)/u ∧ (0+1)/u ≠ (u-1+1)/u := by
  rw [Nat.sub_add_cancel (by omega : 1 ≤ u), Nat.div_self (by omega),
      Nat.div_eq_of_lt (by omega : u-1 < u), Nat.div_eq_of_lt (by omega : 0+1 < u)]
  simp

end History

/-- One pair of contacts on the same observation. -/
abbrev Fit := ℤ × ℤ

def fit (xs : List Fit) (k : ℕ) : ℤ :=
  ((xs.take k).map Prod.fst).sum + ((xs.drop k).map Prod.snd).sum

def advantage (xs : List Fit) (k : ℕ) : ℤ :=
  ((xs.take k).map (fun x => x.1-x.2)).sum

theorem prefix_fit (xs : List Fit) (k : ℕ) :
    fit xs k = (xs.map Prod.snd).sum + advantage xs k := by
  induction k generalizing xs with
  | zero => simp [fit, advantage]
  | succ k ih =>
    cases xs with
    | nil => simp [fit, advantage]
    | cons x xs =>
      specialize ih xs
      simp only [fit, advantage, List.take_succ_cons, List.drop_succ_cons, List.map_cons,
        List.sum_cons] at ih ⊢
      omega

theorem optimal (xs : List Fit) (a b : ℕ) :
    fit xs a ≤ fit xs b ↔ advantage xs a ≤ advantage xs b := by
  rw [prefix_fit, prefix_fit]
  omega

section Contacts
open Finset

variable {I D : Type*} [Fintype I] [Fintype D] [DecidableEq I]

/-- The contact numerator used to judge a group's internal spread,
without giving an observation credit for agreeing with itself. -/
theorem other_pairs (x : I → D → ℤ) :
    ∑ d, (∑ i, x i d)^2 - ∑ i, ∑ d, (x i d)^2 =
      ∑ i, ∑ j ∈ univ.erase i, ∑ d, x i d * x j d := by
  calc
    _ = (∑ i, ∑ j, ∑ d, x i d * x j d) - ∑ i, ∑ d, (x i d)^2 := by
      congr 1
      simp only [sq, sum_mul, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      apply sum_congr rfl
      intro d _
      exact mul_comm _ _
    _ = _ := by
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      rw [sum_erase_eq_sub (mem_univ i)]
      simp only [sq]

end Contacts

#print axioms withdraw
#print axioms reassign
#print axioms optimal
#print axioms other_pairs

section Projection

open Finset Holonics.OrderedContact
variable {T D : Type*} [Fintype T] [Fintype D]

theorem row_zero (x : T → D → ℤ) (i : T) :
    ∑ j, contrast x i j = 0 := by
  have commute : ∑ j, ∑ k, x k j = ∑ k, ∑ j, x k j := sum_comm
  simp only [contrast_fast, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const,
    card_univ, nsmul_eq_mul, commute]
  ring

theorem column_zero (x : T → D → ℤ) (j : D) :
    ∑ i, contrast x i j = 0 := by
  simp only [contrast_fast, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const,
    card_univ, nsmul_eq_mul]
  ring

/-- An additive shift stored by the two axes and the interaction left over
after removing them have no cross term in the squared norm. -/
theorem independent (x : T → D → ℤ) (a : T → ℤ) (b : D → ℤ) :
    ∑ i, ∑ j, (a i + b j) * contrast x i j = 0 := by
  simp only [add_mul, sum_add_distrib]
  rw [sum_comm (f := fun i j => b j * contrast x i j)]
  simp only [← mul_sum, row_zero, column_zero, mul_zero, sum_const_zero, add_zero]

theorem diagonal (x y : T → D → ℤ) :
    ∑ i, ∑ j, y i j * contrast x i j =
    (Fintype.card T : ℤ) * Fintype.card D * (∑ i, ∑ j, y i j * x i j)
    - (Fintype.card T : ℤ) * (∑ i, (∑ j, y i j) * (∑ j, x i j))
    - (Fintype.card D : ℤ) * (∑ j, (∑ i, y i j) * (∑ i, x i j))
    + (∑ i, ∑ j, y i j) * (∑ i, ∑ j, x i j) := by
  have dist (i : T) (j : D) :
      y i j * contrast x i j =
      Fintype.card T * (Fintype.card D : ℤ) * (y i j * x i j)
        - Fintype.card T * (y i j * ∑ l, x i l)
        - Fintype.card D * (y i j * ∑ k, x k j)
        + y i j * ∑ k, ∑ l, x k l := by
    rw [contrast_fast]
    ring
  simp only [dist, sum_add_distrib, sum_sub_distrib]
  rw [sum_comm (f := fun i j => (Fintype.card D : ℤ) * (y i j * ∑ k, x k j))]
  simp only [← mul_sum, ← sum_mul]

/-- The exact squared norm evaluated from marginal counts in the C
 * receiver. The classifier's proposed split compares the expression
 * in parentheses with the complementary additive energy. -/
theorem interaction_energy (x : T → D → ℤ) :
    ∑ i, ∑ j, (contrast x i j)^2 =
    (Fintype.card T : ℤ) * Fintype.card D *
      (Fintype.card T * (Fintype.card D : ℤ) * (∑ i, ∑ j, (x i j)^2)
      - Fintype.card T * (∑ i, (∑ j, x i j)^2)
      - Fintype.card D * (∑ j, (∑ i, x i j)^2)
      + (∑ i, ∑ j, x i j)^2) := by
  simp only [sq]
  rw [diagonal x (contrast x)]
  simp only [row_zero, column_zero, zero_mul, sum_const_zero, mul_zero, sub_zero, add_zero]
  simp_rw [mul_comm (contrast x _ _) (x _ _)]
  rw [diagonal x x]

end Projection

#print axioms independent
#print axioms interaction_energy
end Holonics.Cohort
