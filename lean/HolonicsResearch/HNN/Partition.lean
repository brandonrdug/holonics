import HolonicsResearch.HNN.Exposure
import HolonicsResearch.HNN.Apportion
import Mathlib.Tactic

/-!
# One authority over a partition

The renewable clock prices the realised exit. All exit prices are positive
and sum to the same budget. The portable clock uses the cost of a direct
table versus the total cost of its extensions. Even a finite lookup for
the logarithm gives a direct price depending only on the multiset. This
statement concerns the final price, not the forecasts made on the way.
-/

namespace Holonics.Partition
open Finset

section Payment
variable {I : Type*} [Fintype I]

/-- One stake shared across all siblings, at the same instant. -/
theorem step {p q v : I → ℕ} {u w : ℕ} (hq : ∑ i, q i = u)
    (h : ∀ i, p i * v i ≤ q i * w) :
    ∑ i, p i * v i ≤ u * w := by
  exact (sum_le_sum (fun i _ => h i)).trans_eq (by rw [← sum_mul,hq])

/-- Continue at each possible exit. Histories are newest first. -/
def readings (p : List I → I → ℕ) (f : List I → ℕ) : ℕ → List I → ℕ
  | 0,x => f x
  | n+1,x => ∑ i, p x i * readings p f n (i::x)

/-- All histories share the budget, including in a nonstationary law.
Freeze at a first hit to count that hit once. -/
theorem history {p q : List I → I → ℕ} {w event : List I → ℕ} {fee u : ℕ}
    (full : ∀ x, ∑ i, q x i = u) (pay : ∀ x i, p x i * w (i::x) ≤ q x i * w x)
    (hit : ∀ x, fee * event x ≤ w x) (n : ℕ) (x : List I) :
    fee * readings p event n x ≤ u^n * w x := by
  induction n generalizing x with
  | zero => simpa [readings] using hit x
  | succ n ih =>
    rw [readings, mul_sum]
    calc
      _ = ∑ i, p x i * (fee * readings p event n (i::x)) :=
        sum_congr rfl (fun _ _ => by ring)
      _ ≤ ∑ i, p x i * (u^n * w (i::x)) :=
        sum_le_sum (fun i _ => Nat.mul_le_mul_left _ (ih _))
      _ = u^n * (∑ i, p x i * w (i::x)) := by
        rw [mul_sum]
        exact sum_congr rfl (fun _ _ => by ring)
      _ ≤ u^n * (u * w x) := Nat.mul_le_mul_left _ (step (full x) (pay x))
      _ = _ := by ring

end Payment

section Portable
variable {I J : Type*} [DecidableEq I]

def visit (c : I → ℕ) (i : I) : I → ℕ :=
  fun j => if j = i then c j + 1 else c j

/-- The log table can have any precision. q is the number of unit
pseudocounts, one per possible return. -/
def charge (log : ℕ → ℤ) (q : ℕ) (c : I → ℕ) (n : ℕ) : List I → ℤ
  | [] => 0
  | i::xs => log (n+q) - log (c i + 1) + charge log q (visit c i) (n+1) xs

theorem perm (log : ℕ → ℤ) (q : ℕ) (c : I → ℕ) (n : ℕ)
    {xs ys : List I} (h : xs.Perm ys) :
    charge log q c n xs = charge log q c n ys := by
  induction h generalizing c n with
  | nil => rfl
  | cons a h ih => simp only [charge,ih]
  | swap a b xs =>
    by_cases e : a = b
    · subst b; rfl
    have commute : visit (visit c b) a = visit (visit c a) b := by
      funext i
      simp only [visit]
      split_ifs <;> rfl
    simp only [charge,commute]
    rw [show visit c b a = c a by simp [visit,e],
        show visit c a b = c b by simp [visit,Ne.symm e]]
    abel
  | trans _ _ ih ih' => exact (ih c n).trans (ih' c n)

/-- All prefix addresses at once. The addresses and the outcomes of
each receipt must be held fixed when changing its date. -/
theorem all_prices {A : Type*} (log : ℕ → ℤ) (q : ℕ)
    (reaches : J → A → Bool) (outcome : A → I)
    {xs ys : List A} (h : xs.Perm ys) :
    (fun j => charge log q 0 0 ((xs.filter (reaches j)).map outcome)) =
    (fun j => charge log q 0 0 ((ys.filter (reaches j)).map outcome)) := by
  funext j
  exact perm log q _ _ ((h.filter (reaches j)).map outcome)

end Portable

#print axioms history
#print axioms perm
#print axioms all_prices
end Holonics.Partition
