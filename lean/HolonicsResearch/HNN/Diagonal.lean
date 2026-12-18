import HolonicsResearch.HNN.Apportion
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# A conserved choice from two observations

Let p and q be measures of total mass A and B. Their product has a
diagonal of mass C. Preserve that diagonal and return all off-diagonal
mass in the proportions of p. A common denominator A²B avoids any
rounding in this construction. The result at i is bounded below by
pᵢ²B and above by (2Apᵢ − pᵢ²)B, even when q gives i nothing. These
bounds become exact for a second measure concentrated at a single port.

For q = p the same calculation describes a choice that keeps a
coincidence and returns the mass of disagreement to the original
distribution. The last statement deals with keeping one physical
place per positive port before sharing the remaining places.
-/
namespace Holonics.Diagonal
open Finset

variable {α : Type*} (s : Finset α) (p q : α → ℕ)

def overlap : ℕ := ∑ i ∈ s, p i * q i

def weight (A B C x y : ℕ) : ℕ := x * (A*y + (A*B-C))

theorem overlap_le {A B : ℕ} (ha : ∑ i ∈ s, p i = A)
    (hb : ∑ i ∈ s, q i = B) : overlap s p q ≤ A*B := by
  calc
    _ ≤ ∑ i ∈ s, p i*B := by
      apply sum_le_sum
      intro i hi
      apply Nat.mul_le_mul_left
      rw [← hb]
      exact single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
    _ = A*B := by rw [← sum_mul,ha]

theorem balance {A B : ℕ} (ha : ∑ i ∈ s, p i = A) (hb : ∑ i ∈ s, q i = B) :
    ∑ i ∈ s, weight A B (overlap s p q) (p i) (q i) = A*A*B := by
  have hc := overlap_le s p q ha hb
  calc
    _ = A * overlap s p q + A * (A*B-overlap s p q) := by
      simp only [weight,mul_add,sum_add_distrib]
      conv_rhs => rhs; lhs; rw [← ha]
      rw [sum_mul, overlap, mul_sum]
      exact congrArg (· + _) (sum_congr rfl (fun i _ ↦ by ring))
    _ = _ := by rw [← mul_add,Nat.add_sub_of_le hc,mul_assoc]

theorem bounds [DecidableEq α] {A B : ℕ} (ha : ∑ i ∈ s, p i = A)
    (hb : ∑ i ∈ s, q i = B) {i : α} (hi : i ∈ s) :
    p i*p i*B ≤ weight A B (overlap s p q) (p i) (q i) ∧
    weight A B (overlap s p q) (p i) (q i) + p i*p i*B ≤ 2*p i*A*B := by
  have hc := overlap_le s p q ha hb
  have hx : p i ≤ A := ha ▸ single_le_sum (f := p) (fun _ _ ↦ Nat.zero_le _) hi
  have hy : q i ≤ B := hb ▸ single_le_sum (f := q) (fun _ _ ↦ Nat.zero_le _) hi
  have hl : p i * q i ≤ overlap s p q :=
    single_le_sum (f := fun j ↦ p j * q j) (fun _ _ ↦ Nat.zero_le _) hi
  have hh : overlap s p q + p i*B ≤ A*q i + A*B := by
    have h := sum_le_sum (s := s.erase i) (f := fun j ↦ p j*q j)
      (g := fun j ↦ p j*B) (fun j hj ↦ Nat.mul_le_mul_left _ (hb ▸
        single_le_sum (f := q) (fun _ _ ↦ Nat.zero_le _) (mem_of_mem_erase hj)))
    rw [← sum_mul] at h
    have e := sum_erase_add _ p hi
    rw [ha] at e
    rw [overlap,← sum_erase_add _ _ hi]
    nlinarith [Nat.mul_le_mul_right (q i) hx,congrArg (· * B) e]
  have hw : A*q i + p i*B ≤ A*B + overlap s p q := by
    nlinarith [Nat.mul_le_mul hx hy, Nat.mul_le_mul_right (B-q i) hx]
  have e := Nat.sub_add_cancel hc
  have bot : p i*B ≤ A*q i+(A*B-overlap s p q) := by omega
  have top : A*q i+(A*B-overlap s p q)+p i*B ≤ 2*A*B := by
    rw [Nat.mul_assoc 2 A B]
    omega
  unfold weight
  constructor
  · rw [mul_assoc]
    exact Nat.mul_le_mul_left _ bot
  · nlinarith [Nat.mul_le_mul_left (p i) top]

theorem support [DecidableEq α] {A B : ℕ} (ha : ∑ i ∈ s, p i = A)
    (hb : ∑ i ∈ s, q i = B) (b : 0 < B) {i : α} (hi : i ∈ s) :
    0 < weight A B (overlap s p q) (p i) (q i) ↔ 0 < p i := by
  constructor
  · intro h
    by_contra! hh
    simp [weight,show p i = 0 by omega] at h
  · intro h
    exact Nat.lt_of_lt_of_le (by positivity) (bounds s p q ha hb hi).1

theorem finer (A B C x y : ℕ) (h : C ≤ A*B) (hx : 0 < x) :
    x*(A*B) < weight A B C x y ↔ C < A*y := by
  unfold weight
  rw [Nat.mul_lt_mul_left hx]
  omega

/-- The lost off-diagonal is exactly what distinguishes the law
from conditioning on agreement alone (`HNN.AgreementRelease`). -/
theorem split (A B C x y : ℕ) (h : C ≤ A*B) :
    weight A B C x y + x*C = A*(x*y) + x*(A*B) := by
  unfold weight
  rw [← mul_add, add_assoc, Nat.sub_add_cancel h]
  ring

open Holonics.Apportion

/-- The order of the supported ports is arbitrary and fixed for
the pass. One place per support point plus a pass over the rest
of the budget. -/
def allot (W D r : ℕ) (xs : List ℕ) : List ℕ :=
  (itinerary (W - xs.length) D r xs).map (· + 1)

private theorem counted (B D r : ℕ) (xs : List ℕ) :
    (itinerary B D r xs).length = xs.length := by
  induction xs generalizing r with
  | nil => rfl
  | cons x xs ih => simp [itinerary,ih]

private theorem paid (xs : List ℕ) :
    (xs.map (· + 1)).sum = xs.sum + xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp [ih]
    omega

/-- The physical shares all survive, sum to the original budget,
and reverse exactly under the reflected phase on a reversed list.
Combine `balance` with `support` to supply the positive list of weights. -/
theorem resolution {W D r : ℕ} {xs : List ℕ} (room : xs.length ≤ W)
    (hr : r < D) (total : xs.sum = D) :
    (∀ k ∈ allot W D r xs, 0 < k) ∧ (allot W D r xs).sum = W ∧
    allot W D (mirror D r) xs.reverse = (allot W D r xs).reverse := by
  have h := closed_itinerary (W-xs.length) hr total
  unfold allot
  refine ⟨?_,?_,?_⟩
  · intro k hk
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hk
    omega
  · rw [paid, counted, h.1, Nat.sub_add_cancel room]
  · rw [List.length_reverse,h.2,List.map_reverse]

#print axioms split
#print axioms resolution

#print axioms balance
#print axioms bounds
#print axioms support
#print axioms finer
end Holonics.Diagonal
