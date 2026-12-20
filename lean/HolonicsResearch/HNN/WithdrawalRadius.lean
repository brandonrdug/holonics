import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring

/-!
# How many places can disappear?

The lower reading gives f out of F. In the historical reading a place
can propose several outcomes. For this one it contributes x, out of a
total y at least x. The new share is V/N. Withdrawing a place removes
its entire contribution from *both* V and N.

Only the total V and the diagonal D, the sum of squares by place, are
needed for a sufficient robustness test. Correlations and repeated
visits inside a place are allowed. The radius counts whole deletions
certified by the test. It need not be the exact breakdown point.
-/

namespace Holonics.WithdrawalRadius
open Finset

def gap (F f N V : ℕ) := F*V - f*N
def price (F f D : ℕ) := (F-f)^2 * D
def radius (F f N V D : ℕ) := (gap F f N V ^ 2 - 1) / price F f D

/-- The subtraction before division is essential at equality. -/
theorem certified {F f N V D k : ℕ} (hk : 0 < k) (hd : 0 < price F f D) :
    k ≤ radius F f N V D ↔ k * price F f D < gap F f N V ^ 2 := by
  rw [radius, Nat.le_div_iff_mul_le hd]
  have := Nat.mul_pos hk hd
  omega

theorem after_loss {F f N V u w : ℕ}
    (hf : f ≤ F) (h₁ : u ≤ V) (h₂ : u ≤ w) (h₃ : w ≤ N)
    (h : (F-f)*u < gap F f N V) :
    f * (N-w) < F * (V-u) := by
  have := Nat.mul_le_mul_left F h₁
  have := Nat.mul_le_mul_left f h₂
  have := Nat.mul_le_mul_left f h₃
  have := Nat.mul_le_mul_right u hf
  rw [gap, Nat.sub_mul] at h
  rw [Nat.mul_sub, Nat.mul_sub]
  omega

section Places
variable {S : Type*} [Fintype S] (x y : S → ℕ)

def total (v : S → ℕ) := ∑ s, v s
def diagonal := ∑ s, x s ^ 2

theorem cost (lost : Finset S) :
    (∑ s ∈ lost, x s) ^ 2 ≤ lost.card * diagonal x := by
  have h := sum_mul_sq_le_sq_mul_sq lost (fun _ => (1 : ℕ)) x
  simp only [one_mul, one_pow, sum_const, Nat.nsmul_eq_mul, mul_one] at h
  exact h.trans (Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ _)))

/-- The positive residual survives any such deletion, including the
loss of the largest contributing places chosen after seeing the data. -/
theorem survives (hxy : ∀ s, x s ≤ y s) (F f k : ℕ) (hf : f ≤ F)
    (hk : 0 < k) (hd : 0 < price F f (diagonal x))
    (ok : k ≤ radius F f (total y) (total x) (diagonal x))
    (lost : Finset S) (hl : lost.card ≤ k) :
    f * (total y - ∑ s ∈ lost, y s) < F * (total x - ∑ s ∈ lost, x s) := by
  apply after_loss hf (sum_le_sum_of_subset (subset_univ _))
    (sum_le_sum fun i _ => hxy i) (sum_le_sum_of_subset (subset_univ _))
  have bound : ((F-f) * ∑ s ∈ lost, x s) ^ 2 < gap F f (total y) (total x) ^ 2 := by
    apply lt_of_le_of_lt _ ((certified hk hd).mp ok)
    rw [mul_pow, price, mul_left_comm k]
    exact Nat.mul_le_mul_left _ ((cost x lost).trans (Nat.mul_le_mul_right _ hl))
  by_contra! no
  exact (not_le_of_gt bound) (Nat.pow_le_pow_left no _)

end Places

/-- Independent changes of unit on the two sides preserve every
certified depth. The diagonal changes quadratically with the votes. -/
theorem rescale (F f N V D a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    radius (a*F) (a*f) (b*N) (b*V) (b^2*D) = radius F f N V D := by
  have e : gap (a*F) (a*f) (b*N) (b*V) = a*b * gap F f N V := by
    rw [gap, gap, Nat.mul_sub, show a*F*(b*V) = a*b*(F*V) by ring,
        show a*f*(b*N) = a*b*(f*N) by ring]
  have g : price (a*F) (a*f) (b^2*D) = (a*b)^2 * price F f D := by
    rw [price, price, ← Nat.mul_sub]
    ring
  by_cases h : price F f D = 0
  · simp [radius, g, h]
  have hp := Nat.pos_of_ne_zero h
  have hz : 0 < (a*b)^2 := Nat.pow_pos (Nat.mul_pos ha hb)
  have hg : 0 < price (a*F) (a*f) (b^2*D) := g.symm ▸ Nat.mul_pos hz hp
  have same (k : ℕ) : k ≤ radius (a*F) (a*f) (b*N) (b*V) (b^2*D) ↔
      k ≤ radius F f N V D := by
    by_cases hk : k = 0
    · simp [hk]
    rw [certified (Nat.pos_of_ne_zero hk) hg, certified (Nat.pos_of_ne_zero hk) hp,
      e, g, mul_pow (a*b) (gap F f N V), mul_left_comm k]
    exact Nat.mul_lt_mul_left hz
  exact le_antisymm ((same _).mp le_rfl) ((same _).mpr le_rfl)

/-- With n equally funded, unanimous places the bound is sharp. -/
theorem unanimous (F f n w : ℕ) (hf : f < F) (hn : 0 < n) (hw : 0 < w) :
    radius F f (n*w) (n*w) (n*w^2) = n-1 := by
  have hp : 0 < price F f (n*w^2) :=
    Nat.mul_pos (Nat.pow_pos (Nat.sub_pos_of_lt hf)) (Nat.mul_pos hn (Nat.pow_pos hw))
  have h : gap F f (n*w) (n*w) ^ 2 = n * price F f (n*w^2) := by
    rw [gap, ← Nat.sub_mul, price]
    ring
  have high : ¬n ≤ radius F f (n*w) (n*w) (n*w^2) := by
    rw [certified hn hp,h]
    exact lt_irrefl _
  have low : n-1 ≤ radius F f (n*w) (n*w) (n*w^2) := by
    by_cases h1 : n = 1
    · simp [h1]
    rw [certified (by omega) hp,h]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hp
  omega

/-- No positive certificate is possible for one place witnessing
itself, even if that place carries most of the observed mass. -/
theorem room {F f N V D k : ℕ} (hk : 0 < k) (hd : 0 < price F f D)
    (h : V ≤ N) (ok : k ≤ radius F f N V D) : k*D < V^2 := by
  have le : gap F f N V ≤ (F-f)*V := by
    rw [gap,Nat.sub_mul]
    exact Nat.sub_le_sub_left (Nat.mul_le_mul_left f h) _
  have bound := lt_of_lt_of_le ((certified hk hd).mp ok) (Nat.pow_le_pow_left le 2)
  rw [price, mul_left_comm k, mul_pow] at bound
  by_contra! bad
  exact (not_le_of_gt bound) (Nat.mul_le_mul_left _ bad)

/-- The share measured in units of the diagonal is clipped at the
actual total of agreeing pairs from different places. -/
def approved (F f N V D : ℕ) := min (V^2-D) (radius F f N V D * D)

theorem payable {F f N V D : ℕ} (hd : 0 < price F f D) (h : V ≤ N) :
    0 < approved F f N V D ↔ price F f D < gap F f N V ^ 2 := by
  rw [← one_mul (price F f D), ← certified (by decide : 0 < 1) hd]
  have pos : 0 < D := Nat.pos_of_mul_pos_left hd
  constructor
  · intro ok
    exact Nat.pos_of_mul_pos_right (lt_of_lt_of_le ok (min_le_right _ _))
  · intro ok
    have hu := room (by decide : 0 < 1) hd h ok
    rw [one_mul] at hu
    exact lt_min (Nat.sub_pos_of_lt hu) (Nat.mul_pos ok pos)

theorem scale_approved (F f N V D a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    approved (a*F) (a*f) (b*N) (b*V) (b^2*D) = b^2 * approved F f N V D := by
  rw [approved, approved, rescale _ _ _ _ _ _ _ ha hb, mul_pow, ← Nat.mul_sub,
    mul_left_comm (radius F f N V D)]
  rcases le_total (V^2-D) (radius F f N V D * D) with h | h
  · rw [min_eq_left h, min_eq_left (Nat.mul_le_mul_left _ h)]
  · rw [min_eq_right h, min_eq_right (Nat.mul_le_mul_left _ h)]

/-- With three unit places, two for this exit, the share stays
above two fifths after any single deletion. The quadratic bound
alone does not certify this. -/
theorem conservative :
    radius 5 2 3 2 2 = 0 ∧ 2*(3-1) < 5*(2-1 : ℕ) ∧ 2*(3-1) < 5*(2-0 : ℕ) := by
  decide

#print axioms survives
#print axioms rescale
#print axioms unanimous
#print axioms payable
#print axioms scale_approved

end Holonics.WithdrawalRadius
