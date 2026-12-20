import HolonicsResearch.HNN.ResidualRank
import Mathlib.Tactic.NormNum

/-!
# Permitted motion across an observation

One exchange has two earlier endpoints and two later endpoints.
Its change of table is the outer product of two differences. A list
of exchanges, simultaneous or successive, therefore factors through
the set of exchanges. The endpoints may repeat. Projecting labels
can make one of the differences vanish.

This bound is necessary over any field. It gives no permission to use
a forbidden interaction. Two tables on an alternating hexagon can
have the same margins while every legal rectangle is degenerate.
-/

namespace Holonics.ExchangeGeometry

open Finset Matrix Holonics.ResidualRank

section Motion
variable {I J E K : Type*} [Fintype I] [Fintype J] [Fintype E] [Field K]
  [DecidableEq I] [DecidableEq J]

def difference {A : Type*} [DecidableEq A] (p q a : A) : K :=
  (if a = p then 1 else 0) - (if a = q then 1 else 0)

theorem cancel {A : Type*} [DecidableEq A] [Fintype A] (p q : A) :
    (∑ a, difference p q a : K) = 0 := by
  simp [difference, sum_sub_distrib]

variable (m : Matrix I J K) (a b : E → I) (c d : E → J)

def sources : Matrix I E K := of fun i e => difference (a e) (b e) i
def targets : Matrix E J K := of fun e j => difference (d e) (c e) j

/-- Give a the partner d of b, and b the partner c of a. -/
def after : Matrix I J K := m + sources a b * targets c d

omit [Fintype I] in
theorem row (i : I) :
    ∑ j, after m a b c d i j = ∑ j, m i j := by
  simp only [after, Matrix.add_apply, sum_add_distrib, Matrix.mul_apply]
  rw [sum_comm (f := fun j k => sources a b i k * targets c d k j)]
  simp [← mul_sum, targets, cancel]

omit [Fintype J] in
theorem col (j : J) :
    ∑ i, after m a b c d i j = ∑ i, m i j := by
  simp only [after, Matrix.add_apply, sum_add_distrib, Matrix.mul_apply]
  rw [sum_comm (f := fun i k => sources a b i k * targets c d k j)]
  simp [← sum_mul, sources, cancel]

theorem conservation : charge (after m a b c d) = charge m := by
  simp only [charge, row]

/-- The current moves in a space with one coordinate per exchange. -/
theorem change :
    current (after m a b c d) - current m =
      (charge m • sources a b) * targets c d := by
  rw [Matrix.smul_mul]
  ext i j
  simp only [current, Matrix.sub_apply, of_apply, row, col, conservation,
    Matrix.smul_apply, smul_eq_mul]
  rw [after, Matrix.add_apply]
  ring

theorem dimensions :
    (current (after m a b c d) - current m).rank ≤ Fintype.card E := by
  rw [change]
  exact (rank_mul_le_left _ _).trans (rank_le_card_width _)

theorem to_product (h : current (after m a b c d) = 0) :
    (current m).rank ≤ Fintype.card E := by
  have e := change m a b c d
  rw [h,zero_sub] at e
  have f : current m = (-(charge m • sources a b) : Matrix I E K) * targets c d := by
    rw [Matrix.neg_mul, ← e, neg_neg]
  rw [f]
  exact (rank_mul_le_left _ _).trans (rank_le_card_width _)

theorem collapse (h : charge m = 0) :
    current (after m a b c d) = current m := by
  apply sub_eq_zero.mp
  simp [change,h]

end Motion

section Orbit
variable {G : Type*} [AddGroup G] [Fintype G] (x y : G → ℤ)

def simultaneous (z : G) : ℤ := ∑ i, x i * y (i+z)

/-- Rotate the entire observed right side. Every earlier position
meets every later position once. No independence assumption enters. -/
theorem orbit :
    ∑ z, simultaneous x y z = (∑ i, x i) * (∑ j, y j) := by
  unfold simultaneous
  rw [sum_comm, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [← mul_sum]
  exact congrArg (x i * ·) (Equiv.sum_comp (Equiv.addLeft i) y)

theorem balanced :
    ∑ z, ((Fintype.card G : ℤ)*simultaneous x y z - (∑ i, x i)*(∑ j, y j)) = 0 := by
  rw [sum_sub_distrib, ← mul_sum, orbit]
  simp

end Orbit

namespace Hexagon

def allowed (i j : Fin 3) : Prop := j = i ∨ j.val = (i.val+1)%3

/-- The support has a cycle but no available nontrivial rectangle. -/
theorem blocked (i u j v : Fin 3) (a : allowed i j) (b : allowed i v)
    (c : allowed u j) (d : allowed u v) : i = u ∨ j = v := by
  unfold allowed at *
  omega

theorem no_change {E : Type*} [Fintype E] {K : Type*} [Field K]
    (m : Matrix (Fin 3) (Fin 3) K) (a b c d : E → Fin 3)
    (ok : ∀ i, allowed (a i) (c i) ∧ allowed (a i) (d i) ∧
       allowed (b i) (c i) ∧ allowed (b i) (d i)) :
    after m a b c d = m := by
  ext i j
  rw [after, Matrix.add_apply, Matrix.mul_apply]
  suffices h : ∑ k, sources a b i k * targets c d k j = (0 : K) by rw [h,add_zero]
  apply sum_eq_zero
  intro e _
  obtain ⟨x,y,z,t⟩ := ok e
  rcases blocked _ _ _ _ x y z t with h | h <;>
    simp [sources, targets, difference, h]

def straight : Matrix (Fin 3) (Fin 3) ℚ := of fun i j => if j = i then 1 else 0
def around : Matrix (Fin 3) (Fin 3) ℚ := of fun i j => if j.val = (i.val+1)%3 then 1 else 0

theorem circulation :
    (∀ i j, ¬allowed i j → straight i j = 0 ∧ around i j = 0) ∧
    (∀ i, ∑ j, straight i j = ∑ j, around i j) ∧
    (∀ j, ∑ i, straight i j = ∑ i, around i j) ∧
    current straight 0 0 ≠ current around 0 0 := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i j h
    simp only [allowed,not_or] at h
    simp [straight,around,h.1,h.2]
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    norm_num [straight,around,Fin.ext_iff]
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    norm_num [straight,around,Fin.ext_iff]
  · simp only [current,of_apply,charge,Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    norm_num [straight,around,Fin.ext_iff]

end Hexagon
#print axioms change
#print axioms dimensions
#print axioms collapse
#print axioms balanced
#print axioms Hexagon.no_change
#print axioms Hexagon.circulation

end Holonics.ExchangeGeometry
