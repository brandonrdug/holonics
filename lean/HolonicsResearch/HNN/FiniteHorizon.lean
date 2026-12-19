import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring

/-!
# Carrying a terminal distinction back through a finite graph

Each edge may spend only its arriving mass times the viability of what
comes after. This is a finite backward calculation even on a cyclic graph.
The denominator is an observation too. The path identity is given before
division, so zero rows can be tested rather than assigned a probability.
It describes the measures before apportionment. Rounding a path one edge
at a time has a separate account in HNN.Apportion.
-/

namespace Holonics.FiniteHorizon
open Finset
variable {S : Type*} [Fintype S]
variable (w : S → S → ℕ) (v : S → ℕ)

def value : ℕ → S → ℕ
  | 0, i => v i
  | n+1, i => ∑ j, w i j * value n j

def edge (n : ℕ) (i j : S) := w i j * value w v n j

theorem budget (n : ℕ) (i : S) :
    ∑ j, edge w v n i j = value w v (n+1) i := by rw [value]; rfl

theorem possible (n : ℕ) (i j : S) :
    edge w v n i j ≠ 0 ↔ w i j ≠ 0 ∧ value w v n j ≠ 0 := by
  simp [edge]

def raw (i : S) : List S → ℕ
  | [] => v i
  | j :: p => w i j * raw j p

def offered (i : S) : List S → ℕ
  | [] => 1
  | j :: p => edge w v p.length i j * offered j p

def denominators (i : S) : List S → ℕ
  | [] => 1
  | j :: p => value w v (p.length+1) i * denominators j p

/-- All the intermediate normalisers cancel. A return to a previous site
can occur at a different remaining time and therefore a different value. -/
theorem telescope (i : S) (p : List S) :
    offered w v i p * value w v p.length i = denominators w v i p * raw w v i p := by
  induction p generalizing i with
  | nil => simp [offered, value, denominators, raw]
  | cons j p ih =>
    simp only [List.length_cons, offered, denominators, raw, edge]
    calc
      _ = w i j * value w v (p.length+1) i * (offered w v j p * value w v p.length j) := by ring
      _ = _ := by rw [ih j]; ring

/-- The special case in which the same relative units work at every horizon
has a growth factor. Its powers cannot be dropped from path probabilities. -/
theorem eigen (a : ℕ) (h : ∀ i, ∑ j, w i j * v j = a * v i) (n : ℕ) (i : S) :
    value w v n i = a^n * v i := by
  induction n generalizing i with
  | zero => simp [value]
  | succ n ih =>
    rw [value]
    simp_rw [ih, mul_left_comm (w i _) (a^n)]
    rw [← mul_sum, h, pow_succ, mul_assoc]

/-- A finite terminal difference can be invisible at a coarser boundary
and reappear on withdrawal. Pooling the children would see no change. -/
theorem invisible (a b i : ℕ) (h : i ≤ b) :
    (a+i)+(b-i) = a+b ∧ (a+i = a ↔ i = 0) := by omega

/-- The physical bound used in the historical receiver. If even the
largest contribution can leave while the denominator is held fixed,
deleting any one source and its own budget still leaves positive lift.
The reference population (z,g) is held fixed throughout. -/
theorem survives (z g f n largest : ℕ)
    (positive : n*g < z*(f-largest)) (loss size : ℕ) (le : loss ≤ largest) :
    (n-size)*g < z*(f-loss) := by
  exact lt_of_le_of_lt (Nat.mul_le_mul_right g (Nat.sub_le _ _))
    (lt_of_lt_of_le positive (Nat.mul_le_mul_left z (Nat.sub_le_sub_left le f)))

/-- A reading that counts each successor only after its first observation
uses exactly the exits left after one unit of each kind is set aside. -/
theorem returns (counts : S → ℕ) (seen : ∀ j, 0 < counts j) :
    (∑ j, (counts j - 1)) + Fintype.card S = ∑ j, counts j := by
  have card : Fintype.card S = ∑ _ : S, (1 : ℕ) := by simp
  rw [card, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => Nat.sub_add_cancel (seen j)

#print axioms telescope
#print axioms eigen
#print axioms survives

end Holonics.FiniteHorizon
