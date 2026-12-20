import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Range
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

section Alternatives

/-! An aperture consists of the live ports. Pair two distinct ports.
In a common phase coordinate the pair is open while at least one of
the ports is open. Count those phases, then sum over the alternatives.
This is a terminal calculation on a competition graph. An edge need
not correspond to consecutive symbols in a text. -/

variable [DecidableEq S] (f : S → ℕ)

def contact (i j : S) := if i = j then 0 else max (f i) (f j)
def duration (i : S) := ∑ j ∈ univ.erase i, max (f i) (f j)
def offer (i : S) := f i * duration f i

omit [Fintype S] [DecidableEq S] in
theorem phases (i j : S) :
    (range (f i) ∪ range (f j)).card = max (f i) (f j) := by
  have h : range (f i) ∪ range (f j) = range (max (f i) (f j)) := by
    ext k
    simp
  rw [h,card_range]

theorem backward (i : S) : value (contact f) (fun _ => 1) 1 i = duration f i := by
  rw [value,duration]
  simp only [value, mul_one]
  rw [← sum_erase_add _ _ (mem_univ i)]
  simp only [contact, ↓reduceIte, add_zero]
  exact sum_congr rfl fun _ h => if_neg (mem_erase.mp h).1.symm

/-- A descending sweep replaces the quadratic list of contacts by
one running sum and the count of later ports. Ties can go either way. -/
theorem sweep (i : S) (earlier later : Finset S) (cover : univ.erase i = earlier ∪ later)
    (apart : Disjoint earlier later) (large : ∀ j ∈ earlier, f i ≤ f j)
    (small : ∀ j ∈ later, f j ≤ f i) :
    duration f i = (∑ j ∈ earlier, f j) + later.card * f i := by
  rw [duration, cover, sum_union apart]
  congr 1
  · exact sum_congr rfl fun j hj => max_eq_right (large j hj)
  · rw [← Nat.nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun j hj => max_eq_left (small j hj)

theorem common (i j : S) (h : i ≠ j) :
    duration f i = (∑ k ∈ (univ.erase i).erase j, max (f i) (f k)) + max (f i) (f j) :=
  (sum_erase_add _ _ (mem_erase.mpr ⟨h.symm,mem_univ _⟩)).symm

theorem ordered {i j : S} (h : f i ≤ f j) :
    duration f i ≤ duration f j ∧ f i * duration f j ≤ f j * duration f i := by
  by_cases same : i = j
  · simp [same]
  rw [common f i j same, common f j i (Ne.symm same), erase_right_comm, max_comm (f j) (f i)]
  constructor
  · exact Nat.add_le_add_right (sum_le_sum fun k _ => max_le_max h (le_refl _)) _
  · rw [mul_add, mul_add, mul_sum, mul_sum]
    refine Nat.add_le_add (sum_le_sum fun k _ => ?_) (Nat.mul_le_mul_right _ h)
    rcases le_total (f j) (f k) with e | e
    · rw [max_eq_right e, max_eq_right (h.trans e)]
      exact Nat.mul_le_mul_right _ h
    · rw [max_eq_left e, mul_comm]
      exact Nat.mul_le_mul_left _ (le_max_left _ _)

/-- Bounds on the odds before the final reservation and rounding.
With two ports both receive the same duration. -/
theorem odds {i j : S} (h : f i ≤ f j) :
    offer f i * f j ≤ offer f j * f i ∧
      offer f j * f i ^ 2 ≤ offer f i * f j ^ 2 := by
  have p := ordered f h
  unfold offer
  constructor
  · calc
      _ = (f i * f j) * duration f i := by ring
      _ ≤ (f i * f j) * duration f j := Nat.mul_le_mul_left _ p.1
      _ = _ := by ring
  · calc
      _ = (f i * f j) * (f i * duration f j) := by ring
      _ ≤ (f i * f j) * (f j * duration f i) := Nat.mul_le_mul_left _ p.2
      _ = _ := by ring

theorem two (a : Bool → ℕ) : duration a false = duration a true := by
  have e : (univ : Finset Bool).erase true = {false} := by decide
  have t : (univ : Finset Bool).erase false = {true} := by decide
  simp only [duration,t,e,sum_singleton]
  exact max_comm _ _

theorem scale (i : S) (r : ℕ) : offer (fun j => r * f j) i = r^2 * offer f i := by
  have one (j : S) : max (r*f i) (r*f j) = r * max (f i) (f j) := by
    rcases le_total (f i) (f j) with h | h
    · rw [max_eq_right h, max_eq_right (Nat.mul_le_mul_left _ h)]
    · rw [max_eq_left h, max_eq_left (Nat.mul_le_mul_left _ h)]
  simp only [offer, duration, one, ← mul_sum]
  ring

/-- Changing the number of competing sites is different from
changing the unit of account. Before refinement the two sides have
equal offers. Afterwards the single site has eight to its rivals' six. -/
theorem split_port :
    let a : Bool → ℕ := fun _ => 2
    let b : Fin 3 → ℕ := fun i => if i = 0 then 2 else 1
    offer a false = offer a true ∧ offer b 0 = 8 ∧ offer b 1 + offer b 2 = 6 := by decide

end Alternatives

#print axioms telescope
#print axioms eigen
#print axioms survives
#print axioms backward
#print axioms sweep
#print axioms odds
#print axioms scale

end Holonics.FiniteHorizon
