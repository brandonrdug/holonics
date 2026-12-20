import Mathlib.Tactic

/-!
# Which cues locate one another?

A place holds a cue or it does not. Exchange its presence at up
to k occupied places with the same number of empty ones. The
cardinalities of the cue sets stay fixed. Count the least possible
overlap and characterize which implications keep a strict majority
throughout the exchanges. A coarser implication can say nothing
about agreement at a particular time within a place.
-/

namespace Holonics.SharedPlace
open Finset
variable {I : Type*} [DecidableEq I] [Fintype I]

def Move (k : ℕ) (A C : Finset I) :=
  C.card = A.card ∧ (A \ C).card ≤ k

omit [Fintype I] in
theorem exchanged {k : ℕ} {A C : Finset I} (h : Move k A C) :
    (C \ A).card = (A \ C).card := by
  have a := card_sdiff_add_card A C
  have b := card_sdiff_add_card C A
  rw [union_comm] at b
  have := h.1
  omega

def room (A B : Finset I) := (univ \ (A ∪ B)).card

theorem capacity (A B : Finset I) :
    room A B + (A.card+B.card) = Fintype.card I + (A ∩ B).card := by
  have e := card_sdiff_add_card_eq_card (subset_univ (A ∪ B))
  rw [card_univ] at e
  have := card_union_add_card_inter A B
  unfold room
  omega

def least (k : ℕ) (A B : Finset I) := (A ∩ B).card - min k (room A B)

theorem floor {k : ℕ} {A C : Finset I} (B : Finset I) (h : Move k A C) :
    least k A B ≤ (C ∩ B).card := by
  have s : A ∩ B ⊆ (A \ C) ∪ (C ∩ B) := by intro i; simp; tauto
  have low := (card_le_card s).trans (card_union_le _ _)
  have a := capacity A B
  have b := capacity C B
  obtain ⟨size,limit⟩ := h
  unfold least
  omega

/-- Only matched places and places in neither set are needed to
attain the bound. -/
theorem attain (k : ℕ) (A B : Finset I) :
    ∃ C, Move k A C ∧ (C ∩ B).card = least k A B := by
  let n := min (A ∩ B).card (min k (room A B))
  obtain ⟨x,hx,nx⟩ := exists_subset_card_eq (show n ≤ (A ∩ B).card from min_le_left _ _)
  obtain ⟨y,hy,ny⟩ := exists_subset_card_eq
    (show n ≤ (univ \ (A ∪ B)).card from (min_le_right _ _).trans (min_le_right _ _))
  have xa := hx.trans inter_subset_left
  have no (i) (h : i ∈ y) : i ∉ A ∧ i ∉ B := by simpa using hy h
  have dis : Disjoint (A \ x) y := disjoint_left.mpr fun i a b => (no i b).1 (mem_sdiff.mp a).1
  refine ⟨(A \ x) ∪ y,⟨?_,?_⟩,?_⟩
  · rw [card_union_of_disjoint dis,ny,← nx]
    exact card_sdiff_add_card_eq_card xa
  · have sub : A \ ((A \ x) ∪ y) ⊆ x := by intro i; simp; tauto
    exact (card_le_card sub).trans (nx.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
  · have eq : ((A \ x) ∪ y) ∩ B = (A ∩ B) \ x := by
      ext i
      by_cases h : i ∈ y
      · simp [(no i h).2]
      · simp [h,and_right_comm]
    rw [eq,card_sdiff_of_subset hx,nx]
    unfold least n
    omega

theorem minimum (k : ℕ) (A B : Finset I) :
    IsLeast {n | ∃ C, Move k A C ∧ (C ∩ B).card = n} (least k A B) := by
  refine ⟨attain k A B,?_⟩
  rintro _ ⟨C,h,rfl⟩
  exact floor B h

def Predicts (k : ℕ) (B A : Finset I) :=
  ∀ C, Move k A C → B.card < 2*(C ∩ B).card

/-- If A has no unconditional majority, B can predict A only
when it has enough overlap to pay the entire exchange budget. -/
theorem predicted {A B : Finset I} (k : ℕ) (sparse : 2*A.card ≤ Fintype.card I) :
    Predicts k B A ↔ B.card / 2 + k < (A ∩ B).card := by
  constructor
  · intro pass
    obtain ⟨C,h,e⟩ := attain k A B
    have lo := pass C h
    have cap := capacity A B
    have size := card_le_univ B
    unfold least at e
    omega
  · intro excess C h
    have lo := floor B h
    unfold least at lo
    omega

/-- Even two mutually predictive, rare cues can be disjoint in
time. Each place here has two positions, early and late. -/
theorem separate {A : Finset I} {k : ℕ} (sparse : 2*A.card ≤ Fintype.card I)
    (enough : 2*k < A.card) :
    ∃ U V : Finset (I × Bool), U.image Prod.fst = A ∧ V.image Prod.fst = A ∧
      Disjoint U V ∧ Predicts k (U.image Prod.fst) (V.image Prod.fst) ∧
      Predicts k (V.image Prod.fst) (U.image Prod.fst) := by
  have h : Predicts k A A := (predicted k sparse).mpr (by rw [inter_self]; omega)
  refine ⟨A.image (fun i => (i,false)),A.image (fun i => (i,true)),?_⟩
  have eq (b : Bool) : (A.image fun i => (i,b)).image Prod.fst = A := by
    ext i; simp
  rw [eq,eq]
  refine ⟨rfl,rfl,?_,h,h⟩
  apply disjoint_left.mpr
  rintro ⟨i,b⟩
  cases b <;> simp

#print axioms exchanged
#print axioms minimum
#print axioms predicted
#print axioms separate
end Holonics.SharedPlace
