import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Which distinctions are forced by observations?

The universe here is a finite set of recorded occurrences. Distinct occurrences
can have identical cues. A pair with different outcomes must be separated by
any sufficient set of cues. In particular a one-site witness is conclusive.
An absent witness says little when the stream never separates two cues.

The second problem concerns the receiver itself. Any monotone acceptance
test has a computable deletion pass with an inclusion-minimal certificate.
Such a certificate need neither be unique nor have minimum cardinality.
-/

namespace Holonics.WitnessSupport
open Finset
variable {I X Y R : Type*} [DecidableEq I]

section Records
variable [Fintype I] (x : R → I → X) (y : R → Y)

def sufficient (s : Finset I) : Prop :=
  ∀ a b, (∀ i ∈ s, x a i = x b i) → y a = y b

def forced (i : I) : Prop :=
  ∃ a b, y a ≠ y b ∧ ∀ j, j ≠ i → x a j = x b j

omit [DecidableEq I] [Fintype I] in
theorem separates (s : Finset I) : sufficient x y s ↔
    ∀ a b, y a ≠ y b → ∃ i ∈ s, x a i ≠ x b i := by
  classical
  constructor
  · intro h a b hne
    by_contra! same
    exact hne (h a b same)
  · intro h a b same
    by_contra hne
    obtain ⟨i, hi, hdiff⟩ := h a b hne
    exact hdiff (same i hi)

omit [DecidableEq I] in
theorem forced_iff (i : I) : forced x y i ↔ ∀ s, sufficient x y s → i ∈ s := by
  classical
  constructor
  · rintro ⟨a,b,hne,h⟩ s hs
    by_contra hno
    exact hne (hs a b (fun j hj => h j (fun e => hno (e ▸ hj))))
  · intro h
    by_contra! hno
    have hs : sufficient x y (univ.erase i) := by
      intro a b same
      by_contra hne
      exact hno ⟨a,b,hne,fun j hj => same j (mem_erase.mpr ⟨hj,mem_univ j⟩)⟩
    exact notMem_erase i univ (h _ hs)

omit [DecidableEq I] in
/-- The forced sites constitute the unique least answer precisely when
they suffice. This tests the support instead of assuming a product. -/
theorem least_iff (s : Finset I) :
    (sufficient x y s ∧ ∀ t, sufficient x y t → s ⊆ t) ↔
    (sufficient x y s ∧ ∀ i, i ∈ s ↔ forced x y i) := by
  simp_rw [forced_iff]
  constructor
  · rintro ⟨hs,h⟩
    exact ⟨hs,fun i => ⟨fun hi t ht => h t ht hi,fun hi => hi s hs⟩⟩
  · rintro ⟨hs,h⟩
    exact ⟨hs,fun t ht _ hi => (h _).mp hi t ht⟩

end Records

/-- The two worlds agree on every training point of a diagonal stream.
At a separated test point no single prediction can be right in both. -/
theorem diagonal (a b : X) (h : a ≠ b) (prediction : X × X → X) :
    (∀ t : X, (t,t).1 = (t,t).2) ∧
    (prediction (a,b) ≠ (a,b).1 ∨ prediction (a,b) ≠ (a,b).2) := by
  refine ⟨fun _ => rfl, ?_⟩
  by_cases e : prediction (a,b) = a
  · exact .inr (fun f => h (e.symm.trans f))
  · exact .inl e

section Withdraw
variable (p : Finset I → Prop) [DecidablePred p]

def withdraw (s : Finset I) : List I → Finset I
  | [] => s
  | i :: is => withdraw (if p (s.erase i) then s.erase i else s) is

theorem smaller (s : Finset I) (l : List I) : withdraw p s l ⊆ s := by
  induction l generalizing s with
  | nil => exact Subset.rfl
  | cons i is ih =>
    rw [withdraw]
    refine (ih _).trans ?_
    split
    · exact erase_subset _ _
    · exact Subset.rfl

theorem keeps (s : Finset I) (l : List I) (hs : p s) : p (withdraw p s l) := by
  induction l generalizing s with
  | nil => exact hs
  | cons i is ih =>
    rw [withdraw]
    apply ih
    split <;> assumption

theorem necessary (hp : ∀ s t, s ⊆ t → p s → p t)
    (s : Finset I) (l : List I) (a : I) (ha : a ∈ l) (hm : a ∈ withdraw p s l) :
    ¬p ((withdraw p s l).erase a) := by
  induction l generalizing s with
  | nil => contradiction
  | cons i is ih =>
    rw [List.mem_cons] at ha
    rw [withdraw] at hm ⊢
    rcases ha with rfl | h
    · by_cases h : p (s.erase a)
      · rw [if_pos h] at hm
        exact False.elim (notMem_erase _ _ (smaller p _ _ hm))
      · rw [if_neg h]
        intro good
        exact h (hp _ _ (erase_subset_erase _ (smaller p _ _)) good)
    · exact ih _ h hm

theorem irredundant (hp : ∀ s t, s ⊆ t → p s → p t)
    (s : Finset I) (l : List I) (all : ∀ i ∈ s, i ∈ l) (hs : p s) :
    p (withdraw p s l) ∧ ∀ t, t ⊆ withdraw p s l → p t → withdraw p s l ⊆ t := by
  refine ⟨keeps p s l hs, ?_⟩
  intro t hsub ht i hi
  by_contra hno
  exact necessary p hp s l i (all i (smaller p s l hi)) hi
    (hp t _ (fun j hj => mem_erase.mpr ⟨fun e => hno (e ▸ hj), hsub hj⟩) ht)

end Withdraw

def pays (w : I → ℕ) (price : ℕ) (s : Finset I) : Prop := price ≤ ∑ i ∈ s, w i

omit [DecidableEq I] in
theorem pays_mono (w : I → ℕ) (price : ℕ) (s t : Finset I) (h : s ⊆ t) :
    pays w price s → pays w price t :=
  fun hs => le_trans hs (sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _))

#print axioms forced_iff
#print axioms irredundant

end Holonics.WitnessSupport
