import Mathlib.Tactic

/-!
# Compression before membership is known

Retain a positive count for each complete name. The possible names
below each prefix form a laminar family. Moving down one edge without
losing any ground mass preserves the support under every subsequent
selection of occurrences, even when the selection depends on history.

There are at most 2n−1 distinct nonempty supports for n names. Removing
one name loses at most the singleton and one other distinction.
-/

namespace Holonics.PrefixSupport
open Finset
variable {I A : Type*} [DecidableEq I]

def Nested (F : Finset (Finset I)) : Prop :=
  ∀ s ∈ F, ∀ t ∈ F, (∃ i ∈ s, i ∈ t) → s ⊆ t ∨ t ⊆ s

def omitOne (F : Finset (Finset I)) (a : I) := (F.image (fun s => s.erase a)).erase ∅

variable {F : Finset (Finset I)} {a : I}

theorem nested_erase (h : Nested F) (a : I) : Nested (omitOne F a) := by
  intro s hs t ht
  obtain ⟨u,hu,rfl⟩ := mem_image.mp (mem_erase.mp hs).2
  obtain ⟨v,hv,rfl⟩ := mem_image.mp (mem_erase.mp ht).2
  rintro ⟨i,hi,hj⟩
  exact (h u hu v hv ⟨i,mem_of_mem_erase hi,mem_of_mem_erase hj⟩).imp
    (erase_subset_erase a) (erase_subset_erase a)

omit [DecidableEq I] in
theorem separate {s t : Finset I} (h : Nested F) (hs : s ∈ F)
    (ht : t ∈ F) (i : I) (hi : i ∈ s) (hj : i ∈ t)
    (z : I) (hz : z ∈ s) (hx : z ∉ t) : t ⊆ s := by
  exact (h s hs t ht ⟨i,hi,hj⟩).resolve_left (fun e => hx (e hz))

/-- If s remains in the family both with and without the removed
name, every other such set is contained in s. -/
theorem collision {s t : Finset I} (h : Nested F)
    (hs : s ∈ F) (ha : a ∉ s) (hu : insert a s ∈ F)
    (hb : a ∉ t) (hv : insert a t ∈ F) (ht : t ∈ F)
    (ns : s.Nonempty) (nt : t.Nonempty) : s = t := by
  have norm {p q : Finset I} (l : insert a p ⊆ insert a q) (np : a ∉ p) : p ⊆ q := by
    intro i hi
    exact (mem_insert.mp (l (mem_insert_of_mem hi))).resolve_left (fun e => np (e ▸ hi))
  have claim {p q : Finset I} (l : insert a p ⊆ insert a q) (np : a ∉ p)
      (nq : a ∉ q) (u : insert a p ∈ F) (v : q ∈ F) (x : p.Nonempty) : p = q := by
    have le := norm l np
    obtain ⟨i,hi⟩ := x
    have back := separate h u v i (mem_insert_of_mem hi) (le hi) a (mem_insert_self _ _) nq
    exact Subset.antisymm le fun j hj =>
      (mem_insert.mp (back hj)).resolve_left fun e => nq (e ▸ hj)
  rcases h _ hu _ hv ⟨a,mem_insert_self _ _,mem_insert_self _ _⟩ with x|x
  · exact claim x ha hb hu ht ns
  · exact (claim x hb ha hv hs nt).symm

theorem loss (h : Nested F) (nonempty : ∀ s ∈ F, s.Nonempty) (a : I) :
    F.card ≤ (omitOne F a).card + 2 := by
  let P := F.filter (fun s => a ∈ s)
  let N := F.filter (fun s => a ∉ s)
  let R := P.image (fun s => s.erase a)
  have count : R.card = P.card := by
    apply card_image_iff.mpr
    intro s hs t ht e
    have eq := congrArg (insert a) e
    simpa only [insert_erase (mem_filter.mp hs).2,insert_erase (mem_filter.mp ht).2] using eq
  have both : (R ∩ N).card ≤ 1 := by
    have recover (s : Finset I) (hs : s ∈ R ∩ N) : s ∈ F ∧ a ∉ s ∧ insert a s ∈ F := by
      obtain ⟨u,hu,rfl⟩ := mem_image.mp (mem_inter.mp hs).1
      refine ⟨(mem_filter.mp (mem_inter.mp hs).2).1,notMem_erase _ _,?_⟩
      rw [insert_erase (mem_filter.mp hu).2]
      exact (mem_filter.mp hu).1
    rw [card_le_one]
    intro s hs t ht
    obtain ⟨u,v,w⟩ := recover s hs
    obtain ⟨x,y,z⟩ := recover t ht
    exact collision h u v w y z x (nonempty _ u) (nonempty _ x)
  have smaller : R ∪ N ⊆ insert ∅ (omitOne F a) := by
    intro s hs
    by_cases he : s = ∅
    · exact mem_insert.mpr (.inl he)
    apply mem_insert_of_mem
    refine mem_erase.mpr ⟨he,mem_image.mpr ?_⟩
    rcases mem_union.mp hs with x|x
    · obtain ⟨u,hu,e⟩ := mem_image.mp x
      exact ⟨u,(mem_filter.mp hu).1,e⟩
    · exact ⟨s,(mem_filter.mp x).1,erase_eq_of_notMem (mem_filter.mp x).2⟩
  have upper := (card_le_card smaller).trans (card_insert_le _ _)
  have total : P.card + N.card = F.card := card_filter_add_card_filter_not _
  have split := card_union_add_card_inter R N
  omega

theorem bound (U : Finset I) (h : Nested F) (nonempty : ∀ s ∈ F, s.Nonempty)
    (inside : ∀ s ∈ F, s ⊆ U) : F.card ≤ 2*U.card - 1 := by
  induction U using Finset.induction_on generalizing F with
  | empty =>
    have no : F = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro s hs
      obtain ⟨i,hi⟩ := nonempty s hs
      exact notMem_empty i (inside s hs hi)
    simp [no]
  | @insert a U ha ih =>
    rw [card_insert_of_notMem ha]
    by_cases e : U = ∅
    · subst U
      have only : F ⊆ {{a}} := by
        intro s hs
        obtain ⟨i,hi⟩ := nonempty s hs
        have le : s ⊆ {a} := inside s hs
        have eq := mem_singleton.mp (le hi)
        exact mem_singleton.mpr (Subset.antisymm le (singleton_subset_iff.mpr (eq ▸ hi)))
      simpa using card_le_card only
    have subset : ∀ s ∈ omitOne F a, s ⊆ U := by
      intro s hs
      obtain ⟨v,hv,rfl⟩ := mem_image.mp (mem_erase.mp hs).2
      exact fun i hi => (mem_insert.mp (inside v hv (mem_of_mem_erase hi))).resolve_left
        (mem_erase.mp hi).1
    have old := ih (nested_erase h a)
      (fun _ hs => nonempty_iff_ne_empty.mpr (mem_erase.mp hs).1) subset
    have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr e)
    have step := loss h nonempty a
    omega

section Words
variable [DecidableEq A] (U : Finset I) (word : I → List A)

def below (s : List A) := U.filter (fun i => s <+: word i)

theorem prefixes (P : Finset (List A)) : Nested (P.image (below U word)) := by
  intro s hs t ht
  obtain ⟨u,_,rfl⟩ := mem_image.mp hs
  obtain ⟨v,_,rfl⟩ := mem_image.mp ht
  rintro ⟨i,hi,hj⟩
  have le {a b : List A} (h : a <+: b) : below U word b ⊆ below U word a := by
    intro j he
    exact mem_filter.mpr ⟨(mem_filter.mp he).1,h.trans (mem_filter.mp he).2⟩
  rcases List.prefix_or_prefix_of_prefix (mem_filter.mp hi).2 (mem_filter.mp hj).2 with x|x
  · exact Or.inr (le x)
  · exact Or.inl (le x)

theorem storage (P : Finset (List A)) :
    ((P.image (below U word)).erase ∅).card ≤ 2*U.card-1 := by
  apply bound
  · exact fun _ hs _ ht => prefixes U word P _ (mem_of_mem_erase hs) _ (mem_of_mem_erase ht)
  · exact fun _ h => nonempty_iff_ne_empty.mpr (mem_erase.mp h).1
  · intro s hs
    obtain ⟨u,_,rfl⟩ := mem_image.mp (mem_erase.mp hs).2
    exact filter_subset _ _

end Words

/-- Monotone support is essential. Equal totals on different branches
cannot be substituted for this hypothesis. -/
theorem same {s t : Finset I} (inc : s ⊆ t) (w : I → ℕ)
    (positive : ∀ i ∈ t, 0 < w i) (equal : ∑ i ∈ s, w i = ∑ i ∈ t, w i) : s = t := by
  refine Subset.antisymm inc ?_
  intro i hi
  by_contra miss
  have enough := single_le_sum (f:=w) (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨hi,miss⟩)
  have sum := sum_sdiff inc (f:=w)
  have pos := positive _ hi
  omega

#print axioms loss
#print axioms storage
#print axioms same
end Holonics.PrefixSupport
