import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic

/-!
# A span that can afford the loss of any one encounter

Occurrences are indexed, so two identical readings are still two receipts.
One can compute the intersection after single deletions without keeping all
the occurrences. Choose an independent family online. Later dependent rows
have coordinates on this family. A nonzero coefficient corroborates the
corresponding basis member. No distribution of noise is assumed.
-/

namespace Holonics.Corroboration

open Submodule
variable {k V ι : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- All spans formed by leaving out one occurrence, intersected. -/
def durable (k : Type*) [Field k] [Module k V] (v : ι → V) : Submodule k V :=
  ⨅ i, span k (v '' {j | j ≠ i})

theorem omit_one (v : ι → V) (i : ι) :
    durable k v ≤ span k (v '' {j | j ≠ i}) :=
  iInf_le _ i

/-- If one receipt is arbitrary, nothing outside the good subspace can
survive. Every good direction survives provided the remaining observations
still span it after any further single omission. -/
theorem one_fault (S : Submodule k V) (v : ι → V) (bad : ι)
    (ok : ∀ j, j ≠ bad → v j ∈ S)
    (spare : ∀ i, S ≤ span k (v '' {j | j ≠ bad ∧ j ≠ i})) :
    durable k v = S := by
  apply le_antisymm
  · refine (omit_one (k := k) v bad).trans (span_le.mpr ?_)
    rintro _ ⟨j,hj,rfl⟩
    exact ok j hj
  · refine le_iInf fun i => (spare i).trans (span_mono ?_)
    rintro _ ⟨j,hj,rfl⟩
    exact ⟨j,hj.2,rfl⟩

section Coordinates
variable {J : Type*} (C : Set (J → k))

/-- In basis coordinates, deleting basis row i leaves the coordinate
hyperplane and all additional observations. Deleting an additional row
leaves every basis member. -/
def missing (i : J) : Submodule k (J → k) :=
  LinearMap.ker (LinearMap.proj i) ⊔ span k C

theorem missing_iff (i : J) (x : J → k) :
    x ∈ missing C i ↔ x i = 0 ∨ ∃ c ∈ C, c i ≠ 0 := by
  by_cases h : ∃ c ∈ C, c i ≠ 0
  · simp only [h, or_true, iff_true]
    obtain ⟨c,hc,hi⟩ := h
    let a := x i / c i
    apply Submodule.mem_sup.mpr
    refine ⟨x-a • c, ?_, a • c, smul_mem _ _ (subset_span hc), sub_add_cancel _ _⟩
    change x i - a * c i = 0
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hi).symm
  · have h' : span k C ≤ LinearMap.ker (LinearMap.proj i) := by
      refine span_le.mpr fun c hc => ?_
      change c i = 0
      by_contra hn
      exact h ⟨c,hc,hn⟩
    simp only [missing, sup_eq_left.mpr h', h, or_false]
    rfl

theorem durable_coordinates (x : J → k) :
    x ∈ ⨅ i, missing C i ↔ ∀ i, x i ≠ 0 → ∃ c ∈ C, c i ≠ 0 := by
  simp only [Submodule.mem_iInf, missing_iff]
  constructor
  · exact fun h i hi => (h i).resolve_left hi
  · intro h i
    by_cases e : x i = 0
    · exact Or.inl e
    · exact Or.inr (h i e)

variable [Fintype J] [DecidableEq J]

def axis (i : J) : J → k := fun j => if i = j then 1 else 0

theorem expand (S : Submodule k (J → k)) (x : J → k)
    (h : ∀ i, x i ≠ 0 → axis i ∈ S) : x ∈ S := by
  have e : x = ∑ i, x i • (axis i : J → k) := by
    funext j
    simp [Finset.sum_apply,axis]
  rw [e]
  apply sum_mem
  intro i _
  by_cases he : x i = 0
  · simp [he]
  · exact S.smul_mem _ (h i he)

/-- This is the bank of basis observations released by the C receiver.
Taking the union of the nonzero supports of the later coordinates is
enough, regardless of multiplicity or order of those later rows. -/
theorem bank :
    (⨅ i, missing C i) = span k (axis '' {i | ∃ c ∈ C, c i ≠ 0}) := by
  apply le_antisymm
  · intro x hx
    have h := (durable_coordinates C x).mp hx
    exact expand _ x fun i hi => subset_span ⟨i,h i hi,rfl⟩
  · refine span_le.mpr ?_
    rintro _ ⟨i,hi,rfl⟩
    refine (durable_coordinates C _).mpr ?_
    intro j h
    by_cases eq : i = j
    · subst j
      exact hi
    · simp [axis,eq] at h


variable {L : Type*}

def catalogue (v : L → J → k) : J ⊕ L → J → k := Sum.elim axis v

theorem omit_axis (v : L → J → k) (i : J) :
    span k (catalogue v '' {j | j ≠ Sum.inl i}) = missing (Set.range v) i := by
  apply le_antisymm
  · refine span_le.mpr ?_
    rintro _ ⟨j,hj,rfl⟩
    cases j with
    | inl a =>
      apply (missing_iff _ _ _).mpr
      left
      have ne : a ≠ i := fun e => hj (congrArg Sum.inl e)
      simp [catalogue, axis, ne]
    | inr b =>
      exact (show span k (Set.range v) ≤ missing (Set.range v) i from le_sup_right)
        (subset_span ⟨b,rfl⟩)
  · apply sup_le
    · intro x hx
      change x i = 0 at hx
      exact expand _ x fun j hj =>
        subset_span ⟨Sum.inl j, fun e => hj (by rw [Sum.inl.inj e,hx]), rfl⟩
    · refine span_le.mpr ?_
      rintro _ ⟨b,rfl⟩
      exact subset_span ⟨Sum.inr b, Sum.inr_ne_inl, rfl⟩

theorem all_deletions (v : L → J → k) :
    durable k (catalogue v) = ⨅ i, missing (Set.range v) i := by
  apply le_antisymm
  · refine le_iInf fun i => ?_
    rw [← omit_axis]
    exact omit_one _ _
  · apply le_iInf
    rintro (i|b)
    · rw [omit_axis]
      exact iInf_le _ _
    · intro x _
      exact expand _ x fun j _ => subset_span ⟨Sum.inl j, Sum.inl_ne_inr, rfl⟩

/-- In physical coordinates. The columns of f are the independent
encounters in arrival order. The other receipts have coordinates v.
The actual index of a receipt does not affect intersection. -/
theorem physical [Nonempty (J ⊕ L)] (v : L → J → k)
    (f : (J → k) →ₗ[k] V) (hf : Function.Injective f) :
    durable k (f ∘ catalogue v) =
      span k (f '' (axis '' {i | ∃ c ∈ Set.range v, c i ≠ 0})) := by
  rw [← Submodule.map_span, ← bank, ← all_deletions]
  unfold durable
  rw [Submodule.map_iInf f hf]
  simp_rw [Submodule.map_span, Set.image_image]
  rfl

end Coordinates
#print axioms one_fault
#print axioms bank
#print axioms physical
end Holonics.Corroboration
