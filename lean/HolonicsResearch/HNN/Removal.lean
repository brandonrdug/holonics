import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic

/-!
# An observation can leave while its consequences stay

In a family of equations let p read the coefficient of a particular
observation. This is meaningful when every dependence has zero in
that position. In the C reader the 'leaned' flags exclude the other
case. The old span then has a projection onto the retained span, along
any row with nonzero p. The direction is allowed to change at a pivot.

The statements concern the row operations. They do not assert that a
particular observed label is wrong, or that a reader should retract it.
-/

namespace Holonics.Removal
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def away (p : V →ₗ[K] K) (u : V) : V →ₗ[K] V where
  toFun x := x - (p x / p u) • u
  map_add' x y := by
    rw [map_add,add_div,add_smul]
    abel
  map_smul' c x := by simp [smul_sub,smul_smul,mul_div_assoc]

theorem formula (p : V →ₗ[K] K) (u x : V) :
    away p u x = x - (p x / p u) • u := rfl

theorem fixed (p : V →ₗ[K] K) (u x : V) (hx : p x = 0) :
    away p u x = x := by simp [formula,hx]

theorem zero (p : V →ₗ[K] K) (u x : V) (hu : p u ≠ 0) :
    p (away p u x) = 0 := by
  rw [formula,map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hu,sub_self]

theorem same (p : V →ₗ[K] K) (u v x : V) (hu : p u ≠ 0) :
    away p v (away p u x) = away p u x :=
  fixed _ _ _ (zero _ _ _ hu)

open Submodule

/-- The surviving span is precisely the old span with one coefficient
set to zero. The direction u can be any representative of the removed
observation after the earlier reductions. -/
theorem retained (p : V →ₗ[K] K) (u : V) (hu : p u ≠ 0) (s : Set V)
    (rest : ∀ v ∈ s, p v = 0) :
    span K (insert u s) ⊓ LinearMap.ker p = span K s := by
  have peels : span K (insert u s) ≤ (span K s).comap (away p u) := by
    apply span_le.mpr
    intro x h
    change away p u x ∈ span K s
    rcases Set.mem_insert_iff.mp h with rfl | h
    · simp [formula,hu]
    · rw [fixed _ _ _ (rest x h)]
      exact subset_span h
  apply le_antisymm
  · intro x hx
    have ht : away p u x ∈ span K s := peels hx.1
    rw [fixed p u x (LinearMap.mem_ker.mp hx.2)] at ht
    exact ht
  · apply le_inf (span_mono (Set.subset_insert u s))
    exact span_le.mpr fun x hx ↦ LinearMap.mem_ker.mpr (rest x hx)

/-- A pivot before the missing one retains its coefficient. -/
theorem before (p c : V →ₗ[K] K) (u x : V) (hc : c u = 0) :
    c (away p u x) = c x := by
  simp [formula,hc]

/-- A later unaffected pivot can clear its column in the missing
row without changing the latter's coefficient on the omitted line. -/
theorem clear (p c : V →ₗ[K] K) (u x : V) (hx : p x = 0) (hc : c x = 1) :
    p (u - c u • x) = p u ∧ c (u - c u • x) = 0 := by
  simp [hx,hc]

/-- When x has a later pivot but needs the removed observation,
its projection fills the earlier column. Normalising that column
exchanges the roles of u and x, so x is the new missing direction. -/
theorem swap (p c : V →ₗ[K] K) (u x : V) (hu : p u ≠ 0) (hx : p x ≠ 0)
    (cu : c u = 1) (cx : c x = 0) :
    c (away p x u) = 1 ∧
    away p u x = (-(p x / p u)) • away p x u := by
  constructor
  · rw [before p c x u cx,cu]
  · rw [formula,formula,neg_smul,smul_sub,smul_smul]
    have h : p x / p u * (p u / p x) = 1 := by field_simp
    rw [h,one_smul]
    abel

#print axioms zero
#print axioms retained
#print axioms clear
#print axioms before
#print axioms swap
end Holonics.Removal
