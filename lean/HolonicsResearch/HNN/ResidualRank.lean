import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Module

/-!
# The capacity of an exact linear crossing

Pick a reference input and a linear observation of the output. If the
reference gives nonzero mass, taking it out leaves exactly one fewer
independent direction. Applied to a finite table this gives an exact
account of the directions invisible to its independent marginals.
The cut bound concerns a single exact factorization over a field.
-/

namespace Holonics.ResidualRank

open Module Submodule
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

def remainder (f : V →ₗ[K] W) (e : V) (l : W →ₗ[K] K) : V →ₗ[K] W where
  toFun v := l (f e) • f v - l (f v) • f e
  map_add' v w := by simp only [map_add, add_smul, smul_add]; abel
  map_smul' a v := by simp only [map_smul, smul_eq_mul, RingHom.id_apply]; module

variable (f : V →ₗ[K] W) (e : V) (l : W →ₗ[K] K)

theorem unseen (v : V) : l (remainder f e l v) = 0 := by
  change l (_ • f v - _ • f e) = 0
  rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]

theorem split (h : l (f e) ≠ 0) :
    LinearMap.range f = (K ∙ f e) ⊔ LinearMap.range (remainder f e l) := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    have hm : l (f e) • f v ∈ (K ∙ f e) ⊔ LinearMap.range (remainder f e l) := by
      refine mem_sup.mpr ⟨l (f v) • f e, mem_span_singleton.mpr ⟨_,rfl⟩,
        remainder f e l v, ⟨v,rfl⟩, ?_⟩
      exact add_sub_cancel _ _
    simpa only [inv_smul_smul₀ h] using
      ((K ∙ f e) ⊔ LinearMap.range (remainder f e l)).smul_mem (l (f e))⁻¹ hm
  · apply sup_le
    · exact (span_singleton_le_iff_mem _ _).mpr ⟨e,rfl⟩
    · rintro _ ⟨v,rfl⟩
      exact (LinearMap.range f).sub_mem
        ((LinearMap.range f).smul_mem _ ⟨v,rfl⟩)
        ((LinearMap.range f).smul_mem _ ⟨e,rfl⟩)

theorem separate (h : l (f e) ≠ 0) :
    Disjoint (K ∙ f e) (LinearMap.range (remainder f e l)) := by
  rw [disjoint_def]
  rintro x hx ⟨v,rfl⟩
  obtain ⟨a,ha⟩ := mem_span_singleton.mp hx
  have hz := unseen f e l v
  rw [← ha, map_smul, smul_eq_mul] at hz
  rw [← ha, (mul_eq_zero.mp hz).resolve_right h, zero_smul]

theorem dimensions [FiniteDimensional K W] (h : l (f e) ≠ 0) :
    finrank K (LinearMap.range f) = 1 + finrank K (LinearMap.range (remainder f e l)) := by
  have hne : f e ≠ 0 := fun eq => h (by rw [eq,map_zero])
  have a := finrank_sup_add_finrank_inf_eq (K ∙ f e) (LinearMap.range (remainder f e l))
  rw [← split f e l h, (separate f e l h).eq_bot, finrank_span_singleton hne] at a
  simpa using a

section Table

variable {I J B : Type*} [Fintype I] [Fintype J] [Fintype B]

def total : (I → K) →ₗ[K] K where
  toFun v := ∑ i, v i
  map_add' v w := Finset.sum_add_distrib
  map_smul' a v := by simp [Finset.mul_sum]

def charge (m : Matrix I J K) := ∑ i, ∑ j, m i j

/-- The same current as in HNN.CrossingCurrent, now in a specified
field. The nonvanishing test has to be made in that field. -/
def current (m : Matrix I J K) : Matrix I J K :=
  Matrix.of fun i j => charge m * m i j - (∑ k, m i k) * (∑ k, m k j)

theorem constant_input (m : Matrix I J K) :
    total (m.mulVecLin (fun _ => 1)) = charge m := by
  simp [total,charge,Matrix.mulVec,dotProduct]

theorem transfer (m : Matrix I J K) :
    (current m).mulVecLin = remainder m.mulVecLin (fun _ => 1) total := by
  apply LinearMap.ext
  intro v
  funext i
  simp only [remainder, LinearMap.coe_mk, AddHom.coe_mk, constant_input]
  simp only [Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.mulVecLin_apply]
  change _ = _ - (∑ k, (m.mulVec v) k) * _
  simp only [Matrix.mulVec, dotProduct, current, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib,
    mul_one, mul_assoc, ← Finset.mul_sum]
  rw [Finset.sum_comm (f := fun k j => m k j * v j)]
  simp only [← Finset.sum_mul]
  ring

theorem rank (m : Matrix I J K) (nz : charge m ≠ 0) :
    m.rank = 1 + (current m).rank := by
  unfold Matrix.rank
  rw [transfer]
  exact dimensions _ _ _ (by rwa [constant_input])

/-- An alphabet of B hidden indices, with arbitrary linear maps
on the two sides, must carry every surviving direction and one more. -/
theorem capacity (m : Matrix I J K) (nz : charge m ≠ 0)
    (left : Matrix I B K) (right : Matrix B J K) (through : m = left * right) :
    1 + (current m).rank ≤ Fintype.card B := by
  rw [← rank m nz, through]
  exact (Matrix.rank_mul_le_left left right).trans left.rank_le_card_width

end Table

section Pairing

open Matrix
variable {I : Type*} [Fintype I] [DecidableEq I]

def anchor (a : K) : Matrix Unit Unit K := of fun _ _ => a

/-- Remove a reference direction from a table of pairings. Each remaining
entry is a two-by-two minor. This form can be computed before division. -/
def condensed (a : K) (b : Matrix Unit I K) (c : Matrix I Unit K)
    (m : Matrix I I K) := a • m - c * b

omit [Fintype I] [DecidableEq I] in
theorem entry (a : K) (b : Matrix Unit I K) (c : Matrix I Unit K)
    (m : Matrix I I K) (i j : I) :
    condensed a b c m i j = a * m i j - c i () * b () j := by
  simp [condensed, mul_apply]

/-- The scale account for a finite Gram determinant, also for a
non-symmetric pairing. Multiplying both sides through handles the
empty residual block. The pairing and its nonzero pivot are inputs. -/
theorem pairing_det (a : K) (ha : a ≠ 0) (b : Matrix Unit I K)
    (c : Matrix I Unit K) (m : Matrix I I K) :
    a * (condensed a b c m).det =
      a ^ Fintype.card I * (fromBlocks (anchor a) b c m).det := by
  let _ : Invertible (anchor a) := {
    invOf := anchor a⁻¹
    invOf_mul_self := by ext i j; simp [anchor, mul_apply, ha, one_apply]
    mul_invOf_self := by ext i j; simp [anchor, mul_apply, ha, one_apply]
  }
  have expand : condensed a b c m = a • (m - c * ⅟(anchor a) * b) := by
    ext i j
    rw [entry, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, mul_sub]
    change _ = _ - a * (c * anchor a⁻¹ * b) i j
    simp only [mul_apply, Fintype.sum_unique, anchor, of_apply]
    rw [show a * (c i default * a⁻¹ * b default j) =
        a * a⁻¹ * (c i default * b default j) by ring, mul_inv_cancel₀ ha, one_mul]
  rw [expand, det_smul, det_fromBlocks₁₁, det_unique (anchor a)]
  change _ = a ^ Fintype.card I * (a * _)
  ring

end Pairing

#print axioms dimensions
#print axioms capacity
#print axioms pairing_det

end Holonics.ResidualRank
