import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Algebra.Field.ZMod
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

/-- The mass of a table can vanish on reduction, even when it is
nonzero in the original units. An individual entry can serve as a
local reference instead. The new coordinates are literal minors. -/
def pinned (m : Matrix I J K) (a : I) (b : J) : Matrix I J K :=
  Matrix.of fun i j => m a b * m i j - m i b * m a j

theorem pinned_rank (m : Matrix I J K) (a : I) (b : J) (h : m a b ≠ 0) :
    m.rank = 1 + (pinned m a b).rank := by
  classical
  let e : J → K := Pi.single b 1
  let l : (I → K) →ₗ[K] K := LinearMap.proj a
  have col (i : I) : m.mulVecLin e i = m i b := by
    simp [e,Matrix.mulVec_single]
  have hl : l (m.mulVecLin e) ≠ 0 := by
    exact (col a).trans_ne h
  have eq : (pinned m a b).mulVecLin = remainder m.mulVecLin e l := by
    apply LinearMap.ext
    intro x
    funext i
    change _ = m.mulVecLin e a * m.mulVecLin x i - m.mulVecLin x a * m.mulVecLin e i
    rw [col, col, mul_comm (m.mulVecLin x a)]
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, pinned, Matrix.of_apply,
      sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  unfold Matrix.rank
  rw [eq]
  exact dimensions _ _ _ hl

end Table

/-- Three labels, each going once to both others. Every marginal
vanishes modulo two. The minor at the first two labels survives. -/
def off : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  Matrix.of fun i j => if i = j then 0 else 1

theorem blind_chart : charge off = 0 ∧ (∀ i j, current off i j = 0) ∧
    off 0 1 ≠ 0 ∧ pinned off 0 1 1 0 ≠ 0 := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  decide

section Three

/-! Three spatial sites with arbitrary local weights. P, Q and R are
the alphabets shared along their three edges. Across one cut two edge
labels suffice. Multiplying the three bounds charges each edge twice.
All equalities here are exact and over the chosen field. -/

open Matrix Fintype
variable {X P Q R : Type*} [Fintype X] [Fintype P] [Fintype Q] [Fintype R]
  (a : X → P → Q → K) (b : X → Q → R → K) (c : X → R → P → K)

def triangle (x y z : X) : K := ∑ p, ∑ q, ∑ r, a x p q * b y q r * c z r p

omit [Fintype X] in
theorem rotate (x y z : X) :
    triangle a b c x y z = triangle b c a y z x := by
  unfold triangle
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun p _ => by ring

/-- Ask the other two sites to return the same label. This measurement
may see fewer directions than the whole flattening. -/
def response : Matrix X X K := of fun x y => triangle a b c x y y

theorem response_rank : (response a b c).rank ≤ card P * card Q := by
  let left : Matrix X (P × Q) K := of fun i pq => a i pq.1 pq.2
  let right : Matrix (P × Q) X K := of fun pq j => ∑ r, b j pq.2 r * c j r pq.1
  have eq : response a b c = left * right := by
    ext i j
    simp only [response, triangle, mul_apply, left, right, of_apply, Fintype.sum_prod_type,
      Finset.mul_sum, mul_assoc]
  rw [eq, ← Fintype.card_prod]
  exact (rank_mul_le_left left right).trans left.rank_le_card_width

theorem shared :
    (response a b c).rank * (response b c a).rank * (response c a b).rank ≤
      (card P * card Q * card R)^2 := by
  calc
    _ ≤ (card P * card Q) * (card Q * card R) * (card R * card P) :=
      Nat.mul_le_mul (Nat.mul_le_mul (response_rank a b c) (response_rank b c a))
        (response_rank c a b)
    _ = _ := by ring

/-- A site can lose its total mass on reducing modulo the characteristic.
The three local references need only survive individually. -/
theorem three_pivots (x y z : X)
    (hx : response a b c x x ≠ 0) (hy : response b c a y y ≠ 0) (hz : response c a b z z ≠ 0) :
    (1 + (pinned (response a b c) x x).rank) *
      (1 + (pinned (response b c a) y y).rank) *
      (1 + (pinned (response c a b) z z).rank) ≤ (card P * card Q * card R)^2 := by
  rw [← pinned_rank _ _ _ hx, ← pinned_rank _ _ _ hy, ← pinned_rank _ _ _ hz]
  exact shared a b c

/-- A common label among three sites. There is no approximation
hypothesis and the conclusion only concerns this single product. -/
theorem copy_bound [DecidableEq X]
    (h : ∀ x y z, triangle a b c x y z = if x = y ∧ y = z then 1 else 0) :
    (card X)^3 ≤ (card P * card Q * card R)^2 := by
  have ha : response a b c = 1 := by
    ext i j
    simp [response, h, one_apply]
  have hb : response b c a = 1 := by
    ext i j
    simp [response, ← rotate a b c, h, one_apply, eq_comm]
  have hc : response c a b = 1 := by
    ext i j
    simp [response, rotate c a b, h, one_apply, eq_comm]
  simpa [ha,hb,hc,pow_succ] using shared a b c

theorem bits [DecidableEq X]
    (h : ∀ x y z, triangle a b c x y z = if x = y ∧ y = z then 1 else 0)
    (n i j k : ℕ) (hn : 2^n ≤ card X)
    (hi : card P ≤ 2^i) (hj : card Q ≤ 2^j) (hk : card R ≤ 2^k) :
    3*n ≤ 2*(i+j+k) := by
  have cut := (Nat.pow_le_pow_left hn 3).trans ((copy_bound a b c h).trans
    (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.mul_le_mul hi hj) hk) 2))
  rw [← pow_add, ← pow_add, ← pow_mul, ← pow_mul] at cut
  have := (pow_le_pow_iff_right₀ (by decide : (1 : ℕ) < 2)).mp cut
  omega

end Three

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
#print axioms pinned_rank
#print axioms blind_chart
#print axioms three_pivots
#print axioms bits
#print axioms pairing_det

end Holonics.ResidualRank
