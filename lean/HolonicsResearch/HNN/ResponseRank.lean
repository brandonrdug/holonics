import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

/-!
# Counting directions on the same observations

An observation records a response for each candidate. To decide how
many candidates are independent, keep the joint response, including
its signs. A second moment computed at a single set of observations
gives a dimension certificate. No independence in probability is
assumed. Averages across different experiments need not have the
same rank as any of the original experiments.
-/

noncomputable section
namespace Holonics.ResponseRank
open Finset Matrix Module
open scoped RealInnerProductSpace

variable {I E : Type*} [Fintype I] [Fintype E]

def agreement (f : Matrix I E ℝ) := f * fᵀ

def pressure (g : Matrix I I ℝ) (i : I) := ∑ j, g i j ^ 2

def share (g : Matrix I I ℝ) (i : I) := g i i ^ 2 / pressure g i

theorem norm (v : EuclideanSpace ℝ I) : ∑ i, v i ^ 2 = ‖v‖^2 := by
  simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs]

/-- A diagonal entry measures the projection of a row onto one axis.
The row sees only the part of the axis in its span. -/
theorem axis (U : Submodule ℝ (EuclideanSpace ℝ I))
    (b : OrthonormalBasis (Fin (finrank ℝ U)) ℝ U) (v : U) (i : I) :
    (v.val i)^2 / ‖v‖^2 ≤ ∑ k, (b k).val i ^ 2 := by
  have expansion : ∑ k, ⟪b k,v⟫ * (b k).val i = v.val i := by
    have e := congrArg (fun w : U => w.val.ofLp i) (b.sum_repr' v)
    simpa only [Submodule.coe_sum,Submodule.coe_smul_of_tower,
      WithLp.ofLp_sum,WithLp.ofLp_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using e
  by_cases hv : v = 0
  · simp only [hv,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow, div_zero]
    exact sum_nonneg fun _ _ => sq_nonneg _
  apply (div_le_iff₀ (pow_pos (norm_pos_iff.mpr hv) 2)).mpr
  have e := sum_mul_sq_le_sq_mul_sq univ (fun k => ⟪b k,v⟫) (fun k => (b k).val i)
  rw [expansion,b.sum_sq_inner_right, mul_comm] at e
  exact e

theorem certificate (g : Matrix I I ℝ) :
    ∑ i, share g i ≤ (g.rank : ℝ) := by
  let f := (WithLp.linearEquiv 2 ℝ (I → ℝ)).symm
  let S := Submodule.span ℝ (Set.range g.row)
  let U : Submodule ℝ (EuclideanSpace ℝ I) := S.map f.toLinearMap
  have dim : finrank ℝ U = g.rank := by
    rw [Matrix.rank_eq_finrank_span_row]
    exact LinearEquiv.finrank_map_eq f S
  let b := stdOrthonormalBasis ℝ U
  calc
    _ ≤ ∑ i, ∑ k, (b k).val i ^ 2 := by
      apply sum_le_sum
      intro i _
      let v : U := ⟨f (g.row i),g.row i,Submodule.subset_span ⟨i,rfl⟩,rfl⟩
      have e := axis U b v i
      rw [show ‖v‖^2 = ∑ j, v.val j ^ 2 from (norm v.val).symm] at e
      exact e
    _ = _ := by
      rw [sum_comm]
      have h (k) : ∑ i, (b k).val i ^ 2 = 1 := by
        rw [norm]
        change ‖b k‖^2 = 1
        rw [b.norm_eq_one,one_pow]
      simp [h,dim]

/-- If the observed responses are all explained by r coordinates,
the sum of their shares can never exceed r. -/
theorem counted (f : Matrix I E ℝ) :
    ∑ i, share (agreement f) i ≤ (f.rank : ℝ) := by
  have h := certificate (agreement f)
  rwa [agreement, rank_self_mul_transpose] at h

def cost (f : Matrix I E ℝ) (i : I) := ∑ e, f i e ^ 2

omit [Fintype I] in
/-- Measure the same event twice and once jointly, keeping the factor
of two on the outside. The identity works before division. -/
theorem together (f : Matrix I E ℝ) (i j : I) :
    ∑ e, (f i e + f j e)^2 = cost f i + cost f j + 2*agreement f i j := by
  simp only [cost, agreement, Matrix.mul_apply, Matrix.transpose_apply,
    mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

/-- The global second-moment ratio is another lower bound. -/
theorem trace_bound (g : Matrix I I ℝ) :
    (∑ i, g i i)^2 ≤ (g.rank : ℝ) * ∑ i, pressure g i := by
  have nonneg (i : I) : 0 ≤ pressure g i := sum_nonneg fun _ _ => sq_nonneg _
  have line (i : I) : g i i ^ 2 ≤ share g i * pressure g i := by
    by_cases h : pressure g i = 0
    · have le : g i i ^ 2 ≤ pressure g i :=
        single_le_sum (f := fun j => g i j ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)
      rw [h] at le
      rwa [h,mul_zero]
    · rw [share,div_mul_cancel₀ _ h]
  apply le_trans _ (mul_le_mul_of_nonneg_right (certificate g)
    (sum_nonneg fun i _ => nonneg i))
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => div_nonneg (sq_nonneg _) (nonneg i))
    (fun i _ => nonneg i) (fun i _ => line i)

/-- Identical responses split one direction. Every row receives the
same share, even if the response itself is measured on a larger scale. -/
theorem copies [Nonempty I] (h : ℝ) (hx : h ≠ 0) :
    ∑ i, share (of (fun (_ _ : I) => h)) i = 1 := by
  have hn : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [share, pressure, nsmul_eq_mul, ← mul_div_assoc,hn,hx]

/-- Two separate rank-one observations can fill two apparent
directions in the mean. -/
def signs (p : ℝ) : Matrix Bool Unit ℝ := of fun i _ => if i then p else 1

theorem pooling :
    (signs 1).rank ≤ 1 ∧ (signs (-1)).rank ≤ 1 ∧
      ∑ i, share (agreement (signs 1) + agreement (signs (-1))) i = 2 := by
  refine ⟨by simpa using rank_le_card_width (signs 1),
          by simpa using rank_le_card_width (signs (-1)),?_⟩
  norm_num [agreement, Matrix.mul_apply, signs, share, pressure]

/-- The observer can make a lower bound on nonredundant dimensions
by replacing every share with a smaller, exactly represented one. -/
theorem issued (f : Matrix I E ℝ) (p : I → ℝ)
    (h : ∀ i, p i ≤ share (agreement f) i) :
    ∑ i, p i ≤ (f.rank : ℝ) :=
  (sum_le_sum (fun i _ => h i)).trans (counted f)

section Patterns

/-! ## Evaluating the responses to exchanges

For a single binary observation use the two differences (earlier
and later). Under exchange of the later observations their product
is the change of the joint count, with positive sign for a loss.
Each site carries four bits when comparing two such responses.
The product contributes only for complementary signatures.
-/

abbrev Code := Bool × Bool × Bool × Bool

def bit (x : Bool) : ℤ := if x then 1 else 0
def direction (x : Bool) : ℤ := if x then 1 else -1

def opposite (s : Code) : Code := (!s.1,!s.2.1,!s.2.2.1,!s.2.2.2)
def sign (s : Code) := direction s.1 * direction s.2.1 *
                         (direction s.2.2.1 * direction s.2.2.2)

def contrast (p q a b : Bool) := (bit p - bit a)*(bit q-bit b)

def joint (s t : Code) :=
  contrast s.1 s.2.1 t.1 t.2.1 *
    contrast s.2.2.1 s.2.2.2 t.2.2.1 t.2.2.2

theorem exchange (p q a b : Bool) :
    contrast p q a b = bit p * bit q + bit a * bit b - (bit p * bit b + bit a * bit q) := by
  unfold contrast
  ring

theorem match_bit (x y : Bool) :
    bit x - bit y = if y = !x then direction x else 0 := by
  cases x <;> cases y <;> decide

theorem product (s t : Code) :
    joint s t = if t = opposite s then sign s else 0 := by
  rcases s with ⟨p,q,a,b⟩
  rcases t with ⟨u,v,x,y⟩
  simp only [joint, contrast, match_bit, opposite, Prod.mk.injEq, sign]
  split_ifs <;> simp_all

theorem both_orders (s t : Code) :
    joint s t = (if s.2.1 then 0 else joint s t) + (if t.2.1 then 0 else joint t s) := by
  have h : joint t s = joint s t := by unfold joint contrast; ring
  rw [h]
  cases hs : s.2.1 <;> cases ht : t.2.1 <;> simp [joint, contrast, hs, ht]

def instances (t : E → Code) (r : Code) : ℤ := ∑ e, if t e = r then 1 else 0

theorem group (t : E → Code) (f : Code → ℤ) :
    ∑ e, f (t e) = ∑ r, instances t r * f r := by
  simp only [instances, sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  simp

theorem contract (t : E → Code) (s : Code) :
    ∑ e, joint s (t e) = instances t (opposite s) * sign s := by
  simp only [instances, sum_mul, product, ite_mul, one_mul, zero_mul]

/-- Both orders count the same product. The implementation takes only
the half with the later bit of the first observation clear. -/
theorem compressed (t : E → Code) :
    ∑ u, ∑ v, joint (t u) (t v) =
      2 * ∑ r, instances t r *
        (if r.2.1 then 0 else instances t (opposite r) * sign r) := by
  let w := fun i j => if (t i).2.1 then 0 else joint (t i) (t j)
  have price (i) : ∑ j, w i j =
      if (t i).2.1 then 0 else instances t (opposite (t i)) * sign (t i) := by
    cases h : (t i).2.1 <;> simp [w,h,contract]
  calc
    _ = ∑ i, ∑ j, (w i j + w j i) :=
      sum_congr rfl fun i _ => sum_congr rfl fun j _ => both_orders (t i) (t j)
    _ = (∑ i, ∑ j, w i j) + ∑ j, ∑ i, w i j := by simp only [sum_add_distrib]
    _ = 2 * ∑ i, ∑ j, w i j := by rw [two_mul, sum_comm (f := fun j i => w i j)]
    _ = _ := by
      simp_rw [price]
      exact congrArg (2 * ·) (group t fun r =>
        if r.2.1 then 0 else instances t (opposite r) * sign r)

end Patterns

#print axioms exchange
#print axioms compressed

#print axioms copies
#print axioms pooling
#print axioms issued

#print axioms together
#print axioms counted
#print axioms trace_bound

end Holonics.ResponseRank
