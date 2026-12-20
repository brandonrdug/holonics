import HolonicsResearch.HNN.Relation
import HolonicsResearch.HNN.Corroboration

/-!
# Recovering a name across a cut

Fix the observed input slots and the names available on the other
side. A receiver can lose many output directions while distinguishing
every one of these names. Membership in a smaller span certifies
existence after withdrawals. Separation in a larger span certifies
uniqueness even if the other observations are put back.

The statements concern a fixed frame. A new observation can change
its slots, its loss space, or the catalogue of admissible answers.
-/

namespace Holonics.Completion

open Submodule ChartRelation
variable {k A B C I P L : Type*} [Field k]
variable [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
variable [AddCommGroup C] [Module k C]

/-- Names have distinct images after discarding all unobserved
output directions. -/
def Separates (R : Submodule k (A × B)) (name : L → B) : Prop :=
  Function.Injective (fun i => (hidden R).mkQ (name i))

variable {R S T : Submodule k (A × B)} {name : L → B}

theorem fibre_name (sep : Separates R name) {x : A} {i : L}
    (given : (x, name i) ∈ S) (lo : S ≤ T) (hi : T ≤ R) (j : L) :
    (x, name j) ∈ T ↔ j = i := by
  constructor
  · intro h
    exact sep (same_read R (hi h) (hi (lo given)))
  · rintro rfl
    exact lo given

/-- Any conserved response that distinguishes the names suffices,
even when it ignores most of the coordinates on the receiving side. -/
theorem detectable (f : B →ₗ[k] C) (constant : preserved R f)
    (different : Function.Injective (f ∘ name)) : Separates R name := by
  intro i j equal
  have loss : name i - name j ∈ hidden R :=
    (Submodule.Quotient.eq (hidden R)).mp equal
  have e : f (name i - name j) = 0 := (annihilator R f).mp constant loss
  rw [map_sub, sub_eq_zero] at e
  exact different e

/-- A coordinate that actually distinguishes two observed names
cannot be thrown away while keeping a separating quotient. -/
theorem needed (π : A →ₗ[k] C) {a b : A} {i j : L}
    (ha : (a, name i) ∈ R) (hb : (b, name j) ∈ R)
    (fold : π a = π b) (distinct : i ≠ j) :
    ¬ Separates (R.map (π.prodMap LinearMap.id)) name := by
  intro sep
  have first : (π a, name i) ∈ R.map (π.prodMap LinearMap.id) :=
    ⟨(a, name i),ha,rfl⟩
  have second : (π b, name j) ∈ R.map (π.prodMap LinearMap.id) :=
    ⟨(b, name j),hb,rfl⟩
  rw [fold] at first
  exact distinct (sep (same_read _ first second))

section Sites
variable (k : Type*) [Field k] {V : Type*} [AddCommGroup V] [Module k V]
variable (row : I → V) (sites : I → Set P)

def repeated (i : I) : Prop :=
  ∃ p ∈ sites i, ∃ q ∈ sites i, p ≠ q

/-- Each distinct input and its output give just one row.
Repeated visits at one place cannot corroborate it. -/
def supported : Submodule k V :=
  ⨅ i : I, span k (row '' {j | repeated sites j ∧ j ≠ i})

/-- The same single-deletion bank as the receiver, indexed only
by distinct cells seen at two or more places. -/
theorem from_bank (enough : ∃ j, repeated sites j) :
    supported k row sites =
      Corroboration.durable k (fun i : {j // repeated sites j} => row i.val) := by
  apply le_antisymm
  · refine le_iInf fun i => (iInf_le _ i.val).trans (span_mono ?_)
    rintro _ ⟨j,⟨rep,ne⟩,rfl⟩
    exact ⟨⟨j,rep⟩,fun h => ne (congrArg Subtype.val h),rfl⟩
  · refine le_iInf fun i => ?_
    obtain ⟨j,rep,choice⟩ : ∃ j, repeated sites j ∧ (repeated sites i → j = i) := by
      by_cases h : repeated sites i
      · exact ⟨i,h,fun _ => rfl⟩
      · obtain ⟨j,hj⟩ := enough
        exact ⟨j,hj,fun hi => (h hi).elim⟩
    refine (Corroboration.omit_one _ ⟨j,rep⟩).trans (span_mono ?_)
    rintro _ ⟨u,ne,rfl⟩
    refine ⟨u.val,⟨u.property,?_⟩,rfl⟩
    rintro rfl
    exact ne (Subtype.ext (choice u.property).symm)

/-- Erase an arbitrary entire place and all copies of a
possibly unrelated cell. -/
def surviving (p : P) (i : I) : Submodule k V :=
  span k (row '' {j | (∃ q ∈ sites j, q ≠ p) ∧ j ≠ i})

theorem below (p : P) (i : I) :
    supported k row sites ≤ surviving k row sites p i := by
  refine (iInf_le _ i).trans (span_mono ?_)
  rintro _ ⟨j,⟨⟨a,ha,b,hb,ne⟩,hj⟩,rfl⟩
  refine ⟨j,⟨?_,hj⟩,rfl⟩
  by_cases h : a = p
  · exact ⟨b,hb,by subst p; exact ne.symm⟩
  · exact ⟨a,ha,h⟩

theorem above (p : P) (i : I) :
    surviving k row sites p i ≤ span k (Set.range row) := by
  apply span_mono
  rintro _ ⟨j,_,rfl⟩
  exact ⟨j,rfl⟩

/-- A probe that sees the proposed pair must see at least two
distinct supported cells. For a name encoded by a unit vector,
take the projection onto that output coordinate. -/
theorem necessary [Nonempty I] {w : V} (hw : w ∈ supported k row sites)
    (probe : V →ₗ[k] k) (visible : probe w ≠ 0) :
    ∃ i j, i ≠ j ∧ repeated sites i ∧ repeated sites j ∧
      probe (row i) ≠ 0 ∧ probe (row j) ≠ 0 := by
  have find (i : I) : ∃ j, repeated sites j ∧ j ≠ i ∧ probe (row j) ≠ 0 := by
    by_contra missing
    have hide : span k (row '' {j | repeated sites j ∧ j ≠ i}) ≤ LinearMap.ker probe := by
      refine span_le.mpr ?_
      rintro _ ⟨j,⟨h,ne⟩,rfl⟩
      exact LinearMap.mem_ker.mpr (by_contra fun seen => missing ⟨j,h,ne,seen⟩)
    exact visible (hide ((show supported k row sites ≤
      span k (row '' {j | repeated sites j ∧ j ≠ i}) from iInf_le _ i) hw))
  obtain ⟨i,hi,_,pi⟩ := find (Classical.arbitrary I)
  obtain ⟨j,hj,ne,pj⟩ := find i
  exact ⟨i,j,ne.symm,hi,hj,pi,pj⟩

end Sites

variable (row : I → A × B) (sites : I → Set P)

theorem withdraw (sep : Separates (span k (Set.range row)) name)
    {x : A} {i : L} (h : (x, name i) ∈ supported k row sites)
    (p : P) (cell : I) (j : L) :
    (x, name j) ∈ surviving k row sites p cell ↔ j = i :=
  fibre_name sep h (below k row sites p cell) (above k row sites p cell) j

/-- Every cell counted as a successful test is recoverable with
its own answer entirely absent and one further place gone. -/
theorem test (sep : Separates (span k (Set.range row)) name) (cell : I)
    {x : A} {i : L} (key : row cell = (x, name i))
    (counted : row cell ∈ supported k row sites) (p : P) (j : L) :
    (x, name j) ∈ surviving k row sites p cell ↔ j = i :=
  withdraw row sites sep (key ▸ counted) p cell j

section Rectangle
variable {U V : Type*} [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V]

/-- A genuine failure of this chart. If the corners of a rectangle
name the two diagonals, their doubled images coincide. The rational
receiver can cancel two and is obliged to abstain. -/
theorem diagonal {R : Submodule ℚ (U × V)} {name : L → V} {i j : L}
    (ne : i ≠ j) {a b c d : U} (cross : a+d = b+c)
    (ha : (a,name i) ∈ R) (hb : (b,name j) ∈ R)
    (hc : (c,name j) ∈ R) (hd : (d,name i) ∈ R) :
    ¬ Separates R name := by
  intro sep
  have h : (a+d,name i+name i) ∈ R := R.add_mem ha hd
  rw [cross] at h
  have e := same_read R h (show (b+c,name j+name j) ∈ R from R.add_mem hb hc)
  rw [map_add, map_add, ← two_smul ℚ, ← two_smul ℚ] at e
  have cancel := congrArg (fun x => (2 : ℚ)⁻¹ • x) e
  simp only [inv_smul_smul₀ (by norm_num : (2 : ℚ) ≠ 0)] at cancel
  exact ne (sep cancel)

end Rectangle

/-- The length of a frame limits where it is observed. Its width d
counts coordinates over all observations. The C test for a square
per pivot or cell uses division to avoid overflowing the product. -/
theorem room (n d k : ℕ) (hd : 0 < d) :
    (d ≤ n/d/d ∧ k ≤ n/d/d) ↔ d*d * max d k ≤ n := by
  rw [← max_le_iff,Nat.le_div_iff_mul_le hd,Nat.le_div_iff_mul_le hd]
  rw [show max d k*d*d = d*d*max d k by ring]

/-- Early refusal cannot discard a frame affordable at the end. -/
theorem paid_prefix {n d k D K : ℕ} (hd : 0 < d) (a : d ≤ D) (b : k ≤ K)
    (paid : D ≤ n/D/D ∧ K ≤ n/D/D) : d ≤ n/d/d ∧ k ≤ n/d/d := by
  rw [room n d k hd]
  have limit := (room n D K (hd.trans_le a)).mp paid
  exact (Nat.mul_le_mul (Nat.mul_le_mul a a) (max_le_max a b)).trans limit

#print axioms detectable
#print axioms needed
#print axioms from_bank
#print axioms necessary
#print axioms withdraw
#print axioms test
#print axioms diagonal
#print axioms room
#print axioms paid_prefix

end Holonics.Completion
