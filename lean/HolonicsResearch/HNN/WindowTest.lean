import HolonicsResearch.HNN.Sliding
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# How many lengths test a fixed window rule?

The question concerns a known rule on a normal input, with its full
table of possible continuations. A finite sample cannot certify the
normality of an arbitrary source.

Count the possible contexts at the first window. Each output letter
advances their weights by a linear map. A future word asks one linear
question of these weights. The questions span a space of dimension at
most the number of contexts. The proof uses the forward-space test for
weighted automata, applied to the imbalance of one preceding letter.
-/

noncomputable section
namespace Holonics.Sliding
open Holonics.NormalPhases Finset Module
variable {A B : Type*} {r k : ℕ}

section Span
variable {V : Type*} [AddCommGroup V] [Module ℚ V]
variable (F : ∀ k : ℕ, (Fin k → B) → V)

def questions (n : ℕ) : Submodule ℚ V :=
  Submodule.span ℚ {x | ∃ m ≤ n, ∃ w : Fin m → B, F m w = x}

theorem short {n : ℕ} (le : k ≤ n) (w : Fin k → B) : F k w ∈ questions F n :=
  Submodule.subset_span ⟨k,le,w,rfl⟩

theorem more (n : ℕ) : questions F n ≤ questions F (n+1) := by
  apply Submodule.span_le.mpr
  rintro x ⟨m,le,w,rfl⟩
  exact short F (by omega) w

/-- Once the span stays still for one step it stays still forever. -/
theorem all_questions (step : B → V →ₗ[ℚ] V)
    (next : ∀ k b w, F (k+1) (Fin.cons b w) = step b (F k w))
    {n : ℕ} (stop : questions F (n+1) ≤ questions F n)
    (k : ℕ) (w : Fin k → B) : F k w ∈ questions F n := by
  have closed (b : B) : questions F n ≤ (questions F n).comap (step b) := by
    apply Submodule.span_le.mpr
    rintro x ⟨m,le,u,rfl⟩
    change step b (F m u) ∈ questions F n
    rw [← next]
    exact stop (short F (by omega) _)
  induction k with
  | zero => exact short F (Nat.zero_le _) w
  | succ k ih =>
    rw [← Fin.cons_self_tail w,next]
    exact closed _ (ih _)

theorem short_questions [FiniteDimensional ℚ V] (step : B → V →ₗ[ℚ] V)
    (next : ∀ k b w, F (k+1) (Fin.cons b w) = step b (F k w))
    (first : ∃ w, F 0 w ≠ 0) (L : V →ₗ[ℚ] ℚ)
    (h : ∀ k < finrank ℚ V, ∀ w, L (F k w) = 0) :
    ∀ k w, L (F k w) = 0 := by
  have ends : ∃ n < finrank ℚ V, questions F (n+1) ≤ questions F n := by
    by_contra! no
    have grows (n : ℕ) (le : n ≤ finrank ℚ V) : n < finrank ℚ (questions F n) := by
      induction n with
      | zero =>
        obtain ⟨v,hv⟩ := first
        exact finrank_pos_iff_exists_ne_zero.mpr
          ⟨⟨F 0 v,short F le_rfl v⟩,fun e => hv (congrArg Subtype.val e)⟩
      | succ n ih =>
        exact lt_of_le_of_lt (ih (by omega))
          (Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge (more F n) (no n le)))
    exact (questions F _).finrank_le.not_gt (grows _ le_rfl)
  obtain ⟨n,lt,stop⟩ := ends
  have vanish : questions F n ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro x ⟨m,le,w,rfl⟩
    exact h m (by omega) w
  exact fun k w => vanish (all_questions F step next stop k w)

end Span

def initial (v : Fin (r+k) → A) (i : Fin r) := v ⟨i.val,by omega⟩

theorem initial_cons (a : A) (v : Fin (r+k) → A) :
    initial (k:=k+1) (Fin.cons a v) = Fin.init (Fin.cons a (initial v) : Fin (r+1) → A) := by
  funext i
  have le : r+1 ≤ r+(k+1) := by omega
  have take (j : Fin (r+1)) :
      (Fin.cons a v : Fin (r+(k+1)) → A) (Fin.castLE le j) =
      (Fin.cons a (initial v) : Fin (r+1) → A) j := by
    cases j using Fin.cases with
    | zero => simp
    | succ j =>
      change (Fin.cons a v : Fin (r+k+1) → A) (Fin.succ ⟨j.val,by omega⟩) = _
      simp only [Fin.cons_succ,initial]
  exact take i.castSucc

variable (f : (Fin (r+1) → A) → B)

theorem windows_cons (a : A) (v : Fin (r+k) → A) :
    windows (k:=k+1) f (Fin.cons a v) =
      Fin.cons (f (Fin.cons a (initial v))) (windows f v) := by
  funext i
  cases i using Fin.cases with
  | zero =>
    rw [Fin.cons_zero]
    apply congrArg f
    funext j
    cases j using Fin.cases with
    | zero => simp
    | succ j =>
      simp only [Fin.val_zero,Nat.zero_add]
      change (Fin.cons a v : Fin (r+k+1) → A) (Fin.succ ⟨j.val,by omega⟩) = _
      simp only [Fin.cons_succ,initial]
  | succ i =>
    rw [Fin.cons_succ]
    apply congrArg f
    funext j
    have same : (⟨i.succ.val+j.val,by omega⟩ : Fin (r+(k+1))) =
        (⟨i.val+j.val,by omega⟩ : Fin (r+k)).succ := by ext; simp [Nat.succ_add]
    simp only [same,Fin.cons_succ]

variable [Fintype A] [DecidableEq B]

abbrev Weights (A : Type*) (r : ℕ) := (Fin r → A) → ℚ

def advance (b : B) : Weights A r →ₗ[ℚ] Weights A r where
  toFun u s := ∑ a : A, if f (Fin.cons a s) = b then
    u (Fin.init (Fin.cons a s : Fin (r+1) → A)) else 0
  map_add' u v := by
    funext s
    simp only [Pi.add_apply,← sum_add_distrib]
    apply sum_congr rfl
    intro a _
    split <;> simp
  map_smul' q v := by
    funext s
    simp [Finset.mul_sum]

def ask (k : ℕ) (w : Fin k → B) : Weights A r →ₗ[ℚ] ℚ where
  toFun u := ∑ v : Fin (r+k) → A, if windows f v = w then u (initial v) else 0
  map_add' u v := by
    simp only [Pi.add_apply,← sum_add_distrib]
    apply sum_congr rfl
    intro a _
    split <;> simp
  map_smul' q v := by simp [Finset.mul_sum]

theorem ask_cons (k : ℕ) (b : B) (w : Fin k → B) :
    ask f (k+1) (Fin.cons b w) = (ask f k w).comp (advance f b) := by
  apply LinearMap.ext
  intro u
  let E := Fin.consEquiv (n:=r+k) (fun _ => A)
  simp only [LinearMap.comp_apply,ask,advance,LinearMap.coe_mk,AddHom.coe_mk]
  refine (E.sum_comp (fun v => if windows (k:=k+1) f v = Fin.cons b w then
    u (initial (k:=k+1) v) else 0)).symm.trans ?_
  rw [Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro v _
  change (∑ a : A, if windows (k:=k+1) f (Fin.cons a v) = Fin.cons b w then
    u (initial (k:=k+1) (Fin.cons a v)) else 0) = _
  by_cases hw : windows f v = w <;> simp [windows_cons,Fin.cons_inj,initial_cons,hw]

theorem total (w : Fin k → B) : ask f k w 1 = (lifts f w : ℚ) := by
  simp [ask,lifts]

theorem empty (w : Fin 0 → B) : lifts f w = Fintype.card A ^ r := by
  have e (v : Fin (r+0) → A) : windows f v = w := Subsingleton.elim _ _
  simp [lifts,e]

variable [Fintype B]

/-- How much does the preceding output b distort the number of lifts?
The two terms put questions of successive lengths on the same scale. -/
def imbalance (b : B) : (Weights A r →ₗ[ℚ] ℚ) →ₗ[ℚ] ℚ where
  toFun L := (Fintype.card B : ℚ) * L (advance f b 1) - (Fintype.card A : ℚ) * L 1
  map_add' _ _ := by simp only [LinearMap.add_apply]; ring
  map_smul' _ _ := by simp; ring

theorem imbalance_zero (b : B) (w : Fin k → B) :
    imbalance f b (ask f k w) = 0 ↔
      Fintype.card B * lifts f (Fin.cons b w) = Fintype.card A * lifts f w := by
  have x : ask f k w (advance f b 1) = (lifts f (Fin.cons b w) : ℚ) := by
    rw [← total,ask_cons]
    rfl
  simp only [imbalance,LinearMap.coe_mk,AddHom.coe_mk,x,total,sub_eq_zero]
  norm_cast

variable [Nonempty B]

theorem one_longer (b : B) {w : Fin k → B} (hw : Balanced f w) :
    Balanced f (Fin.cons b w) ↔ imbalance f b (ask f k w) = 0 := by
  rw [imbalance_zero,Balanced,pow_succ',← Nat.add_assoc,pow_succ']
  unfold Balanced at hw
  rw [← hw]
  rw [← mul_assoc,← mul_assoc,mul_comm (lifts _ _)]
  exact mul_left_inj' (by positivity)

variable [Nonempty A]

/-- A short, exact test on the rule table, assuming normal input.
The total number of words through this length can still be large. -/
theorem finite_test {s : ℕ → A} (h : Normal s) :
    Normal (read f s) ↔ ∀ k ≤ Fintype.card A ^ r, ∀ w : Fin k → B, Balanced f w := by
  rw [normal_iff_balanced f h]
  refine ⟨fun q k _ w => q k w, ?_⟩
  intro q
  have vanish (b : B) : ∀ k w, imbalance f b (ask f k w) = 0 := by
    apply short_questions (ask f) (fun a => LinearMap.lcomp ℚ ℚ (advance f a)) (ask_cons f)
    · let w : Fin 0 → B := Fin.elim0
      refine ⟨w,fun g => ?_⟩
      have e := total f w
      rw [empty,g,LinearMap.zero_apply] at e
      exact (by positivity : (↑(Fintype.card A ^ r) : ℚ) ≠ 0) e.symm
    · intro m lt w
      rw [Module.finrank_linearMap_self] at lt
      change m < finrank ℚ ((Fin r → A) → ℚ) at lt
      rw [Module.finrank_pi] at lt
      simp at lt
      exact (one_longer f b (q m (by omega) w)).mp (q (m+1) lt _)
  intro k w
  induction k with
  | zero => exact q 0 (by omega) w
  | succ k ih =>
    rw [← Fin.cons_self_tail w]
    exact (one_longer f _ (ih _)).mpr (vanish _ _ _)

/-- A finite budget for the initial phase cannot supply a missing
factor at every step. The same argument works with any positive
common denominator d for the initial weights. -/
theorem radix {a b d : ℕ} (hb : 0 < b) (hd : 0 < d)
    (h : b^d ∣ d * a^d) : b ∣ a := by
  let g := Nat.gcd b a
  obtain ⟨m,n,co,(x : b = m*g),(y : a = n*g)⟩ := Nat.exists_coprime b a
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hb
  have f : m^d ∣ d * n^d := by
    rw [x,y,mul_pow,mul_pow,← mul_assoc] at h
    exact (Nat.mul_dvd_mul_iff_right (pow_pos hg d)).mp h
  have le := Nat.le_of_dvd hd ((Nat.Coprime.pow d d co).dvd_of_dvd_mul_right f)
  have one : m = 1 := by
    have hm : m ≠ 0 := fun e => by simp [e] at x; omega
    by_contra ne
    have large : 2 ≤ m := by omega
    exact d.lt_two_pow_self.not_ge ((Nat.pow_le_pow_left large d).trans le)
  rw [x,y,one,one_mul]
  exact dvd_mul_left _ _

/-- At one letter per tick, a finite overlap can preserve normality
for some rule exactly when the output radix divides the input radix. -/
theorem possible (r : ℕ) {s : ℕ → A} (h : Normal s) :
    (∃ f : (Fin (r+1) → A) → B, Normal (read f s)) ↔ Fintype.card B ∣ Fintype.card A := by
  constructor
  · rintro ⟨g,hg⟩
    let d := Fintype.card A ^ r
    obtain ⟨b⟩ := ‹Nonempty B›
    have test := (normal_iff_balanced g h).mp hg d (fun _ => b)
    unfold Balanced at test
    rw [pow_add] at test
    exact radix Fintype.card_pos (pow_pos Fintype.card_pos r)
      (dvd_of_mul_left_eq _ test)
  · rintro ⟨m,hm⟩
    have : NeZero m := ⟨by intro z; simp [z] at hm⟩
    let E : A ≃ B × Fin m := Fintype.equivOfCardEq (by simp [hm])
    refine ⟨fun v => (E (v 0)).1, ?_⟩
    exact project (a:=fun i => (E (s i)).1) (b:=fun i => (E (s i)).2) (recode E h)

#print axioms short_questions
#print axioms ask_cons
#print axioms finite_test
#print axioms possible
end Holonics.Sliding
