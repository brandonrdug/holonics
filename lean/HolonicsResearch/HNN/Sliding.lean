import HolonicsResearch.HNN.NormalPhases

/-!
# What survives an overlapping change of coordinates?

A rule sees r+1 consecutive letters and issues one letter at the right
edge. Count input blocks with their r letters of shared context only
once. These counts decide whether the image of a normal stream is normal.

An interval sequence illustrates the importance of retaining phase.
Given the initial note, the intervals determine all the notes. Both
streams can be normal and even their simultaneous letters uniform, yet
their joint stream necessarily fails the test at length two.
-/

noncomputable section
namespace Holonics.Sliding
open Holonics.NormalPhases Filter Finset
open scoped Topology

variable {A B : Type*} {r k : ℕ}

def read (f : (Fin (r+1) → A) → B) (s : ℕ → A) (n : ℕ) : B := f (block s (r+1) n)

def windows (f : (Fin (r+1) → A) → B) (v : Fin (r+k) → A) (i : Fin k) : B :=
  f (fun j => v ⟨i.val + j.val, by omega⟩)

theorem overlap (f : (Fin (r+1) → A) → B) (s : ℕ → A) (k n : ℕ) :
    block (read f s) k n = windows f (block s (r+k) n) := by
  funext i
  simp only [read,windows,block]
  apply congrArg f
  funext j
  simp [block,add_assoc]

section Count
variable [Fintype A] [DecidableEq B] (f : (Fin (r+1) → A) → B)

def lifts (w : Fin k → B) : ℕ :=
  ∑ v : Fin (r+k) → A, if windows f v = w then 1 else 0

theorem frequency_limit {s : ℕ → A} (h : Normal s) (w : Fin k → B) :
    Tendsto (frequency (read f s) w) atTop
      (𝓝 ((lifts f w : ℝ) / (Fintype.card A : ℝ)^(r+k))) := by
  have q := h (r+k) (fun v => if windows f v = w then 1 else 0)
  have same : frequency (read f s) w =
      mean (fun t => if windows f (block s (r+k) t) = w then 1 else 0) := by
    funext n
    simp [frequency,occurrences,mean,overlap]
  rw [same]
  simpa [uniform,lifts] using q

variable [Fintype B] [Nonempty A] [Nonempty B]

def Balanced (w : Fin k → B) : Prop :=
  lifts f w * Fintype.card B ^ k = Fintype.card A ^ (r+k)

theorem normal_iff_balanced {s : ℕ → A} (h : Normal s) :
    Normal (read f s) ↔ ∀ k (w : Fin k → B), Balanced f w := by
  rw [by_frequency]
  have test (k : ℕ) (w : Fin k → B) :
      (lifts f w : ℝ) / (Fintype.card A : ℝ)^(r+k) = 1 / (Fintype.card B : ℝ)^k ↔
      Balanced f w := by
    rw [div_eq_div_iff (by positivity) (by positivity), one_mul, Balanced]
    norm_cast
  constructor
  · exact fun g k w => (test k w).mp (tendsto_nhds_unique (frequency_limit f h w) (g k w))
  · intro g k w
    rw [← (test k w).mpr (g k w)]
    exact frequency_limit f h w

end Count

section Music
variable (e : A → A ≃ A)

/-- Given the present letter the rule is invertible in the next one. -/
def steps (s : ℕ → A) (n : ℕ) := e (s n) (s (n+1))

def record (v : Fin (k+1) → A) : A × (Fin k → A) :=
  (v 0, fun i => e (v i.castSucc) (v i.succ))

theorem record_injective (k : ℕ) : Function.Injective (record (k:=k) e) := by
  intro x y h
  rw [record,record,Prod.mk.injEq] at h
  funext i
  induction i using Fin.induction with
  | zero => exact h.1
  | succ i ih =>
    have d := congrFun h.2 i
    rw [ih] at d
    exact (e _).injective d

variable [Fintype A]

def coordinates (k : ℕ) : (Fin (k+1) → A) ≃ A × (Fin k → A) :=
  Equiv.ofBijective (record e) <|
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨record_injective e k, by simp [pow_succ']⟩

variable [Nonempty A] {s : ℕ → A}

theorem steps_normal (h : Normal s) : Normal (steps e s) := by
  intro k f
  let g : A × (Fin k → A) → ℝ := fun z => f z.2
  have q := h (k+1) (g ∘ coordinates e k)
  have eq : uniform (g ∘ coordinates e k) = uniform f := by
    unfold uniform
    rw [Fintype.card_congr (coordinates e k),
      show ∑ v, (g ∘ coordinates e k) v = ∑ z, g z from (coordinates e k).sum_comp g,
      Fintype.sum_prod_type,Fintype.card_prod]
    simp only [g,sum_const,card_univ,nsmul_eq_mul,Nat.cast_mul]
    exact mul_div_mul_left _ _ (by positivity)
  have word (n : ℕ) : block (steps e s) k n = (coordinates e k (block s (k+1) n)).2 := by
    funext i
    change e (s (n+i.val)) (s (n+i.val+1)) = e (s (n+i.val)) (s (n+(i.val+1)))
    rw [add_assoc]
  simp_rw [word]
  rw [eq] at q
  exact q

omit [Nonempty A] in
/-- Every test restricted to the simultaneous pair sees the uniform law. -/
theorem now (h : Normal s) (f : A × A → ℝ) :
    Tendsto (mean (fun t => f (s t,steps e s t))) atTop (𝓝 (uniform f)) := by
  let E : (Fin 2 → A) ≃ A × A :=
    (coordinates e 1).trans (Equiv.prodCongr (Equiv.refl A) (Equiv.funUnique (Fin 1) A))
  have q := h 2 (f ∘ E)
  have eq : uniform (f ∘ E) = uniform f := by
    unfold uniform
    rw [Fintype.card_congr E]
    exact congrArg (· / (Fintype.card (A × A) : ℝ)) (E.sum_comp f)
  rw [eq] at q
  exact q

omit [Nonempty A] in
theorem overlap_forbids [Nontrivial A] (x : ℕ → A) : ¬ Normal (pair x (steps e x)) := by
  classical
  obtain ⟨a,b,d⟩ := exists_pair_ne A
  let w : Fin 2 → A × A := fun _ => (a,e a b)
  have absent (t : ℕ) : block (pair x (steps e x)) 2 t ≠ w := by
    intro h
    have h₀ : x t = a ∧ e (x t) (x (t+1)) = e a b := by
      simpa [block,pair,steps,w] using congrFun h 0
    have h₁ : x (t+1) = a := by simpa [block,pair,w] using congrArg Prod.fst (congrFun h 1)
    exact d ((e a).injective (by simpa [h₀.1,h₁] using h₀.2))
  intro h
  have y := (normal_iff _).mp h 2 w
  have z : mean (fun t => if block (pair x (steps e x)) 2 t = w then 1 else 0) =
      fun _ => (0 : ℝ) := by funext n; simp [mean,absent]
  rw [z] at y
  exact (by positivity : 1 / (Fintype.card (A × A) : ℝ)^2 ≠ 0)
    (tendsto_nhds_unique y tendsto_const_nhds)

theorem intervals {G : Type*} [Fintype G] [AddGroup G] {x : ℕ → G} (h : Normal x) :
    Normal (fun n => x (n+1) - x n) := by
  simp only [sub_eq_add_neg]
  exact steps_normal (fun a => Equiv.addRight (-a)) h

end Music

#print axioms normal_iff_balanced
#print axioms intervals
#print axioms now
#print axioms overlap_forbids
end Holonics.Sliding
