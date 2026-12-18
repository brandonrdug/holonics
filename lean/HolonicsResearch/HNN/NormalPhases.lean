import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-!
# Normal marginals, a deterministic crossing

Normality is stated in the given digit alphabet, using every overlapping
block. No hypothesis about the digits of a particular number is made.

If a pair of voices is normal in the product alphabet, summing its
letters in a finite additive group supplies a third voice. Every pair is
normal. A receiver of one current cue and any fixed length of its joint
past with the third voice is right with frequency exactly one over the
alphabet size. A receiver of both current cues can be right every time.
-/

namespace Holonics.NormalPhases

open Filter Finset
open scoped Topology
noncomputable section

variable {A B : Type*} [Fintype A] [Fintype B]

def block (s : ℕ → A) (k t : ℕ) : Fin k → A := fun i => s (t+i.val)

def mean (u : ℕ → ℝ) (n : ℕ) : ℝ := (∑ i ∈ range n, u i)/n

def uniform (f : A → ℝ) : ℝ := (∑ a, f a) / Fintype.card A

/-- Equivalently, every real-valued test on a finite word sees its
uniform mean along the stream. -/
def Normal (s : ℕ → A) : Prop :=
  ∀ k (f : (Fin k → A) → ℝ),
    Tendsto (mean (fun t => f (block s k t))) atTop (𝓝 (uniform f))

/-- Check against the ordinary frequency definition. -/
theorem normal_iff [DecidableEq A] (s : ℕ → A) :
    Normal s ↔ ∀ k (w : Fin k → A),
    Tendsto (mean (fun t => if block s k t = w then 1 else 0)) atTop
      (𝓝 (1 / (Fintype.card A : ℝ)^k)) := by
  constructor
  · intro h k w
    simpa [uniform,Fintype.card_fun] using h k (fun u => if u = w then 1 else 0)
  · intro h k f
    have q (w : Fin k → A) := (h k w).const_mul (f w)
    have z := tendsto_finsetSum (univ : Finset (Fin k → A)) (fun w _ => q w)
    have test (n : ℕ) :
        (∑ w, f w * mean (fun t => if block s k t = w then 1 else 0) n)
        = mean (fun t => f (block s k t)) n := by
      simp only [mean, ← mul_div_assoc, ← sum_div, mul_sum]
      rw [sum_comm]
      simp
    simp_rw [test] at z
    simpa only [uniform, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
      ← sum_mul, mul_one_div, ← sum_div] using z

theorem recode (e : A ≃ B) {s : ℕ → A} (h : Normal s) : Normal (e ∘ s) := by
  intro k f
  let E := Equiv.arrowCongr (Equiv.refl (Fin k)) e
  have q := h k (f ∘ E)
  have eq : uniform (f ∘ E) = uniform f := by
    unfold uniform
    rw [Fintype.card_congr E]
    exact congrArg (· / (Fintype.card (Fin k → B) : ℝ)) (E.sum_comp f)
  rw [eq] at q
  exact q

def pair (a : ℕ → A) (b : ℕ → B) : ℕ → A × B := fun i => (a i,b i)

theorem project [Nonempty B] {a : ℕ → A} {b : ℕ → B} (h : Normal (pair a b)) :
    Normal a := by
  intro k f
  let E := Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => A) (fun _ => B)
  let g : (Fin k → A) × (Fin k → B) → ℝ := fun p => f p.1
  have q := h k (g ∘ E)
  have eq : uniform (g ∘ E) = uniform f := by
    unfold uniform
    rw [Fintype.card_congr E, show ∑ w, (g ∘ E) w = ∑ w, g w from E.sum_comp g,
        Fintype.sum_prod_type, Fintype.card_prod]
    simp only [g,sum_const,card_univ,nsmul_eq_mul,← mul_sum,Nat.cast_mul]
    have hb : (Fintype.card (Fin k → B) : ℝ) ≠ 0 := by positivity
    rw [mul_comm _ (Fintype.card (Fin k → B) : ℝ),mul_div_mul_left _ _ hb]
  rw [eq] at q
  exact q

/-- Normality guarantees encounter, with no assumption on its delay. -/
theorem encounter [Nonempty A] {s : ℕ → A} (h : Normal s) (a : A) :
    ∃ t, s t = a := by
  classical
  by_contra! absent
  let w : Fin 1 → A := fun _ => a
  have e (t : ℕ) : block s 1 t ≠ w := by
    intro g
    exact absent t (by simpa [block,w] using congrFun g 0)
  have yes := (normal_iff _).mp h 1 w
  have z : mean (fun t => if block s 1 t = w then 1 else 0) = fun _ => (0:ℝ) := by
    funext n
    simp [mean,e]
  rw [z] at yes
  have impossible : 1 / (Fintype.card A : ℝ)^1 = 0 :=
    tendsto_nhds_unique yes tendsto_const_nhds
  exact (by positivity : 1 / (Fintype.card A : ℝ)^1 ≠ 0) impossible

/-- The two-cue law can itself be unknown. Some finite prefix already
determines every time-independent response on the two current cues. -/
theorem identifies [Nonempty A] [Nonempty B] {a : ℕ → A} {b : ℕ → B}
    (h : Normal (pair a b)) (D : Type*) :
    ∃ n : ℕ, ∀ f g : A → B → D, (∀ i < n, f (a i) (b i) = g (a i) (b i)) → f = g := by
  choose t ht using encounter h
  refine ⟨univ.sup t + 1, fun f g eq => ?_⟩
  funext u v
  have lim : t (u,v) ≤ univ.sup t := le_sup (f := t) (mem_univ (u,v))
  have e := eq (t (u,v)) (by omega)
  have h' := ht (u,v)
  simp only [pair, Prod.mk.injEq] at h'
  rwa [h'.1,h'.2] at e

section Chord
variable {G : Type*} [AddGroup G] [Fintype G]

def left : G × G ≃ G × G where
  toFun p := (p.1,p.1+p.2)
  invFun p := (p.1,-p.1+p.2)
  left_inv p := by simp
  right_inv p := by simp

def right : G × G ≃ G × G where
  toFun p := (p.2,p.1+p.2)
  invFun p := (p.2-p.1,p.1)
  left_inv p := by simp
  right_inv p := by simp

/-- Every pair has the complete limiting block law. -/
theorem all_pairs {a b : ℕ → G} (h : Normal (pair a b)) :
    Normal (pair a (a+b)) ∧ Normal (pair b (a+b)) :=
  by
    have l : pair a (a+b) = left ∘ pair a b := rfl
    have r : pair b (a+b) = right ∘ pair a b := rfl
    rw [l,r]
    exact ⟨recode (left (G:=G)) h, recode (right (G:=G)) h⟩

theorem all_voices {a b : ℕ → G} (h : Normal (pair a b)) :
    Normal a ∧ Normal b ∧ Normal (a+b) := by
  obtain ⟨u,v⟩ := all_pairs h
  have eq : pair (a+b) a = Equiv.prodComm G G ∘ pair a (a+b) := rfl
  have q : Normal (pair (a+b) a) := by rw [eq]; exact recode _ u
  exact ⟨project (a:=a) (b:=a+b) u,project (a:=b) (b:=a+b) v,project (a:=a+b) (b:=a) q⟩

/-- The full triple omits even a one-letter word. -/
theorem triple [Nontrivial G] [DecidableEq G] (a b : ℕ → G) :
    ¬ Normal (pair (pair a b) (a+b)) := by
  intro h
  obtain ⟨c,hc⟩ := exists_ne (0:G)
  let w : Fin 1 → (G × G) × G := fun _ => ((0,0),c)
  have e (t : ℕ) : block (pair (pair a b) (a+b)) 1 t ≠ w := by
    intro g
    have d := congrFun g 0
    simp [block,pair,w] at d
    exact hc (by rw [← d.2, d.1.1, d.1.2, add_zero])
  have wrong := (normal_iff _).mp h 1 w
  have zero : Tendsto (mean (fun t => if block (pair (pair a b) (a+b)) 1 t = w then 1 else 0))
      atTop (𝓝 0) := by
    have eq : mean (fun t => if block (pair (pair a b) (a+b)) 1 t = w then 1 else 0) =
        fun _ => (0:ℝ) := by funext n; simp [mean,e]
    rw [eq]
    exact tendsto_const_nhds
  exact (by positivity : (1:ℝ) / (Fintype.card ((G × G) × G) : ℝ)^1 ≠ 0)
    (tendsto_nhds_unique wrong zero)

/-- One current cue is visible. Both voices of the preceding k pairs
are visible too. Only the final answer is hidden. -/
def hit {k : ℕ} [DecidableEq G] (f : (Fin k → G × G) → G → G)
    (w : Fin (k+1) → G × G) : ℝ :=
  if (w (Fin.last k)).2 = f (Fin.init w) (w (Fin.last k)).1 then 1 else 0

theorem hit_mean {k : ℕ} [DecidableEq G] (f : (Fin k → G × G) → G → G) :
    uniform (hit f) = 1 / (Fintype.card G : ℝ) := by
  let e := Fin.snocEquiv (n := k) (fun _ => G × G)
  have a (x y : G) (w : Fin k → G × G) :
      hit f (e ((x,y),w)) = if y = f w x then 1 else 0 := by
    simp [hit,e,Fin.snocEquiv]
  have b (w : Fin k → G × G) :
      (∑ p : G × G, hit f (e (p,w))) = (Fintype.card G : ℝ) := by
    rw [Fintype.sum_prod_type]
    simp [a]
  unfold uniform
  rw [← e.sum_comp (hit f), Fintype.sum_prod_type, sum_comm]
  simp only [b,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_prod,
    Fintype.card_fin,Nat.cast_pow,Nat.cast_mul,pow_succ]
  have hp : (Fintype.card G : ℝ) ≠ 0 := by positivity
  field_simp

theorem one_cue {k : ℕ} [DecidableEq G] {a y : ℕ → G} (h : Normal (pair a y))
    (f : (Fin k → G × G) → G → G) :
    Tendsto (mean (fun t => hit f (block (pair a y) (k+1) t))) atTop
      (𝓝 (1 / (Fintype.card G : ℝ))) := by
  rw [← hit_mean f]
  exact h _ _

theorem two_normal_views {k : ℕ} [DecidableEq G] {a b : ℕ → G} (h : Normal (pair a b))
    (u v : (Fin k → G × G) → G → G) :
    Tendsto (mean (fun t => hit u (block (pair a (a+b)) (k+1) t))) atTop
      (𝓝 (1 / (Fintype.card G : ℝ))) ∧
    Tendsto (mean (fun t => hit v (block (pair b (a+b)) (k+1) t))) atTop
      (𝓝 (1 / (Fintype.card G : ℝ))) := by
  exact ⟨one_cue (a:=a) (y:=a+b) (all_pairs h).1 u,one_cue (a:=b) (y:=a+b) (all_pairs h).2 v⟩

end Chord

#print axioms normal_iff
#print axioms identifies
#print axioms all_pairs
#print axioms two_normal_views
#print axioms triple
end
end Holonics.NormalPhases
