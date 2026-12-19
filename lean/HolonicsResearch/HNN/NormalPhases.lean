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

section Refinement
variable {L : Type*} [DecidableEq L]

/-- All counts use exactly n overlapping starts. At a cut after the
first letter, the right marginal must start one tick later. -/
def occurrences (s : ℕ → L) {k : ℕ} (w : Fin k → L) (n : ℕ) : ℕ :=
  ∑ t ∈ range n, if block s k t = w then 1 else 0

def frequency (s : ℕ → L) {k : ℕ} (w : Fin k → L) (n : ℕ) : ℝ :=
  (occurrences s w n : ℝ) / n

def shifted (s : ℕ → L) (n : ℕ) := s (n+1)

def extend (a : L) {k : ℕ} (w : Fin k → L) : Fin (k+1) → L := Fin.cons a w

def defect (s : ℕ → L) (a : L) {k : ℕ} (w : Fin k → L) (n : ℕ) : ℤ :=
  (n : ℤ) * occurrences s (extend a w) n -
    (occurrences s (fun _ : Fin 1 => a) n : ℤ) * occurrences (shifted s) w n

variable (s : ℕ → L) {k : ℕ} (w : Fin k → L)

omit [DecidableEq L] in
theorem at_cut (a : L) (t : ℕ) :
    block s (k+1) t = extend a w ↔ s t = a ∧ block (shifted s) k t = w := by
  constructor
  · intro h
    refine ⟨by simpa [block,extend] using congrFun h 0, ?_⟩
    funext i
    simpa [block,shifted,extend,add_assoc] using congrFun h i.succ
  · rintro ⟨ha,hw⟩
    funext i
    cases i using Fin.cases with
    | zero => simpa [block,extend] using ha
    | succ i => simpa [block,shifted,extend,add_assoc] using congrFun hw i

theorem face (a : L) (n : ℕ) :
    (defect s a w n : ℝ) / (n : ℝ)^2 =
      frequency s (extend a w) n -
        frequency s (fun _ : Fin 1 => a) n * frequency (shifted s) w n := by
  by_cases hn : n = 0
  · simp [hn,frequency]
  simp only [defect,frequency,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
  have hp : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  field_simp

/-- One exposed endpoint leaves and another enters. Their difference
is bounded by one, regardless of the length of the tested word. -/
theorem shift_limit {x : ℝ} (h : Tendsto (frequency s w) atTop (𝓝 x)) :
    Tendsto (frequency (shifted s) w) atTop (𝓝 x) := by
  let hit (t : ℕ) : ℝ := if block s k t = w then 1 else 0
  have e (n : ℕ) :
      frequency (shifted s) w n = frequency s w n + (hit n - hit 0)/n := by
    have hs (t : ℕ) : block (shifted s) k t = block s k (t+1) := by
      funext i
      simp only [block,shifted]
      congr 1
      omega
    have eq : (∑ t ∈ range n, hit (t+1)) + hit 0 = (∑ t ∈ range n, hit t) + hit n := by
      rw [← sum_range_succ', sum_range_succ]
    have align : (∑ t ∈ range n, hit (t+1)) = (∑ t ∈ range n, hit t) + (hit n - hit 0) := by
      linarith
    unfold frequency
    rw [← add_div]
    simp only [occurrences,hs,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    exact congrArg (fun a : ℝ => a / n) align
  have small : Tendsto (fun n : ℕ => (hit n - hit 0)/n) atTop (𝓝 0) := by
    have limits (t : ℕ) : 0 ≤ hit t ∧ hit t ≤ 1 := by unfold hit; split <;> norm_num
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      (tendsto_const_div_atTop_nhds_zero_nat (-1 : ℝ))
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
      (fun n => div_le_div_of_nonneg_right (by linarith [limits n, limits 0]) (by positivity))
      (fun n => div_le_div_of_nonneg_right (by linarith [limits n, limits 0]) (by positivity))
  simpa only [← e, add_zero] using h.add small

variable [Fintype L]

theorem by_frequency : Normal s ↔ ∀ n (u : Fin n → L),
    Tendsto (frequency s u) atTop (𝓝 (1 / (Fintype.card L : ℝ)^n)) := by
  rw [normal_iff]
  have e (n : ℕ) (u : Fin n → L) :
      frequency s u = mean (fun t => if block s n t = u then 1 else 0) := by
    funext i
    simp [frequency,occurrences,mean]
  simp_rw [e]

/-- Normality in the chosen radix is equivalent to a flat letter
distribution and vanishing relative current at every finer cut.
There is no sufficiency claim for a finite list of block lengths. -/
theorem normal_iff_defect : Normal s ↔
    (∀ a : L, Tendsto (frequency s (fun _ : Fin 1 => a)) atTop
      (𝓝 (1 / (Fintype.card L : ℝ)))) ∧
    (∀ (n : ℕ) (u : Fin n → L) (a : L),
      Tendsto (fun N : ℕ => (defect s a u N : ℝ) / (N : ℝ)^2) atTop (𝓝 0)) := by
  let r := (Fintype.card L : ℝ)
  have powers (n : ℕ) : 1/r * (1/r^n) = 1/r^(n+1) := by rw [pow_succ',div_mul_div_comm,one_mul]
  rw [by_frequency]
  constructor
  · intro h
    have first (a : L) : Tendsto (frequency s (fun _ : Fin 1 => a)) atTop (𝓝 (1/r)) := by
      simpa [r] using h 1 (fun _ => a)
    refine ⟨first, ?_⟩
    intro n u a
    have hm := (first a).mul (shift_limit s u (h n u))
    have hall := (h (n+1) (extend a u)).sub hm
    simp_rw [face]
    simpa only [r, powers n, sub_self] using hall
  · rintro ⟨first,h⟩ n
    induction n with
    | zero =>
      intro u
      have e : frequency s u =ᶠ[atTop] (fun _ => (1 : ℝ)) := by
        filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
        have he (t) : block s 0 t = u := Subsingleton.elim _ _
        simp [frequency,occurrences,he,hN.ne']
      simpa using (tendsto_const_nhds.congr' e.symm : Tendsto (frequency s u) atTop (𝓝 1))
    | succ n ih =>
      intro u
      let a := u 0
      let v (i : Fin n) := u i.succ
      have he : u = extend a v := by
        funext i
        cases i using Fin.cases <;> simp [extend,a,v]
      have hd := h n v a
      simp_rw [face] at hd
      have ht := hd.add ((first a).mul (shift_limit s v (ih v)))
      rw [he, ← powers n]
      simpa only [r, sub_add_cancel, zero_add] using ht

#print axioms normal_iff_defect
end Refinement

#print axioms normal_iff
#print axioms identifies
#print axioms all_pairs
#print axioms two_normal_views
#print axioms triple
end
end Holonics.NormalPhases
