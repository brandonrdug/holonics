import HolonicsResearch.HNN.JointEvidence
import Mathlib.Algebra.Order.Chebyshev

/-!
# A finite observer with feedback on a normal input

Let the state at a cut depend on everything that has arrived so far.
The transition may use the entire next letter. A score on that letter
must be chosen in the old state. If the score averages to zero in every
state, its time average on a normal input tends to zero.

We count every possible state at the left edge of an overlapping word.
Their mean square totals grow at most linearly in the word length. The
price of a putative persistent bias would grow quadratically. This also
gives a finite inequality with the endpoint correction displayed.
-/

noncomputable section
namespace Holonics.CausalMemory
open Holonics.NormalPhases Filter Finset
open scoped Topology

variable {A S : Type*} {k : ℕ}

def trace (step : S → A → S) (f : S → A → ℝ) :
    ∀ k : ℕ, S → (Fin k → A) → ℝ
  | 0, _, _ => 0
  | n+1, s, w => f s (w 0) + trace step f n (step s (w 0)) (Fin.tail w)

theorem cons (step : S → A → S) (f : S → A → ℝ) (s : S) (a : A) (v : Fin k → A) :
    trace step f (k+1) s (Fin.cons a v) = f s a + trace step f k (step s a) v := by
  simp [trace]

variable (step : S → A → S) (f : S → A → ℝ)

theorem path {x : ℕ → A} {q : ℕ → S} (next : ∀ i, q (i+1) = step (q i) (x i)) (k n : ℕ) :
    trace step f k (q n) (block x k n) =
      ∑ j ∈ range k, f (q (n+j)) (x (n+j)) := by
  induction k generalizing n with
  | zero => simp [trace]
  | succ k ih =>
    have rest : Fin.tail (block x (k+1) n) = block x k (n+1) := by
      funext i
      simp only [block,Fin.tail,Fin.val_succ]
      congr 1
      omega
    rw [trace,rest,show block x (k+1) n 0 = x n by simp [block],← next,ih,sum_range_succ']
    simp [add_comm,add_left_comm]

section Moment
variable [Fintype A] [Nonempty A]

omit [Nonempty A] in
theorem average_cons (g : (Fin (k+1) → A) → ℝ) :
    uniform g = uniform (fun a => uniform (fun v : Fin k → A => g (Fin.cons a v))) := by
  let E := Fin.consEquiv (n:=k) (fun _ => A)
  unfold uniform
  rw [Fintype.card_congr E.symm,← E.sum_comp g,Fintype.sum_prod_type,Fintype.card_prod]
  simp only [← sum_div,div_div,Nat.cast_mul]
  rw [mul_comm]
  rfl

omit [Nonempty A] in
theorem linear (x y : ℝ) (g : A → ℝ) :
    uniform (fun a => x * g a + y * (g a)^2) =
      x * uniform g + y * uniform (fun a => (g a)^2) := by
  simp only [uniform,sum_add_distrib,← mul_sum,add_div,mul_div_assoc]

theorem translation (x : ℝ) (g : A → ℝ) :
    uniform (fun a => x + g a) = x + uniform g := by
  simp [uniform,sum_add_distrib,add_div,Fintype.card_ne_zero]

theorem moment (zero : ∀ s, uniform (f s) = 0) {M : ℝ}
    (size : ∀ s, uniform (fun a => f s a ^ 2) ≤ M) (k : ℕ) (s : S) :
    uniform (trace step f k s) = 0 ∧
      uniform (fun w => trace step f k s w ^ 2) ≤ (k:ℝ)*M := by
  induction k generalizing s with
  | zero => simp [trace,uniform]
  | succ k ih =>
    have a (x : A) :
        uniform (fun v : Fin k → A => trace step f (k+1) s (Fin.cons x v)) = f s x := by
      simp only [cons,translation,(ih _).1,add_zero]
    have b (x : A) :
        uniform (fun v : Fin k → A => trace step f (k+1) s (Fin.cons x v) ^ 2) ≤
          (k:ℝ)*M + f s x ^ 2 := by
      let g := trace step f k (step s x)
      have expand (v : Fin k → A) :
          trace step f (k+1) s (Fin.cons x v) ^ 2 =
          f s x ^ 2 + ((2*f s x)*g v + 1 * (g v)^2) := by rw [cons]; unfold g; ring
      simp_rw [expand]
      rw [translation,linear]
      unfold g
      rw [(ih _).1,mul_zero,zero_add,one_mul,add_comm]
      exact add_le_add_left (ih _).2 _
    constructor
    · rw [average_cons]
      simp only [a,zero]
    · rw [average_cons]
      have bound :
          uniform (fun x => uniform (fun v : Fin k → A =>
            trace step f (k+1) s (Fin.cons x v) ^ 2)) ≤
          uniform (fun x => (k:ℝ)*M + f s x ^ 2) :=
        div_le_div_of_nonneg_right (sum_le_sum fun x _ => b x) (by positivity)
      refine bound.trans ?_
      rw [translation,Nat.cast_succ,add_mul,one_mul]
      exact add_le_add_right (size s) _

variable [Fintype S]

def energy (k : ℕ) (w : Fin k → A) := ∑ s : S, trace step f k s w ^ 2

theorem budget (zero : ∀ s, uniform (f s) = 0) {M : ℝ}
    (size : ∀ s, uniform (fun a => f s a ^ 2) ≤ M) (k : ℕ) :
    uniform (energy step f k) ≤ Fintype.card S * ((k:ℝ)*M) := by
  have eq : uniform (energy step f k) =
      ∑ s : S, uniform (fun w => trace step f k s w ^ 2) := by
    unfold uniform energy
    rw [sum_comm,← sum_div]
  rw [eq]
  simpa using sum_le_sum (s:=univ) (fun s _ => (moment step f zero size k s).2)

end Moment

def gathered (u : ℕ → ℝ) (k t : ℕ) := ∑ j ∈ range k, u (t+j)

def boundary (u : ℕ → ℝ) (k n : ℕ) := mean (gathered u k) n - k * mean u n

theorem edge (u : ℕ → ℝ) (k n : ℕ) :
    boundary u (k+1) n = boundary u k n + (gathered u k n - gathered u k 0) / n := by
  have both : (∑ t ∈ range n, u (t+k)) + gathered u k 0 =
      (∑ t ∈ range n, u t) + gathered u k n := by
    simp only [gathered,zero_add]
    rw [← sum_range_add,add_comm]
    simp_rw [add_comm _ k]
    rw [← sum_range_add,add_comm]
  have aligned : ∑ t ∈ range n, u (t+k) =
      (∑ t ∈ range n, u t) + (gathered u k n - gathered u k 0) := by linarith
  have step' (t) : gathered u (k+1) t = gathered u k t + u (t+k) := sum_range_succ _ _
  simp only [boundary,mean,step',sum_add_distrib,aligned,Nat.cast_succ]
  ring

theorem edge_limit {u : ℕ → ℝ} {B : ℝ} (hu : ∀ n, |u n| ≤ B) (k : ℕ) :
    Tendsto (boundary u k) atTop (𝓝 0) := by
  have bounded (n l : ℕ) : |gathered u l n| ≤ l * B := by
    have le := (abs_sum_le_sum_abs (fun j => u (n+j)) (range l)).trans
      (sum_le_sum (s:=range l) (fun j _ => hu (n+j)))
    simpa [gathered] using le
  induction k with
  | zero =>
    have e : boundary u 0 = fun _ => 0 := by funext n; simp [boundary,gathered,mean]
    rw [e]
    exact tendsto_const_nhds
  | succ k ih =>
    have v (n) := abs_le.mp (bounded n k)
    have small : Tendsto (fun n : ℕ => (gathered u k n - gathered u k 0) / n) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le
        (tendsto_const_div_atTop_nhds_zero_nat (-2*k*B))
        (tendsto_const_div_atTop_nhds_zero_nat (2*k*B))
        (fun n => div_le_div_of_nonneg_right (by linarith [v n,v 0]) (by positivity))
        (fun n => div_le_div_of_nonneg_right (by linarith [v n,v 0]) (by positivity))
    simpa only [← edge,add_zero] using ih.add small

theorem mean_square (u : ℕ → ℝ) (n : ℕ) :
    mean u n ^ 2 ≤ mean (fun i => u i ^ 2) n := by
  by_cases hn : n = 0
  · simp [mean,hn]
  have sq := sq_sum_le_card_mul_sum_sq (s:=range n) (f:=u)
  rw [card_range] at sq
  have hp : (0:ℝ) < n := by positivity
  unfold mean
  rw [div_pow,div_le_div_iff₀ (by positivity) hp]
  nlinarith [mul_le_mul_of_nonneg_left sq hp.le]

section Observer
variable [Fintype S] {x : ℕ → A} {q : ℕ → S}

/-- Test a concrete run on its own overlapping blocks. No distribution
or independence is assumed, even at the boundary of two windows. -/
theorem finite (next : ∀ i, q (i+1) = step (q i) (x i)) (k n : ℕ) :
    let u (i : ℕ) := f (q i) (x i)
    ((k:ℝ) * mean u n + boundary u k n)^2 ≤
      mean (fun t => energy step f k (block x k t)) n := by
  intro u
  rw [boundary,add_sub_cancel]
  refine (mean_square _ n).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  refine sum_le_sum fun i _ => ?_
  have p : gathered u k i = trace step f k (q i) (block x k i) :=
    (path step f next k i).symm
  rw [p]
  exact single_le_sum (f:=fun s => (trace step f k s (block x k i))^2)
    (fun _ _ => sq_nonneg _) (mem_univ (q i))

variable [Fintype A] [Nonempty A]

theorem vanishing (normal : Normal x) (next : ∀ i, q (i+1) = step (q i) (x i))
    (zero : ∀ s, uniform (f s) = 0) :
    Tendsto (mean (fun i => f (q i) (x i))) atTop (𝓝 0) := by
  let u (i : ℕ) := f (q i) (x i)
  let B := ∑ s, ∑ a, |f s a|
  have ht (s a) : |f s a| ≤ B := by
    have h := single_le_sum (f:=fun i => |f s i|) (fun _ _ => abs_nonneg _) (mem_univ a)
    exact h.trans (single_le_sum (f:=fun j => ∑ i, |f j i|)
      (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ s))
  have size (s : S) : uniform (fun a => f s a ^ 2) ≤ B^2 := by
    have bound (a : A) : f s a ^ 2 ≤ B^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (ht s a) _
    unfold uniform
    rw [div_le_iff₀ (by positivity),mul_comm]
    simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s:=univ) fun a _ => bound a
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨k,large⟩ := exists_nat_gt (4 * Fintype.card S * B^2 / ε^2)
  have hk : (0:ℝ) < k := lt_of_le_of_lt (by positivity) large
  have δ : 0 < k*ε/2 := by positivity
  have small : uniform (energy step f k) < (k*ε/2)^2 := by
    refine (budget step f zero size k).trans_lt ?_
    rw [div_lt_iff₀ (by positivity)] at large
    nlinarith [mul_lt_mul_of_pos_left large hk]
  have d := edge_limit (u:=u) (fun i => ht (q i) (x i)) k
  filter_upwards [(normal k (energy step f k)).eventually (gt_mem_nhds small),
    Metric.tendsto_nhds.mp d _ δ] with n hn hδ
  have reduced : ((k:ℝ) * mean u n + boundary u k n)^2 < (k*ε/2)^2 :=
    (finite step f next k n).trans_lt hn
  have c := abs_lt_of_sq_lt_sq' reduced δ.le
  rw [Real.dist_eq,sub_zero] at hδ
  change dist (mean u n) 0 < ε
  rw [Real.dist_eq,sub_zero,abs_lt]
  constructor
  · apply lt_of_mul_lt_mul_left _ hk.le
    linarith [abs_lt.mp hδ]
  · apply lt_of_mul_lt_mul_left _ hk.le
    linarith [abs_lt.mp hδ]

/-- A bound priced in occupied time. An action may take a different
number of ticks depending on both the state and the arriving letter. -/
theorem over_time (normal : Normal x) (next : ∀ i, q (i+1) = step (q i) (x i))
    (ticks : S → A → ℝ) (one : ∀ s a, 1 ≤ ticks s a)
    (rate : ℝ) (allowed : ∀ s, uniform (fun a => f s a - rate * ticks s a) ≤ 0)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, (∑ i ∈ range n, f (q i) (x i)) /
      (∑ i ∈ range n, ticks (q i) (x i)) < rate + ε := by
  let g (s : S) (a : A) := f s a - rate * ticks s a
  let d (s : S) (a : A) := -uniform (g s) + g s a
  have zero (s) : uniform (d s) = 0 := by simp only [d,translation,neg_add_cancel]
  have lim := vanishing step d normal next zero
  filter_upwards [lim.eventually (gt_mem_nhds he),eventually_gt_atTop (0 : ℕ)] with n hn hp
  have pos : (0 : ℝ) < n := by positivity
  have lo : (n:ℝ) ≤ ∑ i ∈ range n, ticks (q i) (x i) := by
    simpa using sum_le_sum (s:=range n) fun i _ => one (q i) (x i)
  have h : (∑ i ∈ range n, g (q i) (x i)) < ε * ∑ i ∈ range n, ticks (q i) (x i) := by
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left lo he.le)
    refine lt_of_le_of_lt (sum_le_sum fun i _ => ?_) ((div_lt_iff₀ pos).mp hn)
    exact le_add_of_nonneg_left (neg_nonneg.mpr (allowed (q i)))
  rw [div_lt_iff₀ (pos.trans_le lo),add_mul]
  simp only [g,sum_sub_distrib,← mul_sum] at h
  linarith

end Observer

section Reverse
universe u
variable {I : Type u} [Fintype I] [Nonempty I]

omit [Nonempty I] in
theorem delayed {x : ℕ → I} (normal : Normal x) (r : ℕ) :
    Normal (fun t => x (t+r)) := by
  classical
  induction r with
  | zero => simpa
  | succ r ih =>
    have e : (fun t => x (t+(r+1))) = shifted (fun t => x (t+r)) := by
      funext t
      unfold shifted
      congr 1
      omega
    rw [e,by_frequency]
    exact fun k w => shift_limit _ w ((by_frequency _).mp ih k w)

omit [Nonempty I] in
theorem average_last (g : (Fin (k+1) → I) → ℝ) :
    uniform g = uniform (fun v : Fin k → I => uniform (fun a => g (Fin.snoc v a))) := by
  let E := Fin.snocEquiv (n:=k) (fun _ => I)
  unfold uniform
  rw [Fintype.card_congr E.symm,← E.sum_comp g,Fintype.sum_prod_type,sum_comm,Fintype.card_prod]
  simp only [← sum_div,div_div,Nat.cast_mul]
  rfl

/-- The converse only needs observers that remember one finite block.
A delay lets them start with the entire first block in their state. -/
theorem characterization (x : ℕ → I) : Normal x ↔
    ∀ (r : ℕ) (Q : Type u) [Fintype Q] (move : Q → I → Q) (s : ℕ → Q) (g : Q → I → ℝ),
      (∀ i, s (i+1) = move (s i) (x (i+r))) → (∀ q, uniform (g q) = 0) →
      Tendsto (mean (fun i => g (s i) (x (i+r)))) atTop (𝓝 0) := by
  constructor
  · exact fun normal r _ _ move s g hp hz => vanishing move g (delayed normal r) (q:=s) hp hz
  intro tests k g
  induction k with
  | zero =>
    let v : Fin 0 → I := Fin.elim0
    have same (w : Fin 0 → I) : g w = g v := congrArg g (Subsingleton.elim _ _)
    have eq : uniform g = g v := by
      unfold uniform
      rw [sum_congr rfl (fun w _ => same w)]
      simp
    rw [eq]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    simp [mean,same,hn.ne']
  | succ k ih =>
    let move (w : Fin k → I) (a : I) := Fin.tail (Fin.snoc w a : Fin (k+1) → I)
    let expected (w : Fin k → I) := uniform (fun a => g (Fin.snoc w a))
    let score (w : Fin k → I) (a : I) := -expected w + g (Fin.snoc w a)
    let s (t : ℕ) := block x k t
    have word (i : ℕ) : (Fin.snoc (s i) (x (i+k)) : Fin (k+1) → I) = block x (k+1) i :=
      Fin.snoc_init_self (block x (k+1) i)
    have hp (i : ℕ) : s (i+1) = move (s i) (x (i+k)) := by
      unfold move
      rw [word]
      funext j
      simp only [s,block,Fin.tail,Fin.val_succ]
      congr 1
      omega
    have hz (w : Fin k → I) : uniform (score w) = 0 := by
      simp only [score,translation,expected,neg_add_cancel]
    have H := (tests k _ move s score hp hz).add (ih expected)
    rw [zero_add,← show uniform g = uniform expected from average_last g] at H
    have aligned (n : ℕ) : mean (fun i => score (s i) (x (i+k))) n +
        mean (fun i => expected (block x k i)) n = mean (fun i => g (block x (k+1) i)) n := by
      have cancel (p q : ℝ) : -p+q+p = q := by ring
      simp only [mean,← add_div,← sum_add_distrib,score,word,s,cancel]
    simpa only [aligned] using H

end Reverse

open Holonics.JointEvidence
variable {G : Type*} [AddGroup G] [Fintype G] [Fintype S]

/-- Both scoring functions and the temperature may be updated at
each step by a finite observer of both voices. Their current inputs
remain separate. No positive saving per letter persists. -/
theorem adaptive {a b : ℕ → G} (normal : Normal (pair a b))
    (update : S → G × G → S) (q : ℕ → S)
    (next : ∀ i, q (i+1) = update (q i) (a i,b i))
    (u v : S → G → G → ℝ) (t : S → ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, mean (fun i => saving (base (a i,b i))
      (apart (u (q i)) (v (q i)) (a i,b i)) (a i + b i) (t (q i))) n < ε := by
  let F (s : S) (z : G × G) := apart (u s) (v s) z
  let d (s : S) (z : G × G) := t s * (F s z (answer z) - average (base z) (F s z))
  have zero (s : S) : uniform (d s) = 0 := by
    have h := cancellation (u s) (v s)
    simp only [signal,one_mul] at h
    simp only [uniform,d,F,← mul_sum,h,mul_zero,zero_div]
  have limit := vanishing update d normal (q:=q) next zero
  filter_upwards [limit.eventually (gt_mem_nhds he)] with n hn
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) (by positivity)) hn
  exact tangent _ _ _ (fun _ => by unfold base; positivity) (JointEvidence.total _)

#print axioms budget
#print axioms finite
#print axioms vanishing
#print axioms over_time
#print axioms characterization
#print axioms adaptive
end Holonics.CausalMemory
