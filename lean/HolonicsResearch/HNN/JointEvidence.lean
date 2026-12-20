import HolonicsResearch.HNN.NormalPhases
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# When can a potential improve a prediction?

Fix the situations, their observed answers and a baseline distribution
on live exits. A score is offered before seeing the answer. Tilt by its
exponential and renormalize within each situation. The total saving in
logarithmic price has a positive value at some positive strength exactly
when the score correlates positively with the baseline residual.

The final example uses the pairwise normal voices of NormalPhases.
Even if each voice is allowed an arbitrary potential for each possible
answer, adding the two separate potentials cannot beat the uniform price
on the group crossing. A single joint measurement can.
-/

noncomputable section
namespace Holonics.JointEvidence

open Finset Real Filter
open scoped Topology
variable {A S : Type*} [Fintype A] [Fintype S]

def average (p f : A → ℝ) := ∑ a, p a * f a
def partition (p f : A → ℝ) (t : ℝ) := ∑ a, p a * exp (t * f a)
def saving (p f : A → ℝ) (a : A) (t : ℝ) := t*f a - log (partition p f t)

def signal (w : S → ℝ) (p f : S → A → ℝ) (y : S → A) :=
  ∑ s, w s * (f s (y s) - average (p s) (f s))

def gain (w : S → ℝ) (p f : S → A → ℝ) (y : S → A) (t : ℝ) :=
  ∑ s, w s * saving (p s) (f s) (y s) t

section Local
variable {p : A → ℝ} (f : A → ℝ) (a : A) (t : ℝ)

theorem partition_pos (hp : ∀ x, 0 ≤ p x) (one : ∑ x, p x = 1) :
    0 < partition p f t := by
  have pos : ∃ x, 0 < p x := by
    by_contra! h
    have hz : ∀ x, p x = 0 := fun x => le_antisymm (h x) (hp x)
    simp [hz] at one
  obtain ⟨x,hx⟩ := pos
  exact sum_pos' (fun i _ => mul_nonneg (hp i) (exp_pos _).le)
    ⟨x,mem_univ _,mul_pos hx (exp_pos _)⟩

theorem price (hp : ∀ x, 0 ≤ p x) (one : ∑ x, p x = 1) (ha : 0 < p a) :
    log (p a * exp (t * f a) / partition p f t) - log (p a) = saving p f a t := by
  rw [log_div (mul_pos ha (exp_pos _)).ne' (partition_pos f t hp one).ne',
    log_mul ha.ne' (exp_pos _).ne', log_exp, saving]
  ring

/-- The tangent bound is global and valid for either sign of t. -/
theorem tangent (hp : ∀ x, 0 ≤ p x) (one : ∑ x, p x = 1) :
    saving p f a t ≤ t * (f a - average p f) := by
  let z := partition p f t
  have hz : 0 < z := partition_pos f t hp one
  have step : (∑ i, p i * (t*f i - log z + 1)) ≤ ∑ i, p i * exp (t*f i - log z) :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (add_one_le_exp _) (hp i)
  have lower : (∑ i, p i * (t*f i - log z + 1)) = t * average p f - log z + 1 := by
    simp_rw [mul_add,mul_sub,mul_one,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      ← sum_mul,one,one_mul]
    unfold average
    rw [mul_sum]
    exact congrArg (fun x => x - log z + 1) (sum_congr rfl (fun i _ => by ring))
  have upper : (∑ i, p i * exp (t*f i - log z)) = 1 := by
    simp_rw [exp_sub,exp_log hz,← mul_div_assoc,← sum_div]
    exact div_self hz.ne'
  rw [lower,upper] at step
  change t*f a - log z ≤ _
  linarith

theorem origin (one : ∑ x, p x = 1) : partition p f 0 = 1 := by
  simp [partition,one]

theorem speed (one : ∑ x, p x = 1) :
    HasDerivAt (saving p f a) (f a - average p f) 0 := by
  have part : HasDerivAt (partition p f) (average p f) 0 := by
    unfold partition average
    apply HasDerivAt.fun_sum
    intro i _
    simpa using ((((hasDerivAt_id' (0 : ℝ)).mul_const (f i)).exp).const_mul (p i))
  have delta := ((hasDerivAt_id' (0 : ℝ)).mul_const (f a)).sub
    (part.log (by rw [origin f one]; norm_num))
  simp only [origin f one, div_one, one_mul] at delta
  exact delta

end Local

section Global
variable {w : S → ℝ} {p : S → A → ℝ} (f : S → A → ℝ) (y : S → A)

theorem bound (hw : ∀ s, 0 ≤ w s) (hp : ∀ s x, 0 ≤ p s x)
    (one : ∀ s, ∑ x, p s x = 1) (t : ℝ) :
    gain w p f y t ≤ t * signal w p f y := by
  unfold gain signal
  rw [mul_sum]
  apply sum_le_sum
  intro s _
  rw [mul_left_comm t]
  exact mul_le_mul_of_nonneg_left (tangent _ _ _ (hp s) (one s)) (hw s)

theorem derivative (w : S → ℝ) (one : ∀ s, ∑ x, p s x = 1) :
    HasDerivAt (gain w p f y) (signal w p f y) 0 := by
  unfold gain signal
  apply HasDerivAt.fun_sum
  intro s _
  exact (speed _ _ (one s)).const_mul _

theorem improves (hw : ∀ s, 0 ≤ w s) (hp : ∀ s x, 0 ≤ p s x)
    (one : ∀ s, ∑ x, p s x = 1) :
    (∃ t : ℝ, 0 < t ∧ 0 < gain w p f y t) ↔ 0 < signal w p f y := by
  constructor
  · rintro ⟨t,ht,hg⟩
    exact pos_of_mul_pos_right (hg.trans_le (bound f y hw hp one t)) ht.le
  · intro hs
    have hz : gain w p f y 0 = 0 := by
      simp [gain,saving,origin _ (one _)]
    have h := (derivative f y w one).tendsto_slope_zero_right
    have pos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ 0 < gain w p f y t := by
      filter_upwards [self_mem_nhdsWithin, h.eventually (lt_mem_nhds hs)] with t ht he
      change 0 < t at ht
      simp only [zero_add,hz,sub_zero,smul_eq_mul] at he
      exact ⟨ht,pos_of_mul_pos_right he (inv_pos.mpr ht).le⟩
    exact pos.exists

end Global

section Counts
/-! For a nonnegative score replace exp(t f) with 1 + t f.
The next estimate supplies an explicit affordable t using only
ratios of sums and products of the original observations. -/

theorem log_lower {x : ℝ} (hx : 0 ≤ x) : x - x^2 ≤ log (1+x) := by
  have ht : 0 < 1+x := by positivity
  have u := log_le_sub_one_of_pos (inv_pos.mpr ht)
  rw [log_inv] at u
  have b : x - x^2 ≤ 1 - (1+x)⁻¹ := by
    rw [le_sub_comm, inv_le_iff_one_le_mul₀ ht]
    nlinarith [pow_nonneg hx 3]
  linarith

def tilt (p f : A → ℝ) (t : ℝ) (a : A) :=
  p a * (1+t*f a) / (1+t*average p f)

def credit (w : S → ℝ) (p f : S → A → ℝ) (y : S → A) (t : ℝ) :=
  ∑ s, w s * (log (1+t*f s (y s)) - log (1+t*average (p s) (f s)))

def exposure (w : S → ℝ) (f : S → A → ℝ) (y : S → A) :=
  ∑ s, w s * (f s (y s))^2

theorem mass {p f : A → ℝ} (one : ∑ a, p a = 1) (hp : ∀ a, 0 ≤ p a)
    (hf : ∀ a, 0 ≤ f a) {t : ℝ} (ht : 0 ≤ t) : ∑ a, tilt p f t a = 1 := by
  have h : 0 ≤ average p f := sum_nonneg fun a _ => mul_nonneg (hp a) (hf a)
  unfold tilt
  rw [← sum_div]
  have eq : (∑ a, p a * (1 + t*f a)) = 1 + t*average p f := by
    simp_rw [mul_add,mul_one,sum_add_distrib,one]
    unfold average
    rw [mul_sum]
    exact congrArg (1 + ·) (sum_congr rfl fun i _ => by ring)
  rw [eq,div_self]
  positivity

theorem exact_price {p f : A → ℝ} (hp : ∀ a, 0 ≤ p a)
    (hf : ∀ a, 0 ≤ f a) {t : ℝ} (ht : 0 ≤ t) (a : A) (ha : 0 < p a) :
    log (tilt p f t a) - log (p a) = log (1+t*f a) - log (1+t*average p f) := by
  have h : 0 ≤ average p f := sum_nonneg fun i _ => mul_nonneg (hp i) (hf i)
  have h₁ : 0 < 1+t*f a := by have := hf a; positivity
  have h₂ : 0 < 1+t*average p f := by positivity
  rw [tilt, log_div (mul_pos ha h₁).ne' h₂.ne',log_mul ha.ne' h₁.ne']
  ring

theorem floor {w : S → ℝ} {p f : S → A → ℝ} (y : S → A)
    (hw : ∀ s, 0 ≤ w s) (hp : ∀ s a, 0 ≤ p s a) (hf : ∀ s a, 0 ≤ f s a)
    {t : ℝ} (ht : 0 ≤ t) :
    t*signal w p f y - t^2*exposure w f y ≤ credit w p f y t := by
  unfold signal exposure credit
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  apply sum_le_sum
  intro s _
  have h₀ : 0 ≤ average (p s) (f s) := sum_nonneg fun i _ => mul_nonneg (hp s i) (hf s i)
  have h₁ := log_lower (mul_nonneg ht (hf s (y s)))
  have h₂ := log_le_sub_one_of_pos (show 0 < 1+t*average (p s) (f s) from by positivity)
  have step := mul_le_mul_of_nonneg_left (sub_le_sub h₁ h₂) (hw s)
  exact le_trans (by ring_nf; exact le_rfl) step

/-- A positive correlation buys a specific positive saving on
the measured cases. Future cases need a separate reading. -/
theorem affordable {w : S → ℝ} {p f : S → A → ℝ} (y : S → A)
    (hw : ∀ s, 0 ≤ w s) (hp : ∀ s a, 0 ≤ p s a) (hf : ∀ s a, 0 ≤ f s a)
    (hs : 0 < signal w p f y) :
    let r := signal w p f y
    let h := exposure w f y
    0 < h ∧ r^2 / (4*h) ≤ credit w p f y (r / (2*h)) := by
  have h : 0 < exposure w f y := by
    by_contra! hn
    have empty := (sum_eq_zero_iff_of_nonneg
      (s:=univ) (f:=fun s => w s * f s (y s)^2)
      (fun s _ => mul_nonneg (hw s) (sq_nonneg _))).mp
        (le_antisymm hn (sum_nonneg fun s _ => mul_nonneg (hw s) (sq_nonneg _)))
    refine hs.not_ge (sum_nonpos fun s hmem => ?_)
    have hav : 0 ≤ average (p s) (f s) := sum_nonneg fun i _ => mul_nonneg (hp s i) (hf s i)
    rcases mul_eq_zero.mp (empty s hmem) with e|e
    · simp [e]
    rw [sq_eq_zero_iff.mp e]
    exact mul_nonpos_of_nonneg_of_nonpos (hw s) (sub_nonpos.mpr hav)
  dsimp
  refine ⟨h, le_trans ?_ (floor y hw hp hf
    (div_pos hs (mul_pos (by norm_num : (0:ℝ)<2) h)).le)⟩
  apply le_of_eq
  field_simp
  ring

end Counts

section Quota

/-- One interval for a live exit in addition to its carried quotient.
The carried residue is denominated in parts of that quotient.
The two sides differ by less than one whole interval. -/
theorem carry (spare a r d : ℕ) (hr : r < d) :
    spare*a < (1 + (r+spare*a)/d)*d ∧
    (1 + (r+spare*a)/d)*d < spare*a + d+d := by
  have h := Nat.mod_add_div (r+spare*a) d
  have b := Nat.mod_lt (r+spare*a) (show 0 < d by omega)
  rw [mul_comm _ d, mul_add, mul_one]
  omega

theorem price_of_room {wave live q issued : ℝ} (hs : live < wave) (hk : 0 ≤ live)
    (hq : 0 < q) (room : (wave-live) * q ≤ issued) :
    log q - live/(wave-live) ≤ log (issued/wave) := by
  have spare := sub_pos.mpr hs
  have hw := lt_of_le_of_lt hk hs
  have hi := lt_of_lt_of_le (mul_pos spare hq) room
  have paid := log_le_log (mul_pos spare hq) room
  rw [log_mul spare.ne' hq.ne'] at paid
  have loss := log_le_sub_one_of_pos (div_pos hw spare)
  rw [log_div hw.ne' spare.ne',
      show wave/(wave-live) - 1 = live/(wave-live) by field_simp; ring] at loss
  rw [log_div hi.ne' hw.ne']
  linarith

/-- A sufficient test on the original counts. The allowance only
depends on the free room of each observation. No logarithm occurs
in the test. The allocation may carry an arbitrary incoming phase. -/
theorem survives {w wave live issued : S → ℝ} {p f : S → A → ℝ} (y : S → A)
    (hw : ∀ s, 0 ≤ w s) (hp : ∀ s a, 0 ≤ p s a) (hf : ∀ s a, 0 ≤ f s a)
    (seen : ∀ s, 0 < p s (y s))
    (space : ∀ s, live s < wave s) (hk : ∀ s, 0 ≤ live s)
    (hs : 0 < signal w p f y)
    (room : ∀ s, (wave s-live s) *
      tilt (p s) (f s) (signal w p f y / (2*exposure w f y)) (y s) ≤ issued s)
    (pays : (∑ s, w s * (live s / (wave s-live s))) <
      signal w p f y ^ 2 / (4*exposure w f y)) :
    0 < ∑ s, w s * (log (issued s / wave s) - log (p s (y s))) := by
  let t := signal w p f y / (2*exposure w f y)
  obtain ⟨hh,left⟩ := affordable y hw hp hf hs
  have ht : 0 < t := div_pos hs (mul_pos (by norm_num) hh)
  refine lt_of_lt_of_le (sub_pos.mpr (pays.trans_le left)) ?_
  unfold credit
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro s _
  rw [← mul_sub,← exact_price (hp s) (hf s) ht.le (y s) (seen s)]
  apply mul_le_mul_of_nonneg_left _ (hw s)
  have hq : 0 < tilt (p s) (f s) t (y s) := by
    have := seen s
    have := hf s (y s)
    have : 0 ≤ average (p s) (f s) := sum_nonneg fun a _ => mul_nonneg (hp s a) (hf s a)
    unfold tilt
    positivity
  rw [sub_right_comm]
  exact sub_le_sub (price_of_room (space s) (hk s) hq (room s)) (le_refl _)

end Quota

theorem addition (w : S → ℝ) (p f g : S → A → ℝ) (y : S → A) :
    signal w p (fun s a => f s a + g s a) y = signal w p f y + signal w p g y := by
  unfold signal
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [average,mul_add,sum_add_distrib]
  ring

section Crossing
variable {G : Type*} [Fintype G] [AddGroup G]

def base (_ : G × G) (_ : G) : ℝ := (Fintype.card G : ℝ)⁻¹
def answer (s : G × G) := s.1 + s.2
def apart (u v : G → G → ℝ) (s : G × G) (a : G) := u s.1 a + v s.2 a

theorem total (s : G × G) : ∑ a, base s a = 1 := by
  simp [base,Fintype.card_ne_zero]

/-- A permutation of the complete pair table does not disclose
the second coordinate to a score indexed only by the first. -/
theorem balanced (e : G × G ≃ G × G) (u : G → G → ℝ) :
    signal (fun _ => 1) base (fun s => u (e s).1) (fun s => (e s).2) = 0 := by
  let g (s : G × G) := u s.1 s.2 - average (base s) (u s.1)
  simp only [signal,one_mul]
  change ∑ s, g (e s) = 0
  rw [e.sum_comp, Fintype.sum_prod_type]
  apply sum_eq_zero
  intro i _
  simp only [g, average, base, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  rw [← mul_sum,← mul_assoc,mul_inv_cancel₀,one_mul,sub_self]
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

theorem cancellation (u v : G → G → ℝ) :
    signal (fun _ => 1) base (apart u v) answer = 0 := by
  have l : signal (fun _ => 1) base (fun s => u s.1) answer = 0 :=
    balanced NormalPhases.left u
  have r : signal (fun _ => 1) base (fun s => v s.2) answer = 0 :=
    balanced NormalPhases.right v
  exact (addition (S:=G × G) (fun _ => 1) base
    (fun s => u s.1) (fun s => v s.2) answer).trans (by rw [l,r,add_zero])

/-- Adding arbitrary separate scores, including logarithms of
positive factors, gives no advantage in total logarithmic price. -/
theorem separate (u v : G → G → ℝ) (t : ℝ) :
    gain (fun _ => 1) base (apart u v) answer t ≤ 0 := by
  have h := bound (apart u v) answer (fun _ => zero_le_one)
    (fun _ _ => by unfold base; positivity) total t
  rwa [cancellation,mul_zero] at h

def joint [DecidableEq G] (s : G × G) (a : G) : ℝ :=
  if answer s = a then 1 else 0

theorem together [Nontrivial G] [DecidableEq G] :
    ∃ t : ℝ, 0 < t ∧ 0 < gain (fun _ => 1) base (joint (G:=G)) answer t := by
  apply (improves _ _ (fun _ => zero_le_one)
    (fun _ _ => by unfold base; positivity) total).mpr
  have many : 1 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.one_lt_card
  apply sum_pos
  · intro s _
    simpa [joint,average,base] using sub_pos.mpr (inv_lt_one_of_one_lt₀ many)
  · exact univ_nonempty

open NormalPhases

theorem letter_mean {x : ℕ → A} (h : Normal x) (f : A → ℝ) :
    Tendsto (mean (fun t => f (x t))) atTop (𝓝 (uniform f)) := by
  let e : (Fin 1 → A) ≃ A := {
    toFun := fun v => v 0
    invFun := fun a _ => a
    left_inv := fun v => by funext i; fin_cases i; rfl
    right_inv := fun _ => rfl }
  have eq : uniform (f ∘ e) = uniform f := by
    unfold uniform
    rw [Fintype.card_congr e,show ∑ v, (f ∘ e) v = ∑ a, f a from e.sum_comp f]
  have hi := h 1 (f ∘ e)
  rw [eq] at hi
  exact hi

/-- State the obstruction on a stream. Each block has its limiting
frequency, with no finite-time discrepancy bound assumed. -/
theorem normal_limit {a b : ℕ → G} (h : Normal (pair a b)) (u v : G → G → ℝ) (t : ℝ) :
    ∃ z ≤ 0, Tendsto (mean (fun i => saving (base (a i,b i))
      (apart u v (a i,b i)) (a i + b i) t)) atTop (𝓝 z) := by
  let g (s : G × G) := saving (base s) (apart u v s) (answer s) t
  refine ⟨uniform g, div_nonpos_of_nonpos_of_nonneg ?_ (by positivity),letter_mean h g⟩
  simpa only [gain,one_mul] using separate u v t

def recent {k : ℕ} (u v : (Fin k → G × G) → G → G → ℝ)
    (temp : (Fin k → G × G) → ℝ) (z : Fin (k+1) → G × G) : ℝ :=
  let w := Fin.init z
  let s := z (Fin.last k)
  saving (base s) (apart (u w) (v w) s) (answer s) (temp w)

/-- Arbitrary dependence on a fixed window of *both* past voices
is allowed, even for the temperature. Only the dependence on the
two simultaneous cues is kept separate. -/
theorem finite_memory {k : ℕ} {a b : ℕ → G} (h : Normal (pair a b))
    (u v : (Fin k → G × G) → G → G → ℝ) (temp : (Fin k → G × G) → ℝ) :
    ∃ z ≤ 0, Tendsto (mean (fun i => recent u v temp (block (pair a b) (k+1) i)))
      atTop (𝓝 z) := by
  refine ⟨uniform (recent u v temp),div_nonpos_of_nonpos_of_nonneg ?_ (by positivity),h _ _⟩
  let e := Fin.snocEquiv (n := k) (fun _ => G × G)
  rw [← e.sum_comp (recent u v temp), Fintype.sum_prod_type,sum_comm]
  apply sum_nonpos
  intro history _
  simpa [recent,e,Fin.snocEquiv,gain] using separate (u history) (v history) (temp history)

end Crossing

#print axioms price
#print axioms improves
#print axioms mass
#print axioms exact_price
#print axioms affordable
#print axioms carry
#print axioms survives
#print axioms cancellation
#print axioms separate
#print axioms together
#print axioms normal_limit
#print axioms finite_memory

end Holonics.JointEvidence
