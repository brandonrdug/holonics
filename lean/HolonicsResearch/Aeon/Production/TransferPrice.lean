import HolonicsResearch.Aeon.Production.GenerativeFlock

/-!
# What a division of labour earns on the next passage

The source laws p describe the population being scored. A pooled forecast q
and specialist forecasts s have already been issued. They need not equal
the population laws. All logs are natural. Restrict the information
identities to common positive finite support. The path results only require
positive total mass on the measured path and permit zero mass on one arm.
-/
set_option autoImplicit false
noncomputable section
namespace HolonicsResearch.Aeon.Production.TransferPrice
open HolonicsResearch.Aeon.Production.GenerativeFlock
open Finset Real

section Value
variable {A X : Type*} [Fintype A] [Fintype X]

/-- Gain of a competing prediction on observations from r. -/
def gain (r q s : X → ℝ) := ∑ x, r x * log (s x / q x)

theorem gain_eq {r q s : X → ℝ} (hr : ∀ x, 0 < r x)
    (hq : ∀ x, 0 < q x) (hs : ∀ x, 0 < s x) :
    gain r q s = klDiv r q - klDiv r s := by
  unfold gain klDiv
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [log_div (hs x).ne' (hq x).ne', log_div (hr x).ne' (hq x).ne',
      log_div (hr x).ne' (hs x).ne']
  ring

/-- Distinction available on the scoring population, plus the baseline's
miscalibration, less the error of the actual specialist forecasts. -/
theorem transfer [Nonempty A] {w : A → ℝ} {p s : A → X → ℝ} {q : X → ℝ}
    (hw : ∀ a, 0 < w a) (hp : ∀ a x, 0 < p a x)
    (hq : ∀ x, 0 < q x) (hs : ∀ a x, 0 < s a x) :
    (∑ a, w a * gain (p a) q (s a)) =
      flockJSD w p + klDiv (flockMean w p) q - ∑ a, w a * klDiv (p a) (s a) := by
  rw [← flock_mutual_loss_pythagorean hw hp hq]
  unfold flockMutualLoss
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [gain_eq (hp a) hq (hs a), mul_sub]

/-- When the baseline is calibrated, a costly split earns its way
only if its prospective errors plus the cost are below the divergence. -/
theorem earned_iff [Nonempty A] {w : A → ℝ} {p s : A → X → ℝ}
    (hw : ∀ a, 0 < w a) (hp : ∀ a x, 0 < p a x) (hs : ∀ a x, 0 < s a x)
    (fee : ℝ) :
    fee < ∑ a, w a * gain (p a) (flockMean w p) (s a) ↔
      fee + ∑ a, w a * klDiv (p a) (s a) < flockJSD w p := by
  rw [transfer hw hp (flockMean_pos hw hp) hs]
  have diag : klDiv (flockMean w p) (flockMean w p) = 0 := by
    unfold klDiv
    exact sum_eq_zero fun x _ => by simp [(flockMean_pos hw hp x).ne']
  rw [diag, add_zero, lt_sub_iff_add_lt]

/-- A forecaster paying its own mixture cannot earn expected log
evidence for any particular specialist by observing its own draws. -/
theorem self_evidence {q s : X → ℝ} (hq : ∀ x, 0 < q x) (hs : ∀ x, 0 < s x)
    (nq : ∑ x, q x = 1) (ns : ∑ x, s x = 1) :
    gain q q s ≤ 0 ∧ (gain q q s = 0 ↔ ∀ x, q x = s x) := by
  have h := klDiv_nonneg_and_eq_zero_iff hq hs nq ns
  have d : klDiv q q = 0 := (klDiv_nonneg_and_eq_zero_iff hq hq nq nq).2.mpr (fun _ => rfl)
  rw [gain_eq hq hq hs, d, zero_sub, neg_eq_zero]
  exact ⟨neg_nonpos.mpr h.1, h.2⟩

end Value

section Return
variable {X : Type*} [Fintype X]

/-- Posterior credit after an observed event. -/
def carry (w p q : ℝ) := w * p / q

theorem self_credit {q s : X → ℝ} (hq : ∀ x, 0 < q x)
    (ns : ∑ x, s x = 1) (w : ℝ) :
    ∑ x, q x * carry w (s x) (q x) = w := by
  calc
    _ = ∑ x, w * s x := sum_congr rfl fun x _ => by
      unfold carry
      field_simp [(hq x).ne']
    _ = w := by rw [← mul_sum, ns, mul_one]

/-- At an observed prefix the same boundary mass normalizes both
branches. This makes the path price telescoping even when their next
predictions change after every symbol. -/
theorem path_step {u v : ℝ} (h : 0 < u + v) (p q : ℝ) :
    (u+v) * (u/(u+v)*p + v/(u+v)*q) = u*p + v*q := by
  field_simp

/-- Honest path weights. Each branch may condition on the entire
observed prefix. Sums of joint masses are enough for the next step. -/
theorem path_mass (u v p q : ℕ → ℝ)
    (hu : ∀ t, u (t+1) = u t * p t) (hv : ∀ t, v (t+1) = v t * q t)
    (h : ∀ t, 0 < u t + v t) (n : ℕ) :
    (u 0+v 0) * (∏ t ∈ range n, (u t/(u t+v t)*p t + v t/(u t+v t)*q t)) =
      u n+v n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ← mul_assoc, ih, path_step (h n), hu n, hv n]

/-- A positive endpoint tilt of an outgoing law is normalized exactly
when the present potential equals the forecast of the next potential. -/
theorem tilt_normalized {Y : Type*} [Fintype Y] (p h : Y → ℝ) {u : ℝ}
    (hu : 0 < u) : (∑ y, p y * h y / u) = 1 ↔ ∑ y, p y * h y = u := by
  rw [← sum_div, div_eq_iff hu.ne', one_mul]


def mix (w p q : ℝ) := w*p + (1-w)*q

theorem conditional {w u v : ℝ} (h : 0 < mix w u v) (p q : ℝ) :
    mix (carry w u (mix w u v)) p q = mix w (u*p) (v*q) / mix w u v := by
  unfold carry mix at *
  field_simp
  ring

/-- Price for blending complete inherited and fresh continuations equally.
The logarithmic budget is paid once for the entire passage. -/
theorem one_bit {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : 0 < p+q) :
    -log ((p+q)/2) ≤ -log (max p q) + log 2 := by
  have hm : 0 < max p q := by
    rcases le_total p q with e | e
    · rw [max_eq_right e]; linarith
    · rw [max_eq_left e]; linarith
  have le : max p q ≤ p+q := max_le (by linarith) (by linarith)
  rw [log_div h.ne' (by norm_num : (2:ℝ) ≠ 0)]
  linarith [log_le_log hm le]

/-- Bound for one candidate on a finite product when the implementation
rounds down by at most a specified positive factor at each step. -/
theorem rounded {S : Type*} (t : Finset S) (m r k : S → ℝ)
    (hm : ∀ i ∈ t, 0 ≤ m i) (hk : ∀ i ∈ t, 0 ≤ k i)
    (he : ∀ i ∈ t, k i * m i ≤ r i) :
    (∏ i ∈ t, k i) * (∏ i ∈ t, m i) ≤ ∏ i ∈ t, r i := by
  rw [← prod_mul_distrib]
  exact prod_le_prod (fun i hi => mul_nonneg (hk i hi) (hm i hi)) he

end Return

#print axioms gain_eq
#print axioms path_mass
#print axioms tilt_normalized
#print axioms transfer
#print axioms earned_iff
#print axioms self_evidence
#print axioms self_credit
#print axioms path_step
#print axioms conditional
#print axioms one_bit
#print axioms rounded

end HolonicsResearch.Aeon.Production.TransferPrice
