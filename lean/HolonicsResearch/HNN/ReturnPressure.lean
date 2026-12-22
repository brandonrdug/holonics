import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Complex.Basic

/-!
# First passage time as a conjugate variable

The paths at each exit are finite and can have different delays.
A common change to the origin of every energy cancels in the odds.
The derivative of the log odds measures a difference of conditional
holding times. This can change sign even for positive path weights.
-/

namespace Holonics.ReturnPressure
open Finset
noncomputable section

variable {E : Type*}

def term (w τ : E → ℝ) (s : ℝ) (i : E) := w i * Real.exp (-s * τ i)
def Z (S : Finset E) (w τ : E → ℝ) (s : ℝ) := ∑ i ∈ S, term w τ s i
def moment (S : Finset E) (w τ : E → ℝ) (s : ℝ) :=
  ∑ i ∈ S, term w τ s i * τ i
def delay (S : Finset E) (w τ : E → ℝ) (s : ℝ) :=
  moment S w τ s / Z S w τ s

theorem origin (S : Finset E) (w τ : E → ℝ) (s a : ℝ) :
    Z S w (fun i => τ i+a) s = Z S w τ s * Real.exp (-s*a) := by
  unfold Z term
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_add,Real.exp_add,mul_assoc]

theorem derivative (S : Finset E) (w τ : E → ℝ) (s : ℝ) :
    HasDerivAt (Z S w τ) (-moment S w τ s) s := by
  unfold Z moment
  rw [← sum_neg_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  have h := (((hasDerivAt_id' s).neg.mul_const (τ i)).exp).const_mul (w i)
  simp only [neg_one_mul,mul_neg,← mul_assoc] at h
  exact h

theorem slope (A B : Finset E) (w τ : E → ℝ) {s : ℝ}
    (ha : 0 < Z A w τ s) (hb : 0 < Z B w τ s) :
    HasDerivAt (fun r => Real.log (Z A w τ r) - Real.log (Z B w τ r))
      (delay B w τ s - delay A w τ s) s := by
  have h := ((derivative A w τ s).log ha.ne').sub ((derivative B w τ s).log hb.ne')
  simp only [neg_div,neg_sub_neg] at h
  exact h

def spread (S : Finset E) (w τ : E → ℝ) (s : ℝ) :=
  (∑ i ∈ S, term w τ s i * (τ i - delay S w τ s)^2) / Z S w τ s

/-- Sensitivity to the price of time measures the dispersion of
the return times, including paths far from the mean. -/
theorem response (S : Finset E) (w τ : E → ℝ) {s : ℝ}
    (hz : 0 < Z S w τ s) :
    HasDerivAt (delay S w τ) (-spread S w τ s) s := by
  have h := derivative S (fun i => w i * τ i) τ s
  have hfirst : Z S (fun i => w i * τ i) τ = moment S w τ := by
    ext r
    exact sum_congr rfl fun i _ => by unfold term; ring
  rw [hfirst] at h
  have eq : (∑ i ∈ S, term w τ s i * (τ i - delay S w τ s)^2) =
      moment S (fun i => w i * τ i) τ s -
        moment S w τ s * (2 * delay S w τ s) + Z S w τ s * (delay S w τ s)^2 := by
    generalize delay S w τ s = d
    unfold moment Z
    rw [sum_mul,sum_mul,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by unfold term; ring
  have d := h.div (derivative S w τ s) hz.ne'
  unfold spread
  rw [eq]
  convert d using 1 <;> try rfl
  unfold delay
  field_simp
  ring

/-- With two equally weighted arrivals at delays (1,3) or (2,2),
mass and first moment match. A four-tick clock separates them by
complete cancellation at exactly one of the boundaries. -/
theorem quadrature :
    let z := Complex.I
    (z + z^3 = 0) ∧ (2*z^2 = -2) := by
  dsimp
  rw [pow_succ Complex.I 2, Complex.I_sq]
  constructor <;> ring

/-- The binary sigmoid is an identity for two sums, irrespective
of the number of microscopic paths behind them. -/
theorem sigmoid {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x/(x+y) = 1/(1+Real.exp (-(Real.log x - Real.log y))) := by
  rw [neg_sub,Real.exp_sub,Real.exp_log hx,Real.exp_log hy]
  field_simp

/-- Removing the common delay gives two positive roots in the
discount interval. Both alternatives can lead as the clock changes. -/
theorem two_ties {z : ℝ} (hz : 0 < z) :
    3*z + 8*z^3 = 10*z^2 ↔ z = 1/2 ∨ z = 3/4 := by
  rw [← sub_eq_zero, show 3*z+8*z^3-10*z^2 = z*(2*z-1)*(4*z-3) by ring]
  simp only [mul_eq_zero,hz.ne',false_or]
  constructor <;> rintro (h|h)
  · left; linarith
  · right; linarith
  · left; linarith
  · right; linarith

theorem directions {z : ℝ} (hz : 0 < z) :
    3*z + 8*z^3 < 10*z^2 ↔ 1/2 < z ∧ z < 3/4 := by
  rw [← sub_neg, show 3*z+8*z^3-10*z^2 = z*((2*z-1)*(4*z-3)) by ring,
    ← mul_zero z, mul_lt_mul_iff_right₀ hz, mul_neg_iff]
  constructor
  · rintro (h|h) <;> constructor <;> linarith
  · intro h
    left
    constructor <;> linarith

/-- Eliminating a recurrent interior before choosing the next
face. The equation is in unnormalized mass, including all returns. -/
theorem loop (a b c d x : ℝ) (live : c < 1)
    (walk : x = b+c*x) : d+a*x = d + a*b/(1-c) := by
  rw [mul_div_assoc]
  congr 2
  rw [eq_div_iff (by linarith)]
  linarith

#print axioms origin
#print axioms derivative
#print axioms slope
#print axioms response
#print axioms quadrature
#print axioms sigmoid
#print axioms two_ties
#print axioms directions
#print axioms loop
end
end Holonics.ReturnPressure
