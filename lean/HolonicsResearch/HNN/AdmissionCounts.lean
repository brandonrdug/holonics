import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A learnable share of preservation

Give each possible number of retained episodes equal prior weight.
Within a count, give each assignment equal prior weight. These are
consistent priors across horizons. The resulting price is within
log(n+1) nats of any fixed share over n completed episodes, for
path likelihoods evaluated on the same past.
-/

namespace Holonics.AdmissionCounts
open Finset
noncomputable section

/-- Weight of one particular assignment of k retentions among n.
The likelihood assigned by each policy is accounted separately. -/
def weight (n k : ℕ) : ℝ := (k.factorial : ℝ) * (n-k).factorial / (n+1).factorial

theorem children (n k : ℕ) (h : k ≤ n) :
    weight (n+1) k = weight n k * ((n-k+1 : ℕ) / (n+2 : ℝ)) ∧
    weight (n+1) (k+1) = weight n k * ((k+1 : ℕ) / (n+2 : ℝ)) := by
  have hp : (0 : ℝ) < (↑(n+1).factorial : ℝ) := by positivity
  unfold weight
  rw [show n+1-k = n-k+1 by omega, Nat.succ_sub_succ_eq_sub,
      Nat.factorial_succ (n+1), Nat.factorial_succ (n-k), Nat.factorial_succ k]
  push_cast
  constructor <;> field_simp <;> ring

theorem horizon (n k : ℕ) (h : k ≤ n) :
    weight (n+1) k + weight (n+1) (k+1) = weight n k := by
  rw [(children n k h).1, (children n k h).2, ← mul_add, ← add_div]
  push_cast [Nat.cast_sub h]
  field_simp
  ring

theorem uniform (n k : ℕ) (h : k ≤ n) :
    n.choose k * weight n k = 1/(n+1 : ℝ) := by
  have e : (n.choose k : ℝ) * k.factorial * (n-k).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  have hp : (n.factorial : ℝ) ≠ 0 := by positivity
  unfold weight
  rw [Nat.factorial_succ, ← mul_div_assoc, ← mul_assoc, e]
  push_cast
  field_simp

/-- The interior update into bin k+1 after multiplying through by
(n+1)! at every stage. Counts advance on closures, never on ticks. -/
theorem update (n k : ℕ) (hk : k < n) (p q x y : ℝ) :
    (k+1).factorial * ((n+1)-(k+1)).factorial * (p*x + q*y) =
      (n-k : ℝ) * p * ((k+1).factorial * (n-(k+1)).factorial * x) +
      (k+1 : ℝ) * q * (k.factorial * (n-k).factorial * y) := by
  have h : k ≤ n := hk.le
  rw [Nat.succ_sub_succ_eq_sub, Nat.factorial_succ k,
      show (n-k).factorial = (n-k) * (n-(k+1)).factorial by
        conv => lhs; rw [show n-k=n-(k+1)+1 by omega, Nat.factorial_succ]
        rw [show n-(k+1)+1=n-k by omega]]
  push_cast [Nat.cast_sub h]
  ring

/-- Combining the two continuations of each count gives a single
posterior gate at the next entrance, with no need to select a bin. -/
theorem next (n : ℕ) (r : ℕ → ℝ) (p q : ℝ) :
    ∑ k ∈ range (n+1), r k * (((n:ℝ)+1-k)*p + (k+1 : ℝ)*q) =
      (∑ k ∈ range (n+1), r k) * (n+2 : ℝ) * p +
      (∑ k ∈ range (n+1), r k * (k+1 : ℝ)) * (q-p) := by
  simp only [sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun k _ => by ring

def bin (n k : ℕ) (p : ℝ) := p^k * (1-p)^(n-k) * n.choose k

theorem partition (n : ℕ) (p : ℝ) :
    ∑ k ∈ range (n+1), bin n k p = 1 := by
  unfold bin
  rw [← add_pow,add_sub_cancel,one_pow]

/-- c k is the average likelihood within count k. No ordering
hypothesis on the individual likelihoods is needed. -/
def fixed (n : ℕ) (c : ℕ → ℝ) (p : ℝ) :=
  ∑ k ∈ range (n+1), bin n k p * c k

def pooled (n : ℕ) (c : ℕ → ℝ) :=
  (∑ k ∈ range (n+1), c k) / (n+1 : ℝ)

theorem cover (n : ℕ) (c : ℕ → ℝ) (hc : ∀ k ≤ n, 0 ≤ c k)
    {p : ℝ} (h : p ∈ Set.Icc (0:ℝ) 1) :
    fixed n c p ≤ (n+1 : ℝ) * pooled n c := by
  unfold fixed pooled
  rw [mul_div_cancel₀ _ (by positivity)]
  refine sum_le_sum fun k hk => ?_
  have le : bin n k p ≤ 1 := by
    rw [← partition n p]
    apply single_le_sum _ hk
    intro i _
    unfold bin
    have hp := h.1
    have hn := sub_nonneg.mpr h.2
    positivity
  exact mul_le_of_le_one_left (hc k (by simpa using hk)) le

theorem regret (n : ℕ) (c : ℕ → ℝ) (hc : ∀ k ≤ n, 0 ≤ c k)
    {p : ℝ} (h : p ∈ Set.Icc (0:ℝ) 1) (live : 0 < fixed n c p) :
    Real.log (fixed n c p) - Real.log (pooled n c) ≤ Real.log (n+1 : ℝ) := by
  have e := cover n c hc h
  have hp : 0 < pooled n c :=
    pos_of_mul_pos_right (live.trans_le e) (by positivity)
  have l := Real.log_le_log live e
  rw [Real.log_mul (by positivity) hp.ne'] at l
  linarith

#print axioms children
#print axioms horizon
#print axioms uniform
#print axioms update
#print axioms next
#print axioms partition
#print axioms cover
#print axioms regret
end
end Holonics.AdmissionCounts
