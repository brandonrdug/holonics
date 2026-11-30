import Mathlib

/-!
# HNN.LatticeWindow: a spread read against a window's mean grows as the window's root

[definition] A store that walks takes a step `x j` at section `j`, so after `k` sections it stands at `w k = Σ_(j<k) x j` from its
start. A lattice's unit was read (the engine's second precision pass, November 22) as the root mean square of a window's end less
the mean of the window's states, `w N − (1/N) Σ_(k=1..N) w k`.

[proved-derived; formal-checked] What is proved (November 30).

1. **The end less the window's mean is the steps weighed by their age in the window** (`end_sub_mean`):
   `w N − (1/N) Σ_(k=1..N) w k = (1/N) Σ_(j<N) j · x j`. The first step of a window counts for nothing and the last for nearly one.
2. **The weights' squares sum to `(N − 1)(2N − 1)/(6N)`** (`sum_sq_weights`): for steps of one variance that do not lean on each
   other, the variance of the end less the mean is that many steps' variances, a third of the window's length for a long window.
3. **A window twice as long reads more than twice the variance** (`two_mul_factor_lt`), and a longer window always more
   (`factor_strictMono`): the unit read this way is the window's, a root of two a doubling, and no window's reading is the store's
   own.
4. **A law carried in the state runs to the same state wherever the run is cut** (`cut_run`): `step^[n + m] s = step^[m] (step^[n] s)`.
   A window counted in the learner's state is such a law; a window counted from a run's saves is a law of the run.

The instance (the record of November 30): the trainer re-founded the lattice at each save from the states since the save before, so
the saves' cadence was the window. The line's laps, saved every 1,000 sections, read their first family at 9 places; arms from the
same states read it at 11 saved every 100 and at 10 saved every 200. The factor is 32.8 at 100, 66.2 at 200 and 332.8 at 1,000: half
a place from 100 to 200 and 1.7 places from 100 to 1,000.
-/

namespace Holonics.HNN.LatticeWindow

open Finset

/-- [definition] Where a walk of steps `x` stands after `k` sections, from its start. -/
def walk (x : ℕ → ℝ) (k : ℕ) : ℝ := ∑ j ∈ range k, x j

/-- [definition] The variance of a window's end less its mean, in steps' variances: `(N − 1)(2N − 1)/(6N)`. -/
noncomputable def factor (N : ℕ) : ℝ := ((N : ℝ) - 1) * (2 * N - 1) / (6 * N)

/-- [proved-derived; formal-checked] `N` times the end, less the sum of the window's states, is the steps weighed by their index. -/
theorem end_mul_sub_sum (x : ℕ → ℝ) (N : ℕ) :
    (N : ℝ) * walk x N - ∑ k ∈ range N, walk x (k + 1) = ∑ j ∈ range N, (j : ℝ) * x j := by
  induction N with
  | zero => simp [walk]
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ (fun j => (j : ℝ) * x j), ← ih]
    simp only [walk, sum_range_succ]
    push_cast
    ring

/-- [proved-derived; formal-checked] **The end less the window's mean is the steps weighed by their age in the window.** -/
theorem end_sub_mean (x : ℕ → ℝ) (N : ℕ) (hN : 0 < N) :
    walk x N - (∑ k ∈ range N, walk x (k + 1)) / N = (∑ j ∈ range N, (j : ℝ) * x j) / N := by
  have h : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [← end_mul_sub_sum]
  field_simp

/-- [proved-derived; formal-checked] The squares below `N` sum to `(N − 1) N (2N − 1)/6`. -/
theorem sum_sq (N : ℕ) : ∑ j ∈ range N, (j : ℝ) ^ 2 = ((N : ℝ) - 1) * N * (2 * N - 1) / 6 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

/-- [proved-derived; formal-checked] **The weights' squares sum to `(N − 1)(2N − 1)/(6N)`.** -/
theorem sum_sq_weights (N : ℕ) (hN : 0 < N) : ∑ j ∈ range N, ((j : ℝ) / N) ^ 2 = factor N := by
  have h : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have e : ∀ j ∈ range N, ((j : ℝ) / N) ^ 2 = (j : ℝ) ^ 2 / (N : ℝ) ^ 2 := fun j _ => div_pow _ _ _
  rw [sum_congr rfl e, ← sum_div, sum_sq]
  unfold factor
  field_simp

/-- [proved-derived; formal-checked] **A window twice as long reads more than twice the variance.** -/
theorem two_mul_factor_lt (N : ℕ) (hN : 0 < N) : 2 * factor N < factor (2 * N) := by
  have h : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have e : factor (2 * N) - 2 * factor N = (2 * (N : ℝ) - 1) / (4 * N) := by
    unfold factor
    push_cast
    field_simp
    ring
  have p : 0 < (2 * (N : ℝ) - 1) / (4 * N) := div_pos (by linarith) (by positivity)
  linarith

/-- [proved-derived; formal-checked] **A longer window reads more variance**: the factor rises with the window. -/
theorem factor_strictMono : StrictMonoOn factor {N : ℕ | 0 < N} := by
  intro a ha b _ hab
  have h0 : (0 : ℝ) < a := by exact_mod_cast ha
  have h1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hlt : (a : ℝ) < b := by exact_mod_cast hab
  have hb0 : (0 : ℝ) < b := h0.trans hlt
  have e : factor b - factor a = ((b : ℝ) - a) * (2 * a * b - 1) / (6 * a * b) := by
    unfold factor
    field_simp
    ring
  have p : 0 < ((b : ℝ) - a) * (2 * a * b - 1) / (6 * a * b) := by
    apply div_pos
    · exact mul_pos (by linarith) (by nlinarith)
    · positivity
  linarith

/-- [proved-derived; formal-checked] **A law carried in the state runs to the same state wherever the run is cut.** -/
theorem cut_run {σ : Type*} (step : σ → σ) (n m : ℕ) (s : σ) : step^[n + m] s = step^[m] (step^[n] s) := by
  rw [Nat.add_comm, Function.iterate_add_apply]

end Holonics.HNN.LatticeWindow
