import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The leak a tick is set by the information and the target's drift, read as the excess heat of consecutive laps; a slice's
# value is its saving over the deposit's lifetime, and it rises while the slice sits unread

**The leak.** A store that keeps mass `M` and loses its target's validity at the drift `q` a tick predicts with precision
`M/(1 + qM)` and gains the reading's mass `m`: its standing mass solves `M = M/(1 + qM) + m`, that is `qM² = m(1 + qM)`
(`standing_mass`), and the leak it amounts to, `λ = 1/(1 + qM)`, satisfies `(1 − λ)²/λ = mq` (`leak_law`). Two laps' barycentres of
mass `a` each meet with reduced mass `a/2` (`two_laps_reduced_mass`); their expected heat over the noise unit `φ` exceeds one by
`a·D/(2φ)` where `D` is the target's mean-square move between them (`excess_heat`); for a walk `D = 2nq/3` (adjacent means over
`n` ticks), so with `a = n·m̄` the excess is `r = n²(m̄/φ)q/3` (`rate_from_heat`). The memory in ticks `L = 1/(1 − λ)` then
solves `L² − L = n²/(3r)` (`memory_from_heat`). The picked leaks at 512 ticks a lap read as excess heats `64/12285`, `512/1533`
and `4096/189` for `2⁻¹²`, `2⁻⁹`, `2⁻⁶` (`picked_leaks`). On a trend the error `v²L² + 1/(2mL)` is stationary at
`L³ = 1/(4mv²)` (`trend_memory`).

**The walk.** A mass that leaks by `λ` and gains `a` a tick stands at `a/(1 − λ)` (`retained_mass`); a read's saving `c`, kept by
the same leak, sums to `c(1 − λⁿ)/(1 − λ)`, the lifetime `1/(1 − λ)` in the limit (`read_value_sums`); the value
`k/Ñ^β` of an unread slice rises as its mass leaks (`unread_value_rises`); and a slice's lifetime is read from the rise of its
news between two reads, `log((e^{d/τ})^α) = αd/τ` (`lifetime_from_rise`).

All statements are [proved-derived; formal-checked]. The model (a target that walks or trends, readings as pseudo-observations
of mass `m`, a power-law code in retained mass) is the record's; the Lean holds the identities it rests on.
-/

namespace Holonics.HNN.LeakAndForgetting

section Leak
variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem standing_mass (q m M : K) (h : 1 + q * M ≠ 0) : M = M / (1 + q * M) + m ↔ q * M ^ 2 = m * (1 + q * M) := by
  rw [div_add' _ _ _ h, eq_div_iff h]
  constructor <;> intro H <;> linear_combination H

omit [CharZero K] in
theorem leak_law (q m M : K) (h : 1 + q * M ≠ 0) (hM : q * M ^ 2 = m * (1 + q * M)) :
    (1 - 1 / (1 + q * M)) ^ 2 / (1 / (1 + q * M)) = m * q := by
  have e : (1 - 1 / (1 + q * M)) ^ 2 / (1 / (1 + q * M)) = (q * M) ^ 2 / (1 + q * M) := by
    field_simp; ring
  rw [e, div_eq_iff h]
  linear_combination q * hM

theorem two_laps_reduced_mass (a : K) (ha : a ≠ 0) : a * a / (a + a) = a / 2 := by
  rw [← two_mul, div_eq_iff (mul_ne_zero two_ne_zero ha)]; ring

theorem excess_heat (a φ D : K) (ha : a ≠ 0) (hφ : φ ≠ 0) : (a / 2) * (2 * φ / a + D) / φ - 1 = a * D / (2 * φ) := by
  field_simp; ring

theorem rate_from_heat (n mbar φ q : K) (hφ : φ ≠ 0) :
    (n * mbar) * (2 * n * q / 3) / (2 * φ) = n ^ 2 * (mbar / φ) * q / 3 := by
  field_simp

theorem memory_from_heat (n r u : K) (hu : u ≠ 0) (hu1 : 1 - u ≠ 0) (hr : r ≠ 0) (hn : n ≠ 0)
    (hlaw : u ^ 2 / (1 - u) = 3 * r / n ^ 2) : (1 / u) ^ 2 - 1 / u = n ^ 2 / (3 * r) := by
  rw [div_eq_div_iff hu1 (pow_ne_zero 2 hn)] at hlaw
  rw [div_pow, one_pow, eq_div_iff (mul_ne_zero three_ne_zero hr)]
  field_simp
  linear_combination (-1 : K) * hlaw

end Leak

/-- The picked leaks at 512 ticks a lap, read as excess heats `r = (n²/3)(1 − λ)²/λ`. -/
theorem picked_leaks :
    (512 : ℚ) ^ 2 / 3 * ((1 / 4096) ^ 2 / (1 - 1 / 4096)) = 64 / 12285 ∧
    (512 : ℚ) ^ 2 / 3 * ((1 / 512) ^ 2 / (1 - 1 / 512)) = 512 / 1533 ∧
    (512 : ℚ) ^ 2 / 3 * ((1 / 64) ^ 2 / (1 - 1 / 64)) = 4096 / 189 := by
  norm_num

/-- On a trend `v` the error `v²L² + 1/(2mL)` has derivative `2v²L − 1/(2mL²)`, zero where `L³ = 1/(4mv²)`. -/
theorem trend_memory (m v L : ℝ) (hm : 0 < m) (hv : v ≠ 0) (hL : 0 < L) :
    2 * v ^ 2 * L - 1 / (2 * m * L ^ 2) = 0 ↔ L ^ 3 = 1 / (4 * m * v ^ 2) := by
  have hv2 : 0 < v ^ 2 := by positivity
  rw [sub_eq_zero, eq_div_iff (by positivity), eq_div_iff (by positivity)]
  constructor <;> intro H <;> nlinarith [H]

section Walk
variable {K : Type*} [Field K]

theorem retained_mass (lam a N : K) (h : 1 - lam ≠ 0) : N = lam * N + a ↔ N = a / (1 - lam) := by
  rw [eq_div_iff h]; constructor <;> intro H <;> linear_combination H

theorem read_value_sums (lam c : K) (n : ℕ) :
    c * (∑ t ∈ Finset.range n, lam ^ t) * (1 - lam) = c * (1 - lam ^ n) := by
  rw [mul_assoc, mul_comm (∑ t ∈ Finset.range n, lam ^ t) (1 - lam), mul_neg_geom_sum]

end Walk

theorem unread_value_rises (k N N' β : ℝ) (hk : 0 < k) (hN' : 0 < N') (hlt : N' < N) (hβ : 0 < β) :
    k / N ^ β < k / N' ^ β := by
  have h1 : N' ^ β < N ^ β := Real.rpow_lt_rpow hN'.le hlt hβ
  exact div_lt_div_of_pos_left hk (Real.rpow_pos_of_pos hN' β) h1

theorem lifetime_from_rise (d τ α : ℝ) : Real.log ((Real.exp (d / τ)) ^ α) = α * d / τ := by
  rw [Real.log_rpow (Real.exp_pos _), Real.log_exp]; ring

end Holonics.HNN.LeakAndForgetting
