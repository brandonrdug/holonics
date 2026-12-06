import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A write keeps a part with the volume of its cell: two to the minus its bits over the whole part

A writer that releases each place from her face in its mass's proportion writes the true unit at a place in `2^(−b)` of writes,
`b` the bits she pays there on the true row. Laid on the torus of the release's phases, the writes that follow a part are a cell
whose volume is the product of those, `2^(−Σ b)` (`write_keeps_part`): bits add along the part and the keeping multiplies. Across
alternatives the cells tile, so volumes add: a face several parts share has the volume `Σ 2^(−bits)`, and over a panel the
expected number of parts written whole is `Σ_parts 2^(−bits of the part)`.

* A part is kept in more than half of her writes exactly when its bits sum to under one (`kept_in_most_writes_iff`).
* A small price at every place loses a long part: `n` places at `b` bits each with `n b ≥ 1` are kept in at most half
  (`thin_bits_lose_a_long_part`).
* The whole count is at least the panel's size times two to the minus its mean bits (`whole_count_at_least_mean`, Jensen, stated
  for two parts): it is carried by the parts with the fewest bits, and a mean of bits over places is the logarithm of no cell.

All statements are [proved-derived; formal-checked]. The receipt `research/records/receipts/2026-12-06_write_keeps_a_face/`
reads the law under a draw and under the writer's clocks; the record is section 4l of the December 6 record of the formal line.
-/

namespace Holonics.HNN.WriteKeepsAFace

open Finset

theorem write_keeps_part {ι : Type*} (T : Finset ι) (b : ι → ℝ) :
    ∏ t ∈ T, (2 : ℝ) ^ (-(b t)) = (2 : ℝ) ^ (-(∑ t ∈ T, b t)) := by
  rw [← sum_neg_distrib, Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]

theorem kept_in_most_writes_iff (B : ℝ) : (1 / 2 : ℝ) < (2 : ℝ) ^ (-B) ↔ B < 1 := by
  have h : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_one]; norm_num
  rw [h, Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)]
  constructor <;> intro h' <;> linarith

theorem thin_bits_lose_a_long_part (n : ℕ) (b : ℝ) (h : 1 ≤ n * b) : (2 : ℝ) ^ (-(n * b)) ≤ 1 / 2 := by
  have h2 : (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_one]; norm_num
  rw [h2]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- Jensen for two parts: the whole count is at least what the mean of the bits would give. -/
theorem whole_count_at_least_mean (a b : ℝ) :
    2 * (2 : ℝ) ^ (-((a + b) / 2)) ≤ (2 : ℝ) ^ (-a) + (2 : ℝ) ^ (-b) := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have e : (2 : ℝ) ^ (-((a + b) / 2)) = (2 : ℝ) ^ (-a / 2) * (2 : ℝ) ^ (-b / 2) := by
    rw [← Real.rpow_add h2]; congr 1; ring
  have ea : (2 : ℝ) ^ (-a) = ((2 : ℝ) ^ (-a / 2)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h2.le]; congr 1; push_cast; ring
  have eb : (2 : ℝ) ^ (-b) = ((2 : ℝ) ^ (-b / 2)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h2.le]; congr 1; push_cast; ring
  rw [e, ea, eb]
  nlinarith [sq_nonneg ((2 : ℝ) ^ (-a / 2) - (2 : ℝ) ^ (-b / 2))]

end Holonics.HNN.WriteKeepsAFace
