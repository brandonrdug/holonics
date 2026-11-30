import Mathlib

/-!
# HNN.AskerWeight: a reading with one strength at every place keeps a share of what a place's own weight takes

[definition] The unit bank (`crates/engine/src/field/unit_bank.rs`) reads its circles' charges into her face by a product,
`p(x) ∝ p_her(x) 2^(z(t, x))`. Before November 30 the exponent `z(t, x) = R[x] · Q̂(e − 1)` was one vector for every place `t` of an
epoch `e`: the reading had one strength wherever it stood. A share `f` of the places ask for it (the reading is their news) and the
rest do not. To the second order a place that asks gains `a s − b s²/2` from a reading of strength `s`, and a place that does not
pays `c s²/2`.

[proved-derived; formal-checked] What is proved (November 30).

1. **One strength rests at `s = f a/(f b + (1 − f) c)`** (`net_le_rest`, `net_at_rest`), where its net is
   `(f a)²/(2 (f b + (1 − f) c))`.
2. **A weight a place takes rests at `a/b` where it asks and at zero elsewhere** (`gain_le_own`, `own_net`), where the net is
   `f a²/(2 b)`.
3. **One strength keeps the share `f b/(f b + (1 − f) c)` of that** (`one_strength_keeps_a_share`): the share `f` itself where the
   two curvatures agree (`share_of_equal_curvatures`).
4. **The weight's covector** (`hasDerivAt_weight`): `∂/∂m (2^m z) = ln 2 · 2^m · z`, the asker's read's sensitivity.
-/

namespace Holonics.HNN.AskerWeight

/-- What a place that asks gains from a reading of strength `s`: a slope `a` and a curvature `b`. -/
noncomputable def gain (a b s : ℝ) : ℝ := a * s - b * s ^ 2 / 2

/-- What a place that did not ask pays for the same reading: its curvature `c` alone. -/
noncomputable def cost (c s : ℝ) : ℝ := c * s ^ 2 / 2

/-- One strength at every place: the share `f` of the places ask, and the rest pay. -/
noncomputable def net (f a b c s : ℝ) : ℝ := f * gain a b s - (1 - f) * cost c s

/-- The strength at which one strength for every place rests. -/
noncomputable def rest (f a b c : ℝ) : ℝ := f * a / (f * b + (1 - f) * c)

/-- [proved-derived; formal-checked] The net below its rest, as a square. -/
theorem net_gap (f a b c s : ℝ) (hD : f * b + (1 - f) * c ≠ 0) :
    net f a b c (rest f a b c) - net f a b c s =
      (f * b + (1 - f) * c) / 2 * (s - rest f a b c) ^ 2 := by
  unfold net gain cost rest
  field_simp
  ring

/-- [proved-derived; formal-checked] **One strength rests at `f a/(f b + (1 − f) c)`**: no other strength nets more. -/
theorem net_le_rest (f a b c s : ℝ) (hD : 0 < f * b + (1 - f) * c) :
    net f a b c s ≤ net f a b c (rest f a b c) := by
  have h := net_gap f a b c s hD.ne'
  have h2 : 0 ≤ (f * b + (1 - f) * c) / 2 * (s - rest f a b c) ^ 2 := by positivity
  linarith

/-- [proved-derived; formal-checked] The net at that rest. -/
theorem net_at_rest (f a b c : ℝ) (hD : f * b + (1 - f) * c ≠ 0) :
    net f a b c (rest f a b c) = (f * a) ^ 2 / (2 * (f * b + (1 - f) * c)) := by
  unfold net gain cost rest
  field_simp
  ring

/-- [proved-derived; formal-checked] A place that asks gains most at its own strength `a/b`. -/
theorem gain_le_own (a b s : ℝ) (hb : 0 < b) : gain a b s ≤ gain a b (a / b) := by
  have h : gain a b (a / b) - gain a b s = b / 2 * (s - a / b) ^ 2 := by
    unfold gain
    field_simp
    ring
  have h2 : 0 ≤ b / 2 * (s - a / b) ^ 2 := by positivity
  linarith

/-- [proved-derived; formal-checked] The net where each place takes its own weight: the askers at `a/b`, the rest at zero. -/
theorem own_net (f a b c : ℝ) (hb : b ≠ 0) :
    f * gain a b (a / b) - (1 - f) * cost c 0 = f * a ^ 2 / (2 * b) := by
  unfold gain cost
  field_simp
  ring

/-- [proved-derived; formal-checked] **One strength keeps the share `f b/(f b + (1 − f) c)` of what a place's own weight takes.** -/
theorem one_strength_keeps_a_share (f a b c : ℝ) (hb : b ≠ 0) (hD : f * b + (1 - f) * c ≠ 0) :
    net f a b c (rest f a b c) =
      f * b / (f * b + (1 - f) * c) * (f * gain a b (a / b) - (1 - f) * cost c 0) := by
  rw [net_at_rest f a b c hD, own_net f a b c hb]
  field_simp

/-- [proved-derived; formal-checked] Where the two curvatures agree the share kept is the share of places that ask. -/
theorem share_of_equal_curvatures (f b : ℝ) (hb : b ≠ 0) :
    f * b / (f * b + (1 - f) * b) = f := by
  have h : f * b + (1 - f) * b = b := by ring
  rw [h]
  field_simp

/-- [proved-derived; formal-checked] **The weight's covector**: `∂/∂m (2^m z) = ln 2 · 2^m · z`. -/
theorem hasDerivAt_weight (z m : ℝ) :
    HasDerivAt (fun m : ℝ => (2 : ℝ) ^ m * z) (Real.log 2 * (2 : ℝ) ^ m * z) m := by
  have h := ((hasDerivAt_id m).const_rpow (by norm_num : (0 : ℝ) < 2)).mul_const z
  simpa [mul_comm, mul_left_comm, mul_assoc] using h

end Holonics.HNN.AskerWeight
