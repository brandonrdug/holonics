import Mathlib

/-!
# HNN.LeverDose: what a stream pays at a shared entry when its weight is cut

[definition] Streams that share an entry `θ` each hold a code `c + ½ h (θ − z)²` near it, with a stiffness `h` and an own zero `z`,
and meet it with a weight `w` (their dose). The entry rests at the lever point `θ* = Σ w h z / Σ w h` (atlas
`deposition.shared-entry-lever-point`), and a stream pays `½ h (θ* − z)²` there. A stream's **hold** of the entry is its share of the
lever's weight, `λ = w h / Σ w h`.

[proved-derived; formal-checked] What is proved (November 30), for two streams `a` and `p` and then a third.

1. **A stream's displacement is what it does not hold** (`rest_sub_own`): `θ* − z_a = (1 − λ) (z_p − z_a)`.
2. **A cut of its weight to `r` of itself divides what it does not hold by `1 − λ (1 − r)`** (`unheld_of_cut`), so what it pays grows
   by `1 / (1 − λ (1 − r))²` (`paid_of_cut`): by nothing where it held nothing, and toward `1 / r²` as its hold nears the whole.
3. **The growth is at least one and rises with the hold** (`one_le_growth`, `growth_mono`): the price of a cut lands on the entries
   the stream held.
4. **A third stream adds its own arm** (`rest3_sub_own`): `θ* − z_a = (w_p h_p (z_p − z_a) + w_s h_s (z_s − z_a)) / Σ w h`.

The instance (the record of November 30): the terrain's two worlds turned inside one budget set by one tension, the arithmetic
world's dose fell to `r = 0.366` of the line's, and the growth is 5.4 at a hold of 0.9, 2.1 at 0.5 and 1.1 at 0.1.
-/

namespace Holonics.HNN.LeverDose

/-- [definition] The rest of an entry two streams share: each own zero weighed by its stream's weight times its stiffness. -/
noncomputable def rest (wa ha za wp hp zp : ℝ) : ℝ := (wa * ha * za + wp * hp * zp) / (wa * ha + wp * hp)

/-- [definition] A stream's hold of the entry: its share of the lever's weight. -/
noncomputable def hold (wa ha wp hp : ℝ) : ℝ := wa * ha / (wa * ha + wp * hp)

/-- [definition] What a stream pays where the entry rests: half its stiffness times the square of its displacement. -/
noncomputable def paid (ha θ za : ℝ) : ℝ := ha / 2 * (θ - za) ^ 2

/-- [proved-derived; formal-checked] **A stream's displacement is what it does not hold**, times the other stream's arm. -/
theorem rest_sub_own (wa ha za wp hp zp : ℝ) (h : wa * ha + wp * hp ≠ 0) :
    rest wa ha za wp hp zp - za = (1 - hold wa ha wp hp) * (zp - za) := by
  unfold rest hold
  field_simp
  ring

/-- [proved-derived; formal-checked] **A cut of a stream's weight to `r` of itself divides what it does not hold by
`1 − λ (1 − r)`.** -/
theorem unheld_of_cut (r wa ha wp hp : ℝ) (h : wa * ha + wp * hp ≠ 0) (h' : r * wa * ha + wp * hp ≠ 0) :
    1 - hold (r * wa) ha wp hp = (1 - hold wa ha wp hp) / (1 - hold wa ha wp hp * (1 - r)) := by
  unfold hold
  have hd : 1 - wa * ha / (wa * ha + wp * hp) * (1 - r) = (r * wa * ha + wp * hp) / (wa * ha + wp * hp) := by
    field_simp
    ring
  rw [hd]
  field_simp
  ring

/-- [proved-derived; formal-checked] **What the stream pays after the cut** is what it paid before over `(1 − λ (1 − r))²`. -/
theorem paid_of_cut (r wa ha za wp hp zp : ℝ) (h : wa * ha + wp * hp ≠ 0) (h' : r * wa * ha + wp * hp ≠ 0) :
    paid ha (rest (r * wa) ha za wp hp zp) za
      = paid ha (rest wa ha za wp hp zp) za / (1 - hold wa ha wp hp * (1 - r)) ^ 2 := by
  have e : ∀ x d y : ℝ, (x / d * y) ^ 2 = (x * y) ^ 2 / d ^ 2 := by
    intro x d y
    rw [div_mul_eq_mul_div, div_pow]
  unfold paid
  rw [rest_sub_own (r * wa) ha za wp hp zp h', rest_sub_own wa ha za wp hp zp h, unheld_of_cut r wa ha wp hp h h', e]
  ring

/-- [proved-derived; formal-checked] **The growth is at least one**: a hold `0 ≤ λ < 1` and a cut `0 < r ≤ 1`. -/
theorem one_le_growth (l r : ℝ) (hl0 : 0 ≤ l) (hl1 : l < 1) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    1 ≤ 1 / (1 - l * (1 - r)) ^ 2 := by
  have hpos : 0 < 1 - l * (1 - r) := by nlinarith
  have hle : 1 - l * (1 - r) ≤ 1 := by nlinarith
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- [proved-derived; formal-checked] **The growth rises with the hold**: the price of a cut lands on the entries the stream held. -/
theorem growth_mono (l₁ l₂ r : ℝ) (h0 : 0 ≤ l₁) (h12 : l₁ ≤ l₂) (h2 : l₂ < 1) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    1 / (1 - l₁ * (1 - r)) ^ 2 ≤ 1 / (1 - l₂ * (1 - r)) ^ 2 := by
  have hp2 : 0 < 1 - l₂ * (1 - r) := by nlinarith
  have hle : 1 - l₂ * (1 - r) ≤ 1 - l₁ * (1 - r) := by nlinarith
  apply one_div_le_one_div_of_le (by positivity)
  exact pow_le_pow_left₀ hp2.le hle 2

/-- [definition] The rest of an entry three streams share. -/
noncomputable def rest3 (wa ha za wp hp zp ws hs zs : ℝ) : ℝ :=
  (wa * ha * za + wp * hp * zp + ws * hs * zs) / (wa * ha + wp * hp + ws * hs)

/-- [proved-derived; formal-checked] **A third stream adds its own arm** to the first stream's displacement. -/
theorem rest3_sub_own (wa ha za wp hp zp ws hs zs : ℝ) (h : wa * ha + wp * hp + ws * hs ≠ 0) :
    rest3 wa ha za wp hp zp ws hs zs - za
      = (wp * hp * (zp - za) + ws * hs * (zs - za)) / (wa * ha + wp * hp + ws * hs) := by
  unfold rest3
  field_simp
  ring

end Holonics.HNN.LeverDose
