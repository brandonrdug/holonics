import Mathlib

/-!
# A joint wiggle reads the weave no part's own slope reads, a fast wiggle holds a balance no still grip can, a part left unplayed is called back as its spread grows, and two receivers' null sits off the source by their gain mismatch until her own act calibrates it

Source: the record
`2026-12-01_GROWTH_IS_PLAY_A_JOINT_WIGGLE_READS_THE_WEAVE_A_SHAKEN_GRIP_HOLDS_A_BALANCE_AND_ATTENTION_IS_TWO_RECEIVERS_CALIBRATED_BY_HER_OWN_ACT_AND_MOVED_AS_A_FOVEA.md`
(atlas `holarchy.growth-is-play`, `swing.joint-probe-reads-weave`, `motion.shaken-pivot-holds-inverted`,
`receiver.stereo-null-calibrated-by-own-act`). A single balanced wiggle reading a slope stands as
`swing.zero-mean-probe-reads-slope` (`HNN/AnsweredAct`); an own act demodulated against itself reading
its loop's gain as `receipt.probe-reads-its-loop`; chosen queries halving the keys as
`key.chosen-query-halves`.

What is proved.

1. **A joint wiggle reads the weave** (`joint_probe_reads_weave`, `own_slope_blind_to_weave`): for a
   response quadratic in two parts, `f = c + p x + q y + A x²/2 + B x y + C y²/2`, the four corners of a
   balanced joint wiggle `(±s, ±r)`, each weighed by its own product `(±s)(±r)`, sum to `4 B s² r²`,
   whatever `c, p, q, A, C`; while one part's own central difference `(f(s,0) − f(−s,0))/(2s) = p`
   carries nothing of `B`. A law that lives on a pair (`p = q = 0`, `B ≠ 0`) is invisible to every
   part's own tension read and is read whole by playing the two together.
2. **A shaken pivot holds a pendulum upside down** (`shaken_balance_shape`, `shaken_balance_holds`,
   `shaken_balance_falls`, `kapitza_threshold`): the averaged potential of a pendulum on a pivot shaken
   fast, `U(θ) = −k cos θ + q sin² θ` (`k = m g l`, `q = m a² ω²/4`), stands about the inverted place
   as `U(π + x) − U(π) = (1 − cos x)(q (1 + cos x) − k)`: a minimum where `2q > k`, a fall where
   `2q < k`, and `2q > k` is `a² ω² > 2 g l`.
3. **A part left unplayed is called back as its spread grows** (`rest_raises_call`): a part whose mean
   `μ` stands at or under the leader's `μ*` has its standardized gap `(μ − μ*)/σ` rise toward zero as
   its spread `σ` grows, so under any monotone share `Φ` its call to act rises while it rests.
4. **Two receivers' null and its calibration** (`null_free_of_loudness`, `stereo_null_offset`,
   `own_act_reads_gain_ratio`): the null of a difference `G a − G b` is `a = b` at every loudness
   `G ≠ 0`; two receivers at `±d` with tuning `exp(−(x ± d)²/(2W))` and log gains `L`, `R` balance at
   `x = W (L − R)/(2d)`, off the source by their mismatch; an act of hers from her own midline reaches
   both through one tuning, so its two readings stand in the ratio of the gains alone.

Limits: the averaged potential of item 2 is Kapitza's (1951; Landau and Lifshitz, Mechanics §30), whose
derivation by averaging over the fast cycle is not restated here; item 1 is stated at a quadratic
response; the shares of item 3 are read through a monotone `Φ`, Thompson's draw being one.

Computational object: the helical pair interaction; the pair (two parts played together, two receivers
read together), faces and placement (a fovea's place), and the tube (a pivot's clocked cycle).

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Holonics.Play

open Real

/-- [proved] A response quadratic in two parts. -/
noncomputable def quad (c p q A B C x y : ℝ) : ℝ := c + p * x + q * y + A / 2 * x ^ 2 + B * x * y + C / 2 * y ^ 2

/-- [proved] The four corners of a balanced joint wiggle, each weighed by its own product, read the
pair's coupling `B` alone. -/
theorem joint_probe_reads_weave (c p q A B C s r : ℝ) :
    quad c p q A B C s r * (s * r) + quad c p q A B C (-s) r * (-s * r)
      + quad c p q A B C s (-r) * (s * -r) + quad c p q A B C (-s) (-r) * (-s * -r)
      = 4 * B * s ^ 2 * r ^ 2 := by
  unfold quad; ring

/-- [proved] One part's own central difference reads its own slope and nothing of the coupling. -/
theorem own_slope_blind_to_weave (c p q A B C s : ℝ) (hs : s ≠ 0) :
    (quad c p q A B C s 0 - quad c p q A B C (-s) 0) / (2 * s) = p := by
  unfold quad; field_simp; ring

/-- [proved] The averaged potential of a pendulum on a fast-shaken pivot. -/
noncomputable def balance (k q θ : ℝ) : ℝ := -k * cos θ + q * sin θ ^ 2

/-- [proved] Its shape about the inverted place. -/
theorem shaken_balance_shape (k q x : ℝ) :
    balance k q (π + x) - balance k q π = (1 - cos x) * (q * (1 + cos x) - k) := by
  have h := sin_sq_add_cos_sq x
  simp only [balance, cos_add, sin_add, cos_pi, sin_pi]
  linear_combination q * h

/-- [proved] Shaken hard enough, the inverted place is a minimum: near it the pendulum stands. -/
theorem shaken_balance_holds (k q x : ℝ) (hq : 0 < q) (hx : k / q - 1 < cos x) :
    balance k q π ≤ balance k q (π + x) := by
  have hs := shaken_balance_shape k q x
  have h1 : 0 ≤ 1 - cos x := by linarith [cos_le_one x]
  have h2 : k < (cos x + 1) * q := (div_lt_iff₀ hq).mp (by linarith)
  have h3 : 0 ≤ q * (1 + cos x) - k := by nlinarith
  nlinarith [mul_nonneg h1 h3]

/-- [proved] Shaken too gently, every tilt from the inverted place lowers the potential: it falls. -/
theorem shaken_balance_falls (k q x : ℝ) (hq : 0 ≤ q) (hk : 2 * q < k) (hx : cos x < 1) :
    balance k q (π + x) < balance k q π := by
  have hs := shaken_balance_shape k q x
  have h1 : 0 < 1 - cos x := by linarith
  have h2 : q * (1 + cos x) - k < 0 := by nlinarith [cos_le_one x]
  nlinarith [mul_neg_of_pos_of_neg h1 h2]

/-- [proved] With `k = m g l` and `q = m a² ω²/4`, the condition `2q > k` is `a² ω² > 2 g l`. -/
theorem kapitza_threshold (m g l a ω : ℝ) (hm : 0 < m) :
    m * g * l < 2 * (m * a ^ 2 * ω ^ 2 / 4) ↔ 2 * g * l < a ^ 2 * ω ^ 2 := by
  constructor <;> intro h <;> nlinarith

/-- [proved] A part at or under the leader has its standardized gap rise toward zero as its spread
grows. -/
theorem rest_raises_call (μ μs σ₁ σ₂ : ℝ) (hμ : μ ≤ μs) (h1 : 0 < σ₁) (h12 : σ₁ ≤ σ₂) :
    (μ - μs) / σ₁ ≤ (μ - μs) / σ₂ := by
  have h2 : 0 < σ₂ := lt_of_lt_of_le h1 h12
  rw [div_le_div_iff₀ h1 h2]
  nlinarith

/-- [proved] Under any monotone share, its call to act rises while it rests. -/
theorem rest_raises_share (Φ : ℝ → ℝ) (hΦ : Monotone Φ) (μ μs σ₁ σ₂ : ℝ) (hμ : μ ≤ μs)
    (h1 : 0 < σ₁) (h12 : σ₁ ≤ σ₂) : Φ ((μ - μs) / σ₁) ≤ Φ ((μ - μs) / σ₂) :=
  hΦ (rest_raises_call μ μs σ₁ σ₂ hμ h1 h12)

/-- [proved] The null of a difference does not depend on the loudness that scales it. -/
theorem null_free_of_loudness (G a b : ℝ) (hG : G ≠ 0) : G * a - G * b = 0 ↔ a = b := by
  constructor
  · intro h
    have : G * (a - b) = 0 := by linarith
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' hG
    · linarith
  · intro h; rw [h]; ring

/-- [proved] Two receivers at `±d` with Gaussian tuning of width `W` and log gains `L`, `R` balance
at `x = W (L − R)/(2d)`. -/
theorem stereo_null_offset (L R x d W : ℝ) (hW : 0 < W) (hd : d ≠ 0) :
    L - (x + d) ^ 2 / (2 * W) = R - (x - d) ^ 2 / (2 * W) ↔ x = W * (L - R) / (2 * d) := by
  have key : (L - (x + d) ^ 2 / (2 * W)) - (R - (x - d) ^ 2 / (2 * W))
      = ((L - R) * W - 2 * x * d) / W := by
    field_simp; ring
  rw [← sub_eq_zero, key, div_eq_zero_iff, or_iff_left hW.ne', eq_div_iff (by positivity)]
  constructor <;> intro h <;> linarith

/-- [proved] Her own act reaches both receivers through one tuning from her midline, so its two
readings stand in the ratio of the gains. -/
theorem own_act_reads_gain_ratio (gL gR h a : ℝ) (hR : gR ≠ 0) (hh : h ≠ 0) (ha : a ≠ 0) :
    (gL * h * a) / (gR * h * a) = gL / gR := by
  field_simp

end Holonics.Play
