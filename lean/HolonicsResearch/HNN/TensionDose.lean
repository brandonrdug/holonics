import Mathlib

/-!
# HNN.TensionDose: a share held by its tension rests where the dose equals the tension it leaves

[definition] A stream that shares a section with a passage takes the share `share T P = T / (T + P)` of the section's sites, `T` its
tension (the code a place its reader can still absorb) and `P` the passage's. The stream's tension is itself a function of the share
it is given: a smaller dose leaves the entries it holds nearer the other streams' zeros, so its code rises (`HNN/LeverDose`). The dose
is at rest at a share `s` with `s = share (T s) P`.

[proved-derived; formal-checked] What is proved (November 30).

1. **The share rises with the tension** (`share_mono`, `share_strictMono`) and lies in `[0, 1)` (`share_nonneg`, `share_lt_one`).
2. **At most one rest** (`rest_unique`): where the tension a dose leaves does not rise with the dose, two rests are one. A dose above
   the rest leaves a tension whose share is under it, and a dose under the rest one whose share is over it (`above_rest`,
   `below_rest`): the rest is where a section's share stops moving.
3. **The rest stands between the shares of the tension's bounds** (`rest_between`): where the tension a dose leaves stays in
   `[T₀, T₁]`, the rest is in `[share T₀ P, share T₁ P]`. The share read at the present dose is the rest's floor, never the rest.
4. **A lever's tension falls with the dose** (`lever_antitone`): `T(s) = T₀ / (1 − λ (1 − s / s₀))²`, the growth of
   `HNN/LeverDose.paid_of_cut` with the cut `r = s / s₀`, does not rise with `s` on `0 ≤ s`, for a hold `0 ≤ λ < 1`.
5. **A kind's sites inside its world's** (`kinds_sum`, `kind_mean`): kinds that take `B · T_k / Σ_j T_j` of a world's `B` sites take
   `B` among them, and the world's tension as the mean of its kinds' is `Σ_k T_k / K`: a kind that misses moves its world's share by
   its tension over the count of kinds and takes its world's sites by its tension over their sum.

The instance (the record of November 30): the terrain's tension read at the opening's face stood at 1.32 to 1.45 bits a place for
nine days and its share at 25 to 31% of a section; read at the comparison's own face over the answers its worlds' laws fix it is
about 0.02 bits a place against the passage's two, a share near a hundredth, and that share is the rest's floor.
-/

namespace Holonics.HNN.TensionDose

open Finset

/-- [definition] The share of a section a stream of tension `T` takes beside a passage of tension `P`. -/
noncomputable def share (T P : ℝ) : ℝ := T / (T + P)

/-- [proved-derived; formal-checked] A share is not negative. -/
theorem share_nonneg {T P : ℝ} (hT : 0 ≤ T) (hP : 0 < P) : 0 ≤ share T P :=
  div_nonneg hT (by linarith)

/-- [proved-derived; formal-checked] A share is under the whole section while the passage holds a tension. -/
theorem share_lt_one {T P : ℝ} (hT : 0 ≤ T) (hP : 0 < P) : share T P < 1 := by
  unfold share
  rw [div_lt_one (by linarith)]
  linarith

/-- [proved-derived; formal-checked] **The share rises with the tension.** -/
theorem share_mono {T T' P : ℝ} (hT : 0 ≤ T) (hP : 0 < P) (h : T ≤ T') : share T P ≤ share T' P := by
  unfold share
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- [proved-derived; formal-checked] The share rises strictly with the tension. -/
theorem share_strictMono {T T' P : ℝ} (hT : 0 ≤ T) (hP : 0 < P) (h : T < T') : share T P < share T' P := by
  unfold share
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- [proved-derived; formal-checked] **At most one rest**: where the tension a dose leaves does not rise with the dose, two doses at
rest are one. -/
theorem rest_unique {T : ℝ → ℝ} {P s s' : ℝ} (hP : 0 < P) (hT : ∀ x, 0 ≤ T x) (anti : ∀ x y, x ≤ y → T y ≤ T x)
    (hs : s = share (T s) P) (hs' : s' = share (T s') P) : s = s' := by
  rcases le_total s s' with h | h
  · have := share_mono (hT s') hP (anti s s' h)
    rw [← hs, ← hs'] at this
    exact le_antisymm h this
  · have := share_mono (hT s) hP (anti s' s h)
    rw [← hs, ← hs'] at this
    exact le_antisymm this h

/-- [proved-derived; formal-checked] A dose above the rest leaves a tension whose share is under the dose: the share falls back. -/
theorem above_rest {T : ℝ → ℝ} {P s x : ℝ} (hP : 0 < P) (hT : ∀ x, 0 ≤ T x) (anti : ∀ x y, x ≤ y → T y ≤ T x)
    (hs : s = share (T s) P) (hx : s < x) : share (T x) P < x := by
  have := share_mono (hT x) hP (anti s x hx.le)
  rw [← hs] at this
  linarith

/-- [proved-derived; formal-checked] A dose under the rest leaves a tension whose share is over the dose: the share climbs. -/
theorem below_rest {T : ℝ → ℝ} {P s x : ℝ} (hP : 0 < P) (hT : ∀ x, 0 ≤ T x) (anti : ∀ x y, x ≤ y → T y ≤ T x)
    (hs : s = share (T s) P) (hx : x < s) : x < share (T x) P := by
  have := share_mono (hT s) hP (anti x s hx.le)
  rw [← hs] at this
  linarith

/-- [proved-derived; formal-checked] **The rest stands between the shares of the tension's bounds.** -/
theorem rest_between {T : ℝ → ℝ} {P s T₀ T₁ : ℝ} (hP : 0 < P) (h₀ : 0 ≤ T₀) (lo : T₀ ≤ T s) (hi : T s ≤ T₁)
    (hs : s = share (T s) P) : share T₀ P ≤ s ∧ s ≤ share T₁ P := by
  constructor
  · rw [hs]
    exact share_mono h₀ hP lo
  · rw [hs]
    exact share_mono (h₀.trans lo) hP hi

/-- [definition] The tension a lever leaves at the dose `s`, the dose `s₀` leaving `T₀`: the growth of a cut to `s / s₀` at a hold
`lam` of the entries (`HNN/LeverDose.paid_of_cut`). -/
noncomputable def lever (T₀ lam s₀ s : ℝ) : ℝ := T₀ / (1 - lam * (1 - s / s₀)) ^ 2

/-- [proved-derived; formal-checked] **A lever's tension does not rise with the dose.** -/
theorem lever_antitone {T₀ lam s₀ x y : ℝ} (hT : 0 ≤ T₀) (hl : 0 ≤ lam) (hl1 : lam < 1) (hs₀ : 0 < s₀) (hx : 0 ≤ x) (hxy : x ≤ y) :
    lever T₀ lam s₀ y ≤ lever T₀ lam s₀ x := by
  unfold lever
  have hdx : x / s₀ ≤ y / s₀ := div_le_div_of_nonneg_right hxy hs₀.le
  have h0 : 0 ≤ x / s₀ := div_nonneg hx hs₀.le
  have bx : 0 < 1 - lam * (1 - x / s₀) := by nlinarith
  have bxy : 1 - lam * (1 - x / s₀) ≤ 1 - lam * (1 - y / s₀) := by nlinarith
  have sq : (1 - lam * (1 - x / s₀)) ^ 2 ≤ (1 - lam * (1 - y / s₀)) ^ 2 := by nlinarith
  exact div_le_div_of_nonneg_left hT (by positivity) sq

/-- [proved-derived; formal-checked] At its own dose a lever leaves the tension it was read at. -/
theorem lever_self {T₀ lam s₀ : ℝ} (hs₀ : s₀ ≠ 0) : lever T₀ lam s₀ s₀ = T₀ := by
  unfold lever
  rw [div_self hs₀]
  simp

/-- [proved-derived; formal-checked] **Kinds that take their tension's share of a world's sites take the world's sites among them.** -/
theorem kinds_sum {ι : Type*} (S : Finset ι) (T : ι → ℝ) (B : ℝ) (h : ∑ j ∈ S, T j ≠ 0) :
    ∑ k ∈ S, B * T k / ∑ j ∈ S, T j = B := by
  rw [← sum_div, ← mul_sum, mul_div_assoc, div_self h, mul_one]

/-- [proved-derived; formal-checked] **A world's tension as the mean of its kinds'** is the sum of each kind's tension over the count
of kinds: a kind's weight in the terrain's share is its tension over its world's count. -/
theorem kind_mean {ι : Type*} (S : Finset ι) (T : ι → ℝ) : (∑ k ∈ S, T k) / S.card = ∑ k ∈ S, T k / S.card := by
  rw [sum_div]

end Holonics.HNN.TensionDose
