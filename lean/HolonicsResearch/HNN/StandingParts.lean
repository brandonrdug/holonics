import Mathlib.Tactic

/-!
# A standing part's log-odds under fixed share: the switch caps the evidence it carries

A standing part is a component the machine uses, not a rival hypothesis; its state is the odds that it should stand. Between
laps the stand/rest switch of a two-state chain with switch rate `α` carries the odds `x` to `((1 − α)x + α)/(αx + 1 − α)`, the
probability form read as odds (`two_state_odds`), and the lap's evidence multiplies them. For `0 < α < 1/2` the carried odds
lie strictly between `α/(1 − α)` and `(1 − α)/α` whatever came before (`switch_caps_odds`): in bits, a part carries at most
about `j = log₂(1/α)` of past evidence into a lap, so the early laps' large savings cannot entrench it and a restarted balance is
not needed. Record of December 6, §4a.

All statements are [proved-derived; formal-checked].
-/

namespace Holonics.HNN.StandingParts

theorem two_state_odds {K : Type*} [Field K] (α p : K) (hp : 1 - p ≠ 0)
    (hd : α * p + (1 - α) * (1 - p) ≠ 0) (hd' : α * (p / (1 - p)) + 1 - α ≠ 0) :
    ((1 - α) * p + α * (1 - p)) / (α * p + (1 - α) * (1 - p))
      = ((1 - α) * (p / (1 - p)) + α) / (α * (p / (1 - p)) + 1 - α) := by
  rw [div_eq_div_iff hd hd']
  field_simp
  ring

theorem switch_caps_odds (α x : ℝ) (h0 : 0 < α) (h1 : α < 1 / 2) (hx : 0 < x) :
    α / (1 - α) < ((1 - α) * x + α) / (α * x + 1 - α) ∧
      ((1 - α) * x + α) / (α * x + 1 - α) < (1 - α) / α := by
  have hb : 0 < 1 - α := by linarith
  have hd : 0 < α * x + 1 - α := by nlinarith
  constructor
  · rw [div_lt_div_iff₀ hb hd]; nlinarith [mul_pos h0 hx, mul_pos hb hx]
  · rw [div_lt_div_iff₀ hd h0]; nlinarith [mul_pos h0 hx, mul_pos hb hx]

end Holonics.HNN.StandingParts
