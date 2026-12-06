import Mathlib.Tactic

/-!
# A standing part's log-odds under fixed share: the switch caps the evidence it carries

A standing part is a component the machine uses, not a rival hypothesis; its state is the odds that it should stand. Between
laps the stand/rest switch of a two-state chain with switch rate `α` carries the odds `x` to `((1 − α)x + α)/(αx + 1 − α)`, the
probability form read as odds (`two_state_odds`), and the lap's evidence multiplies them. For `0 < α < 1/2` the carried odds
lie strictly between `α/(1 − α)` and `(1 − α)/α` whatever came before (`switch_caps_odds`): in bits, a part carries at most
about `j = log₂(1/α)` of past evidence into a lap, so the early laps' large savings cannot entrench it and a restarted balance is
not needed. Record of December 6, §4a.

A deep site whose arrivals are rare opens at its parent's law `q` with mass `G`: its estimate `(n + G q)/(W + G)` is the
barycentre of its own frequency `n/W` and the parent, weighted by `W` and `G` (`parent_opening_is_barycentre`); with no counts it
is the parent itself (`parent_opening_at_no_counts`), so a fresh site leaves the face where the parent leaves it whenever the
exponents of parent and site sum to one (`fresh_site_leaves_the_face`). Record of December 6, §4c.

The family's mass is read from its counts, where no exponent enters: under a spread `G` a site's dispersion about its parent has
`E[X_s]/(K − 1) = (1 + v_s G)/(1 + G)`, `v_s` its inverse reach; summed over `n` sites to `A = Σ X_s/(K − 1)` and `V = Σ v_s`, the
pooled balance `A(1 + G) = n + G V` solves to `G = (n − A)/(A − V)` (`family_spread_from_dispersion`). Record of December 6, §4e.

Two switches compose into one: the switch of rate `β` then the switch of rate `α` is the switch of rate `γ = α + β − 2αβ`
(`switch_composes`), and `1 − 2γ = (1 − 2α)(1 − 2β)` (`switch_contraction_multiplies`), so `n` laps of the switch are one switch of
rate `(1 − (1 − 2α)ⁿ)/2`, which a site untouched for `n` laps takes at its next touch. Record of December 6, §4f.

A positive scale moves by the Cayley ratio `F ← F (2 + x)/(2 − x)`: positive for `|x| < 2` (`cayley_ratio_pos`), undone exactly
by the opposite move (`cayley_step_reverses`), and its logarithm is odd in `x` (`cayley_log_odd`), so moves without bias leave
`ln F` without drift, where the linear form `ln(1 + x) = x − x²/2 + …` pulls it down. Record of December 6, §4i.

Streams that read the settled store plus their own deposits, the others' landing at the lap's end, pay each its own learning:
`S` streams of `n/S` arrivals each from mass `M` pay `S ln(1 + x/S)` in place of `ln(1 + x)`, `x = n/M`, and since
`(1 + x/S)^S ≥ 1 + x` (Bernoulli) the stale read never saves (`stale_read_never_cheaper`). The lap's merge adds deltas in any order
to the same total (`merge_is_order_free`); a halving between deposits is a release between the terms, and the order then moves the
state: from `(254, 0)`, a deposit on the first symbol then the second gives `(127, 1)`, the other order `(127, 0)`
(`halving_between_deposits_is_ordered`). Record of December 6, §4j.

At a place read by several tips (parts that hold it and none of whose descendants do), each tip's credit is its Shapley share of
what the group saves. Leave-one-out plus equal shares of the group's surplus adds one amount to every tip, so it never changes their
order (`equal_shares_keep_the_order`). The two-point form, the mean of a tip's saving alone and its leave-one-out plus an equal share
of what is left, is the Shapley value exactly for two tips (`two_point_is_shapley_at_two`) and for three
(`two_point_is_shapley_at_three`). Record of December 6, §4k.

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

theorem parent_opening_is_barycentre {K : Type*} [Field K] (n W G q : K) (hW : W ≠ 0) (hWG : W + G ≠ 0) :
    (n + G * q) / (W + G) = W / (W + G) * (n / W) + G / (W + G) * q := by
  field_simp

theorem parent_opening_at_no_counts {K : Type*} [Field K] (G q : K) (hG : G ≠ 0) :
    (0 + G * q) / (0 + G) = q := by
  rw [zero_add, zero_add, mul_comm, mul_div_cancel_right₀ q hG]

theorem fresh_site_leaves_the_face {K : Type*} [Field K] (θP θc ℓ : K) (h : θP + θc = 1) :
    θP * ℓ + θc * ℓ = ℓ := by
  rw [← add_mul, h, one_mul]

theorem family_spread_from_dispersion {K : Type*} [Field K] (A V n G : K) (hAV : A - V ≠ 0)
    (h : A * (1 + G) = n + G * V) : G = (n - A) / (A - V) := by
  rw [eq_div_iff hAV]
  linear_combination h

theorem switch_composes {K : Type*} [Field K] (α β x : K) (hb : β * x + 1 - β ≠ 0)
    (ha : α * (((1 - β) * x + β) / (β * x + 1 - β)) + 1 - α ≠ 0)
    (hg : (α + β - 2 * α * β) * x + 1 - (α + β - 2 * α * β) ≠ 0) :
    ((1 - α) * (((1 - β) * x + β) / (β * x + 1 - β)) + α) /
        (α * (((1 - β) * x + β) / (β * x + 1 - β)) + 1 - α)
      = ((1 - (α + β - 2 * α * β)) * x + (α + β - 2 * α * β)) /
        ((α + β - 2 * α * β) * x + 1 - (α + β - 2 * α * β)) := by
  rw [div_eq_div_iff ha hg]
  field_simp
  ring

theorem switch_contraction_multiplies {K : Type*} [CommRing K] (α β : K) :
    1 - 2 * (α + β - 2 * α * β) = (1 - 2 * α) * (1 - 2 * β) := by
  ring

theorem cayley_ratio_pos (x : ℝ) (h1 : -2 < x) (h2 : x < 2) : 0 < (2 + x) / (2 - x) :=
  div_pos (by linarith) (by linarith)

theorem cayley_step_reverses {K : Type*} [Field K] (F x : K) (hp : 2 + x ≠ 0) (hm : 2 - x ≠ 0) :
    F * ((2 + x) / (2 - x)) * ((2 + -x) / (2 - -x)) = F := by
  have hm' : 2 - -x = 2 + x := by ring
  have hp' : 2 + -x = 2 - x := by ring
  rw [hm', hp']
  field_simp

theorem cayley_log_odd (x : ℝ) (h1 : -2 < x) (h2 : x < 2) :
    Real.log ((2 + -x) / (2 - -x)) = -Real.log ((2 + x) / (2 - x)) := by
  have hp : (0 : ℝ) < 2 + x := by linarith
  have hm : (0 : ℝ) < 2 - x := by linarith
  have e : (2 + -x) / (2 - -x) = ((2 + x) / (2 - x))⁻¹ := by
    rw [inv_div]; congr 1; ring
  rw [e, Real.log_inv]

theorem stale_read_never_cheaper (x : ℝ) (S : ℕ) (hS : 0 < S) (hx : 0 ≤ x) :
    1 + x ≤ (1 + x / S) ^ S := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have ha : (-2 : ℝ) ≤ x / S := by
    have : 0 ≤ x / S := div_nonneg hx hS'.le
    linarith
  have h := one_add_mul_le_pow ha S
  rwa [mul_div_cancel₀ x hS'.ne'] at h

theorem merge_is_order_free {l₁ l₂ : List ℕ} (h : l₁.Perm l₂) : l₁.sum = l₂.sum :=
  h.sum_eq

/-- A deposit on one symbol of a two-symbol site whose counts halve together when that symbol reaches 255 (the card's `FILL`). -/
def depositFirst (s : ℕ × ℕ) : ℕ × ℕ :=
  if s.1 + 1 = 255 then ((s.1 + 1) / 2, s.2 / 2) else (s.1 + 1, s.2)

/-- The same deposit on the other symbol. -/
def depositSecond (s : ℕ × ℕ) : ℕ × ℕ :=
  if s.2 + 1 = 255 then (s.1 / 2, (s.2 + 1) / 2) else (s.1, s.2 + 1)

theorem halving_between_deposits_is_ordered :
    depositSecond (depositFirst (254, 0)) = (127, 1) ∧
      depositFirst (depositSecond (254, 0)) = (127, 0) := by
  decide

theorem equal_shares_keep_the_order (la lb s : ℝ) : la + s ≤ lb + s ↔ la ≤ lb :=
  add_le_add_iff_right s

/-- Two tips `a`, `b`: `va`, `vb` their savings alone, `J` the pair's.  Leave-one-out of `a` is `J - vb`. -/
theorem two_point_is_shapley_at_two {K : Type*} [Field K] [CharZero K] (va vb J : K) :
    (va + (J - vb)) / 2 + (J - ((va + (J - vb)) / 2 + (vb + (J - va)) / 2)) / 2
      = va / 2 + (J - vb) / 2 := by
  ring

/-- Three tips `a`, `b`, `c`: savings alone `va vb vc`, of pairs `vab vac vbc`, of all three `J`.  Shapley's share of `a` weighs
its saving alone and its leave-one-out by a third each and its two middle steps by a sixth each. -/
theorem two_point_is_shapley_at_three {K : Type*} [Field K] [CharZero K] (va vb vc vab vac vbc J : K) :
    (va + (J - vbc)) / 2
        + (J - ((va + (J - vbc)) / 2 + (vb + (J - vac)) / 2 + (vc + (J - vab)) / 2)) / 3
      = va / 3 + (vab - vb) / 6 + (vac - vc) / 6 + (J - vbc) / 3 := by
  ring

end Holonics.HNN.StandingParts
