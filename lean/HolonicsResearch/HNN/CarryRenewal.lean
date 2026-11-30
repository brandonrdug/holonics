import Mathlib

/-!
# HNN.CarryRenewal: a carry circle divides one unit along its chain

[definition] The carry's move (`crates/engine/src/carry.rs`, `carry_gate`, `carry_coupling`;
`Holonics/HNN/CarryGate.lean`) is `Q(t) = γ(t) Q(t − 1) + κ(t) b(t)` with `γ = γ̂/(1 + d)` and
`κ = N₀ d/(1 + d)`. Writing the kept share `g = 1/(1 + d)`, the move is the mean

```text
Q(t) = g(t) · γ̂(t) Q(t − 1) + (1 − g(t)) · N₀ b(t),
```

so the friction `d = (1 − g)/g` is the odds of replacing the charge against keeping it, and the
leak's chart `ℓ` is their logarithm in base two from the founded friction: a logistic gate.

[proved-derived; formal-checked] What is proved (November 29).

1. **The gate is logistic in its chart** (`keep_logistic`), and its sensitivity is
   `g (1 − g) = d/(1 + d)²` (`keep_mul_take`), the weight `CarryGate.leak_sensitivity_le` bounds by
   a quarter.
2. **The charge is the drive at the last replacement** (`charge_closed`): unrolled, the charge at
   `T` is the sum over earlier places `h` of the drive there, turned to `T`, with the weight
   `(1 − g h) ∏_(h < s < T) g s`.
3. **The weights divide one unit** (`stick_breaking`): they sum, with the share of the opening
   charge, to one. Each place takes the quotient `1 − g` of what reaches it and passes the
   remainder `g` on: a division of the unit along the chain.
4. **A drive's reach is its weight** (`charge_sub`): two drives that differ move the charge by the
   weighted sum of their differences, so the covector of a drive at `h` read at `T` is the same
   product of kept shares that carries the drive forward.
5. **A held tick** (`held_tick`): at `g = 1` the move is the turn alone and the drive does not
   enter.
6. **A circle clocked by a set of ends crosses a span in as many gates as the span holds ends**
   (`clocked_reach`): where the gate is applied only at the places of a set `E`, the kept share
   across a span is the product over the span's places in `E`.
7. **A latch contracts what it holds** (`latch_fixed`, `latch_contracts`): the saturating well
   `x ↦ x + ε (μ x − x³)` holds `x² = μ`, and its sensitivity there is `1 − 2 ε μ`, under one for
   a pump past threshold. A covector through a latch fades at the rate the latch restores its
   bit; through a held tick it does not fade.
-/

namespace Holonics.HNN.CarryRenewal

open Finset

/-- [definition] **The kept share** of a move at friction `d`. -/
noncomputable def keep (d : ℝ) : ℝ := 1 / (1 + d)

/-- [proved-derived; formal-checked] **Kept and taken shares sum to one**:
`1/(1 + d) + d/(1 + d) = 1`, the form `|γ| + κ/N₀ = 1` of the engine's gate. -/
theorem keep_add_take (d : ℝ) (hd : 0 ≤ d) : keep d + d / (1 + d) = 1 := by
  have h : (1 + d) ≠ 0 := by positivity
  unfold keep
  field_simp

/-- [proved-derived; formal-checked] **The gate's sensitivity is the product of its two shares**:
`g (1 − g) = d/(1 + d)²`. -/
theorem keep_mul_take (d : ℝ) (hd : 0 ≤ d) : keep d * (1 - keep d) = d / (1 + d) ^ 2 := by
  have h : (1 + d) ≠ 0 := by positivity
  unfold keep
  field_simp
  ring

/-- [proved-derived; formal-checked] **The gate is logistic in the leak's chart**: at the friction
`d₀ 2^ℓ` the kept share is `1/(1 + exp(ℓ ln 2 + ln d₀))`. -/
theorem keep_logistic (d₀ ℓ : ℝ) (h₀ : 0 < d₀) :
    keep (d₀ * (2 : ℝ) ^ ℓ) = 1 / (1 + Real.exp (ℓ * Real.log 2 + Real.log d₀)) := by
  unfold keep
  rw [Real.exp_add, Real.exp_log h₀, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  ring_nf

variable {K : Type*} [CommRing K]

/-- [definition] **The circle's charge**: from the kept shares `g`, the turns `r`, the drive's
levels `b` and the opening charge. -/
def charge (g r b : ℕ → K) (Q₀ : K) : ℕ → K
  | 0 => Q₀
  | t + 1 => g t * r t * charge g r b Q₀ t + (1 - g t) * b t

/-- [proved-derived; formal-checked] **The charge is the drive at the last replacement**: the sum
over earlier places of the drive there, carried by the kept shares and turns of the places after
it, beside the opening charge carried through all of them. -/
theorem charge_closed (g r b : ℕ → K) (Q₀ : K) (T : ℕ) :
    charge g r b Q₀ T =
      (∏ s ∈ range T, g s * r s) * Q₀ +
        ∑ h ∈ range T, (1 - g h) * (∏ s ∈ Ico (h + 1) T, g s * r s) * b h := by
  induction T with
  | zero => simp [charge]
  | succ T ih =>
    have hstep : ∀ h ∈ range T,
        (1 - g h) * (∏ s ∈ Ico (h + 1) (T + 1), g s * r s) * b h =
          g T * r T * ((1 - g h) * (∏ s ∈ Ico (h + 1) T, g s * r s) * b h) := by
      intro h hh
      rw [prod_Ico_succ_top (by have := mem_range.mp hh; omega)]
      ring
    rw [charge, ih, prod_range_succ, sum_range_succ, Ico_self, prod_empty,
      sum_congr rfl hstep, ← mul_sum]
    ring

/-- [proved-derived; formal-checked] A unit drive from a unit opening charge stays one. -/
theorem charge_one (g : ℕ → K) (T : ℕ) : charge g (fun _ => 1) (fun _ => 1) 1 T = 1 := by
  induction T with
  | zero => rfl
  | succ T ih => rw [charge, ih]; ring

/-- [proved-derived; formal-checked] **The weights divide one unit along the chain**: the share of
the opening charge and the shares of the places sum to one. -/
theorem stick_breaking (g : ℕ → K) (T : ℕ) :
    (∏ s ∈ range T, g s) + ∑ h ∈ range T, (1 - g h) * ∏ s ∈ Ico (h + 1) T, g s = 1 := by
  have h := charge_closed g (fun _ => 1) (fun _ => 1) 1 T
  rw [charge_one] at h
  simpa using h.symm

/-- [proved-derived; formal-checked] **A drive's reach is its weight**: two drives move the charge
apart by the weighted sum of their differences. -/
theorem charge_sub (g r b b' : ℕ → K) (Q₀ : K) (T : ℕ) :
    charge g r b Q₀ T - charge g r b' Q₀ T =
      ∑ h ∈ range T, (1 - g h) * (∏ s ∈ Ico (h + 1) T, g s * r s) * (b h - b' h) := by
  rw [charge_closed, charge_closed, add_sub_add_left_eq_sub, ← sum_sub_distrib]
  exact sum_congr rfl fun h _ => by ring

/-- [proved-derived; formal-checked] **A held tick**: at a kept share of one the move is the turn
alone. -/
theorem held_tick (g r b : ℕ → K) (Q₀ : K) (t : ℕ) (hg : g t = 1) :
    charge g r b Q₀ (t + 1) = r t * charge g r b Q₀ t := by
  rw [charge, hg]
  ring

/-- [proved-derived; formal-checked] **A clocked circle's reach is counted in its own ticks**:
where the kept share is one off a set `E` of places, the kept share across a span is the product
over the span's places in `E`. -/
theorem clocked_reach (g : ℕ → K) (E : ℕ → Prop) [DecidablePred E] (hE : ∀ s, ¬ E s → g s = 1)
    (a b : ℕ) : ∏ s ∈ Ico a b, g s = ∏ s ∈ (Ico a b).filter E, g s := by
  symm
  apply prod_filter_of_ne
  intro s _ hs
  by_contra hns
  exact hs (hE s hns)

/-- [proved-derived; formal-checked] **A latch's held state**: the saturating well
`x ↦ x + ε (μ x − x³)` is at rest where `x² = μ`. -/
theorem latch_fixed (ε μ x : ℝ) (hx : x ^ 2 = μ) : x + ε * (μ * x - x ^ 3) = x := by
  have : μ * x - x ^ 3 = 0 := by rw [← hx]; ring
  rw [this, mul_zero, add_zero]

/-- [proved-derived; formal-checked] **A latch contracts what it holds**: at its held state the
well's sensitivity is `1 − 2 ε μ`. -/
theorem latch_contracts (ε μ x : ℝ) (hx : x ^ 2 = μ) :
    HasDerivAt (fun y : ℝ => y + ε * (μ * y - y ^ 3)) (1 - 2 * ε * μ) x := by
  have h := (hasDerivAt_id x).add
    ((((hasDerivAt_id x).const_mul μ).sub (hasDerivAt_pow 3 x)).const_mul ε)
  have hval : (1 : ℝ) + ε * (μ * 1 - (3 : ℕ) * x ^ (3 - 1)) = 1 - 2 * ε * μ := by
    rw [← hx]; norm_num; ring
  rw [← hval]
  exact h

end Holonics.HNN.CarryRenewal
