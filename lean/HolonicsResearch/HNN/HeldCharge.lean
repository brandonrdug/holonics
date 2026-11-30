import Mathlib
import HolonicsResearch.HNN.CarryRenewal

/-!
# HNN.HeldCharge: a gate of the unit alone gives the first of two like units no more than a quarter of the charge

[definition] A circle of the unit bank (`crates/engine/src/field/unit_bank.rs`) keeps the share `g` of its charge at a closed unit and
takes the rest from the unit's drive, `Q(e) = g Q(e − 1) + (1 − g) w(u_e)`. Before November 30 the gate's read was the unit's content
alone, `ℓ = A · ŵ(u) + ℓ_b`, so a unit was taken with one share wherever it stood. From that day the read holds the charges the
bank holds, every circle's, `ℓ = A · ŵ(u) + H · Q̂(e − 1) + ℓ_b`. The statements below are of one coordinate of one circle, with `h q`
standing for the read of whatever charges the weight is laid against.

[proved-derived; formal-checked] What is proved (November 30).

1. **Two units in a row** (`two_units`): from an empty circle the charge is `(1 − g₁) g₂ w_a + (1 − g₂) w_b`, the first unit's share
   `(1 − g₁) g₂` and the second's `1 − g₂`.
2. **One share for both gives the first no more than a quarter** (`first_le_quarter`), and never more than the last
   (`first_le_last`); each like unit after it lowers the first's share again (`first_share_antitone`). A gate of the unit alone
   takes two like units with one share, so of two units it takes alike the circle holds the later.
3. **A read of the held charge parts the two shares** (`held_read_parts`): with a weight against the charge the first unit left,
   the second like unit is kept out more than the first was; with the weight at zero the two shares are one (`held_read_zero`).
   The first unit's share can then stand as near one as the two reads allow (`first_share_of_two_reads`).
4. **The charge's covector through the gate** (`hasDerivAt_step`): `∂Q(e)/∂Q(e − 1) = g + g′ h (Q(e − 1) − w)`, the kept share and
   what the gate's read of the charge returns. With `g′ = −ln 2 · g (1 − g)` (`CarryRenewal.keep_mul_take`, the leak's chart) this is
   the engine's `U(e − 1) = g U(e) + δℓ(e) H`, `δℓ = ln 2 · g (1 − g) ⟨U, ŵ − Q̂(e − 1)⟩`.
-/

namespace Holonics.HNN.HeldCharge

open Holonics.HNN.CarryRenewal

/-- [definition] One closed unit on a circle, one coordinate: the share `g` of the charge is kept and the rest is the unit's drive. -/
def step (g q w : ℝ) : ℝ := g * q + (1 - g) * w

/-- [proved-derived; formal-checked] **Two units in a row** from an empty circle: the first holds `(1 − g₁) g₂`, the second
`1 − g₂`. -/
theorem two_units (g₁ g₂ wa wb : ℝ) :
    step g₂ (step g₁ 0 wa) wb = (1 - g₁) * g₂ * wa + (1 - g₂) * wb := by
  unfold step
  ring

/-- [proved-derived; formal-checked] **One share for both units gives the first no more than a quarter of the charge.** -/
theorem first_le_quarter (g : ℝ) : (1 - g) * g ≤ 1 / 4 := by
  nlinarith [sq_nonneg (g - 1 / 2)]

/-- [proved-derived; formal-checked] **Of two units taken alike the later holds at least the first's share.** -/
theorem first_le_last (g : ℝ) : (1 - g) * g ≤ 1 - g := by
  nlinarith [sq_nonneg (1 - g)]

/-- [proved-derived; formal-checked] **Each like unit after the first lowers the first's share again**: `(1 − g) g^n` does not
rise with `n`. -/
theorem first_share_antitone (g : ℝ) (h0 : 0 ≤ g) (h1 : g ≤ 1) (n : ℕ) :
    (1 - g) * g ^ (n + 1) ≤ (1 - g) * g ^ n := by
  have hp : 0 ≤ g ^ n := pow_nonneg h0 n
  have : g ^ (n + 1) ≤ g ^ n := by
    rw [pow_succ]
    nlinarith
  nlinarith

/-- [proved-derived; formal-checked] The kept share falls as the friction rises. -/
theorem keep_lt_keep (d₁ d₂ : ℝ) (h₁ : 0 ≤ d₁) (h : d₁ < d₂) : keep d₂ < keep d₁ := by
  unfold keep
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

/-- [proved-derived; formal-checked] **A read of the held charge parts the two shares**: where the gate's weight stands against
the charge the first unit left (`h q < 0`), the second like unit meets a larger kept share than the first did. -/
theorem held_read_parts (d₀ a h q : ℝ) (h₀ : 0 < d₀) (hq : h * q < 0) :
    keep (d₀ * (2 : ℝ) ^ a) < keep (d₀ * (2 : ℝ) ^ (a + h * q)) := by
  apply keep_lt_keep
  · positivity
  · have : (2 : ℝ) ^ (a + h * q) < (2 : ℝ) ^ a :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    exact mul_lt_mul_of_pos_left this h₀

/-- [proved-derived; formal-checked] With the weight at zero the gate is the gate of the unit alone. -/
theorem held_read_zero (d₀ a q : ℝ) : keep (d₀ * (2 : ℝ) ^ (a + 0 * q)) = keep (d₀ * (2 : ℝ) ^ a) := by
  simp

/-- [proved-derived; formal-checked] **The first unit's share under two reads**: taken at the kept share `g₁` and met by the
second at `g₂`, it holds `(1 − g₁) g₂`, at least `1 − ε₁ − ε₂` where the first is kept no more than `ε₁` and the second is
taken no more than `ε₂`. -/
theorem first_share_of_two_reads (g₁ g₂ ε₁ ε₂ : ℝ) (h₁ : g₁ ≤ ε₁) (h₂ : 1 - ε₂ ≤ g₂) (hg₁ : 0 ≤ g₁) (hg₂ : g₂ ≤ 1) :
    1 - ε₁ - ε₂ ≤ (1 - g₁) * g₂ := by
  nlinarith

/-- [proved-derived; formal-checked] **The charge's covector through the gate**: where the kept share is `k` of the read
`a + h q`, a step's derivative in the charge it met is the kept share and what the read of that charge returns,
`k + k′ h (q − w)`. -/
theorem hasDerivAt_step (k : ℝ → ℝ) (k' a h w q : ℝ) (hk : HasDerivAt k k' (a + h * q)) :
    HasDerivAt (fun q => step (k (a + h * q)) q w) (k (a + h * q) + k' * h * (q - w)) q := by
  have hin : HasDerivAt (fun q : ℝ => a + h * q) h q := by
    simpa using ((hasDerivAt_id q).const_mul h).const_add a
  have hkq : HasDerivAt (fun q : ℝ => k (a + h * q)) (k' * h) q := hk.comp q hin
  have h1 : HasDerivAt (fun q : ℝ => k (a + h * q) * q) (k' * h * q + k (a + h * q) * 1) q :=
    hkq.mul (hasDerivAt_id q)
  have h2 : HasDerivAt (fun q : ℝ => (1 - k (a + h * q)) * w) ((0 - k' * h) * w) q :=
    ((hasDerivAt_const q (1 : ℝ)).sub hkq).mul_const w
  have h3 : HasDerivAt (fun q : ℝ => k (a + h * q) * q + (1 - k (a + h * q)) * w)
      (k' * h * q + k (a + h * q) * 1 + (0 - k' * h) * w) q := h1.add h2
  exact h3.congr_deriv (by ring)

end Holonics.HNN.HeldCharge
