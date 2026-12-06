import Mathlib.Tactic

/-!
# Two crystals for an exponent's store: the face reads their barycentre, the slow absorbs the fast with a bounded reduced
# mass, and no leak is picked

A block's exponent has two roles: the law every stream shares (the slow crystal, mass `M_S`) and the passages the block reads
(the fast crystal, the block's own readings in the section, mass `M_b`, barycentre `f`). With the blocks' laws spread around the
shared one by `1/A`, the least code at the block is the barycentre of the slow law entered at `A` and the fast crystal: the two
quadratic codes add to the barycentre's plus the heat `AM/(A + M)·(f − s)²` (`two_crystals_meet`). The slow law's own
uncertainty enters in series with the spread: the block opens at `1/(1/A + 1/M_S) = AM_S/(A + M_S)` (`opening_in_series`), and
each reading moves it by its slip times its share of the mass, the step of the collision record with the start's mass replaced
by that opening (`block_step`). At the section's end the slow crystal absorbs each fast one as an observation of the shared law
with the reduced mass `AM_b/(A + M_b)`, less than both (`absorbed_mass_below_both`); it falls short of the whole fast mass by
`M_b²/(A + M_b)` (`absorbed_shortfall`), so with no spread (`A` without bound) it is today's fusion, and with a spread each block
adds at most `A` a section and the shared law cannot freeze into the average of every stream.

The same section's two further readings: the excess heat of lap barycentres at lags one and eight, `J + (2/3)s` and
`J + (23/3)s` for a walk under a common lap noise `J`, gives the drift's slope and the noise apart (`slope_and_intercept`); and a
trial's exponent learning in one lap of `N` readings from an opening of mass `G` costs the face
`½ ln(1 + N/G) − N/(2(G + N)) + σ²GN/(2(G + N))`, stationary in `G` exactly at `σ²G = 1` (`trial_cost_stationary`), where the
last two terms cancel (`trial_cost_at_family_spread`) and the cost is `½ ln(1 + Nσ²)`.

All statements are [proved-derived; formal-checked]. The hierarchical reading (blocks' laws spread around a shared law) and the
instruments that read `A` and the slow crystal's life are the record's (December 6, §3c).
-/

namespace Holonics.HNN.TwoCrystals

variable {K : Type*} [Field K]

theorem two_crystals_meet (A M s f x : K) (h : A + M ≠ 0) :
    A * (x - s) ^ 2 + M * (x - f) ^ 2
      = (A + M) * (x - (A * s + M * f) / (A + M)) ^ 2 + A * M / (A + M) * (f - s) ^ 2 := by
  field_simp; ring

theorem opening_in_series (A M : K) (hA : A ≠ 0) (hM : M ≠ 0) :
    1 / (1 / A + 1 / M) = A * M / (A + M) := by
  rw [div_add_div _ _ hA hM, one_div_div, one_mul, mul_one, add_comm M A]

theorem block_step (Ae θS C Mb m y : K) (h₀ : Ae + Mb ≠ 0) (h₁ : Ae + Mb + m ≠ 0) :
    (Ae * θS + C + m * y) / (Ae + Mb + m)
      = (Ae * θS + C) / (Ae + Mb) + m * (y - (Ae * θS + C) / (Ae + Mb)) / (Ae + Mb + m) := by
  field_simp; ring

theorem absorbed_shortfall (A M : K) (h : A + M ≠ 0) : M - A * M / (A + M) = M ^ 2 / (A + M) := by
  field_simp; ring

theorem absorbed_mass_below_both (A M : ℝ) (hA : 0 < A) (hM : 0 < M) : A * M / (A + M) < A ∧ A * M / (A + M) < M := by
  have h : 0 < A + M := by positivity
  constructor
  · rw [div_lt_iff₀ h]; nlinarith
  · rw [div_lt_iff₀ h]; nlinarith

theorem slope_and_intercept (J s V₁ V₈ : K) [CharZero K] (h₁ : V₁ = J + 2 / 3 * s) (h₈ : V₈ = J + 23 / 3 * s) :
    s = (V₈ - V₁) / 7 ∧ J = V₁ - 2 / 3 * s := by
  constructor
  · rw [h₁, h₈]; field_simp; ring
  · rw [h₁]; ring

/-- The derivative of the trial's learning cost in `G`, times `2(G + N)²/N`, is `−(G + N)/G + 1 + σ²N`. -/
theorem trial_cost_stationary (G N σ2 : K) (hG : G ≠ 0) (hN : N ≠ 0) :
    -(G + N) / G + 1 + σ2 * N = 0 ↔ σ2 * G = 1 := by
  have e : -(G + N) / G + 1 + σ2 * N = N * (σ2 * G - 1) / G := by field_simp; ring
  rw [e, div_eq_zero_iff, mul_eq_zero, sub_eq_zero]
  constructor
  · rintro ((h | h) | h)
    · exact absurd h hN
    · exact h
    · exact absurd h hG
  · intro h; exact Or.inl (Or.inr h)

theorem trial_cost_at_family_spread (G N σ2 : K) (h : σ2 * G = 1) :
    -N / (2 * (G + N)) + σ2 * G * N / (2 * (G + N)) = 0 := by
  rw [h, one_mul, ← add_div, neg_add_cancel, zero_div]

end Holonics.HNN.TwoCrystals
