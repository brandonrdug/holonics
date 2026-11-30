import Mathlib

/-!
# A receiver is a section of a cone: the Doppler factor is a conic about its source, a Kepler orbit's velocities lie on an off-centre circle, a ring's modes are its windings, and one dispersion carries mass and collapse by the sign of its store

Source: the record
`2026-11-30_A_RECEIVER_IS_A_SECTION_OF_A_CONE_THE_DOPPLER_FACTOR_IS_A_CONIC_WITH_ITS_SOURCE_AT_THE_FOCUS_CONVERGENCE_IS_ANSWERED_LOCKED_OR_RUNS_AWAY_BY_THE_SIGN_OF_ITS_STORE_AND_A_RING_HOLDS_BY_ITS_WINDINGS.md`
(atlas `frame.doppler-conic`, `motion.kepler-hodograph-circle`, `winding.ring-modes-are-windings`,
`wave.dispersion-two-signs`). The egg's modulus as the inverse Doppler ratio stands as
`egg.elliptic-family`; the twelve defects of a closed shell as `globe.closed-mesh-twelve`; the held
store's speed as `em.held-store-sets-the-speed` (`Foundation/Orchestration`).

What is proved.

1. **The Doppler conic** (`doppler_conic`): with `s² = 1 − β²` (`s = 1/γ`), the point at distance
   `s/(1 − β cos θ)` in direction `θ` satisfies `(s x − β)² + y² = 1`: the ellipse
   `(x − γβ)²/γ² + y² = 1` with the source at a focus, eccentricity `β`, semi-axes `γ` and `1`.
   The Doppler factor `1/(γ(1 − β cos θ))` read by direction is this conic.
2. **Hamilton's hodograph** (`orbit_x_hasDerivAt`, `orbit_y_hasDerivAt`, `kepler_hodograph`): on
   the conic `r = p/(1 + e cos θ)` the position's derivatives by angle are `−p sin θ/D²` and
   `p (e + cos θ)/D²`; carried at the angular rate `h/r²` they lie on the circle of radius `h/p`
   about `(0, e h/p)`: the velocities of a Kepler orbit trace an off-centre circle, offset by the
   eccentricity.
3. **A ring's modes are its windings** (`ring_mode`, `ring_mode_energy`): `ω^j` is moved by the
   ring's two neighbours to `(ω + ω⁻¹) ω^j`, and for `ω = e^(iφ)` the factor is `2 cos φ`.
4. **One dispersion, two signs** (`dispersion_two_signs`, `jeans_length`): `ω² = c² k² + s` is
   never negative when the store pushes back (`s ≥ 0`: a plasma's `ω_p²`, a mass's `m² c⁴/ħ²`)
   and is negative exactly below `k² = −s/c²` when it pulls (`s < 0`: gravity's `−4πGρ`); at
   `k_J² = 4πGρ/c²` the length `2π/k_J` squared is `π c²/(Gρ)` (Jeans).
-/

namespace Holonics.ConeSection

open Real

/-! ## 1. The Doppler conic -/

/-- The core identity: `(cos θ − β)² + (1 − β²) sin² θ = (1 − β cos θ)²`. -/
theorem doppler_core (β θ : ℝ) :
    (cos θ - β) ^ 2 + (1 - β ^ 2) * sin θ ^ 2 = (1 - β * cos θ) ^ 2 := by
  linear_combination (1 - β ^ 2) * sin_sq_add_cos_sq θ

/-- The point at distance `s/(1 − β cos θ)` in direction `θ`, `s² = 1 − β²`, lies on
`(s x − β)² + y² = 1`: an ellipse with the source at a focus, eccentricity `β`. -/
theorem doppler_conic (β θ s : ℝ) (hs : s ^ 2 = 1 - β ^ 2) (hD : 1 - β * cos θ ≠ 0) :
    (s * (s * cos θ / (1 - β * cos θ)) - β) ^ 2 + (s * sin θ / (1 - β * cos θ)) ^ 2 = 1 := by
  have e1 : s * (s * cos θ / (1 - β * cos θ)) - β = (cos θ - β) / (1 - β * cos θ) := by
    rw [eq_div_iff hD, sub_mul, mul_div_assoc', div_mul_cancel₀ _ hD]
    linear_combination cos θ * hs
  have e2 : (s * sin θ / (1 - β * cos θ)) ^ 2 = (1 - β ^ 2) * sin θ ^ 2 / (1 - β * cos θ) ^ 2 := by
    rw [div_pow, mul_pow, hs]
  rw [e1, e2, div_pow, ← add_div, doppler_core, div_self (pow_ne_zero 2 hD)]

/-! ## 2. Hamilton's hodograph -/

/-- `d/dθ [p cos θ/(1 + e cos θ)] = −p sin θ/(1 + e cos θ)²`. -/
theorem orbit_x_hasDerivAt (e p θ : ℝ) (hD : 1 + e * cos θ ≠ 0) :
    HasDerivAt (fun t => p * cos t / (1 + e * cos t))
      (-(p * sin θ) / (1 + e * cos θ) ^ 2) θ := by
  have hn : HasDerivAt (fun t => p * cos t) (p * -sin θ) θ := (hasDerivAt_cos θ).const_mul p
  have hd : HasDerivAt (fun t => 1 + e * cos t) (e * -sin θ) θ :=
    ((hasDerivAt_cos θ).const_mul e).const_add 1
  exact (hn.div hd hD).congr_deriv (by ring)

/-- `d/dθ [p sin θ/(1 + e cos θ)] = p (e + cos θ)/(1 + e cos θ)²`. -/
theorem orbit_y_hasDerivAt (e p θ : ℝ) (hD : 1 + e * cos θ ≠ 0) :
    HasDerivAt (fun t => p * sin t / (1 + e * cos t))
      (p * (e + cos θ) / (1 + e * cos θ) ^ 2) θ := by
  have hn : HasDerivAt (fun t => p * sin t) (p * cos θ) θ := (hasDerivAt_sin θ).const_mul p
  have hd : HasDerivAt (fun t => 1 + e * cos t) (e * -sin θ) θ :=
    ((hasDerivAt_cos θ).const_mul e).const_add 1
  refine (hn.div hd hD).congr_deriv ?_
  rw [div_left_inj' (pow_ne_zero 2 hD)]
  linear_combination (p * e) * sin_sq_add_cos_sq θ

/-- Carried at the angular rate `h/r²`, `r = p/(1 + e cos θ)`, the derivatives by angle give a
velocity on the circle of radius `h/p` about `(0, e h/p)`. -/
theorem kepler_hodograph (e θ p h : ℝ) (hp : p ≠ 0) (hD : 1 + e * cos θ ≠ 0) :
    ((h / (p / (1 + e * cos θ)) ^ 2) * (-(p * sin θ) / (1 + e * cos θ) ^ 2)) ^ 2
      + ((h / (p / (1 + e * cos θ)) ^ 2) * (p * (e + cos θ) / (1 + e * cos θ) ^ 2)
          - e * (h / p)) ^ 2
      = (h / p) ^ 2 := by
  have hvx : (h / (p / (1 + e * cos θ)) ^ 2) * (-(p * sin θ) / (1 + e * cos θ) ^ 2)
      = -(h / p) * sin θ := by
    field_simp
  have hvy : (h / (p / (1 + e * cos θ)) ^ 2) * (p * (e + cos θ) / (1 + e * cos θ) ^ 2)
      = (h / p) * (e + cos θ) := by
    field_simp
  rw [hvx, hvy]
  linear_combination (h / p) ^ 2 * sin_sq_add_cos_sq θ

/-! ## 3. A ring's modes are its windings -/

/-- On a ring, the mode `j ↦ ω^j` is moved by its two neighbours to `(ω + ω⁻¹) ω^j`. -/
theorem ring_mode (ω : ℂ) (hω : ω ≠ 0) (j : ℤ) :
    ω ^ (j + 1) + ω ^ (j - 1) = (ω + ω⁻¹) * ω ^ j := by
  rw [zpow_add_one₀ hω, zpow_sub_one₀ hω]
  ring

/-- For `ω = e^(iφ)` the neighbours' factor is `2 cos φ`. -/
theorem ring_mode_energy (φ : ℝ) :
    Complex.exp (φ * Complex.I) + (Complex.exp (φ * Complex.I))⁻¹ = 2 * Complex.cos φ := by
  rw [← Complex.exp_neg, Complex.two_cos, neg_mul]

/-! ## 4. One dispersion, two signs -/

/-- `ω² = c² k² + s`: never negative when the store pushes back, negative exactly below
`c² k² = −s` when it pulls. -/
theorem dispersion_two_signs (c k s : ℝ) :
    (0 ≤ s → 0 ≤ c ^ 2 * k ^ 2 + s) ∧ (c ^ 2 * k ^ 2 + s < 0 ↔ c ^ 2 * k ^ 2 < -s) := by
  refine ⟨fun hs => by positivity, ⟨fun h => by linarith, fun h => by linarith⟩⟩

/-- Jeans: at `k² = 4πGρ/c²`, `(2π/k)² = π c²/(G ρ)`. -/
theorem jeans_length (c k G ρ : ℝ) (hc : c ≠ 0) (hG : G ≠ 0) (hρ : ρ ≠ 0)
    (hJ : k ^ 2 = 4 * π * G * ρ / c ^ 2) :
    (2 * π / k) ^ 2 = π * c ^ 2 / (G * ρ) := by
  rw [div_pow, hJ]
  have hπ : π ≠ 0 := pi_ne_zero
  field_simp
  ring

end Holonics.ConeSection
