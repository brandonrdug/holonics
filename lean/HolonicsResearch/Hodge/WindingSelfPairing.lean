import Mathlib.Tactic

/-!
# A winding's self-pairing changes sign with half the dimension: forced obstructions only on fourfolds, and the sixfold
# object at the cube root is numerically free

For a character with roots `x₁, x₂` and weights `w₁, w₂` on a principally polarized abelian variety of dimension `g`,
`χ(F, F) = Σᵢⱼ wᵢ wⱼ (xⱼ − xᵢ)^g = w₁w₂((x₁ − x₂)^g + (x₂ − x₁)^g)` (`chord_self_pairing`): zero in odd dimension
(`odd_dimension_pairs_to_zero`), and `2 w₁ w₂ (−Δ)^(g/2)` in even dimension when `(x₁ − x₂)² = −Δ` (`winding_self_pairing`).
Its sign is `(−1)^(g/2)`. On a fourfold Serre duality makes `Ext²` the middle, so a positive pairing forces obstructions
(`fourfold_forces_obstruction`: `ext²₀ ≥ 32` for the bundle at `i`); on a sixfold the pairing of the `Δ = 3` winding is `−54`
and nothing is forced (`sixfold_not_forced`). The order-three clock closes on an object up to shift only when three divides the
dimension (`cube_root_closes_iff`), the Fourier clock only in even dimension (`fourier_closes_iff`); and the quarter-turn moves
every twist and translation direction (`quarter_turn_fixes_nothing`), so a Fourier-fixed object is rigid in those eight.

All statements are [proved-derived; formal-checked]. The identification of `χ(F, F)` with the chord's pairing is
`∫ ch(F^∨) ch(F)` with `∫ e^(tΘ) = t^g` (principal polarization), as in the rank-two record of December 5.
-/

namespace Holonics.Hodge.WindingSelfPairing

variable {R : Type*} [CommRing R]

theorem chord_self_pairing (w₁ w₂ x₁ x₂ : R) {g : ℕ} (hg : 1 ≤ g) :
    w₁ * w₁ * (x₁ - x₁) ^ g + w₁ * w₂ * (x₂ - x₁) ^ g + w₂ * w₁ * (x₁ - x₂) ^ g + w₂ * w₂ * (x₂ - x₂) ^ g
      = w₁ * w₂ * ((x₁ - x₂) ^ g + (x₂ - x₁) ^ g) := by
  obtain ⟨k, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
  simp only [sub_self, zero_pow (Nat.succ_ne_zero k), mul_zero, add_zero, zero_add]
  ring

theorem odd_dimension_pairs_to_zero (x₁ x₂ : R) (h : ℕ) :
    (x₁ - x₂) ^ (2 * h + 1) + (x₂ - x₁) ^ (2 * h + 1) = 0 := by
  have : x₂ - x₁ = -(x₁ - x₂) := by ring
  rw [this, Odd.neg_pow ⟨h, rfl⟩]; ring

theorem winding_self_pairing (w₁ w₂ x₁ x₂ Δ : R) (h : ℕ) (hΔ : (x₁ - x₂) ^ 2 = -Δ) :
    w₁ * w₂ * ((x₁ - x₂) ^ (2 * h) + (x₂ - x₁) ^ (2 * h)) = 2 * w₁ * w₂ * (-Δ) ^ h := by
  have e : (x₂ - x₁) ^ (2 * h) = (x₁ - x₂) ^ (2 * h) := by
    rw [pow_mul, pow_mul]; congr 1; ring
  rw [e, pow_mul, hΔ]; ring

/-- The sign is `(−1)^(g/2)`: positive in dimensions divisible by four, negative in dimensions two more than a multiple of four. -/
theorem winding_sign (Δ : ℤ) (hΔ : 0 < Δ) (h : ℕ) :
    (Even h → 0 < 2 * (-Δ) ^ h) ∧ (Odd h → 2 * (-Δ) ^ h < 0) := by
  refine ⟨fun he => ?_, fun ho => ?_⟩
  · rw [he.neg_pow]; positivity
  · rw [ho.neg_pow]; have := pow_pos hΔ h; linarith

/-- The numbers: the bundle at `i` on a fourfold (`Δ = 4`), the cube-root winding on a sixfold (`Δ = 3`), the bundle at `i`
on a sixfold, the cube-root winding on an eightfold. -/
theorem pairings : 2 * (-4 : ℤ) ^ 2 = 32 ∧ 2 * (-3 : ℤ) ^ 3 = -54 ∧ 2 * (-4 : ℤ) ^ 3 = -128 ∧ 2 * (-3 : ℤ) ^ 4 = 162 := by
  norm_num

/-- On a fourfold the traceless Euler pairing of a simple object is `−2 ext¹₀ + ext²₀` (Serre duality, trivial canonical
class): a pairing of 32 forces `ext²₀ = 32 + 2 ext¹₀`. -/
theorem fourfold_forces_obstruction (e₁ e₂ : ℕ) (h : -2 * (e₁ : ℤ) + e₂ = 32) : (e₂ : ℤ) = 32 + 2 * e₁ ∧ 32 ≤ e₂ := by
  constructor <;> omega

/-- On a sixfold the pairing is `−2 ext¹₀ + 2 ext²₀ − ext³₀`: `−54` is met with no deformation and no obstruction, the
whole pairing in the middle degree. -/
theorem sixfold_not_forced : ∃ e₁ e₂ e₃ : ℕ, e₁ = 0 ∧ e₂ = 0 ∧ -2 * (e₁ : ℤ) + 2 * e₂ - e₃ = -54 :=
  ⟨0, 0, 54, rfl, rfl, by norm_num⟩

/-- The order-three clock cubes to the shift by `−2g`; an object fixed by it up to a shift `k` needs `3k = −2g`. -/
theorem cube_root_closes_iff (g : ℤ) : (∃ k : ℤ, 3 * k = -2 * g) ↔ 3 ∣ g := by
  constructor
  · rintro ⟨k, hk⟩; omega
  · rintro ⟨m, rfl⟩; exact ⟨-2 * m, by ring⟩

/-- The Fourier clock squares to the shift by `−g` (with the sign): fourth power `−2g`; closing needs `4k = −2g`. -/
theorem fourier_closes_iff (g : ℤ) : (∃ k : ℤ, 4 * k = -2 * g) ↔ 2 ∣ g := by
  constructor
  · rintro ⟨k, hk⟩; omega
  · rintro ⟨m, rfl⟩; exact ⟨-m, by ring⟩

/-- The quarter-turn `(a, b) ↦ (−b, a)` fixes no nonzero direction. -/
theorem quarter_turn_fixes_nothing {K : Type*} [Field K] [CharZero K] (a b : K) (h : (-b, a) = (a, b)) :
    a = 0 ∧ b = 0 := by
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have ha : (2 : K) * a = 0 := by linear_combination -h1 + h2
  have hb : (2 : K) * b = 0 := by linear_combination -h1 - h2
  exact ⟨(mul_eq_zero.mp ha).resolve_left two_ne_zero, (mul_eq_zero.mp hb).resolve_left two_ne_zero⟩

end Holonics.Hodge.WindingSelfPairing
