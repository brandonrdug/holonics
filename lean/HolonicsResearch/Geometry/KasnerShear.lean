import HolonicsResearch.Geometry.EggModular
import Mathlib.Tactic

/-!
# The hourglass's two cones: restricted Euler's elliptic chart and the Kasner circle on the `j`-line

[proved-derived] October 9
([record](../../../research/records/2026-10-09_THE_HOURGLASS_PINCH_IS_A_RATIOS_NONUNIT_FIBRE_AND_THE_KASNER_CIRCLE_READS_ITS_SHEAR_ON_THE_J_LINE.md)).
Two exact charts of a traceless `3 × 3` rate meet here.

**Restricted Euler** (Vieillefosse; Cantwell 1992). A traceless velocity gradient `A` evolving by
`Ȧ = −A² + (tr A²/3)·1` carries its invariants `Q = −tr(A²)/2`, `R = −det A` by
`Q̇ = −3R`, `Ṙ = (2/3)Q²`, and conserves the discriminant `D = Q³ + (27/4)R²`
(`reDiscriminant_hasDerivAt`). With `x = −Q/3`, `y = R` the invariant plane is the Weierstrass
chart `y² = 4x³ + 4D/27`, flowing by `ẋ = y`, `ẏ = 6x²` (`re_weierstrass`): a curve with
`g₂ = 0`, so `j = 0` wherever `D ≠ 0`. `D = 0` is its cusp, the repeated-eigenvalue branch
`Q = −3λ², R = 2λ³`, which the flow keeps with `λ̇ = λ²` (`re_repeated_branch`); for `λ₀ > 0` the
rate `λ₀/(1 − λ₀t)` has a pole at `T = 1/λ₀` (`pole_hasDerivAt`) while the face `(T − t)λ = 1`
stays constant (`pole_rescaled_face`).

**The Kasner circle.** The exponents `p = (−u, u + 1, u(u + 1))/(u² + u + 1)` satisfy
`Σp = Σp² = 1` (`kasner_circle`): the normalized shear `s = p − 1/3` has `Q = −1/3`
(`kasner_shear_Q`), and its restricted-Euler discriminant is `−¼` of the squared Vandermonde
(`kasner_vandermonde`, `kasner_discriminant`). The anharmonic maps of `λ = −u` permute the
exponents (`kasner_inv`, `kasner_reflect`), so the Legendre `j(λ)` (`EggModular.legendreJ`) is the
coordinate of the circle modulo axis relabelling, and the shear's cubic invariant is affine in `1/j`:

```text
j(−u) · (27 R + 2) = 6912 = 2⁸ · 3³          (kasner_legendreJ)
LRS:  u = 1,  R =  2/27,  j = 1728            Taub:  u = 0,  R = −2/27,  j = ∞   (kasner_LRS_taub)
```

The two dynamics are not identified: restricted Euler moves `Q`, while Kasner holds `Q = −1/3`; the
join is the shared invariant `R` of one normalized shear, read by both. Expansion orientation is
the sign of `R` (LRS positive, Taub negative); the crunch reverses it.
-/

namespace Holonics.Geometry.KasnerShear

open Holonics.Geometry.EggModular

section RestrictedEuler

variable {K : Type*} [Field K] [CharZero K]

/-- [definition] The restricted-Euler discriminant of the invariants `Q = −tr(A²)/2`,
`R = −det A` of a traceless `3 × 3` rate: `D = Q³ + (27/4) R²`. -/
def reDiscriminant (Q R : K) : K := Q ^ 3 + 27 / 4 * R ^ 2

/-- [proved-derived] **Restricted Euler's invariant plane is an elliptic chart.** With
`x = −Q/3`, `y = R`: `y² = 4x³ + 4D/27`, and the invariant flow `Q̇ = −3R`, `Ṙ = (2/3)Q²` reads
`ẋ = −Q̇/3 = y`, `ẏ = Ṙ = 6x²`. -/
theorem re_weierstrass (Q R : K) :
    R ^ 2 = 4 * (-Q / 3) ^ 3 + 4 * reDiscriminant Q R / 27 ∧
      -(-3 * R) / 3 = R ∧ 2 / 3 * Q ^ 2 = 6 * (-Q / 3) ^ 2 := by
  unfold reDiscriminant
  refine ⟨by ring, by ring, by ring⟩

/-- [proved-derived] **The repeated-eigenvalue branch is the chart's cusp, and the flow keeps it.**
`Q = −3λ²`, `R = 2λ³` has `D = 0`; along `λ̇ = λ²` its rates `Q̇ = −6λλ̇`, `Ṙ = 6λ²λ̇` are
`−3R` and `(2/3)Q²`. -/
theorem re_repeated_branch (l : K) :
    reDiscriminant (-3 * l ^ 2) (2 * l ^ 3) = 0 ∧
      -6 * l * l ^ 2 = -3 * (2 * l ^ 3) ∧ 6 * l ^ 2 * l ^ 2 = 2 / 3 * (-3 * l ^ 2) ^ 2 := by
  unfold reDiscriminant
  refine ⟨by ring, by ring, by ring⟩

end RestrictedEuler

/-- [proved-derived] **The discriminant is conserved** along restricted Euler's invariant flow
`Q̇ = −3R`, `Ṙ = (2/3)Q²`: `Ḋ = 3Q²Q̇ + (27/2)RṘ = −9Q²R + 9Q²R = 0`. -/
theorem reDiscriminant_hasDerivAt {Q R : ℝ → ℝ} {t : ℝ}
    (hQ : HasDerivAt Q (-3 * R t) t) (hR : HasDerivAt R (2 / 3 * Q t ^ 2) t) :
    HasDerivAt (fun s => reDiscriminant (Q s) (R s)) 0 t := by
  unfold reDiscriminant
  have h := (hQ.fun_pow 3).add ((hR.fun_pow 2).const_mul (27 / 4 : ℝ))
  exact h.congr_deriv (by push_cast; ring)

/-- [proved-standard] **The pole of `λ̇ = λ²`.** `λ(t) = λ₀/(1 − λ₀t)` solves `λ̇ = λ²` wherever
`1 − λ₀t ≠ 0`; for `λ₀ > 0` it diverges at `T = 1/λ₀`. -/
theorem pole_hasDerivAt {l₀ t : ℝ} (h : 1 - l₀ * t ≠ 0) :
    HasDerivAt (fun s => l₀ / (1 - l₀ * s)) ((l₀ / (1 - l₀ * t)) ^ 2) t := by
  have hd : HasDerivAt (fun s => 1 - l₀ * s) (-(l₀ * 1)) t :=
    ((hasDerivAt_id' t).const_mul l₀).const_sub 1
  have hq := (hasDerivAt_const t l₀).div hd h
  exact hq.congr_deriv (by rw [div_pow]; ring)

/-- [proved-standard] **The rescaled face is constant.** With `T = 1/λ₀`,
`(T − t) · λ₀/(1 − λ₀t) = 1`: the receiver clock `τ = −log(T − t)` reads `λ = e^τ` without bound
while the rescaled reading stays one. -/
theorem pole_rescaled_face {K : Type*} [Field K] {l₀ t : K} (h0 : l₀ ≠ 0)
    (h : 1 - l₀ * t ≠ 0) : (1 / l₀ - t) * (l₀ / (1 - l₀ * t)) = 1 := by
  have hT : 1 / l₀ - t = (1 - l₀ * t) / l₀ := by
    rw [eq_div_iff h0, sub_mul, one_div, inv_mul_cancel₀ h0]
    ring
  rw [hT, div_mul_div_comm, mul_comm (1 - l₀ * t) l₀, div_self (mul_ne_zero h0 h)]

section Kasner

variable {K : Type*} [Field K] [CharZero K]

/-- [definition] The Kasner circle's denominator `d(u) = u² + u + 1`. -/
def kasnerDen (u : K) : K := u ^ 2 + u + 1

/-- [definition] The first Kasner exponent `−u/d(u)`. -/
def kasner₁ (u : K) : K := -u / kasnerDen u

/-- [definition] The second Kasner exponent `(u + 1)/d(u)`. -/
def kasner₂ (u : K) : K := (u + 1) / kasnerDen u

/-- [definition] The third Kasner exponent `u(u + 1)/d(u)`. -/
def kasner₃ (u : K) : K := u * (u + 1) / kasnerDen u

/-- [definition] The cubic invariant `R = −s₁s₂s₃` of the normalized shear `s = p − 1/3`. -/
def kasnerShearR (u : K) : K :=
  -((kasner₁ u - 1 / 3) * (kasner₂ u - 1 / 3) * (kasner₃ u - 1 / 3))

omit [CharZero K] in
/-- [proved-standard] **The Kasner circle:** `Σp = 1` and `Σp² = 1`, so
`Σp² − (Σp)² = 0`, the DeWitt null condition. -/
theorem kasner_circle {u : K} (hd : kasnerDen u ≠ 0) :
    kasner₁ u + kasner₂ u + kasner₃ u = 1 ∧ kasner₁ u ^ 2 + kasner₂ u ^ 2 + kasner₃ u ^ 2 = 1 := by
  unfold kasner₁ kasner₂ kasner₃
  unfold kasnerDen at hd ⊢
  have hd' : u * (u + 1) + 1 ≠ 0 := by convert hd using 1; ring
  constructor <;> field_simp <;> ring

/-- [proved-standard] The normalized shear has `Q = −½ Σ s² = −1/3` on the whole circle. -/
theorem kasner_shear_Q {u : K} (hd : kasnerDen u ≠ 0) :
    -(1 / 2) * ((kasner₁ u - 1 / 3) ^ 2 + (kasner₂ u - 1 / 3) ^ 2 + (kasner₃ u - 1 / 3) ^ 2) =
      -1 / 3 := by
  obtain ⟨h1, h2⟩ := kasner_circle hd
  linear_combination (-1 / 2 : K) * h2 + (1 / 3 : K) * h1

omit [CharZero K] in
/-- [proved-derived] **The Vandermonde of the exponents** vanishes exactly at the Taub points
`u = 0, −1` (and `∞`) and the LRS points `u = 1, −2, −1/2`. -/
theorem kasner_vandermonde {u : K} (hd : kasnerDen u ≠ 0) :
    (kasner₁ u - kasner₂ u) * (kasner₂ u - kasner₃ u) * (kasner₃ u - kasner₁ u) =
      u * (u + 1) * (u + 2) * (u - 1) * (2 * u + 1) / kasnerDen u ^ 3 := by
  unfold kasner₁ kasner₂ kasner₃
  unfold kasnerDen at hd ⊢
  have hd' : u * (u + 1) + 1 ≠ 0 := by convert hd using 1; ring
  field_simp
  ring

/-- [proved-derived] **The shear's restricted-Euler discriminant is `−¼` of the squared
Vandermonde**, so it vanishes exactly at the repeated-exponent points. -/
theorem kasner_discriminant {u : K} (hd : kasnerDen u ≠ 0) :
    reDiscriminant (-1 / 3) (kasnerShearR u) =
      -((kasner₁ u - kasner₂ u) * (kasner₂ u - kasner₃ u) * (kasner₃ u - kasner₁ u)) ^ 2 / 4 := by
  unfold reDiscriminant kasnerShearR kasner₁ kasner₂ kasner₃
  unfold kasnerDen at hd ⊢
  have hd' : u * (u + 1) + 1 ≠ 0 := by convert hd using 1; ring
  field_simp
  ring

omit [CharZero K] in
/-- [proved-derived] **The anharmonic map `λ ↦ 1/λ` exchanges `p₂` and `p₃`** (`u ↦ 1/u`). -/
theorem kasner_inv {u : K} (h0 : u ≠ 0) (hd : kasnerDen u ≠ 0) :
    kasner₁ u⁻¹ = kasner₁ u ∧ kasner₂ u⁻¹ = kasner₃ u ∧ kasner₃ u⁻¹ = kasner₂ u := by
  have hden : kasnerDen u⁻¹ = kasnerDen u / u ^ 2 := by
    unfold kasnerDen
    field_simp
    ring
  unfold kasner₁ kasner₂ kasner₃
  rw [hden]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- [proved-derived] **The anharmonic map `λ ↦ 1 − λ` exchanges `p₁` and `p₂`** (`u ↦ −1 − u`). -/
theorem kasner_reflect (u : K) :
    kasner₁ (-1 - u) = kasner₂ u ∧ kasner₂ (-1 - u) = kasner₁ u ∧ kasner₃ (-1 - u) = kasner₃ u := by
  have hden : kasnerDen (-1 - u) = kasnerDen u := by
    unfold kasnerDen
    ring
  unfold kasner₁ kasner₂ kasner₃
  rw [hden]
  refine ⟨by ring, by ring, by ring⟩

/-- [proved-derived] **The Kasner shear on the `j`-line:** `j(−u) · (27R + 2) = 6912 = 2⁸·3³`,
so `R = 256/j − 2/27` and the discriminant is `−256 (j − 1728)/j²`. -/
theorem kasner_legendreJ {u : K} (h0 : u ≠ 0) (h1 : u + 1 ≠ 0) (hd : kasnerDen u ≠ 0) :
    legendreJ (-u) * (27 * kasnerShearR u + 2) = 6912 := by
  have h0' : -u ≠ 0 := neg_ne_zero.mpr h0
  have h1' : (1 : K) - -u ≠ 0 := by rw [sub_neg_eq_add, add_comm]; exact h1
  have h1'' : (1 : K) + u ≠ 0 := by rw [add_comm]; exact h1
  unfold legendreJ kasnerShearR kasner₁ kasner₂ kasner₃
  unfold kasnerDen at hd ⊢
  have hd' : u * (u + 1) + 1 ≠ 0 := by convert hd using 1; ring
  field_simp
  ring

/-- [proved-derived] **Orientation at the repeated points:** the LRS point `u = 1`,
`p = (−1/3, 2/3, 2/3)`, has `R = 2/27`; the Taub point `u = 0`, `p = (0, 1, 0)`, has
`R = −2/27`. These are the ends of `|R| ≤ 2/27` on `Q = −1/3`. -/
theorem kasner_LRS_taub : kasnerShearR (1 : K) = 2 / 27 ∧ kasnerShearR (0 : K) = -2 / 27 := by
  unfold kasnerShearR kasner₁ kasner₂ kasner₃ kasnerDen
  constructor <;> norm_num

end Kasner

end Holonics.Geometry.KasnerShear
