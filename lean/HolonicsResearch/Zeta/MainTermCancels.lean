import Mathlib

/-!
# One main term bounded from both sides cancels unread, and a gain once a step inside an allowance linear in the scale squares to the scale

[proved-standard] The source is the record of December 5
(`research/records/2026-12-05_A_SUM_OVER_EVERY_LABELING_IS_HELD_AS_ONE_ROW_A_WIRE_ON_A_TREE_OF_CONTACTS_A_GRID_HAS_NO_SHORT_SUM_AND_A_GAIN_ONCE_A_STEP_AGAINST_A_COST_ONCE_A_PAIR_STOPS_AT_THE_SQUARE_ROOT.md`,
§5), which reads M. Rubinstein's outline (version 1.5, November 27, 2026) of the shortened Lean proof of the Riemann
hypothesis (L. Sernau and collaborators, November 25, 2026, after L. Alpöge with Claude, November 20). The outline
derives the bound on the prime sum's remainder from three theorems of the Lean development, which it names A, B and C
and does not prove. This module holds that derivation with A, B and C as hypotheses: the part of the argument that is
arithmetic of inequalities, set apart from the part that is the proof.

What is proved.

1. **The main term cancels unread** (`main_term_cancels`). An upper bound `c = n(h − μ + E)` (Hadamard's inequality
   on short forms, A and B) and a lower bound `D(h − 3E) ≤ c + 2δ` (integral forms are long, C), both relative to one
   term `h ≥ 0`, with `D/2 ≤ n ≤ D`, give `μ ≤ 7E + 4δ/D`. The value of `h` enters nowhere: only its sign and the
   count `n ≤ D`. Here `μ = m·rem`, the remainder taken once a lift.
2. **From the main inequality to the remainder at one scale** (`remainder_le_of_main_inequality`). With the two-scale
   identity `rem = a(B₀(R − R′) + A₀R₁)` as hypothesis, `f = A₀φ`, `A₀ ≤ B₀L` and `m·rem ≤ faL⁵`:
   `R ≤ φL⁶/m + |R′| + L|R₁|`.
3. **The exponent one half is the chain's length** (`sq_mul_le_of_chain`). If a nonnegative remainder taken `m` times
   fits an allowance, `R·m ≤ Λ`, and the chain is as long as the scale's root, `x ≤ m²`, then `R²·x ≤ Λ²`. No root is
   taken: the statement is between squares.
4. **A bound at one place is no bound** (`unit_small_at_one_place`): in `ℤ[√2]`, `(1 − √2)(1 + √2) = −1`. A number
   small at one place is large at the other, and the two multiply to a unit; the comparison of divisibility with size
   needs every place.

Limits. Theorems A, B and C are hypotheses here, as are the two-scale identity and every analytic step (Landau's
one-sided criterion, the zero-density choice of the field). Nothing in this module is the Riemann hypothesis or any
statement about zeros; `Zeta/Statement` holds the tree's statement, and the archives were not compiled in this tree.
The outline's own grades are kept: its deduction of (M) from A, B and C is "proved here" in the outline and proved
here.

The computational object is the helical pair interaction: the comparison is a ratio of two readings of one family
against a common term (the loss as `log R`), a lift is a pair contact repeated along a chain, and the chain's length is
a count on its clock. Of the winding guide's six general objects this touches the tower thread (the chain of lifts);
the helix, the pair, faces and placement, cell holonomy and the tube stay attached.

Consumers: atlas `rh.main-term-cancels-unread`, `rh.root-is-the-chains-length`; `Mathematics/PlaceComplex` holds
Chebyshev's comparison of divisibility with size (`choose_le_pow_primes`) and `Geometry/PlaceLedger` the product
formula over `ℚ`.

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Holonics.Zeta.MainTermCancels

section Deduction

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- [proved-standard] **The main term cancels unread.** From `c = n(h − μ + E)` and `D(h − 3E) ≤ c + 2δ` with
`D/2 ≤ n ≤ D` and `0 ≤ h`: `μ ≤ 7E + 4δ/D`. -/
theorem main_term_cancels {n D h μ E c δ : K}
    (hD : 0 < D) (hnD : n ≤ D) (hn : D / 2 ≤ n) (hh : 0 ≤ h) (hE : 0 ≤ E) (hδ : 0 ≤ δ)
    (hupper : c = n * (h - μ + E)) (hlower : D * (h - 3 * E) ≤ c + 2 * δ) :
    μ ≤ 7 * E + 4 * δ / D := by
  have hnpos : 0 < n := lt_of_lt_of_le (half_pos hD) hn
  have h2n : 0 ≤ 2 * n - D := by linarith
  rw [hupper] at hlower
  have h1 : n * μ ≤ (3 * D + n) * E + 2 * δ := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hnD) hh]
  have h2 : (3 * D + n) * E ≤ 7 * n * E := by
    nlinarith [mul_nonneg h2n hE]
  have h3 : 2 * δ ≤ n * (4 * δ / D) := by
    have e : n * (4 * δ / D) = 4 * δ * n / D := by ring
    rw [e, le_div_iff₀ hD]
    nlinarith [mul_nonneg hδ h2n]
  have h4 : n * μ ≤ n * (7 * E + 4 * δ / D) := by
    calc n * μ ≤ (3 * D + n) * E + 2 * δ := h1
      _ ≤ 7 * n * E + n * (4 * δ / D) := add_le_add h2 h3
      _ = n * (7 * E + 4 * δ / D) := by ring
  exact le_of_mul_le_mul_left h4 hnpos

/-- [proved-standard] **From the main inequality to the remainder at one scale.** With the two-scale identity
`rem = a(B₀(R − R′) + A₀R₁)`, `f = A₀φ`, `A₀ ≤ B₀L` and `m·rem ≤ faL⁵`: `R ≤ φL⁶/m + |R′| + L|R₁|`. -/
theorem remainder_le_of_main_inequality {a B₀ A₀ φ L m f R R' R₁ rem : K}
    (ha : 0 < a) (hB : 0 < B₀) (hA : 0 ≤ A₀) (hm : 0 < m) (hL : 0 ≤ L) (hφ : 0 ≤ φ)
    (hf : f = A₀ * φ) (hAB : A₀ ≤ B₀ * L)
    (htwo : rem = a * (B₀ * (R - R') + A₀ * R₁))
    (hM : m * rem ≤ f * a * L ^ 5) :
    R ≤ φ * L ^ 6 / m + |R'| + L * |R₁| := by
  have h1 : m * (B₀ * (R - R') + A₀ * R₁) ≤ A₀ * φ * L ^ 5 := by
    have h := hM
    rw [htwo, hf] at h
    have e1 : m * (a * (B₀ * (R - R') + A₀ * R₁)) = a * (m * (B₀ * (R - R') + A₀ * R₁)) := by ring
    have e2 : A₀ * φ * a * L ^ 5 = a * (A₀ * φ * L ^ 5) := by ring
    rw [e1, e2] at h
    exact le_of_mul_le_mul_left h ha
  have hL5 : 0 ≤ φ * L ^ 5 := mul_nonneg hφ (pow_nonneg hL 5)
  have h2 : A₀ * φ * L ^ 5 ≤ B₀ * φ * L ^ 6 := by
    calc A₀ * φ * L ^ 5 = A₀ * (φ * L ^ 5) := by ring
      _ ≤ B₀ * L * (φ * L ^ 5) := mul_le_mul_of_nonneg_right hAB hL5
      _ = B₀ * φ * L ^ 6 := by ring
  have h3 : -(A₀ * R₁) ≤ B₀ * L * |R₁| := by
    have h31 : A₀ * (-R₁) ≤ A₀ * |R₁| := mul_le_mul_of_nonneg_left (neg_le_abs R₁) hA
    have h32 : A₀ * |R₁| ≤ B₀ * L * |R₁| := mul_le_mul_of_nonneg_right hAB (abs_nonneg R₁)
    linarith
  have h4 : m * B₀ * (R - R') ≤ m * B₀ * (φ * L ^ 6 / m + L * |R₁|) := by
    have e : m * B₀ * (φ * L ^ 6 / m + L * |R₁|) = B₀ * φ * L ^ 6 + m * (B₀ * L * |R₁|) := by
      field_simp
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left h3 hm.le]
  have h5 : R - R' ≤ φ * L ^ 6 / m + L * |R₁| := le_of_mul_le_mul_left h4 (mul_pos hm hB)
  linarith [le_abs_self R']

/-- [proved-standard] **The exponent one half is the chain's length.** A nonnegative remainder taken `m` times inside
an allowance `Λ`, on a chain with `x ≤ m²`, satisfies `R²·x ≤ Λ²`. -/
theorem sq_mul_le_of_chain {R m x Λ : K} (hR : 0 ≤ R) (hm : 0 ≤ m) (hxm : x ≤ m ^ 2) (h : R * m ≤ Λ) :
    R ^ 2 * x ≤ Λ ^ 2 := by
  calc R ^ 2 * x ≤ R ^ 2 * m ^ 2 := mul_le_mul_of_nonneg_left hxm (sq_nonneg R)
    _ = (R * m) ^ 2 := by ring
    _ ≤ Λ ^ 2 := pow_le_pow_left₀ (mul_nonneg hR hm) h 2

/-- [proved-standard] **A gain linear in a chain's length against a cost quadratic in it is at most the square of the
gain over four times the cost**, whatever the length: `gm − cm² ≤ g²/(4c)`. -/
theorem linear_gain_quadratic_cost {g c m : K} (hc : 0 < c) : g * m - c * m ^ 2 ≤ g ^ 2 / (4 * c) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (g - 2 * c * m)]

end Deduction

/-- [proved-standard] **A bound at one place is no bound:** in `ℤ[√2]` the number `1 − √2`, of absolute value below
one at one real place, multiplies with its conjugate `1 + √2` to `−1`. -/
theorem unit_small_at_one_place : (⟨1, -1⟩ : ℤ√2) * ⟨1, 1⟩ = -1 := by
  decide

end Holonics.Zeta.MainTermCancels
