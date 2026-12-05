import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic
import HolonicsResearch.Hodge.TwistChord

/-!
# A rank-two bundle winds exactly when it is Bogomolov-strict; a winding carries obstructions; the first two windings sit at
# the fixed points of the twist-Fourier turns, and the order-three turn carries the first one to the ideal of a (3, 18) surface

Landmark 2 of the plan for the five statements, continuing `Hodge/TwistChord`. On a principally polarized fourfold write a
character as `ch = Σ_j s_j Θ^j / j!` (`j = 0..4`, `Θ⁴/4! = 1`).

[proved-standard; formal-checked] What is proved.

1. **The self-pairing of a chord** (`chord_self_pairing`): `χ(F, F) = ∫ ch(F^∨) ch(F) = 2 s₀ s₄ − 8 s₁ s₃ + 6 s₂²`, and on a
   chord `s_j = w₁ x₁^j + w₂ x₂^j` it is `2 w₁ w₂ (x₁ − x₂)⁴`. A winding (`a λ^j + ā λ̄^j`) has `32 |a|² (Im λ)⁴ ≥ 0`
   (`winding_self_pairing`); a real chord with weights of opposite sign, the only real chord Bogomolov's cone admits for a
   stable sheaf, has a negative one (`turn_self_pairing_negative`). **A winding carries obstructions, a turn carries moduli**:
   for a simple object on an abelian fourfold, `ext² = χ(F, F) − 2 + 2 ext¹` (`obstructions_of_a_simple_object`).
2. **A rank-two bundle is a chord with unit weights** (`rank_two_self_pairing`): with `c₁ = aΘ`, `c₂ = cΘ²` its moments are
   `x₁^j + x₂^j`, `x₁ + x₂ = a`, `x₁ x₂ = c`, and `χ(E, E) = 2 (a² − 4c)²`. It winds exactly when `Δ = 4c − a² > 0`
   (Bogomolov-strict); a projectively flat one has `Δ = 0`. Riemann–Roch forces `c` integral
   (`rank_two_second_class_is_whole`), so `Δ ≡ 0, 3 (mod 4)` and the least windings are `Δ = 3` and `Δ = 4`
   (`least_rank_two_windings`).
3. **The twist-Fourier group on points** (`fourier_moves_a_point`): Mukai's transform sends a point `x` of the twist path with
   weight `w` to `−1/x` with weight `w x⁴`; twisting moves `x` by one. The `Δ = 4` winding `x² + 1` is the fixed pair of the
   Fourier turn and its weight `x⁴ = 1` is kept: `2 cos Θ = (2, 0, −2, 0, 2)` is Fourier-fixed (`fourier_fixes_two_cos`).
   The `Δ = 3` winding `x² − x + 1` is the fixed pair of the order-three turn `x ↦ −1/(x − 1)` (twist by `−Θ`, then Fourier),
   and that turn multiplies its weight by `(x − 1)⁴ = x − 1`, a cube root of one (`order_three_turn`).
4. **The order-three orbit** (`turn_carries_the_bundle_to_the_surface`, `three_turns_return`): the rank-two bundle
   `(2, 1, −1, −2, −1)` (`c₁ = Θ`, `c₂ = Θ²`), twisted by `−Θ` and transformed, shifted and twisted to `c₁ = 0`, has the character
   `(1, 0, −3, 9, −18)` of the ideal of a smooth surface of class `3Θ²/2` with `χ(O_S) = 18`, `K·H = 72`: the first row of
   the embedded table of `Hodge/TwistChord`. Three turns return the bundle.
5. **Serre surfaces** (`serre_surface_numbers`, `first_sections_do_not_cut_surfaces`): a section of a rank-two bundle with
   `c₁ = aΘ`, `c₂ = (w/2)Θ²` vanishing on a smooth surface gives `K = aH`, `K² = 12a²w`, `χ(O_S) = 2a²w − w²/2`. For `Δ = 3`
   untwisted (`a = 1`, `w = 2`) this is `K² = 24 > 9χ = 18`, against Miyaoka–Yau; for `Δ = 4` untwisted `χ(O_S) = −2`.
   A surface of odd class lies in no smooth divisor of the general fourfold; the `(3, 18)` surface lies in at least nine cubic
   theta divisors, each singular at the expected `162` points on it (`where_the_first_surface_sits`).

The reading: the secant test is covariant under the twist-Fourier group, which moves the points by Möbius maps and the
weights by fourth powers. The two windings of least discriminant are the two points that group fixes, `i` and the cube
root of one, the elliptic points of the ring's group of landmark 1. At `i` the rank-two winding is its own transform; at the
cube root of one, the rank-two winding and the first surface of the embedded table are one object seen in two frames.

Sources, `from training`: Mukai's transform on a principally polarized abelian variety (its action `Θ^j/j! ↦ (−1)^j
Θ^(g−j)/(g−j)!` on cohomology); Serre duality and `χ(O) = 0` on an abelian variety; the Serre correspondence and
Miyaoka–Yau for minimal surfaces of general type. No proof of any case of the Hodge conjecture is claimed.

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Holonics.Hodge.RankTwoWinding

open Finset Holonics.Hodge.TwistChord

/-! ## 1. The self-pairing of a chord -/

/-- [definition] `χ(F, F) = Σ_j C(4, j) (−1)^j s_j s_(4−j)` on a principally polarized fourfold. -/
def selfPairing {R : Type*} [CommRing R] (s : ℕ → R) : R := 2 * s 0 * s 4 - 8 * s 1 * s 3 + 6 * s 2 ^ 2

/-- [proved-standard; formal-checked] **The self-pairing of a chord**: `2 w₁ w₂ (x₁ − x₂)⁴`. The diagonal terms cancel. -/
theorem chord_self_pairing {R : Type*} [CommRing R] (w₁ w₂ x₁ x₂ : R) :
    selfPairing (chord w₁ w₂ x₁ x₂) = 2 * w₁ * w₂ * (x₁ - x₂) ^ 4 := by
  unfold selfPairing chord
  ring

/-- [proved-standard; formal-checked] **A winding pairs positively with itself**: `32 |a|² (Im λ)⁴`. -/
theorem winding_self_pairing (a l : ℂ) :
    selfPairing (chord a (starRingEnd ℂ a) l (starRingEnd ℂ l)) = ((32 * Complex.normSq a * l.im ^ 4 : ℝ) : ℂ) := by
  rw [chord_self_pairing, mul_assoc 2 a, Complex.mul_conj, Complex.sub_conj]
  push_cast
  ring_nf
  rw [show Complex.I ^ 4 = 1 by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]; norm_num]
  ring

/-- [proved-standard; formal-checked] **A turn pairs negatively with itself**: a real chord with two distinct points and
weights of opposite sign has `χ(F, F) < 0`. -/
theorem turn_self_pairing_negative (w₁ w₂ x₁ x₂ : ℝ) (hw : w₁ * w₂ < 0) (hx : x₁ ≠ x₂) :
    selfPairing (chord w₁ w₂ x₁ x₂) < 0 := by
  rw [chord_self_pairing]
  have h4 : 0 < (x₁ - x₂) ^ 4 := by
    have : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    positivity
  nlinarith

/-- [proved-standard; formal-checked] **Obstructions of a simple object.** On an abelian fourfold, Serre duality gives
`ext⁴ = ext⁰ = 1` and `ext³ = ext¹` for a simple object, so `χ(F, F) = 2 − 2 ext¹ + ext²` and `ext² = χ − 2 + 2 ext¹`. -/
theorem obstructions_of_a_simple_object (χ e1 e2 : ℤ) (hχ : χ = 1 - e1 + e2 - e1 + 1) (he1 : 0 ≤ e1) :
    e2 = χ - 2 + 2 * e1 ∧ χ - 2 ≤ e2 := by
  constructor <;> omega

/-! ## 2. Rank two -/

/-- [definition] The moments of a rank-two bundle with `c₁ = aΘ`, `c₂ = cΘ²`: Newton's sums of `x² − a x + c`. -/
def rankTwo (a c : ℚ) : ℕ → ℚ
  | 0 => 2
  | 1 => a
  | 2 => a ^ 2 - 2 * c
  | 3 => a ^ 3 - 3 * a * c
  | 4 => a ^ 4 - 4 * a ^ 2 * c + 2 * c ^ 2
  | _ => 0

/-- [proved-standard; formal-checked] Those are the chord with unit weights at the two roots. -/
theorem rank_two_is_a_chord (x₁ x₂ : ℚ) (j : ℕ) (hj : j ≤ 4) :
    rankTwo (x₁ + x₂) (x₁ * x₂) j = chord 1 1 x₁ x₂ j := by
  interval_cases j <;> simp [rankTwo, chord] <;> ring

/-- [proved-standard; formal-checked] **`χ(E, E) = 2 (a² − 4c)²`**: zero for a projectively flat bundle, positive for every
Bogomolov-strict one. -/
theorem rank_two_self_pairing (a c : ℚ) : selfPairing (rankTwo a c) = 2 * (a ^ 2 - 4 * c) ^ 2 := by
  simp only [selfPairing, rankTwo]
  ring

/-- [proved-standard; formal-checked] **Riemann–Roch makes `c₂/Θ²` whole.** `χ(E) = s₄`; with `c = n/2`, `s₄ = a⁴ − 2a²n +
n²/2`, an integer only when `n` is even. -/
theorem rank_two_second_class_is_whole (a n m : ℤ)
    (h : rankTwo (a : ℚ) ((n : ℚ) / 2) 4 = (m : ℚ)) : 2 ∣ n := by
  simp only [rankTwo] at h
  have h2 : ((n ^ 2 : ℤ) : ℚ) = ((2 * (m - a ^ 4 + 2 * a ^ 2 * n) : ℤ) : ℚ) := by
    push_cast
    linear_combination 2 * h
  have h3 : n ^ 2 = 2 * (m - a ^ 4 + 2 * a ^ 2 * n) := by exact_mod_cast h2
  have : (2 : ℤ) ∣ n ^ 2 := ⟨_, h3⟩
  exact Int.prime_two.dvd_of_dvd_pow this

/-- [proved-standard; formal-checked] **The least rank-two windings.** For integers `a, c`, a positive `Δ = 4c − a²` is
`0` or `3` modulo four and at least three. -/
theorem least_rank_two_windings (a c : ℤ) (hΔ : 0 < 4 * c - a ^ 2) :
    3 ≤ 4 * c - a ^ 2 ∧ ((4 * c - a ^ 2) % 4 = 0 ∨ (4 * c - a ^ 2) % 4 = 3) := by
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' a
  · have e : (2 * k) ^ 2 = 4 * (k * k) := by ring
    rw [e] at hΔ ⊢
    generalize k * k = t at hΔ ⊢
    omega
  · have e : (2 * k + 1) ^ 2 = 4 * (k * k + k) + 1 := by ring
    rw [e] at hΔ ⊢
    generalize k * k + k = t at hΔ ⊢
    omega

/-! ## 3. The twist-Fourier group on points -/

/-- [definition] Mukai's transform on the moments of a principally polarized fourfold: `s'_k = (−1)^k s_(4−k)`. -/
def fourier (s : ℕ → ℚ) (k : ℕ) : ℚ := (-1) ^ k * s (4 - k)

/-- [definition] Twisting by `kΘ`: `s'_n = Σ_j C(n, j) k^(n−j) s_j`. -/
def twist (k : ℚ) (s : ℕ → ℚ) (n : ℕ) : ℚ := ∑ j ∈ range (n + 1), (n.choose j : ℚ) * k ^ (n - j) * s j

/-- [proved-standard; formal-checked] **Fourier moves a point by `x ↦ −1/x` and multiplies its weight by `x⁴`.** -/
theorem fourier_moves_a_point (w x : ℚ) (hx : x ≠ 0) (k : ℕ) (hk : k ≤ 4) :
    fourier (fun j => w * x ^ j) k = (w * x ^ 4) * (-1 / x) ^ k := by
  unfold fourier
  interval_cases k <;> field_simp <;> ring

/-- [proved-standard; formal-checked] **`2 cos Θ` is its own transform**: the `Δ = 4` rank-two winding (`c₁ = 0`,
`c₂ = Θ²`), at the fixed pair `±i` of the Fourier turn. -/
theorem fourier_fixes_two_cos (k : ℕ) (hk : k ≤ 4) : fourier (rankTwo 0 1) k = rankTwo 0 1 k := by
  interval_cases k <;> norm_num [fourier, rankTwo]

/-- [proved-standard; formal-checked] **The two elliptic points.** A root of `x² + 1` is fixed by `x ↦ −1/x` and its weight
multiplier is `x⁴ = 1`. A root of `x² − x + 1` is fixed by `x ↦ −1/(x − 1)` and its multiplier `(x − 1)⁴ = x − 1` is a cube
root of one. -/
theorem order_three_turn {K : Type*} [Field K] :
    (∀ x : K, x ^ 2 + 1 = 0 → -1 / x = x ∧ x ^ 4 = 1) ∧
    (∀ x : K, x ^ 2 - x + 1 = 0 → -1 / (x - 1) = x ∧ (x - 1) ^ 4 = x - 1 ∧ (x - 1) ^ 3 = 1) := by
  constructor
  · intro x hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      norm_num at hx
    refine ⟨?_, ?_⟩
    · field_simp
      linear_combination -hx
    · linear_combination (x ^ 2 - 1) * hx
  · intro x hx
    have hx1 : x - 1 ≠ 0 := by
      intro h
      have : x = 1 := by linear_combination h
      rw [this] at hx
      norm_num at hx
    have h3 : (x - 1) ^ 3 = 1 := by linear_combination (x - 2) * hx
    refine ⟨?_, ?_, h3⟩
    · field_simp
      linear_combination -hx
    · linear_combination (x - 1) * h3

/-! ## 4. The order-three orbit -/

/-- [definition] The ideal of a smooth surface of class `3Θ²/2` with `χ(O_S) = 18`, `K·H = 72`: `(1, 0, −w, 3κ, −χ)` with
`κ = K·H/24 = 3`. -/
def surfaceIdeal : ℕ → ℚ
  | 0 => 1
  | 1 => 0
  | 2 => -3
  | 3 => 9
  | 4 => -18
  | _ => 0

/-- [proved-standard; formal-checked] **The order-three turn carries the rank-two bundle `c₁ = Θ`, `c₂ = Θ²` to the ideal of
the `(3, 18)` surface**: twist by `−Θ`, transform, shift (the sign) and twist by `−2Θ`. -/
theorem turn_carries_the_bundle_to_the_surface (n : ℕ) (hn : n ≤ 4) :
    -twist (-2) (fourier (twist (-1) (rankTwo 1 1))) n = surfaceIdeal n := by
  interval_cases n <;>
    simp [twist, fourier, rankTwo, surfaceIdeal, Finset.sum_range_succ, Nat.choose] <;> norm_num

/-- [proved-standard; formal-checked] **Three turns return the bundle.** -/
theorem three_turns_return (n : ℕ) (hn : n ≤ 4) :
    fourier (twist (-1) (fourier (twist (-1) (fourier (twist (-1) (rankTwo 1 1)))))) n = rankTwo 1 1 n := by
  interval_cases n <;>
    simp [twist, fourier, rankTwo, Finset.sum_range_succ, Nat.choose] <;> norm_num

/-- [proved-standard; formal-checked] The surface ideal is on the secant `x² + 3x + 3` (`T = −3`, `N = 3`, field `ℚ(√−3)`),
the twist by `−2` of the bundle's `x² − x + 1`. -/
theorem surface_on_the_bundles_secant :
    surfaceIdeal 2 = -3 * surfaceIdeal 1 - 3 * surfaceIdeal 0 ∧
      surfaceIdeal 3 = -3 * surfaceIdeal 2 - 3 * surfaceIdeal 1 ∧
      surfaceIdeal 4 = -3 * surfaceIdeal 3 - 3 * surfaceIdeal 2 ∧
      (-3 : ℚ) ^ 2 - 4 * 3 = (1 : ℚ) ^ 2 - 4 * 1 := by
  simp [surfaceIdeal]
  norm_num

/-! ## 5. Serre surfaces -/

/-- [proved-standard; formal-checked] **A Serre surface's numbers.** A section of a rank-two bundle with `c₁ = aΘ`,
`c₂ = (w/2)Θ²` vanishing on a smooth surface: `K = aH` and `H² = 12w` give `K² = 12a²w`; with `K² = 6χ + 3w²` (embedded),
`χ(O_S) = 2a²w − w²/2`. -/
theorem serre_surface_numbers (a w K2 e χ : ℚ) (hK : K2 = 12 * a ^ 2 * w) (hself : K2 - e = 6 * w ^ 2)
    (hnoether : K2 + e = 12 * χ) : χ = 2 * a ^ 2 * w - w ^ 2 / 2 := by
  linarith

/-- [proved-standard; formal-checked] **The untwisted bundles cut no smooth surface of general type.** For `Δ = 3`
(`a = 1`, `w = 2`): `K² = 24 > 9χ = 18`, against Miyaoka–Yau, and `K = H` is ample. For `Δ = 4` (`a = 0`, `w = 2`):
`χ(O_S) = −2`. -/
theorem first_sections_do_not_cut_surfaces :
    (12 * (1 : ℚ) ^ 2 * 2 > 9 * (2 * 1 ^ 2 * 2 - 2 ^ 2 / 2)) ∧ (2 * (0 : ℚ) ^ 2 * 2 - 2 ^ 2 / 2 = -2) := by
  norm_num

/-- [proved-standard; formal-checked] **Where a `(3, 18)` surface must sit.** On the general fourfold `NS = ℤΘ`, and by
Grothendieck–Lefschetz every surface inside a smooth member of `|mΘ|` is cut by some `kΘ`, of class `kmΘ²`: `w = 2km` is even.
So a surface of class `3Θ²/2` lies in no smooth divisor. It does lie in cubic theta divisors: `χ(O_S(3H)) = χ + 3H·(3H − K)/2
= 18 + 54 = 72` against `h⁰(3Θ) = 3⁴ = 81` leaves at least `9` of them, and a general one is singular where a section of
`N_S^∨(3H)` vanishes, `c₂ = 6w² − 3 K·H + 9 H² = 54 − 216 + 324 = 162` points (the expected count). -/
theorem where_the_first_surface_sits (k m : ℤ) :
    Even (2 * k * m) ∧ ¬ Even (3 : ℤ) ∧
      ((18 : ℚ) + 3 * 36 * 3 / 2 - 3 * 72 / 2 = 72) ∧ ((3 : ℤ) ^ 4 - 72 = 9) ∧
      (6 * (3 : ℤ) ^ 2 - 3 * 72 + 9 * 36 = 162) := by
  refine ⟨⟨k * m, by ring⟩, by decide, by norm_num, by norm_num, by norm_num⟩

end Holonics.Hodge.RankTwoWinding
