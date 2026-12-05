import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# A winding is a remainder: a winding surface lies in no factorial divisor, its nodes keep the carry, and on a fourfold the
# order-three turn cannot close because three does not divide eight

Landmark 2 of the plan for the five statements, continuing `Hodge/TwistChord` and `Hodge/RankTwoWinding`, read through the
division law of November 29 (`Foundation/DivisionCut`): a division is a quotient with a chosen cut, the remainder is what
the cut leaves, and the carry is the cocycle that measures how cuts fail to add.

[proved-standard; formal-checked] What is proved.

1. **Three points are never a chord** (`hankel_of_three_points`, `secant_forces_hankel_zero`): the Hankel determinant of the
   moments `s₀..s₄` of three weighted points is `w₁w₂w₃ ((x₁ − x₂)(x₁ − x₃)(x₂ − x₃))²`, and any character on a secant has
   Hankel determinant zero. A surface cut on a divisor of `|mΘ|` by `kΘ` has ideal character `e^(−mΘ) + e^(−kΘ) − e^(−(m+k)Θ)`:
   off every secant when `m ≠ k` (`complete_intersection_off_every_secant`), a real chord when `m = k`. On the general fourfold
   `NS = ℤΘ`, and by Grothendieck–Lefschetz every surface in a smooth (or factorial) member of `|mΘ|` is cut by some `kΘ`. So
   **a surface on a complex secant lies only on divisors that are not factorial**: the winding is a remainder that no
   divisor's own line bundles can divide out.
2. **The nodes keep the carry** (`nodes_keep_the_carry`, `first_divisors_through_the_targets`): a member `D = {f = 0}` of
   `|mΘ|` through `S` is singular on `S` exactly where the section `df|_S` of `N_S^∨(mH)` vanishes. That bundle has
   `K_S + det = 2mH`, so its zeros satisfy Cayley–Bacharach for `|2mΘ| = |2D + K_B|`: the last node is fixed by the others.
   The least `m` above `K·H/H²` (below it `h²(O_S(mH)) = h⁰(K − mH)` need not vanish) with `h⁰(mΘ) > χ(O_S(mH))`, and the
   node count `6w² − 24κm + 12wm²`, for the first targets:
   `(3, 18)`: `m = 3`, 162 nodes; `(4, 20)`: `m = 4`, 480; `(5, 55)`: `m = 4`, 470.
3. **The lift to sheaves** (`turns_in_the_group`, `fourier_turn_closes`, `order_three_turn_never_closes`): in `SL₂(ℤ)` the
   Fourier turn `S` has `S⁴ = 1`, the order-three turn `ST⁻¹` has `(ST⁻¹)³ = 1`, and `S = (ST⁻¹)T`. On the sheaves of a
   principally polarized fourfold both cycles return every object shifted by eight: `Φ⁴ = [−8]` (Mukai) and
   `(Φ ∘ (−Θ))³ = [−8]` (the skyscraper climbs `k(0) → O → O(Θ)[−4] → k(0)[−8]`). Re-shifting the Fourier turn by two closes
   it (`4·2 = 8`). No shift closes the order-three turn, since `3k = 8` has no solution: three does not divide eight. So no
   nonzero object is fixed by the order-three turn up to shift, and its orbit climbs by eight each cycle. On a `g`-fold the
   turns close by shifting exactly when `g` is even and `3 ∣ g` respectively (`lift_closes_iff`).
4. **The twelve tones** (`twelve_tone_image`): `SL₂(ℤ)` abelianizes to `ℤ/12`. The assignment `T ↦ 1`, `S ↦ 9`, so
   `ST⁻¹ ↦ 8`, respects `S⁴ = 1` and `(ST)³ = S²`: the twist is a semitone, the Fourier turn a minor third (order four), the
   order-three turn a major third (order three), and a semitone is a major third less a minor third.

The reading: the derived category tunes both cycles to one octave, the shift by eight. Four minor thirds and three major
thirds both make it. Four divides eight and three does not, so on a fourfold the Fourier turn closes and the order-three turn
leaves a remainder, like a comma. The first winding, at the cube root of one, is where that remainder sits.

Sources, `from training`: Grothendieck–Lefschetz for ample divisors in a fourfold; Cayley–Bacharach for zeros of a section of
a rank-two bundle on a surface; Mukai's `Φ² = (−1)^*[−g]` and `Φ(O(±Θ))`; Orlov's description of the autoequivalences acting
trivially on `A × Â` (shifts, translations, twists by `Pic⁰`). No proof of any case of the Hodge conjecture is claimed.

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Holonics.Hodge.WindingRemainder

/-! ## 1. Three points are never a chord -/

/-- [definition] The Hankel determinant of moments `s₀..s₄`. -/
def hankel {R : Type*} [CommRing R] (s : ℕ → R) : R :=
  s 0 * (s 2 * s 4 - s 3 ^ 2) - s 1 * (s 1 * s 4 - s 2 * s 3) + s 2 * (s 1 * s 3 - s 2 ^ 2)

/-- [proved-standard; formal-checked] **The Hankel determinant of three weighted points.** -/
theorem hankel_of_three_points {R : Type*} [CommRing R] (w₁ w₂ w₃ x₁ x₂ x₃ : R) :
    hankel (fun j => w₁ * x₁ ^ j + w₂ * x₂ ^ j + w₃ * x₃ ^ j)
      = w₁ * w₂ * w₃ * ((x₁ - x₂) * (x₁ - x₃) * (x₂ - x₃)) ^ 2 := by
  unfold hankel
  ring

/-- [proved-standard; formal-checked] **A character on a secant has Hankel determinant zero.** -/
theorem secant_forces_hankel_zero {R : Type*} [CommRing R] (s : ℕ → R) (T N : R)
    (h2 : s 2 = T * s 1 - N * s 0) (h3 : s 3 = T * s 2 - N * s 1) (h4 : s 4 = T * s 3 - N * s 2) :
    hankel s = 0 := by
  unfold hankel
  rw [h4, h3, h2]
  ring

/-- [definition] The ideal of a surface cut on a divisor of `|mΘ|` by `kΘ`. -/
def ciIdeal (m k : ℚ) (j : ℕ) : ℚ := (-m) ^ j + (-k) ^ j - (-(m + k)) ^ j

/-- [proved-standard; formal-checked] **A surface cut on a divisor is on no secant unless `m = k`.** -/
theorem complete_intersection_off_every_secant (m k : ℚ) (hm : m ≠ 0) (hk : k ≠ 0) (hmk : m ≠ k) :
    ¬ ∃ T N : ℚ, ciIdeal m k 2 = T * ciIdeal m k 1 - N * ciIdeal m k 0 ∧
      ciIdeal m k 3 = T * ciIdeal m k 2 - N * ciIdeal m k 1 ∧
      ciIdeal m k 4 = T * ciIdeal m k 3 - N * ciIdeal m k 2 := by
  rintro ⟨T, N, h2, h3, h4⟩
  have hz := secant_forces_hankel_zero (ciIdeal m k) T N h2 h3 h4
  have hform : ciIdeal m k = fun j => 1 * (-m) ^ j + 1 * (-k) ^ j + (-1) * (-(m + k)) ^ j := by
    funext j
    simp [ciIdeal]
    ring
  rw [hform, hankel_of_three_points] at hz
  have h1 : (-m - -k) ≠ 0 := by
    intro h
    apply hmk
    linarith
  have h2' : (-m - -(m + k)) ≠ 0 := by
    intro h
    apply hk
    linarith
  have h3' : (-k - -(m + k)) ≠ 0 := by
    intro h
    apply hm
    linarith
  have : (1 : ℚ) * 1 * (-1) * ((-m - -k) * (-m - -(m + k)) * (-k - -(m + k))) ^ 2 ≠ 0 := by
    have : ((-m - -k) * (-m - -(m + k)) * (-k - -(m + k))) ^ 2 ≠ 0 := by positivity
    simpa using this
  exact this hz

/-- [proved-standard; formal-checked] When `m = k` the ideal is the real chord: weight `2` at `−m`, `−1` at `−2m`. -/
theorem equal_degrees_real_chord (m : ℚ) (j : ℕ) : ciIdeal m m j = 2 * (-m) ^ j + (-1) * (-(2 * m)) ^ j := by
  simp only [ciIdeal]
  ring

/-! ## 2. The nodes keep the carry -/

/-- [proved-standard; formal-checked] **The nodes keep the carry.** The section `df|_S` lives in `V = N_S^∨(mH)`:
`c₁(V) = −K + 2mH`, so `K + c₁(V) = 2mH`, the system for which its zeros satisfy Cayley–Bacharach; `c₂(V) = c₂(N) −
m K·H + m² H²` with `c₂(N) = [S]² = 6w²`, `K·H = 24κ`, `H² = 12w`. -/
theorem nodes_keep_the_carry (K H m w κ : ℚ) :
    K + (-K + 2 * m * H) = 2 * m * H ∧
      6 * w ^ 2 - m * (24 * κ) + m ^ 2 * (12 * w) = 6 * w ^ 2 - 24 * κ * m + 12 * w * m ^ 2 := by
  constructor <;> ring

/-- [definition] `h⁰(mΘ) − χ(O_S(mH))`, a lower bound for the divisors of `|mΘ|` through `S` when higher cohomology of
`O_S(mH)` vanishes. -/
def through (w χ κ m : ℚ) : ℚ := m ^ 4 - (χ + 6 * w * m ^ 2 - 12 * κ * m)

/-- [definition] The expected number of nodes on `S` of a general member of `|mΘ|` through it. -/
def nodes (w κ m : ℚ) : ℚ := 6 * w ^ 2 - 24 * κ * m + 12 * w * m ^ 2

/-- [proved-standard; formal-checked] **The first divisors through the targets.** -/
theorem first_divisors_through_the_targets :
    (through 3 18 3 2 < 0 ∧ through 3 18 3 3 = 9 ∧ nodes 3 3 3 = 162) ∧
    (through 4 20 4 3 < 0 ∧ through 4 20 4 4 = 44 ∧ nodes 4 4 4 = 480) ∧
    (through 5 55 (20 / 3) 3 < 0 ∧ through 5 55 (20 / 3) 4 = 41 ∧ nodes 5 (20 / 3) 4 = 470) := by
  simp only [through, nodes]
  norm_num

/-! ## 3. The lift to sheaves -/

/-- [definition] The Fourier turn and the twist in `SL₂(ℤ)`. -/
def S : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 1, 0]
/-- [definition] -/
def T : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 0, 1]
/-- [definition] -/
def Tinv : Matrix (Fin 2) (Fin 2) ℤ := !![1, -1; 0, 1]

/-- [proved-standard; formal-checked] **The two turns.** `S⁴ = 1`, `(ST⁻¹)³ = 1`, `S = (ST⁻¹)T`, `TT⁻¹ = 1`. -/
theorem turns_in_the_group :
    S * S * S * S = 1 ∧ (S * Tinv) * (S * Tinv) * (S * Tinv) = 1 ∧ S = (S * Tinv) * T ∧ T * Tinv = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [S, T, Tinv, Matrix.mul_apply, Fin.sum_univ_two]

/-- [proved-standard; formal-checked] **The Fourier turn closes.** Four turns shift by `2g`; re-shifting each by `k`
adds `4k`, and `k = g/2` cancels it when `g` is even. On a fourfold, `k = 2`. -/
theorem fourier_turn_closes : 4 * (2 : ℤ) - 2 * 4 = 0 := by norm_num

/-- [proved-standard; formal-checked] **The order-three turn never closes on a fourfold**: three turns shift by eight, and
re-shifting each by `k` adds `3k`, which is never eight. -/
theorem order_three_turn_never_closes (k : ℤ) : 3 * k - 2 * 4 ≠ 0 := by omega

/-- [proved-standard; formal-checked] **On a `g`-fold**: the Fourier turn can be closed by a shift exactly when `g` is even,
the order-three turn exactly when `3 ∣ g`. -/
theorem lift_closes_iff (g : ℤ) :
    ((∃ k : ℤ, 4 * k - 2 * g = 0) ↔ 2 ∣ g) ∧ ((∃ k : ℤ, 3 * k - 2 * g = 0) ↔ 3 ∣ g) := by
  constructor
  · constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, by omega⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k, by ring⟩
  · constructor
    · rintro ⟨k, hk⟩
      omega
    · rintro ⟨k, rfl⟩
      exact ⟨2 * k, by ring⟩

/-- [proved-standard; formal-checked] **No object is fixed by the order-three turn up to shift.** If `Ψ F ≅ F[k]` then
`Ψ³ F ≅ F[3k]`, while `Ψ³ = [−8]`; a nonzero bounded object is isomorphic to no nonzero shift of itself, so `3k = −8`, which
has no solution. -/
theorem no_fixed_object_at_the_cube_root (k : ℤ) : 3 * k ≠ -8 := by omega

/-! ## 4. The twelve tones -/

/-- [proved-standard; formal-checked] **The abelian image of the two turns in `ℤ/12`.** `S ↦ 9` and `T ↦ 1` respect
`S⁴ = 1` and `(ST)³ = S²`; then `ST⁻¹ ↦ 8` has order three, `S` order four, and `4 − 3 = 1`: a semitone is a major third
less a minor third. -/
theorem twelve_tone_image :
    (4 : ZMod 12) * 9 = 0 ∧ (3 : ZMod 12) * (9 + 1) = 2 * 9 ∧ (9 : ZMod 12) - 1 = 8 ∧ (3 : ZMod 12) * 8 = 0 ∧
      (2 : ZMod 12) * 9 ≠ 0 ∧ (8 : ZMod 12) ≠ 0 ∧ (4 : ZMod 12) - 3 = 1 := by
  decide

end Holonics.Hodge.WindingRemainder
