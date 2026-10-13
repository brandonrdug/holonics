import Mathlib.Tactic

/-!
# The comma: a helix of fifths never closes on its octaves, and its remainders are exact

[proved-derived; formal-checked] October 5
([record](../../../research/records/2026-10-05_THE_GHOST_LIVES_IN_THE_GAP_THE_JOINTS_OF_THE_LENS.md) §J3–J4).
Stack fifths `3 : 2` against octaves `2 : 1`. A stack of `m ≥ 1` fifths lands on a whole number of
octaves exactly when `3ᵐ = 2ᵏ`, which never happens: `3ᵐ` is odd and greater than one, `2ᵏ` is
one or even (`three_pow_ne_two_pow`). Factorization forbids the closure, so the helix of fifths
carries a remainder at every turn; its near-returns are the convergents of `log₂ 3`
(`Aeon/Clock/Lock`, the three-distance row of the atlas) and its remainders are the commas.

The remainders, carried exactly as ratios of factored integers:

```text
fourth = tone² · leimma        4 : 3 = (9 : 8)² · (2⁸ : 3⁵)            (timaeus_fourth)
apotome / leimma = comma       (3⁷ : 2¹¹) / (2⁸ : 3⁵) = 3¹² : 2¹⁹       (apotome_div_leimma)
comma                          (3 : 2)¹² / 2⁷ = 3¹² : 2¹⁹ = 531441 : 524288 (pythagorean_comma)
comma / syntonic = schisma     (3¹² : 2¹⁹) / (3⁴ : 2⁴·5) = 3⁸·5 : 2¹⁵   (comma_div_syntonic)
```

The leimma is the Timaeus's remainder (35b–36b): the World-Soul's fourths are filled with tones
and what is left is `256 : 243`. The comma is the difference of the two gap lengths of twelve
fifths, and the schisma is the remainder of one comma by another: the remainders compose their own
pattern of openings, recursively, as the Euclidean algorithm does on a remainder.
-/

namespace Holonics.Mathematics.Comma

/-- [proved-derived; formal-checked] **No stack of fifths closes on a whole number of octaves:**
`3ᵐ ≠ 2ᵏ` for every `m ≥ 1`. -/
theorem three_pow_ne_two_pow {m : ℕ} (hm : 0 < m) (k : ℕ) : 3 ^ m ≠ 2 ^ k := by
  intro h
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : 1 < 3 ^ m := Nat.one_lt_pow hm.ne' (by norm_num)
    rw [h, pow_zero] at this
    exact lt_irrefl 1 this
  · have hodd : Odd (3 ^ m) := Odd.pow (by decide)
    have heven : Even (2 ^ k) := Nat.even_pow.mpr ⟨even_two, hk.ne'⟩
    rw [h] at hodd
    exact Nat.not_even_iff_odd.mpr hodd heven

/-- [proved-standard; formal-checked] **The Timaeus's fourth:** two tones and the leimma,
`4 : 3 = (9 : 8)² · (2⁸ : 3⁵)`. -/
theorem timaeus_fourth : ((9 : ℚ) / 8) ^ 2 * (2 ^ 8 / 3 ^ 5) = 4 / 3 := by norm_num

/-- [proved-standard; formal-checked] **The comma is the apotome less the leimma:**
`(3⁷ : 2¹¹) / (2⁸ : 3⁵) = 3¹² : 2¹⁹`. -/
theorem apotome_div_leimma :
    ((3 : ℚ) ^ 7 / 2 ^ 11) / (2 ^ 8 / 3 ^ 5) = 3 ^ 12 / 2 ^ 19 := by norm_num

/-- [proved-standard; formal-checked] **The Pythagorean comma:** twelve fifths over seven octaves,
`(3 : 2)¹² / 2⁷ = 3¹² : 2¹⁹ = 531441 : 524288`. -/
theorem pythagorean_comma :
    ((3 : ℚ) / 2) ^ 12 / 2 ^ 7 = 3 ^ 12 / 2 ^ 19 ∧ (3 : ℚ) ^ 12 / 2 ^ 19 = 531441 / 524288 := by
  constructor <;> norm_num

/-- [proved-standard; formal-checked] **A comma of commas:** the Pythagorean comma by the syntonic
`81 : 80 = 3⁴ : 2⁴·5` leaves the schisma `3⁸·5 : 2¹⁵ = 32805 : 32768`. -/
theorem comma_div_syntonic :
    ((3 : ℚ) ^ 12 / 2 ^ 19) / (3 ^ 4 / (2 ^ 4 * 5)) = 3 ^ 8 * 5 / 2 ^ 15 ∧
      (3 : ℚ) ^ 8 * 5 / 2 ^ 15 = 32805 / 32768 := by
  constructor <;> norm_num

/-! ## The twelve-tone val, its kernel, and the comma pump

[proved-derived] October 9 ([record](../../../research/records/2026-10-09_THE_HOURGLASS_PINCH_IS_A_RATIOS_NONUNIT_FIBRE_AND_THE_KASNER_CIRCLE_READS_ITS_SHEAR_ON_THE_J_LINE.md) §8).
A 5-limit interval is its monzo `2ˣ3ʸ5ᶻ`. Twelve-tone equal temperament reads it through the val
`v(x, y, z) = 12x + 19y + 28z` (the twelve-step counts of the octave, the twelfth and the major
seventeenth). The syntonic comma `(−4, 4, −1)`, the Pythagorean comma `(−19, 12, 0)` and the diesis
`(−7, 0, 3)` are tempered out; the first two are a basis of the kernel (their cross product is the
val itself, whose entries are coprime), and the diesis is the Pythagorean comma less three syntonic
commas. A loop that closes in the tempered quotient need not close in its just lift: the pump
`C–Am–Dm–G–C` under pure triads that hold their common tones returns by `80 : 81`.
-/

/-- [definition] The twelve-tone val on 5-limit monzos. -/
def twelveVal (x y z : ℤ) : ℤ := 12 * x + 19 * y + 28 * z

/-- [proved-standard] The syntonic comma, the Pythagorean comma and the diesis are tempered out. -/
theorem twelveVal_commas :
    twelveVal (-4) 4 (-1) = 0 ∧ twelveVal (-19) 12 0 = 0 ∧ twelveVal (-7) 0 3 = 0 := by
  unfold twelveVal
  norm_num

/-- [proved-derived] **The two commas are a basis of the kernel:** every tempered monzo is
`a·(−4, 4, −1) + b·(−19, 12, 0)`, with `a = −z`. -/
theorem twelveVal_kernel_basis {x y z : ℤ} (h : twelveVal x y z = 0) :
    ∃ a b : ℤ, x = -4 * a - 19 * b ∧ y = 4 * a + 12 * b ∧ z = -a := by
  unfold twelveVal at h
  have hdiv : (12 : ℤ) ∣ y + 4 * z := by omega
  obtain ⟨k, hk⟩ := hdiv
  exact ⟨-z, k, by omega, by omega, by omega⟩

/-- [proved-standard] **The fifth/third pitch map** `φ(a, b) = 7a + 4b mod 12` (a fifths, b major
thirds) has kernel `{(12m + 4n, −n)}`, spanned by `(12, 0)` and `(4, −1)`: `7` is a unit modulo
`12` (`7 · 7 = 49 ≡ 1`), so `φ(a, b) ≡ 0 ⇔ a + 4b ≡ 0`. -/
theorem fifthThird_kernel (a b : ℤ) :
    (12 : ℤ) ∣ 7 * a + 4 * b ↔ ∃ m n : ℤ, a = 12 * m + 4 * n ∧ b = -n := by
  constructor
  · intro h
    have h' : (12 : ℤ) ∣ a + 4 * b := by omega
    obtain ⟨m, hm⟩ := h'
    exact ⟨m, -b, by omega, by omega⟩
  · rintro ⟨m, n, rfl, rfl⟩
    omega

/-- [proved-standard] **The tone is two leimmas and a comma:** `9 : 8 = (2⁸ : 3⁵)² · (3¹² : 2¹⁹)`,
the remainder identity that places the digit `2` of `log₂ 3 = [1; 1, 1, 2, 2, 3, …]`. -/
theorem tone_two_leimmas_comma : (9 : ℚ) / 8 = (2 ^ 8 / 3 ^ 5) ^ 2 * (3 ^ 12 / 2 ^ 19) := by
  norm_num

/-- [proved-derived] **The comma pump.** Under the declared policy of pure 5-limit triads holding
each common tone, the roots of `C–Am–Dm–G–C` move by `5 : 6`, `4 : 3`, `4 : 3`, `2 : 3` modulo
octaves, through `1, 5/6, 10/9, 40/27`, and return at `80 : 81 = 2⁴·5 : 3⁴`, the inverse syntonic
comma (monzo `(4, −4, 1)`). -/
theorem comma_pump :
    (1 : ℚ) * (5 / 6) = 5 / 6 ∧ (5 / 6 : ℚ) * (4 / 3) = 10 / 9 ∧
      (10 / 9 : ℚ) * (4 / 3) = 40 / 27 ∧ (40 / 27 : ℚ) * (2 / 3) = 80 / 81 ∧
        (80 / 81 : ℚ) = 2 ^ 4 * 5 / 3 ^ 4 := by
  norm_num

end Holonics.Mathematics.Comma
