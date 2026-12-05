import Mathlib
import HolonicsResearch.EllipticCurve.PlaceSymbols

/-!
# The symbol at the place two is solvability over the `2`-adic integers

[proved-standard] Source: the record of December 5 on the symbol at the place two
(`research/records/2026-12-05_AT_THE_PLACE_TWO_THE_SYMBOL_IS_SOLVABILITY_READ_ON_THE_RING_OF_EIGHT_AND_ONE_HENSEL_STEP_LIFTS_IT.md`),
step 4b of landmark 4 of the plan for the five statements, at the place `EllipticCurve/PlaceSymbols` left. Serre, *A Course in
Arithmetic*, II.3.3 and III.1 (cited from training), proves the same by the structure of `ℚ₂ˣ / ℚ₂ˣ²`; here it is read on the ring
of eight with one Hensel step.

At an odd prime a point of a conic lifts from the ring of `p`, because the derivative `2·a·x` is a unit there. At two the
derivative of `z² − w` is `2·z`, never a unit, so the ring of two reads nothing: the reading moves to the ring of eight, where
a `2`-adic integer that reads one is a square (`square_of_eight_one`: Hensel's condition is `‖1 − w‖ ≤ 1/8 < ‖2‖² = 1/4`).

What is proved.

1. **Even is read on the ring of eight** (`toZMod_eq_zero_iff_even`): a `2`-adic integer reads zero on the ring of two exactly
   when its reading on the ring of eight is twice something; so a primitive point reads as a point of the ring of eight that
   is not all even (`prim_eight`).
2. **One Hensel step at two** (`square_of_eight_one`, `point_of_eight`): a point of `a·x² + b·y² = 1` on the ring of eight
   gives a primitive `2`-adic point of `a·x² + b·y² = z²`.
3. **Both coefficients odd** (`symTwo_units_iff`): for odd `u` and `v`, `(u, v)₂ = 1` exactly when `u·x² + v·y² = z²` has a
   primitive `2`-adic point; the symbol is `−1` exactly when both are `3 mod 4`, and then every point on the ring of eight is
   all even (`units_even`).
4. **One coefficient carries two once** (`symTwo_once_iff`): for odd `u` and `v`, `(2·u, v)₂ = sgnFour(u, v)·χ₈(v)`, and it is one
   exactly when `2·u·x² + v·y² = z²` has a primitive `2`-adic point, which is exactly when `v ≡ 1` or `v + 2·u ≡ 1 mod 8`
   (`once_sign`, `once_even`, `once_point`).

With `EllipticCurve/PlaceSymbols` the symbol is solvability at every place for the cases read: the real place by sign, an odd
prime dividing at most one coefficient once, and these two at two.

Limits: the case where both coefficients carry two, and where a coefficient carries two more than once, is not stated (it reduces
to these by squares and `(a, b) = (a, −a·b)`, not built); Hasse and Minkowski's theorem is not stated.

Computational object: the receiver at the place two reads three places of a number, not one; its receipt is still a sign.

Consumers: atlas `bsd.symbol-at-the-place-two-is-solvability`.

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Holonics.EllipticCurve.PlaceTwo

open Polynomial PadicInt ZMod
open Holonics.EllipticCurve.PlaceSymbols

/-! ## 1. The ring of eight -/

/-- [definition] Even on the ring of eight: twice something. -/
abbrev EvenEight (X : ZMod 8) : Prop := ∃ r : ZMod 8, X = 2 * r

/-- [proved-standard] A square that reads one on the ring of eight is odd. -/
theorem square_one_odd : ∀ Z : ZMod 8, Z ^ 2 = 1 → ¬ EvenEight Z := by decide

/-- [proved-standard] Where both odd coefficients are `3 mod 4`, every point of `u·X² + v·Y² = Z²` on the ring of eight is all
even. -/
theorem units_even : ∀ u v X Y Z : ZMod 8, (u = 3 ∨ u = 7) → (v = 3 ∨ v = 7) → u * X ^ 2 + v * Y ^ 2 = Z ^ 2 →
    EvenEight X ∧ EvenEight Y ∧ EvenEight Z := by decide

/-- [proved-standard] Otherwise `u·x² + v·y² = 1` has a point on the ring of eight. -/
theorem units_point : ∀ u v : ZMod 8, ¬ EvenEight u → ¬ EvenEight v → ¬ ((u = 3 ∨ u = 7) ∧ (v = 3 ∨ v = 7)) →
    ∃ x y : ZMod 8, u * x ^ 2 + v * y ^ 2 = 1 := by decide

/-- [proved-standard] With two once in the first coefficient, a point of `2·u·X² + v·Y² = Z²` on the ring of eight that is not
all even needs `v = 1` or `v + 2·u = 1`. -/
theorem once_even : ∀ u v X Y Z : ZMod 8, ¬ EvenEight u → ¬ EvenEight v → 2 * u * X ^ 2 + v * Y ^ 2 = Z ^ 2 →
    (v = 1 ∨ v + 2 * u = 1) ∨ (EvenEight X ∧ EvenEight Y ∧ EvenEight Z) := by decide

/-- [proved-standard] And either of them gives a point of `2·u·x² + v·y² = 1` on the ring of eight. -/
theorem once_point : ∀ u v : ZMod 8, (v = 1 ∨ v + 2 * u = 1) → ∃ x y : ZMod 8, 2 * u * x ^ 2 + v * y ^ 2 = 1 := by
  decide

/-- [proved-standard] The symbol of `2·u` and `v` read on the ring of eight is one exactly when `v = 1` or `v + 2·u = 1`. -/
theorem once_sign : ∀ r s : ZMod 8, ¬ EvenEight r → ¬ EvenEight s →
    (((if (r = 3 ∨ r = 7) ∧ (s = 3 ∨ s = 7) then -1 else 1 : ℤ) * χ₈ s = 1) ↔ (s = 1 ∨ s + 2 * r = 1)) := by
  decide

/-- [proved-standard] Three mod four is read on the ring of eight. -/
theorem mod_four_iff (u : ℤ) : u % 4 = 3 ↔ ((u : ZMod 8) = 3 ∨ (u : ZMod 8) = 7) := by
  rw [← ZMod.intCast_mod u 8, ← Int.emod_emod_of_dvd u (by norm_num : (4 : ℤ) ∣ 8)]
  have h0 := Int.emod_nonneg u (by norm_num : (8 : ℤ) ≠ 0)
  have h1 := Int.emod_lt_of_pos u (by norm_num : (0 : ℤ) < 8)
  generalize u % 8 = r at *
  interval_cases r <;> decide

/-- [proved-standard] An odd whole number is odd on the ring of eight. -/
theorem odd_eight {u : ℤ} (hu : ¬ (2 : ℤ) ∣ u) : ¬ EvenEight (u : ZMod 8) := by
  rw [← ZMod.intCast_mod u 8]
  have h0 := Int.emod_nonneg u (by norm_num : (8 : ℤ) ≠ 0)
  have h1 := Int.emod_lt_of_pos u (by norm_num : (0 : ℤ) < 8)
  have h2 : u % 8 % 2 = 1 := by omega
  generalize u % 8 = r at *
  interval_cases r <;> first | omega | decide

/-! ## 2. A `2`-adic integer read on the ring of eight -/

/-- [definition] The reading of a `2`-adic integer on the ring of eight. -/
noncomputable def eight : ℤ_[2] →+* ZMod 8 := toZModPow 3

theorem eight_ker (x : ℤ_[2]) : eight x = 0 ↔ (8 : ℤ_[2]) ∣ x := by
  unfold eight
  rw [← RingHom.mem_ker, ker_toZModPow, Ideal.mem_span_singleton]
  norm_num

theorem eight_two : eight 2 = 2 := map_ofNat _ 2

theorem eight_intCast (u : ℤ) : eight (u : ℤ_[2]) = (u : ZMod 8) := map_intCast _ u

/-- [proved-standard] **Even is read on the ring of eight**: a `2`-adic integer reads zero on the ring of two exactly when its
reading on the ring of eight is twice something. -/
theorem toZMod_eq_zero_iff_even (x : ℤ_[2]) : toZMod x = 0 ↔ EvenEight (eight x) := by
  rw [← RingHom.mem_ker, ker_toZMod, IsLocalRing.mem_maximalIdeal, mem_nonunits, norm_lt_one_iff_dvd]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨eight t, by rw [map_mul, map_natCast]; rfl⟩
  · rintro ⟨r, hr⟩
    have h0 : eight (x - 2 * (r.val : ℤ_[2])) = 0 := by
      rw [map_sub, map_mul, map_natCast, natCast_zmod_val, hr, eight_two, sub_self]
    obtain ⟨s, hs⟩ := (eight_ker _).mp h0
    exact ⟨r.val + 4 * s, by push_cast; linear_combination hs⟩

/-- [proved-standard] A primitive point is a point that is not all even on the ring of eight. -/
theorem prim_eight {x y z : ℤ_[2]} : (toZMod x ≠ 0 ∨ toZMod y ≠ 0 ∨ toZMod z ≠ 0) ↔
    ¬ (EvenEight (eight x) ∧ EvenEight (eight y) ∧ EvenEight (eight z)) := by
  simp only [Ne, toZMod_eq_zero_iff_even]
  tauto

/-- [proved-standard] **One Hensel step at two**: a `2`-adic integer that reads one on the ring of eight is a square. The
condition is `‖1 − w‖ ≤ 1/8 < ‖2‖² = 1/4`. -/
theorem square_of_eight_one {w : ℤ_[2]} (hw : eight w = 1) : ∃ z : ℤ_[2], z ^ 2 = w := by
  set F : ℤ_[2][X] := X ^ 2 - C w with hF
  have hFa : F.aeval (1 : ℤ_[2]) = 1 - w := by simp [hF]
  have hF'a : F.derivative.aeval (1 : ℤ_[2]) = 2 := by simp [hF]; norm_num
  have h8 := (norm_le_pow_iff_mem_span_pow (p := 2) (1 - w) 3).mpr (by
    rw [← ker_toZModPow, RingHom.mem_ker]
    change eight (1 - w) = 0
    rw [map_sub, map_one, hw, sub_self])
  have h2 : ‖(2 : ℤ_[2])‖ = 2⁻¹ := by simpa using norm_p (p := 2)
  obtain ⟨z, hz, -⟩ := hensels_lemma (F := F) (a := 1) (by
    rw [hFa, hF'a, h2]
    refine lt_of_le_of_lt h8 ?_
    norm_num)
  exact ⟨z, by simpa [hF, sub_eq_zero] using hz⟩

/-- [proved-standard] A point of `a·x² + b·y² = 1` on the ring of eight gives a primitive `2`-adic point of
`a·x² + b·y² = z²`. -/
theorem point_of_eight {a b : ℤ_[2]} {x0 y0 : ZMod 8} (h : eight a * x0 ^ 2 + eight b * y0 ^ 2 = 1) :
    ∃ x y z : ℤ_[2], (toZMod x ≠ 0 ∨ toZMod y ≠ 0 ∨ toZMod z ≠ 0) ∧ a * x ^ 2 + b * y ^ 2 = z ^ 2 := by
  have hw : eight (a * (x0.val : ℤ_[2]) ^ 2 + b * (y0.val : ℤ_[2]) ^ 2) = 1 := by
    simp only [map_add, map_mul, map_pow, map_natCast, natCast_zmod_val]
    exact h
  obtain ⟨z, hz⟩ := square_of_eight_one hw
  refine ⟨_, _, z, Or.inr (Or.inr ?_), hz.symm⟩
  rw [Ne, toZMod_eq_zero_iff_even]
  apply square_one_odd
  rw [← map_pow, hz, hw]

theorem eight_of_point {a b x y z : ℤ_[2]} (h : a * x ^ 2 + b * y ^ 2 = z ^ 2) :
    eight a * eight x ^ 2 + eight b * eight y ^ 2 = eight z ^ 2 := by
  simpa only [map_add, map_mul, map_pow] using congrArg eight h

/-! ## 3. The symbol is solvability at two -/

theorem not_dvd_two_nat {u : ℤ} (hu : ¬ (2 : ℤ) ∣ u) : ¬ ((2 : ℕ) : ℤ) ∣ u := by exact_mod_cast hu

/-- [proved-standard] For odd `u` and `v` the symbol at two is the sign on the ring of four. -/
theorem symTwo_units {u v : ℤ} (hu : ¬ (2 : ℤ) ∣ u) (hv : ¬ (2 : ℤ) ∣ v) : symTwo u v = sgnFour u v := by
  unfold symTwo
  rw [unitPart_of_not_dvd (not_dvd_two_nat hu), unitPart_of_not_dvd (not_dvd_two_nat hv),
    padicValInt.eq_zero_of_not_dvd (not_dvd_two_nat hu), padicValInt.eq_zero_of_not_dvd (not_dvd_two_nat hv)]
  simp

/-- [proved-standard] For odd `u` and `v`, `(2·u, v)₂ = sgnFour(u, v)·χ₈(v)`. -/
theorem symTwo_once {u v : ℤ} (hu : ¬ (2 : ℤ) ∣ u) (hv : ¬ (2 : ℤ) ∣ v) :
    symTwo (2 * u) v = sgnFour u v * χ₈ (v : ZMod 8) := by
  have hu0 : u ≠ 0 := by rintro rfl; exact hu (dvd_zero _)
  unfold symTwo
  rw [unitPart_mul (p := 2) two_ne_zero hu0, unitPart_two_two, unitPart_of_not_dvd (not_dvd_two_nat hu),
    unitPart_of_not_dvd (not_dvd_two_nat hv), padicValInt.mul two_ne_zero hu0, padicValInt_two_two,
    padicValInt.eq_zero_of_not_dvd (not_dvd_two_nat hu), padicValInt.eq_zero_of_not_dvd (not_dvd_two_nat hv)]
  simp

/-- [proved-standard] **Both coefficients odd**: `(u, v)₂ = 1` exactly when `u·x² + v·y² = z²` has a primitive `2`-adic
point. -/
theorem symTwo_units_iff {u v : ℤ} (hu : ¬ (2 : ℤ) ∣ u) (hv : ¬ (2 : ℤ) ∣ v) :
    symTwo u v = 1 ↔ ∃ x y z : ℤ_[2], (toZMod x ≠ 0 ∨ toZMod y ≠ 0 ∨ toZMod z ≠ 0) ∧
      (u : ℤ_[2]) * x ^ 2 + (v : ℤ_[2]) * y ^ 2 = z ^ 2 := by
  have hs : sgnFour u v = 1 ↔ ¬ (((u : ZMod 8) = 3 ∨ (u : ZMod 8) = 7) ∧ ((v : ZMod 8) = 3 ∨ (v : ZMod 8) = 7)) := by
    unfold sgnFour
    simp only [mod_four_iff]
    split_ifs with h <;> simp_all
  rw [symTwo_units hu hv, hs]
  constructor
  · intro hc
    obtain ⟨x0, y0, h⟩ := units_point _ _ (odd_eight hu) (odd_eight hv) hc
    exact point_of_eight (by rw [eight_intCast, eight_intCast]; exact h)
  · rintro ⟨x, y, z, hprim, heq⟩ hc
    have h8 := eight_of_point heq
    rw [eight_intCast, eight_intCast] at h8
    exact (prim_eight.mp hprim) (units_even _ _ _ _ _ hc.1 hc.2 h8)

/-- [proved-standard] **One coefficient carries two once**: `(2·u, v)₂ = 1` exactly when `2·u·x² + v·y² = z²` has a primitive
`2`-adic point. -/
theorem symTwo_once_iff {u v : ℤ} (hu : ¬ (2 : ℤ) ∣ u) (hv : ¬ (2 : ℤ) ∣ v) :
    symTwo (2 * u) v = 1 ↔ ∃ x y z : ℤ_[2], (toZMod x ≠ 0 ∨ toZMod y ≠ 0 ∨ toZMod z ≠ 0) ∧
      ((2 * u : ℤ) : ℤ_[2]) * x ^ 2 + (v : ℤ_[2]) * y ^ 2 = z ^ 2 := by
  have hs : sgnFour u v * χ₈ (v : ZMod 8) = 1 ↔ ((v : ZMod 8) = 1 ∨ (v : ZMod 8) + 2 * (u : ZMod 8) = 1) := by
    unfold sgnFour
    simp only [mod_four_iff]
    exact once_sign _ _ (odd_eight hu) (odd_eight hv)
  have h2u : eight ((2 * u : ℤ) : ℤ_[2]) = 2 * (u : ZMod 8) := by rw [eight_intCast]; push_cast; rfl
  rw [symTwo_once hu hv, hs]
  constructor
  · intro hc
    obtain ⟨x0, y0, h⟩ := once_point _ _ hc
    exact point_of_eight (by rw [h2u, eight_intCast]; exact h)
  · rintro ⟨x, y, z, hprim, heq⟩
    have h8 := eight_of_point heq
    rw [h2u, eight_intCast] at h8
    exact (once_even _ _ _ _ _ (odd_eight hu) (odd_eight hv) h8).resolve_right (prim_eight.mp hprim)

/-- [proved-standard] **The two cases at work**: `(3, 3)₂ = −1`, so `3·x² + 3·y² = z²` has no primitive `2`-adic point, while
`(2, 7)₂ = 1` and `2·x² + 7·y² = z²` has one. -/
theorem three_three_and_two_seven :
    symTwo 3 3 = -1 ∧ (¬ ∃ x y z : ℤ_[2], (toZMod x ≠ 0 ∨ toZMod y ≠ 0 ∨ toZMod z ≠ 0) ∧
        ((3 : ℤ) : ℤ_[2]) * x ^ 2 + ((3 : ℤ) : ℤ_[2]) * y ^ 2 = z ^ 2) ∧
      ∃ x y z : ℤ_[2], (toZMod x ≠ 0 ∨ toZMod y ≠ 0 ∨ toZMod z ≠ 0) ∧
        ((2 * 1 : ℤ) : ℤ_[2]) * x ^ 2 + ((7 : ℤ) : ℤ_[2]) * y ^ 2 = z ^ 2 := by
  have h3 : ¬ (2 : ℤ) ∣ 3 := by decide
  have h1 : ¬ (2 : ℤ) ∣ 1 := by decide
  have h7 : ¬ (2 : ℤ) ∣ 7 := by decide
  have hs : symTwo 3 3 = -1 := by rw [symTwo_units h3 h3]; decide
  refine ⟨hs, fun h => ?_, (symTwo_once_iff h1 h7).mp ?_⟩
  · have := (symTwo_units_iff h3 h3).mpr h
    rw [hs] at this
    exact absurd this (by decide)
  · rw [symTwo_once h1 h7]; decide

end Holonics.EllipticCurve.PlaceTwo
