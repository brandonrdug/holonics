import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

/-!
# Two divides every surface on the very general fourfold; Fourier spreads it to three moments, and the order-three branch dies

Landmark 2 of the plan for the five statements, continuing `Hodge/RankTwoWinding` and `Hodge/WindingRemainder`. On a
principally polarized fourfold write a character as `ch = Σ_j s_j θ_j` with `θ_j = Θ^j / j!` (`θ₄` the class of a point).

**The input, read at source.** Engel, de Gaay Fortman and Schreieder (arXiv 2507.15704, Theorem 1.1 and Corollary 1.2):
on a very general principally polarized abelian variety of dimension `g ≥ 4`, an algebraic cycle of codimension
`2 ≤ c ≤ g − 1` with class `m θ_c` has `m` even; for `g = 4` the image of the cycle class map in degree four and six is
`2ℤ θ₂` and `2ℤ θ₃`. Hodge theory sees `θ₂`; algebra reaches only `2θ₂`. The integral Hodge conjecture fails by a remainder
modulo two.

[proved-standard; formal-checked] What is proved here, all on integer moments.

1. **The second Chern class in moments** (`secondClass`): `c₂ = (s₁² − s₂) θ₂`, since `ch₂ = c₁²/2 − c₂` and `Θ²/2 = θ₂`.
   Mukai's transform sends `s_k` to `(−1)^k s_(4−k)` (`fourierZ`), so the transformed object has `c₂ = (s₃² − s₂) θ₂`.
2. **Both second classes even iff the three middle moments agree modulo two** (`both_second_classes_even_iff`). An object
   on the very general fourfold and its transform are both objects there, so every character of an object has
   `s₁ ≡ s₂ ≡ s₃ (mod 2)`.
3. **The condition is the whole orbit's** (`even_middle_twist`, `even_middle_fourier`): twisting by any `kΘ` and transforming
   keep it, so no turn of the twist-Fourier group escapes it.
4. **Rank two** (`rank_two_even_middle_iff`, `rank_two_winding_survives_iff`): the bundle with `c₁ = aΘ`, `c₂ = cΘ²` passes
   iff `a c` is even; for a winding (`Δ = 4c − a² > 0`) that is `Δ ≢ 3 (mod 8)`.
5. **The order-three branch dies** (`order_three_branch_dies`): the `Δ = 3` bundle `(2, 1, −1, −2, −1)` fails (its transform
   would have `c₂ = 5θ₂`), and so does every rank-two winding with `Δ ≡ 3 (mod 8)` (`3, 11, 19, …`). The `(3, 18)` and
   `(5, 55)` surface ideals fail: a surface ideal `(1, 0, −w, t, −χ)` passes iff `w` and `t` are even
   (`surface_ideal_even_middle_iff`).
6. **What survives** (`survivors`): `2 cos Θ` (`Δ = 4`, the Fourier fixed pair `±i`), and the windings `Δ = 7, 8, 12, 15`
   (fields `ℚ(√−7)`, `ℚ(√−2)`, `ℚ(√−3)`, `ℚ(√−15)`); the `(4, 20)` and `(4, 33)` surface ideals.
7. **At `i`, twists** (`two_cos_twisted_euler`): `χ(E(mΘ)) = 2(m⁴ − 6m² + 1)`, which is `2, −8, −14, 56` at `m = 0..3`.

The reading: the order-three turn joined the `Δ = 3` bundle to the `(3, 18)` surface (`Hodge/RankTwoWinding`) and could not
close on a fourfold (`Hodge/WindingRemainder`); now its whole orbit is excluded on the very general fourfold by the
remainder modulo two. The field `ℚ(√−3)` is not lost: `x² + 3` (`Δ = 12`) passes. The live points are `i` and the even
surfaces.

Sources: Engel, de Gaay Fortman, Schreieder, *Matroids and the integral Hodge conjecture for abelian varieties*
(arXiv 2507.15704), statement read at source on 2026-12-05, proofs not checked; Engel and Schreieder, *On the degree of
subvarieties on abelian varieties* (arXiv 2606.31894), which quotes it. `From training`: Mukai's transform on cohomology,
and that Chern classes of a perfect complex are integral algebraic cycles. No proof of any case of the Hodge conjecture is
claimed.

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Holonics.Hodge.EvenClasses

open Finset

/-! ## 1. The second class and the transform -/

/-- [definition] `c₂ / θ₂ = s₁² − s₂`. -/
def secondClass (s : ℕ → ℤ) : ℤ := s 1 ^ 2 - s 2

/-- [definition] Mukai's transform on integer moments: `s'_k = (−1)^k s_(4−k)`. -/
def fourierZ (s : ℕ → ℤ) (k : ℕ) : ℤ := (-1) ^ k * s (4 - k)

/-- [definition] Twisting by `kΘ`: `s'_n = Σ_j C(n, j) k^(n−j) s_j`. -/
def twistZ (k : ℤ) (s : ℕ → ℤ) (n : ℕ) : ℤ := ∑ j ∈ range (n + 1), (n.choose j : ℤ) * k ^ (n - j) * s j

/-- [definition] The three middle moments agree modulo two. -/
def EvenMiddle (s : ℕ → ℤ) : Prop := Even (s 1 - s 2) ∧ Even (s 2 - s 3)

/-! ## 2. Both second classes even -/

/-- [proved-standard; formal-checked] **`c₂(F)` and `c₂(Φ F)` are both even iff `s₁ ≡ s₂ ≡ s₃ (mod 2)`.** -/
theorem both_second_classes_even_iff (s : ℕ → ℤ) :
    (Even (secondClass s) ∧ Even (secondClass (fourierZ s))) ↔ EvenMiddle s := by
  simp only [secondClass, fourierZ, EvenMiddle]
  norm_num
  simp only [parity_simps]
  tauto

/-! ## 3. The orbit keeps it -/

/-- [proved-standard; formal-checked] An even integer is zero modulo two. -/
theorem even_iff_zmod (x : ℤ) : Even x ↔ ((x : ZMod 2) = 0) := by
  rw [even_iff_two_dvd]
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd x 2).symm

/-- [proved-standard; formal-checked] An even difference is an equality modulo two. -/
theorem even_sub_iff_zmod (x y : ℤ) : Even (x - y) ↔ ((x : ZMod 2) = y) := by
  rw [even_iff_zmod, Int.cast_sub, sub_eq_zero]

/-- [proved-standard; formal-checked] The condition read in `ZMod 2`. -/
theorem evenMiddle_iff_zmod (s : ℕ → ℤ) :
    EvenMiddle s ↔ ((s 1 : ZMod 2) = s 2 ∧ (s 2 : ZMod 2) = s 3) := by
  simp only [EvenMiddle, even_sub_iff_zmod]

/-- [proved-standard; formal-checked] **Twisting keeps the condition.** -/
theorem even_middle_twist (k : ℤ) (s : ℕ → ℤ) (h : EvenMiddle s) : EvenMiddle (twistZ k s) := by
  rw [evenMiddle_iff_zmod] at h ⊢
  simp only [twistZ, sum_range_succ, sum_range_zero]
  norm_num [Nat.choose]
  obtain ⟨h1, h2⟩ := h
  generalize (k : ZMod 2) = K at *
  generalize (s 0 : ZMod 2) = a at *
  generalize (s 1 : ZMod 2) = b at *
  generalize (s 2 : ZMod 2) = c at *
  generalize (s 3 : ZMod 2) = d at *
  subst h1 h2
  revert K a b
  decide

/-- [proved-standard; formal-checked] **The transform keeps the condition.** -/
theorem even_middle_fourier (s : ℕ → ℤ) (h : EvenMiddle s) : EvenMiddle (fourierZ s) := by
  rw [evenMiddle_iff_zmod] at h ⊢
  simp only [fourierZ]
  norm_num
  obtain ⟨h1, h2⟩ := h
  generalize (s 1 : ZMod 2) = b at *
  generalize (s 2 : ZMod 2) = c at *
  generalize (s 3 : ZMod 2) = d at *
  subst h1 h2
  revert b
  decide

/-! ## 4. Rank two -/

/-- [definition] Newton's sums of `x² − a x + c`: the moments of a rank-two bundle with `c₁ = aΘ`, `c₂ = cΘ²`. -/
def rankTwoZ (a c : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => a
  | 2 => a ^ 2 - 2 * c
  | 3 => a ^ 3 - 3 * a * c
  | 4 => a ^ 4 - 4 * a ^ 2 * c + 2 * c ^ 2
  | _ => 0

/-- [proved-standard; formal-checked] **A rank-two bundle passes iff `a c` is even.** -/
theorem rank_two_even_middle_iff (a c : ℤ) : EvenMiddle (rankTwoZ a c) ↔ Even (a * c) := by
  rw [evenMiddle_iff_zmod, even_iff_zmod]
  simp only [rankTwoZ]
  push_cast
  generalize (a : ZMod 2) = A
  generalize (c : ZMod 2) = C
  revert A C
  decide

/-- [proved-standard; formal-checked] **A rank-two winding survives iff `Δ ≢ 3 (mod 8)`.** -/
theorem rank_two_winding_survives_iff (a c : ℤ) :
    EvenMiddle (rankTwoZ a c) ↔ (4 * c - a ^ 2) % 8 ≠ 3 := by
  rw [rank_two_even_middle_iff, Int.even_mul]
  rcases Int.even_or_odd' a with ⟨k, rfl | rfl⟩
  · have e : (2 * k) ^ 2 = 4 * (k * k) := by ring
    rw [e]
    have : Even (2 * k) := ⟨k, by ring⟩
    simp only [this, true_or, true_iff]
    omega
  · obtain ⟨t, ht⟩ := Int.even_mul_succ_self k
    have e : (2 * k + 1) ^ 2 = 8 * t + 1 := by nlinarith [ht]
    rw [e]
    have hodd : ¬ Even (2 * k + 1) := by
      rw [Int.not_even_iff_odd]; exact ⟨k, rfl⟩
    simp only [hodd, false_or, Int.even_iff]
    omega

/-! ## 5. The order-three branch dies -/

/-- [definition] A surface ideal `(1, 0, −w, t, −χ)`, with `t = K·H/8`. -/
def surfaceIdealZ (w t χ : ℤ) : ℕ → ℤ
  | 0 => 1
  | 1 => 0
  | 2 => -w
  | 3 => t
  | 4 => -χ
  | _ => 0

/-- [proved-standard; formal-checked] **A surface ideal passes iff its class and `K·H/8` are even.** -/
theorem surface_ideal_even_middle_iff (w t χ : ℤ) :
    EvenMiddle (surfaceIdealZ w t χ) ↔ Even w ∧ Even t := by
  simp only [EvenMiddle, surfaceIdealZ]
  simp only [parity_simps, even_neg]
  have : Even (0 : ℤ) := ⟨0, rfl⟩
  tauto

/-- [proved-standard; formal-checked] **The order-three branch dies on the very general fourfold.** The `Δ = 3` bundle, every
rank-two winding with `Δ ≡ 3 (mod 8)`, and the `(3, 18)` and `(5, 55)` surface ideals fail; the transform of the `Δ = 3`
bundle would have `c₂ = 5θ₂`. -/
theorem order_three_branch_dies :
    ¬ EvenMiddle (rankTwoZ 1 1) ∧
    secondClass (fourierZ (rankTwoZ 1 1)) = 5 ∧
    (∀ a c : ℤ, (4 * c - a ^ 2) % 8 = 3 → ¬ EvenMiddle (rankTwoZ a c)) ∧
    ¬ EvenMiddle (surfaceIdealZ 3 9 18) ∧
    (∀ t χ : ℤ, ¬ EvenMiddle (surfaceIdealZ 5 t χ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [rank_two_even_middle_iff]; decide
  · simp [secondClass, fourierZ, rankTwoZ]
  · intro a c h
    rw [rank_two_winding_survives_iff]
    exact fun h' => h' h
  · rw [surface_ideal_even_middle_iff]; decide
  · intro t χ
    rw [surface_ideal_even_middle_iff]
    rintro ⟨h, -⟩
    exact absurd h (by decide)

/-! ## 6. What survives -/

/-- [proved-standard; formal-checked] **The survivors**: `2 cos Θ` (`Δ = 4`), the windings `Δ = 7, 8, 12, 15`, and the
`(4, 20)` and `(4, 33)` surface ideals pass. Passing is necessary, not sufficient. -/
theorem survivors :
    EvenMiddle (rankTwoZ 0 1) ∧ EvenMiddle (rankTwoZ 1 2) ∧ EvenMiddle (rankTwoZ 0 2) ∧
    EvenMiddle (rankTwoZ 0 3) ∧ EvenMiddle (rankTwoZ 1 4) ∧
    EvenMiddle (surfaceIdealZ 4 12 20) ∧ EvenMiddle (surfaceIdealZ 4 14 33) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | (rw [rank_two_even_middle_iff]; decide)
    | (rw [surface_ideal_even_middle_iff]; decide)

/-- [proved-standard; formal-checked] **At `i`, the twists.** `E(mΘ)` has `c₁ = 2mΘ`, `c₂ = (m² + 1)Θ²` and
`χ = 2(m⁴ − 6m² + 1)`: `2, −8, −14, 56` at `m = 0, 1, 2, 3`. -/
theorem two_cos_twisted_euler (m : ℤ) :
    rankTwoZ (2 * m) (m ^ 2 + 1) 4 = 2 * (m ^ 4 - 6 * m ^ 2 + 1) ∧
    rankTwoZ 0 1 4 = 2 ∧ rankTwoZ 2 2 4 = -8 ∧ rankTwoZ 4 5 4 = -14 ∧ rankTwoZ 6 10 4 = 56 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [rankTwoZ]; ring
  all_goals norm_num [rankTwoZ]

end Holonics.Hodge.EvenClasses
