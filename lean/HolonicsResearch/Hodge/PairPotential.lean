import Mathlib.Tactic

/-!
# The pairing of characters on the theta line is a pair potential between their roots

On a principally polarized abelian variety of dimension `g`, a character on the theta line is a sequence `s_j` in the basis
`Θ^j/j!`, and a sum of points `Σ_i w_i e^(x_i Θ)` reads `s_j = Σ_i w_i x_i^j` (`points`). The Euler pairing
`χ(E, F) = ∫ ch(E^∨) ch(F)`, with `∫ e^(tΘ) = t^g`, is `Σ_j (−1)^j C(g, j) s_j t_(g−j)` (`pairing`), and on points it is the sum
over pairs of `w_i v_k (y_k − x_i)^g` (`pairing_is_pair_potential`): a potential between the roots that reads only their
difference.

* The twist by `cΘ` moves every root by `c` and leaves every pair term as it was (`twist_keeps_every_pair`): a translation of
  the roots, whose Noether identity is that the forces close, `Σ_i Σ_k w_i w_k (x_i − x_k)^(g−1) = 0` in even dimension
  (`forces_close`).
* Fourier sends a root `x` to `−1/x` and its weight `w` to `w x^g`, and leaves every pair term as it was
  (`fourier_keeps_every_pair`): an inversion.
* Exchanging the two characters multiplies the pairing by `(−1)^g` (`exchange_parity`): symmetric in even dimension,
  alternating in odd.
* Every unimodular map `x ↦ (a x + b)/(c x + d)`, with the weight factor `(c x + d)^g`, leaves every pair term as it was
  (`mobius_keeps_every_pair`); twist and Fourier are two of them.
* A turn `x ↦ (a x + b)/(−b x + a)` fixes `i` (`turn_fixes_i`): the pair `±i`, the ends of the secant through `e^(±iΘ)`, is the
  fixed pair of a circle of such turns, and Fourier is its quarter turn (`a = 0`, `b = 1`). On that secant the turn keeps the
  product of the two weights (`turn_keeps_weight_product`) and moves only their phase.

So twist and Fourier act on the roots as translation and inversion act on points of a line, the pairing is the pair potential
they both keep, and a secant is the fixed pair of a one-parameter group among them: of a turn when the roots are conjugate, of a
boost when they are real. All statements are [proved-derived; formal-checked]; the identification of the pairing with `χ` is the
one of `Hodge/WindingSelfPairing`.
-/

namespace Holonics.Hodge.PairPotential

open Finset

variable {R : Type*} [CommRing R]

/-- The pairing of two characters in the basis `Θ^j/j!` in dimension `g`. -/
def pairing (g : ℕ) (s t : ℕ → R) : R :=
  ∑ j ∈ range (g + 1), (-1) ^ j * (g.choose j : R) * s j * t (g - j)

/-- The character of points `x i` with weights `w i`. -/
def points {ι : Type*} (A : Finset ι) (w x : ι → R) (j : ℕ) : R := ∑ i ∈ A, w i * x i ^ j

theorem pairing_is_pair_potential {ι κ : Type*} (A : Finset ι) (B : Finset κ) (w x : ι → R) (v y : κ → R) (g : ℕ) :
    pairing g (points A w x) (points B v y) = ∑ i ∈ A, ∑ k ∈ B, w i * v k * (y k - x i) ^ g := by
  have h : ∀ i k, (y k - x i) ^ g = ∑ j ∈ range (g + 1), (-1) ^ j * (g.choose j : R) * x i ^ j * y k ^ (g - j) := by
    intro i k
    rw [sub_eq_neg_add, add_pow]
    refine sum_congr rfl fun j _ => ?_
    rw [neg_pow]; ring
  simp only [pairing, points]
  calc ∑ j ∈ range (g + 1), (-1) ^ j * (g.choose j : R) * (∑ i ∈ A, w i * x i ^ j) * (∑ k ∈ B, v k * y k ^ (g - j))
      = ∑ j ∈ range (g + 1), ∑ i ∈ A, ∑ k ∈ B,
          w i * v k * ((-1) ^ j * (g.choose j : R) * x i ^ j * y k ^ (g - j)) := by
        refine sum_congr rfl fun j _ => ?_
        rw [mul_assoc, sum_mul_sum, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun k _ => ?_
        ring
    _ = ∑ i ∈ A, ∑ k ∈ B, ∑ j ∈ range (g + 1),
          w i * v k * ((-1) ^ j * (g.choose j : R) * x i ^ j * y k ^ (g - j)) := by
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_comm]
    _ = ∑ i ∈ A, ∑ k ∈ B, w i * v k * (y k - x i) ^ g := by
        refine sum_congr rfl fun i _ => ?_
        refine sum_congr rfl fun k _ => ?_
        rw [h, mul_sum]

theorem twist_keeps_every_pair (x y c : R) (g : ℕ) : ((y + c) - (x + c)) ^ g = (y - x) ^ g := by
  rw [add_sub_add_right_eq_sub]

theorem exchange_parity {ι κ : Type*} (A : Finset ι) (B : Finset κ) (w x : ι → R) (v y : κ → R) (g : ℕ) :
    ∑ k ∈ B, ∑ i ∈ A, v k * w i * (x i - y k) ^ g = (-1) ^ g * ∑ i ∈ A, ∑ k ∈ B, w i * v k * (y k - x i) ^ g := by
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have e : x i - y k = -(y k - x i) := by ring
  rw [e, neg_pow]; ring

theorem fourier_keeps_every_pair {K : Type*} [Field K] (x y : K) (hx : x ≠ 0) (hy : y ≠ 0) (g : ℕ) :
    x ^ g * y ^ g * ((-1 / y) - (-1 / x)) ^ g = (y - x) ^ g := by
  rw [← mul_pow, ← mul_pow]
  congr 1
  field_simp
  ring

theorem forces_close {K : Type*} [Field K] [CharZero K] {ι : Type*} (A : Finset ι) (w x : ι → K) (h : ℕ) :
    ∑ i ∈ A, ∑ k ∈ A, w i * w k * (x i - x k) ^ (2 * h + 1) = 0 := by
  have hneg : ∑ i ∈ A, ∑ k ∈ A, w i * w k * (x i - x k) ^ (2 * h + 1)
      = -∑ i ∈ A, ∑ k ∈ A, w i * w k * (x i - x k) ^ (2 * h + 1) := by
    conv_lhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun k _ => ?_
    have e : x k - x i = -(x i - x k) := by ring
    rw [e, Odd.neg_pow ⟨h, rfl⟩]; ring
  exact self_eq_neg.mp hneg

theorem turn_fixes_i (a b : ℝ) (h : (-(b : ℂ)) * Complex.I + a ≠ 0) :
    ((a : ℂ) * Complex.I + b) / (-(b : ℂ) * Complex.I + a) = Complex.I := by
  rw [div_eq_iff h]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Every unimodular fractional-linear map keeps every pair term once a root's weight takes the factor `(c x + d)^g`: twist
(`a = d = 1`, `c = 0`), Fourier (`a = d = 0`, `b = -1`, `c = 1`), a turn and a boost are cases. -/
theorem mobius_keeps_every_pair {K : Type*} [Field K] (a b c d x y : K) (hdet : a * d - b * c = 1)
    (hx : c * x + d ≠ 0) (hy : c * y + d ≠ 0) (g : ℕ) :
    (c * x + d) ^ g * (c * y + d) ^ g * ((a * y + b) / (c * y + d) - (a * x + b) / (c * x + d)) ^ g = (y - x) ^ g := by
  rw [← mul_pow, ← mul_pow]
  congr 1
  field_simp
  linear_combination (y - x) * hdet

/-- On the secant through the fixed pair `±i` a turn multiplies the two weights by `(a - b i)^g` and `(a + b i)^g`: their
product is kept, and what moves is their phase, `g` times the turn's angle. -/
theorem turn_keeps_weight_product (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) (w₁ w₂ : ℂ) (g : ℕ) :
    (((a : ℂ) - b * Complex.I) ^ g * w₁) * (((a : ℂ) + b * Complex.I) ^ g * w₂) = w₁ * w₂ := by
  have e : ((a : ℂ) - b * Complex.I) * ((a : ℂ) + b * Complex.I) = 1 := by
    have : ((a : ℂ) - b * Complex.I) * ((a : ℂ) + b * Complex.I) = (a : ℂ) ^ 2 + (b : ℂ) ^ 2 := by
      ring_nf; rw [Complex.I_sq]; ring
    rw [this]; exact_mod_cast h
  calc (((a : ℂ) - b * Complex.I) ^ g * w₁) * (((a : ℂ) + b * Complex.I) ^ g * w₂)
      = (((a : ℂ) - b * Complex.I) * ((a : ℂ) + b * Complex.I)) ^ g * (w₁ * w₂) := by rw [mul_pow]; ring
    _ = w₁ * w₂ := by rw [e, one_pow, one_mul]

end Holonics.Hodge.PairPotential
