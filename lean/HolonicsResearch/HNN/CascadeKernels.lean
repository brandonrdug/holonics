import Mathlib

/-!
# Kernels of the cascade papers: what a return cannot see, and what keeps a relay exact

[proved-standard; formal-checked] Finite kernels read out of the December 31, 2026 release of
github.com/openai/math (the arithmetic tensor curve, Navier–Stokes blowup, Newtonian explosions, vacuum
collapse). Each is elementary; none of that release's theorems is assumed or claimed here.

1. **Return counts are blind to extensions** (`trace_extension_pow`). For a block-triangular motion
   `[[A, C], [0, B]]`, the trace of every power is `tr Aⁿ + tr Bⁿ`, whatever `C` is. The coupling of two laws is
   read on open paths (the series' Higgs field and residues; guide, "From Galois extensions to one-forms"; IX),
   never on closed returns.
2. **The price of a share** (`share_price_gibbs`, `share_two`). A choice among alternatives of prices `h_j`, read
   at width `w`, costs `w log Σ exp(h_j / w)`, which is the mean price under the Gibbs shares plus `w` times their
   entropy; between two alternatives the share is the logistic function of `(h₁ − h₂) / w` (I, Theorem 3.1).
3. **A product from squares, and a conjunction from a commutator** (`product_from_squares`, `shear_conj`,
   `commutator_and`). `4ab = (a + b)² − (a − b)²` (Navier–Stokes V, (4.1)); conjugating a shear by `diag(2, 1/2)`
   multiplies it by four, so the commutator of the two motions is three times the shear, and it is the identity
   when either motion is absent (Newtonian III). A product is the mixed second difference of a quadratic response.
4. **A relay that amplifies an error once** (`deadbeat`). With `x_{i+1} = A x_i + b_i + f_{i+1}` and the
   two-delay correction `b_{i+1} = −A (A x_i + b_i)`, every state is `A f_i + f_{i+1}`: an error is amplified
   once, at any depth (Navier–Stokes IV, §1.5).
5. **A restoring map** (`restore_one_add`, `restore_error`, `restore_halves`, `restore_neg`).
   `f(s) = (3s − s³)/2` fixes `±1` with vanishing derivative: `f(1 + δ) − 1 = −δ²(3 + δ)/2`, so an error is
   squared at each stage (Navier–Stokes I, Corollary 1.4; the vacuum papers restore binary digits the same way).
6. **Whole numbers moved without loss** (`shear_bijective`). `(x, y) ↦ (x, y + g x)` is a bijection of `ℤ²` for
   every `g`: a remainder carried beside a value keeps a rounded map invertible (Newtonian I).
7. **Survival under summable leaks** (`survival`). A mass that loses at most `ε_k` at stage `k` keeps at least
   `c − Σ ε_k` (Newtonian I).

No `axiom`, no `sorry`.
-/

set_option autoImplicit false
noncomputable section
namespace Holonics.CascadeKernels
open Matrix Finset

section Extension
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
variable {R : Type*} [CommRing R]

/-- Powers of a block-triangular motion stay block-triangular, with the powers of the blocks on the diagonal. -/
theorem fromBlocks_upper_pow (A : Matrix m m R) (C : Matrix m n R) (B : Matrix n n R) (k : ℕ) :
    ∃ C' : Matrix m n R, (fromBlocks A C 0 B) ^ k = fromBlocks (A ^ k) C' 0 (B ^ k) := by
  induction k with
  | zero => exact ⟨0, by simp [← fromBlocks_one]⟩
  | succ k ih =>
    obtain ⟨C', h⟩ := ih
    refine ⟨A ^ k * C + C' * B, ?_⟩
    rw [pow_succ, h, fromBlocks_multiply]
    simp [pow_succ]

omit [DecidableEq m] [DecidableEq n] in
/-- The trace of a block matrix is the sum of the traces of its diagonal blocks. -/
theorem trace_blocks (A : Matrix m m R) (C : Matrix m n R) (D : Matrix n m R) (B : Matrix n n R) :
    (fromBlocks A C D B).trace = A.trace + B.trace := by
  simp [Matrix.trace, Fintype.sum_sum_type]

/-- Return counts are blind to extensions: the coupling `C` never enters the trace of a power. -/
theorem trace_extension_pow (A : Matrix m m R) (C : Matrix m n R) (B : Matrix n n R) (k : ℕ) :
    ((fromBlocks A C 0 B) ^ k).trace = (A ^ k).trace + (B ^ k).trace := by
  obtain ⟨C', h⟩ := fromBlocks_upper_pow A C B k
  rw [h, trace_blocks]

end Extension

section Share

/-- The price of a share at width `w` is the Gibbs mean price plus `w` times the entropy of the shares. -/
theorem share_price_gibbs {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (w : ℝ) (hw : 0 < w)
    (h : ι → ℝ) :
    w * Real.log (∑ j ∈ s, Real.exp (h j / w))
      = ∑ j ∈ s, (Real.exp (h j / w) / ∑ i ∈ s, Real.exp (h i / w)) * h j
        - w * ∑ j ∈ s, (Real.exp (h j / w) / ∑ i ∈ s, Real.exp (h i / w))
            * Real.log (Real.exp (h j / w) / ∑ i ∈ s, Real.exp (h i / w)) := by
  set Z := ∑ i ∈ s, Real.exp (h i / w) with hZdef
  have hZ : 0 < Z := Finset.sum_pos (fun j _ => Real.exp_pos _) hs
  have hp : ∀ j, Real.log (Real.exp (h j / w) / Z) = h j / w - Real.log Z := by
    intro j
    rw [Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
  have hsum : ∑ j ∈ s, Real.exp (h j / w) / Z = 1 := by
    rw [← Finset.sum_div, div_self hZ.ne']
  have hent : ∑ j ∈ s, (Real.exp (h j / w) / Z) * Real.log (Real.exp (h j / w) / Z)
      = (∑ j ∈ s, (Real.exp (h j / w) / Z) * h j) / w - Real.log Z := by
    simp_rw [hp, mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hent]
  field_simp
  ring

/-- Between two alternatives the share is the logistic function of the price difference over the width. -/
theorem share_two (w h₁ h₂ : ℝ) :
    Real.exp (h₁ / w) / (Real.exp (h₁ / w) + Real.exp (h₂ / w))
      = 1 / (1 + Real.exp (-((h₁ - h₂) / w))) := by
  have e : Real.exp (-((h₁ - h₂) / w)) = Real.exp (h₂ / w) / Real.exp (h₁ / w) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  have h1 : Real.exp (h₁ / w) ≠ 0 := (Real.exp_pos _).ne'
  have h2 : 0 < Real.exp (h₁ / w) + Real.exp (h₂ / w) := add_pos (Real.exp_pos _) (Real.exp_pos _)
  rw [e]
  field_simp

end Share

section Product

/-- A product from squares. -/
theorem product_from_squares {R : Type*} [CommRing R] (a b : R) :
    4 * (a * b) = (a + b) ^ 2 - (a - b) ^ 2 := by
  ring

/-- The stretch `diag(2, 1/2)` and its inverse. -/
def stretch : Matrix (Fin 2) (Fin 2) ℚ := !![2, 0; 0, 1 / 2]
/-- The inverse of `stretch`. -/
def stretchInv : Matrix (Fin 2) (Fin 2) ℚ := !![1 / 2, 0; 0, 2]
/-- The shear by `t`. -/
def shear (t : ℚ) : Matrix (Fin 2) (Fin 2) ℚ := !![1, t; 0, 1]

set_option linter.unnecessarySeqFocus false in
/-- Conjugating a shear by the stretch multiplies it by four. -/
theorem shear_conj (t : ℚ) : stretch * shear t * stretchInv = shear (4 * t) := by
  unfold stretch shear stretchInv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

set_option linter.unnecessarySeqFocus false in
/-- The commutator of the stretch and a shear by `γ / 3` is the shear by `γ`: one from two motions. -/
theorem commutator_and (γ : ℚ) :
    stretch * shear (γ / 3) * stretchInv * shear (-(γ / 3)) = shear γ := by
  rw [shear_conj]
  unfold shear
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- With the stretch absent the shear undoes itself: nothing from one motion alone. -/
theorem commutator_absent (γ : ℚ) : shear (γ / 3) * shear (-(γ / 3)) = 1 := by
  unfold shear
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

end Product

section Relay

/-- A two-delay correction leaves every state one amplification of the last error. -/
theorem deadbeat {R : Type*} [CommRing R] (A : R) (x b f : ℕ → R)
    (hx : ∀ i, x (i + 1) = A * x i + b i + f (i + 1))
    (hb : ∀ i, b (i + 1) = -(A * (A * x i + b i))) :
    ∀ i, x (i + 2) = A * f (i + 1) + f (i + 2) := by
  intro i
  rw [hx (i + 1), hb i, hx i]
  ring

/-- The restoring cubic. -/
def restore (s : ℝ) : ℝ := (3 * s - s ^ 3) / 2

theorem restore_one_add (δ : ℝ) : restore (1 + δ) - 1 = -(δ ^ 2 * (3 + δ)) / 2 := by
  unfold restore
  ring

theorem restore_neg (s : ℝ) : restore (-s) = -restore s := by
  unfold restore
  ring

/-- Near a restored value the error is squared. -/
theorem restore_error (δ : ℝ) (h : |δ| ≤ 1) : |restore (1 + δ) - 1| ≤ 2 * δ ^ 2 := by
  rw [restore_one_add]
  obtain ⟨h1, h2⟩ := abs_le.mp h
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg δ]

/-- Within a quarter of a restored value each stage at least halves the error. -/
theorem restore_halves (δ : ℝ) (h : |δ| ≤ 1 / 4) : |restore (1 + δ) - 1| ≤ |δ| / 2 := by
  have h1 : |δ| ≤ 1 := by linarith
  have h2 := restore_error δ h1
  have hsq : δ ^ 2 = |δ| ^ 2 := (sq_abs δ).symm
  nlinarith [abs_nonneg δ]

/-- A rounded shear is a bijection of the whole numbers: the remainder rides beside the value. -/
theorem shear_bijective (g : ℤ → ℤ) :
    Function.Bijective (fun p : ℤ × ℤ => (p.1, p.2 + g p.1)) := by
  constructor
  · rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    have : b = d := by linarith
    rw [this]
  · rintro ⟨a, b⟩
    exact ⟨(a, b - g a), by simp⟩

/-- A mass that leaks at most `ε k` at stage `k` keeps its start less the sum of the leaks. -/
theorem survival (c : ℝ) (ε mass : ℕ → ℝ) (h0 : mass 0 = c)
    (hstep : ∀ k, mass k - ε k ≤ mass (k + 1)) :
    ∀ n, c - ∑ k ∈ Finset.range n, ε k ≤ mass n := by
  intro n
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    linarith [hstep n]

end Relay

end Holonics.CascadeKernels
