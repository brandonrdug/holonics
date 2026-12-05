import Mathlib

/-!
# On a secant line the Hankel rows of a Chern character have one kernel line, and in genus three every character has one

[proved-derived] Source: the record of December 5 on the wall at genus four
(`research/records/2026-12-05_AT_GENUS_FOUR_THE_NUMBERS_PASS_ON_EVERY_SECANT_LINE_AND_THE_ABEL_JACOBI_OBJECTS_FAIL_MARKMANS_KERNEL_EQUALITY_IN_THE_ONE_DIRECTION_OFF_THE_JACOBIAN_LOCUS.md`),
landmark 2 of the plan for the five statements. On a principally polarized abelian `g`-fold, take a Chern character that is a
polynomial in `Θ`, `ch = Σ s_k·Θ^k/k!`. The record's receipt computes, in exact arithmetic on the exterior algebra, that the
kernel of contraction with `ch` on `HT²(X) = H²(O) ⊕ H¹(T) ⊕ H⁰(⋀²T)` is `S²B ⊕ ⋀²B ⊗ ker H`, where `H` is the `(g − 1) × 3`
Hankel matrix with rows `(s_k, s_(k+1), s_(k+2))`. This file proves the part of that statement that is about the numbers `s`.

What is proved.

1. **The secant recursion is the kernel vector** (`rows_kill_iff`): every Hankel row is killed by `(N, −T, 1)` exactly when
   `s_(k+2) = T·s_(k+1) − N·s_k` for all `k`, the test for a point of the secant line through `exp(λΘ)`, `exp(λ̄Θ)` with
   trace `T` and norm `N` (the genus-four record of December 5).
2. **The first minor is the norm form** (`minor_eq`, `normForm_pos`): on the recursion, `s₀·s₂ − s₁² = −(N·s₀² − T·s₀·s₁ + s₁²)`,
   and the norm form is positive off zero when `T² < 4N` (`4·Q(x, y) = (2y − Tx)² + (4N − T²)·x²`).
3. **One kernel line** (`kernel_is_the_line`, `line_in_kernel`): so when `T² < 4N` and `(s₀, s₁) ≠ 0`, a vector killing the first
   two rows is a multiple of `(N, −T, 1)`, and every multiple kills every row. With `g − 1 ≥ 2` rows the kernel of `H` is one
   line, and the kernel of contraction has dimension `g(g+1)/2 + g(g−1)/2 = g²` (`weil_count`), the dimension of the period
   domain of abelian `2g`-folds of Weil type.
4. **Genus three is automatic** (`genus_three_kernel`): two rows always have a kernel vector, the cross product of the rows. So
   in genus three every character has a kernel of contraction of dimension at least 9, and Markman's count of 9 is a fact about
   rank, not about the secant line.
5. **Genus four is not** (`generic_genus_four`): the character `(1, 2, 3, 5, 7)` has three independent rows, so its kernel of
   contraction is the symmetric part alone (dimension 10).

Limits: the identification of contraction on `HT²` with `S²B ⊕ ⋀²B ⊗ H` is the receipt's computation, not built here (Mathlib
has the exterior algebra and its contraction, but not the Hochschild–Kostant–Rosenberg action); the obstruction map, the Atiyah
class and semiregularity are not stated.

Computational object: the three copies of `⋀²B` in the second Hochschild cohomology read a character through three shifts of
its sequence; a secant line is the one place where a fixed mixture of the three shifts reads nothing.

Consumers: atlas `hodge.contraction-kernel-is-weil-sized-on-a-secant-line`.
-/

namespace HolonicsResearch.Hodge.SecantKernel

/-- The secant recursion with trace `T` and norm `N`. -/
def Secant (s : ℕ → ℚ) (T N : ℚ) : Prop :=
  ∀ k, s (k + 2) = T * s (k + 1) - N * s k

/-- The `k`-th Hankel row of `s` read against `(x, y, z)`. -/
def row (s : ℕ → ℚ) (k : ℕ) (x y z : ℚ) : ℚ :=
  x * s k + y * s (k + 1) + z * s (k + 2)

/-- Every Hankel row is killed by `(N, −T, 1)` exactly on the secant recursion. -/
theorem rows_kill_iff (s : ℕ → ℚ) (T N : ℚ) :
    (∀ k, row s k N (-T) 1 = 0) ↔ Secant s T N := by
  constructor
  · intro h k
    have := h k
    simp only [row] at this
    linarith
  · intro h k
    simp only [row, h k]
    ring

/-- On the recursion the first minor is minus the norm form. -/
theorem minor_eq {s : ℕ → ℚ} {T N : ℚ} (h : Secant s T N) :
    s 0 * s 2 - s 1 ^ 2 = -(N * s 0 ^ 2 - T * s 0 * s 1 + s 1 ^ 2) := by
  rw [h 0]
  ring

/-- The norm form of an imaginary quadratic secant is positive off zero. -/
theorem normForm_pos {T N x y : ℚ} (hd : T ^ 2 < 4 * N) (hxy : x ≠ 0 ∨ y ≠ 0) :
    0 < N * x ^ 2 - T * x * y + y ^ 2 := by
  have key : 4 * (N * x ^ 2 - T * x * y + y ^ 2) = (2 * y - T * x) ^ 2 + (4 * N - T ^ 2) * x ^ 2 := by ring
  rcases hxy with hx | hy
  · have hx2 : 0 < x ^ 2 := by positivity
    have : 0 < (4 * N - T ^ 2) * x ^ 2 := mul_pos (by linarith) hx2
    nlinarith [sq_nonneg (2 * y - T * x)]
  · by_cases hx : x = 0
    · subst hx
      have : 0 < y ^ 2 := by positivity
      nlinarith
    · have hx2 : 0 < x ^ 2 := by positivity
      have : 0 < (4 * N - T ^ 2) * x ^ 2 := mul_pos (by linarith) hx2
      nlinarith [sq_nonneg (2 * y - T * x)]

/-- On an imaginary quadratic secant with `(s₀, s₁) ≠ 0`, a vector killing the first two rows is a multiple of `(N, −T, 1)`. -/
theorem kernel_is_the_line {s : ℕ → ℚ} {T N : ℚ} (h : Secant s T N) (hd : T ^ 2 < 4 * N)
    (hs : s 0 ≠ 0 ∨ s 1 ≠ 0) {x y z : ℚ} (h0 : row s 0 x y z = 0) (h1 : row s 1 x y z = 0) :
    x = z * N ∧ y = -(z * T) := by
  set u := x - z * N
  set w := y + z * T
  have e0 : u * s 0 + w * s 1 = 0 := by
    have := h 0
    simp only [row] at h0
    simp only [u, w]
    rw [this] at h0
    linarith
  have e1 : u * s 1 + w * s 2 = 0 := by
    have := h 1
    simp only [row] at h1
    simp only [u, w]
    rw [this] at h1
    have h2 := h 0
    nlinarith [h1, h2]
  have hD : s 0 * s 2 - s 1 ^ 2 ≠ 0 := by
    rw [minor_eq h]
    have := normForm_pos (x := s 0) (y := s 1) hd hs
    linarith
  have hu : u * (s 0 * s 2 - s 1 ^ 2) = 0 := by linear_combination s 2 * e0 - s 1 * e1
  have hw : w * (s 0 * s 2 - s 1 ^ 2) = 0 := by linear_combination s 0 * e1 - s 1 * e0
  have hu0 : u = 0 := by
    rcases mul_eq_zero.mp hu with h' | h'
    · exact h'
    · exact absurd h' hD
  have hw0 : w = 0 := by
    rcases mul_eq_zero.mp hw with h' | h'
    · exact h'
    · exact absurd h' hD
  constructor
  · simp only [u] at hu0
    linarith
  · simp only [w] at hw0
    linarith

/-- Every multiple of `(N, −T, 1)` kills every row of a secant sequence. -/
theorem line_in_kernel {s : ℕ → ℚ} {T N : ℚ} (h : Secant s T N) (z : ℚ) (k : ℕ) :
    row s k (z * N) (-(z * T)) z = 0 := by
  have := (rows_kill_iff s T N).mpr h k
  simp only [row] at this ⊢
  linear_combination z * this

/-- The symmetric part and one copy of `⋀²B` make `g²`. -/
theorem weil_count (g : ℕ) : g * (g + 1) / 2 + g * (g - 1) / 2 = g ^ 2 := by
  rcases Nat.even_or_odd g with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rcases m with _ | m
    · simp
    · have h1 : (m + 1 + (m + 1)) * (m + 1 + (m + 1) + 1) / 2 = (m + 1) * (2 * m + 3) := by
        rw [show (m + 1 + (m + 1)) * (m + 1 + (m + 1) + 1) = 2 * ((m + 1) * (2 * m + 3)) by ring]
        omega
      have h2 : (m + 1 + (m + 1)) * (m + 1 + (m + 1) - 1) / 2 = (m + 1) * (2 * m + 1) := by
        rw [show m + 1 + (m + 1) - 1 = 2 * m + 1 by omega,
          show (m + 1 + (m + 1)) * (2 * m + 1) = 2 * ((m + 1) * (2 * m + 1)) by ring]
        omega
      rw [h1, h2]
      ring
  · have h1 : (2 * m + 1) * (2 * m + 1 + 1) / 2 = (2 * m + 1) * (m + 1) := by
      rw [show (2 * m + 1) * (2 * m + 1 + 1) = 2 * ((2 * m + 1) * (m + 1)) by ring]
      omega
    have h2 : (2 * m + 1) * (2 * m + 1 - 1) / 2 = (2 * m + 1) * m := by
      rw [show 2 * m + 1 - 1 = 2 * m by omega,
        show (2 * m + 1) * (2 * m) = 2 * ((2 * m + 1) * m) by ring]
      omega
    rw [h1, h2]
    ring

/-- In genus three every character has a kernel vector: the cross product of its two rows. -/
theorem genus_three_kernel (s : ℕ → ℚ) :
    row s 0 (s 1 * s 3 - s 2 * s 2) (s 2 * s 1 - s 0 * s 3) (s 0 * s 2 - s 1 * s 1) = 0 ∧
      row s 1 (s 1 * s 3 - s 2 * s 2) (s 2 * s 1 - s 0 * s 3) (s 0 * s 2 - s 1 * s 1) = 0 := by
  constructor <;> simp only [row] <;> ring

/-- In genus four a character off every secant line can have three independent rows: `(1, 2, 3, 5, 7)`. -/
theorem generic_genus_four {x y z : ℚ}
    (h0 : x * 1 + y * 2 + z * 3 = 0) (h1 : x * 2 + y * 3 + z * 5 = 0) (h2 : x * 3 + y * 5 + z * 7 = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

end HolonicsResearch.Hodge.SecantKernel
