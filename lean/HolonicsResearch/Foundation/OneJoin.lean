import Mathlib

/-!
# Strings join where identical strings count once, a held variance answers, walks or runs away by its keep, and a change of tempo shifts a geometric bank

Source: the record
`2026-11-30_A_STRING_IS_READ_THROUGH_ITS_SYMBOLS_CHART_STRINGS_JOIN_WHERE_IDENTICAL_ONES_COUNT_ONCE_A_SHARED_CLOCK_BOUNDS_THE_DRIFT_A_CHAIN_WALKS_AND_A_CHANGE_OF_TEMPO_SHIFTS_THE_BANK.md`
(atlas `holarchy.join-counts-identical-strings-once`, `deposition.held-variance-three-fates`,
`wave.tempo-shifts-geometric-bank`). The coherent factor `N²` stands as
`holarchy.conductor-coherent-factor` (`Foundation/Orchestration`), and the dispersion's two signs as
`wave.dispersion-two-signs` (`Foundation/ConeSection`).

What is proved.

1. **A join of strings in the exponent is idempotent where its grips sum to one**
   (`log_join_idempotent`): `Σ_k w_k • z = z` when `Σ_k w_k = 1`. With every grip one, `N` copies of
   one string give `N • z` (`grip_one_copies`): the string's face at temperature `1/N`, a temperature
   handed in by the count of copies.
2. **The participation ratio lies between one and the count** (`participation_bounds`): for
   nonnegative `λ`, `Σ λ² ≤ (Σ λ)²` and `(Σ λ)² ≤ n Σ λ²`. Read on the eigenvalues of the strings' Gram
   matrix, `N_eff = (Σ λ)²/Σ λ²` is one for copies of one string and `n` for orthogonal strings, so
   grips of `N_eff/N` count identical strings once and distinct ones each.
3. **A held variance answers, walks or runs away by its keep** (`chain_variance`,
   `answered_variance_bounded`, `runaway_variance_grows`): under `v₀ = 0`, `v_(n+1) = a² v_n + s` with
   `s ≥ 0`. At `a² = 1` the variance is `n s` (a chain: each step's error is carried, a random walk). At
   `a² < 1` it stays under `s/(1 − a²)` (a clock or a stiff direction: each step's error is answered).
   At `a² ≥ 1` it is at least `n s`. A shared clock is `a = 0`: the variance is `s` at every step.
4. **A change of tempo shifts a geometric bank** (`tempo_shifts_bank`): with periods `P₀ r^j`, a voice
   sped by `r^m` meets the bank at `P₀ r^(j − m)`, the same circles moved by `m`.
-/

namespace Holonics.OneJoin

open Finset

theorem log_join_idempotent {ι V : Type*} [AddCommGroup V] [Module ℝ V] (s : Finset ι) (w : ι → ℝ)
    (hw : ∑ k ∈ s, w k = 1) (z : V) : ∑ k ∈ s, w k • z = z := by
  rw [← Finset.sum_smul, hw, one_smul]

theorem grip_one_copies {V : Type*} [AddCommGroup V] [Module ℝ V] (n : ℕ) (z : V) :
    ∑ _k : Fin n, (1 : ℝ) • z = (n : ℝ) • z := by
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul, Nat.cast_smul_eq_nsmul]

theorem participation_bounds {n : ℕ} (l : Fin n → ℝ) (hl : ∀ i, 0 ≤ l i) :
    ∑ i, l i ^ 2 ≤ (∑ i, l i) ^ 2 ∧ (∑ i, l i) ^ 2 ≤ n * ∑ i, l i ^ 2 := by
  constructor
  · have h : ∀ i ∈ (univ : Finset (Fin n)), l i ^ 2 ≤ l i * ∑ j, l j := by
      intro i hi
      rw [sq]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun j _ => hl j) hi) (hl i)
    calc ∑ i, l i ^ 2 ≤ ∑ i, l i * ∑ j, l j := Finset.sum_le_sum h
      _ = (∑ i, l i) ^ 2 := by rw [← Finset.sum_mul, sq]
  · have h := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n)) l (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h
    linarith [h]

/-- The variance a held error reaches after `n` steps, kept by `a` and fed `s` a step. -/
def heldVariance (a s : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => a ^ 2 * heldVariance a s n + s

theorem chain_variance (a s : ℝ) (ha : a ^ 2 = 1) (n : ℕ) : heldVariance a s n = n * s := by
  induction n with
  | zero => simp [heldVariance]
  | succ n ih => simp only [heldVariance, ha, ih, one_mul]; push_cast; ring

theorem answered_variance_bounded (a s : ℝ) (ha : a ^ 2 < 1) (hs : 0 ≤ s) (n : ℕ) :
    heldVariance a s n ≤ s / (1 - a ^ 2) := by
  have hd : 0 < 1 - a ^ 2 := by linarith
  induction n with
  | zero => simp only [heldVariance]; exact div_nonneg hs hd.le
  | succ n ih =>
    simp only [heldVariance]
    have h2 : 0 ≤ a ^ 2 := sq_nonneg a
    calc a ^ 2 * heldVariance a s n + s ≤ a ^ 2 * (s / (1 - a ^ 2)) + s := by
          have := mul_le_mul_of_nonneg_left ih h2; linarith
      _ = s / (1 - a ^ 2) := by field_simp; ring

theorem runaway_variance_grows (a s : ℝ) (ha : 1 ≤ a ^ 2) (hs : 0 ≤ s) (n : ℕ) :
    (n : ℝ) * s ≤ heldVariance a s n := by
  induction n with
  | zero => simp [heldVariance]
  | succ n ih =>
    simp only [heldVariance]
    have hv : 0 ≤ heldVariance a s n := le_trans (mul_nonneg (Nat.cast_nonneg n) hs) ih
    have : heldVariance a s n ≤ a ^ 2 * heldVariance a s n := le_mul_of_one_le_left hv ha
    push_cast; linarith

theorem tempo_shifts_bank (P₀ r : ℝ) (hr : r ≠ 0) (j m : ℤ) :
    P₀ * r ^ j / r ^ m = P₀ * r ^ (j - m) := by
  rw [zpow_sub₀ hr, mul_div_assoc]

end Holonics.OneJoin
