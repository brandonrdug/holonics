import Mathlib

/-!
# Independent legs: what several placements of one law determine

[proved-standard; formal-checked] Finite kernels read out of the December 31, 2026 series on the arithmetic
tensor curve (github.com/openai/math, `preprints/The-arithmetic-tensor-curve-December-30-2026`), stated here in
finite-dimensional linear algebra. Nothing of that series is assumed and none of its theorems is claimed here.

1. **One leg at a time gives the trace** (`sum_det_moveLeg`). Let the rows of `A` be `n` independent placements
   (legs) and let a motion `Z` act on a leg by right multiplication. Moving one leg and summing over the legs
   multiplies the alternating volume by `tr Z`. The series uses the two-leg form
   `d(g₁z, g₂) + d(g₁, g₂z) = tr ρ(z) · d(g₁, g₂)` (`two_legs`) and its `n`-leg form as the simultaneous Hecke
   equations `Σᵢ Rᵢ(z) m = tr A_v · m` (guide, "From cusp forms to global Langlands parameters"; VII, Theorem 2.1).
   Moving every leg at once multiplies the volume by the determinant (`det_allLegs`), whose coefficients in `u`
   are the equations `∏ᵢ (1 + u Rᵢ(z)) m = det(1 + u A_v) m`.
2. **Two returns that no single motion explains** (`trace_sq_two`, `no_single_return`). In rank two,
   `tr(B²) = (tr B)² − 2 det B`. So return traces `r` and `r²` at the first and second return are the traces of
   no `B` of determinant one: the second leg of the argument that detects the `SU(2)` factor (III, Theorem 14.1).
3. **A multiplicity is a count because every alternating power has a rank** (`falling_nonneg_all_iff`). For real
   `m ≥ 0`, the products `m (m − 1) ⋯ (m − k + 1)` are nonnegative for every `k` exactly when `m` is a natural
   number; `m = 3/2` gives `(3/2)(1/2)(−1/2)` on three copies (guide, "Counting the forms"; II, Theorem 1.1).
4. **What independent placements share is the form** (`pair_of_placements`, `difference_of_placements`,
   `average_of_placements`). If each placement is a form `h` plus a part orthogonal to `h` and to the other
   placements' parts, then the pairing of two placements is `‖h‖²`, their difference has squared norm the sum of
   the two excesses, and the average of `n` keeps `h` while the excess is divided by `n` (guide, "The height
   pairing": "the difference of two independent placements of the point has height `2(q − ‖h‖²)`; averaging `n`
   independent copies preserves `h` and divides `q − ‖h‖²` by `n`").

[interpretation] In the machine's terms: a response read on two independent places pairs to the law they share
and never to either place's own excess, so a law is weighed by cross-products of replicas and not by the square
of one; the crossed response of `HNN/CrossedReturn` is the two-leg volume, and a law of rank `n` needs `n` legs.

No `axiom`, no `sorry`.
-/

set_option autoImplicit false
noncomputable section
namespace Holonics.IndependentLegs
open Matrix Finset

section Legs
variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]

/-- A determinant with one row replaced, by the adjugate's column. -/
theorem det_updateRow_eq_sum (A : Matrix n n R) (i : n) (v : n → R) :
    (A.updateRow i v).det = ∑ j, A.adjugate j i * v j := by
  rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose]
  simp [mulVec, dotProduct]

/-- Moving one leg at a time by `Z` and summing over the legs multiplies the volume by `tr Z`. -/
theorem sum_det_moveLeg (A Z : Matrix n n R) :
    ∑ i, (A.updateRow i ((A * Z) i)).det = Z.trace * A.det := by
  simp_rw [det_updateRow_eq_sum]
  have h : ∑ i, ∑ j, A.adjugate j i * (A * Z) i j = (A.adjugate * (A * Z)).trace := by
    rw [Finset.sum_comm]
    simp [Matrix.trace, Matrix.mul_apply]
  rw [h, ← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
    smul_eq_mul, mul_comm]

/-- Moving every leg at once multiplies the volume by the determinant of the motion. -/
theorem det_allLegs (A Z : Matrix n n R) (u : R) :
    (A * (1 + u • Z)).det = A.det * (1 + u • Z).det :=
  det_mul _ _

end Legs

section Two
variable {R : Type*} [CommRing R]

/-- The two-leg form: `d(g₁z, g₂) + d(g₁, g₂z) = tr z · d(g₁, g₂)`. -/
theorem two_legs (A Z : Matrix (Fin 2) (Fin 2) R) :
    (A.updateRow 0 ((A * Z) 0)).det + (A.updateRow 1 ((A * Z) 1)).det = Z.trace * A.det := by
  have h := sum_det_moveLeg A Z
  rwa [Fin.sum_univ_two] at h

/-- In rank two the trace of the second return is fixed by the first and the determinant. -/
theorem trace_sq_two (B : Matrix (Fin 2) (Fin 2) R) :
    (B * B).trace = B.trace ^ 2 - 2 * B.det := by
  simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

/-- Return traces `r` and `r ^ 2` are the first and second return of no single motion of determinant one. -/
theorem no_single_return (B : Matrix (Fin 2) (Fin 2) ℝ) (hdet : B.det = 1) (r : ℝ)
    (h1 : B.trace = r) (h2 : (B * B).trace = r ^ 2) : False := by
  rw [trace_sq_two, hdet, h1] at h2
  linarith

end Two

section Count

/-- `m (m − 1) ⋯ (m − k + 1)`: `k!` times the rank of the `k`-th alternating power of a space of rank `m`. -/
def falling (m : ℝ) (k : ℕ) : ℝ := ∏ j ∈ Finset.range k, (m - j)

/-- Every alternating power has a nonnegative rank exactly when the rank is a natural number. -/
theorem falling_nonneg_all_iff (m : ℝ) (hm : 0 ≤ m) :
    (∀ k, 0 ≤ falling m k) ↔ ∃ n : ℕ, m = n := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    have hfloor : (⌊m⌋₊ : ℝ) ≤ m := Nat.floor_le hm
    have hlt : (⌊m⌋₊ : ℝ) < m := lt_of_le_of_ne hfloor (fun e => hne ⌊m⌋₊ e.symm)
    have hup : m < (⌊m⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one m
    have hk := h (⌊m⌋₊ + 2)
    unfold falling at hk
    rw [Finset.prod_range_succ] at hk
    have hpos : 0 < ∏ j ∈ Finset.range (⌊m⌋₊ + 1), (m - (j : ℝ)) := by
      apply Finset.prod_pos
      intro j hj
      have hj' : j ≤ ⌊m⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have : (j : ℝ) ≤ (⌊m⌋₊ : ℝ) := by exact_mod_cast hj'
      linarith
    have hneg : m - ((⌊m⌋₊ + 1 : ℕ) : ℝ) < 0 := by
      push_cast
      linarith
    have := mul_neg_of_pos_of_neg hpos hneg
    linarith
  · rintro ⟨n, rfl⟩ k
    unfold falling
    by_cases hk : k ≤ n
    · apply Finset.prod_nonneg
      intro j hj
      have hj' : j < k := Finset.mem_range.mp hj
      have : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_of_lt (lt_of_lt_of_le hj' hk))
      linarith
    · push Not at hk
      rw [Finset.prod_eq_zero (Finset.mem_range.mpr hk) (by simp)]

/-- The guide's example: rank `3/2` gives a negative rank on three copies. -/
theorem three_halves : falling (3 / 2) 3 < 0 := by
  unfold falling
  norm_num [Finset.prod_range_succ]

end Count

section Placements
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

/-- Two independent placements of one form pair to the form's own square. -/
theorem pair_of_placements (h e₁ e₂ : E) (h1 : ⟪h, e₁⟫ = 0) (h2 : ⟪h, e₂⟫ = 0)
    (h12 : ⟪e₁, e₂⟫ = 0) : ⟪h + e₁, h + e₂⟫ = ‖h‖ ^ 2 := by
  have h1' : ⟪e₁, h⟫ = 0 := by rw [real_inner_comm]; exact h1
  simp [inner_add_left, inner_add_right, h1', h2, h12]

/-- The difference of two independent placements holds only their excesses. -/
theorem difference_of_placements (h e₁ e₂ : E) (h12 : ⟪e₁, e₂⟫ = 0) :
    ‖(h + e₁) - (h + e₂)‖ ^ 2 = ‖e₁‖ ^ 2 + ‖e₂‖ ^ 2 := by
  have : (h + e₁) - (h + e₂) = e₁ - e₂ := by abel
  rw [this, norm_sub_sq_real, h12]
  ring

/-- Pairwise orthogonal parts add in square. -/
theorem norm_sq_sum_of_orthogonal {ι : Type*} (s : Finset ι) (e : ι → E)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪e i, e j⟫ = 0) :
    ‖∑ i ∈ s, e i‖ ^ 2 = ∑ i ∈ s, ‖e i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · exact real_inner_self_eq_norm_sq _
  · intro j hj hji
    exact horth i hi j hj (Ne.symm hji)
  · intro hni
    exact absurd hi hni

/-- The average of independent placements keeps the form and divides the excess by their number. -/
theorem average_of_placements {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (h : E) (e : ι → E)
    (hh : ∀ i ∈ s, ⟪h, e i⟫ = 0)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪e i, e j⟫ = 0) :
    ‖(s.card : ℝ)⁻¹ • ∑ i ∈ s, (h + e i)‖ ^ 2
      = ‖h‖ ^ 2 + ((s.card : ℝ)⁻¹) ^ 2 * ∑ i ∈ s, ‖e i‖ ^ 2 := by
  have hc : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_ne_zero
  have hsum : (s.card : ℝ)⁻¹ • ∑ i ∈ s, (h + e i) = h + (s.card : ℝ)⁻¹ • ∑ i ∈ s, e i := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_add, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ hc, one_smul]
  have hcross : ⟪h, (s.card : ℝ)⁻¹ • ∑ i ∈ s, e i⟫ = 0 := by
    rw [inner_smul_right, inner_sum, Finset.sum_eq_zero hh, mul_zero]
  rw [hsum, norm_add_sq_real, hcross, norm_smul, mul_pow, norm_sq_sum_of_orthogonal s e horth,
    Real.norm_eq_abs, sq_abs]
  ring

/-- With one excess `σ²` at every placement, the average of `n` has squared norm `‖h‖² + σ² / n`. -/
theorem average_of_equal_placements {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (h : E) (e : ι → E)
    (σsq : ℝ) (hh : ∀ i ∈ s, ⟪h, e i⟫ = 0)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪e i, e j⟫ = 0) (hσ : ∀ i ∈ s, ‖e i‖ ^ 2 = σsq) :
    ‖(s.card : ℝ)⁻¹ • ∑ i ∈ s, (h + e i)‖ ^ 2 = ‖h‖ ^ 2 + σsq / s.card := by
  have hc : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_ne_zero
  rw [average_of_placements s hs h e hh horth, Finset.sum_congr rfl hσ, Finset.sum_const,
    nsmul_eq_mul]
  field_simp

end Placements

end Holonics.IndependentLegs
