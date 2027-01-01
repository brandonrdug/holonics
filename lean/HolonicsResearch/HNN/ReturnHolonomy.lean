import Mathlib

/-!
# Returns that carry a transport: the trace formula with coefficients, in finite form

[proved-standard; formal-checked] A return map `f` of a finite set of occurrences, with a transport `ρ x` (a
matrix) carried across each step, has the transfer operator `twisted f ρ` on `X × ι`. Its powers are read off the
holonomy `hol f ρ n x = ρ x · ρ (f x) ⋯ ρ (f^[n-1] x)` (`twisted_pow`), so

  `tr (twisted f ρ)ⁿ = Σ_{x : f^[n] x = x} tr (hol f ρ n x)`   (`trace_twisted_pow`):

every return of `n` steps contributes the trace of what it carried round. With the trivial transport this is the
count of closed aeons of `Holonics/Aeon/Production/Zeta.trace_pow_mapMatrix`; with a transport it is the finite
twin of a trace formula with coefficients, where each prime contributes the trace of its return in the coefficient
(the arithmetic tensor curve, December 30, 2026, github.com/openai/math: Paper IV, §2.4; guide, "Local parameters
and the divisor with coefficients"). None of that series is assumed here.

Three companions.

* **A two-step return is one return at twice the period** (`det_two_step`): for a step `A` out and a step `B` back,
  `det (1 − u [[0, A], [B, 0]]) = det (1 − u² · B A)`. The Euler factor of a cycle sees only its holonomy.
* **Return counts add under a share and multiply under a tilt** (`trace_pow_kronecker`, with
  `CascadeKernels.trace_extension_pow` for the sum): `tr (A ⊗ B)ⁿ = tr Aⁿ · tr Bⁿ`. Sum and product are operations
  on laws, read on their returns.
* **The lengths of runs are a second difference** (`min_second_difference`, `blocks_of_length`): with
  `F k = Σ_i min (b_i) k`, the number of runs of length exactly `k` is `2 F k − F (k − 1) − F (k + 1)` (the series
  reads the lengths of monodromy blocks this way from pairings with a block of length `k`; VIII, §3).

A fourth: **the clock of a level is a return time** (`sum_returnTime`, Kac's lemma in finite form). For a
permutation every orbit of which meets a section `S`, the first return times to `S` add up to the whole, so the mean
return time is `|X| / |S|`. A level of units is the first-return map of the stream to its unit boundaries, and the
clock of the level is this mean.

No `axiom`, no `sorry`.
-/

set_option autoImplicit false
noncomputable section
namespace Holonics.ReturnHolonomy
open Matrix Finset

section Transport
variable {X ι R : Type*} [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι] [CommRing R]

/-- The transfer operator of a return map `f` carrying the transport `ρ x` across the step from `x`. -/
def twisted (f : X → X) (ρ : X → Matrix ι ι R) : Matrix (X × ι) (X × ι) R :=
  fun p q => if f p.1 = q.1 then ρ p.1 p.2 q.2 else 0

/-- What `n` steps from `x` carry: `ρ x · ρ (f x) ⋯`. -/
def hol (f : X → X) (ρ : X → Matrix ι ι R) : ℕ → X → Matrix ι ι R
  | 0, _ => 1
  | n + 1, x => ρ x * hol f ρ n (f x)

/-- The powers of the transfer operator are the holonomies along the orbit. -/
theorem twisted_pow (f : X → X) (ρ : X → Matrix ι ι R) (n : ℕ) (p q : X × ι) :
    (twisted f ρ ^ n) p q = if f^[n] p.1 = q.1 then hol f ρ n p.1 p.2 q.2 else 0 := by
  induction n generalizing p q with
  | zero =>
    simp only [pow_zero, Function.iterate_zero, id_eq, hol]
    rw [Matrix.one_apply, Matrix.one_apply]
    by_cases h1 : p.1 = q.1
    · by_cases h2 : p.2 = q.2
      · have : p = q := Prod.ext h1 h2
        simp [this]
      · have : p ≠ q := fun h => h2 (by rw [h])
        simp [h1, h2, this]
    · have : p ≠ q := fun h => h1 (by rw [h])
      simp [h1, this]
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [ih, twisted]
    rw [Finset.sum_eq_single (f p.1)]
    · by_cases h : f^[n] (f p.1) = q.1
      · simp [h, hol, Matrix.mul_apply, Function.iterate_succ_apply]
      · simp [h, Function.iterate_succ_apply]
    · intro z _ hz
      simp [Ne.symm hz]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- The trace formula with coefficients: each return of `n` steps contributes the trace of its holonomy. -/
theorem trace_twisted_pow (f : X → X) (ρ : X → Matrix ι ι R) (n : ℕ) :
    (twisted f ρ ^ n).trace = ∑ x, if f^[n] x = x then (hol f ρ n x).trace else 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, twisted_pow, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : f^[n] x = x <;> simp [h]

end Transport

section TwoStep
variable {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [CommRing R]

/-- A step out and a step back make one return at twice the period, with the holonomy `B * A`. -/
theorem det_two_step (A : Matrix m n R) (B : Matrix n m R) (u : R) :
    (1 - u • fromBlocks (0 : Matrix m m R) A B (0 : Matrix n n R)).det
      = (1 - (u * u) • (B * A)).det := by
  have h : (1 : Matrix (m ⊕ n) (m ⊕ n) R) - u • fromBlocks (0 : Matrix m m R) A B (0 : Matrix n n R)
      = fromBlocks 1 (-(u • A)) (-(u • B)) 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply]
  rw [h, det_fromBlocks_one₁₁]
  congr 1
  simp [Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-- Return counts multiply under a tilt. -/
theorem trace_pow_kronecker (A : Matrix m m R) (B : Matrix n n R) (k : ℕ) :
    ((kroneckerMap (· * ·) A B) ^ k).trace = (A ^ k).trace * (B ^ k).trace := by
  have h : (kroneckerMap (· * ·) A B) ^ k = kroneckerMap (· * ·) (A ^ k) (B ^ k) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, pow_succ, pow_succ, ← mul_kronecker_mul]
  rw [h, trace_kronecker]

end TwoStep

section Runs

/-- For one run of length `b`: the second difference of `min b k` in `k` is one at `k = b` and nought elsewhere. -/
theorem min_second_difference (b k : ℕ) (hk : 1 ≤ k) :
    2 * (min b k : ℤ) - (min b (k - 1) : ℕ) - (min b (k + 1) : ℕ) = if b = k then 1 else 0 := by
  rcases lt_trichotomy b k with h | h | h
  · have h1 : min b k = b := min_eq_left (le_of_lt h)
    have h2 : min b (k - 1) = b := min_eq_left (by omega)
    have h3 : min b (k + 1) = b := min_eq_left (by omega)
    have hne : b ≠ k := ne_of_lt h
    rw [h2, h3, if_neg hne]
    have : (min (b : ℤ) (k : ℤ)) = b := min_eq_left (by exact_mod_cast le_of_lt h)
    rw [this]
    ring
  · subst h
    have h2 : min b (b - 1) = b - 1 := min_eq_right (by omega)
    have h3 : min b (b + 1) = b := min_eq_left (by omega)
    rw [h2, h3, if_pos rfl, min_self]
    have : ((b - 1 : ℕ) : ℤ) = (b : ℤ) - 1 := by omega
    rw [this]
    ring
  · have h2 : min b (k - 1) = k - 1 := min_eq_right (by omega)
    have h3 : min b (k + 1) = k + 1 := min_eq_right (by omega)
    have hne : b ≠ k := ne_of_gt h
    rw [h2, h3, if_neg hne]
    have hm : (min (b : ℤ) (k : ℤ)) = k := min_eq_right (by exact_mod_cast le_of_lt h)
    have : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
    rw [hm, this]
    push_cast
    ring

/-- The number of runs of length exactly `k` is the second difference of `F k = Σ min (b i) k`. -/
theorem blocks_of_length {ι : Type*} (s : Finset ι) (b : ι → ℕ) (k : ℕ) (hk : 1 ≤ k) :
    ((s.filter fun i => b i = k).card : ℤ)
      = 2 * ∑ i ∈ s, (min (b i : ℤ) (k : ℤ)) - ∑ i ∈ s, ((min (b i) (k - 1) : ℕ) : ℤ)
        - ∑ i ∈ s, ((min (b i) (k + 1) : ℕ) : ℤ) := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (min_second_difference (b i) k hk).symm

end Runs

section Sections
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The first return time to the section `S`, for a permutation every orbit of which meets `S`. -/
def returnTime (f : Equiv.Perm X) (S : Finset X) (h : ∀ x, ∃ n, 0 < n ∧ (f ^ n) x ∈ S) (x : X) : ℕ :=
  Nat.find (h x)

omit [Fintype X] [DecidableEq X] in
theorem pow_inv_pow (f : Equiv.Perm X) {m b : ℕ} (hm : m ≤ b) (y : X) :
    (f ^ m) (((f ^ b)⁻¹) y) = ((f ^ (b - m))⁻¹) y := by
  have hb : f ^ b = f ^ (b - m) * f ^ m := by rw [← pow_add, Nat.sub_add_cancel hm]
  have : f ^ m * (f ^ b)⁻¹ = (f ^ (b - m))⁻¹ := by rw [hb, _root_.mul_inv_rev, mul_inv_cancel_left]
  rw [← Equiv.Perm.mul_apply, this]

omit [Fintype X] [DecidableEq X] in
theorem inv_pow_pow (f : Equiv.Perm X) {j k : ℕ} (hj : j ≤ k) (x : X) :
    ((f ^ j)⁻¹) ((f ^ k) x) = (f ^ (k - j)) x := by
  have hk : f ^ k = f ^ j * f ^ (k - j) := by rw [← pow_add, Nat.add_sub_cancel' hj]
  have : (f ^ j)⁻¹ * f ^ k = f ^ (k - j) := by rw [hk, inv_mul_cancel_left]
  rw [← Equiv.Perm.mul_apply, this]

omit [DecidableEq X] in
/-- Every point was last in the section some number of steps ago. -/
theorem last_visit (f : Equiv.Perm X) (S : Finset X) (h : ∀ x, ∃ n, 0 < n ∧ (f ^ n) x ∈ S) (y : X) :
    ∃ k, ((f ^ k)⁻¹) y ∈ S := by
  obtain ⟨n, _, hn⟩ := h y
  obtain ⟨m, hm⟩ : ∃ m, orderOf f = m + 1 := Nat.exists_eq_succ_of_ne_zero (orderOf_pos f).ne'
  refine ⟨n * m, ?_⟩
  have h1 : f ^ (n * m) * f ^ n = 1 := by
    rw [← pow_add, show n * m + n = (m + 1) * n by ring, ← hm, pow_mul, pow_orderOf_eq_one, one_pow]
  rw [inv_eq_of_mul_eq_one_right h1]
  exact hn

/-- **The clock of a level is a return time** (Kac's lemma, finite form): the first return times to a section
that every orbit meets add up to the whole. The mean return time is the reciprocal of the section's measure. -/
theorem sum_returnTime (f : Equiv.Perm X) (S : Finset X) (h : ∀ x, ∃ n, 0 < n ∧ (f ^ n) x ∈ S) :
    ∑ x ∈ S, returnTime f S h x = Fintype.card X := by
  have hb := last_visit f S h
  have key : (S.sigma fun x => Finset.range (returnTime f S h x)).card = (Finset.univ : Finset X).card := by
    refine Finset.card_nbij' (fun p => (f ^ p.2) p.1)
      (fun y => ⟨((f ^ Nat.find (hb y))⁻¹) y, Nat.find (hb y)⟩) ?_ ?_ ?_ ?_
    · intro p _
      exact Finset.mem_coe.2 (Finset.mem_univ _)
    · intro y _
      refine Finset.mem_coe.2 (Finset.mem_sigma.2 ⟨Nat.find_spec (hb y), Finset.mem_range.2 ?_⟩)
      refine (Nat.lt_find_iff (h _) _).2 fun m hm hmS => ?_
      rw [pow_inv_pow f hm y] at hmS
      exact Nat.find_min (hb y) (Nat.sub_lt_of_pos_le hmS.1 hm) hmS.2
    · rintro ⟨x, k⟩ hp
      obtain ⟨hx, hk⟩ := Finset.mem_sigma.1 (Finset.mem_coe.1 hp)
      have hk' : k < Nat.find (h x) := Finset.mem_range.1 hk
      have hfind : Nat.find (hb ((f ^ k) x)) = k := by
        refine (Nat.find_eq_iff (hb _)).2 ⟨?_, fun j hj hjS => ?_⟩
        · simpa using hx
        · rw [inv_pow_pow f (le_of_lt hj) x] at hjS
          exact Nat.find_min (h x) (lt_of_le_of_lt (Nat.sub_le k j) hk') ⟨Nat.sub_pos_of_lt hj, hjS⟩
      simp [hfind]
    · intro y _
      simp
  rw [← Finset.card_univ, ← key, Finset.card_sigma]
  simp [returnTime]

end Sections

end Holonics.ReturnHolonomy
