import Mathlib

/-!
# The inverse of an invertible move is a word in the move, and a class with a part off the diagonal keeps a floor

[proved-standard] The source is the record of December 5
(`research/records/2026-12-05_THREE_ENGINES_FORCE_AN_ANALYTIC_THING_TO_BE_ALGEBRAIC_INVERSION_IS_CLOSURE_AND_A_RINGS_THREE_MOVES_ARE_THE_TURN_THE_NULL_LOCK_AND_THE_BOOST.md`,
§2 and §3). Two elementary statements behind two approaches to the Hodge conjecture.

What is proved.

1. **The inverse is a word in the move** (`unit_inv_mem`, `unit_inv_mem_of_isAlgebraic`). In an algebra over a field, an
   invertible element that is a root of a nonzero polynomial has its inverse in every subalgebra that holds it: the inverse is a
   polynomial in the element (`exists_root_coeff_zero_ne_zero` finds a polynomial with a nonzero constant term). The algebra need
   not commute. This is the step by which Kleiman reduces the Lefschetz standard conjecture to the existence of one algebraic map
   from high degree to low: the maps built from cycles are closed under composition, they act on a finite-dimensional space, so
   they are closed under inverse.
2. **In a finite group the inverse is the power one short of the order** (`inv_eq_pow_pred_card`): the inverse of a move is the
   rest of its cycle, and its cost by this route is the cycle's length.
3. **A class with a part off the diagonal keeps a floor** (`mixed_part_keeps_a_floor`). Where `c ≤ x · y` with `c > 0` and
   `y² ≤ E`, `c²/E ≤ x²`. For a unitary connection on a bundle over a Kähler manifold, `x` is the norm of the (0, 2) part of
   its curvature, `y` the norm of the (1, 1) part, `E` the energy and `c` a number fixed by the (1, 3) part of the second Chern
   character, which is the trace of the one part against the other.

Limits. Nothing here is the Hodge conjecture or a standard conjecture: no cycle, cohomology or connection is stated. Statement 3
is the inequality between the four numbers; that the (1, 3) part pairs the two curvatures is the hypothesis a consumer supplies.

The computational object is the helical pair interaction: a correspondence is a pair contact between two things, composing
correspondences is composing contacts, and an inverse built as a word in a contact is a closure of its cycle. Of the winding
guide's six general objects this touches cell holonomy and the pair; the helix, faces and placement, the tube and the tower stay
attached.

Consumers: atlas `hodge.inverse-is-a-word-in-the-move`, `hodge.off-diagonal-part-keeps-a-floor`; `hodge.face-functor-full`.

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Holonics.Hodge.InverseIsAWord

open Polynomial

section Inverse

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- [proved-standard] A unit that is a root of a nonzero polynomial is a root of one whose constant term is not zero. -/
theorem exists_root_coeff_zero_ne_zero (u : Aˣ) :
    ∀ (n : ℕ) (p : K[X]), p.natDegree = n → p ≠ 0 → aeval (u : A) p = 0 →
      ∃ q : K[X], q.coeff 0 ≠ 0 ∧ aeval (u : A) q = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hn hp hroot
    by_cases h0 : p.coeff 0 = 0
    · have hdiv : p = p.divX * X := by
        have h := p.divX_mul_X_add
        rw [h0, C_0, add_zero] at h
        exact h.symm
      have hq0 : p.divX ≠ 0 := by
        intro h
        apply hp
        rw [hdiv, h, zero_mul]
      have hqroot : aeval (u : A) p.divX = 0 := by
        have h1 : aeval (u : A) p.divX * (u : A) = 0 := by
          have h := hroot
          rw [hdiv, map_mul, aeval_X] at h
          exact h
        exact (Units.mul_left_eq_zero u).mp h1
      have hdeg : p.divX.natDegree < n := by
        have hpos : 0 < p.natDegree := by
          by_contra hle
          have hle' : p.natDegree = 0 := by omega
          have hC := Polynomial.eq_C_of_natDegree_eq_zero hle'
          apply hp
          rw [hC, h0, C_0]
        rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]
        omega
      exact ih _ hdeg p.divX rfl hq0 hqroot
    · exact ⟨p, h0, hroot⟩

/-- [proved-standard] **The inverse is a word in the move:** an invertible element that is a root of a nonzero polynomial has its
inverse in every subalgebra that holds it. -/
theorem unit_inv_mem (S : Subalgebra K A) (u : Aˣ) (hu : (u : A) ∈ S) (halg : IsAlgebraic K (u : A)) :
    ((u⁻¹ : Aˣ) : A) ∈ S := by
  obtain ⟨p, hp, hroot⟩ := halg
  obtain ⟨q, hq0, hqroot⟩ := exists_root_coeff_zero_ne_zero u p.natDegree p rfl hp hroot
  have hsplit : aeval (u : A) q.divX * (u : A) + algebraMap K A (q.coeff 0) = 0 := by
    have h := hqroot
    rw [← q.divX_mul_X_add, map_add, map_mul, aeval_X, aeval_C] at h
    exact h
  have hmem : aeval (u : A) q.divX ∈ S := by
    simpa [Polynomial.aeval_subalgebra_coe] using (aeval (⟨(u : A), hu⟩ : S) q.divX).2
  have h1 : aeval (u : A) q.divX * (u : A) = -algebraMap K A (q.coeff 0) := eq_neg_of_add_eq_zero_left hsplit
  have h2 : aeval (u : A) q.divX = -algebraMap K A (q.coeff 0) * ((u⁻¹ : Aˣ) : A) := by
    rw [← h1, mul_assoc, Units.mul_inv, mul_one]
  have hinv : ((u⁻¹ : Aˣ) : A) = -((q.coeff 0)⁻¹ • aeval (u : A) q.divX) := by
    rw [h2, Algebra.smul_def, neg_mul, mul_neg, neg_neg, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hq0, map_one, one_mul]
  rw [hinv]
  exact S.neg_mem (S.smul_mem hmem _)

/-- [proved-standard] Where every element is algebraic, as in a finite-dimensional algebra, every subalgebra is closed under the
inverses of its invertible elements. -/
theorem unit_inv_mem_of_isAlgebraic [Algebra.IsAlgebraic K A] (S : Subalgebra K A) (u : Aˣ) (hu : (u : A) ∈ S) :
    ((u⁻¹ : Aˣ) : A) ∈ S :=
  unit_inv_mem S u hu (Algebra.IsAlgebraic.isAlgebraic _)

end Inverse

/-- [proved-standard] **In a finite group the inverse is the power one short of the order.** -/
theorem inv_eq_pow_pred_card {G : Type*} [Group G] [Fintype G] (g : G) : g⁻¹ = g ^ (Fintype.card G - 1) := by
  have hpos : 0 < Fintype.card G := Fintype.card_pos
  have h : g ^ (Fintype.card G - 1) * g = 1 := by
    rw [← pow_succ, Nat.sub_add_cancel hpos, pow_card_eq_one]
  exact (eq_inv_of_mul_eq_one_left h).symm

/-- [proved-standard] **A class with a part off the diagonal keeps a floor:** where a fixed number is at most the product of two
norms and one of them is bounded by the energy, the other stays above the number's square over the energy. -/
theorem mixed_part_keeps_a_floor {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {x y c E : K}
    (hc : 0 < c) (hy : 0 ≤ y) (hxy : c ≤ x * y) (hE : y ^ 2 ≤ E) : c ^ 2 / E ≤ x ^ 2 := by
  have hypos : 0 < y := by
    rcases hy.eq_or_lt with h | h
    · rw [← h, mul_zero] at hxy
      exact absurd hxy (not_le.mpr hc)
    · exact h
  have hEpos : 0 < E := lt_of_lt_of_le (pow_pos hypos 2) hE
  rw [div_le_iff₀ hEpos]
  have h1 : c ^ 2 ≤ (x * y) ^ 2 := pow_le_pow_left₀ hc.le hxy 2
  have h2 : x ^ 2 * y ^ 2 ≤ x ^ 2 * E := mul_le_mul_of_nonneg_left hE (sq_nonneg x)
  calc c ^ 2 ≤ (x * y) ^ 2 := h1
    _ = x ^ 2 * y ^ 2 := by ring
    _ ≤ x ^ 2 * E := h2

end Holonics.Hodge.InverseIsAWord
