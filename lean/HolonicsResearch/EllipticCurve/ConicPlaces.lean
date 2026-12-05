import Mathlib
import Holonics.Compression.Landmark.SiteKind

/-!
# A conic's kind at each place: the sort of `siteKind` at the real place, a count at a prime ring, and one product law

[proved-standard] The source is the record of December 5
(`research/records/2026-12-05_THREE_ENGINES_FORCE_AN_ANALYTIC_THING_TO_BE_ALGEBRAIC_INVERSION_IS_CLOSURE_AND_A_RINGS_THREE_MOVES_ARE_THE_TURN_THE_NULL_LOCK_AND_THE_BOOST.md`,
§5 and §9). A transport of two strands with trace `a` and determinant `q` has the binary form `x² − a·x·y + q·y²`, whose
discriminant `a² − 4q` is what `Holonics.Compression.Landmark.SiteKind.siteKind` sorts by sign. The same form is sorted at each
prime ring, and the sorts at different places are bound by one law.

What is proved.

1. **The real place** (`rotation_iff_no_real_root`, `boost_iff_two_real_roots`): for a positive determinant the transport is a
   turn exactly where `x² − a·x + q` has no real zero, and a boost exactly where it has two.
2. **A prime ring** (`card_fixed_directions`): on a ring of an odd prime `p` of sites the count of zeros of `x² − t·x + d` is the
   Legendre symbol of `t² − 4d` plus one: two (boost), one (null lock), none (turn).
3. **Every good prime has a point** (`conic_point_at_good_prime`): `a·x² + b·y² = 1` is solved on the ring of every odd prime
   that divides neither coefficient, so a conic's arithmetic stands at finitely many places.
4. **The product law between two rings** (`kinds_of_two_rings_multiply_to_one`): for distinct odd primes `p` and `q`, the kind
   ring `p` reads in `q`, the kind ring `q` reads in `p`, and the sign the pair fixes at the place two multiply to one. This is
   quadratic reciprocity, the first case of Hilbert's reciprocity. Its consequences `kinds_agree_of_one_mod_four` and
   `kinds_oppose_of_three_mod_four` are Mathlib's `legendreSym.quadratic_reciprocity_one_mod_four` and
   `legendreSym.quadratic_reciprocity_three_mod_four`.

Limits: no `p`-adic field and no Hilbert symbol at a prime dividing a coefficient is stated; the place two enters only as the
sign `(−1)^((p/2)·(q/2))`; Hasse and Minkowski's theorem is not restated. The count of every point of a conic at a good prime,
`p + 1`, is `Holonics.EllipticCurve.FamilyTunnellProjectiveNeighbors.projectiveConicDirections_card` for the tree's family.

Computational object: the kind of a transport of two strands, read on the reals and on a ring of a prime number of sites.

Consumers: atlas `bsd.site-kind-is-the-conics-real-place`, `bsd.conic-kinds-of-two-rings-multiply-to-one`.

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Holonics.EllipticCurve.ConicPlaces

open Polynomial
open Holonics.Compression.Landmark.SiteKind

/-! ## 1. The real place -/

/-- [proved-standard] With a positive determinant, a transport of two strands is a turn exactly where its form has no real
zero. -/
theorem rotation_iff_no_real_root {a q : ℝ} (hq : 0 < q) :
    siteKind a q = Kind.rotation ↔ ∀ x : ℝ, x ^ 2 - a * x + q ≠ 0 := by
  rw [siteKind_of_pos hq]
  constructor
  · intro h x hx
    have hlt : a ^ 2 < 4 * q := by
      by_contra hc
      rw [if_neg hc] at h
      split_ifs at h
    nlinarith [sq_nonneg (2 * x - a)]
  · intro h
    by_contra hc
    have hge : 4 * q ≤ a ^ 2 := by
      by_contra hlt
      exact hc (by rw [if_pos (not_le.mp hlt)])
    refine h ((a + Real.sqrt (a ^ 2 - 4 * q)) / 2) ?_
    have hs : Real.sqrt (a ^ 2 - 4 * q) ^ 2 = a ^ 2 - 4 * q := Real.sq_sqrt (by linarith)
    nlinarith [hs]

/-- [proved-standard] With a positive determinant, a transport of two strands is a boost exactly where its form has two real
zeros. -/
theorem boost_iff_two_real_roots {a q : ℝ} (hq : 0 < q) :
    siteKind a q = Kind.boost ↔ ∃ x y : ℝ, x ≠ y ∧ x ^ 2 - a * x + q = 0 ∧ y ^ 2 - a * y + q = 0 := by
  rw [siteKind_of_pos hq]
  constructor
  · intro h
    have hgt : 4 * q < a ^ 2 := by
      by_contra hc
      rcases lt_or_eq_of_le (not_lt.mp hc) with h1 | h1
      · rw [if_pos h1] at h; exact absurd h (by decide)
      · rw [if_neg (by rw [h1]; exact lt_irrefl _), if_pos h1] at h; exact absurd h (by decide)
    have hpos : 0 < a ^ 2 - 4 * q := by linarith
    have hs : Real.sqrt (a ^ 2 - 4 * q) ^ 2 = a ^ 2 - 4 * q := Real.sq_sqrt hpos.le
    have hsp : 0 < Real.sqrt (a ^ 2 - 4 * q) := Real.sqrt_pos.mpr hpos
    refine ⟨(a + Real.sqrt (a ^ 2 - 4 * q)) / 2, (a - Real.sqrt (a ^ 2 - 4 * q)) / 2, ?_, ?_, ?_⟩
    · intro heq
      linarith
    · nlinarith [hs]
    · nlinarith [hs]
  · rintro ⟨x, y, hxy, hx, hy⟩
    have hsum : (x - y) * (x + y - a) = 0 := by linear_combination hx - hy
    have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have ha : a = x + y := by
      have := (mul_eq_zero.mp hsum).resolve_left hne
      linarith
    have hgt : 4 * q < a ^ 2 := by
      have hq' : q = x * y := by rw [ha] at hx; nlinarith [hx]
      rw [ha, hq']
      nlinarith [sq_pos_of_ne_zero hne]
    rw [if_neg (not_lt.mpr hgt.le), if_neg (ne_of_gt hgt)]

/-! ## 2. A prime ring -/

variable {p : ℕ} [Fact p.Prime]

/-- [proved-standard] On a ring of an odd prime number of sites, the zeros of `x² − t·x + d` number the Legendre symbol of the
discriminant plus one. -/
theorem card_fixed_directions (hp : p ≠ 2) (t d : ℤ) :
    ((Finset.univ.filter fun x : ZMod p => x ^ 2 - (t : ZMod p) * x + (d : ZMod p) = 0).card : ℤ) =
      legendreSym p (t ^ 2 - 4 * d) + 1 := by
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero ((ZMod.ringChar_zmod_n p).substr hp)
  rw [← legendreSym.card_sqrts p hp (t ^ 2 - 4 * d)]
  congr 1
  refine Finset.card_bij (fun x _ => 2 * x - (t : ZMod p)) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset, Set.mem_ofPred_eq] at hx ⊢
    push_cast
    linear_combination 4 * hx
  · intro x _ y _ hxy
    have h : 2 * x = 2 * y := by linear_combination hxy
    exact mul_left_cancel₀ h2 h
  · intro y hy
    simp only [Set.mem_toFinset, Set.mem_ofPred_eq] at hy
    push_cast at hy
    refine ⟨(y + (t : ZMod p)) / 2, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      field_simp
      linear_combination hy
    · field_simp
      ring

/-- [proved-standard] A conic `a·x² + b·y² = 1` has a point on the ring of every odd prime that divides neither coefficient. -/
theorem conic_point_at_good_prime (hp : p ≠ 2) {a b : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ x y : ZMod p, a * x ^ 2 + b * y ^ 2 = 1 := by
  have hodd : Fintype.card (ZMod p) % 2 = 1 := by
    rw [ZMod.card]
    exact (Nat.Prime.eq_two_or_odd (Fact.out : p.Prime)).resolve_left hp
  have hf : degree (C a * X ^ 2 : (ZMod p)[X]) = 2 := by
    rw [degree_C_mul_X_pow 2 ha]; rfl
  have hg : degree (C b * X ^ 2 - C 1 : (ZMod p)[X]) = 2 := by
    have hb2 : degree (C b * X ^ 2 : (ZMod p)[X]) = 2 := by
      rw [degree_C_mul_X_pow 2 hb]; rfl
    rw [degree_sub_eq_left_of_degree_lt, hb2]
    rw [hb2]
    exact lt_of_le_of_lt degree_C_le (by norm_num)
  obtain ⟨x, y, h⟩ := FiniteField.exists_root_sum_quadratic hf hg hodd
  refine ⟨x, y, ?_⟩
  simp only [eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_one, map_one] at h
  linear_combination h

/-! ## 3. The product law between two rings -/

variable {q : ℕ} [Fact q.Prime]

/-- [proved-standard] For distinct odd primes, the kind each ring reads in the other and the sign the pair fixes at the place
two multiply to one. -/
theorem kinds_of_two_rings_multiply_to_one (hp : p ≠ 2) (hq : q ≠ 2) (hpq : p ≠ q) :
    legendreSym q p * legendreSym p q * (-1) ^ (p / 2 * (q / 2)) = 1 := by
  rw [legendreSym.quadratic_reciprocity hp hq hpq, ← mul_pow]
  norm_num

/-- [proved-standard] A ring of `1 mod 4` sites reads in every other odd prime ring the kind that ring reads in it. -/
theorem kinds_agree_of_one_mod_four (hp : p % 4 = 1) (hq : q ≠ 2) :
    legendreSym q p = legendreSym p q :=
  legendreSym.quadratic_reciprocity_one_mod_four hp hq

/-- [proved-standard] Two rings of `3 mod 4` sites read opposite kinds in each other. -/
theorem kinds_oppose_of_three_mod_four (hp : p % 4 = 3) (hq : q % 4 = 3) :
    legendreSym q p = -legendreSym p q :=
  legendreSym.quadratic_reciprocity_three_mod_four hp hq

end Holonics.EllipticCurve.ConicPlaces
