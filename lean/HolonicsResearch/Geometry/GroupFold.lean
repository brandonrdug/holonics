import Mathlib

/-!
# The fold past the ring: loops of a finite group on a quotient, summed against a class function

[proved-standard] Source: the record of December 5 on the fold past the ring
(`research/records/2026-12-05_A_MOVES_LOOPS_ON_THE_COSETS_ARE_A_CLASS_FUNCTION_SUMMED_OVER_THE_SUBGROUP_AND_TWO_COPRIME_RINGS_GAUSS_SUMS_READ_THE_RECIPROCITY_SIGN.md`),
the first part of step 6a of landmark 6 of the plan for the five statements. A finite group `G` acts on the cosets of a subgroup
`H`; the move `g` has a loop at the coset `x·H` when `g·x·H = x·H`, that is when `x⁻¹·g·x ∈ H`.

What is proved.

1. **Loops summed against a class function** (`loops_against_class`): for every function `f` constant on conjugacy classes,
   `Σ_g #{x : x⁻¹·g·x ∈ H}·f(g) = |G|·Σ_(h ∈ H) f(h)`: the loops of every move, weighted by a class function, are the class
   function summed over the subgroup. This is Frobenius' reciprocity for the action on the cosets, and the geometric side of the
   trace formula of a finite group grouped by classes.
2. **A loop is a fixed coset** (`mem_loops_iff`): `x⁻¹·g·x ∈ H` exactly when `g` fixes `x·H`, so the loops of `g` counted on
   `G` are its fixed cosets, each counted `|H|` times.
3. **The ring case** (`loops_of_comm`): in a commutative group the loops of `g` are every point when `g ∈ H` and none otherwise,
   so the sum is `|G|` times the sum over `H`, which is the fold `Geometry/RingFold.sum_modes_of_subgroup` reads in modes.

Limits. The spectral side (the same sum as a sum over irreducible characters with their multiplicities) needs that the
irreducible characters span the class functions, which Mathlib does not hold (`FDRep.char_orthonormal` gives orthonormality
only); it is not stated.

Computational object: a move's loops on the parts of a partition (the cosets), counted through a reading that cannot tell
conjugate moves apart.

Consumers: atlas `trace.group-loops-against-a-class-function`.

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Holonics.Geometry.GroupFold

open Finset

variable {G : Type*} [Group G] [Fintype G] (H : Subgroup G) [DecidablePred (· ∈ H)]

/-- [definition] The points whose coset the move `g` fixes: `x` with `x⁻¹·g·x ∈ H`. -/
def loops (g : G) : Finset G := univ.filter (fun x => x⁻¹ * g * x ∈ H)

/-- [proved-standard] `x⁻¹·g·x ∈ H` exactly when `g` fixes the coset `x·H`. -/
theorem mem_loops_iff (g x : G) : x ∈ loops H g ↔ (QuotientGroup.mk (g * x) : G ⧸ H) = QuotientGroup.mk x := by
  simp only [loops, mem_filter, mem_univ, true_and]
  rw [QuotientGroup.eq, mul_inv_rev]
  have : x⁻¹ * g⁻¹ * x = (x⁻¹ * g * x)⁻¹ := by group
  rw [this, H.inv_mem_iff]

/-- [proved-standard] **Loops summed against a class function** (Frobenius): for `f` constant on conjugacy classes,
`Σ_g #{x : x⁻¹·g·x ∈ H}·f(g) = |G|·Σ_(h ∈ H) f(h)`. -/
theorem loops_against_class {R : Type*} [CommRing R] (f : G → R) (hf : ∀ g y : G, f (y * g * y⁻¹) = f g) :
    ∑ g, ((loops H g).card : R) * f g = (Fintype.card G : R) * ∑ h ∈ univ.filter (· ∈ H), f h := by
  have h1 : ∀ g, ((loops H g).card : R) * f g = ∑ x, if x⁻¹ * g * x ∈ H then f g else 0 := by
    intro g
    rw [loops, card_filter, Nat.cast_sum, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  simp_rw [h1]
  rw [sum_comm]
  have h2 : ∀ x : G, (∑ g, if x⁻¹ * g * x ∈ H then f g else 0) = ∑ h ∈ univ.filter (· ∈ H), f h := by
    intro x
    rw [sum_filter]
    refine Fintype.sum_equiv (MulAut.conj x⁻¹).toEquiv _ _ (fun g => ?_)
    simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, MulAut.conj_apply, inv_inv]
    split_ifs with h
    · have := hf (x⁻¹ * g * x) x
      rw [← this]
      congr 1
      group
    · rfl
  simp_rw [h2]
  rw [sum_const, card_univ, nsmul_eq_mul]

/-- [proved-standard] **The ring case:** in a commutative group a move has a loop at every point when it lies in `H`, and at
none otherwise. -/
theorem loops_of_comm (hcomm : ∀ a b : G, a * b = b * a) (g : G) :
    loops H g = if g ∈ H then univ else ∅ := by
  ext x
  have hx : x⁻¹ * g * x = g := by rw [hcomm x⁻¹ g, mul_assoc, inv_mul_cancel, mul_one]
  simp only [loops, mem_filter, mem_univ, true_and, hx]
  split_ifs with h <;> simp [h]

end Holonics.Geometry.GroupFold
