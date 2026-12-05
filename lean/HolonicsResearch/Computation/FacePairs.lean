import Mathlib

/-!
# A face of many contacts pays its step once a pair, and a sum's site is flat under either operand alone

[proved-standard] The source is the record of December 5
(`research/records/2026-12-05_A_SUM_OVER_EVERY_LABELING_IS_HELD_AS_ONE_ROW_A_WIRE_ON_A_TREE_OF_CONTACTS_A_GRID_HAS_NO_SHORT_SUM_AND_A_GAIN_ONCE_A_STEP_AGAINST_A_COST_ONCE_A_PAIR_STOPS_AT_THE_SQUARE_ROOT.md`,
§7), which sets the readings of that record beside the level of the recomposed machine (`docs/THE_LEVEL.md`). A face
is a product of its contacts' ratios with exponents. When every standing contact steps its exponent from one receipt,
the place's code changes by a gain that is linear in the steps and a cost that is paid once for each pair of contacts.

What is proved.

1. **The pairs are bounded by the row sums** (`pair_cost_le_row_sums`). Where `|M i j| ≤ a i · a j`, the cost
   `Σ_(i, j) x i · M i j · x j` is at most `Σ_i x i² · a i · Σ_j a j`. For a face, `M` is the pair moment of two
   contacts' rows of logarithms and `a i` half the spread of contact `i`'s row; the bound holds whatever the face
   shows, since a moment of two bounded rows is at most the product of their half spreads.
2. **The joint step by the row sums descends** (`joint_step_descends`). With the step `δ i = g i / (a i · Σ_j a j)` of
   each contact from its own receipt moment `g i`, the gain less half the pair cost is at least
   `½ Σ_i g i² / (a i · Σ_j a j)`. Each contact's step shortens as contacts join the face, by the measure of how much
   their rows can move together, and no rate is handed in.
3. **A sum's site is flat under either operand alone** (`sum_site_flat_under_one_operand`). On a ring of `n` sites,
   for each site `a` of one operand and each site `c` of the sum there is one site of the other operand: read by
   one operand alone, the sum's row of counts is flat, and read by the pair it is one site. A contact whose sources
   save only together has no saving at either source alone.

Limits. Statement 2 is the arithmetic of the step under the bound of statement 1; that a face's code is bounded above
by its linear and pair terms is the hypothesis a consumer supplies, and the factor between a code in bits and its
pair moment (a number below one) is left to the consumer, which may take one. Statement 3 is the case of uniform
operands on one ring; it does not say that a stream holds such places.

The computational object is the helical pair interaction: a contact is a pair contact's store read at a face, the
exponent its share of the face, and the step the deposition's rate. Of the winding guide's six general objects this
touches faces and placement and the pair; the helix, cell holonomy, the tube and the tower stay attached.

Consumers: atlas `receiver.joint-step-pays-once-a-pair`, `holarchy.sources-that-save-only-together`; the level's step
and its founding (`crates/hnn/src/level.rs`, `step` and `propose`).

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Holonics.Computation.FacePairs

open Finset

section PairCost

variable {ι K : Type*} [Fintype ι] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- [proved-standard] **The pairs are bounded by the row sums:** where `|M i j| ≤ a i · a j`, the cost paid once a
pair is at most each step's square times its own bound and the sum of every bound. -/
theorem pair_cost_le_row_sums (M : ι → ι → K) (a x : ι → K) (ha : ∀ i, 0 ≤ a i)
    (hM : ∀ i j, |M i j| ≤ a i * a j) :
    ∑ i, ∑ j, x i * M i j * x j ≤ ∑ i, x i ^ 2 * (a i * ∑ j, a j) := by
  have hterm : ∀ i j, x i * M i j * x j ≤ (x i ^ 2 * (a i * a j) + x j ^ 2 * (a i * a j)) / 2 := by
    intro i j
    have h1 : x i * M i j * x j ≤ |x i * M i j * x j| := le_abs_self _
    have h2 : |x i * M i j * x j| = |x i| * |x j| * |M i j| := by
      rw [abs_mul, abs_mul]; ring
    have h3 : |x i| * |x j| * |M i j| ≤ |x i| * |x j| * (a i * a j) :=
      mul_le_mul_of_nonneg_left (hM i j) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    have h4 : |x i| * |x j| ≤ (x i ^ 2 + x j ^ 2) / 2 := by
      have h := sq_nonneg (|x i| - |x j|)
      have hi := sq_abs (x i)
      have hj := sq_abs (x j)
      nlinarith
    have h5 : 0 ≤ a i * a j := mul_nonneg (ha i) (ha j)
    calc x i * M i j * x j ≤ |x i| * |x j| * (a i * a j) := by rw [h2] at h1; exact h1.trans h3
      _ ≤ (x i ^ 2 + x j ^ 2) / 2 * (a i * a j) := mul_le_mul_of_nonneg_right h4 h5
      _ = (x i ^ 2 * (a i * a j) + x j ^ 2 * (a i * a j)) / 2 := by ring
  have e1 : ∑ i, ∑ j, x i ^ 2 * (a i * a j) = ∑ i, x i ^ 2 * (a i * ∑ j, a j) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
  have e2 : ∑ i, ∑ j, x j ^ 2 * (a i * a j) = ∑ i, x i ^ 2 * (a i * ∑ j, a j) := by
    rw [Finset.sum_comm, ← e1]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have e3 : ∑ i, ∑ j, (x i ^ 2 * (a i * a j) + x j ^ 2 * (a i * a j)) / 2
      = (∑ i, ∑ j, x i ^ 2 * (a i * a j) + ∑ i, ∑ j, x j ^ 2 * (a i * a j)) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
  calc ∑ i, ∑ j, x i * M i j * x j
      ≤ ∑ i, ∑ j, (x i ^ 2 * (a i * a j) + x j ^ 2 * (a i * a j)) / 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = ∑ i, x i ^ 2 * (a i * ∑ j, a j) := by rw [e3, e1, e2]; ring

/-- [proved-standard] **The joint step by the row sums descends:** each contact steps by its own receipt moment over
its bound times the sum of every bound, and the gain less half the pair cost is at least half the gain. -/
theorem joint_step_descends (M : ι → ι → K) (a g : ι → K) (ha : ∀ i, 0 < a i)
    (hM : ∀ i j, |M i j| ≤ a i * a j) :
    -(∑ i, g i * (g i / (a i * ∑ k, a k)))
        + (∑ i, ∑ j, g i / (a i * ∑ k, a k) * M i j * (g j / (a j * ∑ k, a k))) / 2
      ≤ -(∑ i, g i ^ 2 / (a i * ∑ k, a k)) / 2 := by
  have h := pair_cost_le_row_sums M a (fun i => g i / (a i * ∑ k, a k)) (fun i => (ha i).le) hM
  have hterm : ∀ i, (g i / (a i * ∑ k, a k)) ^ 2 * (a i * ∑ j, a j) = g i ^ 2 / (a i * ∑ k, a k) := by
    intro i
    have hA : 0 < ∑ j, a j := Finset.sum_pos' (fun j _ => (ha j).le) ⟨i, Finset.mem_univ i, ha i⟩
    have hne : a i * ∑ j, a j ≠ 0 := (mul_pos (ha i) hA).ne'
    field_simp
  have hg : ∀ i, g i * (g i / (a i * ∑ k, a k)) = g i ^ 2 / (a i * ∑ k, a k) := by
    intro i; ring
  beta_reduce at h
  simp only [hterm] at h
  simp only [hg]
  linarith

end PairCost

/-- [proved-standard] **A sum's site is flat under either operand alone:** for each site of one operand and each site
of the sum there is one site of the other operand. -/
theorem sum_site_flat_under_one_operand (n : ℕ) [NeZero n] (a c : ZMod n) :
    (Finset.univ.filter fun b : ZMod n => a + b = c).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨c - a, ?_⟩
  ext b
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro h; rw [← h]; ring
  · intro h; rw [h]; ring

end Holonics.Computation.FacePairs
