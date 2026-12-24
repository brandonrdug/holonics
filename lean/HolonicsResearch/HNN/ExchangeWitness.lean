import HolonicsResearch.HNN.ClosedComparison

/-!
# How much of a response belongs to the pairing?

C i j prices target i using source j. Both source difficulty and target
difficulty can dominate an unpaired mean. The complete within-block
exchange experiment cancels those terms, even for unequal target lengths
when using total costs and a fixed denominator for the whole block.

A mean near zero does not rule out dependence. Even testing every swap
separately can miss a directed cycle. One anchor and the oriented triangles
through it suffice to recover every permutation charge in a complete block.
-/

set_option autoImplicit false

namespace Holonics.ExchangeWitness
open Finset Equiv Holonics.ClosedComparison

variable {I : Type*} (C : I → I → ℤ)

def two (i j : I) := C i j + C j i - C i i - C j j

def three (i j k : I) := C i j + C j k + C k i - C i i - C j j - C k k

/-- Opposite directions retain precisely the sum of the three swap contrasts. -/
theorem reverse_sum (i j k : I) :
    three C i j k + three C i k j = two C i j + two C j k + two C k i := by
  unfold three two
  ring

/-- Removing the column and row effects with the same anchor. -/
theorem anchored (o i j : I) :
    three C i j o - two C i o = C i j - C i o - C j j + C j o := by
  unfold three two
  ring

theorem complete (o : I) :
    (∀ i j, three C i j o = two C i o) ↔
      ∃ u v : I → ℤ, ∀ i j, C i j = u i + v j := by
  constructor
  · intro h
    refine ⟨fun i => C i o, fun j => C j j - C j o, fun i j => ?_⟩
    change C i j = C i o + (C j j - C j o)
    have e := anchored C o i j
    rw [h] at e
    omega
  · rintro ⟨u,v,h⟩ i j
    unfold three two
    simp only [h]
    ring

variable [Fintype I]

/-- A certificate for every matching, without enumerating all matchings. -/
theorem assemble (o : I) (p : Perm I) :
    charge C p = ∑ i, (three C i (p i) o - two C i o) := by
  simp_rw [anchored]
  have h : (∑ i, C (p i) (p i)) = ∑ i, C i i := Equiv.sum_comp p (fun i => C i i)
  have k : (∑ i, C (p i) o) = ∑ i, C i o := Equiv.sum_comp p (fun i => C i o)
  simp only [charge, sum_add_distrib, sum_sub_distrib, h, k]
  ring

/-- Per-row error bounds add, including for an adversarial permutation. -/
theorem bound (o : I) (p : Perm I) (b : I → ℤ)
    (h : ∀ i j, |three C i j o - two C i o| ≤ b i) :
    |charge C p| ≤ ∑ i, b i := by
  rw [assemble C o p]
  exact le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun i _ => h i (p i))

/-- Twice the total excess cost over all ordered donor replacements.
The zero diagonal can be dropped. For a block of size n > 1, divide
the right hand side by 2(n-1) for the total all-other-donor gap. -/
theorem exchange_total :
    (∑ i, ∑ j, two C i j) = 2 * ∑ i, ∑ j, (C i j - C i i) := by
  have h (i j : I) : two C i j = (C i j - C i i) + (C j i - C j j) := by
    unfold two
    ring
  simp_rw [h, sum_add_distrib]
  rw [sum_comm (f := fun i j => C j i - C j j), two_mul]

/-- A three-way rotation that pairwise tests cannot see. All costs are nonnegative. -/
def turn (i j : Fin 3) : ℤ :=
  if i = j then 1 else if (i.val+1)%3 = j.val then 2 else 0

theorem blind_swaps :
    (∀ i j, two turn i j = 0) ∧ three turn 0 1 2 = 3 ∧ three turn 0 2 1 = -3 := by
  decide

#print axioms reverse_sum
#print axioms anchored
#print axioms complete
#print axioms assemble
#print axioms bound
#print axioms exchange_total
#print axioms blind_swaps
end Holonics.ExchangeWitness
