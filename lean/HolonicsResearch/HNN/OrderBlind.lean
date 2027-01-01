import Mathlib

/-!
# A reader blind to order reads nothing of order

[proved-standard; formal-checked] The crossed tests of `research/binding_marks.py` ask, of probes never heard, how
much more a stream taught to answer with the first of two names favours the first than a stream taught to answer with
the last. The probes come in mirrored pairs: `A gave the ring to B. … holder(ring)=` and `B gave the ring to A. …
holder(ring)=`. A knower that counts only what follows a context sees the same question end in both, so it deals
each name the same share in both; its odds of the first over the last in one are the negative of those in the other.

* `sum_mirror`: on a finite set of probes closed under an involution that swaps what is first and what is last, any
  reader for which the first's share in the mirror is the last's share here has odds summing to nought.
* `crossed_nought`: so the crossed effect of two such readers, half the difference of their summed odds, is nought.
* `blind_reader`: a reader whose share of a name depends only on the name and on something the mirror keeps (the
  question's end) satisfies the hypothesis of `sum_mirror`.

This is why every row without pointing in those tests reads 0.00 on new pairs, whatever the streams taught: binding is
invisible to counts of what follows (`ReturnHolonomy`, `CascadeKernels.trace_extension_pow`), and here that is an
identity and not a measurement. No `axiom`, no `sorry`.
-/

set_option autoImplicit false
namespace Holonics.OrderBlind
open Finset

variable {ι : Type*}

/-- Odds that are reversed by a mirror sum to nought over a set the mirror maps onto itself. -/
theorem sum_mirror (s : Finset ι) (σ : ι → ι) (hmem : ∀ x ∈ s, σ x ∈ s) (hinv : ∀ x ∈ s, σ (σ x) = x)
    (first last : ι → ℝ) (hswap : ∀ x ∈ s, first (σ x) = last x) :
    ∑ x ∈ s, (first x - last x) = 0 := by
  have hperm : ∑ x ∈ s, first x = ∑ x ∈ s, first (σ x) := by
    refine Finset.sum_nbij' σ σ (fun x hx => hmem x hx) (fun x hx => hmem x hx) (fun x hx => hinv x hx)
      (fun x hx => hinv x hx) ?_
    intro x hx
    rw [hinv x hx]
  rw [Finset.sum_sub_distrib, hperm, Finset.sum_congr rfl hswap, sub_self]

/-- The crossed effect of two readers each blind to order is nought. -/
theorem crossed_nought (s : Finset ι) (σ : ι → ι) (hmem : ∀ x ∈ s, σ x ∈ s) (hinv : ∀ x ∈ s, σ (σ x) = x)
    (f₁ l₁ f₂ l₂ : ι → ℝ) (h₁ : ∀ x ∈ s, f₁ (σ x) = l₁ x) (h₂ : ∀ x ∈ s, f₂ (σ x) = l₂ x) :
    (∑ x ∈ s, (f₁ x - l₁ x) - ∑ x ∈ s, (f₂ x - l₂ x)) / 2 = 0 := by
  rw [sum_mirror s σ hmem hinv f₁ l₁ h₁, sum_mirror s σ hmem hinv f₂ l₂ h₂]
  norm_num

/-- A reader whose log share of a name depends only on that name and on what the mirror keeps (the end of the
question) reverses its odds under the mirror. -/
theorem blind_reader {N Q : Type*} (s : Finset ι) (σ : ι → ι) (giver taker : ι → N) (ending : ι → Q)
    (hg : ∀ x ∈ s, giver (σ x) = taker x) (hend : ∀ x ∈ s, ending (σ x) = ending x) (share : Q → N → ℝ) :
    ∀ x ∈ s, share (ending (σ x)) (giver (σ x)) = share (ending x) (taker x) := by
  intro x hx
  rw [hg x hx, hend x hx]

end Holonics.OrderBlind
