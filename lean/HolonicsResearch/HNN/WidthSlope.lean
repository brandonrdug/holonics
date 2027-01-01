import Mathlib

/-!
# The centred surprise is the slope of the code length in the width

[proved-standard; formal-checked] A knower deals a share `p i = exp (l i)`. Heard at a width `β` the share is
`p i ^ β` over its sum, and the code length of `b` (in nats) is `code l b β = −β · l b + log Σ_i exp (β · l i)`.

* `hasDerivAt_code`: its slope in `β` is `−l b + Σ_i l i · exp (β l i) / Σ_i exp (β l i)`.
* `slope_at_one`: at `β = 1`, for a share that sums to one, the slope is the code length of `b` less the entropy of
  the share: the centred surprise. A region where the centred surprise has a mean above nought is one where a wider
  hearing shortens the code, and below nought a sharper one.
* `slope_mean_zero`: under the knower's own share the centred surprise has mean nought.
* `centred_adds`: what is centred given the past adds no cross term: the second moment of a sum of a first term
  and a later term whose mean is nought given the first is the sum of their second moments. By induction the
  variance of a sum of centred surprises over a span is the sum of their variances, for a knower whose shares come
  true at their rates; a variance that grows faster than the span is a slope left standing over that span.

Read beside `research/width_hold.py` and `research/RETURNS_OF_THREE_KINDS.md`, section 10. No `axiom`, no `sorry`.
-/

set_option autoImplicit false
noncomputable section
namespace Holonics.WidthSlope
open Finset

variable {ι : Type*} [Fintype ι]

/-- The code length, in nats, of `b` under the share `exp (l i)` heard at the width `β`. -/
def code (l : ι → ℝ) (b : ι) (β : ℝ) : ℝ :=
  -(β * l b) + Real.log (∑ i, Real.exp (β * l i))

theorem hasDerivAt_code [Nonempty ι] (l : ι → ℝ) (b : ι) (β : ℝ) :
    HasDerivAt (code l b)
      (-(l b) + (∑ i, Real.exp (β * l i) * l i) / (∑ i, Real.exp (β * l i))) β := by
  have hpos : 0 < ∑ i, Real.exp (β * l i) :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  have h1 : HasDerivAt (fun β : ℝ => -(β * l b)) (-(l b)) β := by
    simpa using ((hasDerivAt_id β).mul_const (l b)).fun_neg
  have h2 : HasDerivAt (fun β : ℝ => ∑ i, Real.exp (β * l i)) (∑ i, Real.exp (β * l i) * l i) β := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have h : HasDerivAt (fun β : ℝ => β * l i) (l i) β := by
      simpa using (hasDerivAt_id β).mul_const (l i)
    exact h.exp
  exact h1.add (h2.log hpos.ne')

/-- At the knower's own width the slope is the code length less the entropy: the centred surprise. -/
theorem slope_at_one [Nonempty ι] (l : ι → ℝ) (b : ι) (h : ∑ i, Real.exp (l i) = 1) :
    HasDerivAt (code l b) (-(l b) - -(∑ i, Real.exp (l i) * l i)) 1 := by
  have key := hasDerivAt_code l b 1
  simp only [one_mul, h, div_one] at key
  simpa [sub_neg_eq_add] using key

/-- Under the knower's own share the centred surprise has mean nought. -/
theorem slope_mean_zero (l : ι → ℝ) (h : ∑ i, Real.exp (l i) = 1) :
    ∑ b, Real.exp (l b) * (-(l b) - -(∑ i, Real.exp (l i) * l i)) = 0 := by
  have e : ∀ b, Real.exp (l b) * (-(l b) - -(∑ i, Real.exp (l i) * l i))
      = -(Real.exp (l b) * l b) + Real.exp (l b) * (∑ i, Real.exp (l i) * l i) := by
    intro b; ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul, h, one_mul]
  ring

/-- What is centred given the past adds no cross term. -/
theorem centred_adds {X Y : Type*} [Fintype X] [Fintype Y] (p : X → ℝ) (k : X → Y → ℝ)
    (hk : ∀ x, ∑ y, k x y = 1) (z₁ : X → ℝ) (z₂ : X → Y → ℝ) (h₂ : ∀ x, ∑ y, k x y * z₂ x y = 0) :
    ∑ x, ∑ y, p x * k x y * (z₁ x + z₂ x y) ^ 2
      = ∑ x, p x * z₁ x ^ 2 + ∑ x, ∑ y, p x * k x y * z₂ x y ^ 2 := by
  have key : ∀ x, ∑ y, p x * k x y * (z₁ x + z₂ x y) ^ 2
      = p x * z₁ x ^ 2 + ∑ y, p x * k x y * z₂ x y ^ 2 := by
    intro x
    have e : ∀ y, p x * k x y * (z₁ x + z₂ x y) ^ 2
        = p x * z₁ x ^ 2 * k x y + 2 * p x * z₁ x * (k x y * z₂ x y) + p x * k x y * z₂ x y ^ 2 := by
      intro y; ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, hk x, h₂ x]
    ring
  simp only [key, Finset.sum_add_distrib]

end Holonics.WidthSlope
