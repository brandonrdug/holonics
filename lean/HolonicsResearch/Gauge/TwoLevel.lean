import Mathlib

/-!
# Two levels: the variance of the whole is the mean of the lower level's plus the variance of its mean

[proved-standard] Source: the record of December 5 on the two-level criterion
(`research/records/2026-12-05_THE_WHOLE_HAS_A_GAP_WHEN_EACH_LEVEL_HAS_ONE_AND_THE_MEAN_DOES_NOT_STEEPEN_SLOPES.md`), step 5c of
landmark 5 of the plan for the five statements, in its two-level form. The criterion is the two-scale one of Grunewald, Otto,
Villani and Westdickenberg (2009, cited from training): the whole has a gap when each level has one and the mean of the lower
level does not steepen the upper level's slopes. Here it is written for finite levels from the definitions.

What is proved.

1. **Total variance** (`total_variance`): for positive weights `μ` on pairs `(x, y)`, with `ν(x) = ∑_y μ(x, y)` and the lower
   level's mean `f̄(x) = ∑_y μ(x, y)·f(x, y) / ν(x)`,
   `Var_μ f = ∑_x ν(x)·Var_(μ_x) f(x, ·) + Var_ν f̄`.
2. **Two levels give a gap** (`two_level`): if each fibre has Poincaré constant `A`, the upper level has `B` for `ν`, the fibres'
   forms sum below the whole's, and the mean's form is at most `D` times the whole's, then `Var_μ f ≤ (A + B·D)·E(f)`.
3. **The mean does not steepen slopes on a product** (`mean_slope_le`): for an edge form `∑ k(x, x')·(h x − h x')²` with
   `k ≥ 0`, averaging over the lower level against weights summing to one never raises it (Jensen for the square).
4. **Independent levels tensorize** (`product_gap`): for `μ(x, y) = a(x)·b(y)` with `∑ b = 1`, the whole's Poincaré constant is
   at most the larger of the two levels', for the form that adds the lower level's form averaged over `x` and the upper level's
   averaged over `y`.

Limits: the coupling term of a non-product measure (how `μ_x` moves with `x`) is the hypothesis `D` of `two_level`, not computed;
a tower of more than two levels is the two-level step applied again, not stated; nothing about the continuum.

Computational object: a two-level holarchy whose receipt is a floor under the slowest mode of the whole, read from each level's
floor and the coupling through the mean.

Consumers: atlas `ym.two-levels-give-the-whole-a-gap`.

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Holonics.Gauge.TwoLevel

open Finset

variable {α : Type*} [Fintype α]

/-- [definition] The variance of `f` against weights `w` (summing to one where it is a variance). -/
def var (w : α → ℝ) (f : α → ℝ) : ℝ := ∑ a, w a * f a ^ 2 - (∑ a, w a * f a) ^ 2

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- [definition] The upper level's weights. -/
def marg (μ : X × Y → ℝ) (x : X) : ℝ := ∑ y, μ (x, y)

/-- [definition] The lower level's weights in fibre `x`. -/
noncomputable def cond (μ : X × Y → ℝ) (x : X) (y : Y) : ℝ := μ (x, y) / marg μ x

/-- [definition] The lower level's mean. -/
noncomputable def mean (μ : X × Y → ℝ) (f : X × Y → ℝ) (x : X) : ℝ := (∑ y, μ (x, y) * f (x, y)) / marg μ x

/-- [proved-standard] **Total variance**: the variance of the whole is the mean of the fibres' variances plus the variance of the
fibres' means. -/
theorem total_variance (μ : X × Y → ℝ) (hν : ∀ x, 0 < marg μ x) (f : X × Y → ℝ) :
    var μ f = ∑ x, marg μ x * var (cond μ x) (fun y => f (x, y)) + var (marg μ) (mean μ f) := by
  have hfib : ∀ x, marg μ x * var (cond μ x) (fun y => f (x, y)) =
      ∑ y, μ (x, y) * f (x, y) ^ 2 - (∑ y, μ (x, y) * f (x, y)) ^ 2 / marg μ x := by
    intro x
    have hx := (hν x).ne'
    simp only [var, cond, div_mul_eq_mul_div, ← Finset.sum_div]
    field_simp
  have hmean : ∀ x, marg μ x * mean μ f x ^ 2 = (∑ y, μ (x, y) * f (x, y)) ^ 2 / marg μ x := by
    intro x
    have hx := (hν x).ne'
    simp only [mean]
    field_simp
  have hmean1 : ∀ x, marg μ x * mean μ f x = ∑ y, μ (x, y) * f (x, y) := by
    intro x
    have hx := (hν x).ne'
    simp only [mean]
    field_simp
  simp only [var] at *
  simp only [hfib, hmean, hmean1, Finset.sum_sub_distrib, Fintype.sum_prod_type]
  ring

/-- [proved-standard] **Two levels give a gap**: each fibre's constant `A`, the upper level's `B`, and the mean's form at most
`D` times the whole's give `Var_μ f ≤ (A + B·D)·E(f)`. -/
theorem two_level (μ : X × Y → ℝ) (hν : ∀ x, 0 < marg μ x) (Efine : X → (Y → ℝ) → ℝ) (Ecoarse : (X → ℝ) → ℝ)
    (E : (X × Y → ℝ) → ℝ) {A B D : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hfine : ∀ x g, var (cond μ x) g ≤ A * Efine x g)
    (hcoarse : ∀ h, var (marg μ) h ≤ B * Ecoarse h)
    (hsplit : ∀ f, ∑ x, marg μ x * Efine x (fun y => f (x, y)) ≤ E f)
    (hmean : ∀ f, Ecoarse (mean μ f) ≤ D * E f) (f : X × Y → ℝ) :
    var μ f ≤ (A + B * D) * E f := by
  rw [total_variance μ hν f]
  have h1 : ∑ x, marg μ x * var (cond μ x) (fun y => f (x, y)) ≤ A * E f := by
    calc ∑ x, marg μ x * var (cond μ x) (fun y => f (x, y))
        ≤ ∑ x, marg μ x * (A * Efine x (fun y => f (x, y))) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hfine x _) (hν x).le
      _ = A * ∑ x, marg μ x * Efine x (fun y => f (x, y)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
      _ ≤ A * E f := mul_le_mul_of_nonneg_left (hsplit f) hA
  have h2 : var (marg μ) (mean μ f) ≤ B * (D * E f) :=
    (hcoarse _).trans (mul_le_mul_of_nonneg_left (hmean f) hB)
  linarith

/-- [definition] An edge form: `∑ k(x, x')·(h x − h x')²`. -/
def edgeForm (k : X → X → ℝ) (h : X → ℝ) : ℝ := ∑ x, ∑ x', k x x' * (h x - h x') ^ 2

/-- [proved-standard] **Averaging does not steepen slopes**: for `k ≥ 0` and weights `b ≥ 0` summing to one, the edge form of
`x ↦ ∑_y b(y)·f(x, y)` is at most the `b`-mean of the edge forms of the slices. -/
theorem mean_slope_le (k : X → X → ℝ) (hk : ∀ x x', 0 ≤ k x x') (b : Y → ℝ) (hb0 : ∀ y, 0 ≤ b y) (hb1 : ∑ y, b y = 1)
    (f : X × Y → ℝ) :
    edgeForm k (fun x => ∑ y, b y * f (x, y)) ≤ ∑ y, b y * edgeForm k (fun x => f (x, y)) := by
  have hJ : ∀ x x', (∑ y, b y * f (x, y) - ∑ y, b y * f (x', y)) ^ 2 ≤ ∑ y, b y * (f (x, y) - f (x', y)) ^ 2 := by
    intro x x'
    have := (Even.convexOn_pow (𝕜 := ℝ) (n := 2) even_two).map_sum_le (t := univ) (w := b) (p := fun y => f (x, y) - f (x', y))
      (fun y _ => hb0 y) hb1 (fun y _ => Set.mem_univ _)
    simp only [smul_eq_mul] at this
    rw [← Finset.sum_sub_distrib]
    simpa only [mul_sub] using this
  calc edgeForm k (fun x => ∑ y, b y * f (x, y))
      ≤ ∑ x, ∑ x', k x x' * ∑ y, b y * (f (x, y) - f (x', y)) ^ 2 := by
        unfold edgeForm
        exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun x' _ =>
          mul_le_mul_of_nonneg_left (hJ x x') (hk x x')
    _ = ∑ y, b y * edgeForm k (fun x => f (x, y)) := by
        unfold edgeForm
        simp only [Finset.mul_sum]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun y _ => ?_
        ring

/-- [proved-standard] **Independent levels tensorize**: for `μ(x, y) = a(x)·b(y)` with `a > 0`, `b ≥ 0` and `∑ b = 1`, if the
fibre law `b` has constant `A` for a form `Efine` and `a` has constant `B` for an edge form, the whole has constant `max A B`
for the form that adds `∑_x a(x)·Efine(f(x, ·))` and `∑_y b(y)·edgeForm k (f(·, y))`. -/
theorem product_gap (a : X → ℝ) (ha : ∀ x, 0 < a x) (b : Y → ℝ) (hb0 : ∀ y, 0 ≤ b y) (hb1 : ∑ y, b y = 1)
    (Efine : (Y → ℝ) → ℝ) (hE0 : ∀ g, 0 ≤ Efine g) (k : X → X → ℝ) (hk : ∀ x x', 0 ≤ k x x') {A B : ℝ}
    (hB : 0 ≤ B)
    (hfine : ∀ g, var b g ≤ A * Efine g) (hcoarse : ∀ h, var a h ≤ B * edgeForm k h) (f : X × Y → ℝ) :
    var (fun p => a p.1 * b p.2) f ≤
      max A B * (∑ x, a x * Efine (fun y => f (x, y)) + ∑ y, b y * edgeForm k (fun x => f (x, y))) := by
  set μ : X × Y → ℝ := fun p => a p.1 * b p.2 with hμ
  have hmarg : ∀ x, marg μ x = a x := by
    intro x; simp only [marg, hμ, ← Finset.mul_sum, hb1, mul_one]
  have hν : ∀ x, 0 < marg μ x := fun x => by rw [hmarg]; exact ha x
  have hcond : ∀ x, cond μ x = b := by
    intro x; funext y
    simp only [cond]
    rw [hmarg]
    show a x * b y / a x = b y
    field_simp [(ha x).ne']
  have hmean : mean μ f = fun x => ∑ y, b y * f (x, y) := by
    funext x
    simp only [mean]
    rw [hmarg, div_eq_iff (ha x).ne', Finset.sum_mul]
    simp only [hμ]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  have hEf : 0 ≤ ∑ x, a x * Efine (fun y => f (x, y)) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (ha x).le (hE0 _)
  have hEc : 0 ≤ ∑ y, b y * edgeForm k (fun x => f (x, y)) :=
    Finset.sum_nonneg fun y _ => mul_nonneg (hb0 y) (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun x' _ =>
      mul_nonneg (hk x x') (sq_nonneg _))
  rw [total_variance μ hν f]
  have h1 : ∑ x, marg μ x * var (cond μ x) (fun y => f (x, y)) ≤ A * ∑ x, a x * Efine (fun y => f (x, y)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [hmarg, hcond]
    nlinarith [hfine (fun y => f (x, y)), ha x]
  have h2 : var (marg μ) (mean μ f) ≤ B * ∑ y, b y * edgeForm k (fun x => f (x, y)) := by
    have hm : marg μ = a := funext hmarg
    rw [hm, hmean]
    exact (hcoarse _).trans (mul_le_mul_of_nonneg_left (mean_slope_le k hk b hb0 hb1 f) hB)
  have hA' : A ≤ max A B := le_max_left _ _
  have hB' : B ≤ max A B := le_max_right _ _
  nlinarith

end Holonics.Gauge.TwoLevel
