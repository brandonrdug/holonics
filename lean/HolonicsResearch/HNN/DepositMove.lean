import Mathlib

/-!
# HNN.DepositMove: a section of the deposit is one move on an entry's place and carried step

[definition] The deposit (`crates/engine/src/learner.rs`, `crates/engine/src/deposit.rs`) moves an
entry's first moment toward the section's covector at the rate `a = 2^(−3)` and then steps the
entry by that moment over the root of its second moment at the rate `η`. Write `x` for the entry's
displacement from the section's own centre, `p` for the step it carries (`η m/√v`) and
`κ = η h/√v` for the grip (the curvature `h` the section's covector has there, in the step's
units). One section is

```text
p′ = (1 − a) p + a κ x          friction on the carried step, then the grip
x′ = x − p′                      free fall along the carried step
```

[proved-derived; formal-checked] What is proved (November 30).

1. **The section is three moves composed** (`section_factors`): friction on the carried step (a
   boost), the grip (a shear) and free fall (a shear), in that order.
2. **Its faces** (`det_eq`, `tr_eq`): the determinant is `1 − a` at every rate, and the trace is
   `2 − a − a κ`. With `Geometry/Motion:multiplier_trace_det` the cross ratio `K` of its two pivots
   obeys `K + 1/K + 2 = (2 − a − a κ)²/(1 − a)`.
3. **The place alone obeys a law of second order** (`place_recurrence`):
   `x″ = tr · x′ − det · x`.
4. **It turns exactly where `a (1 + κ)² < 4 κ`** (`disc_eq`, `turns_iff`): under that the two
   pivots are a conjugate pair and the place swings; over it they are real and the place creeps.
   At a small grip the edge is `κ = a/4`.
5. **Two sections about different centres do not commute** (`swap_residue`): swapping them leaves
   `a κ (tr − 1)(c₁ − c₂)` in the place and `a² κ (1 + κ)(c₁ − c₂)` in the carried step, whatever
   the pair they act on. The residue is zero only where the centres agree or nothing grips.
-/

namespace Holonics.HNN.DepositMove

variable {K : Type*} [Field K]

/-- The carried step after a section: friction keeps `1 − a` of it and the grip adds `a κ x`. -/
def stepNext (a κ x p : K) : K := (1 - a) * p + a * κ * x

/-- The place after a section: free fall along the carried step. -/
def placeNext (a κ x p : K) : K := x - stepNext a κ x p

/-- Friction on the carried step: a boost of the pair. -/
def friction (a : K) (v : K × K) : K × K := (v.1, (1 - a) * v.2)

/-- The grip toward the section's centre: a shear of the pair. -/
def grip (a κ : K) (v : K × K) : K × K := (v.1, v.2 + a * κ * v.1)

/-- Free fall along the carried step: a shear of the pair. -/
def fall (v : K × K) : K × K := (v.1 - v.2, v.2)

/-- [proved-derived; formal-checked] A section is free fall after the grip after friction. -/
theorem section_factors (a κ x p : K) :
    fall (grip a κ (friction a (x, p))) = (placeNext a κ x p, stepNext a κ x p) := by
  simp [fall, grip, friction, placeNext, stepNext]

/-- The trace face of the section's matrix `[[1 − aκ, −(1 − a)], [aκ, 1 − a]]`. -/
def tr (a κ : K) : K := (1 - a * κ) + (1 - a)

/-- The determinant face of the section's matrix. -/
def det (a κ : K) : K := (1 - a * κ) * (1 - a) - (-(1 - a)) * (a * κ)

/-- [proved-derived; formal-checked] The place after a section, on the matrix's first row. -/
theorem placeNext_eq (a κ x p : K) :
    placeNext a κ x p = (1 - a * κ) * x + (-(1 - a)) * p := by
  unfold placeNext stepNext
  ring

/-- [proved-derived; formal-checked] The determinant is `1 − a`, with no rate in it. -/
theorem det_eq (a κ : K) : det a κ = 1 - a := by
  unfold det
  ring

/-- [proved-derived; formal-checked] The trace is `2 − a − a κ`. -/
theorem tr_eq (a κ : K) : tr a κ = 2 - a - a * κ := by
  unfold tr
  ring

/-- [proved-derived; formal-checked] The place alone: `x″ = tr · x′ − det · x`. -/
theorem place_recurrence (a κ x p : K) :
    placeNext a κ (placeNext a κ x p) (stepNext a κ x p) =
      tr a κ * placeNext a κ x p - det a κ * x := by
  unfold placeNext stepNext tr det
  ring

/-- [proved-derived; formal-checked] The discriminant of the section's two pivots. -/
theorem disc_eq (a κ : K) :
    tr a κ ^ 2 - 4 * det a κ = a * (a * (1 + κ) ^ 2 - 4 * κ) := by
  unfold tr det
  ring

/-- [proved-derived; formal-checked] **The section turns exactly where `a (1 + κ)² < 4 κ`.** -/
theorem turns_iff {a κ : ℝ} (ha : 0 < a) :
    tr a κ ^ 2 < 4 * det a κ ↔ a * (1 + κ) ^ 2 < 4 * κ := by
  have h := disc_eq a κ
  constructor
  · intro h1
    by_contra hc
    rw [not_lt] at hc
    have h2 : 0 ≤ a * (a * (1 + κ) ^ 2 - 4 * κ) := mul_nonneg ha.le (by linarith)
    linarith
  · intro h1
    have h2 : a * (a * (1 + κ) ^ 2 - 4 * κ) < 0 := mul_neg_of_pos_of_neg ha (by linarith)
    linarith

/-- A section about the centre `c`: the grip reads the place's displacement from `c`. -/
def sectionAt (a κ c : K) (v : K × K) : K × K :=
  (v.1 - ((1 - a) * v.2 + a * κ * (v.1 - c)), (1 - a) * v.2 + a * κ * (v.1 - c))

/-- [proved-derived; formal-checked] At the centre zero a section about a centre is the section. -/
theorem sectionAt_zero (a κ x p : K) :
    sectionAt a κ 0 (x, p) = (placeNext a κ x p, stepNext a κ x p) := by
  simp [sectionAt, placeNext, stepNext]

/-- [proved-derived; formal-checked] **Two sections about different centres do not commute**: the
residue of swapping them, in the place and in the carried step, whatever pair they act on. -/
theorem swap_residue (a κ c₁ c₂ x p : K) :
    (sectionAt a κ c₂ (sectionAt a κ c₁ (x, p))).1 -
        (sectionAt a κ c₁ (sectionAt a κ c₂ (x, p))).1 =
      a * κ * (tr a κ - 1) * (c₁ - c₂) ∧
    (sectionAt a κ c₂ (sectionAt a κ c₁ (x, p))).2 -
        (sectionAt a κ c₁ (sectionAt a κ c₂ (x, p))).2 =
      a ^ 2 * κ * (1 + κ) * (c₁ - c₂) := by
  constructor
  · simp only [sectionAt, tr]
    ring
  · simp only [sectionAt]
    ring

end Holonics.HNN.DepositMove
