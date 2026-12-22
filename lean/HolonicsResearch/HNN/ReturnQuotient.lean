import Mathlib.Tactic

/-!
# A boundary is relative to a choice of experiments

A label can record an input intervention, an oriented exit and an
elapsed time. The state on the far side has its own coarse reading.
Which internal histories can be forgotten? The one-crossing
condition below is necessary and sufficient, even when the interior
is visited repeatedly. Only finite sums are used.
-/

namespace Holonics.ReturnQuotient
open Finset

variable {S C L : Type*} [Fintype S] [Fintype C] [DecidableEq C]

/-- Unnormalized first-return weights. In a stochastic application,
include explicit open and lost outcomes if the budget can expire. -/
def pass {X : Type*} [Fintype X] (K : X → L → X → ℚ) (g : X → ℚ) :
    List L → X → ℚ
  | [], x => g x
  | i::w, x => ∑ y, K x i y * pass K g w y

def mass (f : S → C) (K : S → L → S → ℚ) (x : S) (i : L) (c : C) :=
  ∑ y, if f y = c then K x i y else 0

theorem group (f : S → C) (K : S → L → S → ℚ) (x : S) (i : L) (g : C → ℚ) :
    ∑ y, K x i y * g (f y) = ∑ c, mass f K x i c * g c := by
  unfold mass
  simp_rw [sum_mul]
  rw [sum_comm (f:=fun c y => (if f y = c then K x i y else 0) * g c)]
  simp [ite_mul]

/-- A single test at a single destination can refute the equivalence.
Conversely the local identities suffice for each finite script. -/
theorem preservation (f : S → C) (K : S → L → S → ℚ) (Q : C → L → C → ℚ) :
    (∀ x i c, mass f K x i c = Q (f x) i c) ↔
    ∀ (w : List L) (g : C → ℚ) (x : S),
      pass K (g ∘ f) w x = pass Q g w (f x) := by
  constructor
  · intro h w
    induction w with
    | nil => intros; rfl
    | cons i w ih =>
      intro g x
      simp only [pass, ih]
      rw [group f K x i (pass Q g w)]
      simp_rw [h]
  · intro h x i c
    have e := h [i] (fun z => if z = c then 1 else 0) x
    simpa [pass, Function.comp_def, mul_ite, mass] using e

/-- Time, exit and landing state must be kept jointly. Even exact
marginals for time and for landing can miss their coupling. -/
theorem same_marginals :
    let a (t y : Bool) : ℕ := if t = y then 1 else 0
    let b (t y : Bool) : ℕ := if t = y then 0 else 1
    (∀ t, ∑ y, a t y = ∑ y, b t y) ∧
    (∀ y, ∑ t, a t y = ∑ t, b t y) ∧
    a true false ≠ b true false := by decide

/-- Add the same continuation valuation on either side of a
coarse-graining. The next conditional shares agree exactly if the
base reading uses the same projected reference measure. -/
theorem reweight (f : S → C) (K : S → L → S → ℚ) (x : S) (i : L)
    (q : C → ℚ) (live : ∀ c, mass f K x i c = 0 → q c = 0) (g : C → ℚ) :
    ∑ y, K x i y * (q (f y) / mass f K x i (f y) * g (f y)) =
    ∑ c, q c * g c := by
  rw [group f K x i (fun c => q c / mass f K x i c * g c)]
  refine sum_congr rfl fun c _ => ?_
  by_cases e : mass f K x i c = 0
  · simp [e, live c e]
  · rw [← mul_assoc, mul_div_cancel₀ _ e]

#print axioms group
#print axioms preservation
#print axioms same_marginals
#print axioms reweight
end Holonics.ReturnQuotient
