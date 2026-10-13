import Holonics.Objects.RatioBlock
import Holonics.Geometry.Motion
import HolonicsResearch.Geometry.Navigation
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The lifted Riccati relation at the Ratio owner: a pinch is the face of a regular pair

[proved-derived] October 9. Exact repaired source `a52b80f296c0b77f70e384b7ee9817eeb0032c58` passed a focused owner and independent importer with standard axioms; the joined canonical dependency importer subsequently passed with standard axioms. Object 9 of `docs/ELEMENTARY_OBJECTS.md`, continuing `Objects/Ratio` and
`Objects/RatioBlock`. This is obligation 1 of §11 of the
[hourglass record](../../../research/records/2026-10-09_THE_HOURGLASS_PINCH_IS_A_RATIOS_NONUNIT_FIBRE_AND_THE_KASNER_CIRCLE_READS_ITS_SHEAR_ON_THE_J_LINE.md)
(its §2), owed in #62.

**The law.** A ratio is carried as the undivided pair `(p : q)`
(`Geometry/CrossRatio.RatioPresentation`). Its face `x = p/q` is one affine chart of the pair, and
the chart exists only where the denominator is a unit; elsewhere the pair is the retained datum
(`Objects/Ratio`, §4: the log fibre of `(p : 0)`, `p ≠ 0`, is empty, yet the pair is regular). The
Riccati equation `ẋ = a x² + b x + c` is the face of a **linear** flow of the pair,

```text
(ṗ, q̇) = (b p + c q, −a p),     the block [[b, c], [−a, 0]] applied by blockTransport
x = p/q:   ẋ = (ṗ q − p q̇)/q² = (a p² + b p q + c q²)/q² = a x² + b x + c        (q ≠ 0)
```

The quotient rule is the owner's bracket `[v, r] = v.num r.den − r.num v.den` of the velocity with
the pair, and `[velocity, pair] = a p² + b p q + c q²` is the homogeneous Riccati form
(`bracket_liftedVelocity`). Calculus statements are over any nontrivially normed field (`ℝ` and `ℂ`
both, except the integrated bracket law, which is over `ℝ`); the algebra is over a field.

What is proved, with its consumer.

1. **The face solves the Riccati equation off `q = 0`** (`hasDerivAt_div_riccati` for two scalar
   curves, `hasDerivAt_affineFace_riccati` for a curve of undivided pairs). Consumers: the
   passage of `Geometry/Navigation` (item 4) and the pole of `ẋ = λ²`
   (`KasnerShear.pole_hasDerivAt`, drafted: the case `k = 1`, `p₀ = λ₀`, `q₀ = 1` of item 3).
2. **The nonunit fibre is regular, and the pair keeps what the face loses.** In the other chart
   `y = q/p` the same pair solves the Riccati equation with coefficients `(−c, −b, −a)`
   (`hasDerivAt_reciprocal_riccati`): where `q = 0`, `p ≠ 0` the reciprocal face is `0` and crosses
   with the finite velocity `−a` (`hasDerivAt_reciprocal_pinch`), so every nonzero pair has a
   chart (`chart_cover`). The face is blind to the scale of the pair (`affineFace_scale`) while the
   crossing rate `q̇ = −a p` reads it (`pinch_reads_scale`): a receiver that wants `p` at the pinch
   reads the pair, not the face. The total division of Lean sends `p / 0` to `0`, a convention of
   the total function and not a value of the ratio (`affineFace_pinch`); the log fibre refuses it
   (`logFibre_empty_at_pinch`, the owner's `logFibre_eq_empty_of_den_eq_zero`). The bracket of two
   solutions obeys `Ẇ = b W` (`hasDerivAt_bracket_lift`, the infinitesimal form of the owner's
   `bracket_blockTransport`), hence `W(t) = W(t₀) e^{b(t − t₀)}` (`bracket_lift_exp`): independent
   solutions stay independent, so none of them becomes the zero pair
   (`ne_zero_of_bracket_ne_zero`). Existence of solutions for all time, through every initial
   pair, is the companion module `RatioRiccatiFlow` (the exponential of the constant block, with
   `det exp(tM) = e^{tb}` from `RatioBlock.det_exp`).
3. **The special case `ẋ = k x²`** is the free-fall corner of `Geometry/Motion` §10. The block is
   the null generator `quadraticGenerator 0 0 k` (`liftMatrix_pole`), its exact passages
   `1 + tX = [[1, 0], [−k t, 1]]` form a shear group of determinant one
   (`pole_passage_group`, `det_one_add_smul_pole`), never a singular evolution: `p` is constant,
   `q(t) = q₀ − k p₀ t` is affine (`hasDerivAt_pole_pair`, for all `t`), and the face
   `p₀/(q₀ − k p₀ t)` has its pole exactly where `q` vanishes, `t = q₀/(k p₀)` (`pole_time`,
   `hasDerivAt_pole_face`, `shear_passage_face`). In general the discriminant `b² − 4ac` is
   `−4 det` of the trace-free part of the block (`riccati_discriminant`, `liftMatrix_eq_traceFree`),
   the quantity that Motion's classification (turn, boost, free fall) reads; the parabolic case
   `b² = 4ac` is the nilpotent shear (`riccati_parabolic`).
4. **The bounded passage of `Geometry/Navigation` is the face of the first-order pair passage.**
   `eulerPassage a b c h` is `blockTransport` by the block `1 + h·[[b, c], [−a, 0]]`; for
   `(a, b, c) = (−1, 0, T)` its face is `riccatiPassage T x h`
   (`riccatiPassage_eq_face`), the Navigation matrix is `1 + h·M` (`riccatiMatrix_eq_lift`), its
   determinant `1 − h²T` is the factor by which the passage scales the bracket
   (`eulerPassage_bracket_riccatiMatrix_det`), the increment is the Riccati field over the new
   denominator (`eulerPassage_face_sub`), and the passage has velocity `T − x²` at `h = 0`
   (`hasDerivAt_riccatiPassage`).

[open] The matrix Riccati law with its forcing (pressure Hessian and viscosity for a fluid,
curvature for a Jacobi field: obligation 2 of the record); the limit form of the pole's residue
(`−1/a` for every Riccati pole); the nonlinear forcing of Navier–Stokes, which is not a constant
block. A caustic of a fluid rate needs its actual forcing, never this scalar slogan.

No `sorry`, no `axiom`, no `native_decide`; the audit block prints the axioms.
-/

noncomputable section

namespace Holonics.Objects.RatioRiccati

open Holonics
open Holonics.Geometry.Navigation (riccatiPassage riccatiMatrix riccatiMatrix_det)
open Holonics.Geometry.Motion (quadraticGenerator quadraticGenerator_trace_det quadratic_fall)

/-! ## 1. The lift: the Riccati field is the face of a linear flow of the undivided pair -/

section Lift

variable {K : Type*} [Field K]

/-- [definition] The Riccati vector field `x ↦ a x² + b x + c`. -/
def riccatiField (a b c x : K) : K := a * x ^ 2 + b * x + c

/-- [definition] The affine face of an undivided pair: the chart `num / den`. It is a face, not the
pair: the total division of Lean returns `0` at a zero denominator (`affineFace_pinch`), which is
no value of the ratio. The unit-denominator chart of the owner is
`RatioPresentation.fractionalChart`. -/
def affineFace (r : RatioPresentation K) : K := r.num / r.den

/-- [definition] **The lifted velocity.** The velocity of the undivided pair `(p : q)` under the
Riccati field `(a, b, c)`: `(ṗ, q̇) = (b p + c q, −a p)`, the infinitesimal block transport of the
block `[[b, c], [−a, 0]]` (`liftMatrix`) applied by the owner's `blockTransport`. -/
def liftedVelocity (a b c : K) (r : RatioPresentation K) : RatioPresentation K :=
  r.blockTransport b c (-a) 0

/-- [proved-derived] The numerator of the lifted velocity is `ṗ = b p + c q`. -/
theorem liftedVelocity_num (a b c : K) (r : RatioPresentation K) :
    (liftedVelocity a b c r).num = b * r.num + c * r.den := rfl

/-- [proved-derived] The denominator of the lifted velocity is `q̇ = −a p`. -/
theorem liftedVelocity_den (a b c : K) (r : RatioPresentation K) :
    (liftedVelocity a b c r).den = -(a * r.num) := by
  simp only [liftedVelocity, RatioPresentation.blockTransport]
  ring

/-- [proved-derived] **The homogeneous Riccati form is the bracket of the velocity with the pair.**
`[velocity, pair] = a p² + b p q + c q²`: the numerator of the quotient rule for the face. -/
theorem bracket_liftedVelocity (a b c : K) (r : RatioPresentation K) :
    RatioBlock.bracket (liftedVelocity a b c r) r =
      a * r.num ^ 2 + b * r.num * r.den + c * r.den ^ 2 := by
  simp only [RatioBlock.bracket, liftedVelocity_num, liftedVelocity_den]
  ring

/-- [proved-derived] **The Riccati field at the face is the bracket over `q²`.** Where the
denominator is a unit, `a x² + b x + c = [velocity, pair]/q²` for `x = p/q`. -/
theorem riccatiField_affineFace {a b c : K} {r : RatioPresentation K} (hq : r.den ≠ 0) :
    riccatiField a b c (affineFace r) =
      RatioBlock.bracket (liftedVelocity a b c r) r / r.den ^ 2 := by
  rw [bracket_liftedVelocity]
  unfold riccatiField affineFace
  field_simp

/-- [proved-derived] The lifted velocity is linear: the flow is projective, so scaling the pair
scales its velocity. -/
theorem liftedVelocity_scale (a b c u : K) (r : RatioPresentation K) :
    liftedVelocity a b c (r.scale u) = (liftedVelocity a b c r).scale u := by
  apply RatioPresentation.ext <;>
    simp only [liftedVelocity, RatioPresentation.blockTransport, RatioPresentation.scale] <;> ring

end Lift

/-! ## 2. The face solves the Riccati equation wherever the denominator is a unit -/

section Calculus

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- [proved-standard] **The lifted Riccati relation, for two scalar curves.** If
`ṗ = b p + c q` and `q̇ = −a p` at `t`, and `q t ≠ 0`, then the face `p/q` has the derivative
`a x² + b x + c` at `x = p t / q t`. -/
theorem hasDerivAt_div_riccati {a b c : 𝕜} {p q : 𝕜 → 𝕜} {t : 𝕜}
    (hp : HasDerivAt p (b * p t + c * q t) t) (hq : HasDerivAt q (-(a * p t)) t)
    (hne : q t ≠ 0) :
    HasDerivAt (fun s => p s / q s) (riccatiField a b c (p t / q t)) t := by
  refine (hp.fun_div hq hne).congr_deriv ?_
  unfold riccatiField
  field_simp
  ring

/-- [proved-derived] **The lifted Riccati relation at the Ratio owner.** A curve of undivided
pairs `r s = (p s : q s)` whose entries have the lifted velocity (`liftedVelocity`) has, wherever
the denominator is a unit, the face `affineFace (r s)` with velocity `riccatiField a b c` at the
face. The pair flow is the quotient-free object; the face is its chart. -/
theorem hasDerivAt_affineFace_riccati {a b c : 𝕜} {r : 𝕜 → RatioPresentation 𝕜} {t : 𝕜}
    (hnum : HasDerivAt (fun s => (r s).num) (liftedVelocity a b c (r t)).num t)
    (hden : HasDerivAt (fun s => (r s).den) (liftedVelocity a b c (r t)).den t)
    (hne : (r t).den ≠ 0) :
    HasDerivAt (fun s => affineFace (r s)) (riccatiField a b c (affineFace (r t))) t :=
  (hnum.fun_div hden hne).congr_deriv
    (riccatiField_affineFace (a := a) (b := b) (c := c) hne).symm

end Calculus

/-! ## 3. The nonunit fibre: the pinch is regular in the other chart -/

section Pinch

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- [proved-derived] **The reciprocal chart.** Where `p t ≠ 0` the reciprocal face `y = q/p` of the
same pair solves the Riccati equation with coefficients `(−c, −b, −a)`:
`ẏ = −(c y² + b y + a)`. -/
theorem hasDerivAt_reciprocal_riccati {a b c : 𝕜} {p q : 𝕜 → 𝕜} {t : 𝕜}
    (hp : HasDerivAt p (b * p t + c * q t) t) (hq : HasDerivAt q (-(a * p t)) t)
    (hne : p t ≠ 0) :
    HasDerivAt (fun s => q s / p s) (riccatiField (-c) (-b) (-a) (q t / p t)) t := by
  refine (hq.fun_div hp hne).congr_deriv ?_
  unfold riccatiField
  field_simp
  ring

/-- [proved-derived] **The pinch is a finite crossing in the other chart.** At a zero of `q` with
`p ≠ 0`, the reciprocal face is `0` and has the finite velocity `−a`: the pair passes through
the point `[p : 0]`, the point at infinity of the chart `x = p/q`, with a finite velocity. -/
theorem hasDerivAt_reciprocal_pinch {a b c : 𝕜} {p q : 𝕜 → 𝕜} {t : 𝕜}
    (hp : HasDerivAt p (b * p t + c * q t) t) (hq : HasDerivAt q (-(a * p t)) t)
    (hpne : p t ≠ 0) (hq0 : q t = 0) :
    HasDerivAt (fun s => q s / p s) (-a) t := by
  have h := hasDerivAt_reciprocal_riccati hp hq hpne
  rw [hq0, zero_div] at h
  refine h.congr_deriv ?_
  unfold riccatiField
  ring

variable {K : Type*} [Field K]

/-- [proved-derived] **Two charts cover every nonzero pair:** `x = p/q` where `q ≠ 0`, `y = q/p`
where `p ≠ 0`. -/
theorem chart_cover {r : RatioPresentation K} (h : r ≠ ⟨0, 0⟩) : r.den ≠ 0 ∨ r.num ≠ 0 := by
  by_cases hd : r.den = 0
  · right
    intro hn
    exact h (RatioPresentation.ext hn hd)
  · left
    exact hd

/-- [proved-derived] At the pinch `(p : 0)` the total division of Lean returns `0`, a convention
of the total function: it is neither the value `p` nor the point at infinity. -/
theorem affineFace_pinch (p : K) : affineFace (⟨p, 0⟩ : RatioPresentation K) = 0 :=
  div_zero p

/-- [proved-derived] A pinch pair `(p : 0)` with `p ≠ 0` is not the zero pair. -/
theorem pinch_pair_ne_zero {p : K} (hp : p ≠ 0) :
    (⟨p, 0⟩ : RatioPresentation K) ≠ ⟨0, 0⟩ := by
  intro h
  exact hp (congrArg RatioPresentation.num h)

/-- [proved-derived] The lifted velocity at a pinch pair is finite and defined, `(b p, −a p)`:
the flow never divides. -/
theorem pinch_velocity (a b c p : K) :
    liftedVelocity a b c ⟨p, 0⟩ = ⟨b * p, -(a * p)⟩ := by
  apply RatioPresentation.ext <;>
    simp only [liftedVelocity, RatioPresentation.blockTransport] <;> ring

/-- [proved-derived] **The face is blind to the scale of the pair.** A nonzero common factor leaves
the face unchanged. -/
theorem affineFace_scale {u : K} (hu : u ≠ 0) (r : RatioPresentation K) :
    affineFace (r.scale u) = affineFace r := by
  show u * r.num / (u * r.den) = r.num / r.den
  exact mul_div_mul_left _ _ hu

/-- [proved-derived] **A receiver that wants `p` at the pinch reads the pair, not the face.** The
pairs `(p : 0)` and `u·(p : 0)` have the same face (`0`), and both solve the same linear flow
(`liftedVelocity_scale`), but they cross the fibre `q = 0` at different rates: `q̇ = −a p` against
`−a u p`, which differ when `a p ≠ 0` and `u ≠ 1`. -/
theorem pinch_reads_scale {a b c p u : K} (ha : a ≠ 0) (hp : p ≠ 0) (hu : u ≠ 0)
    (hu1 : u ≠ 1) :
    affineFace ((⟨p, 0⟩ : RatioPresentation K).scale u) = affineFace ⟨p, 0⟩ ∧
      (liftedVelocity a b c ((⟨p, 0⟩ : RatioPresentation K).scale u)).den ≠
        (liftedVelocity a b c ⟨p, 0⟩).den := by
  refine ⟨affineFace_scale hu _, ?_⟩
  intro h
  rw [liftedVelocity_scale, pinch_velocity] at h
  have h' : a * p * (u - 1) = 0 := by
    change u * -(a * p) = -(a * p) at h
    linear_combination (-1 : K) * h
  rcases mul_eq_zero.mp h' with h1 | h1
  · exact mul_ne_zero ha hp h1
  · exact hu1 (sub_eq_zero.mp h1)

/-- [proved-derived] **The log chart refuses the pinch; the pair continues.** For `p ≠ 0` the log
fibre of the undivided pair `(p : 0)` is empty (the owner's refusal,
`Ratio.logFibre_eq_empty_of_den_eq_zero`), while the pair is regular (`pinch_velocity`,
`hasDerivAt_reciprocal_pinch`). -/
theorem logFibre_empty_at_pinch {p : ℂ} (hp : p ≠ 0) :
    Ratio.logFibre (Ratio.holonRatio p 0) = ∅ :=
  Ratio.logFibre_eq_empty_of_den_eq_zero (r := Ratio.holonRatio p 0) rfl hp

end Pinch

/-! ## 4. The bracket of two solutions: the pair never degenerates -/

section Abel

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- [proved-derived] **Abel's identity for the lifted flow.** For two solutions of the lifted flow,
the bracket `W = p₁ q₂ − p₂ q₁` of the two undivided pairs has `Ẇ = (tr M) W` with `tr M = b`. This
is the infinitesimal form of the owner's `RatioBlock.bracket_blockTransport` (the finite transport
scales the bracket by the determinant). -/
theorem hasDerivAt_bracket_lift {a b c : 𝕜} {p₁ q₁ p₂ q₂ : 𝕜 → 𝕜} {t : 𝕜}
    (hp₁ : HasDerivAt p₁ (b * p₁ t + c * q₁ t) t) (hq₁ : HasDerivAt q₁ (-(a * p₁ t)) t)
    (hp₂ : HasDerivAt p₂ (b * p₂ t + c * q₂ t) t) (hq₂ : HasDerivAt q₂ (-(a * p₂ t)) t) :
    HasDerivAt (fun s => p₁ s * q₂ s - p₂ s * q₁ s) (b * (p₁ t * q₂ t - p₂ t * q₁ t)) t := by
  have h := (hp₁.mul hq₂).sub (hp₂.mul hq₁)
  refine h.congr_deriv ?_
  ring

end Abel

section AbelReal

/-- [proved-derived] A function with `Ẇ = b W` everywhere is `W(t₀) e^{b(t − t₀)}`. -/
theorem eq_mul_exp_of_hasDerivAt {b : ℝ} {W : ℝ → ℝ} (hW : ∀ t, HasDerivAt W (b * W t) t)
    (t₀ t : ℝ) : W t = W t₀ * Real.exp (b * (t - t₀)) := by
  have hg : ∀ s, HasDerivAt (fun s => W s * Real.exp ((-b) * s)) 0 s := by
    intro s
    have he : HasDerivAt (fun s : ℝ => Real.exp ((-b) * s))
        (Real.exp ((-b) * s) * ((-b) * 1)) s :=
      ((hasDerivAt_id' s).const_mul (-b)).exp
    refine ((hW s).mul he).congr_deriv ?_
    ring
  have hconst : W t * Real.exp ((-b) * t) = W t₀ * Real.exp ((-b) * t₀) :=
    is_const_of_deriv_eq_zero (f := fun s => W s * Real.exp ((-b) * s))
      (fun s => (hg s).differentiableAt) (fun s => (hg s).deriv) t t₀
  have hAC : Real.exp ((-b) * t) * Real.exp (b * (t - t₀)) = Real.exp ((-b) * t₀) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hA : Real.exp ((-b) * t) ≠ 0 := (Real.exp_pos _).ne'
  apply mul_right_cancel₀ hA
  calc W t * Real.exp ((-b) * t) = W t₀ * Real.exp ((-b) * t₀) := hconst
    _ = W t₀ * (Real.exp ((-b) * t) * Real.exp (b * (t - t₀))) := by rw [hAC]
    _ = W t₀ * Real.exp (b * (t - t₀)) * Real.exp ((-b) * t) := by ring

/-- [proved-derived] **The bracket of two solutions of the lifted flow is `W(t₀) e^{b(t − t₀)}`**,
the determinant `e^{tb}` of the constant block's flow (`tr M = b`). -/
theorem bracket_lift_exp {a b c : ℝ} {p₁ q₁ p₂ q₂ : ℝ → ℝ}
    (h1p : ∀ t, HasDerivAt p₁ (b * p₁ t + c * q₁ t) t) (h1q : ∀ t, HasDerivAt q₁ (-(a * p₁ t)) t)
    (h2p : ∀ t, HasDerivAt p₂ (b * p₂ t + c * q₂ t) t) (h2q : ∀ t, HasDerivAt q₂ (-(a * p₂ t)) t)
    (t₀ t : ℝ) :
    p₁ t * q₂ t - p₂ t * q₁ t =
      (p₁ t₀ * q₂ t₀ - p₂ t₀ * q₁ t₀) * Real.exp (b * (t - t₀)) :=
  eq_mul_exp_of_hasDerivAt
    (W := fun s => p₁ s * q₂ s - p₂ s * q₁ s)
    (fun s => hasDerivAt_bracket_lift (h1p s) (h1q s) (h2p s) (h2q s)) t₀ t

/-- [proved-derived] **A solution that belongs to an independent pair never becomes the zero
pair.** If the bracket of two solutions is nonzero at one time it is nonzero at every time, and a
zero pair `(p₁ t : q₁ t) = (0 : 0)` would make it vanish. Only the face of the pair can be
undefined; the carrier stays a point of the projective line. -/
theorem ne_zero_of_bracket_ne_zero {a b c : ℝ} {p₁ q₁ p₂ q₂ : ℝ → ℝ}
    (h1p : ∀ t, HasDerivAt p₁ (b * p₁ t + c * q₁ t) t) (h1q : ∀ t, HasDerivAt q₁ (-(a * p₁ t)) t)
    (h2p : ∀ t, HasDerivAt p₂ (b * p₂ t + c * q₂ t) t) (h2q : ∀ t, HasDerivAt q₂ (-(a * p₂ t)) t)
    {t₀ : ℝ} (hW : p₁ t₀ * q₂ t₀ - p₂ t₀ * q₁ t₀ ≠ 0) (t : ℝ) :
    p₁ t ≠ 0 ∨ q₁ t ≠ 0 := by
  by_contra hc
  push Not at hc
  have h := bracket_lift_exp h1p h1q h2p h2q t₀ t
  have h0 : p₁ t * q₂ t - p₂ t * q₁ t = 0 := by
    rw [hc.1, hc.2]
    ring
  have hexp : Real.exp (b * (t - t₀)) ≠ 0 := (Real.exp_pos _).ne'
  exact mul_ne_zero hW hexp (h.symm.trans h0)

end AbelReal

/-! ## 5. The special case `ẋ = k x²`: a pole is the face of a regular shear -/

section Pole

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- [proved-derived] **The pair of `ẋ = k x²`.** `p` is constant and `q̇ = −k p`, so `q` is affine
in `t`: the pair is regular for every `t`, with no hypothesis. -/
theorem hasDerivAt_pole_pair (k p₀ q₀ t : 𝕜) :
    HasDerivAt (fun _ : 𝕜 => p₀) 0 t ∧
      HasDerivAt (fun s : 𝕜 => q₀ - k * p₀ * s) (-(k * p₀)) t :=
  ⟨hasDerivAt_const t p₀,
    (((hasDerivAt_id' t).const_mul (k * p₀)).const_sub q₀).congr_deriv (by ring)⟩

/-- [proved-derived] **The face of `ẋ = k x²` solves it off the pole.** `p₀/(q₀ − k p₀ s)` has the
derivative `k x²` at `x = p₀/(q₀ − k p₀ t)` wherever `q₀ − k p₀ t ≠ 0` (the case `k = 1`,
`p₀ = λ₀`, `q₀ = 1` is `KasnerShear.pole_hasDerivAt`). -/
theorem hasDerivAt_pole_face {k p₀ q₀ t : 𝕜} (h : q₀ - k * p₀ * t ≠ 0) :
    HasDerivAt (fun s => p₀ / (q₀ - k * p₀ * s)) (k * (p₀ / (q₀ - k * p₀ * t)) ^ 2) t := by
  obtain ⟨hp, hq⟩ := hasDerivAt_pole_pair k p₀ q₀ t
  have hp' : HasDerivAt (fun _ : 𝕜 => p₀) (0 * p₀ + 0 * (q₀ - k * p₀ * t)) t :=
    hp.congr_deriv (by ring)
  have h' := hasDerivAt_div_riccati (a := k) (b := 0) (c := 0)
    (p := fun _ : 𝕜 => p₀) (q := fun s : 𝕜 => q₀ - k * p₀ * s) hp' hq h
  refine h'.congr_deriv ?_
  unfold riccatiField
  ring

end Pole

section PoleTime

variable {K : Type*} [Field K]

/-- [proved-derived] **The pole is exactly where `q` vanishes:** `q₀ − k p₀ t = 0` iff
`t = q₀/(k p₀)`. -/
theorem pole_time {k p₀ q₀ t : K} (h : k * p₀ ≠ 0) :
    q₀ - k * p₀ * t = 0 ↔ t = q₀ / (k * p₀) := by
  constructor
  · intro hq
    rw [eq_div_iff h]
    linear_combination (-1 : K) * hq
  · intro ht
    have h1 := (eq_div_iff h).mp ht
    linear_combination (-1 : K) * h1

/-- [proved-derived] **The exact passage of `ẋ = k x²` is a shear on the pair.** The block
`[[1, 0], [−k t, 1]]` carries `(p : q)` to `(p : q − k t p)`. -/
theorem shear_passage (k t : K) (r : RatioPresentation K) :
    r.blockTransport 1 0 (-(k * t)) 1 = ⟨r.num, r.den - k * t * r.num⟩ := by
  apply RatioPresentation.ext <;>
    simp only [RatioPresentation.blockTransport] <;> ring

/-- [proved-derived] **The face of the shear passage has the pole.** The point `(x₀ : 1)` is carried
to the face `x₀/(1 − k x₀ t)`, which is `x₀`'s Riccati solution for `ẋ = k x²`; the pair passage
is regular for every `t`. -/
theorem shear_passage_face (k x₀ t : K) :
    affineFace ((RatioBlock.point x₀).blockTransport 1 0 (-(k * t)) 1) =
      x₀ / (1 - k * x₀ * t) := by
  unfold affineFace
  rw [shear_passage]
  show x₀ / (1 - k * t * x₀) = x₀ / (1 - k * x₀ * t)
  rw [mul_right_comm k t x₀]

end PoleTime

/-! ## 6. The block, and the three kinds of quadratic motion -/

section Block

variable {K : Type*} [Field K]

/-- [definition] **The flow block of the lift**: the constant matrix `[[b, c], [−a, 0]]` acting on
the column `(p, q)`. -/
def liftMatrix (a b c : K) : Matrix (Fin 2) (Fin 2) K := !![b, c; -a, 0]

/-- [proved-derived] The block has trace `b` and determinant `a c`. -/
theorem liftMatrix_trace_det (a b c : K) :
    (liftMatrix a b c).trace = b ∧ (liftMatrix a b c).det = a * c := by
  simp only [liftMatrix, Matrix.trace_fin_two_of, Matrix.det_fin_two_of]
  exact ⟨by ring, by ring⟩

section Discriminant

variable [CharZero K]

/-- [proved-derived] **The block is a scalar plus Motion's quadratic generator.**
`[[b, c], [−a, 0]] = (b/2)·1 + X` with `X = quadraticGenerator c (b/2) a`, trace-free. -/
theorem liftMatrix_eq_traceFree (a b c : K) :
    liftMatrix a b c =
      (b / 2) • (1 : Matrix (Fin 2) (Fin 2) K) + quadraticGenerator c (b / 2) a := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [liftMatrix, quadraticGenerator]

/-- [proved-derived] **The Riccati discriminant is `−4 det` of the trace-free part:**
`b² − 4ac = −4 (c a − (b/2)²)`. The scalar part is a common factor of the pair, invisible to the
face; the trace-free part is classified by `Geometry/Motion` §10 by the sign of its determinant. -/
theorem riccati_discriminant (a b c : K) :
    b ^ 2 - 4 * a * c = -4 * (quadraticGenerator c (b / 2) a).det := by
  rw [(quadraticGenerator_trace_det c (b / 2) a).2.1]
  ring

/-- [proved-derived] **The parabolic Riccati flow is free fall.** If `b² = 4ac` the trace-free part
is a nilpotent shear whose exact passages compose additively (`Motion.quadratic_fall`). -/
theorem riccati_parabolic {a b c : K} (hdisc : b ^ 2 = 4 * a * c) (s t : K) :
    quadraticGenerator c (b / 2) a * quadraticGenerator c (b / 2) a = 0 ∧
      (1 + s • quadraticGenerator c (b / 2) a) * (1 + t • quadraticGenerator c (b / 2) a) =
        1 + (s + t) • quadraticGenerator c (b / 2) a := by
  have h0 : (quadraticGenerator c (b / 2) a).det = 0 := by
    rw [(quadraticGenerator_trace_det c (b / 2) a).2.1]
    linear_combination (-1 / 4 : K) * hdisc
  exact quadratic_fall h0 s t

end Discriminant

/-- [proved-derived] **`ẋ = k x²` has the null generator as its block.** `[[0, 0], [−k, 0]]` is
`quadraticGenerator 0 0 k`, of determinant `0` (free fall). -/
theorem liftMatrix_pole (k : K) : liftMatrix k 0 0 = quadraticGenerator 0 0 k := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [liftMatrix, quadraticGenerator]

/-- [proved-derived] The exact passage `1 + t X` of the null generator is `[[1, 0], [−k t, 1]]`. -/
theorem one_add_smul_pole (k t : K) :
    (1 : Matrix (Fin 2) (Fin 2) K) + t • liftMatrix k 0 0 = !![1, 0; -(k * t), 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [liftMatrix] <;> ring

/-- [proved-derived] **A null generator is a shear group of determinant one, never a singular
evolution:** `det(1 + t X) = 1` for every `t`. -/
theorem det_one_add_smul_pole (k t : K) :
    ((1 : Matrix (Fin 2) (Fin 2) K) + t • liftMatrix k 0 0).det = 1 := by
  rw [one_add_smul_pole, Matrix.det_fin_two_of]
  ring

/-- [proved-derived] **The exact passages of `ẋ = k x²` compose additively**, by
`Motion.quadratic_fall` applied to the null generator. -/
theorem pole_passage_group (k s t : K) :
    ((1 : Matrix (Fin 2) (Fin 2) K) + s • liftMatrix k 0 0) * (1 + t • liftMatrix k 0 0) =
      1 + (s + t) • liftMatrix k 0 0 := by
  have h0 : (quadraticGenerator 0 0 k).det = 0 := by
    rw [(quadraticGenerator_trace_det 0 0 k).2.1]
    ring
  rw [liftMatrix_pole]
  exact (quadratic_fall h0 s t).2

end Block

/-! ## 7. The bounded passage of `Geometry/Navigation`: the face of a first-order pair passage -/

section Passage

variable {K : Type*} [Field K]

/-- [definition] **The first-order passage of the pair** along the lifted flow: `blockTransport`
by `1 + h·[[b, c], [−a, 0]] = [[1 + h b, h c], [−h a, 1]]`, i.e. `r ↦ r + h·(velocity)`
(`eulerPassage_num`, `eulerPassage_den`). It is a passage of the pair, not a tick. -/
def eulerPassage (a b c h : K) (r : RatioPresentation K) : RatioPresentation K :=
  r.blockTransport (1 + h * b) (h * c) (-(h * a)) 1

/-- [proved-derived] The numerator of the passage is `p + h ṗ`. -/
theorem eulerPassage_num (a b c h : K) (r : RatioPresentation K) :
    (eulerPassage a b c h r).num = r.num + h * (liftedVelocity a b c r).num := by
  simp only [eulerPassage, RatioPresentation.blockTransport, liftedVelocity_num]
  ring

/-- [proved-derived] The denominator of the passage is `q + h q̇`. -/
theorem eulerPassage_den (a b c h : K) (r : RatioPresentation K) :
    (eulerPassage a b c h r).den = r.den + h * (liftedVelocity a b c r).den := by
  simp only [eulerPassage, RatioPresentation.blockTransport, liftedVelocity_den]
  ring

/-- [proved-derived] The numerator of the passage of the point `(x : 1)`. -/
theorem eulerPassage_point_num (a b c h x : K) :
    (eulerPassage a b c h (RatioBlock.point x)).num = x + h * (b * x + c) := by
  simp only [eulerPassage, RatioPresentation.blockTransport, RatioBlock.point]
  ring

/-- [proved-derived] The denominator of the passage of the point `(x : 1)`. -/
theorem eulerPassage_point_den (a b c h x : K) :
    (eulerPassage a b c h (RatioBlock.point x)).den = 1 - h * (a * x) := by
  simp only [eulerPassage, RatioPresentation.blockTransport, RatioBlock.point]
  ring

/-- [proved-derived] The face of the passage of `(x : 1)` is the Möbius map
`(x + h(b x + c))/(1 − h a x)`. -/
theorem affineFace_eulerPassage_point (a b c h x : K) :
    affineFace (eulerPassage a b c h (RatioBlock.point x)) =
      (x + h * (b * x + c)) / (1 - h * (a * x)) := by
  unfold affineFace
  rw [eulerPassage_point_num, eulerPassage_point_den]

/-- [proved-derived] **The increment of the face is the Riccati field over the new denominator:**
`face(passage) − x = h (a x² + b x + c)/(1 − h a x)`. -/
theorem eulerPassage_face_sub {a b c h x : K} (hq : 1 - h * (a * x) ≠ 0) :
    affineFace (eulerPassage a b c h (RatioBlock.point x)) - x =
      h * riccatiField a b c x / (1 - h * (a * x)) := by
  rw [affineFace_eulerPassage_point]
  unfold riccatiField
  rw [eq_div_iff hq, sub_mul, div_mul_cancel₀ _ hq]
  ring

/-- [proved-derived] **The passage scales the bracket by the determinant of its block:**
`[Ep, Eq] = (1 + h b + h² a c)[p, q]` (the owner's `bracket_blockTransport`). -/
theorem eulerPassage_bracket (a b c h : K) (p q : RatioPresentation K) :
    RatioBlock.bracket (eulerPassage a b c h p) (eulerPassage a b c h q) =
      (1 + h * b + h ^ 2 * (a * c)) * RatioBlock.bracket p q := by
  unfold eulerPassage
  rw [RatioBlock.bracket_blockTransport]
  ring

/-- [proved-derived] **The derivative of the face of the passage in `h` at `h = 0` is the Riccati
field.** The family of Möbius maps starts with velocity `a x² + b x + c`. -/
theorem hasDerivAt_eulerPassage_face {𝕜 : Type*} [NontriviallyNormedField 𝕜] (a b c x : 𝕜) :
    HasDerivAt (fun u : 𝕜 => affineFace (eulerPassage a b c u (RatioBlock.point x)))
      (riccatiField a b c x) 0 := by
  have hn : HasDerivAt (fun u : 𝕜 => x + u * (b * x + c)) (1 * (b * x + c)) 0 :=
    ((hasDerivAt_id' (0 : 𝕜)).mul_const (b * x + c)).const_add x
  have hd : HasDerivAt (fun u : 𝕜 => 1 - u * (a * x)) (-(1 * (a * x))) 0 :=
    ((hasDerivAt_id' (0 : 𝕜)).mul_const (a * x)).const_sub 1
  have h0 : (1 : 𝕜) - 0 * (a * x) ≠ 0 := by simp
  have hfun : (fun u : 𝕜 => affineFace (eulerPassage a b c u (RatioBlock.point x))) =
      fun u : 𝕜 => (x + u * (b * x + c)) / (1 - u * (a * x)) := by
    funext u
    exact affineFace_eulerPassage_point a b c u x
  rw [hfun]
  refine (hn.fun_div hd h0).congr_deriv ?_
  unfold riccatiField
  simp only [zero_mul, sub_zero, add_zero]
  ring1

end Passage

section Navigation

/-- [proved-derived] **The Navigation matrix is `1 + h·M`.** `riccatiMatrix T h = [[1, hT], [h, 1]]`
is the first-order block of the lift of `ẋ = T − x²`, i.e. `(a, b, c) = (−1, 0, T)`. -/
theorem riccatiMatrix_eq_lift (T h : ℝ) :
    riccatiMatrix T h = (1 : Matrix (Fin 2) (Fin 2) ℝ) + h • liftMatrix (-1 : ℝ) 0 T := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [riccatiMatrix, liftMatrix]

/-- [proved-derived] **`riccatiPassage` is the face of the first-order pair passage.** The bounded
Möbius step `(x + hT)/(1 + hx)` of `Geometry/Navigation` is `affineFace` of `eulerPassage` for the
lift of `ẋ = T − x²`, `(a, b, c) = (−1, 0, T)`. -/
theorem riccatiPassage_eq_face (T x h : ℝ) :
    riccatiPassage T x h = affineFace (eulerPassage (-1 : ℝ) 0 T h (RatioBlock.point x)) := by
  rw [affineFace_eulerPassage_point]
  unfold riccatiPassage
  congr 1 <;> ring

/-- [proved-derived] **The Navigation determinant is the bracket's scale factor.**
`[Ep, Eq] = det(riccatiMatrix T h)·[p, q] = (1 − h²T)[p, q]`: the factor of
`riccatiPassage_difference`. -/
theorem eulerPassage_bracket_riccatiMatrix_det (T h : ℝ) (p q : RatioPresentation ℝ) :
    RatioBlock.bracket (eulerPassage (-1 : ℝ) 0 T h p) (eulerPassage (-1 : ℝ) 0 T h q) =
      (riccatiMatrix T h).det * RatioBlock.bracket p q := by
  rw [riccatiMatrix_det, eulerPassage_bracket]
  ring

/-- [proved-derived] **The bounded passage has the Riccati velocity at `h = 0`:**
`d/dh riccatiPassage T x h |_{h=0} = T − x²`, the field of `ẋ = T − x²`. -/
theorem hasDerivAt_riccatiPassage (T x : ℝ) :
    HasDerivAt (fun h : ℝ => riccatiPassage T x h) (T - x ^ 2) 0 := by
  have hd := hasDerivAt_eulerPassage_face (-1 : ℝ) 0 T x
  have hfun : (fun h : ℝ => riccatiPassage T x h) =
      fun h : ℝ => affineFace (eulerPassage (-1 : ℝ) 0 T h (RatioBlock.point x)) := by
    funext h
    exact riccatiPassage_eq_face T x h
  rw [hfun]
  refine hd.congr_deriv ?_
  unfold riccatiField
  ring

end Navigation

section Audit

#print axioms bracket_liftedVelocity
#print axioms riccatiField_affineFace
#print axioms liftedVelocity_scale
#print axioms hasDerivAt_div_riccati
#print axioms hasDerivAt_affineFace_riccati
#print axioms hasDerivAt_reciprocal_riccati
#print axioms hasDerivAt_reciprocal_pinch
#print axioms chart_cover
#print axioms affineFace_pinch
#print axioms pinch_velocity
#print axioms affineFace_scale
#print axioms pinch_reads_scale
#print axioms logFibre_empty_at_pinch
#print axioms hasDerivAt_bracket_lift
#print axioms eq_mul_exp_of_hasDerivAt
#print axioms bracket_lift_exp
#print axioms ne_zero_of_bracket_ne_zero
#print axioms hasDerivAt_pole_pair
#print axioms hasDerivAt_pole_face
#print axioms pole_time
#print axioms shear_passage
#print axioms shear_passage_face
#print axioms liftMatrix_trace_det
#print axioms liftMatrix_eq_traceFree
#print axioms riccati_discriminant
#print axioms riccati_parabolic
#print axioms liftMatrix_pole
#print axioms one_add_smul_pole
#print axioms det_one_add_smul_pole
#print axioms pole_passage_group
#print axioms eulerPassage_num
#print axioms eulerPassage_den
#print axioms affineFace_eulerPassage_point
#print axioms eulerPassage_face_sub
#print axioms eulerPassage_bracket
#print axioms hasDerivAt_eulerPassage_face
#print axioms riccatiMatrix_eq_lift
#print axioms riccatiPassage_eq_face
#print axioms eulerPassage_bracket_riccatiMatrix_det
#print axioms hasDerivAt_riccatiPassage

end Audit

end Holonics.Objects.RatioRiccati
