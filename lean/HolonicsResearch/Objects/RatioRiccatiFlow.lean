import HolonicsResearch.Objects.RatioRiccati
import Holonics.Objects.RatioBlock
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The lifted Riccati flow exists for all time and never degenerates

[proved-derived] October 9. Exact repaired source `a52b80f296c0b77f70e384b7ee9817eeb0032c58` passed a focused owner and independent importer with standard axioms; the joined canonical dependency importer subsequently passed with standard axioms. Companion of `HolonicsResearch/Objects/RatioRiccati` (obligation 1 of §11 of the
[hourglass record](../../../research/records/2026-10-09_THE_HOURGLASS_PINCH_IS_A_RATIOS_NONUNIT_FIBRE_AND_THE_KASNER_CIRCLE_READS_ITS_SHEAR_ON_THE_J_LINE.md),
owed in #62). There the face of a solution of the lifted flow `(ṗ, q̇) = (b p + c q, −a p)` was
shown to solve the Riccati equation off `q = 0`, and independent solutions to keep their bracket
`W(t₀) e^{b(t − t₀)}`. Here the solutions are constructed, over `ℂ`; real initial data alone does not certify a real-valued flow for complex coefficients, by the exponential of the constant block `M = [[b, c], [−a, 0]]`:

1. **The fundamental matrix** `Φ(t) = exp(t M)` has `det Φ(t) = e^{t b}` (`det_exp_liftMatrix`,
   from the owner's `RatioBlock.det_exp`: `tr M = b`), so it is invertible for every `t`; the
   entries satisfy `Φ' = M Φ` (`hasDerivAt_fundamental`, the left-multiplication form of the
   owner's `RatioBlock.hasDerivAt_exp_entries`).
2. **Every initial pair has an entire solution** `flow a b c r₀ t = Φ(t) r₀` with
   `flow a b c r₀ 0 = r₀` (`flow_zero`) whose entries have the lifted velocity at every `t`
   (`flow_solves`), and **it is the zero pair at no time** unless `r₀` is (`flow_ne_zero`): the
   carrier is a point of the projective line for all `t`, and only its face can be undefined.
3. **The pinch is returned, not deleted.** Where the denominator of the flow vanishes its
   numerator does not (`flow_pinch_num_ne_zero`), the owner's log chart refuses the pair
   (`logFibre_flow_pinch`, from `Ratio.logFibre_eq_empty_of_den_eq_zero`), and off the pinch the
   face solves `ẋ = a x² + b x + c` (`hasDerivAt_flow_face`, from
   `RatioRiccati.hasDerivAt_affineFace_riccati`). The face of the flow is the meromorphic solution
   of the Riccati equation through the face of `r₀`; its poles are the zeros of the denominator.

[open] A solution through a given initial pair is *constructed* here; that it is the only one
(Grönwall uniqueness for the constant-coefficient linear flow) is not proved. The matrix Riccati law
with its forcing is obligation 2 of the record.

No `sorry`, no `axiom`, no `native_decide`; the audit block prints the axioms.
-/

noncomputable section

namespace Holonics.Objects.RatioRiccatiFlow

open Holonics
open Holonics.Objects.RatioRiccati
open scoped Matrix.Norms.Operator

/-! ## 1. The fundamental matrix -/

/-- [proved-derived] The entries of `exp(uA)` move by the entries of `A exp(tA)`: the
left-multiplication form of `RatioBlock.hasDerivAt_exp_entries` (which has `exp(tA) A`). -/
theorem hasDerivAt_exp_entries_left (A : Matrix (Fin 2) (Fin 2) ℂ) (t : ℂ) (i j : Fin 2) :
    HasDerivAt (fun u : ℂ => NormedSpace.exp (u • A) i j)
      ((A * NormedSpace.exp (t • A)) i j) t :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) j).comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => Fin 2 → ℂ) i)).hasFDerivAt.comp_hasDerivAt
    t (hasDerivAt_exp_smul_const' (𝕂 := ℂ) A t)

/-- [definition] **The fundamental matrix** `Φ(t) = exp(t M)` of the lifted flow with block
`M = [[b, c], [−a, 0]]` (`liftMatrix`). -/
def fundamental (a b c t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  NormedSpace.exp (t • liftMatrix a b c)

/-- [proved-derived] **`det Φ(t) = e^{t b}`**, from `RatioBlock.det_exp` and `tr M = b`. -/
theorem det_exp_liftMatrix (a b c t : ℂ) :
    (fundamental a b c t).det = Complex.exp (t * b) := by
  unfold fundamental
  rw [RatioBlock.det_exp, Matrix.trace_smul, (liftMatrix_trace_det a b c).1, smul_eq_mul]

/-- [proved-derived] The fundamental matrix is the identity at `t = 0`. -/
theorem fundamental_zero (a b c : ℂ) : fundamental a b c 0 = 1 := by
  unfold fundamental
  rw [zero_smul]
  exact NormedSpace.exp_zero

/-- [proved-derived] `Φ' = M Φ`, entrywise. -/
theorem hasDerivAt_fundamental (a b c t : ℂ) (i j : Fin 2) :
    HasDerivAt (fun u : ℂ => fundamental a b c u i j)
      ((liftMatrix a b c * fundamental a b c t) i j) t :=
  hasDerivAt_exp_entries_left (liftMatrix a b c) t i j

/-- [proved-derived] The first row of `M Φ`: `b Φ₀ⱼ + c Φ₁ⱼ`. -/
theorem liftMatrix_mul_apply_zero (a b c : ℂ) (Φ : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin 2) :
    (liftMatrix a b c * Φ) 0 j = b * Φ 0 j + c * Φ 1 j := by
  simp [liftMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- [proved-derived] The second row of `M Φ`: `−a Φ₀ⱼ`. -/
theorem liftMatrix_mul_apply_one (a b c : ℂ) (Φ : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin 2) :
    (liftMatrix a b c * Φ) 1 j = -(a * Φ 0 j) := by
  simp [liftMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-! ## 2. The flow of an initial pair -/

/-- [definition] **The flow of an initial pair** `r₀ = (p₀ : q₀)`: `Φ(t) r₀`, the pair
`(Φ₀₀ p₀ + Φ₀₁ q₀ : Φ₁₀ p₀ + Φ₁₁ q₀)`. -/
def flow (a b c : ℂ) (r₀ : RatioPresentation ℂ) (t : ℂ) : RatioPresentation ℂ :=
  ⟨r₀.num * fundamental a b c t 0 0 + r₀.den * fundamental a b c t 0 1,
    r₀.num * fundamental a b c t 1 0 + r₀.den * fundamental a b c t 1 1⟩

/-- [proved-derived] The flow starts at the initial pair. -/
theorem flow_zero (a b c : ℂ) (r₀ : RatioPresentation ℂ) : flow a b c r₀ 0 = r₀ := by
  have h0 : fundamental a b c 0 = 1 := fundamental_zero a b c
  apply RatioPresentation.ext
  · simp [flow, h0]
  · simp [flow, h0]

/-- [proved-derived] **The flow solves the lifted flow at every `t`:** both entries have the lifted
velocity `(b p + c q, −a p)` of `RatioRiccati.liftedVelocity`. -/
theorem flow_solves (a b c : ℂ) (r₀ : RatioPresentation ℂ) (t : ℂ) :
    HasDerivAt (fun u => (flow a b c r₀ u).num) (liftedVelocity a b c (flow a b c r₀ t)).num t ∧
      HasDerivAt (fun u => (flow a b c r₀ u).den)
        (liftedVelocity a b c (flow a b c r₀ t)).den t := by
  have h00 := hasDerivAt_fundamental a b c t 0 0
  have h01 := hasDerivAt_fundamental a b c t 0 1
  have h10 := hasDerivAt_fundamental a b c t 1 0
  have h11 := hasDerivAt_fundamental a b c t 1 1
  rw [liftMatrix_mul_apply_zero] at h00 h01
  rw [liftMatrix_mul_apply_one] at h10 h11
  constructor
  · have h := (h00.const_mul r₀.num).add (h01.const_mul r₀.den)
    refine h.congr_deriv ?_
    rw [liftedVelocity_num]
    simp only [flow]
    ring
  · have h := (h10.const_mul r₀.num).add (h11.const_mul r₀.den)
    refine h.congr_deriv ?_
    rw [liftedVelocity_den]
    simp only [flow]
    ring

/-- [proved-derived] **The flow of a nonzero pair is the zero pair at no time:** `Φ(t)` is
invertible (`det Φ(t) = e^{t b} ≠ 0`), so the carrier stays a point of the projective line even
where its face is undefined. -/
theorem flow_ne_zero (a b c : ℂ) {r₀ : RatioPresentation ℂ} (h : r₀ ≠ ⟨0, 0⟩) (t : ℂ) :
    flow a b c r₀ t ≠ ⟨0, 0⟩ := by
  intro hz
  have hnum : r₀.num * fundamental a b c t 0 0 + r₀.den * fundamental a b c t 0 1 = 0 :=
    congrArg RatioPresentation.num hz
  have hden : r₀.num * fundamental a b c t 1 0 + r₀.den * fundamental a b c t 1 1 = 0 :=
    congrArg RatioPresentation.den hz
  have hdet : fundamental a b c t 0 0 * fundamental a b c t 1 1 -
      fundamental a b c t 0 1 * fundamental a b c t 1 0 ≠ 0 := by
    have h1 := det_exp_liftMatrix a b c t
    rw [Matrix.det_fin_two] at h1
    rw [h1]
    exact Complex.exp_ne_zero _
  have hp : r₀.num * (fundamental a b c t 0 0 * fundamental a b c t 1 1 -
      fundamental a b c t 0 1 * fundamental a b c t 1 0) = 0 := by
    linear_combination (fundamental a b c t 1 1) * hnum - (fundamental a b c t 0 1) * hden
  have hq : r₀.den * (fundamental a b c t 0 0 * fundamental a b c t 1 1 -
      fundamental a b c t 0 1 * fundamental a b c t 1 0) = 0 := by
    linear_combination (fundamental a b c t 0 0) * hden - (fundamental a b c t 1 0) * hnum
  exact h (RatioPresentation.ext ((mul_eq_zero.mp hp).resolve_right hdet)
    ((mul_eq_zero.mp hq).resolve_right hdet))

/-- [proved-derived] **Every nonzero pair has an entire solution of the lifted flow that is the
zero pair at no time.** -/
theorem exists_global_solution (a b c : ℂ) {r₀ : RatioPresentation ℂ} (h : r₀ ≠ ⟨0, 0⟩) :
    ∃ r : ℂ → RatioPresentation ℂ, r 0 = r₀ ∧
      (∀ t, HasDerivAt (fun u => (r u).num) (liftedVelocity a b c (r t)).num t ∧
        HasDerivAt (fun u => (r u).den) (liftedVelocity a b c (r t)).den t) ∧
      ∀ t, r t ≠ ⟨0, 0⟩ :=
  ⟨flow a b c r₀, flow_zero a b c r₀, fun t => flow_solves a b c r₀ t,
    fun t => flow_ne_zero a b c h t⟩

/-! ## 3. The pinch of the flow: the carrier is returned -/

/-- [proved-derived] **At a pinch of the flow the numerator does not vanish:** the pair is
`(p : 0)` with `p ≠ 0`, a point of the projective line that the face reads as a pole. -/
theorem flow_pinch_num_ne_zero (a b c : ℂ) {r₀ : RatioPresentation ℂ} (h : r₀ ≠ ⟨0, 0⟩) {t : ℂ}
    (hq : (flow a b c r₀ t).den = 0) : (flow a b c r₀ t).num ≠ 0 := by
  intro hn
  exact flow_ne_zero a b c h t (RatioPresentation.ext hn hq)

/-- [proved-derived] **The log chart refuses the pinch of the flow** (the owner's
`Ratio.logFibre_eq_empty_of_den_eq_zero`), while the carrier continues. -/
theorem logFibre_flow_pinch (a b c : ℂ) {r₀ : RatioPresentation ℂ} (h : r₀ ≠ ⟨0, 0⟩) {t : ℂ}
    (hq : (flow a b c r₀ t).den = 0) : Ratio.logFibre (flow a b c r₀ t) = ∅ :=
  Ratio.logFibre_eq_empty_of_den_eq_zero hq (flow_pinch_num_ne_zero a b c h hq)

/-- [proved-derived] **Off the pinch the face of the flow solves the Riccati equation:**
`ẋ = a x² + b x + c` (`RatioRiccati.hasDerivAt_affineFace_riccati`). -/
theorem hasDerivAt_flow_face (a b c : ℂ) (r₀ : RatioPresentation ℂ) {t : ℂ}
    (hne : (flow a b c r₀ t).den ≠ 0) :
    HasDerivAt (fun u => affineFace (flow a b c r₀ u))
      (riccatiField a b c (affineFace (flow a b c r₀ t))) t :=
  hasDerivAt_affineFace_riccati (r := flow a b c r₀) (flow_solves a b c r₀ t).1
    (flow_solves a b c r₀ t).2 hne

section Audit

#print axioms det_exp_liftMatrix
#print axioms fundamental_zero
#print axioms hasDerivAt_fundamental
#print axioms flow_zero
#print axioms flow_solves
#print axioms flow_ne_zero
#print axioms exists_global_solution
#print axioms flow_pinch_num_ne_zero
#print axioms logFibre_flow_pinch
#print axioms hasDerivAt_flow_face

end Audit

end Holonics.Objects.RatioRiccatiFlow
