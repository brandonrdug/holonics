import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic
import HolonicsResearch.HNN.ComplementFisher
import HolonicsResearch.HNN.ExchangeWitness
import HolonicsResearch.Gauge.CurvatureAndGap

/-!
# Weighted dynamical zeta, Fisher-heat identity, spatial-temporal gap bounds, and constitutive media

This module formally unifies five algebraic and analytic laws across `Aeon`, `Holarchy`, and
`Physics`:

1. **Canonical Fisher–Heat–Entropy Identity** (`canonical_quadruple_identity`): for any finite
   weighted ensemble `Z(β) = ∑ i, g i * exp (-β * E i)` (`g i > 0`),
   `-S'(β)/β = C(β)/β² = I(β) = Var_β(E) = (log Z)''(β)`.
2. **Prime-Cycle / Dynamical Zeta Cumulant Series** (`hasSum_primeCycle_secondDeriv`,
   `missing_m_strictly_underestimates`, `selberg_transverse_weight_eq`): for a primitive orbit of
   length `ℓ > 0` and stability weight `w > 0` with `w * exp (-β * ℓ) < 1`,
   `(d²/dβ²)(-log(1 - w e^(-βℓ))) = ℓ² w e^(-βℓ) / (1 - w e^(-βℓ))² = ∑_{m≥1} m ℓ² (w e^(-βℓ))^m`.
   This recovers `∑_{n≥2} Λ(n) log n / n^β` at `ℓ = log p, w = 1`, repairs the missing repeat
   factor `m` in the naive periodic-orbit Fisher formula, and joins the transverse Selberg sum to
   `1 / (2 sinh(ℓ/2))`.
3. **Spatial–Temporal Gap Upper and Lower Bounds** (`two_state_gap_lower_bound`,
   `popoviciu_gap_upper_bound`, `freeze_wall_upper_bound`, `two_state_fisher_closed_form`,
   `discrete_thermodynamic_length_sq_le`, `constant_heat_capacity_attains_bound`,
   `continuous_thermodynamic_length_sq_le`): exact two-sided bounds between informational distance,
   entropy reduction, dominant-mass freezing (`ComplementFisher`), and temporal/spectral gaps.
4. **Constitutive Medium `(ε, μ)`, Impedance Matching, Spacetime Dilation & Cavity Mass Gap**
   (`scale_medium_keeps_impedance_dilates_speed`, `reflection_sq_add_powerTrans`,
   `powerTrans_eq_one_iff`, `poynting_eq_speed_mul_density`, `lorentz_spacetime_area_and_number`,
   `waveguide_vp_mul_vg`, `waveguide_lorentz_gamma`, `hasDerivAt_inductiveEnergy`): permittivity
   `ε` and permeability `μ` factor into propagation speed `c = 1/√(εμ)` and wave impedance
   `Z = √(μ/ε)`. Scaling `(ε, μ) ↦ (λ ε, λ μ)` dilates `c ↦ c/λ` (compressing spatial energy
   density `u = S_P / c`) while keeping `Z` invariant (zero reflection / perfect orchestration).
5. **Stokes-Silent Interior Energy, Expansion vs. Binding, and Force-Sector Separation**
   (`dark_interior_cycle_silent_yet_massive`, `friedmann_expansion_vs_binding`,
   `force_sector_algebraic_separation`): a closed interior 3-cycle carries zero vertex divergence
   (`d₀ᵀ J = 0`) yet strictly positive stored inductive energy; Friedmann acceleration flips sign
   at `Λ = κ(ρ + 3p)/2`; non-Abelian commutator and chiral 3-cycle witnesses separate the sectors.

No `sorry`, no custom axioms, no `native_decide`.
-/

noncomputable section

namespace HolonicsResearch.Aeon.Production.ZetaConstitutiveBounds

open scoped BigOperators Matrix
open Finset Real

/-! ## Section 1. Canonical Fisher–Heat–Entropy Identity -/

section CanonicalEnsemble

variable {ι : Type*} [Fintype ι]

/-- Partition function `Z(β) = ∑ i, g i * exp (-β * E i)` with positive multiplicity/stability
weights `g`. -/
def Z (g E : ι → ℝ) (β : ℝ) : ℝ :=
  ∑ i, g i * Real.exp (-β * E i)

/-- Cumulant generating function `ψ(β) = log Z(β)`. -/
def logZ (g E : ι → ℝ) (β : ℝ) : ℝ :=
  Real.log (Z g E β)

/-- Gibbs distribution `p_β(i) = g i * exp (-β * E i) / Z(β)`. -/
def gibbs (g E : ι → ℝ) (β : ℝ) (i : ι) : ℝ :=
  g i * Real.exp (-β * E i) / Z g E β

/-- Expected energy / length `U(β) = ∑ i, p_β(i) * E i`. -/
def meanE (g E : ι → ℝ) (β : ℝ) : ℝ :=
  ∑ i, gibbs g E β i * E i

/-- Energy / length variance `Var_β(E) = ∑ i, p_β(i) * (E i - U(β))²`. -/
def varE (g E : ι → ℝ) (β : ℝ) : ℝ :=
  ∑ i, gibbs g E β i * (E i - meanE g E β) ^ 2

/-- Fisher information `I(β) = E_β[(∂_β log p_β)²] = ∑ i, p_β(i) * (U(β) - E i)²`. -/
def fisherInfo (g E : ι → ℝ) (β : ℝ) : ℝ :=
  ∑ i, gibbs g E β i * (meanE g E β - E i) ^ 2

/-- Thermodynamic entropy relative to base weight `g`: `S(β) = β * U(β) + log Z(β)`.
When `g ≡ 1`, this coincides identically with Shannon entropy `-∑ i, p_β(i) log p_β(i)`. -/
def thermoEntropy (g E : ι → ℝ) (β : ℝ) : ℝ :=
  β * meanE g E β + logZ g E β

/-- Heat capacity `C(β) = -β² U'(β) = β² Var_β(E)` (`k_B = 1`). -/
def heatCapacity (g E : ι → ℝ) (β : ℝ) : ℝ :=
  β ^ 2 * varE g E β

theorem Z_pos [Nonempty ι] {g : ι → ℝ} (hg : ∀ i, 0 < g i) (E : ι → ℝ) (β : ℝ) :
    0 < Z g E β := by
  unfold Z
  exact Finset.sum_pos (fun i _ => mul_pos (hg i) (Real.exp_pos _)) Finset.univ_nonempty

theorem gibbs_pos [Nonempty ι] {g : ι → ℝ} (hg : ∀ i, 0 < g i) (E : ι → ℝ) (β : ℝ) (i : ι) :
    0 < gibbs g E β i :=
  div_pos (mul_pos (hg i) (Real.exp_pos _)) (Z_pos hg E β)

theorem gibbs_nonneg [Nonempty ι] {g : ι → ℝ} (hg : ∀ i, 0 < g i) (E : ι → ℝ) (β : ℝ) (i : ι) :
    0 ≤ gibbs g E β i :=
  (gibbs_pos hg E β i).le

theorem sum_gibbs_eq_one [Nonempty ι] {g : ι → ℝ} (hg : ∀ i, 0 < g i) (E : ι → ℝ) (β : ℝ) :
    ∑ i, gibbs g E β i = 1 := by
  unfold gibbs
  rw [← Finset.sum_div]
  exact div_self (Z_pos hg E β).ne'

theorem fisherInfo_eq_varE (g E : ι → ℝ) (β : ℝ) :
    fisherInfo g E β = varE g E β := by
  unfold fisherInfo varE
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem varE_nonneg [Nonempty ι] {g : ι → ℝ} (hg : ∀ i, 0 < g i) (E : ι → ℝ) (β : ℝ) :
    0 ≤ varE g E β :=
  Finset.sum_nonneg fun i _ => mul_nonneg (gibbs_nonneg hg E β i) (sq_nonneg _)

/-- For unweighted microstates `g ≡ 1`, thermodynamic Legendre entropy equals Shannon entropy
`-∑ i, p_β(i) log p_β(i)`. -/
theorem shannonEntropy_eq_thermoEntropy [Nonempty ι] (E : ι → ℝ) (β : ℝ) :
    -∑ i, gibbs (fun _ => (1 : ℝ)) E β i * Real.log (gibbs (fun _ => (1 : ℝ)) E β i) =
      thermoEntropy (fun _ => (1 : ℝ)) E β := by
  have hg : ∀ i : ι, (0 : ℝ) < 1 := fun _ => zero_lt_one
  have hZ : 0 < Z (fun _ => (1 : ℝ)) E β := Z_pos hg E β
  have hterm : ∀ i : ι,
      gibbs (fun _ => (1 : ℝ)) E β i * Real.log (gibbs (fun _ => (1 : ℝ)) E β i) =
        gibbs (fun _ => (1 : ℝ)) E β i * (-β * E i - logZ (fun _ => (1 : ℝ)) E β) := by
    intro i
    congr 1
    unfold gibbs logZ
    rw [one_mul, Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
  simp_rw [hterm, mul_sub, Finset.sum_sub_distrib]
  have h1 : ∑ i, gibbs (fun _ => (1 : ℝ)) E β i * (-β * E i) =
      -β * meanE (fun _ => (1 : ℝ)) E β := by
    unfold meanE
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ i, gibbs (fun _ => (1 : ℝ)) E β i * logZ (fun _ => (1 : ℝ)) E β =
      logZ (fun _ => (1 : ℝ)) E β := by
    rw [← Finset.sum_mul, sum_gibbs_eq_one hg E β, one_mul]
  rw [h1, h2]
  unfold thermoEntropy
  ring

omit [Fintype ι] in
private theorem hasDerivAt_boltzmann_term (g E : ι → ℝ) (β : ℝ) (i : ι) :
    HasDerivAt (fun b => g i * Real.exp (-b * E i))
      (-(g i * Real.exp (-β * E i) * E i)) β := by
  have hlin : HasDerivAt (fun b => -b * E i) (-E i) β := by
    simpa using ((hasDerivAt_id β).neg).mul_const (E i)
  have hexp : HasDerivAt (fun b => Real.exp (-b * E i))
      (Real.exp (-β * E i) * (-E i)) β := hlin.exp
  exact (hexp.const_mul (g i)).congr_deriv (by ring)

theorem hasDerivAt_Z (g E : ι → ℝ) (β : ℝ) :
    HasDerivAt (Z g E) (-∑ i, g i * Real.exp (-β * E i) * E i) β := by
  unfold Z
  have h : HasDerivAt (fun b => ∑ i, g i * Real.exp (-b * E i))
      (∑ i, -(g i * Real.exp (-β * E i) * E i)) β :=
    HasDerivAt.fun_sum fun i _ => hasDerivAt_boltzmann_term g E β i
  exact h.congr_deriv (by rw [Finset.sum_neg_distrib])

theorem hasDerivAt_logZ [Nonempty ι] {g : ι → ℝ} (hg : ∀ i, 0 < g i) (E : ι → ℝ) (β : ℝ) :
    HasDerivAt (logZ g E) (-meanE g E β) β := by
  unfold logZ
  have hZ := (Z_pos hg E β).ne'
  refine ((hasDerivAt_Z g E β).log hZ).congr_deriv ?_
  unfold meanE gibbs
  rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

theorem hasDerivAt_gibbs [Nonempty ι] {g : ι → ℝ} (hg : ∀ i, 0 < g i) (E : ι → ℝ) (β : ℝ) (i : ι) :
    HasDerivAt (fun b => gibbs g E b i) (gibbs g E β i * (meanE g E β - E i)) β := by
  unfold gibbs
  have hZ := (Z_pos hg E β).ne'
  have hnum := hasDerivAt_boltzmann_term g E β i
  have hden := hasDerivAt_Z g E β
  have hmean : (∑ j, g j * Real.exp (-β * E j) * E j) / Z g E β = meanE g E β := by
    unfold meanE gibbs
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => by ring
  refine (hnum.div hden hZ).congr_deriv ?_
  rw [← hmean]
  field_simp [hZ]
  ring

/-- The score derivative `∂_β log p_β(i) = U(β) - E i`, linking `fisherInfo` directly to the
score function. -/
theorem hasDerivAt_score [Nonempty ι] {g : ι → ℝ} (hg : ∀ i, 0 < g i) (E : ι → ℝ) (β : ℝ) (i : ι) :
    HasDerivAt (fun b => Real.log (gibbs g E b i)) (meanE g E β - E i) β := by
  have hp := (gibbs_pos hg E β i).ne'
  refine ((hasDerivAt_gibbs hg E β i).log hp).congr_deriv ?_
  field_simp [hp]

/-- Derivative of expected energy: `U'(β) = -Var_β(E)`, hence `(log Z)''(β) = +Var_β(E)`. -/
theorem hasDerivAt_meanE [Nonempty ι] {g : ι → ℝ} (hg : ∀ i, 0 < g i) (E : ι → ℝ) (β : ℝ) :
    HasDerivAt (meanE g E) (-varE g E β) β := by
  unfold meanE
  have hsum : HasDerivAt (fun b => ∑ i, gibbs g E b i * E i)
      (∑ i, gibbs g E β i * (meanE g E β - E i) * E i) β :=
    HasDerivAt.fun_sum fun i _ => (hasDerivAt_gibbs hg E β i).mul_const (E i)
  refine hsum.congr_deriv ?_
  unfold varE
  have hzero : ∑ i, gibbs g E β i * (E i - meanE g E β) = 0 := by
    have : ∑ i, gibbs g E β i * (E i - meanE g E β) =
        ∑ i, gibbs g E β i * E i - (∑ i, gibbs g E β i) * meanE g E β := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [this, sum_gibbs_eq_one hg E β, one_mul]
    unfold meanE
    ring
  have hexp : ∑ i, gibbs g E β i * (E i - meanE g E β) ^ 2 =
      ∑ i, gibbs g E β i * (E i - meanE g E β) * E i -
        meanE g E β * ∑ i, gibbs g E β i * (E i - meanE g E β) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hexp, hzero, mul_zero, sub_zero, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Entropy rate along the inverse-temperature flow: `S'(β) = -β * Var_β(E)`. -/
theorem hasDerivAt_thermoEntropy [Nonempty ι] {g : ι → ℝ} (hg : ∀ i, 0 < g i) (E : ι → ℝ) (β : ℝ) :
    HasDerivAt (thermoEntropy g E) (-β * varE g E β) β := by
  unfold thermoEntropy
  have h1 : HasDerivAt (fun b => b * meanE g E b)
      (1 * meanE g E β + β * (-varE g E β)) β :=
    (hasDerivAt_id β).mul (hasDerivAt_meanE hg E β)
  have h2 := hasDerivAt_logZ hg E β
  exact (h1.add h2).congr_deriv (by ring)

/-- **The Canonical Quadruple Identity:**
`-S'(β)/β = C(β)/β² = I(β) = Var_β(E) = (log Z)''(β)` for every `β ≠ 0`. -/
theorem canonical_quadruple_identity [Nonempty ι] {g : ι → ℝ} (hg : ∀ i, 0 < g i)
    (E : ι → ℝ) {β : ℝ} (hβ : β ≠ 0) :
    -(deriv (thermoEntropy g E) β) / β = heatCapacity g E β / β ^ 2 ∧
    heatCapacity g E β / β ^ 2 = fisherInfo g E β ∧
    fisherInfo g E β = deriv (deriv (logZ g E)) β := by
  have hS : deriv (thermoEntropy g E) β = -β * varE g E β :=
    (hasDerivAt_thermoEntropy hg E β).deriv
  have hdlogZ : deriv (logZ g E) = fun b => -meanE g E b := by
    funext b
    exact (hasDerivAt_logZ hg E b).deriv
  have hddlogZ : deriv (deriv (logZ g E)) β = varE g E β := by
    rw [hdlogZ]
    have hneg : HasDerivAt (fun b => -meanE g E b) (varE g E β) β :=
      (hasDerivAt_meanE hg E β).neg.congr_deriv (by ring)
    exact hneg.deriv
  refine ⟨?_, ?_, ?_⟩
  · rw [hS]
    unfold heatCapacity
    field_simp [hβ]
  · rw [fisherInfo_eq_varE]
    unfold heatCapacity
    field_simp [hβ]
  · rw [fisherInfo_eq_varE, hddlogZ]

end CanonicalEnsemble

/-! ## Section 2. Prime-Cycle / Dynamical Zeta Cumulant Series -/

section DynamicalZeta

/-- Single primitive cycle contribution to `log ζ_dyn(β)`: `-log (1 - w * exp (-β * ℓ))`. -/
def cycleLogZeta (w ℓ β : ℝ) : ℝ :=
  -Real.log (1 - w * Real.exp (-β * ℓ))

theorem hasDerivAt_cycleLogZeta (w ℓ β : ℝ) (hr : w * Real.exp (-β * ℓ) < 1) :
    HasDerivAt (cycleLogZeta w ℓ) (-(ℓ * w * Real.exp (-β * ℓ) / (1 - w * Real.exp (-β * ℓ)))) β := by
  unfold cycleLogZeta
  have hden : 1 - w * Real.exp (-β * ℓ) ≠ 0 := sub_ne_zero.mpr hr.ne'
  have hlin : HasDerivAt (fun b => -b * ℓ) (-ℓ) β := by
    simpa using ((hasDerivAt_id β).neg).mul_const ℓ
  have hinner : HasDerivAt (fun b => 1 - w * Real.exp (-b * ℓ))
      (0 - w * (Real.exp (-β * ℓ) * (-ℓ))) β :=
    (hasDerivAt_const β (1 : ℝ)).sub (hlin.exp.const_mul w)
  refine ((hinner.log hden).neg).congr_deriv ?_
  field_simp [hden]
  ring

theorem hasDerivAt_cycleLogZeta_second (w ℓ β : ℝ) (hr : w * Real.exp (-β * ℓ) < 1) :
    HasDerivAt (fun b => -(ℓ * w * Real.exp (-b * ℓ) / (1 - w * Real.exp (-b * ℓ))))
      (ℓ ^ 2 * w * Real.exp (-β * ℓ) / (1 - w * Real.exp (-β * ℓ)) ^ 2) β := by
  have hden : 1 - w * Real.exp (-β * ℓ) ≠ 0 := sub_ne_zero.mpr hr.ne'
  have hlin : HasDerivAt (fun b => -b * ℓ) (-ℓ) β := by
    simpa using ((hasDerivAt_id β).neg).mul_const ℓ
  have hexp : HasDerivAt (fun b => Real.exp (-b * ℓ)) (Real.exp (-β * ℓ) * (-ℓ)) β := hlin.exp
  have hnum : HasDerivAt (fun b => ℓ * w * Real.exp (-b * ℓ))
      (ℓ * w * (Real.exp (-β * ℓ) * (-ℓ))) β := hexp.const_mul (ℓ * w)
  have hdenom : HasDerivAt (fun b => 1 - w * Real.exp (-b * ℓ))
      (0 - w * (Real.exp (-β * ℓ) * (-ℓ))) β :=
    (hasDerivAt_const β (1 : ℝ)).sub (hexp.const_mul w)
  refine ((hnum.div hdenom hden).neg).congr_deriv ?_
  field_simp [hden]
  ring

/-- **Exact prime-cycle Fisher series (restoring the mandatory repeat factor `m`):**
for `0 < w`, `ℓ > 0`, and `r = w e^(-βℓ) < 1`,
`∑_{m=1}^∞ m ℓ² (w e^(-βℓ))^m = ℓ² w e^(-βℓ) / (1 - w e^(-βℓ))² = (d²/dβ²)(-log(1 - w e^(-βℓ)))`.
Setting `w = 1, ℓ = log p` recovers the exact `p`-power term `∑_{m≥1} Λ(p^m) log(p^m) / p^(mβ)`. -/
theorem hasSum_primeCycle_secondDeriv {w ℓ β : ℝ} (hw : 0 < w)
    (hr : w * Real.exp (-β * ℓ) < 1) :
    HasSum (fun m : ℕ => ((m + 1 : ℕ) : ℝ) * ℓ ^ 2 * (w * Real.exp (-β * ℓ)) ^ (m + 1))
      (ℓ ^ 2 * w * Real.exp (-β * ℓ) / (1 - w * Real.exp (-β * ℓ)) ^ 2) := by
  set r := w * Real.exp (-β * ℓ) with hr_def
  have hr_pos : 0 < r := mul_pos hw (Real.exp_pos _)
  have hnorm : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg hr_pos.le]
    exact hr
  have hbase : HasSum (fun n : ℕ => (n : ℝ) * r ^ n) (r / (1 - r) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one hnorm
  have hshift : HasSum (fun m : ℕ => ((m + 1 : ℕ) : ℝ) * r ^ (m + 1)) (r / (1 - r) ^ 2) := by
    rw [← hasSum_nat_add_iff' 1] at hbase
    simpa using hbase
  have hmul := hshift.mul_left (ℓ ^ 2)
  have hfn : (fun m : ℕ => ((m + 1 : ℕ) : ℝ) * ℓ ^ 2 * r ^ (m + 1)) =
      (fun m : ℕ => ℓ ^ 2 * (((m + 1 : ℕ) : ℝ) * r ^ (m + 1))) := funext fun m => by ring
  have hval : ℓ ^ 2 * w * Real.exp (-β * ℓ) / (1 - r) ^ 2 = ℓ ^ 2 * (r / (1 - r) ^ 2) := by
    rw [hr_def]; ring
  rw [hfn, hval]
  exact hmul

/-- **Counterexample to omitting the repeat factor `m`:** for every `0 < r < 1` and `ℓ > 0`,
dropping `m` strictly underestimates `(d²/dβ²) log ζ_dyn(β)` because
`ℓ² r / (1 - r) < ℓ² r / (1 - r)²`. -/
theorem missing_m_strictly_underestimates {r ℓ : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hℓ : 0 < ℓ) :
    ℓ ^ 2 * r / (1 - r) < ℓ ^ 2 * r / (1 - r) ^ 2 := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hsq : (1 - r) ^ 2 < 1 - r := by nlinarith
  have hnum : 0 < ℓ ^ 2 * r := mul_pos (sq_pos_of_pos hℓ) hr0
  exact div_lt_div_of_pos_left hnum (sq_pos_of_pos h1r) hsq

/-- **Selberg transverse stability denominator:** summing transverse modes `j ≥ 0` on a hyperbolic
orbit of length `ℓ > 0` yields `e^(-ℓ/2) / (1 - e^(-ℓ)) = 1 / (2 sinh(ℓ/2))`. -/
theorem selberg_transverse_weight_eq {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Real.exp (-ℓ / 2) / (1 - Real.exp (-ℓ)) = 1 / (2 * Real.sinh (ℓ / 2)) := by
  rw [Real.sinh_eq]
  have hpos : 0 < Real.exp (ℓ / 2) - Real.exp (-(ℓ / 2)) := by
    have : Real.exp (-(ℓ / 2)) < Real.exp (ℓ / 2) := Real.exp_lt_exp.mpr (by linarith)
    linarith
  have hden : 1 - Real.exp (-ℓ) ≠ 0 := by
    have : Real.exp (-ℓ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have h1 : Real.exp (-ℓ) = Real.exp (-(ℓ / 2)) * Real.exp (-(ℓ / 2)) := by
    rw [← Real.exp_add]
    congr 1; ring
  have h2 : Real.exp (ℓ / 2) * Real.exp (-(ℓ / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h3 : Real.exp (-ℓ / 2) = Real.exp (-(ℓ / 2)) := by congr 1; ring
  rw [h3]
  have hmul : 2 * ((Real.exp (ℓ / 2) - Real.exp (-(ℓ / 2))) / 2) =
      Real.exp (ℓ / 2) - Real.exp (-(ℓ / 2)) := by ring
  rw [hmul]
  rw [div_eq_div_iff hden hpos.ne', one_mul]
  calc Real.exp (-(ℓ / 2)) * (Real.exp (ℓ / 2) - Real.exp (-(ℓ / 2)))
      = Real.exp (ℓ / 2) * Real.exp (-(ℓ / 2)) - Real.exp (-(ℓ / 2)) * Real.exp (-(ℓ / 2)) := by ring
    _ = 1 - Real.exp (-ℓ) := by rw [h2, ← h1]

/-- **Multi-cycle lower bound:** for any finite family of primitive cycles with positive weights
`w γ > 0` and contraction `w γ * exp (-β * ℓ γ) < 1`, every single active cycle `γ₀` strictly
lower-bounds the total dynamical-zeta Fisher information. -/
theorem multiCycle_fisher_lower_bound {Γ : Type*} [Fintype Γ]
    (w ℓ : Γ → ℝ) (β : ℝ) (hw : ∀ γ, 0 < w γ) (_hr : ∀ γ, w γ * Real.exp (-β * ℓ γ) < 1)
    (γ₀ : Γ) :
    ℓ γ₀ ^ 2 * w γ₀ * Real.exp (-β * ℓ γ₀) / (1 - w γ₀ * Real.exp (-β * ℓ γ₀)) ^ 2 ≤
      ∑ γ, ℓ γ ^ 2 * w γ * Real.exp (-β * ℓ γ) / (1 - w γ * Real.exp (-β * ℓ γ)) ^ 2 := by
  refine Finset.single_le_sum (f := fun γ =>
      ℓ γ ^ 2 * w γ * Real.exp (-β * ℓ γ) / (1 - w γ * Real.exp (-β * ℓ γ)) ^ 2)
    (fun γ _ => ?_) (Finset.mem_univ γ₀)
  have hnum : 0 ≤ ℓ γ ^ 2 * w γ * Real.exp (-β * ℓ γ) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (hw γ).le) (Real.exp_pos _).le
  exact div_nonneg hnum (sq_nonneg _)

end DynamicalZeta

/-! ## Section 3. Exact Upper and Lower Bounds Between Spatial and Temporal Gaps -/

section GapBounds

variable {ι : Type*} [Fintype ι]

/-- Pairwise identity: `Var_p(E) = (1/2) ∑_i ∑_j p_i p_j (E_i - E_j)²`. -/
theorem varE_eq_half_sum_sq [Nonempty ι] {g : ι → ℝ} (hg : ∀ i, 0 < g i) (E : ι → ℝ) (β : ℝ) :
    varE g E β = (1 / 2 : ℝ) * ∑ i, ∑ j, gibbs g E β i * gibbs g E β j * (E i - E j) ^ 2 := by
  set p := gibbs g E β
  set m := meanE g E β
  have hp1 : ∑ i, p i = 1 := sum_gibbs_eq_one hg E β
  have hm : ∑ i, p i * E i = m := rfl
  have h1 : ∑ i, ∑ j, p i * p j * (E i - E j) ^ 2 =
      ∑ i, ∑ j, (p i * p j * E i ^ 2 - 2 * (p i * E i) * (p j * E j) + p i * p j * E j ^ 2) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h1]
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have ha : ∑ i, ∑ j, p i * p j * E i ^ 2 = ∑ i, p i * E i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ∑ j, p i * p j * E i ^ 2 = (∑ j, p j) * (p i * E i ^ 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [this, hp1, one_mul]
  have hc : ∑ i, ∑ j, p i * p j * E j ^ 2 = ∑ j, p j * E j ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : ∑ i, p i * p j * E j ^ 2 = (∑ i, p i) * (p j * E j ^ 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [this, hp1, one_mul]
  have hb : ∑ i, ∑ j, 2 * (p i * E i) * (p j * E j) = 2 * m ^ 2 := by
    calc ∑ i, ∑ j, 2 * (p i * E i) * (p j * E j)
        = ∑ i, (2 * (p i * E i)) * ∑ j, p j * E j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
      _ = (∑ i, 2 * (p i * E i)) * m := by
          rw [hm, ← Finset.sum_mul]
      _ = 2 * (∑ i, p i * E i) * m := by
          rw [← Finset.mul_sum]
      _ = 2 * m ^ 2 := by rw [hm]; ring
  rw [ha, hb, hc]
  have hv : varE g E β = (∑ i, p i * E i ^ 2) - m ^ 2 := by
    unfold varE
    have : ∑ i, p i * (E i - m) ^ 2 =
        ∑ i, p i * E i ^ 2 - 2 * m * (∑ i, p i * E i) + m ^ 2 * (∑ i, p i) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [this, hm, hp1]
    ring
  rw [hv]
  ring

/-- **Two-state gap lower bound:** any pair of distinct populated states `a ≠ b` separated by
gap `E b - E a` forces Fisher curvature `I(β) ≥ p_a p_b (E b - E a)²`. -/
theorem two_state_gap_lower_bound [DecidableEq ι] [Nonempty ι] {g : ι → ℝ} (hg : ∀ i, 0 < g i)
    (E : ι → ℝ) (β : ℝ) {a b : ι} (hab : a ≠ b) :
    gibbs g E β a * gibbs g E β b * (E b - E a) ^ 2 ≤ fisherInfo g E β := by
  rw [fisherInfo_eq_varE, varE_eq_half_sum_sq hg E β]
  set f : ι × ι → ℝ := fun q => gibbs g E β q.1 * gibbs g E β q.2 * (E q.1 - E q.2) ^ 2
  have hf_nonneg : ∀ q ∈ (Finset.univ : Finset (ι × ι)), 0 ≤ f q := fun q _ =>
    mul_nonneg (mul_nonneg (gibbs_nonneg hg E β q.1) (gibbs_nonneg hg E β q.2)) (sq_nonneg _)
  have hpair_ne : (a, b) ≠ (b, a) := fun h => hab (Prod.mk.inj h).1
  have hsub : f (a, b) + f (b, a) ≤ ∑ q : ι × ι, f q := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {(a, b), (b, a)})
      (fun q hq _ => hf_nonneg q hq)
    simpa [Finset.sum_pair hpair_ne] using h
  have hprod : ∑ i : ι, ∑ j : ι, gibbs g E β i * gibbs g E β j * (E i - E j) ^ 2 =
      ∑ q : ι × ι, f q := (Fintype.sum_prod_type f).symm
  rw [hprod]
  have hsym : f (a, b) + f (b, a) = 2 * (gibbs g E β a * gibbs g E β b * (E b - E a) ^ 2) := by
    dsimp [f]
    ring
  linarith

/-- **Finite-horizon upper bound (Popoviciu):** if every accessible configuration lies within
temporal/energy window `[τ_min, τ_max]`, then `I(β) ≤ (τ_max - τ_min)² / 4`. -/
theorem popoviciu_gap_upper_bound [Nonempty ι] {g : ι → ℝ} (hg : ∀ i, 0 < g i)
    (E : ι → ℝ) (β τ_min τ_max : ℝ) (hlo : ∀ i, τ_min ≤ E i) (hhi : ∀ i, E i ≤ τ_max) :
    fisherInfo g E β ≤ (τ_max - τ_min) ^ 2 / 4 := by
  rw [fisherInfo_eq_varE]
  set c := (τ_min + τ_max) / 2 with hc
  have hvar : varE g E β ≤ ∑ i, gibbs g E β i * (E i - c) ^ 2 := by
    simpa [varE, meanE, Holonics.HNN.Ratio.Certificate.faceVariance] using
      Holonics.HNN.ComplementFisher.faceVariance_le_moment (gibbs g E β) E
        (sum_gibbs_eq_one hg E β) c
  have hbound : ∀ i, (E i - c) ^ 2 ≤ (τ_max - τ_min) ^ 2 / 4 := by
    intro i
    have h1 : -(τ_max - τ_min) / 2 ≤ E i - c := by rw [hc]; linarith [hlo i]
    have h2 : E i - c ≤ (τ_max - τ_min) / 2 := by rw [hc]; linarith [hhi i]
    nlinarith
  calc varE g E β ≤ ∑ i, gibbs g E β i * (E i - c) ^ 2 := hvar
    _ ≤ ∑ i, gibbs g E β i * ((τ_max - τ_min) ^ 2 / 4) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hbound i) (gibbs_nonneg hg E β i)
    _ = (τ_max - τ_min) ^ 2 / 4 := by
      rw [← Finset.sum_mul, sum_gibbs_eq_one hg E β, one_mul]

/-- **Thermal freeze upper bound (`ComplementFisher` join):** as dominant mode probability
`p_k → 1`, Fisher curvature collapses linearly in `2(1 - p_k)`. -/
theorem freeze_wall_upper_bound [Nonempty ι] [DecidableEq ι] {g : ι → ℝ} (hg : ∀ i, 0 < g i)
    (E : ι → ℝ) (β : ℝ) (k : ι) (hk : ∀ i, gibbs g E β i ≤ gibbs g E β k) :
    fisherInfo g E β ≤
      min (gibbs g E β k) (2 * (1 - gibbs g E β k)) *
        ∑ c, (E c - (∑ d, E d) / Fintype.card ι) ^ 2 := by
  rw [fisherInfo_eq_varE]
  simpa [varE, meanE, Holonics.HNN.Ratio.Certificate.faceVariance] using
    Holonics.HNN.ComplementFisher.faceVariance_le_fisher_weight (gibbs g E β) E
      (gibbs_nonneg hg E β) (sum_gibbs_eq_one hg E β) k hk

/-- **Two-state exact spectral-gap susceptibility:** for two states separated by gap `Δ`,
`I(β) = Δ² / (4 cosh²(βΔ/2)) ≤ Δ² / 4`, peaking at `βΔ = 0`. -/
theorem two_state_fisher_closed_form (E₀ E₁ β : ℝ) :
    fisherInfo (fun _ : Fin 2 => (1 : ℝ)) ![E₀, E₁] β =
      (E₁ - E₀) ^ 2 / (4 * Real.cosh (β * (E₁ - E₀) / 2) ^ 2) := by
  have hg : ∀ i : Fin 2, (0 : ℝ) < 1 := fun _ => zero_lt_one
  rw [fisherInfo_eq_varE, varE_eq_half_sum_sq hg]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    sub_self, zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero, zero_add]
  unfold gibbs Z
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
  set e0 := Real.exp (-β * E₀)
  set e1 := Real.exp (-β * E₁)
  have he0 : 0 < e0 := Real.exp_pos _
  have he1 : 0 < e1 := Real.exp_pos _
  have hsum : e0 + e1 ≠ 0 := (add_pos he0 he1).ne'
  have hcosh : 2 * Real.cosh (β * (E₁ - E₀) / 2) =
      Real.exp (β * (E₁ - E₀) / 2) + Real.exp (-(β * (E₁ - E₀) / 2)) := by
    rw [Real.cosh_eq]; ring
  have hcosh_sq : 4 * Real.cosh (β * (E₁ - E₀) / 2) ^ 2 = (e0 + e1) ^ 2 / (e0 * e1) := by
    have h1 : 4 * Real.cosh (β * (E₁ - E₀) / 2) ^ 2 =
        (2 * Real.cosh (β * (E₁ - E₀) / 2)) ^ 2 := by ring
    rw [h1, hcosh]
    have hrat1 : Real.exp (β * (E₁ - E₀) / 2) ^ 2 = e0 / e1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_sub]
      congr 1; ring
    have hrat2 : Real.exp (-(β * (E₁ - E₀) / 2)) ^ 2 = e1 / e0 := by
      rw [← Real.exp_nat_mul, ← Real.exp_sub]
      congr 1; ring
    have hcross : Real.exp (β * (E₁ - E₀) / 2) * Real.exp (-(β * (E₁ - E₀) / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc (Real.exp (β * (E₁ - E₀) / 2) + Real.exp (-(β * (E₁ - E₀) / 2))) ^ 2
        = Real.exp (β * (E₁ - E₀) / 2) ^ 2 +
            2 * (Real.exp (β * (E₁ - E₀) / 2) * Real.exp (-(β * (E₁ - E₀) / 2))) +
            Real.exp (-(β * (E₁ - E₀) / 2)) ^ 2 := by ring
      _ = e0 / e1 + 2 * 1 + e1 / e0 := by rw [hrat1, hrat2, hcross]
      _ = (e0 + e1) ^ 2 / (e0 * e1) := by field_simp [he0.ne', he1.ne']; ring
  rw [hcosh_sq]
  field_simp [hsum, he0.ne', he1.ne']
  ring

/-- **Discrete thermodynamic-length / entropy-drop lower bound (Cauchy–Schwarz):**
across any discrete protocol `(β_k, I_k, Δβ_k)` with `β_k > 0`, `I_k ≥ 0`, `Δβ_k ≥ 0`,
`(∑ √I_k Δβ_k)² ≤ (∑ β_k I_k Δβ_k)(∑ Δβ_k / β_k)`. -/
theorem discrete_thermodynamic_length_sq_le {κ : Type*} [Fintype κ]
    (β I dβ : κ → ℝ) (hβ : ∀ k, 0 < β k) (hI : ∀ k, 0 ≤ I k) (hd : ∀ k, 0 ≤ dβ k) :
    (∑ k, Real.sqrt (I k) * dβ k) ^ 2 ≤
      (∑ k, β k * I k * dβ k) * (∑ k, dβ k / β k) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
    (f := fun k => Real.sqrt (β k * I k * dβ k))
    (g := fun k => Real.sqrt (dβ k / β k))
  have hlhs : ∀ k, Real.sqrt (β k * I k * dβ k) * Real.sqrt (dβ k / β k) =
      Real.sqrt (I k) * dβ k := by
    intro k
    rw [← Real.sqrt_mul (mul_nonneg (mul_nonneg (hβ k).le (hI k)) (hd k))]
    have hsimp : β k * I k * dβ k * (dβ k / β k) = I k * (dβ k * dβ k) := by
      field_simp [(hβ k).ne']
    rw [hsimp, Real.sqrt_mul (hI k), Real.sqrt_mul_self (hd k)]
  have hr1 : ∀ k, Real.sqrt (β k * I k * dβ k) ^ 2 = β k * I k * dβ k := fun k =>
    Real.sq_sqrt (mul_nonneg (mul_nonneg (hβ k).le (hI k)) (hd k))
  have hr2 : ∀ k, Real.sqrt (dβ k / β k) ^ 2 = dβ k / β k := fun k =>
    Real.sq_sqrt (div_nonneg (hd k) (hβ k).le)
  simpa [hlhs, hr1, hr2] using hcs

/-- **Scale-invariant (constant heat capacity) attainment:** when `C_k = β_k² I_k = C₀ ≥ 0` is
constant across every scale step, the thermodynamic-length inequality is attained with equality. -/
theorem constant_heat_capacity_attains_bound {κ : Type*} [Fintype κ]
    (β I dβ : κ → ℝ) (C₀ : ℝ) (hC : 0 ≤ C₀)
    (hβ : ∀ k, 0 < β k) (hconst : ∀ k, β k ^ 2 * I k = C₀) :
    (∑ k, Real.sqrt (I k) * dβ k) ^ 2 =
      (∑ k, β k * I k * dβ k) * (∑ k, dβ k / β k) := by
  have hI : ∀ k, I k = C₀ / β k ^ 2 := by
    intro k
    have := hconst k
    field_simp [(hβ k).ne'] at this ⊢
    linarith
  have h1 : ∀ k, Real.sqrt (I k) * dβ k = Real.sqrt C₀ * (dβ k / β k) := by
    intro k
    rw [hI k, Real.sqrt_div hC, Real.sqrt_sq (hβ k).le]
    ring
  have h2 : ∀ k, β k * I k * dβ k = C₀ * (dβ k / β k) := by
    intro k
    rw [hI k]
    field_simp [(hβ k).ne']
  simp_rw [h1, h2, ← Finset.mul_sum]
  rw [mul_pow, Real.sq_sqrt hC]
  ring

/-- **Continuous Entropy-Drop vs. Fisher–Rao Length Lower Bound:**
for any finite canonical ensemble on `0 < β₁ ≤ β₂`,
`(∫_{β₁}^{β₂} √(I(β)) dβ)² ≤ (S(β₁) - S(β₂)) * log(β₂ / β₁)`. -/
theorem continuous_thermodynamic_length_sq_le [Nonempty ι] {g : ι → ℝ} (hg : ∀ i, 0 < g i)
    (E : ι → ℝ) {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (h12 : β₁ ≤ β₂) :
    (∫ β in β₁..β₂, Real.sqrt (fisherInfo g E β)) ^ 2 ≤
      (thermoEntropy g E β₁ - thermoEntropy g E β₂) * Real.log (β₂ / β₁) := by
  have hcont_Z : Continuous (Z g E) := by
    unfold Z
    exact continuous_finsetSum _ fun i _ =>
      continuous_const.mul (Real.continuous_exp.comp (continuous_neg.mul continuous_const))
  have hcont_gibbs : ∀ i, Continuous (fun b => gibbs g E b i) := fun i =>
    (continuous_const.mul (Real.continuous_exp.comp (continuous_neg.mul continuous_const))).div
      hcont_Z (fun b => (Z_pos hg E b).ne')
  have hcont_mean : Continuous (meanE g E) :=
    continuous_finsetSum _ fun i _ => (hcont_gibbs i).mul continuous_const
  have hcont_I : Continuous (fisherInfo g E) := by
    unfold fisherInfo
    exact continuous_finsetSum _ fun i _ =>
      (hcont_gibbs i).mul ((hcont_mean.sub continuous_const).pow 2)
  have hpos_on : ∀ β ∈ Set.uIcc β₁ β₂, 0 < β := by
    intro β hβ
    rw [Set.uIcc_of_le h12] at hβ
    linarith [hβ.1]
  have hI_nonneg : ∀ β, 0 ≤ fisherInfo g E β := fun β => by
    rw [fisherInfo_eq_varE]; exact varE_nonneg hg E β
  -- Compute ∫_{β₁}^{β₂} β I(β) dβ = S(β₁) - S(β₂) via FTC
  have hS_int : ∫ β in β₁..β₂, β * fisherInfo g E β =
      thermoEntropy g E β₁ - thermoEntropy g E β₂ := by
    have hderiv : ∀ β ∈ Set.uIcc β₁ β₂,
        HasDerivAt (fun b => -thermoEntropy g E b) (β * fisherInfo g E β) β := by
      intro β _
      exact (hasDerivAt_thermoEntropy hg E β).neg.congr_deriv (by rw [fisherInfo_eq_varE]; ring)
    have hint : IntervalIntegrable (fun β => β * fisherInfo g E β) MeasureTheory.volume β₁ β₂ :=
      (continuous_id.mul hcont_I).intervalIntegrable _ _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    linarith
  -- Compute ∫_{β₁}^{β₂} 1/β dβ = log(β₂ / β₁) via FTC
  have hlog_int : ∫ β in β₁..β₂, (1 : ℝ) / β = Real.log (β₂ / β₁) := by
    have hderiv : ∀ β ∈ Set.uIcc β₁ β₂, HasDerivAt Real.log (1 / β) β := by
      intro β hβ
      simpa [one_div] using Real.hasDerivAt_log (hpos_on β hβ).ne'
    have hcont_inv : ContinuousOn (fun β : ℝ => (1 : ℝ) / β) (Set.uIcc β₁ β₂) :=
      continuousOn_const.div continuousOn_id (fun β hβ => (hpos_on β hβ).ne')
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont_inv.intervalIntegrable)
    have hβ₂ : 0 < β₂ := lt_of_lt_of_le hβ₁ h12
    rw [hftc, Real.log_div hβ₂.ne' hβ₁.ne']
  -- Apply quadratic discriminant (Cauchy–Schwarz) on [β₁, β₂]
  set A := ∫ β in β₁..β₂, β * fisherInfo g E β
  set B := ∫ β in β₁..β₂, Real.sqrt (fisherInfo g E β)
  set C := ∫ β in β₁..β₂, (1 : ℝ) / β
  have hquad : ∀ t : ℝ, 0 ≤ A * t ^ 2 - 2 * B * t + C := by
    intro t
    have hcont_f : ContinuousOn (fun β => β * fisherInfo g E β) (Set.uIcc β₁ β₂) :=
      (continuous_id.mul hcont_I).continuousOn
    have hcont_m : ContinuousOn (fun β => Real.sqrt (fisherInfo g E β)) (Set.uIcc β₁ β₂) :=
      (Real.continuous_sqrt.comp hcont_I).continuousOn
    have hcont_g : ContinuousOn (fun β => (1 : ℝ) / β) (Set.uIcc β₁ β₂) :=
      continuousOn_const.div continuousOn_id (fun β hβ => (hpos_on β hβ).ne')
    have hnonneg : ∀ β ∈ Set.Icc β₁ β₂,
        0 ≤ t ^ 2 * (β * fisherInfo g E β) - 2 * t * Real.sqrt (fisherInfo g E β) + 1 / β := by
      intro β hβ
      have hβp : 0 < β := lt_of_lt_of_le hβ₁ hβ.1
      have hsq : (t * Real.sqrt (β * fisherInfo g E β) - 1 / Real.sqrt β) ^ 2 =
          t ^ 2 * (β * fisherInfo g E β) - 2 * t * Real.sqrt (fisherInfo g E β) + 1 / β := by
        have hs1 : Real.sqrt (β * fisherInfo g E β) ^ 2 = β * fisherInfo g E β :=
          Real.sq_sqrt (mul_nonneg hβp.le (hI_nonneg β))
        have hs2 : Real.sqrt β ^ 2 = β := Real.sq_sqrt hβp.le
        have hcross : Real.sqrt (β * fisherInfo g E β) * (1 / Real.sqrt β) =
            Real.sqrt (fisherInfo g E β) := by
          rw [Real.sqrt_mul hβp.le]
          field_simp [(Real.sqrt_pos.mpr hβp).ne']
        calc (t * Real.sqrt (β * fisherInfo g E β) - 1 / Real.sqrt β) ^ 2
            = t ^ 2 * Real.sqrt (β * fisherInfo g E β) ^ 2 -
                2 * t * (Real.sqrt (β * fisherInfo g E β) * (1 / Real.sqrt β)) +
                1 / Real.sqrt β ^ 2 := by ring
          _ = t ^ 2 * (β * fisherInfo g E β) - 2 * t * Real.sqrt (fisherInfo g E β) + 1 / β := by
            rw [hs1, hs2, hcross]
      rw [← hsq]
      exact sq_nonneg _
    have hint1 : IntervalIntegrable (fun β => t ^ 2 * (β * fisherInfo g E β)) MeasureTheory.volume β₁ β₂ :=
      (hcont_f.intervalIntegrable (μ := MeasureTheory.volume)).const_mul (t ^ 2)
    have hint2 : IntervalIntegrable (fun β => 2 * t * Real.sqrt (fisherInfo g E β)) MeasureTheory.volume β₁ β₂ :=
      (hcont_m.intervalIntegrable (μ := MeasureTheory.volume)).const_mul (2 * t)
    have hint3 : IntervalIntegrable (fun β => (1 : ℝ) / β) MeasureTheory.volume β₁ β₂ :=
      hcont_g.intervalIntegrable (μ := MeasureTheory.volume)
    have hcomb := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) h12 hnonneg
    have hlin : ∫ β in β₁..β₂, (t ^ 2 * (β * fisherInfo g E β) -
          2 * t * Real.sqrt (fisherInfo g E β) + 1 / β) = A * t ^ 2 - 2 * B * t + C := by
      rw [intervalIntegral.integral_add (hint1.sub hint2) hint3,
        intervalIntegral.integral_sub hint1 hint2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      ring
    linarith
  rw [← hS_int, ← hlog_int]
  by_cases hA : A = 0
  · have hB0 : B = 0 := by
      by_contra hBn
      have h := hquad ((C + 1) / (2 * B))
      rw [hA, zero_mul, zero_sub] at h
      have hcalc : -2 * B * ((C + 1) / (2 * B)) + C = -1 := by
        field_simp [hBn]; ring
      linarith
    rw [hA, hB0]; norm_num
  · have hA_nonneg : 0 ≤ A := intervalIntegral.integral_nonneg h12 fun β hβ =>
      mul_nonneg (lt_of_lt_of_le hβ₁ hβ.1).le (hI_nonneg β)
    have hA_pos : 0 < A := lt_of_le_of_ne hA_nonneg (Ne.symm hA)
    have h := hquad (B / A)
    have hsimp : A * (B / A) ^ 2 - 2 * B * (B / A) + C = (A * C - B ^ 2) / A := by
      field_simp [hA_pos.ne']; ring
    rw [hsimp, div_nonneg_iff] at h
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · linarith
    · linarith

end GapBounds

/-! ## Section 4. Constitutive Media `(ε, μ)`, Impedance Matching, Dilation & Cavity Mass Gap -/

section ConstitutiveMedia

/-- Propagation speed `c(ε, μ) = 1 / √(ε μ)`. -/
def lightSpeed (ε μ : ℝ) : ℝ := 1 / Real.sqrt (ε * μ)

/-- Characteristic wave impedance `Z(ε, μ) = √(μ / ε)`. -/
def waveImpedance (ε μ : ℝ) : ℝ := Real.sqrt (μ / ε)

theorem eps_eq_inv_cZ {ε μ : ℝ} (hε : 0 < ε) (hμ : 0 < μ) :
    ε = 1 / (lightSpeed ε μ * waveImpedance ε μ) := by
  unfold lightSpeed waveImpedance
  rw [Real.sqrt_mul hε.le, Real.sqrt_div hμ.le]
  have hse : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  have hsm : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
  field_simp [hse, hsm]
  exact (Real.sq_sqrt hε.le).symm

theorem mu_eq_Z_div_c {ε μ : ℝ} (hε : 0 < ε) (hμ : 0 < μ) :
    μ = waveImpedance ε μ / lightSpeed ε μ := by
  unfold lightSpeed waveImpedance
  rw [Real.sqrt_mul hε.le, Real.sqrt_div hμ.le]
  have hse : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  have hsm : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
  field_simp [hse, hsm]
  exact (Real.sq_sqrt hμ.le).symm

/-- **Dilation without reflection:** scaling both permittivity and permeability by `λ > 0`
preserves wave impedance `Z` (zero interface reflection / exact orchestration) while dilating the
propagation speed `c ↦ c / λ`. -/
theorem scale_medium_keeps_impedance_dilates_speed {ε μ lam : ℝ}
    (_hε : 0 < ε) (_hμ : 0 < μ) (hlam : 0 < lam) :
    waveImpedance (lam * ε) (lam * μ) = waveImpedance ε μ ∧
    lightSpeed (lam * ε) (lam * μ) = lightSpeed ε μ / lam := by
  constructor
  · unfold waveImpedance
    congr 1
    exact mul_div_mul_left μ ε hlam.ne'
  · unfold lightSpeed
    have hmul : lam * ε * (lam * μ) = lam ^ 2 * (ε * μ) := by ring
    rw [hmul, Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq hlam.le]
    ring

/-- Interface reflection amplitude `Γ = (Z₂ - Z₁) / (Z₂ + Z₁)`. -/
def reflectionCoeff (Z₁ Z₂ : ℝ) : ℝ := (Z₂ - Z₁) / (Z₂ + Z₁)

/-- Interface power transmission `T_pow = 4 Z₁ Z₂ / (Z₁ + Z₂)²`. -/
def powerTrans (Z₁ Z₂ : ℝ) : ℝ := 4 * Z₁ * Z₂ / (Z₁ + Z₂) ^ 2

theorem reflection_sq_add_powerTrans {Z₁ Z₂ : ℝ} (hsum : Z₁ + Z₂ ≠ 0) :
    reflectionCoeff Z₁ Z₂ ^ 2 + powerTrans Z₁ Z₂ = 1 := by
  unfold reflectionCoeff powerTrans
  have hsum' : Z₂ + Z₁ ≠ 0 := by rwa [add_comm]
  field_simp [hsum, hsum']
  ring

theorem powerTrans_le_one {Z₁ Z₂ : ℝ} (hsum : Z₁ + Z₂ ≠ 0) :
    powerTrans Z₁ Z₂ ≤ 1 := by
  have h := reflection_sq_add_powerTrans hsum
  nlinarith [sq_nonneg (reflectionCoeff Z₁ Z₂)]

/-- **Impedance matching = lossless orchestration:** full power crosses a Holarchy boundary iff
`Z₁ = Z₂`, even when propagation speeds `c₁ ≠ c₂` differ across scales. -/
theorem powerTrans_eq_one_iff {Z₁ Z₂ : ℝ} (hZ₁ : 0 < Z₁) (hZ₂ : 0 < Z₂) :
    powerTrans Z₁ Z₂ = 1 ↔ Z₁ = Z₂ := by
  have hsum : Z₁ + Z₂ ≠ 0 := (add_pos hZ₁ hZ₂).ne'
  have hsum' : Z₂ + Z₁ ≠ 0 := by rwa [add_comm]
  constructor
  · intro h
    have h0 := reflection_sq_add_powerTrans hsum
    have hsq : reflectionCoeff Z₁ Z₂ ^ 2 = 0 := by linarith
    have href : reflectionCoeff Z₁ Z₂ = 0 := sq_eq_zero_iff.mp hsq
    unfold reflectionCoeff at href
    rw [div_eq_zero_iff] at href
    rcases href with hsub | hbad
    · linarith
    · exact absurd hbad hsum'
  · intro h
    subst h
    unfold powerTrans
    field_simp [hsum]
    ring

/-- **Flux–density dilation law:** for an impedance-matched traveling wave (`E = Z H`),
Poynting flux `E * H` equals propagation speed `c` times spatial stored energy density
`u = (1/2)(ε E² + μ H²)`. Slowing `c` compresses the same flux into proportionally higher spatial
density `u = S_P / c`. -/
theorem poynting_eq_speed_mul_density {ε μ H : ℝ} (hε : 0 < ε) (hμ : 0 < μ) :
    let E := waveImpedance ε μ * H
    E * H = lightSpeed ε μ * ((1 / 2 : ℝ) * (ε * E ^ 2 + μ * H ^ 2)) := by
  dsimp only
  unfold lightSpeed waveImpedance
  have hZsq : Real.sqrt (μ / ε) ^ 2 = μ / ε := Real.sq_sqrt (div_nonneg hμ.le hε.le)
  have hE2 : (Real.sqrt (μ / ε) * H) ^ 2 = (μ / ε) * H ^ 2 := by
    rw [mul_pow, hZsq]
  rw [hE2]
  have hinside : ε * (μ / ε * H ^ 2) + μ * H ^ 2 = 2 * μ * H ^ 2 := by
    field_simp [hε.ne']; ring
  rw [hinside]
  rw [Real.sqrt_mul hε.le, Real.sqrt_div hμ.le]
  have hse : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  have hsm : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
  field_simp [hse, hsm]
  rw [Real.sq_sqrt hμ.le]
  ring

/-- **Spacetime volume and count invariance under Lorentz dilation:** with Doppler factor `k > 0`
and `γ = (k + k⁻¹)/2 ≥ 1`, spatial contraction `dx' = dx / γ`, time dilation `dt' = γ dτ`, and
compressed density `n' = γ n₀` keep both spacetime area `dx' * dt' = dx * dτ` and spatial count
`n' * dx' = n₀ * dx` invariant. -/
theorem lorentz_spacetime_area_and_number {k n₀ dx dτ : ℝ} (hk : 0 < k) :
    let γ := (k + k⁻¹) / 2
    1 ≤ γ ∧ (dx / γ) * (γ * dτ) = dx * dτ ∧ (γ * n₀) * (dx / γ) = n₀ * dx := by
  dsimp only
  have hγ : 1 ≤ (k + k⁻¹) / 2 := by
    have hsq : 0 ≤ (k - 1) ^ 2 := sq_nonneg _
    have hprod : k * k⁻¹ = 1 := mul_inv_cancel₀ hk.ne'
    have h2 : 2 ≤ k + k⁻¹ := by
      have : 0 ≤ (k - 1) ^ 2 / k := div_nonneg hsq hk.le
      have hsimp : (k - 1) ^ 2 / k = k + k⁻¹ - 2 := by field_simp [hk.ne']; ring
      linarith
    linarith
  have hγpos : 0 < (k + k⁻¹) / 2 := by linarith
  refine ⟨hγ, ?_, ?_⟩
  · field_simp [hγpos.ne']
  · field_simp [hγpos.ne']

/-- **Cavity / waveguide mass-gap dispersion (`ω² = ω₀² + c² k²`):** phase velocity `v_p = ω / k`
and group velocity `v_g = c² k / ω` obey `v_p * v_g = c²`, `v_g < c`, and
`(1 - v_g² / c²) * (ω / ω₀)² = 1` (relativistic dilation from a finite cavity cutoff `ω₀ > 0`). -/
theorem waveguide_vp_mul_vg_and_gamma {ω ω₀ c k : ℝ}
    (hω : 0 < ω) (hω₀ : 0 < ω₀) (hc : 0 < c) (hk : 0 < k)
    (hdisp : ω ^ 2 = ω₀ ^ 2 + c ^ 2 * k ^ 2) :
    (ω / k) * (c ^ 2 * k / ω) = c ^ 2 ∧
    c ^ 2 * k / ω < c ∧
    (1 - (c ^ 2 * k / ω) ^ 2 / c ^ 2) * (ω / ω₀) ^ 2 = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hω.ne', hk.ne']
  · have hlt : c ^ 2 * k ^ 2 < ω ^ 2 := by nlinarith [sq_pos_of_pos hω₀]
    have hck : c * k < ω := by nlinarith [mul_pos hc hk]
    rw [div_lt_iff₀ hω]
    nlinarith
  · field_simp [hω.ne', hω₀.ne', hc.ne']
    nlinarith

/-- **Electromagnetic induction as inertial mass:** along any current trajectory `I(t)` with
inductance `L`, stored magnetic energy `U_B = (1/2) L I²` changes at rate `L I I' = -V I` where
`V = -L I'` is Faraday's opposing back-EMF (`L ↔ m`, `I ↔ v`, `-V ↔ F`). -/
theorem hasDerivAt_inductiveEnergy (L : ℝ) (I : ℝ → ℝ) (I' t : ℝ) (hI : HasDerivAt I I' t) :
    HasDerivAt (fun s => (1 / 2 : ℝ) * L * I s ^ 2) (-((-L * I') * I t)) t := by
  have hsq : HasDerivAt (fun s => I s ^ 2) (2 * I t ^ (2 - 1) * I') t := hI.pow 2
  exact (hsq.const_mul ((1 / 2 : ℝ) * L)).congr_deriv (by ring)

end ConstitutiveMedia

/-! ## Section 5. Stokes-Silent Interior Binding, Expansion vs. Binding, and Sector Separation -/

section ForcesAndHorizons

/-- Incidence matrix `d₀` of a directed 3-cycle (3 edges, 3 vertices): edge `e` runs from vertex
`e` to vertex `e + 1 (mod 3)`. -/
def triIncidence : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-1, 1, 0;
      0, -1, 1;
      1, 0, -1]

/-- **Stokes-silent interior mass ("dark matter / dark information" witness):**
the uniform circulation `J = (1, 1, 1)` on the closed 3-cycle has **identically zero vertex charge
divergence** `d₀ᵀ J = 0` (invisible to every vertex charge sensor), yet carries **strictly positive
stored inductive energy** `(1/2) L ‖J‖² = (3/2) L > 0`. -/
theorem dark_interior_cycle_silent_yet_massive {L : ℝ} (hL : 0 < L) :
    let J : Fin 3 → ℝ := fun _ => 1
    triIncidenceᵀ *ᵥ J = 0 ∧
    0 < (1 / 2 : ℝ) * L * ∑ e : Fin 3, (J e) ^ 2 := by
  dsimp only
  constructor
  · ext v
    fin_cases v <;> simp [triIncidence, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · have hsum : ∑ _ : Fin 3, ((1 : ℝ) ^ 2) = 3 := by norm_num [Fin.sum_univ_three]
    rw [hsum]
    linarith

/-- **Friedmann expansion vs. gravitational binding threshold:**
accelerated expansion (`Λ / 3 - κ (ρ + 3 p) / 6 > 0`) occurs iff vacuum expansion `Λ` exceeds
attractive stress-energy binding `(κ / 2)(ρ + 3 p)`. -/
theorem friedmann_expansion_vs_binding (Λ κ ρ p : ℝ) :
    0 < Λ / 3 - κ * (ρ + 3 * p) / 6 ↔ κ * (ρ + 3 * p) / 2 < Λ := by
  constructor <;> intro h <;> linarith

/-- **Algebraic separation of force/interaction sectors:**
1. Non-Abelian curvature (`A B - B A ≠ 0`) exists already on `2 × 2` matrices (`CurvatureAndGap`),
2. Chiral orientation-breaking 3-cycles (`T_{012} = +3, T_{021} = -3`) exist even where every
   symmetric swap vanishes (`B_{ij} = 0`, `ExchangeWitness`). -/
theorem force_sector_algebraic_separation :
    (∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B - B * A ≠ 0) ∧
    ((∀ i j, Holonics.ExchangeWitness.two Holonics.ExchangeWitness.turn i j = 0) ∧
      Holonics.ExchangeWitness.three Holonics.ExchangeWitness.turn 0 1 2 = 3 ∧
      Holonics.ExchangeWitness.three Holonics.ExchangeWitness.turn 0 2 1 = -3) :=
  ⟨Holonics.Gauge.CurvatureAndGap.theNonabelianTermIsNonzero,
   Holonics.ExchangeWitness.blind_swaps⟩

end ForcesAndHorizons

#print axioms canonical_quadruple_identity
#print axioms hasSum_primeCycle_secondDeriv
#print axioms missing_m_strictly_underestimates
#print axioms selberg_transverse_weight_eq
#print axioms two_state_gap_lower_bound
#print axioms popoviciu_gap_upper_bound
#print axioms freeze_wall_upper_bound
#print axioms two_state_fisher_closed_form
#print axioms discrete_thermodynamic_length_sq_le
#print axioms constant_heat_capacity_attains_bound
#print axioms continuous_thermodynamic_length_sq_le
#print axioms scale_medium_keeps_impedance_dilates_speed
#print axioms powerTrans_eq_one_iff
#print axioms poynting_eq_speed_mul_density
#print axioms lorentz_spacetime_area_and_number
#print axioms waveguide_vp_mul_vg_and_gamma
#print axioms hasDerivAt_inductiveEnergy
#print axioms dark_interior_cycle_silent_yet_massive
#print axioms friedmann_expansion_vs_binding
#print axioms force_sector_algebraic_separation

end HolonicsResearch.Aeon.Production.ZetaConstitutiveBounds
