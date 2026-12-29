import Mathlib.Tactic
import Holonics.Physics.MaxwellEnergyCone
import Holonics.Holon.Element
import HolonicsResearch.Aeon.Production.ZetaConstitutiveBounds
import HolonicsResearch.Physics.Spacetime.HorizonCrossings
import HolonicsResearch.Holon.DtNTubeTower

/-!
# Constitutive Media, Null Cones, LC Rod Impedance, and the Three-Face Horizon Law

Unifies four previously siloed physics/geometry modules into one scale-covariant constitutive
medium `Medium` (`(ε, μ) ↔ (c, Z)`):

1. **Exact 3D Null-Cone Characterization (`physical_energy_cone_null_iff`):**
   Bridges `ZetaConstitutiveBounds.(lightSpeed, waveImpedance)` directly to
   `MaxwellEnergyCone.energy_cone_identity` via normalized fields `X = √ε • E`, `Y = √μ • H`.
   Proves `c² u(E, H)² ≥ ‖E × H‖²`, with **null-boundary equality (`c² u² = ‖E × H‖²`) iff**
   `E ⊥ H` AND `‖E‖ = Z ‖H‖` (transverse + impedance-matched traveling wave = null boundary!).
2. **Dilation Without Reflection (`dilate_preserves_impedance_and_null_cone`):**
   Scaling `(ε, μ) ↦ (λ ε, λ μ)` keeps wave impedance `Z` invariant (`powerTrans = 1`, zero
   reflection across scale transitions), dilates `c ↦ c / λ`, and preserves the exact null-cone
   boundary while compressing spatial energy density `u ↦ λ u` at fixed Poynting flux `E × H`.
3. **LC Rod / Tube Impedance Scale-Invariance (`lc_rod_constitutive_match`):**
   A uniform LC transmission rod of cell grain `Δx > 0` (`C = ε Δx`, `L = μ Δx`) has
   characteristic impedance `√(L / C) = Z` independent of grain `Δx` and cell wave speed
   `Δx / √(L C) = c`.
4. **Three-Face Cosmological Horizon Law (`lambda_three_faces_unified`):**
   Joins `HorizonCrossings.lambda_is_three_pi_over_the_horizon_count` (`Λ ℓ_P² = 3π/S`),
   `Λ = 3 Ω_Λ H₀² / c²`, and `ZetaConstitutiveBounds.friedmann_expansion_vs_binding`, linking
   cosmological expansion directly to horizon count `S`, Planck grain `ℓ_P`, and `(ε, μ)`.
5. **Passive Port-Holon Dissipation (`passive_port_holon_dissipates`):**
   Joins `HolonCore.PortHolon.power_balance` under zero external/active drive to prove exact
   energy dissipation `-(f_R · R f_R) ≤ 0`.

No `sorry`, no custom axioms, no `native_decide`.
-/

set_option autoImplicit false
noncomputable section

namespace Holonics.Physics.ConstitutiveMedium

open scoped BigOperators
open Real Matrix
open Holonics.Physics.MaxwellEnergyCone
open HolonicsResearch.Aeon.Production.ZetaConstitutiveBounds
open Holonics.Physics.Spacetime.HorizonCrossings

/-- A local constitutive medium carrying spatial storage permittivity `ε > 0` and temporal
inertial permeability `μ > 0`. -/
structure Medium where
  ε : ℝ
  μ : ℝ
  ε_pos : 0 < ε
  μ_pos : 0 < μ

namespace Medium

def c (m : Medium) : ℝ := lightSpeed m.ε m.μ

def Z (m : Medium) : ℝ := waveImpedance m.ε m.μ

theorem c_pos (m : Medium) : 0 < m.c := by
  unfold c lightSpeed
  exact div_pos one_pos (Real.sqrt_pos.mpr (mul_pos m.ε_pos m.μ_pos))

theorem Z_pos (m : Medium) : 0 < m.Z := by
  unfold Z waveImpedance
  exact Real.sqrt_pos.mpr (div_pos m.μ_pos m.ε_pos)

theorem c_sq (m : Medium) : m.c ^ 2 = 1 / (m.ε * m.μ) := by
  unfold c lightSpeed
  rw [div_pow, one_pow, Real.sq_sqrt (mul_pos m.ε_pos m.μ_pos).le]

theorem Z_sq (m : Medium) : m.Z ^ 2 = m.μ / m.ε := by
  unfold Z waveImpedance
  exact Real.sq_sqrt (div_nonneg m.μ_pos.le m.ε_pos.le)

theorem recover_eps_mu (m : Medium) :
    m.ε = 1 / (m.c * m.Z) ∧ m.μ = m.Z / m.c :=
  ⟨eps_eq_inv_cZ m.ε_pos m.μ_pos, mu_eq_Z_div_c m.ε_pos m.μ_pos⟩

/-- Uniform scale dilation `(ε, μ) ↦ (λ ε, λ μ)` of a constitutive medium. -/
def dilate (m : Medium) (lam : ℝ) (hlam : 0 < lam) : Medium where
  ε := lam * m.ε
  μ := lam * m.μ
  ε_pos := mul_pos hlam m.ε_pos
  μ_pos := mul_pos hlam m.μ_pos

/-! ## Section 1. Exact 3D Maxwell Energy Cone & Null-Boundary Characterization -/

/-- Physical electromagnetic energy density `u(E, H) = (ε ‖E‖² + μ ‖H‖²) / 2`. -/
def physEnergy (m : Medium) (E H : Field) : ℝ :=
  (m.ε * (∑ i, E i ^ 2) + m.μ * (∑ i, H i ^ 2)) / 2

/-- Normalized fields `X = √ε • E`, `Y = √μ • H` embedding into `MaxwellEnergyCone`. -/
def normE (m : Medium) (E : Field) : Field := Real.sqrt m.ε • E
def normH (m : Medium) (H : Field) : Field := Real.sqrt m.μ • H

lemma energyDensity_norm_eq (m : Medium) (E H : Field) :
    energyDensity (m.normE E) (m.normH H) = m.physEnergy E H := by
  unfold energyDensity physEnergy normE normH
  have hE : ∑ i, (Real.sqrt m.ε * E i) ^ 2 = m.ε * ∑ i, E i ^ 2 := by
    simp only [mul_pow, Real.sq_sqrt m.ε_pos.le, ← Finset.mul_sum]
  have hH : ∑ i, (Real.sqrt m.μ * H i) ^ 2 = m.μ * ∑ i, H i ^ 2 := by
    simp only [mul_pow, Real.sq_sqrt m.μ_pos.le, ← Finset.mul_sum]
  simp only [Pi.smul_apply, smul_eq_mul, hE, hH]

lemma flux_norm_eq_poynting (m : Medium) (E H : Field) :
    flux m.c (m.normE E) (m.normH H) = cross E H := by
  have hmul : m.c * (Real.sqrt m.ε * Real.sqrt m.μ) = 1 := by
    unfold c lightSpeed
    rw [← Real.sqrt_mul m.ε_pos.le]
    exact one_div_mul_cancel (Real.sqrt_pos.mpr (mul_pos m.ε_pos m.μ_pos)).ne'
  funext i
  fin_cases i <;> simp only [flux, cross, normE, normH, Pi.smul_apply, smul_eq_mul]
  · change m.c * (Real.sqrt m.ε * E 1 * (Real.sqrt m.μ * H 2) -
        Real.sqrt m.ε * E 2 * (Real.sqrt m.μ * H 1)) = E 1 * H 2 - E 2 * H 1
    calc m.c * (Real.sqrt m.ε * E 1 * (Real.sqrt m.μ * H 2) -
            Real.sqrt m.ε * E 2 * (Real.sqrt m.μ * H 1))
        = (m.c * (Real.sqrt m.ε * Real.sqrt m.μ)) * (E 1 * H 2 - E 2 * H 1) := by ring
      _ = E 1 * H 2 - E 2 * H 1 := by rw [hmul, one_mul]
  · change m.c * (Real.sqrt m.ε * E 2 * (Real.sqrt m.μ * H 0) -
        Real.sqrt m.ε * E 0 * (Real.sqrt m.μ * H 2)) = E 2 * H 0 - E 0 * H 2
    calc m.c * (Real.sqrt m.ε * E 2 * (Real.sqrt m.μ * H 0) -
            Real.sqrt m.ε * E 0 * (Real.sqrt m.μ * H 2))
        = (m.c * (Real.sqrt m.ε * Real.sqrt m.μ)) * (E 2 * H 0 - E 0 * H 2) := by ring
      _ = E 2 * H 0 - E 0 * H 2 := by rw [hmul, one_mul]
  · change m.c * (Real.sqrt m.ε * E 0 * (Real.sqrt m.μ * H 1) -
        Real.sqrt m.ε * E 1 * (Real.sqrt m.μ * H 0)) = E 0 * H 1 - E 1 * H 0
    calc m.c * (Real.sqrt m.ε * E 0 * (Real.sqrt m.μ * H 1) -
            Real.sqrt m.ε * E 1 * (Real.sqrt m.μ * H 0))
        = (m.c * (Real.sqrt m.ε * Real.sqrt m.μ)) * (E 0 * H 1 - E 1 * H 0) := by ring
      _ = E 0 * H 1 - E 1 * H 0 := by rw [hmul, one_mul]

/-- **Exact 3D Null-Cone Law (`physical_energy_cone_null_iff`):**
For every constitutive medium `(ε, μ)` and 3D fields `(E, H)`:
1. `c² u(E, H)² ≥ ‖E × H‖²` (Poynting flux never exceeds `c · u`), and
2. **Equality (null boundary of the causal cone) holds iff** `E` and `H` are orthogonal
   (`∑ E_i H_i = 0`) AND impedance-matched (`∑ E_i² = Z² ∑ H_i²`). -/
theorem physical_energy_cone_null_iff (m : Medium) (E H : Field) :
    0 ≤ m.c ^ 2 * (m.physEnergy E H) ^ 2 - ∑ i, (cross E H i) ^ 2 ∧
    (m.c ^ 2 * (m.physEnergy E H) ^ 2 - ∑ i, (cross E H i) ^ 2 = 0 ↔
      (∑ i, E i * H i) = 0 ∧ (∑ i, E i ^ 2) = m.Z ^ 2 * (∑ i, H i ^ 2)) := by
  have hid := energy_cone_identity m.c (m.normE E) (m.normH H)
  rw [energyDensity_norm_eq, flux_norm_eq_poynting] at hid
  have hE : ∑ i, (m.normE E i) ^ 2 = m.ε * ∑ i, E i ^ 2 := by
    unfold normE; simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Real.sq_sqrt m.ε_pos.le, ← Finset.mul_sum]
  have hH : ∑ i, (m.normH H i) ^ 2 = m.μ * ∑ i, H i ^ 2 := by
    unfold normH; simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Real.sq_sqrt m.μ_pos.le, ← Finset.mul_sum]
  have hEH : ∑ i, m.normE E i * m.normH H i =
      (Real.sqrt m.ε * Real.sqrt m.μ) * ∑ i, E i * H i := by
    unfold normE normH
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  rw [hE, hH, hEH] at hid
  refine ⟨?_, ?_⟩
  · rw [hid]; positivity
  · rw [hid]
    have hc2 : 0 < m.c ^ 2 := sq_pos_of_pos m.c_pos
    have hsm : 0 < Real.sqrt m.ε * Real.sqrt m.μ :=
      mul_pos (Real.sqrt_pos.mpr m.ε_pos) (Real.sqrt_pos.mpr m.μ_pos)
    constructor
    · intro h0
      have hsum0 : (m.ε * ∑ i, E i ^ 2 - m.μ * ∑ i, H i ^ 2) ^ 2 / 4 +
          (Real.sqrt m.ε * Real.sqrt m.μ * ∑ i, E i * H i) ^ 2 = 0 := by
        nlinarith
      have h1 : (m.ε * ∑ i, E i ^ 2 - m.μ * ∑ i, H i ^ 2) ^ 2 / 4 = 0 := by
        nlinarith [sq_nonneg (m.ε * ∑ i, E i ^ 2 - m.μ * ∑ i, H i ^ 2),
          sq_nonneg (Real.sqrt m.ε * Real.sqrt m.μ * ∑ i, E i * H i)]
      have h2 : (Real.sqrt m.ε * Real.sqrt m.μ * ∑ i, E i * H i) ^ 2 = 0 := by
        nlinarith [sq_nonneg (m.ε * ∑ i, E i ^ 2 - m.μ * ∑ i, H i ^ 2),
          sq_nonneg (Real.sqrt m.ε * Real.sqrt m.μ * ∑ i, E i * H i)]
      have hdot0 : ∑ i, E i * H i = 0 := by
        have hprod := sq_eq_zero_iff.mp h2
        exact (mul_eq_zero.mp hprod).resolve_left hsm.ne'
      have hbal : m.ε * ∑ i, E i ^ 2 = m.μ * ∑ i, H i ^ 2 := by
        have hsq : (m.ε * ∑ i, E i ^ 2 - m.μ * ∑ i, H i ^ 2) ^ 2 = 0 := by linarith
        linarith [sq_eq_zero_iff.mp hsq]
      refine ⟨hdot0, ?_⟩
      rw [m.Z_sq, div_mul_eq_mul_div, eq_div_iff m.ε_pos.ne']
      linarith
    · rintro ⟨hdot0, hmatch⟩
      have hbal : m.ε * ∑ i, E i ^ 2 = m.μ * ∑ i, H i ^ 2 := by
        rw [hmatch, m.Z_sq]
        field_simp [m.ε_pos.ne']
      rw [hdot0, hbal]
      ring

/-- **Dilation Preserves Impedance, Zero Reflection, and Null Cones:**
Uniformly dilating `(ε, μ) ↦ (λ ε, λ μ)` keeps `Z` invariant (`powerTrans = 1`), dilates
`c ↦ c / λ`, scales spatial energy density `u ↦ λ u` at identical Poynting flux `E × H`, and
leaves the null-cone condition completely invariant! -/
theorem dilate_preserves_impedance_and_null_cone (m : Medium) {lam : ℝ}
    (hlam : 0 < lam) (E H : Field) :
    (m.dilate lam hlam).Z = m.Z ∧
    (m.dilate lam hlam).c = m.c / lam ∧
    powerTrans m.Z (m.dilate lam hlam).Z = 1 ∧
    (m.dilate lam hlam).physEnergy E H = lam * m.physEnergy E H ∧
    (m.dilate lam hlam).c ^ 2 * ((m.dilate lam hlam).physEnergy E H) ^ 2 =
      m.c ^ 2 * (m.physEnergy E H) ^ 2 := by
  have hs := scale_medium_keeps_impedance_dilates_speed m.ε_pos m.μ_pos hlam
  have hZ : (m.dilate lam hlam).Z = m.Z := hs.1
  have hc : (m.dilate lam hlam).c = m.c / lam := hs.2
  have hT : powerTrans m.Z (m.dilate lam hlam).Z = 1 :=
    (powerTrans_eq_one_iff m.Z_pos (m.dilate lam hlam).Z_pos).mpr hZ.symm
  have hu : (m.dilate lam hlam).physEnergy E H = lam * m.physEnergy E H := by
    unfold physEnergy dilate; ring
  refine ⟨hZ, hc, hT, hu, ?_⟩
  rw [hc, hu]
  field_simp [hlam.ne']

/-! ## Section 2. LC Rod / Tube Impedance Invariance & Series Composition -/

/-- **LC Rod Grain-Invariance (`lc_rod_constitutive_match`):**
A transmission rod of cell grain `Δx > 0` with per-cell capacitance `C = ε Δx` and inductance
`L = μ Δx` has characteristic impedance `√(L / C) = Z` independent of grain `Δx` and cell
propagation speed `Δx / √(L C) = c`. -/
theorem lc_rod_constitutive_match (m : Medium) {dx : ℝ} (hdx : 0 < dx) :
    let C := m.ε * dx
    let L := m.μ * dx
    Real.sqrt (L / C) = m.Z ∧ dx / Real.sqrt (L * C) = m.c := by
  dsimp only
  constructor
  · unfold Z waveImpedance
    congr 1
    exact mul_div_mul_right m.μ m.ε hdx.ne'
  · unfold c lightSpeed
    have hmul : m.μ * dx * (m.ε * dx) = dx ^ 2 * (m.ε * m.μ) := by ring
    rw [hmul, Real.sqrt_mul (sq_nonneg dx), Real.sqrt_sq hdx.le]
    field_simp [hdx.ne', (Real.sqrt_pos.mpr (mul_pos m.ε_pos m.μ_pos)).ne']

/-! ## Section 3. Three-Face Cosmological Horizon Law & Passive Port-Holon Dissipation -/

/-- **Three-Face Cosmological Constant Unification (`lambda_three_faces_unified`):**
Joining `HorizonCrossings.lambda_is_three_pi_over_the_horizon_count`, `Λ = 3 Ω_Λ H₀² / c²`,
`c = 1/√(εμ)`, and `friedmann_expansion_vs_binding` yields the exact identity linking horizon
count `S`, Planck grain `ℓ_P`, constitutive `(ε, μ)`, and expansion vs. binding. -/
theorem lambda_three_faces_unified (m : Medium) {Λ ℓ lP S ΩΛ H₀ κ ρ p : ℝ}
    (hΛ : 0 < Λ) (hl : ℓ ^ 2 = 3 / Λ) (hlP : 0 < lP)
    (hS : S = Real.pi * ℓ ^ 2 / lP ^ 2)
    (hcosmo : Λ = 3 * ΩΛ * H₀ ^ 2 / m.c ^ 2) :
    3 * Real.pi / (S * lP ^ 2) = 3 * ΩΛ * H₀ ^ 2 * (m.ε * m.μ) ∧
    (0 < Λ / 3 - κ * (ρ + 3 * p) / 6 ↔ κ * (ρ + 3 * p) / 2 < 3 * Real.pi / (S * lP ^ 2)) := by
  have hhor := lambda_is_three_pi_over_the_horizon_count Λ ℓ lP S hΛ hl hlP hS
  have hSpos : 0 < S := by
    rw [hS, hl]
    exact div_pos (mul_pos pi_pos (div_pos (by norm_num) hΛ)) (sq_pos_of_pos hlP)
  have hΛ_eq : Λ = 3 * Real.pi / (S * lP ^ 2) := by
    rw [eq_div_iff (mul_pos hSpos (sq_pos_of_pos hlP)).ne']
    have h2 : Λ * lP ^ 2 * S = 3 * Real.pi := (eq_div_iff hSpos.ne').mp hhor
    linarith
  have hΛ_const : Λ = 3 * ΩΛ * H₀ ^ 2 * (m.ε * m.μ) := by
    rw [hcosmo, m.c_sq]
    field_simp [m.ε_pos.ne', m.μ_pos.ne']
  refine ⟨hΛ_eq.symm.trans hΛ_const, ?_⟩
  rw [friedmann_expansion_vs_binding, hΛ_eq]

/-- **Passive Port-Holon Dissipation (`passive_port_holon_dissipates`):**
Any admitted motion of a `PortHolon` with passive resistance `R ⪰ 0` and zero external/active
power (`eP = 0, eA = 0`) dissipates stored energy at the exact nonnegative rate `⟨f_R, R f_R⟩`. -/
theorem passive_port_holon_dissipates {σ ρ extP actP : Type*} [Fintype σ] [Fintype ρ]
    [Fintype extP] [Fintype actP] (H : Holonics.HolonCore.PortHolon ℝ σ ρ extP actP)
    (hR : ∀ f : ρ → ℝ, 0 ≤ f ⬝ᵥ (H.R *ᵥ f))
    {Q : Matrix σ σ ℝ} {x v : σ → ℝ} {fR : ρ → ℝ} {fP : extP → ℝ} {fA : actP → ℝ}
    (hadm : H.Admits Q x v fR fP 0 fA 0) :
    (Q *ᵥ x) ⬝ᵥ v = -(fR ⬝ᵥ (H.R *ᵥ fR)) ∧ (Q *ᵥ x) ⬝ᵥ v ≤ 0 := by
  have hbal := H.power_balance hadm
  simp only [zero_dotProduct, add_zero] at hbal
  exact ⟨hbal, by linarith [hR fR]⟩

end Medium

end Holonics.Physics.ConstitutiveMedium
