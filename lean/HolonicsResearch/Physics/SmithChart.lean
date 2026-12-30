import Mathlib.Tactic
import HolonicsResearch.Physics.ConstitutiveMedium
import HolonicsResearch.Aeon.Production.PortHamiltonian
import Holonics.Holon.Cayley
import Holonics.Computation.HolonicWorldReturnDeposit
import Holonics.HNN.TriadGauge

/-!
# Smith Chart, Scattering Passivity, and Exact Gaussian Certification

Unifies the complex Cayley/Smith transform `Γ = (z - 1) / (z + 1)` across the constitutive medium,
junction return, port-Hamiltonian Onsager dissipation, Gaussian integer contact, implicit-midpoint
Cayley step, and Dirichlet-to-Neumann scattering owners:

1. **Bijection & Matching (`smith`, `invSmith`, `smith_invSmith`, `invSmith_smith`,
   `smith_eq_zero_iff`)**: `z ↦ (z - 1) / (z + 1)` and `Γ ↦ (1 + Γ) / (1 - Γ)` are mutual inverses
   away from `z = -1` and `Γ = 1`, vanishing iff `z = 1`.
2. **Passivity Disk (`one_sub_normSq_smith`, `normSq_smith_lt_one_iff`, `normSq_smith_le_one_iff`,
   `normSq_smith_eq_one_iff`)**: `1 - |smith z|² = 4 Re(z) / |z + 1|²`, sending the open, closed,
   and boundary right half-plane to `|Γ| < 1`, `|Γ| ≤ 1`, and `|Γ| = 1`.
3. **Real-Axis Constitutive & Junction Bridges (`smith_real_eq_reflectionCoeff`,
   `one_sub_normSq_eq_powerTrans`, `smith_junctionReturn`)**: identifies real `smith (Z₂ / Z₁)` with
   `ZetaConstitutiveBounds.reflectionCoeff` / `powerTrans` and
   `HolonicWorldReturnDeposit.JunctionReturn`.
4. **Orthogonal Circles (`smith_orthogonal_circles`)**: constant-resistance circles
   `(u - r/(r+1))² + v² = (1/(r+1))²` and constant-reactance circles `(u - 1)² + (v - 1/x)² = (1/x)²`
   intersect orthogonally (`|C_r - C_x|² = R_r² + R_x²` and `(p - C_r) · (p - C_x) = 0`).
5. **Constitutive Dilation (`dilation_fixes_smith_scales_phase`)**: scaling `(ε, μ) ↦ (λ ε, λ μ)`
   fixes `Z`, `smith (Z / Z₀)`, and `|Γ|` while scaling phase propagation `β = ω / c ↦ λ β`.
6. **Reactive Mismatch Counterexample (`reactive_reflection_counterexample`)**: `z = 1 + i` has
   `Re(z) = 1` yet `smith z = (1 + 2i) / 5 ≠ 0` and `1 - |smith z|² = 4/5 < 1`.
7. **Edge Onsager Dissipation (`edge_onsager_eq_smith`)**: bridges `PortHamiltonian.onsager_le` to
   `Γ = (a - b) / (a + b) = Re(smith (a / b))`.
8. **Exact Gaussian Integer Kernel (`gaussian_smith_exact`, `pythagorean_phasor_norm_exact`,
   `gaussian_smith_num_eq`, `gaussian_phasor_sq_eq`)**: exact `ℤ` identities certifying the
   unsigned 128-bit kernel and linking to `TriadGauge` / `GaussianInt`.
9. **Scalar Cayley–Smith Bridge (`cayley_eq_neg_smith`, `matrix_cayley_fin1_eq_neg_smith`)**:
   identifies the scalar Cayley step for `K = iω - R` (`R ≥ 0, h ≥ 0`) with `-smith (-(h/2) K)`.
10. **Finite-Dimensional Scattering Passivity (`matrix_smith_invertible`, `matrix_smith_passivity`,
    `dtn_scattering_contraction`)**: bridges `HolonCore.cayley_bijective`,
    `HolonCore.cayley_contraction`, and `DtNTubeTower.dtn_posDef`.

No `sorry`, no custom axioms, no `native_decide`.
-/

set_option autoImplicit false
noncomputable section

namespace HolonicsResearch.Physics.SmithChart

open Matrix
open Holonics.Physics.ConstitutiveMedium
open HolonicsResearch.Aeon.Production.ZetaConstitutiveBounds
open Holonics.Aeon.Production.PortHamiltonian
open Holonics.Computation.HolonicWorldReturnDeposit
open Holonics.HNN.TriadGauge
open Holonics.HolonCore
open Holonics.Objects.MembraneJoin
open Holonics.Holon.DtNTubeTower

/-! ## 1. Smith Transform, Inverse, and Zero Set -/

/-- Normalized complex Smith/Cayley reflection transform `Γ(z) = (z - 1) / (z + 1)`. -/
def smith (z : ℂ) : ℂ := (z - 1) / (z + 1)

/-- Inverse Smith transform recovering normalized impedance `z(Γ) = (1 + Γ) / (1 - Γ)`. -/
def invSmith (Γ : ℂ) : ℂ := (1 + Γ) / (1 - Γ)

private lemma add_one_ne_zero {z : ℂ} (hz : z ≠ -1) : z + 1 ≠ 0 := by
  intro h
  exact hz (eq_neg_of_add_eq_zero_left h)

private lemma one_sub_ne_zero {Γ : ℂ} (hΓ : Γ ≠ 1) : 1 - Γ ≠ 0 :=
  sub_ne_zero.mpr hΓ.symm

/-- `smith` is a left inverse to `invSmith` away from `Γ = 1`. -/
theorem smith_invSmith {Γ : ℂ} (hΓ : Γ ≠ 1) : smith (invSmith Γ) = Γ := by
  have h1 : 1 - Γ ≠ 0 := one_sub_ne_zero hΓ
  have hden : invSmith Γ + 1 ≠ 0 := by
    unfold invSmith
    have heq : (1 + Γ) / (1 - Γ) + 1 = 2 / (1 - Γ) := by field_simp [h1]; ring
    rw [heq]
    exact div_ne_zero two_ne_zero h1
  unfold smith at hden ⊢
  unfold invSmith
  field_simp [h1, hden]
  ring

/-- `invSmith` is a left inverse to `smith` away from `z = -1`. -/
theorem invSmith_smith {z : ℂ} (hz : z ≠ -1) : invSmith (smith z) = z := by
  have h1 : z + 1 ≠ 0 := add_one_ne_zero hz
  have hden : 1 - smith z ≠ 0 := by
    unfold smith
    have heq : 1 - (z - 1) / (z + 1) = 2 / (z + 1) := by field_simp [h1]; ring
    rw [heq]
    exact div_ne_zero two_ne_zero h1
  unfold smith at hden ⊢
  unfold invSmith
  field_simp [h1, hden]
  ring

/-- Zero reflection occurs iff the normalized impedance is matched (`z = 1`). -/
theorem smith_eq_zero_iff {z : ℂ} (hz : z ≠ -1) : smith z = 0 ↔ z = 1 := by
  have h1 : z + 1 ≠ 0 := add_one_ne_zero hz
  unfold smith
  rw [div_eq_zero_iff, or_iff_left h1, sub_eq_zero]

/-! ## 2. Exact Passivity Disk Identity -/

/-- Exact energy identity: `1 - |smith z|² = 4 Re(z) / |z + 1|²` for `z ≠ -1`. -/
theorem one_sub_normSq_smith {z : ℂ} (hz : z ≠ -1) :
    1 - Complex.normSq (smith z) = 4 * z.re / Complex.normSq (z + 1) := by
  have hden : Complex.normSq (z + 1) ≠ 0 :=
    (Complex.normSq_pos.mpr (add_one_ne_zero hz)).ne'
  unfold smith
  rw [Complex.normSq_div, one_sub_div hden]
  congr 1
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.one_re, Complex.one_im]
  ring

/-- Strictly passive impedance (`Re(z) > 0`) maps into the open unit disk (`|Γ| < 1`). -/
theorem normSq_smith_lt_one_iff {z : ℂ} (hz : z ≠ -1) :
    Complex.normSq (smith z) < 1 ↔ 0 < z.re := by
  have hpos : 0 < Complex.normSq (z + 1) := Complex.normSq_pos.mpr (add_one_ne_zero hz)
  have hid := one_sub_normSq_smith hz
  constructor
  · intro h
    have hq : 0 < 4 * z.re / Complex.normSq (z + 1) := by linarith
    have hm : 0 < 4 * z.re := (div_pos_iff_of_pos_right hpos).mp hq
    linarith
  · intro h
    have hq : 0 < 4 * z.re / Complex.normSq (z + 1) := div_pos (by linarith) hpos
    linarith

/-- Passive impedance (`Re(z) ≥ 0`) maps into the closed unit disk (`|Γ| ≤ 1`). -/
theorem normSq_smith_le_one_iff {z : ℂ} (hz : z ≠ -1) :
    Complex.normSq (smith z) ≤ 1 ↔ 0 ≤ z.re := by
  have hpos : 0 < Complex.normSq (z + 1) := Complex.normSq_pos.mpr (add_one_ne_zero hz)
  have hid := one_sub_normSq_smith hz
  constructor
  · intro h
    have hq : 0 ≤ 4 * z.re / Complex.normSq (z + 1) := by linarith
    have hm : 0 ≤ 4 * z.re := by
      have := mul_nonneg hq hpos.le
      rwa [div_mul_cancel₀ _ hpos.ne'] at this
    linarith
  · intro h
    have hq : 0 ≤ 4 * z.re / Complex.normSq (z + 1) := div_nonneg (by linarith) hpos.le
    linarith

/-- Lossless reactive impedance (`Re(z) = 0`) maps onto the unit circle (`|Γ| = 1`). -/
theorem normSq_smith_eq_one_iff {z : ℂ} (hz : z ≠ -1) :
    Complex.normSq (smith z) = 1 ↔ z.re = 0 := by
  have hpos : 0 < Complex.normSq (z + 1) := Complex.normSq_pos.mpr (add_one_ne_zero hz)
  have hid := one_sub_normSq_smith hz
  constructor
  · intro h
    have hq : 4 * z.re / Complex.normSq (z + 1) = 0 := by linarith
    have hm : 4 * z.re = 0 := (div_eq_zero_iff.mp hq).resolve_right hpos.ne'
    linarith
  · intro h
    rw [h, mul_zero, zero_div] at hid
    linarith

/-! ## 3. Real-Axis Bridges: Constitutive Reflection & Junction Return -/

/-- On the real axis, `smith (Z₂ / Z₁)` coincides with `ZetaConstitutiveBounds.reflectionCoeff`. -/
theorem smith_real_eq_reflectionCoeff {Z₁ Z₂ : ℝ} (hZ₁ : Z₁ ≠ 0) :
    smith ((Z₂ / Z₁ : ℝ) : ℂ) = (reflectionCoeff Z₁ Z₂ : ℂ) := by
  have hreal : (Z₂ / Z₁ - 1) / (Z₂ / Z₁ + 1) = (Z₂ - Z₁) / (Z₂ + Z₁) := by
    by_cases hsum : Z₂ + Z₁ = 0
    · have hd : Z₂ / Z₁ + 1 = 0 := by field_simp [hZ₁]; linarith
      simp [hsum, hd]
    · have hd : Z₂ / Z₁ + 1 ≠ 0 := by
        intro h
        apply hsum
        have := congrArg (· * Z₁) h
        field_simp [hZ₁] at this
        linarith
      field_simp [hZ₁, hd, hsum]
  unfold smith reflectionCoeff
  push_cast
  exact_mod_cast hreal

/-- On the real axis, `1 - |smith (Z₂ / Z₁)|²` equals `ZetaConstitutiveBounds.powerTrans`. -/
theorem one_sub_normSq_eq_powerTrans {Z₁ Z₂ : ℝ} (hZ₁ : Z₁ ≠ 0) (hsum : Z₁ + Z₂ ≠ 0) :
    1 - Complex.normSq (smith ((Z₂ / Z₁ : ℝ) : ℂ)) = powerTrans Z₁ Z₂ := by
  rw [smith_real_eq_reflectionCoeff hZ₁, Complex.normSq_ofReal]
  have h := reflection_sq_add_powerTrans hsum
  linarith [sq (reflectionCoeff Z₁ Z₂)]

/-- Bridge to `HolonicWorldReturnDeposit.JunctionReturn`: reading the arrival/transmission ratio
through `smith` yields exact `reflection` and `transmission`. -/
theorem smith_junctionReturn (j : JunctionReturn) :
    smith (((j.incident : ℝ) / (j.transmitted : ℝ) : ℝ) : ℂ) = ((j.reflection : ℝ) : ℂ) ∧
    1 - Complex.normSq (smith (((j.incident : ℝ) / (j.transmitted : ℝ) : ℝ) : ℂ)) =
      (j.transmission : ℝ) := by
  have hR : (0 : ℝ) < j.incident := by exact_mod_cast j.incident_pos
  have hM : (0 : ℝ) < j.transmitted := by exact_mod_cast j.transmitted_pos
  have hsum : (j.transmitted : ℝ) + j.incident ≠ 0 := (add_pos hM hR).ne'
  have href : reflectionCoeff (j.transmitted : ℝ) (j.incident : ℝ) = (j.reflection : ℝ) := by
    unfold reflectionCoeff JunctionReturn.reflection
    push_cast
    rfl
  have htr : powerTrans (j.transmitted : ℝ) (j.incident : ℝ) = (j.transmission : ℝ) := by
    unfold powerTrans JunctionReturn.transmission
    push_cast
    ring
  refine ⟨?_, ?_⟩
  · rw [smith_real_eq_reflectionCoeff hM.ne', href]
  · rw [one_sub_normSq_eq_powerTrans hM.ne' hsum, htr]

/-! ## 4. Orthogonal Constant-Resistance and Constant-Reactance Circles -/

/-- For `z = r + i x` (`r + 1 ≠ 0`, `x ≠ 0`), `Γ = u + i v = smith z` lies on both the
constant-`r` circle centered at `(r/(r+1), 0)` of radius `1/(r+1)` and the constant-`x` circle
centered at `(1, 1/x)` of radius `1/x`, and these circles intersect orthogonally. -/
theorem smith_orthogonal_circles {r x : ℝ} (hr : r + 1 ≠ 0) (hx : x ≠ 0) :
    let z : ℂ := (r : ℂ) + (x : ℂ) * Complex.I
    let u : ℝ := (smith z).re
    let v : ℝ := (smith z).im
    (u - r / (r + 1)) ^ 2 + v ^ 2 = (1 / (r + 1)) ^ 2 ∧
    (u - 1) ^ 2 + (v - 1 / x) ^ 2 = (1 / x) ^ 2 ∧
    (r / (r + 1) - 1) ^ 2 + (0 - 1 / x) ^ 2 = (1 / (r + 1)) ^ 2 + (1 / x) ^ 2 ∧
    (u - r / (r + 1)) * (u - 1) + v * (v - 1 / x) = 0 := by
  dsimp only
  set D : ℝ := (r + 1) ^ 2 + x ^ 2
  have hD : 0 < D := by
    have : 0 < (r + 1) ^ 2 := sq_pos_of_ne_zero hr
    positivity
  have hden_eq : Complex.normSq ((r : ℂ) + (x : ℂ) * Complex.I + 1) = D := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, D]
    ring
  have hu : (smith ((r : ℂ) + (x : ℂ) * Complex.I)).re = (r ^ 2 - 1 + x ^ 2) / D := by
    unfold smith
    rw [Complex.div_re, hden_eq]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im]
    field_simp [hD.ne']
    ring
  have hv : (smith ((r : ℂ) + (x : ℂ) * Complex.I)).im = 2 * x / D := by
    unfold smith
    rw [Complex.div_im, hden_eq]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im]
    field_simp [hD.ne']
    ring
  have hc1 : ((r ^ 2 - 1 + x ^ 2) / D - r / (r + 1)) ^ 2 + (2 * x / D) ^ 2 =
      (1 / (r + 1)) ^ 2 := by
    field_simp [hr, hD.ne']
    simp only [D]
    ring
  have hc2 : ((r ^ 2 - 1 + x ^ 2) / D - 1) ^ 2 + (2 * x / D - 1 / x) ^ 2 = (1 / x) ^ 2 := by
    field_simp [hx, hD.ne']
    simp only [D]
    ring
  have hc3 : (r / (r + 1) - 1) ^ 2 + (0 - 1 / x) ^ 2 = (1 / (r + 1)) ^ 2 + (1 / x) ^ 2 := by
    field_simp [hr, hx]
    ring
  rw [hu, hv]
  refine ⟨hc1, hc2, hc3, ?_⟩
  linarith [hc1, hc2, hc3]

/-! ## 5. Constitutive Dilation Fixes Smith Radius and Scales Phase -/

/-- Uniform constitutive dilation `(ε, μ) ↦ (λ ε, λ μ)` leaves impedance `Z`, `smith (Z / Z₀)`,
Smith radius `‖smith (Z / Z₀)‖`, and power transmission invariant while scaling phase propagation
`β = ω / c ↦ λ β`. -/
theorem dilation_fixes_smith_scales_phase (m : Medium) {lam Z₀ ω : ℝ}
    (hlam : 0 < lam) (hZ₀ : 0 < Z₀) :
    (m.dilate lam hlam).Z = m.Z ∧
    smith (((m.dilate lam hlam).Z / Z₀ : ℝ) : ℂ) = smith ((m.Z / Z₀ : ℝ) : ℂ) ∧
    ‖smith (((m.dilate lam hlam).Z / Z₀ : ℝ) : ℂ)‖ = ‖smith ((m.Z / Z₀ : ℝ) : ℂ)‖ ∧
    1 - Complex.normSq (smith (((m.dilate lam hlam).Z / Z₀ : ℝ) : ℂ)) = powerTrans Z₀ m.Z ∧
    ω / (m.dilate lam hlam).c = lam * (ω / m.c) := by
  have hd := scale_medium_keeps_impedance_dilates_speed m.ε_pos m.μ_pos hlam
  have hZ : (m.dilate lam hlam).Z = m.Z := hd.1
  have hc : (m.dilate lam hlam).c = m.c / lam := hd.2
  have hsum : Z₀ + m.Z ≠ 0 := (add_pos hZ₀ m.Z_pos).ne'
  refine ⟨hZ, by rw [hZ], by rw [hZ], ?_, ?_⟩
  · rw [hZ, one_sub_normSq_eq_powerTrans hZ₀.ne' hsum]
  · rw [hc]
    field_simp [hlam.ne', m.c_pos.ne']

/-! ## 6. Reactive Mismatch Counterexample -/

/-- Resistive matching (`Re(z) = 1`) does not eliminate reflection: `z = 1 + i` produces
`smith z = (1 + 2i) / 5 ≠ 0` and transmitted fraction `1 - |smith z|² = 4/5 < 1`. -/
theorem reactive_reflection_counterexample :
    (1 + Complex.I).re = 1 ∧
    smith (1 + Complex.I) = (1 + 2 * Complex.I) / 5 ∧
    smith (1 + Complex.I) ≠ 0 ∧
    1 - Complex.normSq (smith (1 + Complex.I)) = 4 / 5 ∧
    1 - Complex.normSq (smith (1 + Complex.I)) < 1 := by
  have hval : smith (1 + Complex.I) = (1 + 2 * Complex.I) / 5 := by
    unfold smith
    apply Complex.ext
    · norm_num [Complex.div_re, Complex.normSq_apply]
    · norm_num [Complex.div_im, Complex.normSq_apply]
  have hne : smith (1 + Complex.I) ≠ 0 := by
    rw [hval]
    intro h
    have := congrArg Complex.re h
    norm_num at this
  have htr : 1 - Complex.normSq (smith (1 + Complex.I)) = 4 / 5 := by
    rw [hval]
    norm_num [Complex.normSq_apply]
  refine ⟨by norm_num, hval, hne, htr, by linarith⟩

/-! ## 7. Edge Onsager Production in Smith Coordinates -/

/-- For positive two-way edge flows `a, b > 0` with `Γ = (a - b) / (a + b) = Re(smith (a / b))`,
the entropy production `(a - b) log(a / b)` equals `2(a + b) Γ · artanh Γ` and dominates
`2(a + b) (1 - (1 - Γ²)) = 2(a + b) Γ²` via `PortHamiltonian.onsager_le`. -/
theorem edge_onsager_eq_smith {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let Γ : ℝ := (a - b) / (a + b)
    Γ = (smith ((a / b : ℝ) : ℂ)).re ∧
    1 - Γ ^ 2 = powerTrans a b ∧
    (a - b) * Real.log (a / b) =
      2 * (a + b) * Γ * ((Real.log (1 + Γ) - Real.log (1 - Γ)) / 2) ∧
    2 * (a + b) * (1 - (1 - Γ ^ 2)) ≤ (a - b) * Real.log (a / b) := by
  dsimp only
  have hab : 0 < a + b := add_pos ha hb
  have hΓ_eq : (a - b) / (a + b) = (smith ((a / b : ℝ) : ℂ)).re := by
    rw [smith_real_eq_reflectionCoeff hb.ne', Complex.ofReal_re]
    unfold reflectionCoeff
    rw [add_comm]
  have h1p : 0 < 1 + (a - b) / (a + b) := by
    have : 1 + (a - b) / (a + b) = 2 * a / (a + b) := by field_simp [hab.ne']; ring
    rw [this]; positivity
  have h1m : 0 < 1 - (a - b) / (a + b) := by
    have : 1 - (a - b) / (a + b) = 2 * b / (a + b) := by field_simp [hab.ne']; ring
    rw [this]; positivity
  have hratio : a / b = (1 + (a - b) / (a + b)) / (1 - (a - b) / (a + b)) := by
    field_simp [hb.ne', hab.ne', h1m.ne']
    ring
  refine ⟨hΓ_eq, ?_, ?_, ?_⟩
  · unfold powerTrans
    field_simp [hab.ne']
    ring
  · rw [hratio, Real.log_div h1p.ne' h1m.ne']
    field_simp [hab.ne']
  · have hons := onsager_le ha hb
    have hquad : 2 * (a + b) * (1 - (1 - ((a - b) / (a + b)) ^ 2)) = 2 * (a - b) ^ 2 / (a + b) := by
      field_simp [hab.ne']
      ring
    linarith

/-! ## 8. Exact Gaussian Integer Smith Kernel & Unit Phasor Norm -/

/-- Exact Gaussian-integer numerator of `smith ((p + i q) / d) = ((z - d) * star (z + d)) / |z + d|²`,
bridging `TriadGauge` / `GaussianInt`. -/
theorem gaussian_smith_num_eq (p q d : ℤ) :
    let z : GaussianInt := ⟨p, q⟩
    let dd : GaussianInt := ⟨d, 0⟩
    let num : GaussianInt := (z - dd) * star (z + dd)
    num.re = p ^ 2 + q ^ 2 - d ^ 2 ∧ num.im = 2 * q * d := by
  dsimp only
  constructor
  · rw [contact_mul_re, Zsqrtd.re_star, Zsqrtd.im_star]
    simp only [Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_add, Zsqrtd.im_add]
    ring
  · rw [contact_mul_im, Zsqrtd.re_star, Zsqrtd.im_star]
    simp only [Zsqrtd.re_sub, Zsqrtd.im_sub, Zsqrtd.re_add, Zsqrtd.im_add]
    ring

/-- Exact `ℤ` polynomial identity certifying passivity of the unsigned 128-bit Smith kernel:
`((p² + q² - d²)² + (2qd)²) + 4pd((p + d)² + q²) = ((p + d)² + q²)²`. -/
theorem gaussian_smith_exact (p q d : ℤ) (hp : 0 ≤ p) (hd : 0 < d) :
    ((p ^ 2 + q ^ 2 - d ^ 2) ^ 2 + (2 * q * d) ^ 2) + 4 * p * d * ((p + d) ^ 2 + q ^ 2) =
      ((p + d) ^ 2 + q ^ 2) ^ 2 ∧
    0 < (p + d) ^ 2 + q ^ 2 ∧
    (p ^ 2 + q ^ 2 - d ^ 2) ^ 2 + (2 * q * d) ^ 2 ≤ ((p + d) ^ 2 + q ^ 2) ^ 2 := by
  have hid : ((p ^ 2 + q ^ 2 - d ^ 2) ^ 2 + (2 * q * d) ^ 2) + 4 * p * d * ((p + d) ^ 2 + q ^ 2) =
      ((p + d) ^ 2 + q ^ 2) ^ 2 := by ring
  have hden : 0 < (p + d) ^ 2 + q ^ 2 := by nlinarith
  have hrem : 0 ≤ 4 * p * d * ((p + d) ^ 2 + q ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp) hd.le) hden.le
  exact ⟨hid, hden, by linarith⟩

/-- Exact Pythagorean unit-phasor norm identity certifying rational unit-circle rotations. -/
theorem pythagorean_phasor_norm_exact (a b : ℤ) :
    (b ^ 2 - a ^ 2) ^ 2 + (2 * a * b) ^ 2 = (a ^ 2 + b ^ 2) ^ 2 := by ring

/-- Squaring the Gaussian integer `⟨b, a⟩` yields the Pythagorean phasor `(b² - a², 2ab)`. -/
theorem gaussian_phasor_sq_eq (a b : ℤ) :
    let w : GaussianInt := ⟨b, a⟩
    (w * w).re = b ^ 2 - a ^ 2 ∧ (w * w).im = 2 * a * b ∧
      (w * w).re ^ 2 + (w * w).im ^ 2 = (a ^ 2 + b ^ 2) ^ 2 := by
  dsimp only
  have hre : (({ re := b, im := a } : GaussianInt) * { re := b, im := a }).re = b ^ 2 - a ^ 2 := by
    rw [contact_mul_re]; ring
  have him : (({ re := b, im := a } : GaussianInt) * { re := b, im := a }).im = 2 * a * b := by
    rw [contact_mul_im]; ring
  exact ⟨hre, him, by rw [hre, him]; exact pythagorean_phasor_norm_exact a b⟩

/-! ## 9. Scalar Cayley Step Equals Negative Smith Transform -/

/-- For scalar `K = i ω - R` with `R ≥ 0` and step `h ≥ 0`, the implicit-midpoint Cayley multiplier
`(1 - (h/2) K)⁻¹ (1 + (h/2) K)` equals `-smith (-(h/2) K)`, is contractive, and (for `h > 0`)
is unitary iff `R = 0` and strictly contractive iff `R > 0`. -/
theorem cayley_eq_neg_smith (ω R h : ℝ) (hR : 0 ≤ R) (hh : 0 ≤ h) :
    let K : ℂ := (ω : ℂ) * Complex.I - (R : ℂ)
    let z : ℂ := -(((h / 2 : ℝ) : ℂ) * K)
    let C : ℂ := (1 - ((h / 2 : ℝ) : ℂ) * K)⁻¹ * (1 + ((h / 2 : ℝ) : ℂ) * K)
    C = -smith z ∧
    Complex.normSq C ≤ 1 ∧
    (0 < h → (Complex.normSq C = 1 ↔ R = 0) ∧ (Complex.normSq C < 1 ↔ 0 < R)) := by
  dsimp only
  set K : ℂ := (ω : ℂ) * Complex.I - (R : ℂ)
  set z : ℂ := -(((h / 2 : ℝ) : ℂ) * K)
  have hz_re : z.re = h / 2 * R := by
    simp [z, K]
  have hz_ne : z ≠ -1 := by
    intro heq
    have := congrArg Complex.re heq
    rw [hz_re] at this
    simp at this
    nlinarith
  have hden : 1 - ((h / 2 : ℝ) : ℂ) * K ≠ 0 := by
    have : 1 - ((h / 2 : ℝ) : ℂ) * K = z + 1 := by simp [z]; ring
    rw [this]
    exact add_one_ne_zero hz_ne
  have hC : (1 - ((h / 2 : ℝ) : ℂ) * K)⁻¹ * (1 + ((h / 2 : ℝ) : ℂ) * K) = -smith z := by
    have h1 : 1 - ((h / 2 : ℝ) : ℂ) * K = z + 1 := by simp [z]; ring
    have h2 : 1 + ((h / 2 : ℝ) : ℂ) * K = 1 - z := by simp [z]
    rw [h1, h2]
    unfold smith
    rw [inv_mul_eq_div, ← neg_div]
    congr 1
    ring
  have hnorm_le : Complex.normSq (-smith z) ≤ 1 := by
    rw [Complex.normSq_neg]
    exact (normSq_smith_le_one_iff hz_ne).mpr (by rw [hz_re]; positivity)
  refine ⟨hC, by rw [hC]; exact hnorm_le, fun hhpos => ?_⟩
  have hh2 : 0 < h / 2 := by linarith
  constructor
  · rw [hC, Complex.normSq_neg, normSq_smith_eq_one_iff hz_ne, hz_re, mul_eq_zero,
      or_iff_right hh2.ne']
  · rw [hC, Complex.normSq_neg, normSq_smith_lt_one_iff hz_ne, hz_re,
      mul_pos_iff_of_pos_left hh2]

/-- Direct join to `HolonCore.cayley` on a 1×1 complex matrix `K = i ω - R`. -/
theorem matrix_cayley_fin1_eq_neg_smith (ω R h : ℝ) (hR : 0 ≤ R) (hh : 0 ≤ h) :
    let K : ℂ := (ω : ℂ) * Complex.I - (R : ℂ)
    cayley (Matrix.of fun _ _ : Fin 1 => K) h 0 0 = -smith (-(((h / 2 : ℝ) : ℂ) * K)) := by
  dsimp only
  set K : ℂ := (ω : ℂ) * Complex.I - (R : ℂ)
  set a : ℂ := ((h / 2 : ℝ) : ℂ)
  have hden_ne : 1 - a * K ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp [a, K] at hre
    nlinarith
  have hinv : (1 - a • Matrix.of fun _ _ : Fin 1 => K)⁻¹ =
      Matrix.of fun _ _ : Fin 1 => (1 - a * K)⁻¹ := by
    apply Matrix.inv_eq_left_inv
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply, inv_mul_cancel₀ hden_ne]
  have h1 : cayley (Matrix.of fun _ _ : Fin 1 => K) h 0 0 = (1 - a * K)⁻¹ * (1 + a * K) := by
    unfold cayley
    change ((1 - a • Matrix.of fun _ _ : Fin 1 => K)⁻¹ *
      (1 + a • Matrix.of fun _ _ : Fin 1 => K)) 0 0 = _
    rw [hinv]
    simp [Matrix.mul_apply]
  rw [h1]
  exact (cayley_eq_neg_smith ω R h hR hh).1

/-! ## 10. Finite-Dimensional Scattering Passivity & DtN Contraction -/

section MatrixPassivity

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A real passive admittance matrix `Y` (`∀ v, 0 ≤ v ⬝ᵥ Y v`) has invertible `I + Y`,
derived directly from `HolonCore.cayley_bijective`. -/
theorem matrix_smith_invertible (Y : Matrix n n ℝ) (hY : ∀ v : n → ℝ, 0 ≤ v ⬝ᵥ (Y *ᵥ v)) :
    IsUnit (1 + Y).det := by
  let eY : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n :=
    (Matrix.toEuclideanLin Y).toContinuousLinearMap
  let K : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n := -((2 : ℝ) • eY)
  have hK : ∀ v, inner ℝ v (K v) ≤ 0 := by
    intro v
    have hinner : inner ℝ v (eY v) = v.ofLp ⬝ᵥ (Y *ᵥ v.ofLp) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      rfl
    change inner ℝ v (-((2 : ℝ) • eY v)) ≤ 0
    rw [inner_neg_right, inner_smul_right, hinner]
    linarith [hY v.ofLp]
  have hbij := cayley_bijective K hK
  have hlin : ((LinearMap.id : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n) -
      (1 / 2 : ℝ) • (K : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n)) =
      Matrix.toEuclideanLin (1 + Y) := by
    ext v i
    change v i - (1 / 2 : ℝ) * (-(2 * (Y *ᵥ v.ofLp) i)) = ((1 + Y) *ᵥ v.ofLp) i
    simp [add_mulVec, one_mulVec]
  rw [hlin] at hbij
  have hinj : Function.Injective (1 + Y).mulVec := by
    intro x y hxy
    have h := hbij.1 (show Matrix.toEuclideanLin (1 + Y) (WithLp.toLp 2 x) =
      Matrix.toEuclideanLin (1 + Y) (WithLp.toLp 2 y) by ext i; exact congrFun hxy i)
    exact congrArg WithLp.ofLp h
  exact (Matrix.isUnit_iff_isUnit_det (1 + Y)).mp
    ((Matrix.mulVec_injective_iff_isUnit).mp hinj)

/-- **Finite-Dimensional Scattering Passivity:** for any passive real admittance `Y`, the
scattering matrix `S = (I - Y)(I + Y)⁻¹` is a contraction (`‖S v‖ ≤ ‖v‖`), proved via
`HolonCore.cayley_contraction`. -/
theorem matrix_smith_passivity (Y : Matrix n n ℝ) (hY : ∀ v : n → ℝ, 0 ≤ v ⬝ᵥ (Y *ᵥ v)) :
    let S : Matrix n n ℝ := (1 - Y) * (1 + Y)⁻¹
    IsUnit (1 + Y).det ∧ ∀ v : EuclideanSpace ℝ n, ‖Matrix.toEuclideanLin S v‖ ≤ ‖v‖ := by
  dsimp only
  have hunit := matrix_smith_invertible Y hY
  refine ⟨hunit, fun v => ?_⟩
  let eY : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n :=
    (Matrix.toEuclideanLin Y).toContinuousLinearMap
  let K : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n := -((2 : ℝ) • eY)
  have hK : ∀ w, inner ℝ w (K w) ≤ 0 := by
    intro w
    have hinner : inner ℝ w (eY w) = w.ofLp ⬝ᵥ (Y *ᵥ w.ofLp) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      rfl
    change inner ℝ w (-((2 : ℝ) • eY w)) ≤ 0
    rw [inner_neg_right, inner_smul_right, hinner]
    linarith [hY w.ofLp]
  have hrel : (1 + Y) * ((1 - Y) * (1 + Y)⁻¹) = 1 - Y := by
    have hcomm : (1 + Y) * (1 - Y) = (1 - Y) * (1 + Y) := by
      simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add]
      abel
    rw [← Matrix.mul_assoc, hcomm, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hunit,
      Matrix.mul_one]
  set y : EuclideanSpace ℝ n := Matrix.toEuclideanLin ((1 - Y) * (1 + Y)⁻¹) v
  have hvec : ((1 + Y) *ᵥ y.ofLp) = (1 - Y) *ᵥ v.ofLp := by
    change (1 + Y) *ᵥ (((1 - Y) * (1 + Y)⁻¹) *ᵥ v.ofLp) = (1 - Y) *ᵥ v.ofLp
    rw [Matrix.mulVec_mulVec, hrel]
  apply cayley_contraction K hK (y := y) (p := v)
  ext i
  have hi := congrFun hvec i
  simp only [add_mulVec, sub_mulVec, one_mulVec, Pi.add_apply, Pi.sub_apply] at hi
  change y i - (1 / 2 : ℝ) * (-(2 * (Y *ᵥ y.ofLp) i)) =
    v i + (1 / 2 : ℝ) * (-(2 * (Y *ᵥ v.ofLp) i))
  linarith

/-- **DtN Scattering Contraction:** joining `DtNTubeTower.dtn_posDef` to
`matrix_smith_passivity`, the Dirichlet-to-Neumann boundary admittance `Y = dtn L` of any
positive definite operator `L` yields an invertible-denominator scattering matrix
`S = (I - Y)(I + Y)⁻¹` that is contractive (and strictly contractive on every nonzero vector). -/
theorem dtn_scattering_contraction {I B : Type*} [Fintype I] [Fintype B]
    [DecidableEq I] [DecidableEq B] (L : Matrix (I ⊕ B) (I ⊕ B) ℝ) (hL : L.PosDef) :
    let Y : Matrix B B ℝ := dtn L
    let S : Matrix B B ℝ := (1 - Y) * (1 + Y)⁻¹
    IsUnit (1 + Y).det ∧
    (∀ v : EuclideanSpace ℝ B, ‖Matrix.toEuclideanLin S v‖ ≤ ‖v‖) ∧
    (∀ v : EuclideanSpace ℝ B, v ≠ 0 → ‖Matrix.toEuclideanLin S v‖ < ‖v‖) := by
  dsimp only
  set Y : Matrix B B ℝ := dtn L
  set S : Matrix B B ℝ := (1 - Y) * (1 + Y)⁻¹
  have hYpd : Y.PosDef := dtn_posDef L hL
  have hpass : ∀ u : B → ℝ, 0 ≤ u ⬝ᵥ (Y *ᵥ u) := fun u => by
    simpa [star_trivial] using hYpd.posSemidef.dotProduct_mulVec_nonneg u
  obtain ⟨hunit, hle⟩ := matrix_smith_passivity Y hpass
  refine ⟨hunit, hle, fun v hv => ?_⟩
  have hrel : (1 + Y) * S = 1 - Y := by
    have hcomm : (1 + Y) * (1 - Y) = (1 - Y) * (1 + Y) := by
      simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add]
      abel
    rw [show S = (1 - Y) * (1 + Y)⁻¹ from rfl, ← Matrix.mul_assoc, hcomm,
      Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hunit, Matrix.mul_one]
  set y : EuclideanSpace ℝ B := Matrix.toEuclideanLin S v
  have hvec : y.ofLp + Y *ᵥ y.ofLp = v.ofLp - Y *ᵥ v.ofLp := by
    have h : (1 + Y) *ᵥ y.ofLp = (1 - Y) *ᵥ v.ofLp := by
      change (1 + Y) *ᵥ (S *ᵥ v.ofLp) = (1 - Y) *ᵥ v.ofLp
      rw [Matrix.mulVec_mulVec, hrel]
    simpa [add_mulVec, sub_mulVec, one_mulVec] using h
  have hsum_ne : v.ofLp + y.ofLp ≠ 0 := by
    intro h0
    have hy : y.ofLp = -v.ofLp := eq_neg_of_add_eq_zero_right h0
    rw [hy, mulVec_neg] at hvec
    have h2v : (2 : ℝ) • v.ofLp = 0 := by
      ext i
      have hi := congrFun hvec i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply] at hi ⊢
      linarith
    have hv0 : v.ofLp = 0 := (smul_eq_zero.mp h2v).resolve_left two_ne_zero
    apply hv
    ext i
    exact congrFun hv0 i
  have hdiff : v.ofLp - y.ofLp = Y *ᵥ (v.ofLp + y.ofLp) := by
    rw [mulVec_add]
    ext i
    have hi := congrFun hvec i
    simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢
    linarith
  have hpos : 0 < (v.ofLp + y.ofLp) ⬝ᵥ (Y *ᵥ (v.ofLp + y.ofLp)) := by
    simpa [star_trivial] using hYpd.dotProduct_mulVec_pos hsum_ne
  rw [← hdiff] at hpos
  have hnorm_diff : (v.ofLp + y.ofLp) ⬝ᵥ (v.ofLp - y.ofLp) = ‖v‖ ^ 2 - ‖y‖ ^ 2 := by
    have hnorm : ∀ w : EuclideanSpace ℝ B, ‖w‖ ^ 2 = w.ofLp ⬝ᵥ w.ofLp := fun w => by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [hnorm v, hnorm y, add_dotProduct, dotProduct_sub, dotProduct_sub,
      dotProduct_comm y.ofLp v.ofLp]
    ring
  rw [hnorm_diff] at hpos
  nlinarith [norm_nonneg y, norm_nonneg v]

end MatrixPassivity

end HolonicsResearch.Physics.SmithChart
