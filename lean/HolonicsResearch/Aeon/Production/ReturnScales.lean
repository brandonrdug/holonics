import HolonicsResearch.Aeon.Production.ZetaConstitutiveBounds

/-!
# Two different observations of a thermal return

A finite first-return alphabet and its freely renewed paths have
different curvatures. Also, a displacement of β and a displacement
of log β are distinct experiments on the same two-state system.
-/
set_option autoImplicit false
noncomputable section
namespace Holonics.ReturnScales
open HolonicsResearch.Aeon.Production.ZetaConstitutiveBounds
open Real Set

section Paths
variable {I : Type*} [Fintype I] [Nonempty I] {g : I → ℝ} (hg : ∀ i, 0 < g i)
    (E : I → ℝ)
include hg

/-- Mean price times mass is the unnormalised first moment. -/
theorem mass_derivative (β : ℝ) :
    HasDerivAt (Z g E) (-(Z g E β * meanE g E β)) β := by
  apply (hasDerivAt_Z g E β).congr_deriv
  have h := (Z_pos hg E β).ne'
  unfold meanE gibbs
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  field_simp

/-- One common receiver renews after any one of the permitted paths.
The empty concatenation is included. -/
theorem renewal_slope {β : ℝ} (hr : Z g E β < 1) :
    HasDerivAt (fun t => -Real.log (1 - Z g E t))
      (-(Z g E β * meanE g E β / (1 - Z g E β))) β := by
  have hz := (mass_derivative hg E β).const_sub 1
  exact ((hz.log (sub_ne_zero.mpr hr.ne')).neg).congr_deriv (by ring)

/-- Decomposition into the dispersion of one excursion and variation
of the number of excursions. This uses the actual second derivative. -/
theorem renewal_curvature {β : ℝ} (hr : Z g E β < 1) :
    deriv (deriv (fun t => -Real.log (1 - Z g E t))) β =
      Z g E β / (1 - Z g E β) * varE g E β +
      Z g E β / (1 - Z g E β)^2 * (meanE g E β)^2 := by
  have h := mass_derivative hg E β
  have hm := hasDerivAt_meanE hg E β
  have hd := (sub_ne_zero.mpr hr.ne')
  have localEq : deriv (fun t => -Real.log (1 - Z g E t)) =ᶠ[nhds β]
      fun b => -(Z g E b * meanE g E b / (1 - Z g E b)) := by
    filter_upwards [h.continuousAt.eventually (gt_mem_nhds hr)] with b hb
    exact (renewal_slope hg E hb).deriv
  rw [localEq.deriv_eq]
  apply HasDerivAt.deriv
  refine (((h.mul hm).div (h.const_sub 1) hd).neg).congr_deriv ?_
  simp only [Pi.mul_apply]
  field_simp
  ring

end Paths

section Information

/-! Compare the two drive laws inside a single observed cell, on their
common positive support. Write r for the observed ratio of total masses.
A cell is lossless for that comparison iff the hidden odds are constant. -/
open Finset

private theorem strict_slack {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hne : p ≠ q) :
    0 < p * log (p/q) - (p-q) := by
  have h := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (div_pos hq hp)
    (fun e => hne ((div_eq_one_iff_eq hp.ne').mp e).symm)) hp
  rw [show p*(q/p-1) = q-p by field_simp] at h
  rw [← inv_div, log_inv]
  linarith

variable {I : Type*} [Fintype I] (p q : I → ℝ) {r : ℝ}

/-- Invisible likelihood information in one observed class. -/
def hidden (r : ℝ) := (∑ i, p i * log (p i / q i)) - (∑ i, p i) * log r

variable (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hr : 0 < r)
    (ht : ∑ i, p i = r * ∑ i, q i)
include hp hq hr ht

theorem hidden_split :
    hidden p q r = ∑ i, (p i * log (p i / (r*q i)) - (p i-r*q i)) := by
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← ht, sub_self, sub_zero]
  unfold hidden
  rw [sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sub, ← Real.log_div (div_pos (hp i) (hq i)).ne' hr.ne']
  congr 2
  ring

theorem hidden_nonneg : 0 ≤ hidden p q r := by
  rw [hidden_split p q hp hq hr ht]
  refine sum_nonneg fun i _ => ?_
  by_cases h : p i = r*q i
  · simp [h, (mul_pos hr (hq i)).ne']
  exact (strict_slack (hp i) (mul_pos hr (hq i)) h).le

theorem preserved_iff : hidden p q r = 0 ↔ ∀ i, p i = r*q i := by
  rw [hidden_split p q hp hq hr ht]
  constructor
  · intro he i
    by_contra hn
    have h : 0 < ∑ j, (p j * log (p j / (r*q j)) - (p j-r*q j)) := by
      refine sum_pos' (fun j _ => ?_) ⟨i, mem_univ i, strict_slack (hp i) (mul_pos hr (hq i)) hn⟩
      by_cases h : p j = r*q j
      · simp [h, (mul_pos hr (hq j)).ne']
      exact (strict_slack (hp j) (mul_pos hr (hq j)) h).le
    exact h.ne' he
  · intro e
    refine sum_eq_zero fun i _ => ?_
    simp [e i, (mul_pos hr (hq i)).ne']

end Information

#print axioms hidden_split
#print axioms hidden_nonneg
#print axioms preserved_iff


/-- As β varies and a nonzero gap stays fixed, there is a unique
maximum of ordinary Fisher information at β = 0. -/
theorem raw_peak (Δ β : ℝ) (hd : Δ ≠ 0) (hb : β ≠ 0) :
    fisherInfo (fun _ : Fin 2 => (1 : ℝ)) ![0, Δ] β <
    fisherInfo (fun _ : Fin 2 => (1 : ℝ)) ![0, Δ] 0 := by
  rw [two_state_fisher_closed_form, two_state_fisher_closed_form, sub_zero]
  have e : Real.cosh 0 < Real.cosh (β * Δ / 2) := by
    rw [Real.cosh_lt_cosh, abs_zero]
    exact abs_pos.mpr (by positivity)
  simp only [zero_mul, zero_div, Real.cosh_zero] at e ⊢
  exact div_lt_div_of_pos_left (sq_pos_of_ne_zero hd) (by norm_num) (by nlinarith)

/-- The thermal response to log scale. x = βΔ/2. -/
def capacity (x : ℝ) := x^2 / Real.cosh x ^ 2
def crossing (x : ℝ) := Real.cosh x - x * Real.sinh x

theorem log_scale (Δ β : ℝ) :
    heatCapacity (fun _ : Fin 2 => (1 : ℝ)) ![0, Δ] β = capacity (β*Δ/2) := by
  unfold heatCapacity capacity
  rw [← fisherInfo_eq_varE, two_state_fisher_closed_form, sub_zero]
  ring

theorem capacity_deriv (x : ℝ) :
    HasDerivAt capacity (2*x*crossing x / Real.cosh x ^ 3) x := by
  have cp := Real.cosh_pos x
  refine (((hasDerivAt_id' x).pow 2).div ((Real.hasDerivAt_cosh x).pow 2)
    (by simpa only [Pi.pow_apply] using (pow_pos cp 2).ne')).congr_deriv ?_
  unfold crossing
  simp only [Pi.pow_apply]
  field_simp
  ring

theorem crossing_deriv (x : ℝ) :
    HasDerivAt crossing (-(x * Real.cosh x)) x := by
  exact ((Real.hasDerivAt_cosh x).sub ((hasDerivAt_id' x).mul
    (Real.hasDerivAt_sinh x))).congr_deriv (by ring)

theorem decreasing : StrictAntiOn crossing (Ici 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici _)
  · intro x _
    exact (crossing_deriv x).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici, mem_Ioi] at hx
    rw [(crossing_deriv x).deriv]
    exact neg_neg_of_pos (mul_pos hx (Real.cosh_pos x))

theorem zero_exists : ∃ c ∈ Ioo (0 : ℝ) 2, crossing c = 0 := by
  have hp : 0 < crossing 0 := by simp [crossing]
  have hn : crossing 2 < 0 := by
    have he := Real.add_one_lt_exp (by norm_num : (2:ℝ) ≠ 0)
    have hn := Real.exp_lt_one_iff.mpr (by norm_num : -(2:ℝ) < 0)
    rw [crossing, Real.cosh_eq, Real.sinh_eq]
    linarith
  exact intermediate_value_Ioo' (by norm_num : (0:ℝ) ≤ 2)
    (show ContinuousOn crossing (Icc 0 2) from
      fun x _ => (crossing_deriv x).continuousAt.continuousWithinAt) ⟨hn,hp⟩

/-- A unique interior maximum in proportional scale. No hierarchy or
particular population of gaps is assumed. -/
theorem capacity_peak :
    ∃ c ∈ Ioo (0 : ℝ) 2, crossing c = 0 ∧
      ∀ y : ℝ, 0 ≤ y → y ≠ c → capacity y < capacity c := by
  obtain ⟨c,⟨hc,hc2⟩,hz⟩ := zero_exists
  refine ⟨c,⟨hc,hc2⟩,hz,?_⟩
  have hl : StrictMonoOn capacity (Icc 0 c) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun x _ => (capacity_deriv x).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc, mem_Ioo] at hx
      have hs := decreasing (mem_Ici.mpr hx.1.le) (mem_Ici.mpr hc.le) hx.2
      rw [hz] at hs
      rw [(capacity_deriv x).deriv]
      exact div_pos (mul_pos (mul_pos (by norm_num) hx.1) hs) (pow_pos (Real.cosh_pos x) _)
  have hr : StrictAntiOn capacity (Ici c) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici _)
    · exact fun x _ => (capacity_deriv x).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici, mem_Ioi] at hx
      have h := lt_trans hc hx
      have hs := decreasing (mem_Ici.mpr hc.le) (mem_Ici.mpr h.le) hx
      rw [hz] at hs
      rw [(capacity_deriv x).deriv]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos (by norm_num) h) hs)
        (pow_pos (Real.cosh_pos x) _)
  intro y hy hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact hl ⟨hy,h.le⟩ ⟨hc.le,le_rfl⟩ h
  · exact hr (mem_Ici.mpr le_rfl) (mem_Ici.mpr h.le) h

#print axioms renewal_slope
#print axioms renewal_curvature
#print axioms raw_peak
#print axioms capacity_peak
end Holonics.ReturnScales
