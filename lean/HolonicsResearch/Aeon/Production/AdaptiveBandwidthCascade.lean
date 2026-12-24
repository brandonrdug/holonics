import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic
import HolonicsResearch.Aeon.Production.GenerativeFlock

/-!
# Adaptive-bandwidth dilation, laminar-recoil pooling loss, and Stokes-conserving cascades

This module formalizes four coupled laws supporting adaptive-resolution computation and local
Stokes-conserving *Solve et Coagula* restructuring on top of `ZetaConstitutiveBounds`,
`ReturnScales`, and `GenerativeFlock`:

1. **Ballistic-Stride Telescoping Invariance:**
   Along any finite chord of `k` steps with positive boundary potentials `H 0, ..., H k > 0`
   and tilted transition weights `Q_i = P_i * (H_{i+1} / H_i)`:
   - `∏_{i<k} Q_i = (∏_{i<k} P_i) * (H_k / H_0)` (`ballistic_chord_telescopes`).
   - In log-action (surprise) coordinates `-log w`, all interior potentials `H_1, ..., H_{k-1}`
     cancel identically; only entry `H_0` and exit `H_k` couple to the rest of the trajectory
     (`ballistic_log_action_boundary_only`, `ballistic_interior_perturbation_invariant`).
   - Under additive log mismatch `|log P̂_i - log P_i| ≤ δ_i` (or relative ratio mismatch
     `1 - ε_i ≤ P̂_i / P_i ≤ 1 + ε_i` with `0 ≤ ε_i < 1`), the chord-level log-action error is
     bounded by `∑ δ_i` (respectively `∑ -log(1 - ε_i) ≤ ∑ ε_i / (1 - ε_i)`) plus any entry/exit
     boundary log errors (`ballistic_log_mismatch_bound`,
     `ballistic_log_mismatch_interior_bound`, `ballistic_relative_mismatch_bound`).
2. **Optimal Adaptive-Bandwidth Resolution Dilation (Cauchy–Schwarz Variational Law):**
   On a finite nonempty trajectory `S` with local Fisher curvature / specific heat `I_t > 0` and
   positive compute/resolution allocation `r_t > 0` obeying `∑_{t∈S} r_t = B > 0`, define the
   discretization cost `J(r) = ∑_{t∈S} I_t / r_t`:
   - Universal lower bound `(∑_{t∈S} √I_t)² / B ≤ J(r)` (`adaptive_resolution_lower_bound`).
   - Exact attainment by the square-root susceptibility law `r_t* = B √I_t / ∑_{s∈S} √I_s`
     (`sqrt_susceptibility_attains_bound`).
   - Exact deficit over uniform lockstep `r_unif = B / |S|` and strict superiority whenever any two
     sites satisfy `I_a ≠ I_b` (`lockstep_minus_adaptive_eq`, `adaptive_strictly_beats_lockstep`).
   - Direct join to `ZetaConstitutiveBounds`: rescaling local constitutive media
     `(ε_t, μ_t) ↦ (r_t ε_t, r_t μ_t)` dilates speed `c_t ↦ c_t / r_t` while preserving wave
     impedance `Z_t` and zero-reflection transmission `powerTrans = 1` across every regime switch
     (`dilation_preserves_impedance_everywhere`).
3. **Laminar-Recoil Pooling-Loss Inequality:**
   Pooling a sharp/laminar positive distribution `p` with weight `α ∈ (0, 1)` against a distinct
   positive distribution `q` into an unsplit hub `m = α p + (1 - α) q`:
   - Increases `p`'s expected surprise by `klDiv p m = ReturnScales.hidden p m 1 > 0` whenever
     `p ≠ q` (`laminar_recoil_pos_of_ne`), and symmetrically strictly penalizes `q`.
   - Has weighted total pooling penalty identically equal to the binary Jensen–Shannon divergence
     `α klDiv p m + (1 - α) klDiv q m = flockJSD ![α, 1 - α] ![p, q] > 0`
     (`hub_fission_recovers_jsd`).
   - Incurs identically zero recoil on a universal highway `p = q` (`universal_highway_zero_recoil`).
4. **Stokes-Conserving "Solve et Coagula" Local Cascade Termination:**
   On a finite directed complex `(V, E)`, define discrete vertex divergence `vertexDiv` (matching
   `d₀ᵀ *ᵥ J` and `ZetaConstitutiveBounds.triIncidence`). For any `CascadeSystem` whose local
   *Solve* / *Coagula* steps drop a nonnegative Lyapunov potential `Φ ≥ 0` by at least `δ > 0` and
   update edge current by a locally supported redistribution `ΔJ` on vertex neighborhood `W`:
   - Local net charge inside `W` is conserved, divergence outside `W` is pointwise invariant, and
     global vertex divergence is identically preserved (`local_step_conserves_neighborhood_charge`,
     `cascade_conserves_total_divergence`).
   - Every valid cascade terminates in at most `⌊Φ(s₀) / δ⌋` steps (`cascade_length_le_div`,
     `cascade_no_infinite_chain`).
   - A concrete non-vacuous 3-vertex witness verifies satisfiability (`triangle_cascade_witness`).

No `sorry`, no custom axioms, no `native_decide`.
-/

set_option autoImplicit false
noncomputable section

namespace HolonicsResearch.Aeon.Production.AdaptiveBandwidthCascade

open scoped BigOperators Matrix
open Finset Real
open HolonicsResearch.Aeon.Production.ZetaConstitutiveBounds
open HolonicsResearch.Aeon.Production.GenerativeFlock

/-! ## Section 1. Ballistic-Stride Telescoping Invariance -/

section BallisticStride

/-- Potential-tilted transition weight along step `i` (from boundary `i` to `i + 1`):
`Q_i = P_i * (H (i + 1) / H i)`. -/
def tiltedWeight (P H : ℕ → ℝ) (i : ℕ) : ℝ :=
  P i * (H (i + 1) / H i)

/-- **Ballistic-Stride Telescoping Invariance:** along a chord of `k` steps with positive
boundary potentials `H 0, ..., H k > 0`, every interior potential `H 1, ..., H (k - 1)` cancels
identically. -/
theorem ballistic_chord_telescopes (P H : ℕ → ℝ) (k : ℕ)
    (hH : ∀ i ≤ k, 0 < H i) :
    ∏ i ∈ Finset.range k, tiltedWeight P H i =
      (∏ i ∈ Finset.range k, P i) * (H k / H 0) := by
  induction k with
  | zero =>
    simp [(hH 0 le_rfl).ne']
  | succ n ih =>
    have hprev := ih (fun i hi => hH i (Nat.le_succ_of_le hi))
    have hn : H n ≠ 0 := (hH n (Nat.le_succ n)).ne'
    have h0 : H 0 ≠ 0 := (hH 0 (Nat.zero_le _)).ne'
    rw [Finset.prod_range_succ, Finset.prod_range_succ, hprev]
    unfold tiltedWeight
    field_simp [hn, h0]

/-- **Log-Action Boundary-Only Coupling:** in negative log-probability (surprise / action)
coordinates, the total action of a positive tilted chord separates into base step action plus the
pure entry/exit potential difference `log (H 0) - log (H k)`. -/
theorem ballistic_log_action_boundary_only (P H : ℕ → ℝ) (k : ℕ)
    (hP : ∀ i < k, 0 < P i) (hH : ∀ i ≤ k, 0 < H i) :
    ∑ i ∈ Finset.range k, (-Real.log (tiltedWeight P H i)) =
      (∑ i ∈ Finset.range k, (-Real.log (P i))) + (Real.log (H 0) - Real.log (H k)) := by
  have hQ_ne : ∀ i ∈ Finset.range k, tiltedWeight P H i ≠ 0 := by
    intro i hi
    have hik : i < k := Finset.mem_range.mp hi
    unfold tiltedWeight
    exact (mul_pos (hP i hik) (div_pos (hH (i + 1) hik) (hH i hik.le))).ne'
  have hP_ne : ∀ i ∈ Finset.range k, P i ≠ 0 := fun i hi => (hP i (Finset.mem_range.mp hi)).ne'
  have hprod_P_pos : 0 < ∏ i ∈ Finset.range k, P i :=
    Finset.prod_pos fun i hi => hP i (Finset.mem_range.mp hi)
  have hlog_Q : ∑ i ∈ Finset.range k, (-Real.log (tiltedWeight P H i)) =
      -Real.log (∏ i ∈ Finset.range k, tiltedWeight P H i) := by
    rw [Finset.sum_neg_distrib, Real.log_prod hQ_ne]
  have hlog_P : ∑ i ∈ Finset.range k, (-Real.log (P i)) =
      -Real.log (∏ i ∈ Finset.range k, P i) := by
    rw [Finset.sum_neg_distrib, Real.log_prod hP_ne]
  rw [hlog_Q, hlog_P, ballistic_chord_telescopes P H k hH,
    Real.log_mul hprod_P_pos.ne' (div_pos (hH k le_rfl) (hH 0 (Nat.zero_le k))).ne',
    Real.log_div (hH k le_rfl).ne' (hH 0 (Nat.zero_le k)).ne']
  ring

/-- **Interior-Potential Perturbation Invariance:** replacing the interior potentials
`H 1, ..., H (k - 1)` by any positive values `H'` matching `H` at endpoints `0` and `k` leaves
both the chord probability product and total chord log-action identically unchanged. -/
theorem ballistic_interior_perturbation_invariant (P H H' : ℕ → ℝ) (k : ℕ)
    (hP : ∀ i < k, 0 < P i) (hH : ∀ i ≤ k, 0 < H i) (hH' : ∀ i ≤ k, 0 < H' i)
    (h0 : H' 0 = H 0) (hk : H' k = H k) :
    ∏ i ∈ Finset.range k, tiltedWeight P H' i =
      ∏ i ∈ Finset.range k, tiltedWeight P H i ∧
    ∑ i ∈ Finset.range k, (-Real.log (tiltedWeight P H' i)) =
      ∑ i ∈ Finset.range k, (-Real.log (tiltedWeight P H i)) := by
  constructor
  · rw [ballistic_chord_telescopes P H' k hH', ballistic_chord_telescopes P H k hH, h0, hk]
  · rw [ballistic_log_action_boundary_only P H' k hP hH',
      ballistic_log_action_boundary_only P H k hP hH, h0, hk]

/-- **Speculative Chord Additive Log-Mismatch Bound:** if a speculative chord `(Phat, Hhat)`
satisfies `|log (Phat i) - log (P i)| ≤ δ i` on each interior step and boundary log errors
`|log (Hhat 0) - log (H 0)| ≤ η₀`, `|log (Hhat k) - log (H k)| ≤ ηₖ`, then the chord-level
log-action error is bounded by `(∑ i < k, δ i) + η₀ + ηₖ`. -/
theorem ballistic_log_mismatch_bound (P Phat H Hhat δ : ℕ → ℝ) (k : ℕ) (η₀ ηₖ : ℝ)
    (hP : ∀ i < k, 0 < P i) (hPhat : ∀ i < k, 0 < Phat i)
    (hH : ∀ i ≤ k, 0 < H i) (hHhat : ∀ i ≤ k, 0 < Hhat i)
    (hδ : ∀ i < k, |Real.log (Phat i) - Real.log (P i)| ≤ δ i)
    (hη₀ : |Real.log (Hhat 0) - Real.log (H 0)| ≤ η₀)
    (hηₖ : |Real.log (Hhat k) - Real.log (H k)| ≤ ηₖ) :
    |(∑ i ∈ Finset.range k, (-Real.log (tiltedWeight Phat Hhat i))) -
      (∑ i ∈ Finset.range k, (-Real.log (tiltedWeight P H i)))| ≤
      (∑ i ∈ Finset.range k, δ i) + η₀ + ηₖ := by
  rw [ballistic_log_action_boundary_only Phat Hhat k hPhat hHhat,
    ballistic_log_action_boundary_only P H k hP hH]
  have hdiff :
      ((∑ i ∈ Finset.range k, (-Real.log (Phat i))) + (Real.log (Hhat 0) - Real.log (Hhat k))) -
      ((∑ i ∈ Finset.range k, (-Real.log (P i))) + (Real.log (H 0) - Real.log (H k))) =
      (-(∑ i ∈ Finset.range k, (Real.log (Phat i) - Real.log (P i)))) +
        (Real.log (Hhat 0) - Real.log (H 0)) - (Real.log (Hhat k) - Real.log (H k)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_neg_distrib]
    ring
  rw [hdiff]
  have hstep : |-(∑ i ∈ Finset.range k, (Real.log (Phat i) - Real.log (P i)))| ≤
      ∑ i ∈ Finset.range k, δ i := by
    rw [abs_neg]
    calc |∑ i ∈ Finset.range k, (Real.log (Phat i) - Real.log (P i))|
        ≤ ∑ i ∈ Finset.range k, |Real.log (Phat i) - Real.log (P i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range k, δ i :=
          Finset.sum_le_sum fun i hi => hδ i (Finset.mem_range.mp hi)
  have htri1 :
      |(-(∑ i ∈ Finset.range k, (Real.log (Phat i) - Real.log (P i)))) +
        (Real.log (Hhat 0) - Real.log (H 0)) - (Real.log (Hhat k) - Real.log (H k))| ≤
      |(-(∑ i ∈ Finset.range k, (Real.log (Phat i) - Real.log (P i)))) +
        (Real.log (Hhat 0) - Real.log (H 0))| + |Real.log (Hhat k) - Real.log (H k)| :=
    abs_sub _ _
  have htri2 := abs_add_le
    (-(∑ i ∈ Finset.range k, (Real.log (Phat i) - Real.log (P i))))
    (Real.log (Hhat 0) - Real.log (H 0))
  linarith

/-- **Matched-Boundary Speculative Chord Error:** when entry and exit potentials match
(`Hhat 0 = H 0`, `Hhat k = H k`), the chord-level log-action error is bounded purely by
`∑ i < k, δ i`, independent of any mismatch in interior potentials. -/
theorem ballistic_log_mismatch_interior_bound (P Phat H Hhat δ : ℕ → ℝ) (k : ℕ)
    (hP : ∀ i < k, 0 < P i) (hPhat : ∀ i < k, 0 < Phat i)
    (hH : ∀ i ≤ k, 0 < H i) (hHhat : ∀ i ≤ k, 0 < Hhat i)
    (h0 : Hhat 0 = H 0) (hk : Hhat k = H k)
    (hδ : ∀ i < k, |Real.log (Phat i) - Real.log (P i)| ≤ δ i) :
    |(∑ i ∈ Finset.range k, (-Real.log (tiltedWeight Phat Hhat i))) -
      (∑ i ∈ Finset.range k, (-Real.log (tiltedWeight P H i)))| ≤
      ∑ i ∈ Finset.range k, δ i := by
  have h := ballistic_log_mismatch_bound P Phat H Hhat δ k 0 0 hP hPhat hH hHhat hδ
    (by simp [h0]) (by simp [hk])
  linarith

/-- **Relative Ratio Mismatch Bound:** if `0 ≤ ε i < 1` and `1 - ε i ≤ Phat i / P i ≤ 1 + ε i`
along a matched-boundary chord, then the chord-level log-action error is bounded by
`∑ i < k, (-log (1 - ε i))` and hence by the elementary rational sum `∑ i < k, ε i / (1 - ε i)`. -/
theorem ballistic_relative_mismatch_bound (P Phat H Hhat ε : ℕ → ℝ) (k : ℕ)
    (hP : ∀ i < k, 0 < P i) (hPhat : ∀ i < k, 0 < Phat i)
    (hH : ∀ i ≤ k, 0 < H i) (hHhat : ∀ i ≤ k, 0 < Hhat i)
    (h0 : Hhat 0 = H 0) (hk : Hhat k = H k)
    (hε0 : ∀ i < k, 0 ≤ ε i) (hε1 : ∀ i < k, ε i < 1)
    (hlo : ∀ i < k, 1 - ε i ≤ Phat i / P i)
    (hhi : ∀ i < k, Phat i / P i ≤ 1 + ε i) :
    |(∑ i ∈ Finset.range k, (-Real.log (tiltedWeight Phat Hhat i))) -
      (∑ i ∈ Finset.range k, (-Real.log (tiltedWeight P H i)))| ≤
      ∑ i ∈ Finset.range k, (-Real.log (1 - ε i)) ∧
    ∑ i ∈ Finset.range k, (-Real.log (1 - ε i)) ≤
      ∑ i ∈ Finset.range k, (ε i / (1 - ε i)) := by
  have hstep_log : ∀ i < k,
      |Real.log (Phat i) - Real.log (P i)| ≤ -Real.log (1 - ε i) := by
    intro i hi
    have h1e : 0 < 1 - ε i := sub_pos.mpr (hε1 i hi)
    have hrat_pos : 0 < Phat i / P i := div_pos (hPhat i hi) (hP i hi)
    have heq_log : Real.log (Phat i) - Real.log (P i) = Real.log (Phat i / P i) :=
      (Real.log_div (hPhat i hi).ne' (hP i hi).ne').symm
    rw [heq_log, abs_le]
    constructor
    · have := Real.log_le_log h1e (hlo i hi)
      linarith
    · have hinv : 1 + ε i ≤ (1 - ε i)⁻¹ := by
        have h1ep : 0 < 1 + ε i := by linarith [hε0 i hi]
        rw [le_inv_comm₀ h1ep h1e, inv_eq_one_div, le_div_iff₀ h1ep]
        nlinarith [sq_nonneg (ε i)]
      have := Real.log_le_log hrat_pos ((hhi i hi).trans hinv)
      rwa [Real.log_inv] at this
  constructor
  · exact ballistic_log_mismatch_interior_bound P Phat H Hhat
      (fun i => -Real.log (1 - ε i)) k hP hPhat hH hHhat h0 hk hstep_log
  · refine Finset.sum_le_sum fun i hi => ?_
    have hik : i < k := Finset.mem_range.mp hi
    have h1e : 0 < 1 - ε i := sub_pos.mpr (hε1 i hik)
    have hle := Real.log_le_sub_one_of_pos (inv_pos.mpr h1e)
    rw [Real.log_inv] at hle
    have hsimp : (1 - ε i)⁻¹ - 1 = ε i / (1 - ε i) := by
      field_simp [h1e.ne']
      ring
    linarith

end BallisticStride

/-! ## Section 2. Optimal Adaptive-Bandwidth Resolution Dilation -/

section AdaptiveResolution

variable {ι : Type*}

/-- Total thermodynamic discretization cost `J(r) = ∑_{t ∈ S} I_t / r_t` across trajectory `S`
with local Fisher curvature / specific heat `I_t` and resolution/compute allocation `r_t`. -/
def discretizationCost (S : Finset ι) (I r : ι → ℝ) : ℝ :=
  ∑ t ∈ S, I t / r t

/-- Square-root susceptibility dilation allocation `r_t* = B * (√I_t / ∑_{s ∈ S} √I_s)`. -/
def sqrtAllocation (S : Finset ι) (I : ι → ℝ) (B : ℝ) (t : ι) : ℝ :=
  B * (Real.sqrt (I t) / ∑ s ∈ S, Real.sqrt (I s))

/-- Uniform lockstep allocation `r_unif = B / |S|`. -/
def uniformAllocation (S : Finset ι) (B : ℝ) (_t : ι) : ℝ :=
  B / (S.card : ℝ)

/-- **Universal Adaptive-Resolution Lower Bound (Cauchy–Schwarz):** for any positive local
curvatures `I_t > 0` and any positive allocation `r_t > 0` with total budget `∑_{t ∈ S} r_t = B > 0`,
`(∑_{t ∈ S} √I_t)² / B ≤ ∑_{t ∈ S} I_t / r_t`. -/
theorem adaptive_resolution_lower_bound (S : Finset ι) (I r : ι → ℝ) (B : ℝ)
    (hI : ∀ t ∈ S, 0 < I t) (hr : ∀ t ∈ S, 0 < r t)
    (hB : 0 < B) (hbudget : ∑ t ∈ S, r t = B) :
    (∑ t ∈ S, Real.sqrt (I t)) ^ 2 / B ≤ discretizationCost S I r := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := S)
    (f := fun t => Real.sqrt (I t / r t))
    (g := fun t => Real.sqrt (r t))
  have hlhs : ∑ t ∈ S, Real.sqrt (I t / r t) * Real.sqrt (r t) =
      ∑ t ∈ S, Real.sqrt (I t) := by
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [← Real.sqrt_mul (div_nonneg (hI t ht).le (hr t ht).le),
      div_mul_cancel₀ _ (hr t ht).ne']
  have hr1 : ∑ t ∈ S, Real.sqrt (I t / r t) ^ 2 = discretizationCost S I r := by
    unfold discretizationCost
    refine Finset.sum_congr rfl fun t ht => ?_
    exact Real.sq_sqrt (div_nonneg (hI t ht).le (hr t ht).le)
  have hr2 : ∑ t ∈ S, Real.sqrt (r t) ^ 2 = B := by
    rw [← hbudget]
    refine Finset.sum_congr rfl fun t ht => ?_
    exact Real.sq_sqrt (hr t ht).le
  rw [hlhs, hr1, hr2] at hcs
  exact (div_le_iff₀ hB).mpr hcs

/-- The square-root susceptibility allocation is strictly positive on `S` and exhausts budget `B`. -/
theorem sqrtAllocation_pos_and_budget (S : Finset ι) (I : ι → ℝ) (B : ℝ)
    (hS : S.Nonempty) (hI : ∀ t ∈ S, 0 < I t) (hB : 0 < B) :
    (∀ t ∈ S, 0 < sqrtAllocation S I B t) ∧ ∑ t ∈ S, sqrtAllocation S I B t = B := by
  have hZ : 0 < ∑ s ∈ S, Real.sqrt (I s) :=
    Finset.sum_pos (fun s hs => Real.sqrt_pos.mpr (hI s hs)) hS
  refine ⟨fun t ht => ?_, ?_⟩
  · unfold sqrtAllocation
    exact mul_pos hB (div_pos (Real.sqrt_pos.mpr (hI t ht)) hZ)
  · unfold sqrtAllocation
    rw [← Finset.mul_sum, ← Finset.sum_div, div_self hZ.ne', mul_one]

/-- **Exact Attainment by the Square-Root Susceptibility Law:** `r_t* = B √I_t / ∑ √I_s`
achieves the universal Cauchy–Schwarz lower bound identically. -/
theorem sqrt_susceptibility_attains_bound (S : Finset ι) (I : ι → ℝ) (B : ℝ)
    (hS : S.Nonempty) (hI : ∀ t ∈ S, 0 < I t) (hB : 0 < B) :
    discretizationCost S I (sqrtAllocation S I B) =
      (∑ t ∈ S, Real.sqrt (I t)) ^ 2 / B := by
  set Z := ∑ s ∈ S, Real.sqrt (I s)
  have hZ : 0 < Z := Finset.sum_pos (fun s hs => Real.sqrt_pos.mpr (hI s hs)) hS
  unfold discretizationCost sqrtAllocation
  have hterm : ∀ t ∈ S, I t / (B * (Real.sqrt (I t) / Z)) = (Z / B) * Real.sqrt (I t) := by
    intro t ht
    have hst : Real.sqrt (I t) ≠ 0 := (Real.sqrt_pos.mpr (hI t ht)).ne'
    have hsq : Real.sqrt (I t) ^ 2 = I t := Real.sq_sqrt (hI t ht).le
    field_simp [hB.ne', hZ.ne', hst]
    linarith
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  field_simp [hB.ne']
  ring

/-- **Exact Heterogeneity Deficit Identity:** the discretization penalty paid by uniform lockstep
stepping over optimal square-root dilation equals `(∑_{a,b ∈ S} (√I_a - √I_b)²) / (2 B)`. -/
theorem lockstep_minus_adaptive_eq (S : Finset ι) (I : ι → ℝ) (B : ℝ)
    (hS : S.Nonempty) (hI : ∀ t ∈ S, 0 < I t) (hB : 0 < B) :
    discretizationCost S I (uniformAllocation S B) -
      discretizationCost S I (sqrtAllocation S I B) =
      (∑ a ∈ S, ∑ b ∈ S, (Real.sqrt (I a) - Real.sqrt (I b)) ^ 2) / (2 * B) := by
  have hcard : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hS)
  have hunif : discretizationCost S I (uniformAllocation S B) =
      ((S.card : ℝ) * ∑ t ∈ S, I t) / B := by
    unfold discretizationCost uniformAllocation
    have hterm : ∀ t ∈ S, I t / (B / (S.card : ℝ)) = ((S.card : ℝ) / B) * I t := by
      intro t _
      field_simp [hB.ne', hcard]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    ring
  rw [hunif, sqrt_susceptibility_attains_bound S I B hS hI hB]
  have hlag : ∑ a ∈ S, ∑ b ∈ S, (Real.sqrt (I a) - Real.sqrt (I b)) ^ 2 =
      2 * ((S.card : ℝ) * (∑ t ∈ S, I t) - (∑ t ∈ S, Real.sqrt (I t)) ^ 2) := by
    have hexp : ∀ a ∈ S, ∀ b ∈ S,
        (Real.sqrt (I a) - Real.sqrt (I b)) ^ 2 =
          I a - 2 * (Real.sqrt (I a) * Real.sqrt (I b)) + I b := by
      intro a ha b hb
      have hsa : Real.sqrt (I a) ^ 2 = I a := Real.sq_sqrt (hI a ha).le
      have hsb : Real.sqrt (I b) ^ 2 = I b := Real.sq_sqrt (hI b hb).le
      nlinarith
    have hinner : ∑ a ∈ S, ∑ b ∈ S, (Real.sqrt (I a) - Real.sqrt (I b)) ^ 2 =
        ∑ a ∈ S, ∑ b ∈ S, (I a - 2 * (Real.sqrt (I a) * Real.sqrt (I b)) + I b) :=
      Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hexp a ha b hb
    rw [hinner]
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : ∑ a ∈ S, ∑ _b ∈ S, I a = (S.card : ℝ) * ∑ a ∈ S, I a := by
      simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have h3 : ∑ _a ∈ S, ∑ b ∈ S, I b = (S.card : ℝ) * ∑ b ∈ S, I b := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ a ∈ S, ∑ b ∈ S, 2 * (Real.sqrt (I a) * Real.sqrt (I b)) =
        2 * (∑ t ∈ S, Real.sqrt (I t)) ^ 2 := by
      calc ∑ a ∈ S, ∑ b ∈ S, 2 * (Real.sqrt (I a) * Real.sqrt (I b))
          = ∑ a ∈ S, 2 * Real.sqrt (I a) * ∑ b ∈ S, Real.sqrt (I b) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by ring
        _ = (∑ a ∈ S, 2 * Real.sqrt (I a)) * ∑ b ∈ S, Real.sqrt (I b) :=
            (Finset.sum_mul _ _ _).symm
        _ = 2 * (∑ t ∈ S, Real.sqrt (I t)) ^ 2 := by
            rw [← Finset.mul_sum]; ring
    rw [h1, h2, h3]
    ring
  rw [hlag]
  field_simp [hB.ne']

/-- **Strict Superiority Over Uniform Lockstep:** whenever at least two sites `a, b ∈ S` have
distinct local susceptibility `I a ≠ I b`, square-root adaptive dilation achieves strictly lower
discretization cost than fixed uniform stepping at the exact same compute budget `B`. -/
theorem adaptive_strictly_beats_lockstep (S : Finset ι) (I : ι → ℝ) (B : ℝ)
    (hI : ∀ t ∈ S, 0 < I t) (hB : 0 < B)
    {a b : ι} (ha : a ∈ S) (hb : b ∈ S) (hne : I a ≠ I b) :
    discretizationCost S I (sqrtAllocation S I B) <
      discretizationCost S I (uniformAllocation S B) := by
  have hS : S.Nonempty := ⟨a, ha⟩
  have hdiff_eq := lockstep_minus_adaptive_eq S I B hS hI hB
  have hsqrt_ne : Real.sqrt (I a) ≠ Real.sqrt (I b) := by
    intro heq
    apply hne
    calc I a = Real.sqrt (I a) ^ 2 := (Real.sq_sqrt (hI a ha).le).symm
      _ = Real.sqrt (I b) ^ 2 := by rw [heq]
      _ = I b := Real.sq_sqrt (hI b hb).le
  have hpos_term : 0 < (Real.sqrt (I a) - Real.sqrt (I b)) ^ 2 :=
    sq_pos_of_ne_zero (sub_ne_zero.mpr hsqrt_ne)
  have hinner_pos : 0 < ∑ y ∈ S, (Real.sqrt (I a) - Real.sqrt (I y)) ^ 2 :=
    Finset.sum_pos' (fun y _ => sq_nonneg _) ⟨b, hb, hpos_term⟩
  have hdouble_pos : 0 < ∑ x ∈ S, ∑ y ∈ S, (Real.sqrt (I x) - Real.sqrt (I y)) ^ 2 :=
    Finset.sum_pos' (fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _) ⟨a, ha, hinner_pos⟩
  have hquot_pos : 0 < (∑ x ∈ S, ∑ y ∈ S, (Real.sqrt (I x) - Real.sqrt (I y)) ^ 2) / (2 * B) :=
    div_pos hdouble_pos (by linarith)
  linarith

/-- **Impedance-Invariant Adaptive Dilation (`ZetaConstitutiveBounds` join):**
scaling every site's constitutive medium by its local resolution factor `r_t > 0` via
`(ε_t, μ_t) ↦ (r_t ε_t, r_t μ_t)` dilates local speed `c_t ↦ c_t / r_t` while preserving wave
impedance `Z_t`. When sites share base impedance `Z₀ > 0`, every regime switch transmits 100% power
with zero reflection (`powerTrans = 1`). -/
theorem dilation_preserves_impedance_everywhere (S : Finset ι) (ε μ r : ι → ℝ)
    (hε : ∀ t ∈ S, 0 < ε t) (hμ : ∀ t ∈ S, 0 < μ t) (hr : ∀ t ∈ S, 0 < r t)
    (Z₀ : ℝ) (hZ₀ : 0 < Z₀) (hmatch : ∀ t ∈ S, waveImpedance (ε t) (μ t) = Z₀) :
    (∀ t ∈ S,
      waveImpedance (r t * ε t) (r t * μ t) = Z₀ ∧
      lightSpeed (r t * ε t) (r t * μ t) = lightSpeed (ε t) (μ t) / r t) ∧
    (∀ t₁ ∈ S, ∀ t₂ ∈ S,
      powerTrans (waveImpedance (r t₁ * ε t₁) (r t₁ * μ t₁))
                 (waveImpedance (r t₂ * ε t₂) (r t₂ * μ t₂)) = 1) := by
  have hscale : ∀ t ∈ S,
      waveImpedance (r t * ε t) (r t * μ t) = Z₀ ∧
      lightSpeed (r t * ε t) (r t * μ t) = lightSpeed (ε t) (μ t) / r t := by
    intro t ht
    obtain ⟨hZ, hc⟩ := scale_medium_keeps_impedance_dilates_speed (hε t ht) (hμ t ht) (hr t ht)
    exact ⟨hZ.trans (hmatch t ht), hc⟩
  refine ⟨hscale, fun t₁ ht₁ t₂ ht₂ => ?_⟩
  rw [(hscale t₁ ht₁).1, (hscale t₂ ht₂).1]
  exact (powerTrans_eq_one_iff hZ₀ hZ₀).mpr rfl

end AdaptiveResolution

/-! ## Section 3. Laminar-Recoil Pooling-Loss Inequality -/

section LaminarRecoil

variable {X : Type*} [Fintype X]

/-- Pooled unsplit-hub distribution `m(x) = α p(x) + (1 - α) q(x)`. -/
def pooledDist (α : ℝ) (p q : X → ℝ) (x : X) : ℝ :=
  α * p x + (1 - α) * q x

/-- Cross-entropy (expected surprise) of true distribution `p` under predictive model `m`. -/
def crossEntropy (p m : X → ℝ) : ℝ :=
  -∑ x, p x * Real.log (m x)

theorem pooledDist_pos_and_sum_one {α : ℝ} {p q : X → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1)
    (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x)
    (hp1 : ∑ x, p x = 1) (hq1 : ∑ x, q x = 1) :
    (∀ x, 0 < pooledDist α p q x) ∧ ∑ x, pooledDist α p q x = 1 := by
  refine ⟨fun x => add_pos (mul_pos hα0 (hp x)) (mul_pos (sub_pos.mpr hα1) (hq x)), ?_⟩
  unfold pooledDist
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp1, hq1]
  ring

/-- Expected surprise excess equals both `klDiv p m` and `ReturnScales.hidden p m 1`. -/
theorem crossEntropy_sub_shannonH_eq_hidden {p m : X → ℝ}
    (hp : ∀ x, 0 < p x) (hm : ∀ x, 0 < m x) :
    crossEntropy p m - shannonH p = klDiv p m ∧
    klDiv p m = Holonics.ReturnScales.hidden p m 1 := by
  constructor
  · unfold crossEntropy shannonH klDiv
    have hsplit : ∑ x, p x * Real.log (p x / m x) =
        (∑ x, p x * Real.log (p x)) - (∑ x, p x * Real.log (m x)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Real.log_div (hp x).ne' (hm x).ne', mul_sub]
    linarith
  · unfold klDiv Holonics.ReturnScales.hidden
    simp [Real.log_one]

/-- **Laminar-Recoil Pooling Inequality (via `ReturnScales.hidden`):**
when a sharp/laminar context `p` is pooled with weight `α ∈ (0, 1)` against any distinct context
`q` (`p ≠ q`), `p`'s expected surprise strictly increases by `klDiv p m > 0` — and symmetrically
`klDiv q m > 0` for `q`. -/
theorem laminar_recoil_pos_of_ne {α : ℝ} {p q : X → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1)
    (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x)
    (hp1 : ∑ x, p x = 1) (hq1 : ∑ x, q x = 1)
    (hne : p ≠ q) :
    let m := pooledDist α p q
    crossEntropy p m - shannonH p = klDiv p m ∧
    0 < klDiv p m ∧
    0 < klDiv q m := by
  dsimp only
  obtain ⟨hm, hm1⟩ := pooledDist_pos_and_sum_one hα0 hα1 hp hq hp1 hq1
  obtain ⟨hce, hhid_p⟩ := crossEntropy_sub_shannonH_eq_hidden hp hm
  obtain ⟨_, hhid_q⟩ := crossEntropy_sub_shannonH_eq_hidden hq hm
  have htp : ∑ x, p x = 1 * ∑ x, pooledDist α p q x := by rw [hp1, hm1, mul_one]
  have htq : ∑ x, q x = 1 * ∑ x, pooledDist α p q x := by rw [hq1, hm1, mul_one]
  have hkl_p_nn : 0 ≤ klDiv p (pooledDist α p q) := by
    rw [hhid_p]; exact Holonics.ReturnScales.hidden_nonneg p _ hp hm zero_lt_one htp
  have hkl_q_nn : 0 ≤ klDiv q (pooledDist α p q) := by
    rw [hhid_q]; exact Holonics.ReturnScales.hidden_nonneg q _ hq hm zero_lt_one htq
  have hkl_p_ne : klDiv p (pooledDist α p q) ≠ 0 := by
    intro hz
    rw [hhid_p] at hz
    have hall := (Holonics.ReturnScales.preserved_iff p _ hp hm zero_lt_one htp).mp hz
    apply hne
    funext x
    have hx := hall x
    unfold pooledDist at hx
    have h1a : 1 - α ≠ 0 := (sub_pos.mpr hα1).ne'
    have hsub : (1 - α) * (p x - q x) = 0 := by linarith
    rcases mul_eq_zero.mp hsub with hbad | hzero
    · exact absurd hbad h1a
    · linarith
  have hkl_q_ne : klDiv q (pooledDist α p q) ≠ 0 := by
    intro hz
    rw [hhid_q] at hz
    have hall := (Holonics.ReturnScales.preserved_iff q _ hq hm zero_lt_one htq).mp hz
    apply hne
    funext x
    have hx := hall x
    unfold pooledDist at hx
    have hsub : α * (q x - p x) = 0 := by linarith
    rcases mul_eq_zero.mp hsub with hbad | hzero
    · exact absurd hbad hα0.ne'
    · linarith
  exact ⟨hce, lt_of_le_of_ne hkl_p_nn (Ne.symm hkl_p_ne),
    lt_of_le_of_ne hkl_q_nn (Ne.symm hkl_q_ne)⟩

/-- **Hub-Fission Recovery = Exact Jensen–Shannon Divergence:**
the total weighted surprise penalty of keeping distinct contexts `p ≠ q` pooled in hub
`m = α p + (1 - α) q` equals `α D_KL(p ‖ m) + (1 - α) D_KL(q ‖ m)`, which agrees identically with
`GenerativeFlock.flockJSD ![α, 1 - α] ![p, q]` and is strictly positive. -/
theorem hub_fission_recovers_jsd {α : ℝ} {p q : X → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1)
    (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x)
    (hp1 : ∑ x, p x = 1) (hq1 : ∑ x, q x = 1)
    (hne : p ≠ q) :
    let m := pooledDist α p q
    (α * crossEntropy p m + (1 - α) * crossEntropy q m) -
      (α * shannonH p + (1 - α) * shannonH q) =
        α * klDiv p m + (1 - α) * klDiv q m ∧
    α * klDiv p m + (1 - α) * klDiv q m =
      flockJSD (![α, 1 - α] : Fin 2 → ℝ) (![p, q] : Fin 2 → X → ℝ) ∧
    0 < α * klDiv p m + (1 - α) * klDiv q m := by
  dsimp only
  obtain ⟨hm, _⟩ := pooledDist_pos_and_sum_one hα0 hα1 hp hq hp1 hq1
  obtain ⟨hcp, _⟩ := crossEntropy_sub_shannonH_eq_hidden hp hm
  obtain ⟨hcq, _⟩ := crossEntropy_sub_shannonH_eq_hidden hq hm
  obtain ⟨_, hpos_p, hpos_q⟩ := laminar_recoil_pos_of_ne hα0 hα1 hp hq hp1 hq1 hne
  refine ⟨by rw [← hcp, ← hcq]; ring, ?_,
    add_pos (mul_pos hα0 hpos_p) (mul_pos (sub_pos.mpr hα1) hpos_q)⟩
  have hmean : flockMean (![α, 1 - α] : Fin 2 → ℝ) (![p, q] : Fin 2 → X → ℝ) =
      pooledDist α p q := by
    funext x
    simp [flockMean, pooledDist, Fin.sum_univ_two]
  unfold flockJSD flockMutualLoss
  rw [hmean]
  simp [Fin.sum_univ_two]

/-- **Universal-Highway Zero-Recoil Theorem:** when two contexts agree identically (`p = q`),
keeping them fused leaves `m = p` with zero KL recoil, zero JSD penalty, and unchanged expected
surprise. -/
theorem universal_highway_zero_recoil (α : ℝ) {p q : X → ℝ}
    (hp : ∀ x, 0 < p x) (heq : p = q) :
    let m := pooledDist α p q
    m = p ∧ klDiv p m = 0 ∧
    α * klDiv p m + (1 - α) * klDiv q m = 0 ∧
    crossEntropy p m = shannonH p := by
  dsimp only
  subst heq
  have hm_eq : pooledDist α p p = p := by
    funext x
    unfold pooledDist
    ring
  rw [hm_eq]
  have hkl0 : klDiv p p = 0 := by
    unfold klDiv
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [div_self (hp x).ne', Real.log_one, mul_zero]
  have hce : crossEntropy p p = shannonH p := by
    unfold crossEntropy shannonH
    rfl
  exact ⟨rfl, hkl0, by rw [hkl0]; ring, hce⟩

end LaminarRecoil

/-! ## Section 4. Stokes-Conserving "Solve et Coagula" Local Cascade Termination -/

section StokesCascade

/-- Standard edge-vertex incidence matrix `d₀` of a finite directed graph: entry `(e, v)` is
`+1` at `dst e` and `-1` at `src e` (canceling to `0` on a self-loop). -/
def incidenceMatrix {V E : Type*} [DecidableEq V] (src dst : E → V) : Matrix E V ℝ :=
  fun e v => (if dst e = v then (1 : ℝ) else 0) - (if src e = v then (1 : ℝ) else 0)

/-- Discrete vertex charge divergence (net incoming minus outgoing current at vertex `v`). -/
def vertexDiv {V E : Type*} [Fintype E] [DecidableEq V]
    (src dst : E → V) (J : E → ℝ) (v : V) : ℝ :=
  (∑ e, if dst e = v then J e else 0) - (∑ e, if src e = v then J e else 0)

/-- `vertexDiv` coincides identically with the matrix transpose product `d₀ᵀ *ᵥ J`
(matching `ZetaConstitutiveBounds.triIncidence` on the directed 3-cycle). -/
theorem vertexDiv_eq_transpose_mulVec {V E : Type*} [Fintype E] [DecidableEq V]
    (src dst : E → V) (J : E → ℝ) :
    vertexDiv src dst J = (incidenceMatrix src dst)ᵀ *ᵥ J := by
  funext v
  unfold vertexDiv incidenceMatrix Matrix.mulVec dotProduct
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  change (if dst e = v then J e else 0) - (if src e = v then J e else 0) =
    ((if dst e = v then (1 : ℝ) else 0) - (if src e = v then (1 : ℝ) else 0)) * J e
  by_cases hd : dst e = v <;> by_cases hs : src e = v <;> simp [hd, hs]

/-- **Discrete Stokes / Gauss Conservation Theorem:** for every edge current `J` on a finite
directed complex `(V, E)`, the global sum of vertex divergences vanishes identically. -/
theorem sum_vertexDiv_eq_zero {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (src dst : E → V) (J : E → ℝ) :
    ∑ v, vertexDiv src dst J v = 0 := by
  unfold vertexDiv
  rw [Finset.sum_sub_distrib,
    Finset.sum_comm (f := fun v e => if dst e = v then J e else 0),
    Finset.sum_comm (f := fun v e => if src e = v then J e else 0)]
  have hdst : ∑ e : E, ∑ v : V, (if dst e = v then J e else 0) = ∑ e : E, J e :=
    Finset.sum_congr rfl fun e _ => by simp
  have hsrc : ∑ e : E, ∑ v : V, (if src e = v then J e else 0) = ∑ e : E, J e :=
    Finset.sum_congr rfl fun e _ => by simp
  rw [hdst, hsrc, sub_self]

theorem vertexDiv_add {V E : Type*} [Fintype E] [DecidableEq V]
    (src dst : E → V) (J ΔJ : E → ℝ) (v : V) :
    vertexDiv src dst (fun e => J e + ΔJ e) v =
      vertexDiv src dst J v + vertexDiv src dst ΔJ v := by
  unfold vertexDiv
  have hd : ∑ e : E, (if dst e = v then J e + ΔJ e else 0) =
      (∑ e : E, if dst e = v then J e else 0) + (∑ e : E, if dst e = v then ΔJ e else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
  have hs : ∑ e : E, (if src e = v then J e + ΔJ e else 0) =
      (∑ e : E, if src e = v then J e else 0) + (∑ e : E, if src e = v then ΔJ e else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
  rw [hd, hs]
  ring

/-- **Local Neighborhood Charge Conservation:** if an additive flux redistribution `ΔJ` only
modifies edges whose endpoints lie inside vertex neighborhood `W`, then:
1. every vertex `v ∉ W` has its divergence pointwise unchanged,
2. the net divergence summed over `W` is conserved, and
3. the global sum of vertex divergence over `V` is conserved. -/
theorem local_redistribution_conserves_charge {V E : Type*}
    [Fintype V] [Fintype E] [DecidableEq V]
    (src dst : E → V) (J ΔJ : E → ℝ) (W : Finset V)
    (hloc : ∀ e, ΔJ e ≠ 0 → src e ∈ W ∧ dst e ∈ W) :
    (∀ v, v ∉ W → vertexDiv src dst (fun e => J e + ΔJ e) v = vertexDiv src dst J v) ∧
    (∑ v ∈ W, vertexDiv src dst (fun e => J e + ΔJ e) v = ∑ v ∈ W, vertexDiv src dst J v) ∧
    (∑ v, vertexDiv src dst (fun e => J e + ΔJ e) v = ∑ v, vertexDiv src dst J v) := by
  have hzero_out : ∀ v, v ∉ W → vertexDiv src dst ΔJ v = 0 := by
    intro v hv
    unfold vertexDiv
    have h1 : ∑ e : E, (if dst e = v then ΔJ e else 0) = 0 := by
      refine Finset.sum_eq_zero fun e _ => ?_
      split_ifs with hd
      · by_contra hne
        exact hv (hd ▸ (hloc e hne).2)
      · rfl
    have h2 : ∑ e : E, (if src e = v then ΔJ e else 0) = 0 := by
      refine Finset.sum_eq_zero fun e _ => ?_
      split_ifs with hs
      · by_contra hne
        exact hv (hs ▸ (hloc e hne).1)
      · rfl
    rw [h1, h2, sub_self]
  have hglobal : ∑ v, vertexDiv src dst (fun e => J e + ΔJ e) v =
      ∑ v, vertexDiv src dst J v := by
    rw [sum_vertexDiv_eq_zero, sum_vertexDiv_eq_zero]
  have hpt : ∀ v, v ∉ W → vertexDiv src dst (fun e => J e + ΔJ e) v = vertexDiv src dst J v := by
    intro v hv
    rw [vertexDiv_add, hzero_out v hv, add_zero]
  have hsumW : ∑ v ∈ W, vertexDiv src dst ΔJ v = 0 := by
    have hsplit : (∑ v ∈ W, vertexDiv src dst ΔJ v) +
        (∑ v ∈ Wᶜ, vertexDiv src dst ΔJ v) = ∑ v, vertexDiv src dst ΔJ v :=
      Finset.sum_add_sum_compl W (vertexDiv src dst ΔJ)
    have hcompl : ∑ v ∈ Wᶜ, vertexDiv src dst ΔJ v = 0 :=
      Finset.sum_eq_zero fun v hv => hzero_out v (Finset.mem_compl.mp hv)
    rw [hcompl, add_zero, sum_vertexDiv_eq_zero] at hsplit
    exact hsplit
  refine ⟨hpt, ?_, hglobal⟩
  simp_rw [vertexDiv_add]
  rw [Finset.sum_add_distrib, hsumW, add_zero]

/-- On the directed 3-cycle (`src e = e`, `dst e = e + 1`), `incidenceMatrix` coincides
identically with `ZetaConstitutiveBounds.triIncidence`. -/
theorem incidenceMatrix_tri_eq_triIncidence :
    incidenceMatrix (fun e : Fin 3 => e) (fun e : Fin 3 => e + 1) = triIncidence := by
  ext e v
  fin_cases e <;> fin_cases v <;> simp [incidenceMatrix, triIncidence]

/-- A discrete Stokes-conserving *Solve et Coagula* cascade system on state space `σ` over a
finite directed complex `(V, E)`. Each triggered local step strictly lowers a nonnegative
Lyapunov potential `Φ` by at least `δ > 0` and updates edge current via a locally supported
redistribution `ΔJ`. -/
structure CascadeSystem (σ V E : Type*) [Fintype V] [Fintype E] [DecidableEq V] where
  src : E → V
  dst : E → V
  Φ : σ → ℝ
  current : σ → E → ℝ
  δ : ℝ
  hδ : 0 < δ
  hΦ_nonneg : ∀ s, 0 ≤ Φ s
  step : σ → σ → Prop
  step_drop : ∀ {s s'}, step s s' → Φ s' + δ ≤ Φ s
  step_stokes : ∀ {s s'}, step s s' →
    ∃ (W : Finset V) (ΔJ : E → ℝ),
      (∀ e, ΔJ e ≠ 0 → src e ∈ W ∧ dst e ∈ W) ∧
      current s' = fun e => current s e + ΔJ e

/-- A valid cascade execution trace `s₀ → s₁ → ⋯ → s_n` of length `n`. -/
def IsCascade {σ V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (C : CascadeSystem σ V E) (n : ℕ) (seq : Fin (n + 1) → σ) : Prop :=
  ∀ i : Fin n, C.step (seq i.castSucc) (seq i.succ)

/-- Every single local cascade step preserves neighborhood charge inside its active support `W`,
leaves divergence outside `W` unchanged, and conserves total global divergence. -/
theorem local_step_conserves_neighborhood_charge {σ V E : Type*}
    [Fintype V] [Fintype E] [DecidableEq V]
    (C : CascadeSystem σ V E) {s s' : σ} (hstep : C.step s s') :
    ∃ W : Finset V,
      (∀ v, v ∉ W → vertexDiv C.src C.dst (C.current s') v =
        vertexDiv C.src C.dst (C.current s) v) ∧
      (∑ v ∈ W, vertexDiv C.src C.dst (C.current s') v =
        ∑ v ∈ W, vertexDiv C.src C.dst (C.current s) v) ∧
      (∑ v, vertexDiv C.src C.dst (C.current s') v =
        ∑ v, vertexDiv C.src C.dst (C.current s) v) := by
  obtain ⟨W, ΔJ, hloc, hcur⟩ := C.step_stokes hstep
  refine ⟨W, ?_⟩
  rw [hcur]
  exact local_redistribution_conserves_charge C.src C.dst (C.current s) ΔJ W hloc

/-- Potential drop accumulated across a cascade of length `n`. -/
theorem cascade_potential_drop {σ V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (C : CascadeSystem σ V E) (n : ℕ) (seq : Fin (n + 1) → σ)
    (h : IsCascade C n seq) :
    C.Φ (seq (Fin.last n)) + (n : ℝ) * C.δ ≤ C.Φ (seq 0) := by
  induction n with
  | zero =>
    simp
  | succ m ih =>
    have hprev := ih (fun i => seq i.castSucc) (fun i => h i.castSucc)
    have hlast : C.step (seq (Fin.last m).castSucc) (seq (Fin.last (m + 1))) := by
      simpa using h (Fin.last m)
    have hdrop := C.step_drop hlast
    simp only [Fin.castSucc_zero] at hprev
    simp only [Nat.cast_add, Nat.cast_one]
    linarith

/-- **Stokes-Conserving Cascade Termination Bound:** any valid cascade starting at state `s₀`
terminates in at most `⌊Φ(s₀) / δ⌋` local steps. -/
theorem cascade_length_le_div {σ V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (C : CascadeSystem σ V E) (n : ℕ) (seq : Fin (n + 1) → σ)
    (h : IsCascade C n seq) :
    n ≤ Nat.floor (C.Φ (seq 0) / C.δ) := by
  have hdrop := cascade_potential_drop C n seq h
  have hnn := C.hΦ_nonneg (seq (Fin.last n))
  have hle : (n : ℝ) ≤ C.Φ (seq 0) / C.δ := (le_div_iff₀ C.hδ).mpr (by linarith)
  exact Nat.le_floor hle

/-- **Global Stokes Invariant Along the Entire Cascade:** at every state `k` of a valid cascade,
total vertex divergence equals the initial total divergence (and vanishes identically). -/
theorem cascade_conserves_total_divergence {σ V E : Type*}
    [Fintype V] [Fintype E] [DecidableEq V]
    (C : CascadeSystem σ V E) (n : ℕ) (seq : Fin (n + 1) → σ)
    (_h : IsCascade C n seq) (k : Fin (n + 1)) :
    ∑ v, vertexDiv C.src C.dst (C.current (seq k)) v =
      ∑ v, vertexDiv C.src C.dst (C.current (seq 0)) v := by
  rw [sum_vertexDiv_eq_zero, sum_vertexDiv_eq_zero]

/-- **Absence of Infinite Cascades:** no infinite sequence of triggered local *Solve*/*Coagula*
steps can exist in any `CascadeSystem`. -/
theorem cascade_no_infinite_chain {σ V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (C : CascadeSystem σ V E) :
    ¬ ∃ seq : ℕ → σ, ∀ t : ℕ, C.step (seq t) (seq (t + 1)) := by
  rintro ⟨seq, hseq⟩
  set N := Nat.floor (C.Φ (seq 0) / C.δ) + 1
  have hfin : IsCascade C N (fun i => seq i.val) := fun i => hseq i.val
  have hle := cascade_length_le_div C N (fun i => seq i.val) hfin
  simp only [Fin.val_zero] at hle
  omega

/-- Concrete non-vacuous witness on the directed 3-cycle (`Fin 3`): shifting unit current along
edge `0` (`0 → 1`) lowers potential from `1` to `0` (`δ = 1`), preserves vertex `2` pointwise, and
conserves total charge on `{0, 1}` and globally. -/
theorem triangle_cascade_witness :
    ∃ (C : CascadeSystem (Fin 2) (Fin 3) (Fin 3)) (seq : Fin 2 → Fin 2),
      IsCascade C 1 seq ∧
      C.Φ (seq 0) = 1 ∧
      C.Φ (seq 1) = 0 ∧
      vertexDiv C.src C.dst (C.current (seq 1)) 2 =
        vertexDiv C.src C.dst (C.current (seq 0)) 2 ∧
      ∑ v, vertexDiv C.src C.dst (C.current (seq 1)) v = 0 := by
  let C : CascadeSystem (Fin 2) (Fin 3) (Fin 3) := {
    src := fun e => e
    dst := fun e => e + 1
    Φ := fun s => if s = 0 then 1 else 0
    current := fun s e => if s = 1 ∧ e = 0 then 1 else 0
    δ := 1
    hδ := zero_lt_one
    hΦ_nonneg := fun s => by fin_cases s <;> norm_num
    step := fun s s' => s = 0 ∧ s' = 1
    step_drop := by
      rintro s s' ⟨rfl, rfl⟩
      norm_num
    step_stokes := by
      rintro s s' ⟨rfl, rfl⟩
      refine ⟨{0, 1}, fun e => if e = 0 then 1 else 0, ?_, ?_⟩
      · intro e he
        have he0 : e = 0 := by
          by_contra h
          exact he (by simp [h])
        subst he0
        decide
      · funext e
        simp
  }
  refine ⟨C, fun i => i, ?_, by simp [C], by simp [C], ?_, sum_vertexDiv_eq_zero _ _ _⟩
  · intro i
    fin_cases i
    exact ⟨rfl, rfl⟩
  · simp [C, vertexDiv, Fin.sum_univ_three]

end StokesCascade

#print axioms ballistic_chord_telescopes
#print axioms ballistic_log_action_boundary_only
#print axioms ballistic_interior_perturbation_invariant
#print axioms ballistic_log_mismatch_bound
#print axioms ballistic_log_mismatch_interior_bound
#print axioms ballistic_relative_mismatch_bound
#print axioms adaptive_resolution_lower_bound
#print axioms sqrtAllocation_pos_and_budget
#print axioms sqrt_susceptibility_attains_bound
#print axioms lockstep_minus_adaptive_eq
#print axioms adaptive_strictly_beats_lockstep
#print axioms dilation_preserves_impedance_everywhere
#print axioms pooledDist_pos_and_sum_one
#print axioms crossEntropy_sub_shannonH_eq_hidden
#print axioms laminar_recoil_pos_of_ne
#print axioms hub_fission_recovers_jsd
#print axioms universal_highway_zero_recoil
#print axioms vertexDiv_eq_transpose_mulVec
#print axioms sum_vertexDiv_eq_zero
#print axioms local_redistribution_conserves_charge
#print axioms incidenceMatrix_tri_eq_triIncidence
#print axioms local_step_conserves_neighborhood_charge
#print axioms cascade_potential_drop
#print axioms cascade_length_le_div
#print axioms cascade_conserves_total_divergence
#print axioms cascade_no_infinite_chain
#print axioms triangle_cascade_witness

end HolonicsResearch.Aeon.Production.AdaptiveBandwidthCascade
