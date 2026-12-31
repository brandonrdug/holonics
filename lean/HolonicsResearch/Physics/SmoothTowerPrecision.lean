import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic
import HolonicsResearch.HNN.ChartSubmodularity
import HolonicsResearch.HNN.HarderNarasimhanFiltration
import HolonicsResearch.HNN.MultiModalDiffusion
import HolonicsResearch.HNN.LogChartEnclosure
import HolonicsResearch.Aeon.Production.GenerativeFlock
import HolonicsResearch.Foundation.DynamicPrecision
import Holonics.HNN.LatticeDeposit.Rebase

/-!
# Smooth `LogSumExp_τ` Multi-Scale Tower and Shrinking-in-Current-Grain Ziv Accumulator

Formally closes the two Phase v5.2 Lean gaps identified across the Holonics library without
duplicating existing proofs:

1. **Smooth `LogSumExp_τ` Multi-Scale Tower Bridge**
   Composes cleanly with:
   - `HolonicsResearch.HNN.ChartSubmodularity` (`coverVal`, `activationBenefit`,
     `tropicalEnvelope_convex`),
   - `Holonics.HNN.HarderNarasimhanFiltration` (`HarderNarasimhanLattice`, `obj`,
     `ziv_hn_argmax_exact`),
   - `HolonicsResearch.HNN.MultiModalDiffusion` (`tropical_max_turn_preserves_peak`),
   - `Holonics.HNN.LogChartEnclosure` (`logAdd`, `log2Add`, `log2_ln_crossing`,
     `gcLogScore`, `gcZ`, `gcWave_eq_logChart_softmax`),
   - `HolonicsResearch.Aeon.Production.GenerativeFlock` (`organPot`, `compromiseState`,
     `vocation_compromise_optimum`, `klDiv`, `flockMean`, `flockMutualLoss`, `flockJSD`,
     `flock_consensus_minimizes_loss`, `flock_mutual_loss_pythagorean`).

   Proves:
   - Exact sandwich bounds `max_i x_i ≤ lse τ s x ≤ max_i x_i + τ * log |s|`, strict lower bound
     for `2 ≤ |s|`, base-2 counterpart `lse2` via `lse2_eq_lse_scaled` (`ln 2` exchange rate),
     inverse-temperature equivalence `lseBeta β = lse (1 / β)`, and tropical limit
     `lse τ s x → max_i x_i` as `τ → 0⁺`.
   - Monotonicity, shift equivariance, `Equiv.Perm` invariance, `1`-Lipschitz stability in `ℓ_∞`,
     convexity, smooth coordinate derivative equal to the softmax weight (contrasted with the
     non-differentiable kink of tropical `max` at a tie).
   - Exact multi-scale tower composition (renormalization consistency) for disjoint block
     partitions (`lse_tower_biUnion`), surjective coarse-graining maps (`lse_tower_fiber`),
     multi-depth compositions (`lse_tower_comp`), and base-2 towers (`lse2_tower_biUnion`).
   - Exact submodularity of smooth chart activation `smoothActivationBenefit_submodular` plus
     uniform sandwich proximity to `ChartSubmodularity.activationBenefit`; smooth envelope
     convexity; smooth Harder–Narasimhan convergence; peak preservation over diluted turn
     averages; and `log (gcZ P0 Q) = lse 1 univ (gcLogScore P0 Q)`.
   - Precision-weighted `vocation` compromise optimality: unclamped precisions `k_g > 0`
     strictly beat any clamped ratio cap (including `[0.5, 2.25]` and `4×` corollaries) in both
     quadratic free energy and flock KL divergence whenever the true precision ratio lies outside
     the cap, plus the `G`-organ generalization.

2. **Shrinking-in-Current-Grain Ziv Accumulator**
   Directly addresses the founding-unit drift gap in `Holonics.HNN.LatticeDeposit.Rebase`
   (`history_within_founding_unit`): measured in the current refined grain `unit (L₀ + j)`,
   the founding-unit half-cap grows exponentially as `2^j / 2`
   (`rebase_founding_drift_grows_in_current_grain`).

   Models outward dyadic enclosures (`DynamicPrecision.DyadicEnclosure`), `EncOrder`
   (`ENC_LT`, `ENC_OVERLAP`, `ENC_GT`), exact scaled integer comparison matching
   `src/number/typed.h:dyadic64_order`, the certified 1-ULP base-2 tail cutoff matching
   `src/number/chart.h:chart64_log2_add_tail`, common-mode offset subtraction, and an iterative
   Ziv-doubling accumulator (`zivGrain g₀ k = g₀ * 2^k`).

   Proves:
   - Soundness of `dyadicEncOrder` and `dyadicEncOrderScaled`.
   - Soundness and width bound of the fast-path 1-ULP base-2 tail cutoff
     (`log2Add_tail_certificate`, `encLog2AddTail_sound`, `encLog2AddTail_symm_sound`,
     `encLog2AddTail_width_le`).
   - Soundness and `C * 2^(-g)` width bound for `T`-deposit outward sums with common-mode offset
     subtraction (`encListSum_sound`, `encListSum_width_le`, `encAccumCentered_sound`,
     `encAccumCentered_width_le`, `softmax_common_mode_invariant`).
   - Shrinking-in-current-grain closure of any additive `u₀` drift (`zivAccum_width_tendsto_zero`,
     `zivAccum_closes_u0_drift`, uniform relative width `≤ C` in current grain).
   - Finite-budget Ziv ordering loop matching `src/number/chart.c:chart_ziv_order`: soundness,
     exact halting/separation for any distinct reals `|x - y| = δ > 0`
     (`zivOrderSteps_separates_distinct`), honest `ENC_OVERLAP` return for equal inputs
     (`zivOrderSteps_equal_returns_overlap`), and a concrete finite-budget unseparated distinct
     witness that honestly returns `ENC_OVERLAP` before separating at a doubled grain.

Zero `sorry`, zero custom axioms, zero `native_decide`, zero warnings.
-/

set_option autoImplicit false
noncomputable section

namespace HolonicsResearch.Physics.SmoothTowerPrecision

open Finset Real Filter
open scoped BigOperators Topology
open HolonicsResearch.HNN.ChartSubmodularity
open Holonics.HNN.HarderNarasimhanFiltration
open Holonics.HNN.LogChartEnclosure
open HolonicsResearch.HNN.FiberedResonance
open HolonicsResearch.Aeon.Production.GenerativeFlock
open Holonics.Foundation.DynamicPrecision

/-! ## Section 1. Smooth `LogSumExp_τ` Definitions and Basic Identities -/

section SmoothLSE

variable {ι κ μ : Type*}

/-- Smooth base-`e` log-sum-exp aggregator parameterized by positive temperature/scale `τ`. -/
def lse (τ : ℝ) (s : Finset ι) (x : ι → ℝ) : ℝ :=
  τ * Real.log (∑ i ∈ s, Real.exp (x i / τ))

/-- Smooth base-`e` log-sum-exp aggregator parameterized by inverse temperature `β = 1 / τ`. -/
def lseBeta (β : ℝ) (s : Finset ι) (x : ι → ℝ) : ℝ :=
  Real.log (∑ i ∈ s, Real.exp (β * x i)) / β

/-- Smooth base-`2` log-sum-exp aggregator aligned with `LogChartEnclosure.log2Add`. -/
def lse2 (τ : ℝ) (s : Finset ι) (x : ι → ℝ) : ℝ :=
  τ * Real.logb 2 (∑ i ∈ s, (2 : ℝ) ^ (x i / τ))

/-- Temperature-scaled binary natural log-chart addition. -/
def logAddTau (τ a b : ℝ) : ℝ :=
  τ * logAdd (a / τ) (b / τ)

/-- Temperature-scaled binary base-2 log-chart addition. -/
def log2AddTau (τ a b : ℝ) : ℝ :=
  τ * log2Add (a / τ) (b / τ)

/-- Inverse temperature `β` agrees identically with scale `τ = 1 / β`. -/
theorem lseBeta_eq_lse (β : ℝ) (s : Finset ι) (x : ι → ℝ) :
    lseBeta β s x = lse (1 / β) s x := by
  unfold lseBeta lse
  rw [one_div, inv_mul_eq_div]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [div_inv_eq_mul, mul_comm]

/-- `lse τ` agrees identically with `lseBeta (1 / τ)`. -/
theorem lse_eq_lseBeta (τ : ℝ) (s : Finset ι) (x : ι → ℝ) :
    lse τ s x = lseBeta (1 / τ) s x := by
  rw [lseBeta_eq_lse, one_div_one_div]

/-- Base-2 and base-`e` smooth aggregators are exchanged by the single constant `ln 2`
(`LogChartEnclosure.log2_ln_crossing`). -/
theorem lse2_eq_lse_scaled (τ : ℝ) (s : Finset ι) (x : ι → ℝ) :
    lse2 τ s x = lse (τ / Real.log 2) s x := by
  unfold lse2 lse
  have hlog2_eq : ∀ z : ℝ, Real.logb 2 z = Real.log z / Real.log 2 :=
    fun z => (log2_ln_crossing z).1
  rw [hlog2_eq, mul_div_assoc', ← div_mul_eq_mul_div]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 1
  rw [div_div_eq_mul_div]
  ring

/-- `lse τ` of a singleton equals the single entry identically. -/
theorem lse_singleton {τ : ℝ} (hτ : τ ≠ 0) (i : ι) (x : ι → ℝ) :
    lse τ {i} x = x i := by
  unfold lse
  simp only [Finset.sum_singleton, Real.log_exp]
  exact mul_div_cancel₀ (x i) hτ

/-- Binary `lse τ` equals `logAddTau` (`LogChartEnclosure.logAdd`). -/
theorem lse_pair_eq_logAddTau (τ a b : ℝ) :
    lse τ Finset.univ ![a, b] = logAddTau τ a b := by
  unfold lse logAddTau
  rw [Fin.sum_univ_two, logAdd_eq_log_exp_add]
  rfl

/-- Binary `lse2 τ` equals `log2AddTau` (`LogChartEnclosure.log2Add`). -/
theorem lse2_pair_eq_log2AddTau (τ a b : ℝ) :
    lse2 τ Finset.univ ![a, b] = log2AddTau τ a b := by
  unfold lse2 log2AddTau
  rw [Fin.sum_univ_two, log2Add_eq_logb_rpow_add]
  rfl

private lemma exp_lse_div {τ : ℝ} (hτ : 0 < τ) {s : Finset ι} (hs : s.Nonempty) (x : ι → ℝ) :
    Real.exp (lse τ s x / τ) = ∑ i ∈ s, Real.exp (x i / τ) := by
  unfold lse
  rw [mul_div_cancel_left₀ _ hτ.ne']
  exact Real.exp_log (Finset.sum_pos (fun i _ => Real.exp_pos _) hs)

/-- **Sandwich Bounds (`lse_sandwich`):**
For every nonempty finite set `s` and `τ > 0`,
`max_{i ∈ s} x_i ≤ lse τ s x ≤ max_{i ∈ s} x_i + τ * log |s|`. -/
theorem lse_sandwich {τ : ℝ} (hτ : 0 < τ) {s : Finset ι} (hs : s.Nonempty) (x : ι → ℝ) :
    s.sup' hs x ≤ lse τ s x ∧
    lse τ s x ≤ s.sup' hs x + τ * Real.log (s.card : ℝ) := by
  set m := s.sup' hs x
  obtain ⟨i₀, hi₀, hm⟩ := Finset.exists_mem_eq_sup' hs x
  have hsum_pos : 0 < ∑ i ∈ s, Real.exp (x i / τ) :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) hs
  constructor
  · have hle : Real.exp (m / τ) ≤ ∑ i ∈ s, Real.exp (x i / τ) := by
      change Real.exp (s.sup' hs x / τ) ≤ _
      rw [hm]
      exact Finset.single_le_sum (f := fun i => Real.exp (x i / τ))
        (fun i _ => (Real.exp_pos _).le) hi₀
    have hlog := Real.log_le_log (Real.exp_pos _) hle
    rw [Real.log_exp] at hlog
    unfold lse
    have := mul_le_mul_of_nonneg_left hlog hτ.le
    rwa [mul_div_cancel₀ _ hτ.ne'] at this
  · have hle : ∑ i ∈ s, Real.exp (x i / τ) ≤ (s.card : ℝ) * Real.exp (m / τ) := by
      calc ∑ i ∈ s, Real.exp (x i / τ)
          ≤ ∑ _i ∈ s, Real.exp (m / τ) := Finset.sum_le_sum fun i hi =>
            Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (Finset.le_sup' x hi) hτ.le)
        _ = (s.card : ℝ) * Real.exp (m / τ) := by simp
    have hcard_pos : (0 : ℝ) < (s.card : ℝ) := by exact_mod_cast hs.card_pos
    have hlog := Real.log_le_log hsum_pos hle
    rw [Real.log_mul hcard_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    unfold lse
    have := mul_le_mul_of_nonneg_left hlog hτ.le
    rw [mul_add, mul_div_cancel₀ _ hτ.ne'] at this
    linarith

/-- **Strict Lower Bound for `|s| ≥ 2` (`lse_strict_gt_max`):**
When at least two entries compete at `τ > 0`, `max_{i ∈ s} x_i < lse τ s x` strictly. -/
theorem lse_strict_gt_max {τ : ℝ} (hτ : 0 < τ) {s : Finset ι} (hs : s.Nonempty)
    (hcard : 2 ≤ s.card) (x : ι → ℝ) :
    s.sup' hs x < lse τ s x := by
  classical
  set m := s.sup' hs x
  obtain ⟨i₀, hi₀, hm⟩ := Finset.exists_mem_eq_sup' hs x
  have hrest_ne : (s.erase i₀).Nonempty := by
    have h := Finset.card_erase_of_mem hi₀
    exact Finset.card_pos.mp (by omega)
  obtain ⟨j, hj⟩ := hrest_ne
  have hj_mem : j ∈ s := Finset.mem_of_mem_erase hj
  have hji : j ≠ i₀ := Finset.ne_of_mem_erase hj
  have hpair_le : Real.exp (x i₀ / τ) + Real.exp (x j / τ) ≤
      ∑ i ∈ s, Real.exp (x i / τ) := by
    have hsub : ({i₀, j} : Finset ι) ⊆ s := by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hkj
      · exact hi₀
      · rcases Finset.mem_singleton.mp hkj with rfl; exact hj_mem
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun k _ _ => (Real.exp_pos (x k / τ)).le)
    rw [Finset.sum_pair hji.symm] at hsum
    exact hsum
  have hlt : Real.exp (m / τ) < ∑ i ∈ s, Real.exp (x i / τ) := by
    change Real.exp (s.sup' hs x / τ) < _
    rw [hm]
    linarith [Real.exp_pos (x j / τ)]
  have hlog := Real.log_lt_log (Real.exp_pos _) hlt
  rw [Real.log_exp] at hlog
  unfold lse
  have := mul_lt_mul_of_pos_left hlog hτ
  rwa [mul_div_cancel₀ _ hτ.ne'] at this

/-- Base-2 sandwich bounds (`lse2_sandwich`), inherited via `lse2_eq_lse_scaled`. -/
theorem lse2_sandwich {τ : ℝ} (hτ : 0 < τ) {s : Finset ι} (hs : s.Nonempty) (x : ι → ℝ) :
    s.sup' hs x ≤ lse2 τ s x ∧
    lse2 τ s x ≤ s.sup' hs x + τ * Real.logb 2 (s.card : ℝ) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := lse_sandwich (div_pos hτ hl2) hs x
  rw [lse2_eq_lse_scaled]
  refine ⟨h.1, ?_⟩
  have hlogb : Real.logb 2 (s.card : ℝ) = Real.log (s.card : ℝ) / Real.log 2 := rfl
  rw [hlogb]
  have heq : τ / Real.log 2 * Real.log (s.card : ℝ) = τ * (Real.log (s.card : ℝ) / Real.log 2) := by
    ring
  linarith [h.2]

/-- Base-2 strict lower bound for `|s| ≥ 2`. -/
theorem lse2_strict_gt_max {τ : ℝ} (hτ : 0 < τ) {s : Finset ι} (hs : s.Nonempty)
    (hcard : 2 ≤ s.card) (x : ι → ℝ) :
    s.sup' hs x < lse2 τ s x := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [lse2_eq_lse_scaled]
  exact lse_strict_gt_max (div_pos hτ hl2) hs hcard x

/-- Inverse-temperature sandwich bounds (`β > 0`). -/
theorem lseBeta_sandwich {β : ℝ} (hβ : 0 < β) {s : Finset ι} (hs : s.Nonempty) (x : ι → ℝ) :
    s.sup' hs x ≤ lseBeta β s x ∧
    lseBeta β s x ≤ s.sup' hs x + Real.log (s.card : ℝ) / β := by
  rw [lseBeta_eq_lse]
  have h := lse_sandwich (one_div_pos.mpr hβ) hs x
  rw [one_div_mul_eq_div] at h
  exact h

/-- **Tropical Zero-Temperature Limit (`lse_tendsto_max`):**
As `τ → 0⁺`, `lse τ s x` converges to the tropical maximum `s.sup' hs x`. -/
theorem lse_tendsto_max {s : Finset ι} (hs : s.Nonempty) (x : ι → ℝ) :
    Tendsto (fun τ => lse τ s x) (nhdsWithin 0 (Set.Ioi 0)) (nhds (s.sup' hs x)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun _ => s.sup' hs x)
    (h := fun τ => s.sup' hs x + τ * Real.log (s.card : ℝ))
    tendsto_const_nhds ?_ ?_ ?_
  · have ht : Tendsto (fun τ : ℝ => s.sup' hs x + τ * Real.log (s.card : ℝ))
        (nhds (0 : ℝ)) (nhds (s.sup' hs x + 0 * Real.log (s.card : ℝ))) :=
      (continuous_const.add (continuous_id.mul continuous_const)).continuousAt.tendsto
    simp only [zero_mul, add_zero] at ht
    exact tendsto_nhdsWithin_of_tendsto_nhds ht
  · filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact (lse_sandwich hτ hs x).1
  · filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact (lse_sandwich hτ hs x).2

/-! ### Monotonicity, Shift Equivariance, `S_n` Invariance, Lipschitz Stability, Smoothness -/

/-- Monotonicity of `lse τ` in every entry for `τ > 0`. -/
theorem lse_mono {τ : ℝ} (hτ : 0 < τ) {s : Finset ι} (hs : s.Nonempty)
    {x y : ι → ℝ} (hxy : ∀ i ∈ s, x i ≤ y i) :
    lse τ s x ≤ lse τ s y := by
  unfold lse
  have hpos : 0 < ∑ i ∈ s, Real.exp (x i / τ) :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) hs
  refine mul_le_mul_of_nonneg_left (Real.log_le_log hpos ?_) hτ.le
  exact Finset.sum_le_sum fun i hi =>
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (hxy i hi) hτ.le)

/-- Shift / translation equivariance: `lse τ s (x + c) = lse τ s x + c`. -/
theorem lse_shift {τ : ℝ} (hτ : 0 < τ) {s : Finset ι} (hs : s.Nonempty) (x : ι → ℝ) (c : ℝ) :
    lse τ s (fun i => x i + c) = lse τ s x + c := by
  unfold lse
  have hpos : 0 < ∑ i ∈ s, Real.exp (x i / τ) :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) hs
  have hfac : ∑ i ∈ s, Real.exp ((x i + c) / τ) =
      (∑ i ∈ s, Real.exp (x i / τ)) * Real.exp (c / τ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_div, Real.exp_add]
  rw [hfac, Real.log_mul hpos.ne' (Real.exp_pos _).ne', Real.log_exp, mul_add,
      mul_div_cancel₀ _ hτ.ne']

/-- Base-2 shift equivariance. -/
theorem lse2_shift {τ : ℝ} (hτ : 0 < τ) {s : Finset ι} (hs : s.Nonempty) (x : ι → ℝ) (c : ℝ) :
    lse2 τ s (fun i => x i + c) = lse2 τ s x + c := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [lse2_eq_lse_scaled, lse2_eq_lse_scaled]
  exact lse_shift (div_pos hτ hl2) hs x c

/-- Permutation (`S_n`) invariance of `lse τ`. -/
theorem lse_perm_invariant [Fintype ι] (τ : ℝ) (σ : Equiv.Perm ι) (x : ι → ℝ) :
    lse τ Finset.univ (x ∘ σ) = lse τ Finset.univ x := by
  unfold lse
  congr 2
  exact Equiv.sum_comp σ (fun i => Real.exp (x i / τ))

/-- Equivalence invariance of `lse τ` across arbitrary relabellings `α ≃ β`. -/
theorem lse_equiv_invariant [Fintype ι] [Fintype κ] (τ : ℝ) (e : ι ≃ κ) (x : κ → ℝ) :
    lse τ Finset.univ (x ∘ e) = lse τ Finset.univ x := by
  unfold lse
  congr 2
  exact Equiv.sum_comp e (fun i => Real.exp (x i / τ))

/-- **1-Lipschitz Stability in `ℓ_∞` (`lse_lipschitz_linf`):**
Uniform perturbation by at most `δ ≥ 0` perturbs `lse τ` by at most `δ`. -/
theorem lse_lipschitz_linf {τ : ℝ} (hτ : 0 < τ) {s : Finset ι} (hs : s.Nonempty)
    {x y : ι → ℝ} {δ : ℝ} (hxy : ∀ i ∈ s, |x i - y i| ≤ δ) :
    |lse τ s x - lse τ s y| ≤ δ := by
  have h1 : lse τ s x ≤ lse τ s y + δ := by
    calc lse τ s x ≤ lse τ s (fun i => y i + δ) :=
          lse_mono hτ hs fun i hi => by linarith [(abs_le.mp (hxy i hi)).2]
      _ = lse τ s y + δ := lse_shift hτ hs y δ
  have h2 : lse τ s y ≤ lse τ s x + δ := by
    calc lse τ s y ≤ lse τ s (fun i => x i + δ) :=
          lse_mono hτ hs fun i hi => by linarith [(abs_le.mp (hxy i hi)).1]
      _ = lse τ s x + δ := lse_shift hτ hs x δ
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Explicit `ℓ_∞` norm form of 1-Lipschitz stability. -/
theorem lse_lipschitz_sup {τ : ℝ} (hτ : 0 < τ) {s : Finset ι} (hs : s.Nonempty) (x y : ι → ℝ) :
    |lse τ s x - lse τ s y| ≤ s.sup' hs (fun i => |x i - y i|) :=
  lse_lipschitz_linf hτ hs fun _ hi => Finset.le_sup' (fun i => |x i - y i|) hi

/-- **Convexity of `lse τ` (`lse_convex`):**
Proved directly from the weighted AM–GM inequality (`Real.geom_mean_le_arith_mean2_weighted`). -/
theorem lse_convex {τ : ℝ} (hτ : 0 < τ) {s : Finset ι} (hs : s.Nonempty)
    (x y : ι → ℝ) {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    lse τ s (fun i => (1 - α) * x i + α * y i) ≤
      (1 - α) * lse τ s x + α * lse τ s y := by
  set Zx := ∑ i ∈ s, Real.exp (x i / τ)
  set Zy := ∑ i ∈ s, Real.exp (y i / τ)
  have hZx : 0 < Zx := Finset.sum_pos (fun i _ => Real.exp_pos _) hs
  have hZy : 0 < Zy := Finset.sum_pos (fun i _ => Real.exp_pos _) hs
  have hterm : ∀ i ∈ s,
      Real.exp (((1 - α) * x i + α * y i) / τ) / (Zx ^ (1 - α) * Zy ^ α) ≤
        (1 - α) * (Real.exp (x i / τ) / Zx) + α * (Real.exp (y i / τ) / Zy) := by
    intro i _
    have hu : 0 ≤ Real.exp (x i / τ) / Zx := by positivity
    have hv : 0 ≤ Real.exp (y i / τ) / Zy := by positivity
    have hgm := Real.geom_mean_le_arith_mean2_weighted (by linarith : 0 ≤ 1 - α) h0 hu hv
      (by ring : (1 - α) + α = 1)
    have heq : (Real.exp (x i / τ) / Zx) ^ (1 - α) * (Real.exp (y i / τ) / Zy) ^ α =
        Real.exp (((1 - α) * x i + α * y i) / τ) / (Zx ^ (1 - α) * Zy ^ α) := by
      rw [Real.div_rpow (Real.exp_pos _).le hZx.le, Real.div_rpow (Real.exp_pos _).le hZy.le,
          div_mul_div_comm, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
      congr 2
      ring
    linarith
  have hdenom : 0 < Zx ^ (1 - α) * Zy ^ α :=
    mul_pos (Real.rpow_pos_of_pos hZx _) (Real.rpow_pos_of_pos hZy _)
  have hsum_le : (∑ i ∈ s, Real.exp (((1 - α) * x i + α * y i) / τ)) /
      (Zx ^ (1 - α) * Zy ^ α) ≤ 1 := by
    rw [Finset.sum_div]
    calc ∑ i ∈ s, Real.exp (((1 - α) * x i + α * y i) / τ) / (Zx ^ (1 - α) * Zy ^ α)
        ≤ ∑ i ∈ s, ((1 - α) * (Real.exp (x i / τ) / Zx) +
            α * (Real.exp (y i / τ) / Zy)) := Finset.sum_le_sum hterm
      _ = (1 - α) * ((∑ i ∈ s, Real.exp (x i / τ)) / Zx) +
            α * ((∑ i ∈ s, Real.exp (y i / τ)) / Zy) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
              ← Finset.sum_div, ← Finset.sum_div]
      _ = 1 := by rw [div_self hZx.ne', div_self hZy.ne']; ring
  have hle : ∑ i ∈ s, Real.exp (((1 - α) * x i + α * y i) / τ) ≤ Zx ^ (1 - α) * Zy ^ α :=
    (div_le_one hdenom).mp hsum_le
  have hsum_pos : 0 < ∑ i ∈ s, Real.exp (((1 - α) * x i + α * y i) / τ) :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) hs
  have hlog := Real.log_le_log hsum_pos hle
  rw [Real.log_mul (Real.rpow_pos_of_pos hZx _).ne' (Real.rpow_pos_of_pos hZy _).ne',
      Real.log_rpow hZx, Real.log_rpow hZy] at hlog
  unfold lse
  have := mul_le_mul_of_nonneg_left hlog hτ.le
  linarith

/-- **Smooth Coordinate Derivative (No Tropical Cliff):**
For `τ > 0` and `i ∈ s`, the partial derivative of `lse τ s` with respect to coordinate `x i`
exists everywhere and equals the exact softmax probability `exp(x i / τ) / ∑_{j ∈ s} exp(x j / τ)`. -/
theorem lse_coord_hasDerivAt [DecidableEq ι] {τ : ℝ} (hτ : 0 < τ) {s : Finset ι}
    {i : ι} (hi : i ∈ s) (x : ι → ℝ) :
    HasDerivAt (fun t => lse τ s (Function.update x i t))
      (Real.exp (x i / τ) / ∑ j ∈ s, Real.exp (x j / τ)) (x i) := by
  have hfun : (fun t => ∑ j ∈ s, Real.exp (Function.update x i t j / τ)) =
      (fun t => Real.exp (t / τ) + ∑ j ∈ s.erase i, Real.exp (x j / τ)) := by
    funext t
    rw [← Finset.add_sum_erase s _ hi, Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hsum_eq : Real.exp (x i / τ) + ∑ j ∈ s.erase i, Real.exp (x j / τ) =
      ∑ j ∈ s, Real.exp (x j / τ) :=
    Finset.add_sum_erase s (fun j => Real.exp (x j / τ)) hi
  have hsum_pos : 0 < ∑ j ∈ s, Real.exp (x j / τ) :=
    Finset.sum_pos (fun j _ => Real.exp_pos _) ⟨i, hi⟩
  have hinner : HasDerivAt (fun t => Real.exp (t / τ) + ∑ j ∈ s.erase i, Real.exp (x j / τ))
      (Real.exp (x i / τ) * (1 / τ)) (x i) := by
    have hd : HasDerivAt (fun t : ℝ => t / τ) (1 / τ) (x i) := (hasDerivAt_id (x i)).div_const τ
    simpa using hd.exp.add_const (∑ j ∈ s.erase i, Real.exp (x j / τ))
  have hlog : HasDerivAt
      (fun t => Real.log (Real.exp (t / τ) + ∑ j ∈ s.erase i, Real.exp (x j / τ)))
      ((Real.exp (x i / τ) * (1 / τ)) /
        (Real.exp (x i / τ) + ∑ j ∈ s.erase i, Real.exp (x j / τ))) (x i) :=
    hinner.log (by rw [hsum_eq]; exact hsum_pos.ne')
  have hscaled := hlog.const_mul τ
  rw [hsum_eq] at hscaled
  have hderiv_eq : τ * (Real.exp (x i / τ) * (1 / τ) / ∑ j ∈ s, Real.exp (x j / τ)) =
      Real.exp (x i / τ) / ∑ j ∈ s, Real.exp (x j / τ) := by
    field_simp [hτ.ne']
  rw [hderiv_eq] at hscaled
  have hfun2 : (fun t => lse τ s (Function.update x i t)) =
      (fun t => τ * Real.log (Real.exp (t / τ) + ∑ j ∈ s.erase i, Real.exp (x j / τ))) := by
    funext t
    unfold lse
    rw [congrFun hfun t]
  rw [hfun2]
  exact hscaled

/-- **Smooth vs. Tropical Kink Witness at a Tie:**
At `t = 0`, the tropical maximum `t ↦ max t 0` fails to be differentiable (sharp cliff), whereas
`t ↦ logAdd t 0` is differentiable with exact slope `1 / 2`. -/
theorem tropical_max_kink_vs_smooth_logAdd :
    ¬ DifferentiableAt ℝ (fun t : ℝ => max t 0) 0 ∧
    HasDerivAt (fun t : ℝ => logAdd t 0) (1 / 2 : ℝ) 0 := by
  constructor
  · intro hd
    have hL : HasDerivWithinAt (fun t : ℝ => max t 0) 0 (Set.Iic 0) 0 := by
      refine (hasDerivWithinAt_const (0 : ℝ) (Set.Iic (0 : ℝ)) (0 : ℝ)).congr ?_ (by simp)
      intro t ht
      exact max_eq_right ht
    have hR : HasDerivWithinAt (fun t : ℝ => max t 0) 1 (Set.Ici 0) 0 := by
      refine (hasDerivWithinAt_id (0 : ℝ) (Set.Ici (0 : ℝ))).congr ?_ (by simp)
      intro t ht
      exact max_eq_left ht
    have h0 : deriv (fun t : ℝ => max t 0) 0 = 0 :=
      (hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic (0 : ℝ))).symm.trans
        (hL.derivWithin (uniqueDiffWithinAt_Iic (0 : ℝ)))
    have h1 : deriv (fun t : ℝ => max t 0) 0 = 1 :=
      (hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ))).symm.trans
        (hR.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ)))
    linarith
  · have heq : (fun t : ℝ => logAdd t 0) = (fun t => lse 1 Finset.univ (Function.update ![0, 0] 0 t)) := by
      funext t
      have hupd : Function.update (![(0 : ℝ), 0]) 0 t = ![t, 0] := by
        funext j; fin_cases j <;> simp
      rw [hupd, lse_pair_eq_logAddTau]
      simp [logAddTau]
    have hd := lse_coord_hasDerivAt (τ := 1) one_pos (s := (Finset.univ : Finset (Fin 2)))
      (i := 0) (Finset.mem_univ 0) ![0, 0]
    have hslope : Real.exp ((![(0 : ℝ), 0] : Fin 2 → ℝ) 0 / 1) /
        ∑ j : Fin 2, Real.exp ((![(0 : ℝ), 0] : Fin 2 → ℝ) j / 1) = 1 / 2 := by
      rw [Fin.sum_univ_two]
      norm_num
    rw [hslope] at hd
    rw [heq]
    have hupd0 : Function.update (![(0 : ℝ), 0]) 0 0 = ![0, 0] := by
      funext j; fin_cases j <;> simp
    simpa [hupd0] using hd

/-! ### Multi-Scale Tower Composition (Exact Renormalization) -/

/-- **Tower Composition over Disjoint Blocks (`lse_tower_biUnion`):**
Aggregating nonempty pairwise-disjoint blocks with `lse τ` and then aggregating the block summaries
with `lse τ` equals the flat fine-level `lse τ` identically (exact renormalization consistency). -/
theorem lse_tower_biUnion [DecidableEq ι] {τ : ℝ} (hτ : 0 < τ)
    (K : Finset κ) (B : κ → Finset ι)
    (hdisj : Set.PairwiseDisjoint (K : Set κ) B)
    (hne : ∀ k ∈ K, (B k).Nonempty) (x : ι → ℝ) :
    lse τ K (fun k => lse τ (B k) x) = lse τ (K.biUnion B) x := by
  unfold lse
  congr 2
  calc ∑ k ∈ K, Real.exp (τ * Real.log (∑ i ∈ B k, Real.exp (x i / τ)) / τ)
      = ∑ k ∈ K, ∑ i ∈ B k, Real.exp (x i / τ) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [mul_div_cancel_left₀ _ hτ.ne']
        exact Real.exp_log (Finset.sum_pos (fun i _ => Real.exp_pos _) (hne k hk))
    _ = ∑ i ∈ K.biUnion B, Real.exp (x i / τ) := (Finset.sum_biUnion hdisj).symm

/-- **Tower Composition Along a Surjective Coarse-Graining Map (`lse_tower_fiber`):**
Coarsening via any surjection `proj : ι → κ` preserves `lse τ` identically. -/
theorem lse_tower_fiber [Fintype ι] [Fintype κ] [DecidableEq κ] {τ : ℝ} (hτ : 0 < τ)
    (proj : ι → κ) (hsurj : Function.Surjective proj) (x : ι → ℝ) :
    lse τ Finset.univ (fun k => lse τ (Finset.univ.filter (fun i => proj i = k)) x) =
      lse τ Finset.univ x := by
  classical
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset κ) : Set κ)
      (fun k => Finset.univ.filter (fun i => proj i = k)) := by
    intro k₁ _ k₂ _ hne
    change Disjoint (Finset.univ.filter (fun i => proj i = k₁))
      (Finset.univ.filter (fun i => proj i = k₂))
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    exact hne (hi₁.symm.trans hi₂)
  have hne : ∀ k ∈ (Finset.univ : Finset κ),
      (Finset.univ.filter (fun i => proj i = k)).Nonempty := by
    intro k _
    obtain ⟨i, hi⟩ := hsurj k
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hbi : (Finset.univ : Finset κ).biUnion (fun k => Finset.univ.filter (fun i => proj i = k)) =
      Finset.univ := by
    ext i
    simp
  rw [lse_tower_biUnion hτ Finset.univ _ hdisj hne x, hbi]

/-- **Multi-Depth Tower Consistency (`lse_tower_comp`):**
Two-stage coarse-graining `ι → κ → μ` agrees identically with direct one-stage `ι → μ`. -/
theorem lse_tower_comp [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ]
    {τ : ℝ} (hτ : 0 < τ) (π₁ : ι → κ) (π₂ : κ → μ)
    (h1 : Function.Surjective π₁) (h2 : Function.Surjective π₂) (x : ι → ℝ) :
    lse τ Finset.univ (fun m =>
      lse τ (Finset.univ.filter (fun k => π₂ k = m))
        (fun k => lse τ (Finset.univ.filter (fun i => π₁ i = k)) x)) =
    lse τ Finset.univ (fun m =>
      lse τ (Finset.univ.filter (fun i => π₂ (π₁ i) = m)) x) := by
  rw [lse_tower_fiber hτ π₂ h2, lse_tower_fiber hτ π₁ h1]
  exact (lse_tower_fiber hτ (fun i => π₂ (π₁ i)) (h2.comp h1) x).symm

/-- Base-2 tower composition over disjoint blocks (`lse2_tower_biUnion`). -/
theorem lse2_tower_biUnion [DecidableEq ι] {τ : ℝ} (hτ : 0 < τ)
    (K : Finset κ) (B : κ → Finset ι)
    (hdisj : Set.PairwiseDisjoint (K : Set κ) B)
    (hne : ∀ k ∈ K, (B k).Nonempty) (x : ι → ℝ) :
    lse2 τ K (fun k => lse2 τ (B k) x) = lse2 τ (K.biUnion B) x := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp_rw [lse2_eq_lse_scaled]
  exact lse_tower_biUnion (div_pos hτ hl2) K B hdisj hne x

/-! ### Bridges to `ChartSubmodularity`, `HarderNarasimhanFiltration`, `MultiModalDiffusion`, `LogChartEnclosure` -/

section LibraryBridges

variable {X G : Type*} [Fintype X] [DecidableEq G]

/-- Smooth log-sum-exp chart activation value over subset `I` with baseline floor `base x`,
smoothing `ChartSubmodularity.coverVal`. -/
def smoothCoverVal (τ : ℝ) (base : X → ℝ) (score : G → X → ℝ) (I : Finset G) (x : X) : ℝ :=
  τ * Real.log (Real.exp (base x / τ) + ∑ g ∈ I, Real.exp (score g x / τ))

/-- Smooth weighted activation benefit, smoothing `ChartSubmodularity.activationBenefit`. -/
def smoothActivationBenefit (τ : ℝ) (w base : X → ℝ) (score : G → X → ℝ) (I : Finset G) : ℝ :=
  ∑ x : X, w x * smoothCoverVal τ base score I x

/-- **Smooth Submodularity (`smoothActivationBenefit_submodular`):**
Smoothing `ChartSubmodularity.activationBenefit` by `lse τ` preserves exact diminishing returns
for every `τ > 0` and nonnegative port weights `w x ≥ 0`. -/
theorem smoothActivationBenefit_submodular {τ : ℝ} (hτ : 0 < τ)
    (w base : X → ℝ) (score : G → X → ℝ) (hw : ∀ x, 0 ≤ w x)
    {I J : Finset G} (hIJ : I ⊆ J) (g : G) :
    smoothActivationBenefit τ w base score (insert g J) -
        smoothActivationBenefit τ w base score J ≤
      smoothActivationBenefit τ w base score (insert g I) -
        smoothActivationBenefit τ w base score I := by
  unfold smoothActivationBenefit
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← mul_sub, ← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (hw x)
  unfold smoothCoverVal
  rw [← mul_sub, ← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ hτ.le
  set SI := Real.exp (base x / τ) + ∑ k ∈ I, Real.exp (score k x / τ)
  set SJ := Real.exp (base x / τ) + ∑ k ∈ J, Real.exp (score k x / τ)
  set c := Real.exp (score g x / τ)
  have hSI_pos : 0 < SI := by
    have := Finset.sum_nonneg (s := I) fun k _ => (Real.exp_pos (score k x / τ)).le
    linarith [Real.exp_pos (base x / τ)]
  have hSJ_pos : 0 < SJ := by
    have := Finset.sum_nonneg (s := J) fun k _ => (Real.exp_pos (score k x / τ)).le
    linarith [Real.exp_pos (base x / τ)]
  have hSI_le_SJ : SI ≤ SJ := by
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg hIJ
      (fun k _ _ => (Real.exp_pos (score k x / τ)).le)
    linarith
  by_cases hgJ : g ∈ J
  · rw [Finset.insert_eq_of_mem hgJ, sub_self]
    by_cases hgI : g ∈ I
    · rw [Finset.insert_eq_of_mem hgI, sub_self]
    · rw [Finset.sum_insert hgI]
      have hge : SI ≤ c + SI := by linarith [Real.exp_pos (score g x / τ)]
      have heq : Real.exp (base x / τ) + (c + ∑ k ∈ I, Real.exp (score k x / τ)) = c + SI := by
        ring
      rw [heq]
      linarith [Real.log_le_log hSI_pos hge]
  · have hgI : g ∉ I := fun h => hgJ (hIJ h)
    rw [Finset.sum_insert hgJ, Finset.sum_insert hgI]
    have heqJ : Real.exp (base x / τ) + (c + ∑ k ∈ J, Real.exp (score k x / τ)) = SJ + c := by
      ring
    have heqI : Real.exp (base x / τ) + (c + ∑ k ∈ I, Real.exp (score k x / τ)) = SI + c := by
      ring
    rw [heqJ, heqI]
    rw [← Real.log_div (by positivity : SJ + c ≠ 0) hSJ_pos.ne',
        ← Real.log_div (by positivity : SI + c ≠ 0) hSI_pos.ne']
    refine Real.log_le_log (div_pos (by linarith [Real.exp_pos (score g x / τ)]) hSJ_pos) ?_
    have hc_pos : 0 < c := Real.exp_pos _
    rw [add_div, div_self hSJ_pos.ne', add_div, div_self hSI_pos.ne']
    linarith [div_le_div_of_nonneg_left hc_pos.le hSI_pos hSI_le_SJ]

omit [Fintype X] in
private lemma coverVal_eq_sup'_option (base : X → ℝ) (score : G → X → ℝ) (I : Finset G) (x : X) :
    let S : Finset (Option G) := insert none (I.image some)
    let f : Option G → ℝ := fun o => o.elim (base x) (fun g => score g x)
    coverVal base score I x = S.sup' (Finset.insert_nonempty _ _) f := by
  dsimp only
  induction I using Finset.induction_on with
  | empty =>
      rw [coverVal_empty]
      simp
  | @insert g s hgs ih =>
      rw [coverVal_insert, ih]
      have hset : insert (none : Option G) ((insert g s).image some) =
          insert (some g) (insert none (s.image some)) := by
        ext o
        simp [or_left_comm]
      rw [Finset.sup'_congr (Finset.insert_nonempty _ _) hset (fun _ _ => rfl),
          Finset.sup'_insert (Finset.insert_nonempty _ _)]
      rfl

omit [Fintype X] in
private lemma smoothCoverVal_eq_lse_option (τ : ℝ) (base : X → ℝ) (score : G → X → ℝ)
    (I : Finset G) (x : X) :
    let S : Finset (Option G) := insert none (I.image some)
    let f : Option G → ℝ := fun o => o.elim (base x) (fun g => score g x)
    smoothCoverVal τ base score I x = lse τ S f := by
  dsimp only
  unfold smoothCoverVal lse
  congr 2
  have hnone : (none : Option G) ∉ I.image some := by simp
  rw [Finset.sum_insert hnone, Finset.sum_image (fun a _ b _ h => Option.some.inj h)]
  rfl

/-- **Uniform Approximation of `ChartSubmodularity.activationBenefit`:**
`activationBenefit ≤ smoothActivationBenefit τ ≤ activationBenefit + (∑ x, w x) * τ * log (|I| + 1)`. -/
theorem smoothActivationBenefit_approx {τ : ℝ} (hτ : 0 < τ)
    (w base : X → ℝ) (score : G → X → ℝ) (hw : ∀ x, 0 ≤ w x) (I : Finset G) :
    activationBenefit w base score I ≤ smoothActivationBenefit τ w base score I ∧
    smoothActivationBenefit τ w base score I ≤
      activationBenefit w base score I + (∑ x : X, w x) * (τ * Real.log (I.card + 1 : ℝ)) := by
  have hpt : ∀ x : X,
      coverVal base score I x ≤ smoothCoverVal τ base score I x ∧
      smoothCoverVal τ base score I x ≤
        coverVal base score I x + τ * Real.log (I.card + 1 : ℝ) := by
    intro x
    let S : Finset (Option G) := insert none (I.image some)
    let f : Option G → ℝ := fun o => o.elim (base x) (fun g => score g x)
    have hs := lse_sandwich hτ (Finset.insert_nonempty none (I.image some)) f
    have hcard : S.card = I.card + 1 := by
      have hnone : (none : Option G) ∉ I.image some := by simp
      rw [Finset.card_insert_of_notMem hnone,
          Finset.card_image_of_injective _ (Option.some_injective G)]
    rw [← coverVal_eq_sup'_option base score I x,
        ← smoothCoverVal_eq_lse_option τ base score I x, hcard] at hs
    push_cast at hs
    exact hs
  constructor
  · exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x).1 (hw x)
  · calc ∑ x : X, w x * smoothCoverVal τ base score I x
        ≤ ∑ x : X, w x * (coverVal base score I x + τ * Real.log (I.card + 1 : ℝ)) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x).2 (hw x)
      _ = activationBenefit w base score I + (∑ x : X, w x) * (τ * Real.log (I.card + 1 : ℝ)) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
          rfl

/-- **Smooth Threshold Envelope Convexity (smoothing `ChartSubmodularity.tropicalEnvelope_convex`):**
`Z_τ(t) = lse τ s (fun i => d i - t * sz i)` is convex in the slope `t` for every `τ > 0`. -/
theorem smoothEnvelope_convex {τ : ℝ} (hτ : 0 < τ) (s : Finset ι) (hs : s.Nonempty)
    (d sz : ι → ℝ) (t₁ t₂ α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    let Z := fun t => lse τ s (fun i => d i - t * sz i)
    Z ((1 - α) * t₁ + α * t₂) ≤ (1 - α) * Z t₁ + α * Z t₂ := by
  dsimp only
  have hfun : (fun i => d i - ((1 - α) * t₁ + α * t₂) * sz i) =
      (fun i => (1 - α) * (d i - t₁ * sz i) + α * (d i - t₂ * sz i)) := by
    funext i; ring
  rw [hfun]
  exact lse_convex hτ hs _ _ h0 h1

/-- **Smooth Harder–Narasimhan Bridge (`smoothHN_tendsto_unique_opt`):**
On any finite `HarderNarasimhanLattice α`, when `m` is the unique strict maximizer of `obj t`,
`lse τ univ (obj t)` converges to `obj t m` as `τ → 0⁺`, while `ziv_hn_argmax_exact` selects `m`
from dynamic `ConvergentOracle`s at finite precision. -/
theorem smoothHN_tendsto_unique_opt {α : Type*} [Fintype α] [HarderNarasimhanLattice α]
    (t : ℝ) (m : α) (huniq : ∀ z, z ≠ m → HarderNarasimhanLattice.obj t z < HarderNarasimhanLattice.obj t m)
    (O : ∀ x : α, ConvergentOracle (HarderNarasimhanLattice.obj t x)) :
    Tendsto (fun τ => lse τ (Finset.univ : Finset α) (HarderNarasimhanLattice.obj t))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (HarderNarasimhanLattice.obj t m)) ∧
    ∃ k : ℕ, ∀ z, z ≠ m → ((O z).eval k).hiVal < ((O m).eval k).loVal := by
  have hne : (Finset.univ : Finset α).Nonempty := ⟨m, Finset.mem_univ m⟩
  have hsup : Finset.univ.sup' hne (HarderNarasimhanLattice.obj t) = HarderNarasimhanLattice.obj t m := by
    apply le_antisymm
    · refine Finset.sup'_le hne _ fun z _ => ?_
      by_cases h : z = m
      · subst h; exact le_rfl
      · exact (huniq z h).le
    · exact Finset.le_sup' (HarderNarasimhanLattice.obj t) (Finset.mem_univ m)
  refine ⟨hsup ▸ lse_tendsto_max hne (HarderNarasimhanLattice.obj t),
    HarderNarasimhanLattice.ziv_hn_argmax_exact t m huniq O⟩

/-- **Smooth Multi-Modal Peak Preservation (bridging `MultiModalDiffusion.tropical_max_turn_preserves_peak`):**
For a signal localized in one turn with peak contact `S > 0` among `K ≥ 2` turns (other `K - 1`
turns at `0`), the mean turn contact is diluted to `S / K < S`, whereas `lse τ` preserves full peak
amplitude strictly above `S` (and within `τ * log K` of `S`). -/
theorem smooth_turn_preserves_peak {τ : ℝ} (hτ : 0 < τ) (S K : ℕ) (hS : 0 < S) (hK : 2 ≤ K) :
    let c : Fin K → ℝ := fun t => if t.val = 0 then (S : ℝ) else 0
    ((S : ℝ) / (K : ℝ) < (S : ℝ)) ∧
    ((S : ℝ) < lse τ Finset.univ c) ∧
    (lse τ Finset.univ c ≤ (S : ℝ) + τ * Real.log (K : ℝ)) := by
  dsimp only
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hSpos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hmean : (S : ℝ) / (K : ℝ) < (S : ℝ) := by
    rw [div_lt_iff₀ hKpos]
    have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    nlinarith
  let t0 : Fin K := ⟨0, by omega⟩
  have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨t0, Finset.mem_univ t0⟩
  have hsup : Finset.univ.sup' hne (fun t : Fin K => if t.val = 0 then (S : ℝ) else 0) = (S : ℝ) := by
    apply le_antisymm
    · refine Finset.sup'_le hne _ fun t _ => ?_
      split_ifs <;> linarith
    · have hle := Finset.le_sup' (f := fun t : Fin K => if t.val = 0 then (S : ℝ) else 0)
        (Finset.mem_univ t0)
      change (if t0.val = 0 then (S : ℝ) else 0) ≤ _ at hle
      simpa only [t0, ↓reduceIte] using hle
  have hcard : 2 ≤ (Finset.univ : Finset (Fin K)).card := by simpa using hK
  have hgt := lse_strict_gt_max hτ hne hcard (fun t : Fin K => if t.val = 0 then (S : ℝ) else 0)
  have hle := (lse_sandwich hτ hne (fun t : Fin K => if t.val = 0 then (S : ℝ) else 0)).2
  rw [hsup] at hgt hle
  rw [Finset.card_univ, Fintype.card_fin] at hle
  exact ⟨hmean, hgt, hle⟩

omit [DecidableEq G] in
/-- **Log-Chart Partition Function Identity (bridging `LogChartEnclosure.gcLogScore`):**
`log (gcZ P0 Q) = lse 1 univ (gcLogScore P0 Q)`. -/
theorem log_gcZ_eq_lse [Fintype G] {P0 : X → ℝ} {Q : G → X → ℝ}
    (hP0 : ∀ y, 0 < P0 y) (hQ : ∀ g y, 0 < Q g y) :
    Real.log (gcZ P0 Q) = lse 1 Finset.univ (gcLogScore P0 Q) := by
  unfold gcZ lse
  simp_rw [div_one, exp_gcLogScore_eq_gcWeight hP0 hQ, one_mul]

omit [DecidableEq G] in
/-- The partial derivative of `lse 1 univ z` at `y` equals the exact `gcWave` softmax probability. -/
theorem lse_gcLogScore_deriv_eq_gcWave [Fintype G] [DecidableEq X]
    {P0 : X → ℝ} {Q : G → X → ℝ} (hP0 : ∀ y, 0 < P0 y) (hQ : ∀ g y, 0 < Q g y) (y : X) :
    HasDerivAt
      (fun t => lse 1 Finset.univ (Function.update (gcLogScore P0 Q) y t))
      (gcWave P0 Q y) (gcLogScore P0 Q y) := by
  have hd := lse_coord_hasDerivAt (τ := 1) one_pos (s := (Finset.univ : Finset X))
    (i := y) (Finset.mem_univ y) (gcLogScore P0 Q)
  simp_rw [div_one] at hd
  rwa [← gcWave_eq_logChart_softmax hP0 hQ y] at hd

end LibraryBridges

/-! ### Precision-Weighted `vocation` Compromise Optimality (`GenerativeFlock`) -/

section VocationOptimality

/-- **Unclamped `vocation` Beats Any Ratio Cap in Quadratic Free Energy (`vocation_unclamped_beats_capped`):**
For two coupled organs with true precisions `k₁, k₂ > 0` and distinct preferred states `a₁ ≠ a₂`,
clamping the precision ratio `k₂ / k₁` to any effective ratio `r_eff ∈ [r_lo, r_hi]` strictly raises
joint free energy `organPot k₁ a₁ x + organPot k₂ a₂ x` whenever `k₂ / k₁ ∉ [r_lo, r_hi]`. -/
theorem vocation_unclamped_beats_capped {k₁ k₂ a₁ a₂ r_lo r_hi r_eff : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hne : a₁ ≠ a₂)
    (hrlo : 0 < r_lo) (heff : r_lo ≤ r_eff ∧ r_eff ≤ r_hi)
    (hout : k₂ / k₁ < r_lo ∨ r_hi < k₂ / k₁) :
    let xStar := compromiseState k₁ k₂ a₁ a₂
    let xCap := compromiseState 1 r_eff a₁ a₂
    organPot k₁ a₁ xStar + organPot k₂ a₂ xStar < organPot k₁ a₁ xCap + organPot k₂ a₂ xCap ∧
    (organPot k₁ a₁ xCap + organPot k₂ a₂ xCap) -
        (organPot k₁ a₁ xStar + organPot k₂ a₂ xStar) =
      (1 / 2 : ℝ) * (k₁ + k₂) * (xCap - xStar) ^ 2 := by
  dsimp only
  have h1 := vocation_compromise_optimum hk₁ hk₂ a₁ a₂ (compromiseState k₁ k₂ a₁ a₂)
  have h2 := vocation_compromise_optimum hk₁ hk₂ a₁ a₂ (compromiseState 1 r_eff a₁ a₂)
  have hdiff_eq :
      (organPot k₁ a₁ (compromiseState 1 r_eff a₁ a₂) +
        organPot k₂ a₂ (compromiseState 1 r_eff a₁ a₂)) -
      (organPot k₁ a₁ (compromiseState k₁ k₂ a₁ a₂) +
        organPot k₂ a₂ (compromiseState k₁ k₂ a₁ a₂)) =
      (1 / 2 : ℝ) * (k₁ + k₂) *
        (compromiseState 1 r_eff a₁ a₂ - compromiseState k₁ k₂ a₁ a₂) ^ 2 := by
    linarith
  have hr_ne : r_eff ≠ k₂ / k₁ := by
    rcases hout with hlt | hgt <;> linarith [heff.1, heff.2]
  have hpos_den1 : 0 < 1 + r_eff := by linarith [heff.1]
  have hpos_den2 : 0 < k₁ + k₂ := add_pos hk₁ hk₂
  have hx_ne : compromiseState 1 r_eff a₁ a₂ ≠ compromiseState k₁ k₂ a₁ a₂ := by
    intro heq
    unfold compromiseState at heq
    have hmul : (1 * a₁ + r_eff * a₂) * (k₁ + k₂) = (k₁ * a₁ + k₂ * a₂) * (1 + r_eff) := by
      have := (div_eq_div_iff hpos_den1.ne' hpos_den2.ne').mp heq
      linarith
    have hfac : (r_eff * k₁ - k₂) * (a₂ - a₁) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hr | ha
    · apply hr_ne
      exact (eq_div_iff hk₁.ne').mpr (by linarith)
    · exact hne (by linarith)
  have hsq_pos : 0 < (compromiseState 1 r_eff a₁ a₂ - compromiseState k₁ k₂ a₁ a₂) ^ 2 :=
    sq_pos_of_ne_zero (sub_ne_zero.mpr hx_ne)
  have hgap_pos : 0 < (1 / 2 : ℝ) * (k₁ + k₂) *
      (compromiseState 1 r_eff a₁ a₂ - compromiseState k₁ k₂ a₁ a₂) ^ 2 := by positivity
  exact ⟨by linarith, hdiff_eq⟩

/-- Corollary for the legacy `[0.5, 2.25]` saturation cap: whenever `k₂ / k₁ > 9 / 4`,
removing the cap strictly lowers total free energy. -/
theorem vocation_unclamped_beats_05_225_cap {k₁ k₂ a₁ a₂ r_eff : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hne : a₁ ≠ a₂)
    (heff : (1 / 2 : ℝ) ≤ r_eff ∧ r_eff ≤ 9 / 4) (hgt : (9 / 4 : ℝ) < k₂ / k₁) :
    organPot k₁ a₁ (compromiseState k₁ k₂ a₁ a₂) +
        organPot k₂ a₂ (compromiseState k₁ k₂ a₁ a₂) <
      organPot k₁ a₁ (compromiseState 1 r_eff a₁ a₂) +
        organPot k₂ a₂ (compromiseState 1 r_eff a₁ a₂) :=
  (vocation_unclamped_beats_capped hk₁ hk₂ hne (by norm_num) heff (Or.inr hgt)).1

/-- Corollary for the legacy `4×` saturation cap `[1/4, 4]`: whenever `k₂ / k₁ > 4`,
removing the cap strictly lowers total free energy. -/
theorem vocation_unclamped_beats_4x_cap {k₁ k₂ a₁ a₂ r_eff : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hne : a₁ ≠ a₂)
    (heff : (1 / 4 : ℝ) ≤ r_eff ∧ r_eff ≤ 4) (hgt : (4 : ℝ) < k₂ / k₁) :
    organPot k₁ a₁ (compromiseState k₁ k₂ a₁ a₂) +
        organPot k₂ a₂ (compromiseState k₁ k₂ a₁ a₂) <
      organPot k₁ a₁ (compromiseState 1 r_eff a₁ a₂) +
        organPot k₂ a₂ (compromiseState 1 r_eff a₁ a₂) :=
  (vocation_unclamped_beats_capped hk₁ hk₂ hne (by norm_num) heff (Or.inr hgt)).1

/-- **Multi-Organ Unclamped `vocation` Optimality (`multi_vocation_unclamped_optimal`):**
For any nonempty finite family of coupled organs with unclamped precisions `k g > 0`, the exact
precision-weighted consensus `x* = (∑ g, k g * a g) / (∑ g, k g)` uniquely minimizes total free
energy `∑ g, organPot (k g) (a g) x`. -/
theorem multi_vocation_unclamped_optimal {G : Type*} [Fintype G] [Nonempty G]
    (k a : G → ℝ) (hk : ∀ g, 0 < k g) (x : ℝ) :
    let K := ∑ g, k g
    let xStar := (∑ g, k g * a g) / K
    (∑ g, organPot (k g) (a g) x) =
      (∑ g, organPot (k g) (a g) xStar) + (1 / 2 : ℝ) * K * (x - xStar) ^ 2 := by
  dsimp only
  set K := ∑ g, k g
  set xStar := (∑ g, k g * a g) / K
  have hK_pos : 0 < K := Finset.sum_pos (fun g _ => hk g) Finset.univ_nonempty
  have hcross : ∑ g, k g * (xStar - a g) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hmul : K * xStar = ∑ g, k g * a g := mul_div_cancel₀ _ hK_pos.ne'
    linarith
  have hexp : ∀ g, organPot (k g) (a g) x =
      organPot (k g) (a g) xStar + (x - xStar) * (k g * (xStar - a g)) +
        (1 / 2 : ℝ) * k g * (x - xStar) ^ 2 := by
    intro g; unfold organPot; ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hcross, mul_zero, add_zero]
  congr 1
  rw [← Finset.sum_mul, ← Finset.mul_sum]

/-- **Unclamped Precision Weights Strictly Lower Flock KL Divergence (`flock_unclamped_beats_capped_kl`):**
Whenever clamped weights `w'` shift the consensus away from the true unclamped precision-weighted
consensus `flockMean w p`, total mutual KL divergence rises strictly by `klDiv (flockMean w p) (flockMean w' p) > 0`.
For two organs with distinct distributions `∃ x, p 0 x ≠ p 1 x`, any clamped ratio `r_eff ∈ [r_lo, r_hi]`
strictly increases total KL divergence whenever `w 1 / w 0 ∉ [r_lo, r_hi]`. -/
theorem flock_unclamped_beats_capped_kl {X : Type*} [Fintype X]
    {w₁ w₂ r_lo r_hi r_eff : ℝ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hrlo : 0 < r_lo) (heff : r_lo ≤ r_eff ∧ r_eff ≤ r_hi)
    (hout : w₂ / w₁ < r_lo ∨ r_hi < w₂ / w₁)
    (p : Fin 2 → X → ℝ) (hp : ∀ a x, 0 < p a x) (hp1 : ∀ a, ∑ x, p a x = 1)
    (hdiff : ∃ x, p 0 x ≠ p 1 x) :
    let w : Fin 2 → ℝ := ![w₁ / (w₁ + w₂), w₂ / (w₁ + w₂)]
    let wCap : Fin 2 → ℝ := ![1 / (1 + r_eff), r_eff / (1 + r_eff)]
    flockJSD w p < flockMutualLoss w p (flockMean wCap p) := by
  dsimp only
  set w : Fin 2 → ℝ := ![w₁ / (w₁ + w₂), w₂ / (w₁ + w₂)]
  set wCap : Fin 2 → ℝ := ![1 / (1 + r_eff), r_eff / (1 + r_eff)]
  have hden : 0 < w₁ + w₂ := add_pos hw₁ hw₂
  have hcden : 0 < 1 + r_eff := by linarith [heff.1]
  have hw_pos : ∀ a, 0 < w a := fun a => by
    fin_cases a <;> simp [w] <;> positivity
  have hw_sum : ∑ a, w a = 1 := by
    rw [Fin.sum_univ_two]; simp [w]; field_simp [hden.ne']
  have hwc_pos : ∀ a, 0 < wCap a := fun a => by
    fin_cases a
    · exact div_pos one_pos hcden
    · exact div_pos (lt_of_lt_of_le hrlo heff.1) hcden
  have hwc_sum : ∑ a, wCap a = 1 := by
    rw [Fin.sum_univ_two]; simp [wCap]; field_simp [hcden.ne']
  have hq_pos : ∀ x, 0 < flockMean wCap p x := flockMean_pos hwc_pos hp
  have hq_sum : ∑ x, flockMean wCap p x = 1 := sum_flockMean_eq_one hwc_sum hp1
  have hmin := flock_consensus_minimizes_loss hw_pos hw_sum hp hp1 hq_pos hq_sum
  refine lt_of_le_of_ne hmin.1 ?_
  intro heq
  have hall := hmin.2.mp heq.symm
  obtain ⟨x, hx⟩ := hdiff
  have hmx := hall x
  unfold flockMean at hmx
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at hmx
  simp only [w, wCap, Matrix.cons_val_zero, Matrix.cons_val_one] at hmx
  have hfac : (w₁ / (w₁ + w₂) - 1 / (1 + r_eff)) * (p 0 x - p 1 x) = 0 := by
    have hs1 : w₁ / (w₁ + w₂) + w₂ / (w₁ + w₂) = 1 := by field_simp [hden.ne']
    have hs2 : 1 / (1 + r_eff) + r_eff / (1 + r_eff) = 1 := by field_simp [hcden.ne']
    linear_combination hmx - p 1 x * hs1 + p 1 x * hs2
  rcases mul_eq_zero.mp hfac with hw_eq | hp_eq
  · have hdiv : w₁ / (w₁ + w₂) = 1 / (1 + r_eff) := by linarith
    have hmul : w₁ * (1 + r_eff) = w₁ + w₂ := by
      have := (div_eq_div_iff hden.ne' hcden.ne').mp hdiv
      linarith
    have hr : r_eff = w₂ / w₁ := (eq_div_iff hw₁.ne').mpr (by linarith)
    rcases hout with hlt | hgt <;> linarith [heff.1, heff.2]
  · exact hx (by linarith)

end VocationOptimality

end SmoothLSE

/-! ## Section 2. Shrinking-in-Current-Grain Ziv Accumulator -/

section ZivAccumulator

/-! ### Closing `Holonics.HNN.LatticeDeposit.Rebase`'s `u₀` Drift Gap -/

/-- **Diagnosis of the `LatticeDeposit/Rebase.lean` `u₀` Drift Gap:**
After `j` refinement levels above founding lattice `L₀`, the founding-unit half-cap
`unit L₀ / 2` from `history_within_founding_unit` equals `2^j / 2` current units — growing
exponentially with every refinement. -/
theorem rebase_founding_drift_grows_in_current_grain (L₀ j : ℕ) :
    (Holonics.HNN.LatticeDeposit.unit L₀ / 2) /
      Holonics.HNN.LatticeDeposit.unit (L₀ + j) = (2 : ℚ) ^ j / 2 := by
  have hu : Holonics.HNN.LatticeDeposit.unit (L₀ + j) ≠ 0 :=
    (Holonics.HNN.LatticeDeposit.unit_pos (L₀ + j)).ne'
  rw [Holonics.HNN.LatticeDeposit.unit_eq_pow_mul L₀ j]
  field_simp [hu]

/-! ### Outward Dyadic Ordering (`src/number/typed.h:EncOrder`) -/

/-- Outward interval ordering matching `src/number/typed.h:EncOrder` (`ENC_BELOW`/`ENC_OVERLAP`/`ENC_ABOVE`). -/
inductive EncOrder where
  | ENC_LT
  | ENC_OVERLAP
  | ENC_GT
  deriving DecidableEq, Repr

/-- Compare two `DyadicEnclosure`s without pretending overlap is equality. -/
def dyadicEncOrder (a b : DyadicEnclosure) : EncOrder :=
  if a.hiVal < b.loVal then .ENC_LT
  else if b.hiVal < a.loVal then .ENC_GT
  else .ENC_OVERLAP

/-- Integer-scaled comparison matching `src/number/typed.h:dyadic64_order` and
`src/number/chart.c:signed_dyadic_order` (zero floats). -/
def dyadicEncOrderScaled (a b : DyadicEnclosure) : EncOrder :=
  let gmax := max a.grain b.grain
  let da := gmax - a.grain
  let db := gmax - b.grain
  let alo : ℤ := a.lo * (2 : ℤ) ^ da
  let ahi : ℤ := a.hi * (2 : ℤ) ^ da
  let blo : ℤ := b.lo * (2 : ℤ) ^ db
  let bhi : ℤ := b.hi * (2 : ℤ) ^ db
  if ahi < blo then .ENC_LT
  else if alo > bhi then .ENC_GT
  else .ENC_OVERLAP

private lemma scale_val_eq (n : ℤ) (g gmax : ℕ) (h : g ≤ gmax) :
    ((n * (2 : ℤ) ^ (gmax - g) : ℤ) : ℝ) * (2 : ℝ) ^ (-(gmax : ℤ)) =
      (n : ℝ) * (2 : ℝ) ^ (-(g : ℤ)) := by
  push_cast
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hsplit : (2 : ℝ) ^ (gmax - g) * (2 : ℝ) ^ (-(gmax : ℤ)) = (2 : ℝ) ^ (-(g : ℤ)) := by
    rw [← zpow_natCast (2 : ℝ) (gmax - g), ← zpow_add₀ h2.ne']
    congr 1
    omega
  rw [mul_assoc, hsplit]

/-- Integer-scaled `dyadicEncOrderScaled` agrees identically with real-valued `dyadicEncOrder`. -/
theorem dyadicEncOrderScaled_eq (a b : DyadicEnclosure) :
    dyadicEncOrderScaled a b = dyadicEncOrder a b := by
  unfold dyadicEncOrderScaled dyadicEncOrder DyadicEnclosure.loVal DyadicEnclosure.hiVal
  set gmax := max a.grain b.grain
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (-(gmax : ℤ)) := zpow_pos (by norm_num) _
  have hlt1 : (a.hi * (2 : ℤ) ^ (gmax - a.grain) < b.lo * (2 : ℤ) ^ (gmax - b.grain)) ↔
      (a.hi : ℝ) * (2 : ℝ) ^ (-(a.grain : ℤ)) < (b.lo : ℝ) * (2 : ℝ) ^ (-(b.grain : ℤ)) := by
    rw [← scale_val_eq a.hi a.grain gmax (le_max_left _ _),
        ← scale_val_eq b.lo b.grain gmax (le_max_right _ _)]
    constructor
    · intro h
      exact mul_lt_mul_of_pos_right (by exact_mod_cast h) hpow
    · intro h
      exact_mod_cast lt_of_mul_lt_mul_right h hpow.le
  have hlt2 : (a.lo * (2 : ℤ) ^ (gmax - a.grain) > b.hi * (2 : ℤ) ^ (gmax - b.grain)) ↔
      (b.hi : ℝ) * (2 : ℝ) ^ (-(b.grain : ℤ)) < (a.lo : ℝ) * (2 : ℝ) ^ (-(a.grain : ℤ)) := by
    rw [← scale_val_eq a.lo a.grain gmax (le_max_left _ _),
        ← scale_val_eq b.hi b.grain gmax (le_max_right _ _)]
    constructor
    · intro h
      exact mul_lt_mul_of_pos_right (by exact_mod_cast h) hpow
    · intro h
      exact_mod_cast lt_of_mul_lt_mul_right h hpow.le
  simp only [hlt1, hlt2]

/-- **Soundness of `dyadicEncOrder` (`dyadicEncOrder_sound`):**
`ENC_LT` certifies `x < y`, `ENC_GT` certifies `y < x`, and `ENC_OVERLAP` certifies
`|x - y| ≤ a.width + b.width`. -/
theorem dyadicEncOrder_sound {x y : ℝ} {a b : DyadicEnclosure}
    (ha : a.mem x) (hb : b.mem y) :
    match dyadicEncOrder a b with
    | .ENC_LT => x < y
    | .ENC_GT => y < x
    | .ENC_OVERLAP => |x - y| ≤ a.width + b.width := by
  unfold dyadicEncOrder
  split_ifs with h1 h2
  · linarith [ha.2, hb.1]
  · linarith [hb.2, ha.1]
  · unfold DyadicEnclosure.width
    exact abs_le.mpr ⟨by linarith [ha.1, hb.2, ha.2, hb.1], by linarith [ha.2, hb.1, ha.1, hb.2]⟩

/-! ### Fast-Path 1-ULP Base-2 Tail Cutoff (`src/number/chart.h:chart64_log2_add_tail`) -/

/-- **Certified Base-2 Tail Cutoff (`log2Add_tail_certificate`):**
Matching `src/number/chart.h:9-11`: whenever `g + 1 ≤ |a - b|`,
`max a b < log2Add a b < max a b + 2^(-g)`, certifying a 1-ULP enclosure with zero
`exp`/`log` evaluation. -/
theorem log2Add_tail_certificate (g : ℕ) {a b : ℝ} (hd : (g : ℝ) + 1 ≤ |a - b|) :
    max a b < log2Add a b ∧ log2Add a b < max a b + (2 : ℝ) ^ (-(g : ℤ)) := by
  unfold log2Add
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have h2gt1 : (1 : ℝ) < 2 := by norm_num
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos h2gt1
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-|a - b|) := Real.rpow_pos_of_pos h2pos _
  constructor
  · have hpos : 0 < Real.logb 2 (1 + (2 : ℝ) ^ (-|a - b|)) :=
      Real.logb_pos h2gt1 (by linarith)
    linarith
  · have hlog_le : Real.log (1 + (2 : ℝ) ^ (-|a - b|)) ≤ (2 : ℝ) ^ (-|a - b|) := by
      have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (2 : ℝ) ^ (-|a - b|))
      linarith
    have hlogb_le : Real.logb 2 (1 + (2 : ℝ) ^ (-|a - b|)) ≤
        (2 : ℝ) ^ (-|a - b|) / Real.log 2 :=
      div_le_div_of_nonneg_right hlog_le hlog2_pos.le
    have hpow_le : (2 : ℝ) ^ (-|a - b|) ≤ (2 : ℝ) ^ (-(g : ℤ)) / 2 := by
      have h1 : (2 : ℝ) ^ (-|a - b|) ≤ (2 : ℝ) ^ (-((g : ℝ) + 1)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h2 : (2 : ℝ) ^ (-((g : ℝ) + 1)) = (2 : ℝ) ^ (-(g : ℤ)) / 2 := by
        calc (2 : ℝ) ^ (-((g : ℝ) + 1))
            = (2 : ℝ) ^ ((-(g : ℤ) : ℤ) : ℝ) * (2 : ℝ) ^ ((-1 : ℤ) : ℝ) := by
              rw [← Real.rpow_add h2pos]; congr 1; push_cast; ring
          _ = (2 : ℝ) ^ (-(g : ℤ)) / 2 := by
              rw [Real.rpow_intCast, Real.rpow_intCast]
              norm_num
              ring
      rwa [h2] at h1
    have h2log2_gt1 : (1 : ℝ) < 2 * Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    have hlt : (2 : ℝ) ^ (-(g : ℤ)) / (2 * Real.log 2) < (2 : ℝ) ^ (-(g : ℤ)) := by
      have hgp : (0 : ℝ) < (2 : ℝ) ^ (-(g : ℤ)) := zpow_pos h2pos _
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    have hchain : Real.logb 2 (1 + (2 : ℝ) ^ (-|a - b|)) < (2 : ℝ) ^ (-(g : ℤ)) := by
      calc Real.logb 2 (1 + (2 : ℝ) ^ (-|a - b|))
          ≤ (2 : ℝ) ^ (-|a - b|) / Real.log 2 := hlogb_le
        _ ≤ ((2 : ℝ) ^ (-(g : ℤ)) / 2) / Real.log 2 :=
            div_le_div_of_nonneg_right hpow_le hlog2_pos.le
        _ = (2 : ℝ) ^ (-(g : ℤ)) / (2 * Real.log 2) := by ring
        _ < (2 : ℝ) ^ (-(g : ℤ)) := hlt
    linarith

/-- Outward 1-ULP tail-cutoff enclosure matching `src/number/chart.h:chart64_log2_add_tail`
(`lo = ⌊2^g * lead.loVal⌋`, `hi = ⌈2^g * lead.hiVal⌉ + 1` at grain `g`). -/
def encLog2AddTail (lead : DyadicEnclosure) (g : ℕ) : DyadicEnclosure where
  lo := ⌊(2 : ℝ) ^ g * lead.loVal⌋
  hi := ⌈(2 : ℝ) ^ g * lead.hiVal⌉ + 1
  grain := g
  hle := by
    have hbase := (DyadicEnclosure.roundOut lead.loVal lead.hiVal lead.loVal_le_hiVal g).hle
    dsimp [DyadicEnclosure.roundOut] at hbase
    omega

/-- **Soundness of `chart64_log2_add_tail` (`a_leads` branch):**
When `Eb.hiVal + (g + 1) ≤ Ea.loVal`, `encLog2AddTail Ea g` rigorously encloses `log2Add a b`. -/
theorem encLog2AddTail_sound {a b : ℝ} {Ea Eb : DyadicEnclosure} (g : ℕ)
    (ha : Ea.mem a) (hb : Eb.mem b) (hgap : Eb.hiVal + ((g : ℝ) + 1) ≤ Ea.loVal) :
    (encLog2AddTail Ea g).mem (log2Add a b) := by
  have hba : b ≤ a := by linarith [ha.1, hb.2]
  have hd : (g : ℝ) + 1 ≤ |a - b| := by
    rw [abs_of_nonneg (sub_nonneg.mpr hba)]
    linarith [ha.1, hb.2]
  have hcert := log2Add_tail_certificate g hd
  rw [max_eq_left hba] at hcert
  have hround := DyadicEnclosure.roundOut_sound ha.1 ha.2 g
  have hpow : (0 : ℝ) < (2 : ℝ) ^ g := pow_pos (by norm_num) g
  have hinv : (0 : ℝ) < (2 : ℝ) ^ (-(g : ℤ)) := zpow_pos (by norm_num) _
  constructor
  · change (DyadicEnclosure.roundOut Ea.loVal Ea.hiVal Ea.loVal_le_hiVal g).loVal ≤ log2Add a b
    linarith [hround.1, hcert.1]
  · change ((⌈(2 : ℝ) ^ g * Ea.hiVal⌉ + 1 : ℤ) : ℝ) * (2 : ℝ) ^ (-(g : ℤ)) ≥ log2Add a b
    push_cast
    rw [add_mul, one_mul]
    have hhi : (DyadicEnclosure.roundOut Ea.loVal Ea.hiVal Ea.loVal_le_hiVal g).hiVal =
        (⌈(2 : ℝ) ^ g * Ea.hiVal⌉ : ℝ) * (2 : ℝ) ^ (-(g : ℤ)) := rfl
    linarith [hround.2, hcert.2, hhi]

/-- Symmetric `b_leads` branch of `chart64_log2_add_tail`. -/
theorem encLog2AddTail_symm_sound {a b : ℝ} {Ea Eb : DyadicEnclosure} (g : ℕ)
    (ha : Ea.mem a) (hb : Eb.mem b) (hgap : Ea.hiVal + ((g : ℝ) + 1) ≤ Eb.loVal) :
    (encLog2AddTail Eb g).mem (log2Add a b) := by
  have hcomm : log2Add a b = log2Add b a := by
    unfold log2Add; rw [max_comm, abs_sub_comm]
  rw [hcomm]
  exact encLog2AddTail_sound g hb ha hgap

private lemma roundOut_width_le {l u : ℝ} (hlu : l ≤ u) (g : ℕ) :
    (DyadicEnclosure.roundOut l u hlu g).width ≤ (u - l) + 2 * (2 : ℝ) ^ (-(g : ℤ)) := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ g := pow_pos (by norm_num) g
  have hinv : (0 : ℝ) < (2 : ℝ) ^ (-(g : ℤ)) := zpow_pos (by norm_num) _
  have hfl : (2 : ℝ) ^ g * l - 1 ≤ (⌊(2 : ℝ) ^ g * l⌋ : ℝ) := by
    linarith [Int.lt_floor_add_one ((2 : ℝ) ^ g * l)]
  have hce : (⌈(2 : ℝ) ^ g * u⌉ : ℝ) ≤ (2 : ℝ) ^ g * u + 1 := by
    linarith [Int.ceil_lt_add_one ((2 : ℝ) ^ g * u)]
  unfold DyadicEnclosure.width DyadicEnclosure.hiVal DyadicEnclosure.loVal DyadicEnclosure.roundOut
  dsimp only
  have hsub : (⌈(2 : ℝ) ^ g * u⌉ : ℝ) - (⌊(2 : ℝ) ^ g * l⌋ : ℝ) ≤
      (2 : ℝ) ^ g * (u - l) + 2 := by linarith
  calc (⌈(2 : ℝ) ^ g * u⌉ : ℝ) * (2 : ℝ) ^ (-(g : ℤ)) -
          (⌊(2 : ℝ) ^ g * l⌋ : ℝ) * (2 : ℝ) ^ (-(g : ℤ))
      = ((⌈(2 : ℝ) ^ g * u⌉ : ℝ) - (⌊(2 : ℝ) ^ g * l⌋ : ℝ)) * (2 : ℝ) ^ (-(g : ℤ)) := by ring
    _ ≤ ((2 : ℝ) ^ g * (u - l) + 2) * (2 : ℝ) ^ (-(g : ℤ)) :=
        mul_le_mul_of_nonneg_right hsub hinv.le
    _ = (u - l) + 2 * (2 : ℝ) ^ (-(g : ℤ)) := by
        rw [add_mul, zpow_neg, zpow_natCast]
        field_simp [hpow.ne']

/-- Width bound for `encLog2AddTail`: adds at most 3 ULPs at grain `g`. -/
theorem encLog2AddTail_width_le (lead : DyadicEnclosure) (g : ℕ) :
    (encLog2AddTail lead g).width ≤ lead.width + 3 * (2 : ℝ) ^ (-(g : ℤ)) := by
  have hr := roundOut_width_le lead.loVal_le_hiVal g
  have heq : (encLog2AddTail lead g).width =
      (DyadicEnclosure.roundOut lead.loVal lead.hiVal lead.loVal_le_hiVal g).width +
        (2 : ℝ) ^ (-(g : ℤ)) := by
    unfold encLog2AddTail DyadicEnclosure.width DyadicEnclosure.hiVal DyadicEnclosure.loVal
      DyadicEnclosure.roundOut
    dsimp only
    push_cast
    ring
  unfold DyadicEnclosure.width at hr heq ⊢
  linarith

/-! ### Common-Mode Offset Subtraction and `T`-Deposit Enclosure Accumulator -/

/-- Exact zero enclosure at grain `g`. -/
def encZero (g : ℕ) : DyadicEnclosure where
  lo := 0
  hi := 0
  grain := g
  hle := le_rfl

lemma encZero_sound (g : ℕ) : (encZero g).mem 0 := by
  constructor <;> simp [encZero, DyadicEnclosure.loVal, DyadicEnclosure.hiVal]

lemma encZero_width (g : ℕ) : (encZero g).width = 0 := by
  simp [encZero, DyadicEnclosure.width, DyadicEnclosure.loVal, DyadicEnclosure.hiVal]

/-- Width bound for `LogChartEnclosure.encAdd`. -/
theorem encAdd_width_le (Ea Eb : DyadicEnclosure) (g : ℕ) :
    (encAdd Ea Eb g).width ≤ Ea.width + Eb.width + 2 * (2 : ℝ) ^ (-(g : ℤ)) := by
  have h := roundOut_width_le (add_le_add Ea.loVal_le_hiVal Eb.loVal_le_hiVal) g
  unfold encAdd
  unfold DyadicEnclosure.width at h ⊢
  linarith

/-- Outward-rounded enclosure sum over a list of `T` deposit enclosures at target grain `g`. -/
def encListSum (es : List DyadicEnclosure) (g : ℕ) : DyadicEnclosure :=
  es.foldr (fun e acc => encAdd e acc g) (encZero g)

/-- Soundness of `encListSum`: encloses the exact sum of the underlying real deposits. -/
theorem encListSum_sound : ∀ {xs : List ℝ} {es : List DyadicEnclosure} (g : ℕ),
    List.Forall₂ (fun x e => e.mem x) xs es →
    (encListSum es g).mem xs.sum
  | [], [], g, _ => encZero_sound g
  | _ :: _, _ :: _, g, .cons h head => by
      simp only [encListSum, List.foldr_cons, List.sum_cons]
      exact encAdd_sound h (encListSum_sound g head) g

/-- Width bound of `encListSum`: `T` deposits of width `≤ B * 2^(-g)` accumulate to width
`≤ T * (B + 2) * 2^(-g)` in the current grain `g` (zero founding-grain carryover!). -/
theorem encListSum_width_le (es : List DyadicEnclosure) (g : ℕ) {B : ℝ}
    (hB : ∀ e ∈ es, e.width ≤ B * (2 : ℝ) ^ (-(g : ℤ))) :
    (encListSum es g).width ≤ (es.length : ℝ) * (B + 2) * (2 : ℝ) ^ (-(g : ℤ)) := by
  induction es with
  | nil =>
      simp [encListSum, encZero_width]
  | cons e rest ih =>
      have he := hB e List.mem_cons_self
      have hrest := ih (fun e' he' => hB e' (List.mem_cons_of_mem e he'))
      have hadd := encAdd_width_le e (encListSum rest g) g
      change (encAdd e (encListSum rest g) g).width ≤
        ((rest.length + 1 : ℕ) : ℝ) * (B + 2) * (2 : ℝ) ^ (-(g : ℤ))
      push_cast
      linarith

/-- Subtracting a common-mode offset `c` shifts `∑ d_t` by `T * c` exactly while leaving every
softmax probability identically unchanged. -/
theorem softmax_common_mode_invariant {ι : Type*} [Fintype ι] [Nonempty ι] (z : ι → ℝ) (c : ℝ) (y : ι) :
    Real.exp (z y - c) / ∑ x, Real.exp (z x - c) =
      Real.exp (z y) / ∑ x, Real.exp (z x) := by
  have hfac : ∀ x, Real.exp (z x - c) = Real.exp (z x) * Real.exp (-c) := fun x => by
    rw [sub_eq_add_neg, Real.exp_add]
  simp_rw [hfac, ← Finset.sum_mul]
  exact mul_div_mul_right _ _ (Real.exp_pos (-c)).ne'

/-- Common-mode-subtracted outward deposit accumulator: centers each deposit `d_t` by `c`
before accumulating at grain `g`. -/
def encAccumCentered (cEnc : DyadicEnclosure) (es : List DyadicEnclosure) (g : ℕ) :
    DyadicEnclosure :=
  encListSum (es.map (fun e => encSub e cEnc g)) g

/-- Soundness of `encAccumCentered`: encloses `∑ (d_t - c)` identically. -/
theorem encAccumCentered_sound {xs : List ℝ} {es : List DyadicEnclosure}
    {c : ℝ} {cEnc : DyadicEnclosure} (hc : cEnc.mem c) (g : ℕ)
    (h : List.Forall₂ (fun x e => e.mem x) xs es) :
    (encAccumCentered cEnc es g).mem (xs.map (fun x => x - c)).sum := by
  unfold encAccumCentered
  refine encListSum_sound g ?_
  induction h with
  | nil => exact .nil
  | cons hx _ ih => exact .cons (encSub_sound hx hc g) ih

/-- Width bound of `encAccumCentered`: depends only on deposit count `T`, individual widths,
and current grain `g` — completely independent of the common-mode offset magnitude `|c|`. -/
theorem encAccumCentered_width_le (cEnc : DyadicEnclosure) (es : List DyadicEnclosure)
    (g : ℕ) {B Bc : ℝ}
    (hB : ∀ e ∈ es, e.width ≤ B * (2 : ℝ) ^ (-(g : ℤ)))
    (hBc : cEnc.width ≤ Bc * (2 : ℝ) ^ (-(g : ℤ))) :
    (encAccumCentered cEnc es g).width ≤
      (es.length : ℝ) * (B + Bc + 4) * (2 : ℝ) ^ (-(g : ℤ)) := by
  unfold encAccumCentered
  have hmap : ∀ e' ∈ es.map (fun e => encSub e cEnc g),
      e'.width ≤ (B + Bc + 2) * (2 : ℝ) ^ (-(g : ℤ)) := by
    intro e' he'
    rcases List.mem_map.mp he' with ⟨e, he, rfl⟩
    unfold encSub
    have hneg : (encNeg cEnc).width = cEnc.width := by
      unfold encNeg DyadicEnclosure.width DyadicEnclosure.loVal DyadicEnclosure.hiVal
      push_cast; ring
    have hadd := encAdd_width_le e (encNeg cEnc) g
    rw [hneg] at hadd
    linarith [hB e he, hBc]
  have h := encListSum_width_le (es.map (fun e => encSub e cEnc g)) g hmap
  simp only [List.length_map] at h
  linarith

/-! ### Ziv-Doubling Schedule `g_k = g₀ * 2^k` and Closure of `u₀` Drift -/

/-- Iterative Ziv-doubling precision schedule `g_k = g₀ * 2^k` (`g₀ ≥ 1`). -/
def zivGrain (g₀ k : ℕ) : ℕ := g₀ * 2 ^ k

theorem zivGrain_pos {g₀ : ℕ} (hg₀ : 1 ≤ g₀) (k : ℕ) : 1 ≤ zivGrain g₀ k := by
  unfold zivGrain
  exact Nat.mul_pos hg₀ (Nat.two_pow_pos k)

theorem zivGrain_ge_step {g₀ : ℕ} (hg₀ : 1 ≤ g₀) (k : ℕ) : k ≤ zivGrain g₀ k := by
  unfold zivGrain
  calc k ≤ 2 ^ k := (Nat.lt_two_pow_self (n := k)).le
    _ = 1 * 2 ^ k := (one_mul _).symm
    _ ≤ g₀ * 2 ^ k := Nat.mul_le_mul_right _ hg₀

theorem two_zpow_neg_zivGrain_tendsto_zero {g₀ : ℕ} (hg₀ : 1 ≤ g₀) :
    Tendsto (fun k => (2 : ℝ) ^ (-(zivGrain g₀ k : ℤ))) atTop (nhds 0) := by
  have hge : Tendsto (fun k => ((2 : ℝ)⁻¹) ^ k) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine squeeze_zero (fun k => (zpow_pos (by norm_num : (0 : ℝ) < 2) _).le) ?_ hge
  intro k
  have hk : (k : ℤ) ≤ (zivGrain g₀ k : ℤ) := by exact_mod_cast zivGrain_ge_step hg₀ k
  rw [inv_pow, ← zpow_natCast (2 : ℝ) k, ← zpow_neg]
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

/-- A shrinking-in-current-grain Ziv accumulator for `x : ℝ` with doubling schedule `g_k = g₀ * 2^k`
and uniform relative width constant `C ≥ 0` in the current grain: `width(g_k) ≤ C * 2^(-g_k)`. -/
structure ZivAccumulator (x : ℝ) (g₀ : ℕ) where
  hg₀ : 1 ≤ g₀
  C : ℝ
  hC : 0 ≤ C
  eval : ℕ → DyadicEnclosure
  sound : ∀ k, (eval k).mem x
  width_bound : ∀ k, (eval k).width ≤ C * (2 : ℝ) ^ (-(zivGrain g₀ k : ℤ))

/-- Enclosure widths of any `ZivAccumulator` shrink strictly to `0`. -/
theorem ZivAccumulator.width_tendsto_zero {x : ℝ} {g₀ : ℕ} (acc : ZivAccumulator x g₀) :
    Tendsto (fun k => (acc.eval k).width) atTop (nhds 0) := by
  refine squeeze_zero (fun k => (acc.eval k).width_nonneg) acc.width_bound ?_
  have h := (two_zpow_neg_zivGrain_tendsto_zero acc.hg₀).const_mul acc.C
  simpa only [mul_zero] using h

/-- Every `ZivAccumulator` induces a `DynamicPrecision.ConvergentOracle`, plugging directly into
`ziv_orders_pair`, `ziv_argmax_exact`, and `HarderNarasimhanFiltration.ziv_hn_argmax_exact`. -/
def ZivAccumulator.toConvergentOracle {x : ℝ} {g₀ : ℕ} (acc : ZivAccumulator x g₀) :
    ConvergentOracle x where
  eval := acc.eval
  sound := acc.sound
  shrink := acc.width_tendsto_zero

/-- Canonical `ZivAccumulator` built by evaluating `T` deposit oracles (each with width
`≤ B * 2^(-g)`) at the doubled grain `g_k = g₀ * 2^k`, with constant `C = T * (B + 2)`. -/
def ZivAccumulator.ofDeposits {xs : List ℝ} {g₀ : ℕ} (hg₀ : 1 ≤ g₀) (B : ℝ) (hB : 0 ≤ B)
    (evals : ℕ → List DyadicEnclosure)
    (hlen : ∀ k, (evals k).length = xs.length)
    (hsound : ∀ k, List.Forall₂ (fun x e => e.mem x) xs (evals k))
    (hwidth : ∀ k, ∀ e ∈ evals k, e.width ≤ B * (2 : ℝ) ^ (-(zivGrain g₀ k : ℤ))) :
    ZivAccumulator xs.sum g₀ where
  hg₀ := hg₀
  C := (xs.length : ℝ) * (B + 2)
  hC := by positivity
  eval k := encListSum (evals k) (zivGrain g₀ k)
  sound k := encListSum_sound (zivGrain g₀ k) (hsound k)
  width_bound k := by
    have h := encListSum_width_le (evals k) (zivGrain g₀ k) (hwidth k)
    rwa [hlen k] at h

/-- **Closing `LatticeDeposit/Rebase.lean`'s `u₀` Drift Gap (`zivAccum_closes_u0_drift`):**
For ANY fixed founding unit `u₀ = LatticeDeposit.unit L₀` and ANY positive separation scale `δ > 0`,
there exists a finite Ziv doubling step `k` where:
1. the enclosure width is strictly below `δ`,
2. the enclosure width is strictly below the founding-unit half-cap `u₀ / 2`, and
3. measured in the current grain `2^(-zivGrain g₀ k)`, the relative error stays uniformly `≤ C`
   (unlike `rebase_founding_drift_grows_in_current_grain`, which diverges as `2^j / 2`). -/
theorem zivAccum_closes_u0_drift {x : ℝ} {g₀ : ℕ} (acc : ZivAccumulator x g₀)
    (L₀ : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (∀ k, (acc.eval k).width / (2 : ℝ) ^ (-(zivGrain g₀ k : ℤ)) ≤ acc.C) ∧
    ∃ k : ℕ,
      (acc.eval k).width < δ ∧
      (acc.eval k).width < (Holonics.HNN.LatticeDeposit.unit L₀ : ℝ) / 2 := by
  refine ⟨fun k => ?_, ?_⟩
  · have hp : (0 : ℝ) < (2 : ℝ) ^ (-(zivGrain g₀ k : ℤ)) := zpow_pos (by norm_num) _
    exact (div_le_iff₀ hp).mpr (acc.width_bound k)
  · have hu₀ : (0 : ℝ) < (Holonics.HNN.LatticeDeposit.unit L₀ : ℝ) / 2 := by
      have : (0 : ℚ) < Holonics.HNN.LatticeDeposit.unit L₀ := Holonics.HNN.LatticeDeposit.unit_pos L₀
      have : (0 : ℝ) < (Holonics.HNN.LatticeDeposit.unit L₀ : ℝ) := by exact_mod_cast this
      linarith
    have hmin_pos : 0 < min δ ((Holonics.HNN.LatticeDeposit.unit L₀ : ℝ) / 2) :=
      lt_min hδ hu₀
    rcases Metric.tendsto_atTop.mp acc.width_tendsto_zero _ hmin_pos with ⟨k, hk⟩
    have hd := hk k le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (acc.eval k).width_nonneg] at hd
    exact ⟨k, (lt_min_iff.mp hd).1, (lt_min_iff.mp hd).2⟩

/-! ### Finite-Budget Ziv Ordering Loop (`src/number/chart.c:chart_ziv_order`) -/

/-- Iterative Ziv doubling comparison matching `src/number/chart.c:chart_ziv_order`:
starts at `g₀`, doubles grain `g_k = g₀ * 2^k` only on `ENC_OVERLAP`, halts at the first
separating step or honestly returns `ENC_OVERLAP` at budget `maxSteps` (`max_g = g₀ * 2^maxSteps`). -/
def zivOrderSteps (evalA evalB : ℕ → DyadicEnclosure) (g₀ : ℕ) : ℕ → EncOrder × ℕ
  | 0 => (dyadicEncOrder (evalA 0) (evalB 0), zivGrain g₀ 0)
  | n + 1 =>
      match zivOrderSteps evalA evalB g₀ n with
      | (.ENC_OVERLAP, _) =>
          (dyadicEncOrder (evalA (n + 1)) (evalB (n + 1)), zivGrain g₀ (n + 1))
      | res => res

/-- The grain used by `zivOrderSteps` stays bounded between `g₀` and `g₀ * 2^maxSteps`. -/
theorem zivOrderSteps_grain_bounds (evalA evalB : ℕ → DyadicEnclosure) (g₀ maxSteps : ℕ) :
    g₀ ≤ (zivOrderSteps evalA evalB g₀ maxSteps).2 ∧
    (zivOrderSteps evalA evalB g₀ maxSteps).2 ≤ zivGrain g₀ maxSteps := by
  induction maxSteps with
  | zero =>
      simp [zivOrderSteps, zivGrain]
  | succ n ih =>
      unfold zivOrderSteps
      cases h : zivOrderSteps evalA evalB g₀ n with
      | mk ord g =>
          rw [h] at ih
          cases ord with
          | ENC_OVERLAP =>
              dsimp only
              constructor
              · exact Nat.le_mul_of_pos_right g₀ (Nat.two_pow_pos (n + 1))
              · exact le_rfl
          | ENC_LT =>
              dsimp only
              refine ⟨ih.1, ih.2.trans ?_⟩
              unfold zivGrain
              exact Nat.mul_le_mul_left g₀ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n))
          | ENC_GT =>
              dsimp only
              refine ⟨ih.1, ih.2.trans ?_⟩
              unfold zivGrain
              exact Nat.mul_le_mul_left g₀ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n))

/-- **Soundness of `zivOrderSteps` (`zivOrderSteps_sound`):**
Never lies: `ENC_LT → x < y`, `ENC_GT → y < x`, and `ENC_OVERLAP → |x - y| ≤ w_a + w_b`
at the maximum grain `maxSteps`. -/
theorem zivOrderSteps_sound {x y : ℝ} (evalA evalB : ℕ → DyadicEnclosure) (g₀ maxSteps : ℕ)
    (hA : ∀ k, (evalA k).mem x) (hB : ∀ k, (evalB k).mem y) :
    match (zivOrderSteps evalA evalB g₀ maxSteps).1 with
    | .ENC_LT => x < y
    | .ENC_GT => y < x
    | .ENC_OVERLAP => |x - y| ≤ (evalA maxSteps).width + (evalB maxSteps).width := by
  induction maxSteps with
  | zero =>
      exact dyadicEncOrder_sound (hA 0) (hB 0)
  | succ n ih =>
      unfold zivOrderSteps
      cases h : zivOrderSteps evalA evalB g₀ n with
      | mk ord g =>
          rw [h] at ih
          cases ord with
          | ENC_OVERLAP =>
              exact dyadicEncOrder_sound (hA (n + 1)) (hB (n + 1))
          | ENC_LT => exact ih
          | ENC_GT => exact ih

private lemma zivOrderSteps_stable_lt (evalA evalB : ℕ → DyadicEnclosure) (g₀ : ℕ)
    {k m : ℕ} (hkm : k ≤ m) (h : (zivOrderSteps evalA evalB g₀ k).1 = .ENC_LT) :
    (zivOrderSteps evalA evalB g₀ m).1 = .ENC_LT := by
  induction m with
  | zero =>
      have : k = 0 := Nat.le_zero.mp hkm
      rwa [← this]
  | succ n ih =>
      rcases Nat.eq_or_lt_of_le hkm with rfl | hlt
      · exact h
      · have hn := ih (Nat.le_of_lt_succ hlt)
        unfold zivOrderSteps
        cases hr : zivOrderSteps evalA evalB g₀ n with
        | mk ord g =>
            rw [hr] at hn
            dsimp only at hn
            subst hn
            rfl

private lemma zivOrderSteps_stable_gt (evalA evalB : ℕ → DyadicEnclosure) (g₀ : ℕ)
    {k m : ℕ} (hkm : k ≤ m) (h : (zivOrderSteps evalA evalB g₀ k).1 = .ENC_GT) :
    (zivOrderSteps evalA evalB g₀ m).1 = .ENC_GT := by
  induction m with
  | zero =>
      have : k = 0 := Nat.le_zero.mp hkm
      rwa [← this]
  | succ n ih =>
      rcases Nat.eq_or_lt_of_le hkm with rfl | hlt
      · exact h
      · have hn := ih (Nat.le_of_lt_succ hlt)
        unfold zivOrderSteps
        cases hr : zivOrderSteps evalA evalB g₀ n with
        | mk ord g =>
            rw [hr] at hn
            dsimp only at hn
            subst hn
            rfl

/-- **Exact Separation / Halting Theorem (`zivOrderSteps_separates_distinct`):**
For ANY two distinct real values `x ≠ y` (`|x - y| = δ > 0`) supplied as `ZivAccumulator`s over
`g₀ ≥ 1`, there exists a finite Ziv doubling step `K` such that for all budgets `maxSteps ≥ K`,
`zivOrderSteps` strictly separates them with the exact true order (`ENC_LT` if `x < y`, `ENC_GT`
if `y < x`). -/
theorem zivOrderSteps_separates_distinct {x y : ℝ} {g₀ : ℕ} (hne : x ≠ y)
    (accX : ZivAccumulator x g₀) (accY : ZivAccumulator y g₀) :
    ∃ K : ℕ, ∀ maxSteps ≥ K,
      (zivOrderSteps accX.eval accY.eval g₀ maxSteps).1 =
        if x < y then .ENC_LT else .ENC_GT := by
  obtain ⟨k, hk⟩ := ziv_orders_pair hne accX.toConvergentOracle accY.toConvergentOracle
  have hsep : dyadicEncOrder (accX.eval k) (accY.eval k) =
      if x < y then .ENC_LT else .ENC_GT := by
    unfold dyadicEncOrder
    rcases hk with hlt | hgt
    · change (accX.eval k).hiVal < (accY.eval k).loVal at hlt
      have hxy : x < y := by linarith [(accX.sound k).2, (accY.sound k).1]
      rw [if_pos hlt, if_pos hxy]
    · change (accY.eval k).hiVal < (accX.eval k).loVal at hgt
      have hyx : y < x := by linarith [(accY.sound k).2, (accX.sound k).1]
      have hnxy : ¬ x < y := not_lt.mpr hyx.le
      have hnlt : ¬ (accX.eval k).hiVal < (accY.eval k).loVal := by
        linarith [(accX.eval k).loVal_le_hiVal, (accY.eval k).loVal_le_hiVal]
      rw [if_neg hnlt, if_pos hgt, if_neg hnxy]
  have hres_k : (zivOrderSteps accX.eval accY.eval g₀ k).1 =
      if x < y then .ENC_LT else .ENC_GT := by
    cases k with
    | zero => exact hsep
    | succ n =>
        unfold zivOrderSteps
        cases hr : zivOrderSteps accX.eval accY.eval g₀ n with
        | mk ord g =>
            cases ord with
            | ENC_OVERLAP => exact hsep
            | ENC_LT =>
                have hs := zivOrderSteps_sound accX.eval accY.eval g₀ n accX.sound accY.sound
                rw [hr] at hs
                exact (if_pos hs).symm
            | ENC_GT =>
                have hs := zivOrderSteps_sound accX.eval accY.eval g₀ n accX.sound accY.sound
                rw [hr] at hs
                have hnxy : ¬ x < y := not_lt.mpr hs.le
                exact (if_neg hnxy).symm
  refine ⟨k, fun maxSteps hKm => ?_⟩
  by_cases hxy : x < y
  · rw [if_pos hxy] at hres_k ⊢
    exact zivOrderSteps_stable_lt accX.eval accY.eval g₀ hKm hres_k
  · rw [if_neg hxy] at hres_k ⊢
    exact zivOrderSteps_stable_gt accX.eval accY.eval g₀ hKm hres_k

/-- **Honest `ENC_OVERLAP` on Equal Inputs (`zivOrderSteps_equal_returns_overlap`):**
At every finite budget `maxSteps`, comparing two sound enclosures of the same real value `x = y`
honestly returns `ENC_OVERLAP` (never faking a strict separation or claiming zero-float exactness). -/
theorem zivOrderSteps_equal_returns_overlap {x : ℝ}
    (evalA evalB : ℕ → DyadicEnclosure) (g₀ maxSteps : ℕ)
    (hA : ∀ k, (evalA k).mem x) (hB : ∀ k, (evalB k).mem x) :
    (zivOrderSteps evalA evalB g₀ maxSteps).1 = .ENC_OVERLAP := by
  induction maxSteps with
  | zero =>
      unfold zivOrderSteps dyadicEncOrder
      have h1 : ¬ (evalA 0).hiVal < (evalB 0).loVal := by linarith [(hA 0).2, (hB 0).1]
      have h2 : ¬ (evalB 0).hiVal < (evalA 0).loVal := by linarith [(hB 0).2, (hA 0).1]
      simp [h1, h2]
  | succ n ih =>
      unfold zivOrderSteps
      cases h : zivOrderSteps evalA evalB g₀ n with
      | mk ord g =>
          rw [h] at ih
          subst ih
          unfold dyadicEncOrder
          have h1 : ¬ (evalA (n + 1)).hiVal < (evalB (n + 1)).loVal := by
            linarith [(hA (n + 1)).2, (hB (n + 1)).1]
          have h2 : ¬ (evalB (n + 1)).hiVal < (evalA (n + 1)).loVal := by
            linarith [(hB (n + 1)).2, (hA (n + 1)).1]
          simp [h1, h2]

/-- **Concrete Unseparated-to-Separated Witness (`zivOrderSteps_finite_budget_witness`):**
For distinct reals `x = 0` and `y = 2^(-(g₀ * 2^N + 1))` enclosed by `DyadicEnclosure.roundOut`
at grain `zivGrain g₀ k`, at budget `maxSteps = N` the oracle honestly returns `ENC_OVERLAP`,
and after one more doubling step (`maxSteps = N + 1` for `g₀ ≥ 1`) it strictly returns `ENC_LT`. -/
theorem zivOrderSteps_finite_budget_witness (g₀ N : ℕ) (hg₀ : 1 ≤ g₀) :
    let y : ℝ := (2 : ℝ) ^ (-(zivGrain g₀ N + 1 : ℤ))
    let evalX : ℕ → DyadicEnclosure := fun k =>
      DyadicEnclosure.roundOut 0 0 le_rfl (zivGrain g₀ k)
    let evalY : ℕ → DyadicEnclosure := fun k =>
      DyadicEnclosure.roundOut y y le_rfl (zivGrain g₀ k)
    (zivOrderSteps evalX evalY g₀ N).1 = .ENC_OVERLAP ∧
    (zivOrderSteps evalX evalY g₀ (N + 1)).1 = .ENC_LT := by
  dsimp only
  set y : ℝ := (2 : ℝ) ^ (-(zivGrain g₀ N + 1 : ℤ))
  set evalX : ℕ → DyadicEnclosure := fun k =>
    DyadicEnclosure.roundOut 0 0 le_rfl (zivGrain g₀ k)
  set evalY : ℕ → DyadicEnclosure := fun k =>
    DyadicEnclosure.roundOut y y le_rfl (zivGrain g₀ k)
  have hX_lo : ∀ k, (evalX k).loVal = 0 := fun k => by
    simp [evalX, DyadicEnclosure.roundOut, DyadicEnclosure.loVal]
  have hX_hi : ∀ k, (evalX k).hiVal = 0 := fun k => by
    simp [evalX, DyadicEnclosure.roundOut, DyadicEnclosure.hiVal]
  have hy_pos : 0 < y := zpow_pos (by norm_num) _
  have hY_lo_zero : ∀ k ≤ N, (evalY k).loVal = 0 := by
    intro k hk
    have hgk : zivGrain g₀ k ≤ zivGrain g₀ N := by
      unfold zivGrain
      exact Nat.mul_le_mul_left g₀ (Nat.pow_le_pow_right (by norm_num) hk)
    have hmul_pos : 0 < (2 : ℝ) ^ zivGrain g₀ k * y := by positivity
    have hmul_lt : (2 : ℝ) ^ zivGrain g₀ k * y < 1 := by
      dsimp only [y]
      rw [← zpow_natCast (2 : ℝ) (zivGrain g₀ k), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      have hexp : (zivGrain g₀ k : ℤ) + -(zivGrain g₀ N + 1 : ℤ) < 0 := by omega
      exact zpow_lt_one_of_neg₀ (by norm_num) hexp
    have hfl : ⌊(2 : ℝ) ^ zivGrain g₀ k * y⌋ = 0 :=
      Int.floor_eq_zero_iff.mpr ⟨hmul_pos.le, hmul_lt⟩
    simp [evalY, DyadicEnclosure.roundOut, DyadicEnclosure.loVal, hfl]
  have hoverlap : ∀ m ≤ N, (zivOrderSteps evalX evalY g₀ m).1 = .ENC_OVERLAP := by
    intro m hm
    induction m with
    | zero =>
        unfold zivOrderSteps dyadicEncOrder
        rw [hX_hi 0, hX_lo 0, hY_lo_zero 0 hm]
        have hYhi : 0 ≤ (evalY 0).hiVal :=
          hy_pos.le.trans (DyadicEnclosure.roundOut_sound le_rfl le_rfl (zivGrain g₀ 0)).2
        simp [not_lt.mpr hYhi]
    | succ n ih =>
        unfold zivOrderSteps
        cases hr : zivOrderSteps evalX evalY g₀ n with
        | mk ord g =>
            have hn := ih (Nat.le_of_succ_le hm)
            rw [hr] at hn
            subst hn
            unfold dyadicEncOrder
            rw [hX_hi (n + 1), hX_lo (n + 1), hY_lo_zero (n + 1) hm]
            have hYhi : 0 ≤ (evalY (n + 1)).hiVal :=
              hy_pos.le.trans (DyadicEnclosure.roundOut_sound le_rfl le_rfl (zivGrain g₀ (n + 1))).2
            simp [not_lt.mpr hYhi]
  have hN := hoverlap N le_rfl
  refine ⟨hN, ?_⟩
  unfold zivOrderSteps
  cases hr : zivOrderSteps evalX evalY g₀ N with
  | mk ord g =>
      rw [hr] at hN
      subst hN
      unfold dyadicEncOrder
      have hg_ge : zivGrain g₀ N + 1 ≤ zivGrain g₀ (N + 1) := by
        unfold zivGrain
        rw [pow_succ]
        have h1 : 1 ≤ g₀ * 2 ^ N := Nat.mul_pos hg₀ (Nat.two_pow_pos N)
        nlinarith
      have hmul_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ zivGrain g₀ (N + 1) * y := by
        dsimp only [y]
        rw [← zpow_natCast (2 : ℝ) (zivGrain g₀ (N + 1)), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        have hexp : 0 ≤ (zivGrain g₀ (N + 1) : ℤ) + -(zivGrain g₀ N + 1 : ℤ) := by omega
        exact one_le_zpow₀ (by norm_num) hexp
      have hfl_ge1 : (1 : ℤ) ≤ ⌊(2 : ℝ) ^ zivGrain g₀ (N + 1) * y⌋ :=
        Int.le_floor.mpr (by exact_mod_cast hmul_ge1)
      have hYlo_pos : 0 < (evalY (N + 1)).loVal := by
        unfold evalY DyadicEnclosure.roundOut DyadicEnclosure.loVal
        dsimp only
        have h1 : (0 : ℝ) < (⌊(2 : ℝ) ^ zivGrain g₀ (N + 1) * y⌋ : ℝ) := by
          exact_mod_cast (lt_of_lt_of_le (by norm_num : (0 : ℤ) < 1) hfl_ge1)
        exact mul_pos h1 (zpow_pos (by norm_num) _)
      rw [hX_hi (N + 1)]
      simp [hYlo_pos]

end ZivAccumulator

/-! ## Axiom Audit -/

section Audit

#print axioms lseBeta_eq_lse
#print axioms lse2_eq_lse_scaled
#print axioms lse_sandwich
#print axioms lse_strict_gt_max
#print axioms lse2_sandwich
#print axioms lse2_strict_gt_max
#print axioms lseBeta_sandwich
#print axioms lse_tendsto_max
#print axioms lse_mono
#print axioms lse_shift
#print axioms lse2_shift
#print axioms lse_perm_invariant
#print axioms lse_equiv_invariant
#print axioms lse_lipschitz_linf
#print axioms lse_lipschitz_sup
#print axioms lse_convex
#print axioms lse_coord_hasDerivAt
#print axioms tropical_max_kink_vs_smooth_logAdd
#print axioms lse_tower_biUnion
#print axioms lse_tower_fiber
#print axioms lse_tower_comp
#print axioms lse2_tower_biUnion
#print axioms smoothActivationBenefit_submodular
#print axioms smoothActivationBenefit_approx
#print axioms smoothEnvelope_convex
#print axioms smoothHN_tendsto_unique_opt
#print axioms smooth_turn_preserves_peak
#print axioms log_gcZ_eq_lse
#print axioms lse_gcLogScore_deriv_eq_gcWave
#print axioms vocation_unclamped_beats_capped
#print axioms vocation_unclamped_beats_05_225_cap
#print axioms vocation_unclamped_beats_4x_cap
#print axioms multi_vocation_unclamped_optimal
#print axioms flock_unclamped_beats_capped_kl
#print axioms rebase_founding_drift_grows_in_current_grain
#print axioms dyadicEncOrderScaled_eq
#print axioms dyadicEncOrder_sound
#print axioms log2Add_tail_certificate
#print axioms encLog2AddTail_sound
#print axioms encLog2AddTail_symm_sound
#print axioms encLog2AddTail_width_le
#print axioms encAdd_width_le
#print axioms encListSum_sound
#print axioms encListSum_width_le
#print axioms softmax_common_mode_invariant
#print axioms encAccumCentered_sound
#print axioms encAccumCentered_width_le
#print axioms two_zpow_neg_zivGrain_tendsto_zero
#print axioms ZivAccumulator.width_tendsto_zero
#print axioms ZivAccumulator.ofDeposits
#print axioms zivAccum_closes_u0_drift
#print axioms zivOrderSteps_grain_bounds
#print axioms zivOrderSteps_sound
#print axioms zivOrderSteps_separates_distinct
#print axioms zivOrderSteps_equal_returns_overlap
#print axioms zivOrderSteps_finite_budget_witness

end Audit

end HolonicsResearch.Physics.SmoothTowerPrecision
