import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic
import HolonicsResearch.Aeon.Production.ReturnScales

/-!
# Iteroparity, semelparity (self-abnegation), flock mutual loss, and productive dissolution

`Aeon/Production/ReturnScales` formalizes the conservative side of *Solve et Coagula*:
repeated returns to a single renewed state (`1 / (1 - K)`) and nonnegative relative-entropy loss
`hidden p q r ≥ 0` under pooling.

This module formalizes the **generative and cooperative dual** of the same calculus:

1. **Iteroparity vs. Semelparity (Self-Abnegation / Matriphagy):**
   When a Holon allocates fraction `s ∈ [0, 1]` to self-retention (survival `≤ ρ s`, `0 ≤ ρ < 1`)
   and `1 - s` to lineage endowment `c (1 - s)^α`:
   - If endowment compounds linearly or superlinearly (`α ≥ 1`), complete self-abnegation (`s = 0`)
     **strictly dominates** every self-preserving allocation `s ∈ (0, 1]`
     (`semelparity_dominates_of_compounding`).
   - If lineage formation requires crossing a threshold `θ ∈ (0, 1]`, retaining `s > 1 - θ`
     produces zero lineage yield while complete dissolution succeeds
     (`semelparity_required_at_threshold`).
   - Conversely, under sublinear/diminishing returns (`α = 1/2`), partial self-preservation
     strictly beats semelparity (`iteroparity_wins_of_diminishing_returns`).
2. **Flock Agreement & Mutual Loss as Mutual Information (Pythagorean / JSD Identity):**
   For a weighted flock `{(π_a, p_a)}` agreeing on shared protocol `q` against consensus
   `p̄ = ∑_a π_a p_a`:
   - `∑_a π_a D_KL(p_a ‖ q) = JSD_π(p) + D_KL(p̄ ‖ q)` (`flock_mutual_loss_pythagorean`),
   - Consensus `q = p̄` uniquely minimizes total mutual sacrifice (`flock_consensus_minimizes_loss`,
     `flock_consensus_strict_minimizer`),
   - And total mutual private loss at agreement equals the exact Shannon mutual information
     `H(p̄) - ∑_a π_a H(p_a)` (`jsd_eq_mutual_information`).
3. **Vocation / Precision-Weighted Compromise:**
   For two coupled organs with stiffnesses `k₁, k₂ > 0` and preferred states `a₁, a₂`,
   the joint optimum `x* = (k₁ a₁ + k₂ a₂)/(k₁ + k₂)` has harmonic-mean residual tension,
   private sacrifice ratio `Δf₁ / Δf₂ = k₂ / k₁` (the less certain organ yields proportionally
   more), and strictly positive net flock gain over unilateral dominance
   (`vocation_compromise_optimum`, `vocation_sacrifice_ratio`, `vocation_net_flock_gain`).
4. **Productive Dissolution under a Saturated Budget:**
   Reallocating finite capacity `M` from a lower-yield scaffold (`r_old`) to a newcomer (`r_new`)
   at formation overhead `R` yields positive net surplus iff `(r_new - r_old) M > R`, whereas
   refusing dissolution at full occupancy caps total capacity at `r_old * M`
   (`dissolution_surplus_iff`, `saturated_preservation_caps_yield`).

No `sorry`, no custom axioms, no `native_decide`.
-/

set_option autoImplicit false
noncomputable section

namespace HolonicsResearch.Aeon.Production.GenerativeFlock

open scoped BigOperators
open Finset Real

/-! ## Section 1. Iteroparity vs. Semelparity (Self-Abnegation) -/

section LifeHistory

/-- Total lineage yield of a Holon keeping self-retention fraction `s ∈ [0, 1]` with per-cycle
self-survival `ρ * s` (`0 ≤ ρ < 1`) and per-cycle endowment `c * (1 - s)^α`.
At `s = 0` (semelparity / complete self-abnegation), the parent dissolves completely in one act
for yield `c`. -/
def lineageYield (c ρ α s : ℝ) : ℝ :=
  c * (1 - s) ^ α / (1 - ρ * s)

theorem lineageYield_zero (c ρ α : ℝ) :
    lineageYield c ρ α 0 = c := by
  unfold lineageYield
  simp

/-- **Semelparity / Self-Abnegation Dominance Theorem:**
under any finite self-mortality (`0 ≤ ρ < 1`) and linear or superlinear compounding endowment
(`1 ≤ α`), complete self-abnegation (`s = 0`) strictly outperforms every self-preserving policy
`s ∈ (0, 1]`. -/
theorem semelparity_dominates_of_compounding {c ρ α s : ℝ}
    (hc : 0 < c) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hα : 1 ≤ α)
    (hs0 : 0 < s) (hs1 : s ≤ 1) :
    lineageYield c ρ α s < lineageYield c ρ α 0 := by
  rw [lineageYield_zero]
  unfold lineageYield
  have hden : 0 < 1 - ρ * s := by nlinarith
  rw [div_lt_iff₀ hden]
  have hpow : (1 - s) ^ α ≤ 1 - s := by
    by_cases h1 : s = 1
    · subst h1
      have hαpos : α ≠ 0 := by linarith
      simp [Real.zero_rpow hαpos]
    · have hu0 : 0 < 1 - s := by linarith [lt_of_le_of_ne hs1 h1]
      have hu1 : 1 - s ≤ 1 := by linarith
      calc (1 - s) ^ α ≤ (1 - s) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hu0 hu1 hα
        _ = 1 - s := Real.rpow_one _
  have hstrict : 1 - s < 1 - ρ * s := by nlinarith
  have hlt : (1 - s) ^ α < 1 - ρ * s := lt_of_le_of_lt hpow hstrict
  nlinarith

/-- Thresholded lineage endowment: crossing formation barrier `θ ∈ (0, 1]` yields `c > 0`,
failing to cross yields `0`. -/
def thresholdYield (c θ ρ s : ℝ) : ℝ :=
  if θ ≤ 1 - s then c / (1 - ρ * s) else 0

/-- **Threshold Self-Abnegation Theorem:** whenever self-retention `s` leaves endowment
`1 - s < θ`, preserving the parent produces zero lineage yield, whereas complete dissolution
(`s = 0`) crosses `θ` and produces `c > 0`. -/
theorem semelparity_required_at_threshold {c θ ρ s : ℝ}
    (hc : 0 < c) (hθ : θ ≤ 1) (hs : 1 - θ < s) :
    thresholdYield c θ ρ s = 0 ∧ 0 < thresholdYield c θ ρ 0 := by
  unfold thresholdYield
  have hnot : ¬ (θ ≤ 1 - s) := by linarith
  have hok : θ ≤ 1 - (0 : ℝ) := by linarith
  rw [if_neg hnot, if_pos hok]
  simp [hc]

/-- **Iteroparity Witness under Diminishing Returns:** when per-cycle endowment is sublinear
(`α = 1/2`), retaining half of self-capacity (`s = 1/2`) at survival `ρ = 3/4` strictly beats
complete dissolution (`4√2 / 5 > 1`). -/
theorem iteroparity_wins_of_diminishing_returns {c : ℝ} (hc : 0 < c) :
    lineageYield c (3 / 4) (1 / 2) 0 < lineageYield c (3 / 4) (1 / 2) (1 / 2) := by
  rw [lineageYield_zero]
  unfold lineageYield
  have hden : (1 : ℝ) - 3 / 4 * (1 / 2) = 5 / 8 := by norm_num
  rw [hden]
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hhalf, ← Real.sqrt_eq_rpow]
  have hgt : (5 / 8 : ℝ) < Real.sqrt (1 / 2) := by
    have hsq : ((5 / 8 : ℝ)) ^ 2 < 1 / 2 := by norm_num
    have hpos : (0 : ℝ) ≤ 5 / 8 := by norm_num
    rw [← Real.sqrt_sq hpos]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 5 / 8)]
  nlinarith

end LifeHistory

/-! ## Section 2. Flock Agreement & Mutual Loss as Mutual Information -/

section FlockConsensus

variable {A X : Type*} [Fintype A] [Fintype X]

/-- KL divergence `D_KL(p ‖ q) = ∑ x, p x * log (p x / q x)`. -/
def klDiv (p q : X → ℝ) : ℝ :=
  ∑ x, p x * Real.log (p x / q x)

/-- Shannon entropy `H(p) = -∑ x, p x * log (p x)`. -/
def shannonH (p : X → ℝ) : ℝ :=
  -∑ x, p x * Real.log (p x)

/-- Flock consensus distribution `p̄(x) = ∑ a, w a * p a x`. -/
def flockMean (w : A → ℝ) (p : A → X → ℝ) (x : X) : ℝ :=
  ∑ a, w a * p a x

/-- Total mutual private loss of the flock under shared protocol `q`:
`∑ a, w a * D_KL(p a ‖ q)`. -/
def flockMutualLoss (w : A → ℝ) (p : A → X → ℝ) (q : X → ℝ) : ℝ :=
  ∑ a, w a * klDiv (p a) q

/-- Jensen–Shannon divergence of the flock `JSD_w(p) = ∑ a, w a * D_KL(p a ‖ p̄)`. -/
def flockJSD (w : A → ℝ) (p : A → X → ℝ) : ℝ :=
  flockMutualLoss w p (flockMean w p)

omit [Fintype X] in
theorem flockMean_pos [Nonempty A] {w : A → ℝ} {p : A → X → ℝ}
    (hw : ∀ a, 0 < w a) (hp : ∀ a x, 0 < p a x) (x : X) :
    0 < flockMean w p x :=
  Finset.sum_pos (fun a _ => mul_pos (hw a) (hp a x)) Finset.univ_nonempty

theorem sum_flockMean_eq_one {w : A → ℝ} {p : A → X → ℝ}
    (hw1 : ∑ a, w a = 1) (hp1 : ∀ a, ∑ x, p a x = 1) :
    ∑ x, flockMean w p x = 1 := by
  unfold flockMean
  rw [Finset.sum_comm]
  have : ∑ a, ∑ x, w a * p a x = ∑ a, w a := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.mul_sum, hp1 a, mul_one]
  rw [this, hw1]

/-- **Gibbs' inequality with exact equality characterization** (via `ReturnScales.hidden`). -/
theorem klDiv_nonneg_and_eq_zero_iff {p q : X → ℝ}
    (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x)
    (hp1 : ∑ x, p x = 1) (hq1 : ∑ x, q x = 1) :
    0 ≤ klDiv p q ∧ (klDiv p q = 0 ↔ ∀ x, p x = q x) := by
  have ht : ∑ x, p x = 1 * ∑ x, q x := by rw [hp1, hq1, mul_one]
  have hEq : klDiv p q = Holonics.ReturnScales.hidden p q 1 := by
    unfold klDiv Holonics.ReturnScales.hidden
    simp [Real.log_one]
  rw [hEq]
  refine ⟨Holonics.ReturnScales.hidden_nonneg p q hp hq zero_lt_one ht, ?_⟩
  simpa using Holonics.ReturnScales.preserved_iff p q hp hq zero_lt_one ht

/-- **Flock Pythagorean Identity:** for every shared protocol `q > 0`,
`∑ a, w_a D_KL(p_a ‖ q) = JSD_w(p) + D_KL(p̄ ‖ q)`. -/
theorem flock_mutual_loss_pythagorean [Nonempty A] {w : A → ℝ} {p : A → X → ℝ} {q : X → ℝ}
    (hw : ∀ a, 0 < w a) (hp : ∀ a x, 0 < p a x) (hq : ∀ x, 0 < q x) :
    flockMutualLoss w p q = flockJSD w p + klDiv (flockMean w p) q := by
  unfold flockMutualLoss flockJSD klDiv
  have hm : ∀ x, 0 < flockMean w p x := flockMean_pos hw hp
  have hsplit : ∀ a x, p a x * Real.log (p a x / q x) =
      p a x * Real.log (p a x / flockMean w p x) +
      p a x * Real.log (flockMean w p x / q x) := by
    intro a x
    rw [← mul_add, ← Real.log_mul (div_pos (hp a x) (hm x)).ne' (div_pos (hm x) (hq x)).ne']
    congr 2
    field_simp [(hm x).ne']
  have h1 : ∑ a, w a * ∑ x, p a x * Real.log (p a x / q x) =
      (∑ a, w a * ∑ x, p a x * Real.log (p a x / flockMean w p x)) +
      (∑ a, w a * ∑ x, p a x * Real.log (flockMean w p x / q x)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun x _ => hsplit a x
  rw [h1]
  congr 1
  calc ∑ a, w a * ∑ x, p a x * Real.log (flockMean w p x / q x)
      = ∑ a, ∑ x, w a * p a x * Real.log (flockMean w p x / q x) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
    _ = ∑ x, ∑ a, w a * p a x * Real.log (flockMean w p x / q x) := Finset.sum_comm
    _ = ∑ x, flockMean w p x * Real.log (flockMean w p x / q x) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_mul]
        rfl

/-- **Flock Consensus Minimality:** agreeing on `p̄` minimizes total mutual loss across the flock,
with equality iff `q = p̄`. -/
theorem flock_consensus_minimizes_loss [Nonempty A] {w : A → ℝ} {p : A → X → ℝ} {q : X → ℝ}
    (hw : ∀ a, 0 < w a) (hw1 : ∑ a, w a = 1)
    (hp : ∀ a x, 0 < p a x) (hp1 : ∀ a, ∑ x, p a x = 1)
    (hq : ∀ x, 0 < q x) (hq1 : ∑ x, q x = 1) :
    flockJSD w p ≤ flockMutualLoss w p q ∧
    (flockMutualLoss w p q = flockJSD w p ↔ ∀ x, flockMean w p x = q x) := by
  rw [flock_mutual_loss_pythagorean hw hp hq]
  have hkl := klDiv_nonneg_and_eq_zero_iff (flockMean_pos hw hp) hq
    (sum_flockMean_eq_one hw1 hp1) hq1
  refine ⟨by linarith [hkl.1], ?_⟩
  constructor
  · intro h
    exact hkl.2.mp (by linarith)
  · intro h
    rw [hkl.2.mpr h, add_zero]

/-- **Mutual Loss IS Mutual Information:** at consensus `q = p̄`, the total private loss borne by
the members equals the Shannon mutual information `H(p̄) - ∑_a w_a H(p_a) ≥ 0`. -/
theorem jsd_eq_mutual_information [Nonempty A] {w : A → ℝ} {p : A → X → ℝ}
    (hw : ∀ a, 0 < w a) (hp : ∀ a x, 0 < p a x) :
    flockJSD w p = shannonH (flockMean w p) - ∑ a, w a * shannonH (p a) := by
  unfold flockJSD flockMutualLoss klDiv shannonH
  have hm : ∀ x, 0 < flockMean w p x := flockMean_pos hw hp
  have hterm : ∀ a x, p a x * Real.log (p a x / flockMean w p x) =
      p a x * Real.log (p a x) - p a x * Real.log (flockMean w p x) := by
    intro a x
    rw [Real.log_div (hp a x).ne' (hm x).ne', mul_sub]
  have hexp : ∑ a, w a * ∑ x, p a x * Real.log (p a x / flockMean w p x) =
      (∑ a, w a * ∑ x, p a x * Real.log (p a x)) -
      (∑ a, w a * ∑ x, p a x * Real.log (flockMean w p x)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun x _ => hterm a x
  rw [hexp]
  have hsecond : ∑ a, w a * ∑ x, p a x * Real.log (flockMean w p x) =
      ∑ x, flockMean w p x * Real.log (flockMean w p x) := by
    calc ∑ a, w a * ∑ x, p a x * Real.log (flockMean w p x)
        = ∑ a, ∑ x, w a * p a x * Real.log (flockMean w p x) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
      _ = ∑ x, ∑ a, w a * p a x * Real.log (flockMean w p x) := Finset.sum_comm
      _ = ∑ x, flockMean w p x * Real.log (flockMean w p x) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_mul]; rfl
  have hfirst : ∑ a, w a * -∑ x, p a x * Real.log (p a x) =
      -(∑ a, w a * ∑ x, p a x * Real.log (p a x)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [hsecond, hfirst]
  ring

end FlockConsensus

/-! ## Section 3. Vocation / Precision-Weighted Compromise -/

section VocationCompromise

/-- Quadratic potential of an organ with precision/stiffness `k` centered at preferred state `a`. -/
def organPot (k a x : ℝ) : ℝ := (1 / 2 : ℝ) * k * (x - a) ^ 2

/-- Precision-weighted compromise state `x* = (k₁ a₁ + k₂ a₂) / (k₁ + k₂)`. -/
def compromiseState (k₁ k₂ a₁ a₂ : ℝ) : ℝ :=
  (k₁ * a₁ + k₂ * a₂) / (k₁ + k₂)

/-- **Joint Optimum & Harmonic Residual Tension:** for stiffnesses `k₁, k₂ > 0`,
`f₁(x) + f₂(x) = (1/2) (k₁ k₂ / (k₁ + k₂)) (a₁ - a₂)² + (1/2)(k₁ + k₂)(x - x*)²`. -/
theorem vocation_compromise_optimum {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (a₁ a₂ x : ℝ) :
    organPot k₁ a₁ x + organPot k₂ a₂ x =
      (1 / 2 : ℝ) * (k₁ * k₂ / (k₁ + k₂)) * (a₁ - a₂) ^ 2 +
      (1 / 2 : ℝ) * (k₁ + k₂) * (x - compromiseState k₁ k₂ a₁ a₂) ^ 2 := by
  have hsum : k₁ + k₂ ≠ 0 := (add_pos hk₁ hk₂).ne'
  unfold organPot compromiseState
  field_simp [hsum]
  ring

/-- **Vocation Sacrifice Ratio:** at the joint optimum `x*` with `a₁ ≠ a₂`, both organs bear
strictly positive private sacrifice, and the ratio of their sacrifices is inversely proportional
to their stiffnesses: `Δf₁ / Δf₂ = k₂ / k₁`. The more uncertain organ yields proportionally more. -/
theorem vocation_sacrifice_ratio {k₁ k₂ a₁ a₂ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hne : a₁ ≠ a₂) :
    let x := compromiseState k₁ k₂ a₁ a₂
    0 < organPot k₁ a₁ x ∧
    0 < organPot k₂ a₂ x ∧
    organPot k₁ a₁ x / organPot k₂ a₂ x = k₂ / k₁ := by
  dsimp only
  have hsum : 0 < k₁ + k₂ := add_pos hk₁ hk₂
  have hdiff : (a₁ - a₂) ^ 2 > 0 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have h1 : organPot k₁ a₁ (compromiseState k₁ k₂ a₁ a₂) =
      (1 / 2 : ℝ) * k₁ * k₂ ^ 2 * (a₁ - a₂) ^ 2 / (k₁ + k₂) ^ 2 := by
    unfold organPot compromiseState
    field_simp [hsum.ne']
    ring
  have h2 : organPot k₂ a₂ (compromiseState k₁ k₂ a₁ a₂) =
      (1 / 2 : ℝ) * k₂ * k₁ ^ 2 * (a₁ - a₂) ^ 2 / (k₁ + k₂) ^ 2 := by
    unfold organPot compromiseState
    field_simp [hsum.ne']
    ring
  rw [h1, h2]
  refine ⟨by positivity, by positivity, ?_⟩
  field_simp [hk₁.ne', hk₂.ne', hsum.ne', hdiff.ne']

/-- **Net Flock Gain from Mutual Yielding:** moving from unilateral dominance by organ 1 (`x = a₁`)
to the mutual-loss compromise `x*` strictly lowers joint potential by
`(1/2) k₂² / (k₁ + k₂) * (a₁ - a₂)² > 0`. -/
theorem vocation_net_flock_gain {k₁ k₂ a₁ a₂ : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hne : a₁ ≠ a₂) :
    let x := compromiseState k₁ k₂ a₁ a₂
    (organPot k₁ a₁ a₁ + organPot k₂ a₂ a₁) - (organPot k₁ a₁ x + organPot k₂ a₂ x) =
      (1 / 2 : ℝ) * (k₂ ^ 2 / (k₁ + k₂)) * (a₁ - a₂) ^ 2 ∧
    0 < (organPot k₁ a₁ a₁ + organPot k₂ a₂ a₁) - (organPot k₁ a₁ x + organPot k₂ a₂ x) := by
  dsimp only
  have hsum : 0 < k₁ + k₂ := add_pos hk₁ hk₂
  have hdiff : 0 < (a₁ - a₂) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have heq : (organPot k₁ a₁ a₁ + organPot k₂ a₂ a₁) -
      (organPot k₁ a₁ (compromiseState k₁ k₂ a₁ a₂) +
       organPot k₂ a₂ (compromiseState k₁ k₂ a₁ a₂)) =
      (1 / 2 : ℝ) * (k₂ ^ 2 / (k₁ + k₂)) * (a₁ - a₂) ^ 2 := by
    unfold organPot compromiseState
    field_simp [hsum.ne']
    ring
  exact ⟨heq, by rw [heq]; positivity⟩

end VocationCompromise

/-! ## Section 4. Productive Dissolution under a Finite Budget -/

section ProductiveDissolution

/-- **Productive Dissolution Criterion:** dissolving an occupied finite budget `M` yielding rate
`r_old` and reinvesting it into a successor yielding rate `r_new` at formation price `R` produces
strictly positive net surplus `r_new * M - R > r_old * M` iff `(r_new - r_old) * M > R`. -/
theorem dissolution_surplus_iff (M r_old r_new R : ℝ) :
    r_old * M < r_new * M - R ↔ R < (r_new - r_old) * M := by
  constructor <;> intro h <;> linarith

/-- **Saturated Preservation Blocks Growth:** under a hard finite occupancy ceiling `M_old + M_new ≤ M`
(`M_old, M_new ≥ 0`), retaining full occupancy `M_old = M` forces `M_new = 0`, capping total yield
at `r_old * M` regardless of how large `r_new` is. -/
theorem saturated_preservation_caps_yield {M M_old M_new r_old r_new : ℝ}
    (hcap : M_old + M_new ≤ M) (hnew : 0 ≤ M_new) (hfull : M_old = M) :
    M_new = 0 ∧ r_old * M_old + r_new * M_new = r_old * M := by
  have h0 : M_new = 0 := by linarith
  exact ⟨h0, by rw [hfull, h0]; ring⟩

end ProductiveDissolution

#print axioms semelparity_dominates_of_compounding
#print axioms semelparity_required_at_threshold
#print axioms iteroparity_wins_of_diminishing_returns
#print axioms klDiv_nonneg_and_eq_zero_iff
#print axioms flock_mutual_loss_pythagorean
#print axioms flock_consensus_minimizes_loss
#print axioms jsd_eq_mutual_information
#print axioms vocation_compromise_optimum
#print axioms vocation_sacrifice_ratio
#print axioms vocation_net_flock_gain
#print axioms dissolution_surplus_iff
#print axioms saturated_preservation_caps_yield

end HolonicsResearch.Aeon.Production.GenerativeFlock
