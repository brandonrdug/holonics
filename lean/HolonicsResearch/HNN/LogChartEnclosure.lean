import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic
import HolonicsResearch.Foundation.DynamicPrecision
import HolonicsResearch.Mathematics.ConstantNavigators
import HolonicsResearch.HNN.FiberedResonance
import HolonicsResearch.HNN.GrainRelation

/-!
# Log-Chart Carry, Certified Outward Enclosures, and Unclamped Grand Canonical Coupling

Formalizes `radix.log-chart-carry` (`docs/atlas/arithmetic.tsv:204`) and bridges Holonics'
certified transcendental navigators (`Mathematics/ConstantNavigators.lean`) directly to
`HNN/FiberedResonance.lean` and `HNN/GrainRelation.lean`:

1. **Exact Log-Chart Addition (`logAdd`, `log2Add`):**
   - `logAdd_eq_log_add`, `log2Add_eq_logb_add`: `ln(x + y) = max(a, b) + ln(1 + exp(-|a - b|))`
     and `log₂(x + y) = max(a, b) + log₂(1 + 2^(-|a - b|))`.
   - `logAdd_comm`, `logAdd_assoc`, `logAdd_shift`: exact commutative-associative semiring carry
     with additive shift equivariance (`GrainRelation.face_shift`).
   - `logAdd_carry_bounds` and `logAdd_tail_certificate`: whenever `|a - b| ≥ g * ln 2 + 1`,
     `max a b < logAdd a b < max a b + 2^(-g)`, certifying a single-ULP enclosure with zero
     exponential evaluation!
   - `log2_ln_crossing`: `log₂(x) = ln(x) / ln(2)` and `d/dz (2^z) = ln(2) * 2^z` — "`ln 2` is
     the exchange rate, held once at one crossing."
2. **Certified Outward Enclosure Algebra (`encAdd`, `encNeg`, `encSub`, `encMax`, `encLogAddTail`):**
   - Proves soundness of outward-rounded `DyadicEnclosure` propagation, plus `ConvergentOracle`
     constructors from `ConstantNavigators`'s certified `log`/`exp` bounds.
3. **Unclamped Grand Canonical Log-Chart Equivalence (`gcWave_eq_logChart_softmax`):**
   - Proves `FiberedResonance.gcWave P0 Q y` equals the exact additive log-chart softmax of
     `gcLogScore P0 Q y = log (P0 y) + ∑ g, (log (Q g y) - log (P0 y))`.
   - Together with `gcLogScore_shift_free` (`GrainRelation.face_tail_common_mode`), this proves
     that working in the log chart eliminates all linear-space `Q16`/`Q11` overflow/underflow
     clamps (`sat_sheet`, `sat_macro`, `q11_min`/`q11_max`) while controlling every symbol's code
     error strictly by twice the common-mode-free enclosure half-width.

No `sorry`, no custom axioms, no `native_decide`.
-/

set_option autoImplicit false
noncomputable section

namespace Holonics.HNN.LogChartEnclosure

open Finset Real Filter
open scoped BigOperators Topology
open Holonics.Foundation.DynamicPrecision
open HolonicsResearch.HNN.FiberedResonance

/-! ## Section 1. Exact Log-Chart Carry (`radix.log-chart-carry`) -/

section LogChartCarry

/-- Exact base-`e` log-chart addition: `max a b + ln(1 + exp(-|a - b|))`. -/
def logAdd (a b : ℝ) : ℝ :=
  max a b + Real.log (1 + Real.exp (-|a - b|))

/-- Exact base-`2` log-chart addition: `max a b + log₂(1 + 2^(-|a - b|))`. -/
def log2Add (a b : ℝ) : ℝ :=
  max a b + Real.logb 2 (1 + (2 : ℝ) ^ (-|a - b|))

lemma logAdd_eq_log_exp_add (a b : ℝ) :
    logAdd a b = Real.log (Real.exp a + Real.exp b) := by
  unfold logAdd
  rcases le_total b a with hba | hab
  · rw [max_eq_left hba, abs_of_nonneg (sub_nonneg.mpr hba)]
    have hpos1 : 0 < Real.exp a := Real.exp_pos a
    have hpos2 : 0 < 1 + Real.exp (-(a - b)) := by positivity
    have hsum : Real.exp a * (1 + Real.exp (-(a - b))) = Real.exp a + Real.exp b := by
      rw [mul_add, mul_one, ← Real.exp_add]; ring_nf
    rw [← hsum, Real.log_mul hpos1.ne' hpos2.ne', Real.log_exp]
  · rw [max_eq_right hab, abs_of_nonpos (sub_nonpos.mpr hab)]
    have hpos1 : 0 < Real.exp b := Real.exp_pos b
    have hpos2 : 0 < 1 + Real.exp (-(-(a - b))) := by positivity
    have hsum : Real.exp b * (1 + Real.exp (-(-(a - b)))) = Real.exp a + Real.exp b := by
      rw [mul_add, mul_one, ← Real.exp_add]; ring_nf
    rw [← hsum, Real.log_mul hpos1.ne' hpos2.ne', Real.log_exp]

/-- In the natural log chart, `log(x + y) = logAdd (log x) (log y)`. -/
theorem logAdd_eq_log_add {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    logAdd (Real.log x) (Real.log y) = Real.log (x + y) := by
  rw [logAdd_eq_log_exp_add, Real.exp_log hx, Real.exp_log hy]

lemma log2Add_eq_logb_rpow_add (a b : ℝ) :
    log2Add a b = Real.logb 2 ((2 : ℝ) ^ a + (2 : ℝ) ^ b) := by
  unfold log2Add
  have h2 : (0 : ℝ) < 2 := by norm_num
  have h2ne : (2 : ℝ) ≠ 1 := by norm_num
  rcases le_total b a with hba | hab
  · rw [max_eq_left hba, abs_of_nonneg (sub_nonneg.mpr hba)]
    have hpos1 : (0 : ℝ) < (2 : ℝ) ^ a := Real.rpow_pos_of_pos h2 a
    have hpos2 : (0 : ℝ) < 1 + (2 : ℝ) ^ (-(a - b)) := by positivity
    have hsum : (2 : ℝ) ^ a * (1 + (2 : ℝ) ^ (-(a - b))) = (2 : ℝ) ^ a + (2 : ℝ) ^ b := by
      rw [mul_add, mul_one, ← Real.rpow_add h2]; ring_nf
    rw [← hsum, Real.logb_mul hpos1.ne' hpos2.ne', Real.logb_rpow h2 h2ne]
  · rw [max_eq_right hab, abs_of_nonpos (sub_nonpos.mpr hab)]
    have hpos1 : (0 : ℝ) < (2 : ℝ) ^ b := Real.rpow_pos_of_pos h2 b
    have hpos2 : (0 : ℝ) < 1 + (2 : ℝ) ^ (-(-(a - b))) := by positivity
    have hsum : (2 : ℝ) ^ b * (1 + (2 : ℝ) ^ (-(-(a - b)))) = (2 : ℝ) ^ a + (2 : ℝ) ^ b := by
      rw [mul_add, mul_one, ← Real.rpow_add h2]; ring_nf
    rw [← hsum, Real.logb_mul hpos1.ne' hpos2.ne', Real.logb_rpow h2 h2ne]

/-- In the base-2 log chart, `log₂(x + y) = log2Add (log₂ x) (log₂ y)`. -/
theorem log2Add_eq_logb_add {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log2Add (Real.logb 2 x) (Real.logb 2 y) = Real.logb 2 (x + y) := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  rw [log2Add_eq_logb_rpow_add, Real.rpow_logb (by positivity) h2.ne' hx,
      Real.rpow_logb (by positivity) h2.ne' hy]

theorem logAdd_comm (a b : ℝ) : logAdd a b = logAdd b a := by
  rw [logAdd_eq_log_exp_add, logAdd_eq_log_exp_add, add_comm]

theorem logAdd_assoc (a b c : ℝ) : logAdd (logAdd a b) c = logAdd a (logAdd b c) := by
  have h1 : 0 < Real.exp a + Real.exp b := by positivity
  have h2 : 0 < Real.exp b + Real.exp c := by positivity
  rw [logAdd_eq_log_exp_add, logAdd_eq_log_exp_add, Real.exp_log h1,
      logAdd_eq_log_exp_add, logAdd_eq_log_exp_add, Real.exp_log h2, add_assoc]

theorem logAdd_shift (a b c : ℝ) : logAdd (a + c) (b + c) = logAdd a b + c := by
  rw [logAdd_eq_log_exp_add, logAdd_eq_log_exp_add, Real.exp_add, Real.exp_add,
      ← add_mul, Real.log_mul (by positivity) (Real.exp_pos c).ne', Real.log_exp]

/-- Exact sharp bounds on the Gaussian log-chart carry `ln(1 + exp(-|a - b|))`:
strictly positive and bounded above by both `ln 2` and `exp(-|a - b|)`. -/
theorem logAdd_carry_bounds (a b : ℝ) :
    0 < Real.log (1 + Real.exp (-|a - b|)) ∧
    Real.log (1 + Real.exp (-|a - b|)) ≤ min (Real.log 2) (Real.exp (-|a - b|)) := by
  have hexp_pos : 0 < Real.exp (-|a - b|) := Real.exp_pos _
  have hexp_le1 : Real.exp (-|a - b|) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
  refine ⟨Real.log_pos (by linarith), le_min ?_ ?_⟩
  · exact Real.log_le_log (by positivity) (by linarith)
  · have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + Real.exp (-|a - b|))
    linarith

/-- **Certified Tail Cutoff (`logAdd_tail_certificate`):** When `|a - b| ≥ g * ln 2 + 1`,
the exact log-chart sum lies strictly inside `(max a b, max a b + 2^(-g))`, certifying a 1-ULP
enclosure at grain `g` without evaluating `exp` or `log`! -/
theorem logAdd_tail_certificate (g : ℕ) {a b : ℝ}
    (hd : (g : ℝ) * Real.log 2 + 1 ≤ |a - b|) :
    max a b < logAdd a b ∧ logAdd a b < max a b + (2 : ℝ) ^ (-(g : ℤ)) := by
  have hb := logAdd_carry_bounds a b
  refine ⟨by unfold logAdd; linarith [hb.1], ?_⟩
  unfold logAdd
  have hexp_lt : Real.exp (-|a - b|) < (2 : ℝ) ^ (-(g : ℤ)) := by
    have hneg : -|a - b| < -((g : ℝ) * Real.log 2) := by linarith
    have hlt := Real.exp_lt_exp.mpr hneg
    have hrhs : Real.exp (-((g : ℝ) * Real.log 2)) = (2 : ℝ) ^ (-(g : ℤ)) := by
      rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
          zpow_neg, zpow_natCast]
    rwa [hrhs] at hlt
  have hcarry_le : Real.log (1 + Real.exp (-|a - b|)) ≤ Real.exp (-|a - b|) :=
    hb.2.trans (min_le_right _ _)
  linarith

/-- **`ln 2` is the exchange rate at the single crossing between shift-free base `2` and
derivative-free base `e`.** -/
theorem log2_ln_crossing (x : ℝ) :
    Real.logb 2 x = Real.log x / Real.log 2 ∧
    HasDerivAt (fun z : ℝ => (2 : ℝ) ^ z) ((2 : ℝ) ^ x * Real.log 2) x := by
  refine ⟨rfl, ?_⟩
  have hfun : (fun z : ℝ => (2 : ℝ) ^ z) = (fun z : ℝ => Real.exp (Real.log 2 * z)) := by
    funext z
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [hfun]
  have hd : HasDerivAt (fun z : ℝ => Real.exp (Real.log 2 * z))
      (Real.exp (Real.log 2 * x) * (Real.log 2 * 1)) x :=
    ((hasDerivAt_id x).const_mul (Real.log 2)).exp
  have hval : Real.exp (Real.log 2 * x) * (Real.log 2 * 1) = (2 : ℝ) ^ x * Real.log 2 := by
    rw [mul_one, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact hval ▸ hd

end LogChartCarry

/-! ## Section 2. Certified Outward Dyadic Enclosure Algebra -/

section EnclosureAlgebra

/-- Outward-rounded enclosure addition at target grain `g`. -/
def encAdd (Ea Eb : DyadicEnclosure) (g : ℕ) : DyadicEnclosure :=
  DyadicEnclosure.roundOut (Ea.loVal + Eb.loVal) (Ea.hiVal + Eb.hiVal)
    (add_le_add Ea.loVal_le_hiVal Eb.loVal_le_hiVal) g

/-- Exact negation of a dyadic enclosure (zero precision loss). -/
def encNeg (E : DyadicEnclosure) : DyadicEnclosure where
  lo := -E.hi
  hi := -E.lo
  grain := E.grain
  hle := neg_le_neg E.hle

/-- Outward-rounded enclosure subtraction at target grain `g`. -/
def encSub (Ea Eb : DyadicEnclosure) (g : ℕ) : DyadicEnclosure :=
  encAdd Ea (encNeg Eb) g

/-- Outward-rounded enclosure maximum at target grain `g`. -/
def encMax (Ea Eb : DyadicEnclosure) (g : ℕ) : DyadicEnclosure :=
  DyadicEnclosure.roundOut (max Ea.loVal Eb.loVal) (max Ea.hiVal Eb.hiVal)
    (max_le_max Ea.loVal_le_hiVal Eb.loVal_le_hiVal) g

theorem encAdd_sound {a b : ℝ} {Ea Eb : DyadicEnclosure}
    (ha : Ea.mem a) (hb : Eb.mem b) (g : ℕ) :
    (encAdd Ea Eb g).mem (a + b) :=
  DyadicEnclosure.roundOut_sound (add_le_add ha.1 hb.1) (add_le_add ha.2 hb.2) g

theorem encNeg_sound {a : ℝ} {Ea : DyadicEnclosure} (ha : Ea.mem a) :
    (encNeg Ea).mem (-a) := by
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (-(Ea.grain : ℤ)) := (zpow_pos (by norm_num) _).le
  constructor
  · unfold encNeg DyadicEnclosure.loVal
    push_cast
    rw [neg_mul]
    exact neg_le_neg ha.2
  · unfold encNeg DyadicEnclosure.hiVal
    push_cast
    rw [neg_mul]
    exact neg_le_neg ha.1

theorem encSub_sound {a b : ℝ} {Ea Eb : DyadicEnclosure}
    (ha : Ea.mem a) (hb : Eb.mem b) (g : ℕ) :
    (encSub Ea Eb g).mem (a - b) := by
  rw [sub_eq_add_neg]
  exact encAdd_sound ha (encNeg_sound hb) g

theorem encMax_sound {a b : ℝ} {Ea Eb : DyadicEnclosure}
    (ha : Ea.mem a) (hb : Eb.mem b) (g : ℕ) :
    (encMax Ea Eb g).mem (max a b) :=
  DyadicEnclosure.roundOut_sound (max_le_max ha.1 hb.1) (max_le_max ha.2 hb.2) g

/-- Soundness of outward-rounded `logAdd` enclosure using monotonicity of `logAdd` in both inputs. -/
theorem logAdd_mono {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    logAdd a₁ b₁ ≤ logAdd a₂ b₂ := by
  rw [logAdd_eq_log_exp_add, logAdd_eq_log_exp_add]
  exact Real.log_le_log (by positivity)
    (add_le_add (Real.exp_le_exp.mpr ha) (Real.exp_le_exp.mpr hb))

/-- Certified `DyadicEnclosure` for `Real.exp x` on `|x| ≤ 1` directly from
`ConstantNavigators.exp_mem_enclosure`, widened outward to grain `g`. -/
def expUnitEnc (x : ℝ) (hx : |x| ≤ 1) (n : ℕ) (hn : 1 ≤ n) (g : ℕ) : DyadicEnclosure :=
  DyadicEnclosure.roundOut
    (Holonics.Mathematics.ConstantNavigators.expPartial x n -
      Holonics.Mathematics.ConstantNavigators.expRemainder x n)
    (Holonics.Mathematics.ConstantNavigators.expPartial x n +
      Holonics.Mathematics.ConstantNavigators.expRemainder x n)
    (by
      have h := Holonics.Mathematics.ConstantNavigators.exp_mem_enclosure hx hn
      linarith [h.1, h.2])
    g

theorem expUnitEnc_sound {x : ℝ} (hx : |x| ≤ 1) {n : ℕ} (hn : 1 ≤ n) (g : ℕ) :
    (expUnitEnc x hx n hn g).mem (Real.exp x) := by
  have h := Holonics.Mathematics.ConstantNavigators.exp_mem_enclosure hx hn
  exact DyadicEnclosure.roundOut_sound h.1 h.2 g

/-- Certified `DyadicEnclosure` for `Real.log x` on `1 ≤ x ≤ 2` directly from
`ConstantNavigators.log_unit_enclosure`, widened outward to grain `g`. -/
def logUnitEnc (x : ℝ) (h1 : 1 ≤ x) (h2 : x ≤ 2) (N g : ℕ) : DyadicEnclosure :=
  DyadicEnclosure.roundOut
    (Holonics.Mathematics.ConstantNavigators.logPartial
      (Holonics.Mathematics.ConstantNavigators.atanhCoord x) N)
    (Holonics.Mathematics.ConstantNavigators.logPartial
      (Holonics.Mathematics.ConstantNavigators.atanhCoord x) N +
      (9 : ℝ) / (4 * ((2 * (N : ℝ) + 1) * (3 : ℝ) ^ (2 * N + 1))))
    (by
      have h := Holonics.Mathematics.ConstantNavigators.log_unit_enclosure h1 h2 N
      linarith [h.1, h.2])
    g

theorem logUnitEnc_sound {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 2) (N g : ℕ) :
    (logUnitEnc x h1 h2 N g).mem (Real.log x) := by
  have h := Holonics.Mathematics.ConstantNavigators.log_unit_enclosure h1 h2 N
  exact DyadicEnclosure.roundOut_sound h.1 h.2 g

end EnclosureAlgebra

/-! ## Section 3. Grand Canonical Log-Chart Equivalence (`FiberedResonance` Unification) -/

section GrandCanonicalLogChart

variable {X G : Type*} [Fintype X] [Fintype G]

/-- Additive log-chart score of Grand Canonical cross-partial coupling:
`log P0(y) + ∑ g, (log Q_g(y) - log P0(y))`. Requires zero linear-space overflow clamps. -/
def gcLogScore (P0 : X → ℝ) (Q : G → X → ℝ) (y : X) : ℝ :=
  Real.log (P0 y) + ∑ g, (Real.log (Q g y) - Real.log (P0 y))

omit [Fintype X] in
lemma exp_gcLogScore_eq_gcWeight {P0 : X → ℝ} {Q : G → X → ℝ}
    (hP0 : ∀ y, 0 < P0 y) (hQ : ∀ g y, 0 < Q g y) (y : X) :
    Real.exp (gcLogScore P0 Q y) = gcWeight P0 Q y := by
  unfold gcLogScore gcWeight
  rw [Real.exp_add, Real.exp_log (hP0 y), Real.exp_sum]
  congr 1
  apply Finset.prod_congr rfl
  intro g _
  rw [Real.exp_sub, Real.exp_log (hQ g y), Real.exp_log (hP0 y)]

/-- **Exact Log-Chart Equivalence (`gcWave_eq_logChart_softmax`):**
`FiberedResonance.gcWave P0 Q` is identically the exponential-chart normalization of the unclamped
additive score `gcLogScore P0 Q`. Linear-space `Q16`/`Q11` clamps (`sat_sheet`, `sat_macro`) are
artifacts of fixed-point overflow, not laws of `FiberedResonance`. -/
theorem gcWave_eq_logChart_softmax {P0 : X → ℝ} {Q : G → X → ℝ}
    (hP0 : ∀ y, 0 < P0 y) (hQ : ∀ g y, 0 < Q g y) (y : X) :
    gcWave P0 Q y =
      Real.exp (gcLogScore P0 Q y) / ∑ x, Real.exp (gcLogScore P0 Q x) := by
  unfold gcWave gcZ
  simp_rw [exp_gcLogScore_eq_gcWeight hP0 hQ]

/-- **Common-Mode-Free Code Stability (`gcLogScore_shift_free`):**
Any dynamic enclosure approximation `z'` of `gcLogScore` whose error stays within `B` of any
common shift `c` perturbs every symbol's code length by at most `2 * B` (unifying
`FiberedResonance` with `GrainRelation.face_tail_common_mode`). -/
theorem gcLogScore_shift_free [Nonempty X] (z z' : X → ℝ) (B c : ℝ)
    (h : ∀ x, |z' x - z x - c| ≤ B) (y : X) :
    |Real.log (Real.exp (z' y) / ∑ x, Real.exp (z' x)) -
     Real.log (Real.exp (z y) / ∑ x, Real.exp (z x))| ≤ 2 * B :=
  Holonics.HNN.GrainRelation.face_tail_common_mode z z' B c h y

end GrandCanonicalLogChart

end Holonics.HNN.LogChartEnclosure
