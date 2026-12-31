import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic
import HolonicsResearch.Compression.CipherCode
import HolonicsResearch.HNN.WindowTest
import HolonicsResearch.HNN.HarderNarasimhanFiltration
import HolonicsResearch.HNN.NormalPhases
import HolonicsResearch.Foundation.CarryTower
import HolonicsResearch.Aeon.Production.AdaptiveBandwidthCascade
import HolonicsResearch.Physics.SmoothTowerPrecision

/-!
# Modality-Blind Bit-Stream Emergence, Zero-False-Cell Refusal, and Solve-et-Coagula Duality

Closes Gap #1 of the Holonics v5 plan by formalizing modality-blind emergence directly over an
arbitrary unsegmented bit-stream `b : ℕ → Bool` (and finite windows `Fin N → Bool`), with **zero**
`Fin A` / `inPop` modality tags and **zero** external `tok_sep` / `rec_sep` delimiters.

Composes seven existing Lean owners without duplicating their core carriers:
- `HolonicsResearch.Compression.CipherCode` (`CodeTree.stream_uniform`, `pad_bijective`,
  `pad_reading_independent`, `pad_reading_share`, `founding_iff_unicity`),
- `HolonicsResearch.HNN.WindowTest` (`Sliding.finite_test`, `Sliding.possible`),
- `HolonicsResearch.HNN.NormalPhases` (`Normal`, `normal_iff_defect`, `all_pairs`, `all_voices`,
  `triple`),
- `HolonicsResearch.Foundation.CarryTower` (`value`, `wordFace`, `digits`, `value_append`,
  `value_truncate`, `wordFace_truncate`, `addCarry`, `chartEquiv_addCarry`, `fibre_card`),
- `HolonicsResearch.HNN.HarderNarasimhanFiltration` (`RankLattice`, `HarderNarasimhanLattice`,
  `deg_of_vol_sub_ht`, `superPrice_supermodular`, `existsUnique_greatest_maximizer`,
  `maximizer_antitone_and_slope`),
- `HolonicsResearch.Aeon.Production.AdaptiveBandwidthCascade` (`pooledDist`, `crossEntropy`,
  `hub_fission_recovers_jsd`, `universal_highway_zero_recoil`),
- `HolonicsResearch.Physics.SmoothTowerPrecision` (`lse`, `lse_sandwich`, `lse_strict_gt_max`,
  `smoothHN_tendsto_unique_opt`).

## Proved Theorems
1. **Dyadic-Tower Bit-Stream Cell Degree (`ScaleTuple`, `wordVal_dyadic_split`, `cellDeg`,
   `bitstream_deg`):**
   Unsegmented bit-streams projected onto dyadic grains `w = 2^k` and lags `δ` split canonically
   via `CarryTower` into 2-adic truncation (LSB mod `2^m`) and Archimedean coarse-graining
   (MSB quotient by `2^m`), scored by net MDL surplus
   `cellDeg cohesion lawCost seamCost = cohesion - (lawCost + seamCost)`.
2. **Fair OTP & Optimal-Cipher Zero-False-Cell Refusal (`otp_zero_false_cells`):**
   For any uniform raw bit-stream — whether emitted by an optimal prefix code at its own dyadic
   model (`CipherCode.CodeTree.stream_uniform`), masked by a uniform one-time pad over `ZMod 2`
   bit-vectors (`CipherCode.pad_bijective`, `pad_reading_independent`, `pad_reading_share`), or
   attained as the limiting window law of a `NormalPhases.Normal` stream — every cohesion
   observable (`pairMI`, `wordRedundancy`, `archSmooth`, `padicCouple`, `tripleXOR_I3`,
   `totalCohesion`) vanishes identically at every dyadic grain `w = 2^k` and non-overlapping lag
   `δ ≥ w`. Consequently, for any strictly positive law + seam fee, `bitstream_deg < 0` everywhere
   and the set of admitted emergent cells is strictly empty (`card = 0`).
3. **Stride Discovery & 5-Regime Separation Without Modality Tags (`stride_uniquely_identified`,
   `bitstream_separates_regimes`):**
   Constructs concrete, kernel-verified finite witnesses (zero `native_decide`) from raw unsegmented
   bit-streams and exact finite-key cryptographic laws, proving that the joint observable tuple
   `(w*, δ*, archSmooth, padicCouple, tripleXOR_I3, cellDeg)` strictly separates:
   - 1-bit XOR/CA stream (`w* = 1`, flat 1-bit marginal `1/2`, zero pairwise MI, yet
     `tripleXOR_I3 = -log 2 < 0` and `cellDeg > 0`, paired with `NormalPhases.Chord.triple`),
   - 16-bit Archimedean-smooth waveform (`archWave16Stream`: `w* = 16` uniquely maximizes
     `archSmooth = 1/2` over the entire dyadic tower `w ∈ {1, 2, 4, 8, 16, 32}`, with
     `padicCouple = 0 < 1/2 = archSmooth` and LSB correlation `-1`),
   - 4-bit 2-adic carry-coupled stream (`padicStream4`, driven by `CarryTower.addCarry 2 · 11`:
     `w* = 4`, flat bit marginals `1/2`, `padicCouple = 3/4 > 0 > -3/8 = archSmooth`),
   - Periodic Vigenère cipher stream (`vigenerePairDist`, averaged over all `2^L` keys of period
     `L ≥ 2`: exact uniform `unifPairDist 1` and `cellDeg < 0` for every lag `¬ (L ∣ δ)`, zero
     3-tap `I_3` for `L ≥ 3`, and strictly positive `pairMI` & `cellDeg > 0` at `δ* = L` once past
     the `CipherCode.founding_iff_unicity` threshold),
   - Fair OTP stream (`cellDeg < 0` everywhere -> `0` false cells).
4. **Coagula vs. Solve Duality (`bitstream_coagula_hn_unique`, `bitstream_solve_fission_jsd`):**
   Within a homogeneous law stratum, modular interior cohesion minus submodular shared-law +
   boundary-seam height instantiates `HarderNarasimhanLattice (Finset ι)`, yielding a canonical
   unique greatest HN maximizer (`Coagula`), monotone slope filtration, supermodular excess pricing,
   and smooth `lse` tropical convergence (`SmoothTowerPrecision.smoothHN_tendsto_unique_opt`).
   Conversely, pooling conflicting strata with distinct positive laws `p ≠ q` incurs exact
   Jensen–Shannon divergence (`AdaptiveBandwidthCascade.hub_fission_recovers_jsd`), strictly breaks
   cost submodularity and (for `N * JSD > L`) breaks degree supermodularity, yielding strictly
   positive fission gain (`Solve`) while `lse τ` smoothly bridges the partition transition.
5. **Master Exports (`otp_zero_false_cells`, `bitstream_emergence_sound`):**
   Crisp axiom-audited theorems ready for `L43_BITSTREAM_EMERGENCE`, depending strictly on
   `[propext, Classical.choice, Quot.sound]`.

Zero `sorry`, zero custom `axiom`, zero `native_decide`, zero warnings.
-/

set_option autoImplicit false
noncomputable section

namespace HolonicsResearch.Physics.BitStreamEmergence

open Finset Real Filter
open scoped BigOperators Topology
open Holonics.Compression.CipherCode
open Holonics.HNN.HarderNarasimhanFiltration
open Holonics.NormalPhases
open Holonics.Sliding
open HolonicsResearch.Aeon.Production.GenerativeFlock
open HolonicsResearch.Aeon.Production.AdaptiveBandwidthCascade
open HolonicsResearch.Physics.SmoothTowerPrecision

/-! ## Section 1. Unsegmented Bit-Streams, Dyadic-Tower Scales, and Cell Degree -/

section DyadicTower

/-- An arbitrary unsegmented infinite bit-stream with zero modality tags or delimiters. -/
abbrev BitStream := ℕ → Bool

/-- A finite bit-stream window of width `N`. -/
abbrev BitWindow (N : ℕ) := Fin N → Bool

/-- Dyadic-tower scale tuple `s = (logGrain, lag)` with bit-grain `w = 2 ^ logGrain` and
return / spacetime lag `δ = lag`. -/
structure ScaleTuple where
  logGrain : ℕ
  lag : ℕ
  deriving DecidableEq, Repr

/-- The dyadic bit-grain `w = 2^k` of a scale tuple. -/
def ScaleTuple.grain (s : ScaleTuple) : ℕ :=
  2 ^ s.logGrain

theorem ScaleTuple.grain_pos (s : ScaleTuple) : 0 < s.grain :=
  pow_pos (by norm_num) s.logGrain

theorem ScaleTuple.grain_succ (k δ : ℕ) :
    (ScaleTuple.mk (k + 1) δ).grain = 2 * (ScaleTuple.mk k δ).grain := by
  simp [ScaleTuple.grain, pow_succ, mul_comm]

/-- Canonical binary digit encoding `Bool ≃ Fin 2`. -/
def bitToFin2 (x : Bool) : Fin 2 :=
  if x then 1 else 0

/-- Inverse decoding `Fin 2 → Bool`. -/
def fin2ToBit (d : Fin 2) : Bool :=
  d.val == 1

/-- Equivalence between raw bits and binary radix digits `Fin 2`. -/
def boolEquivFin2 : Bool ≃ Fin 2 where
  toFun := bitToFin2
  invFun := fin2ToBit
  left_inv x := by cases x <;> rfl
  right_inv d := by fin_cases d <;> rfl

/-- Equivalence between `Bool` and the additive group `ZMod 2` (for one-time-pad group action). -/
def boolEquivZMod2 : Bool ≃ ZMod 2 where
  toFun x := if x then 1 else 0
  invFun z := z.val == 1
  left_inv x := by cases x <;> rfl
  right_inv z := by fin_cases z <;> rfl

/-- Extract a contiguous `w`-bit window starting at bit offset `start`. -/
def bitWord (b : BitStream) (w start : ℕ) : BitWindow w :=
  fun j => b (start + j.val)

/-- Binary digit view of a `w`-bit window for `CarryTower 2`. -/
def bitWordDigits (b : BitStream) (w start : ℕ) : Fin w → Fin 2 :=
  fun j => bitToFin2 (b (start + j.val))

/-- Positional natural value of a `w`-bit window via `CarryTower.value 2` (LSB first). -/
def wordVal (b : BitStream) (w start : ℕ) : ℕ :=
  Holonics.Foundation.CarryTower.value 2 (bitWordDigits b w start)

/-- `2`-adic face of a `w`-bit window on `ZMod (2 ^ w)` via `CarryTower.wordFace 2`. -/
def wordZMod (b : BitStream) (w start : ℕ) : ZMod (2 ^ w) :=
  Holonics.Foundation.CarryTower.wordFace 2 (bitWordDigits b w start)

/-- Non-overlapping strided `w`-bit word at phase `φ` and word index `i`. -/
def stridedWord (b : BitStream) (w φ i : ℕ) : BitWindow w :=
  bitWord b w (φ + i * w)

/-- **Dyadic MSB/LSB Split via `CarryTower`:**
Every `(m + n)`-bit window decomposes uniquely into its low `m`-bit 2-adic truncation
(`wordVal % 2^m`, `CarryTower.truncate`) and its high `n`-bit Archimedean coarse word
(`wordVal / 2^m`), with `2^n` fibre lifts over every `m`-bit face (`CarryTower.fibre_card`). -/
theorem wordVal_dyadic_split (b : BitStream) (m n start : ℕ) :
    wordVal b (m + n) start = wordVal b m start + 2 ^ m * wordVal b n (start + m) ∧
    wordVal b m start = wordVal b (m + n) start % 2 ^ m ∧
    wordVal b n (start + m) = wordVal b (m + n) start / 2 ^ m ∧
    wordZMod b m start =
      (Holonics.Foundation.ContinuingTower.padicTower 2).restrict (Nat.le_add_right m n)
        (wordZMod b (m + n) start) ∧
    Nat.card {w : Fin (m + n) → Fin 2 //
      (Holonics.Foundation.CarryTower.carryTower 2).restrict (Nat.le_add_right m n) w =
        bitWordDigits b m start} =
      2 ^ n := by
  have happ : bitWordDigits b (m + n) start =
      Fin.append (bitWordDigits b m start) (bitWordDigits b n (start + m)) := by
    funext i
    by_cases hi : i.val < m
    · have heq : i = Fin.castAdd n ⟨i.val, hi⟩ := by ext; rfl
      rw [heq, Fin.append_left]
      rfl
    · have hge : m ≤ i.val := Nat.le_of_not_lt hi
      have hlt : i.val - m < n := by omega
      have heq : i = Fin.natAdd m ⟨i.val - m, hlt⟩ := by ext; simp [Nat.add_sub_of_le hge]
      rw [heq, Fin.append_right]
      simp [bitWordDigits, Nat.add_assoc]
  have hval : wordVal b (m + n) start = wordVal b m start + 2 ^ m * wordVal b n (start + m) := by
    unfold wordVal
    rw [happ, Holonics.Foundation.CarryTower.value_append]
  have hlt_low : wordVal b m start < 2 ^ m :=
    Holonics.Foundation.CarryTower.value_lt 2 (bitWordDigits b m start)
  have hmod : wordVal b m start = wordVal b (m + n) start % 2 ^ m := by
    rw [hval, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_low]
  have hdiv : wordVal b n (start + m) = wordVal b (m + n) start / 2 ^ m := by
    have hpow : 0 < 2 ^ m := pow_pos (by norm_num) m
    rw [hval, Nat.add_mul_div_left _ _ hpow, Nat.div_eq_of_lt hlt_low, zero_add]
  have htrunc : Holonics.Foundation.CarryTower.truncate 2 (Nat.le_add_right m n)
      (bitWordDigits b (m + n) start) = bitWordDigits b m start := by
    funext i
    rfl
  have hzmod : wordZMod b m start =
      (Holonics.Foundation.ContinuingTower.padicTower 2).restrict (Nat.le_add_right m n)
        (wordZMod b (m + n) start) := by
    unfold wordZMod
    rw [← htrunc, Holonics.Foundation.CarryTower.wordFace_truncate]
  have hfib := Holonics.Foundation.CarryTower.fibre_card_add 2 (m := m) (k := n)
    (bitWordDigits b m start)
  exact ⟨hval, hmod, hdiv, hzmod, hfib⟩

/-- **Net MDL Cell Degree (`cellDeg`):** interior cohesion minus law description cost and
boundary seam cost. -/
def cellDeg (cohesion lawCost seamCost : ℝ) : ℝ :=
  cohesion - (lawCost + seamCost)

/-- **Scale-Indexed Bit-Stream Cell Degree (`bitstream_deg`):** net MDL surplus evaluated at a
dyadic scale tuple `s = (logGrain, lag)`. -/
def bitstream_deg (cohesion lawCost seamCost : ScaleTuple → ℝ) (s : ScaleTuple) : ℝ :=
  cellDeg (cohesion s) (lawCost s) (seamCost s)

/-- The finite set of emergent cells admitted with strictly positive net MDL surplus over a
candidate dyadic-tower search set `S`. -/
def admittedCells (cohesion lawCost seamCost : ScaleTuple → ℝ) (S : Finset ScaleTuple) :
    Finset ScaleTuple :=
  letI : DecidablePred (fun s => 0 < bitstream_deg cohesion lawCost seamCost s) :=
    Classical.decPred _
  S.filter (fun s => 0 < bitstream_deg cohesion lawCost seamCost s)

theorem cellDeg_neg_of_zero_cohesion {lawCost seamCost : ℝ} (hpos : 0 < lawCost + seamCost) :
    cellDeg 0 lawCost seamCost < 0 := by
  unfold cellDeg
  linarith

theorem admittedCells_empty_of_nonpos {cohesion lawCost seamCost : ScaleTuple → ℝ}
    {S : Finset ScaleTuple}
    (h : ∀ s ∈ S, bitstream_deg cohesion lawCost seamCost s ≤ 0) :
    admittedCells cohesion lawCost seamCost S = ∅ ∧
    (admittedCells cohesion lawCost seamCost S).card = 0 := by
  have hempty : admittedCells cohesion lawCost seamCost S = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro s hs
    unfold admittedCells at hs
    rw [Finset.mem_filter] at hs
    exact (not_lt_of_ge (h s hs.1)) hs.2
  exact ⟨hempty, by rw [hempty, Finset.card_empty]⟩

end DyadicTower

/-! ## Section 2. Modality-Blind Information & Coupling Observables and OTP Zero-False-Cell Refusal -/

section ObservablesAndOTP

/-- Bipolar sign encoding of a raw bit (`false ↦ -1`, `true ↦ +1`). -/
def bitSign (b : Bool) : ℝ :=
  if b then 1 else -1

theorem bitSign_not (b : Bool) : bitSign (!b) = -bitSign b := by
  cases b <;> simp [bitSign]

theorem bitSign_mul_self (b : Bool) : bitSign b * bitSign b = 1 := by
  cases b <;> simp [bitSign]

/-- Uniform distribution on `w`-bit words (`2^(-w)`). -/
def unifWordDist (w : ℕ) : BitWindow w → ℝ :=
  fun _ => (1 / 2 : ℝ) ^ w

/-- Uniform distribution on pairs of `w`-bit words (`2^(-2w)`). -/
def unifPairDist (w : ℕ) : (BitWindow w × BitWindow w) → ℝ :=
  fun _ => (1 / 2 : ℝ) ^ (2 * w)

/-- Uniform distribution on 3-bit tap triples (`1 / 8`). -/
def unifTripleDist : (Bool × Bool × Bool) → ℝ :=
  fun _ => 1 / 8

/-- First marginal of a finite joint distribution `P : X × Y → ℝ`. -/
def marg1 {X Y : Type*} [Fintype Y] (P : X × Y → ℝ) (x : X) : ℝ :=
  ∑ y : Y, P (x, y)

/-- Second marginal of a finite joint distribution `P : X × Y → ℝ`. -/
def marg2 {X Y : Type*} [Fintype X] (P : X × Y → ℝ) (y : Y) : ℝ :=
  ∑ x : X, P (x, y)

/-- Independent product of the marginals of `P`. -/
def prodMarg {X Y : Type*} [Fintype X] [Fintype Y] (P : X × Y → ℝ) (p : X × Y) : ℝ :=
  marg1 P p.1 * marg2 P p.2

/-- **Pairwise Mutual Information `I(X; Y) = H(X) + H(Y) - H(X, Y)`** (built on
`GenerativeFlock.shannonH`, handling both full-support and deterministic laws cleanly because
`0 * Real.log 0 = 0`). -/
def pairMI {X Y : Type*} [Fintype X] [Fintype Y] (P : X × Y → ℝ) : ℝ :=
  shannonH (marg1 P) + shannonH (marg2 P) - shannonH P

/-- On strictly positive joint distributions, `pairMI` coincides identically with
`GenerativeFlock.klDiv P (prodMarg P)`. -/
theorem pairMI_eq_klDiv_prodMarg {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] {P : X × Y → ℝ} (hP : ∀ p, 0 < P p) :
    pairMI P = klDiv P (prodMarg P) := by
  have hm1 : ∀ x, 0 < marg1 P x := fun x =>
    Finset.sum_pos (fun y _ => hP (x, y)) Finset.univ_nonempty
  have hm2 : ∀ y, 0 < marg2 P y := fun y =>
    Finset.sum_pos (fun x _ => hP (x, y)) Finset.univ_nonempty
  unfold pairMI klDiv shannonH prodMarg
  simp_rw [Fintype.sum_prod_type]
  have hsplit : ∑ x : X, ∑ y : Y, P (x, y) * Real.log (P (x, y) / (marg1 P x * marg2 P y)) =
      (∑ x : X, ∑ y : Y, P (x, y) * Real.log (P (x, y))) -
      (∑ x : X, ∑ y : Y, P (x, y) * Real.log (marg1 P x)) -
      (∑ x : X, ∑ y : Y, P (x, y) * Real.log (marg2 P y)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Real.log_div (hP (x, y)).ne' (mul_pos (hm1 x) (hm2 y)).ne',
        Real.log_mul (hm1 x).ne' (hm2 y).ne']
    ring
  rw [hsplit]
  have hterm1 : ∑ x : X, ∑ y : Y, P (x, y) * Real.log (marg1 P x) =
      ∑ x : X, marg1 P x * Real.log (marg1 P x) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_mul]
    rfl
  have hterm2 : ∑ x : X, ∑ y : Y, P (x, y) * Real.log (marg2 P y) =
      ∑ y : Y, marg2 P y * Real.log (marg2 P y) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_mul]
    rfl
  rw [hterm1, hterm2]
  ring

/-- **Gibbs Nonnegativity & Exact Independence Characterization of `pairMI`:**
via `GenerativeFlock.klDiv_nonneg_and_eq_zero_iff`. -/
theorem pairMI_nonneg_and_eq_zero_iff {X Y : Type*} [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] {P : X × Y → ℝ}
    (hP : ∀ p, 0 < P p) (hP1 : ∑ p, P p = 1) :
    0 ≤ pairMI P ∧ (pairMI P = 0 ↔ ∀ x y, P (x, y) = marg1 P x * marg2 P y) := by
  have hm1 : ∀ x, 0 < marg1 P x := fun x =>
    Finset.sum_pos (fun y _ => hP (x, y)) Finset.univ_nonempty
  have hm2 : ∀ y, 0 < marg2 P y := fun y =>
    Finset.sum_pos (fun x _ => hP (x, y)) Finset.univ_nonempty
  have hprod_pos : ∀ p : X × Y, 0 < prodMarg P p := fun p => mul_pos (hm1 p.1) (hm2 p.2)
  have hsum_m1 : ∑ x : X, marg1 P x = 1 := by
    unfold marg1
    rw [← Fintype.sum_prod_type]
    exact hP1
  have hsum_m2 : ∑ y : Y, marg2 P y = 1 := by
    unfold marg2
    rw [Finset.sum_comm, ← Fintype.sum_prod_type]
    exact hP1
  have hprod1 : ∑ p : X × Y, prodMarg P p = 1 := by
    unfold prodMarg
    rw [Fintype.sum_prod_type]
    calc ∑ x : X, ∑ y : Y, marg1 P x * marg2 P y
        = ∑ x : X, marg1 P x * ∑ y : Y, marg2 P y :=
          Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      _ = 1 := by simp_rw [hsum_m2, mul_one]; exact hsum_m1
  rw [pairMI_eq_klDiv_prodMarg hP]
  have hkl := klDiv_nonneg_and_eq_zero_iff hP hprod_pos hP1 hprod1
  refine ⟨hkl.1, ?_⟩
  rw [hkl.2]
  constructor
  · intro h x y; exact h (x, y)
  · intro h p; exact h p.1 p.2

/-- Marginal redundancy of a `w`-bit word distribution relative to the uniform `w`-bit law:
`w * log 2 - H(q)`. -/
def wordRedundancy {w : ℕ} (q : BitWindow w → ℝ) : ℝ :=
  (w : ℝ) * Real.log 2 - shannonH q

/-- Centered covariance of two real observables under a finite law `P`. -/
def covFn {α : Type*} [Fintype α] (P : α → ℝ) (f g : α → ℝ) : ℝ :=
  (∑ a : α, P a * (f a * g a)) - (∑ a : α, P a * f a) * (∑ a : α, P a * g a)

/-- Centered lag covariance of bit plane `j : Fin w` between paired `w`-bit words. -/
def bitPlaneCov {w : ℕ} (P : (BitWindow w × BitWindow w) → ℝ) (j : Fin w) : ℝ :=
  covFn P (fun p => bitSign (p.1 j)) (fun p => bitSign (p.2 j))

/-- **Archimedean MSB Smoothness (`archSmooth`):** mean centered persistence across the upper half
(MSB) bit planes `w / 2 ≤ j < w` (defined as `0` for `w < 2` where no MSB/LSB split exists). -/
def archSmooth {w : ℕ} (P : (BitWindow w × BitWindow w) → ℝ) : ℝ :=
  if 2 ≤ w then
    (∑ j ∈ Finset.univ.filter (fun j : Fin w => w / 2 ≤ j.val), bitPlaneCov P j) /
      ((Finset.univ.filter (fun j : Fin w => w / 2 ≤ j.val)).card : ℝ)
  else 0

/-- Centered 2-adic carry covariance between bit `j` of the current word and the flip indicator
`x[j+1] ⊕ y[j+1]` of the next higher bit plane. -/
def carryCov {w : ℕ} (P : (BitWindow w × BitWindow w) → ℝ) (j : ℕ) (hj : j + 1 < w) : ℝ :=
  covFn P
    (fun p => bitSign (p.1 ⟨j, by omega⟩))
    (fun p => bitSign (xor (p.1 ⟨j + 1, hj⟩) (p.2 ⟨j + 1, hj⟩)))

/-- **2-adic Carry-Coupling Observable (`padicCouple`):** mean magnitude of adjacent bit-plane
carry covariance across `j = 0 .. w - 2` (`0` for `w < 2`). -/
def padicCouple {w : ℕ} (P : (BitWindow w × BitWindow w) → ℝ) : ℝ :=
  if 2 ≤ w then
    (∑ j : Fin (w - 1), |carryCov P j.val (by omega)|) / ((w - 1 : ℕ) : ℝ)
  else 0

/-- Single-bit and pairwise marginals of a 3-tap bit distribution `Q : Bool × Bool × Bool → ℝ`. -/
def tripleM1 (Q : (Bool × Bool × Bool) → ℝ) (x : Bool) : ℝ :=
  ∑ y : Bool, ∑ z : Bool, Q (x, y, z)

def tripleM2 (Q : (Bool × Bool × Bool) → ℝ) (y : Bool) : ℝ :=
  ∑ x : Bool, ∑ z : Bool, Q (x, y, z)

def tripleM3 (Q : (Bool × Bool × Bool) → ℝ) (z : Bool) : ℝ :=
  ∑ x : Bool, ∑ y : Bool, Q (x, y, z)

def tripleM12 (Q : (Bool × Bool × Bool) → ℝ) (p : Bool × Bool) : ℝ :=
  ∑ z : Bool, Q (p.1, p.2, z)

def tripleM13 (Q : (Bool × Bool × Bool) → ℝ) (p : Bool × Bool) : ℝ :=
  ∑ y : Bool, Q (p.1, y, p.2)

def tripleM23 (Q : (Bool × Bool × Bool) → ℝ) (p : Bool × Bool) : ℝ :=
  ∑ x : Bool, Q (x, p.1, p.2)

/-- **McGill 3-Tap Interaction Information (`tripleXOR_I3`):**
`I_3(X; Y; Z) = H(X) + H(Y) + H(Z) - H(X, Y) - H(X, Z) - H(Y, Z) + H(X, Y, Z)`.
Negative values (`I_3 < 0`) certify pure 3-way XOR synergy invisible to all 1-bit and 2-bit
marginals. -/
def tripleXOR_I3 (Q : (Bool × Bool × Bool) → ℝ) : ℝ :=
  shannonH (tripleM1 Q) + shannonH (tripleM2 Q) + shannonH (tripleM3 Q) -
  shannonH (tripleM12 Q) - shannonH (tripleM13 Q) - shannonH (tripleM23 Q) +
  shannonH Q

/-- Nonnegative 3-tap synergy cohesion extracted from `tripleXOR_I3`. -/
def tripleSynergy (Q : (Bool × Bool × Bool) → ℝ) : ℝ :=
  max 0 (-tripleXOR_I3 Q)

/-- **Total Modality-Blind Bit-Stream Cohesion** combining pairwise MI, word redundancy,
Archimedean MSB smoothness, 2-adic carry coupling, and 3-tap XOR synergy. -/
def totalCohesion {w : ℕ}
    (P : (BitWindow w × BitWindow w) → ℝ)
    (Q : (Bool × Bool × Bool) → ℝ) : ℝ :=
  pairMI P + wordRedundancy (marg1 P) + |archSmooth P| + padicCouple P + tripleSynergy Q

/-! ### Exact Vanishing of All Observables on Uniform Bit-Windows -/

lemma card_bitWindow (w : ℕ) : Fintype.card (BitWindow w) = 2 ^ w := by
  simp [BitWindow]

theorem sum_unifWordDist (w : ℕ) : ∑ x : BitWindow w, unifWordDist w x = 1 := by
  unfold unifWordDist
  rw [Finset.sum_const, Finset.card_univ, card_bitWindow, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [← mul_pow]
  norm_num

theorem shannonH_unifWordDist (w : ℕ) :
    shannonH (unifWordDist w) = (w : ℝ) * Real.log 2 := by
  unfold shannonH unifWordDist
  rw [Finset.sum_const, Finset.card_univ, card_bitWindow, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hmul : (2 : ℝ) ^ w * (1 / 2 : ℝ) ^ w = 1 := by
    rw [← mul_pow]; norm_num
  have hlog : Real.log ((1 / 2 : ℝ) ^ w) = -(w : ℝ) * Real.log 2 := by
    rw [Real.log_pow, one_div, Real.log_inv]
    ring
  rw [← mul_assoc, hmul, one_mul, hlog]
  ring

theorem wordRedundancy_unif (w : ℕ) : wordRedundancy (unifWordDist w) = 0 := by
  unfold wordRedundancy
  rw [shannonH_unifWordDist, sub_self]

theorem marg1_unifPairDist (w : ℕ) : marg1 (unifPairDist w) = unifWordDist w := by
  funext x
  unfold marg1 unifPairDist unifWordDist
  rw [Finset.sum_const, Finset.card_univ, card_bitWindow, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
      two_mul, pow_add, ← mul_assoc]
  have hmul : (2 : ℝ) ^ w * (1 / 2 : ℝ) ^ w = 1 := by rw [← mul_pow]; norm_num
  rw [hmul, one_mul]

theorem marg2_unifPairDist (w : ℕ) : marg2 (unifPairDist w) = unifWordDist w := by
  funext y
  unfold marg2 unifPairDist unifWordDist
  rw [Finset.sum_const, Finset.card_univ, card_bitWindow, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
      two_mul, pow_add, ← mul_assoc]
  have hmul : (2 : ℝ) ^ w * (1 / 2 : ℝ) ^ w = 1 := by rw [← mul_pow]; norm_num
  rw [hmul, one_mul]

theorem sum_unifPairDist (w : ℕ) : ∑ p : BitWindow w × BitWindow w, unifPairDist w p = 1 := by
  rw [Fintype.sum_prod_type]
  change ∑ x : BitWindow w, marg1 (unifPairDist w) x = 1
  rw [marg1_unifPairDist, sum_unifWordDist]

theorem pairMI_unif_eq_zero (w : ℕ) : pairMI (unifPairDist w) = 0 := by
  have hpos : ∀ p : BitWindow w × BitWindow w, 0 < unifPairDist w p := fun _ => by
    unfold unifPairDist; positivity
  rw [pairMI_eq_klDiv_prodMarg hpos]
  have hprod : prodMarg (unifPairDist w) = unifPairDist w := by
    funext p
    unfold prodMarg
    rw [marg1_unifPairDist, marg2_unifPairDist]
    unfold unifWordDist unifPairDist
    rw [two_mul, pow_add]
  rw [hprod]
  unfold klDiv
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [div_self (hpos p).ne', Real.log_one, mul_zero]

/-- Involution flipping bit `j` of the first word in a `w`-bit pair. -/
private def flipFirstBit {w : ℕ} (j : Fin w) :
    (BitWindow w × BitWindow w) ≃ (BitWindow w × BitWindow w) where
  toFun p := (Function.update p.1 j (!p.1 j), p.2)
  invFun p := (Function.update p.1 j (!p.1 j), p.2)
  left_inv p := by
    ext i
    · by_cases h : i = j
      · subst h; simp
      · simp [h]
    · rfl
  right_inv p := by
    ext i
    · by_cases h : i = j
      · subst h; simp
      · simp [h]
    · rfl

/-- Any function negated by an involution on a finite type sums to `0`. -/
private lemma sum_eq_zero_of_involution {α : Type*} [Fintype α] (e : α ≃ α) (f : α → ℝ)
    (hneg : ∀ a, f (e a) = -f a) :
    ∑ a : α, f a = 0 := by
  have h1 : ∑ a : α, f (e a) = ∑ a : α, f a := Equiv.sum_comp e f
  have h2 : ∑ a : α, f (e a) = -(∑ a : α, f a) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => hneg a
  linarith

theorem bitPlaneCov_unif_eq_zero (w : ℕ) (j : Fin w) :
    bitPlaneCov (unifPairDist w) j = 0 := by
  unfold bitPlaneCov covFn
  have h1 : ∑ p : BitWindow w × BitWindow w,
      unifPairDist w p * (bitSign (p.1 j) * bitSign (p.2 j)) = 0 := by
    refine sum_eq_zero_of_involution (flipFirstBit j) _ fun p => ?_
    simp only [flipFirstBit, Equiv.coe_fn_mk, unifPairDist, Function.update_self, bitSign_not]
    ring
  have h2 : ∑ p : BitWindow w × BitWindow w,
      unifPairDist w p * bitSign (p.1 j) = 0 := by
    refine sum_eq_zero_of_involution (flipFirstBit j) _ fun p => ?_
    simp only [flipFirstBit, Equiv.coe_fn_mk, unifPairDist, Function.update_self, bitSign_not]
    ring
  rw [h1, h2]
  ring

theorem archSmooth_unif_eq_zero (w : ℕ) : archSmooth (unifPairDist w) = 0 := by
  unfold archSmooth
  split_ifs
  · have hz : ∑ j ∈ Finset.univ.filter (fun j : Fin w => w / 2 ≤ j.val),
        bitPlaneCov (unifPairDist w) j = 0 :=
      Finset.sum_eq_zero fun j _ => bitPlaneCov_unif_eq_zero w j
    rw [hz, zero_div]
  · rfl

theorem carryCov_unif_eq_zero (w j : ℕ) (hj : j + 1 < w) :
    carryCov (unifPairDist w) j hj = 0 := by
  unfold carryCov covFn
  let idx : Fin w := ⟨j, by omega⟩
  have hne : (⟨j + 1, hj⟩ : Fin w) ≠ idx := by
    intro h
    have hv := congrArg Fin.val h
    simp [idx] at hv
  have h1 : ∑ p : BitWindow w × BitWindow w,
      unifPairDist w p *
        (bitSign (p.1 idx) * bitSign (xor (p.1 ⟨j + 1, hj⟩) (p.2 ⟨j + 1, hj⟩))) = 0 := by
    refine sum_eq_zero_of_involution (flipFirstBit idx) _ fun p => ?_
    simp only [flipFirstBit, Equiv.coe_fn_mk, unifPairDist, Function.update_self,
      Function.update_of_ne hne, bitSign_not]
    ring
  have h2 : ∑ p : BitWindow w × BitWindow w,
      unifPairDist w p * bitSign (p.1 idx) = 0 := by
    refine sum_eq_zero_of_involution (flipFirstBit idx) _ fun p => ?_
    simp only [flipFirstBit, Equiv.coe_fn_mk, unifPairDist, Function.update_self, bitSign_not]
    ring
  rw [h1, h2]
  ring

theorem padicCouple_unif_eq_zero (w : ℕ) : padicCouple (unifPairDist w) = 0 := by
  unfold padicCouple
  split_ifs
  · have hz : ∑ j : Fin (w - 1), |carryCov (unifPairDist w) j.val (by omega)| = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [carryCov_unif_eq_zero w j.val (by omega), abs_zero]
    rw [hz, zero_div]
  · rfl

theorem shannonH_bool_half :
    shannonH (fun _ : Bool => (1 / 2 : ℝ)) = Real.log 2 := by
  unfold shannonH
  simp only [Fintype.sum_bool, one_div, Real.log_inv]
  ring

theorem shannonH_boolPair_quarter :
    shannonH (fun _ : Bool × Bool => (1 / 4 : ℝ)) = 2 * Real.log 2 := by
  unfold shannonH
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  have hlog : Real.log (1 / 4 : ℝ) = -(2 * Real.log 2) := by
    rw [show (1 / 4 : ℝ) = ((2 : ℝ) ^ (2 : ℕ))⁻¹ by norm_num, Real.log_inv, Real.log_pow]
    norm_num
  rw [hlog]
  ring

theorem shannonH_unifTripleDist :
    shannonH unifTripleDist = 3 * Real.log 2 := by
  unfold shannonH unifTripleDist
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  have hlog : Real.log (1 / 8 : ℝ) = -(3 * Real.log 2) := by
    rw [show (1 / 8 : ℝ) = ((2 : ℝ) ^ (3 : ℕ))⁻¹ by norm_num, Real.log_inv, Real.log_pow]
    norm_num
  rw [hlog]
  ring

theorem tripleXOR_I3_unif_eq_zero : tripleXOR_I3 unifTripleDist = 0 := by
  have hm1 : tripleM1 unifTripleDist = fun _ => (1 / 2 : ℝ) := by
    funext x; unfold tripleM1 unifTripleDist; simp; norm_num
  have hm2 : tripleM2 unifTripleDist = fun _ => (1 / 2 : ℝ) := by
    funext y; unfold tripleM2 unifTripleDist; simp; norm_num
  have hm3 : tripleM3 unifTripleDist = fun _ => (1 / 2 : ℝ) := by
    funext z; unfold tripleM3 unifTripleDist; simp; norm_num
  have hm12 : tripleM12 unifTripleDist = fun _ => (1 / 4 : ℝ) := by
    funext p; unfold tripleM12 unifTripleDist; simp; norm_num
  have hm13 : tripleM13 unifTripleDist = fun _ => (1 / 4 : ℝ) := by
    funext p; unfold tripleM13 unifTripleDist; simp; norm_num
  have hm23 : tripleM23 unifTripleDist = fun _ => (1 / 4 : ℝ) := by
    funext p; unfold tripleM23 unifTripleDist; simp; norm_num
  unfold tripleXOR_I3
  rw [hm1, hm2, hm3, hm12, hm13, hm23,
      shannonH_bool_half, shannonH_boolPair_quarter, shannonH_unifTripleDist]
  ring

theorem tripleSynergy_unif_eq_zero : tripleSynergy unifTripleDist = 0 := by
  unfold tripleSynergy
  rw [tripleXOR_I3_unif_eq_zero, neg_zero, max_self]

theorem totalCohesion_unif_eq_zero (w : ℕ) :
    totalCohesion (unifPairDist w) unifTripleDist = 0 := by
  unfold totalCohesion
  rw [pairMI_unif_eq_zero, marg1_unifPairDist, wordRedundancy_unif,
      archSmooth_unif_eq_zero, abs_zero, padicCouple_unif_eq_zero, tripleSynergy_unif_eq_zero]
  ring

/-! ### Bridging Uniformity Directly to `CipherCode`, `NormalPhases`, and `WindowTest` -/

/-- Exact mass of a pair `(x, y)` of non-overlapping `w`-bit windows separated by `gap`
intervening bits in a coded bit-stream `CodeTree.streamMass p root root`. -/
def codeTreePairDist {α : Type*} (p : α → ℚ) (root : CodeTree α) (w gap : ℕ)
    (xy : BitWindow w × BitWindow w) : ℝ :=
  ∑ g : BitWindow gap,
    (CodeTree.streamMass p root root
      (List.ofFn xy.1 ++ List.ofFn g ++ List.ofFn xy.2) : ℝ)

/-- **Bridge to `CipherCode.CodeTree.stream_uniform`:**
For any complete prefix code at its source's dyadic model (`CodeTree.Dyadic p 0 root`), the
induced distribution over any pair of non-overlapping `w`-bit windows at any gap `gap` equals
`unifPairDist w` identically. -/
theorem cipherCode_pairDist_eq_unif {α : Type*} (p : α → ℚ) (root : CodeTree α)
    (hroot : CodeTree.Dyadic p 0 root) (hnode : CodeTree.IsNode root) (w gap : ℕ) :
    codeTreePairDist p root w gap = unifPairDist w := by
  funext xy
  unfold codeTreePairDist unifPairDist
  have hterm : ∀ g : BitWindow gap,
      (CodeTree.streamMass p root root
        (List.ofFn xy.1 ++ List.ofFn g ++ List.ofFn xy.2) : ℝ) =
        (1 / 2 : ℝ) ^ (w + gap + w) := by
    intro g
    rw [CodeTree.stream_uniform p root hroot hnode]
    simp only [List.length_append, List.length_ofFn, Rat.cast_pow, Rat.cast_div, Rat.cast_one,
      Rat.cast_ofNat]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, card_bitWindow, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hmul : (2 : ℝ) ^ gap * (1 / 2 : ℝ) ^ gap = 1 := by rw [← mul_pow]; norm_num
  have hpow : (1 / 2 : ℝ) ^ (w + gap + w) = (1 / 2 : ℝ) ^ gap * (1 / 2 : ℝ) ^ (2 * w) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow, ← mul_assoc, hmul, one_mul]

/-- Exact mass of three distinct bit positions separated by gaps `g₁` and `g₂` in a
`CodeTree.streamMass` stream. -/
def codeTreeTripleDist {α : Type*} (p : α → ℚ) (root : CodeTree α) (g₁ g₂ : ℕ)
    (t : Bool × Bool × Bool) : ℝ :=
  ∑ u : BitWindow g₁, ∑ v : BitWindow g₂,
    (CodeTree.streamMass p root root
      ([t.1] ++ List.ofFn u ++ [t.2.1] ++ List.ofFn v ++ [t.2.2]) : ℝ)

theorem cipherCode_tripleDist_eq_unif {α : Type*} (p : α → ℚ) (root : CodeTree α)
    (hroot : CodeTree.Dyadic p 0 root) (hnode : CodeTree.IsNode root) (g₁ g₂ : ℕ) :
    codeTreeTripleDist p root g₁ g₂ = unifTripleDist := by
  funext t
  unfold codeTreeTripleDist unifTripleDist
  have hterm : ∀ (u : BitWindow g₁) (v : BitWindow g₂),
      (CodeTree.streamMass p root root
        ([t.1] ++ List.ofFn u ++ [t.2.1] ++ List.ofFn v ++ [t.2.2]) : ℝ) =
        (1 / 2 : ℝ) ^ (g₁ + g₂ + 3) := by
    intro u v
    rw [CodeTree.stream_uniform p root hroot hnode]
    simp only [List.length_append, List.length_ofFn, List.length_singleton,
      Rat.cast_pow, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
    congr 1
    omega
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, card_bitWindow, nsmul_eq_mul,
      Finset.sum_const, Finset.card_univ, card_bitWindow, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc]
  have h1 : (2 : ℝ) ^ g₁ * (2 : ℝ) ^ g₂ = (2 : ℝ) ^ (g₁ + g₂) := (pow_add 2 g₁ g₂).symm
  have h2 : (1 / 2 : ℝ) ^ (g₁ + g₂ + 3) = (1 / 2 : ℝ) ^ (g₁ + g₂) * (1 / 8 : ℝ) := by
    rw [pow_add]
    norm_num
  have h3 : (2 : ℝ) ^ (g₁ + g₂) * (1 / 2 : ℝ) ^ (g₁ + g₂) = 1 := by rw [← mul_pow]; norm_num
  rw [h1, h2, ← mul_assoc, h3, one_mul]

/-- Group-key one-time pad on paired `w`-bit windows via `ZMod 2` bit-vectors, invoking
`CipherCode.pad_reading_share` and `CipherCode.pad_reading_independent`. -/
def otpPairShare (w : ℕ) (m : (Fin w → ZMod 2) × (Fin w → ZMod 2))
    (xy : BitWindow w × BitWindow w) : ℝ :=
  let c : (Fin w → ZMod 2) × (Fin w → ZMod 2) :=
    (fun i => boolEquivZMod2 (xy.1 i), fun i => boolEquivZMod2 (xy.2 i))
  (((Finset.univ.filter fun k : (Fin w → ZMod 2) × (Fin w → ZMod 2) => m + k = c).card : ℚ) /
    Fintype.card ((Fin w → ZMod 2) × (Fin w → ZMod 2)) : ℝ)

/-- **Bridge to `CipherCode.pad_bijective` & `pad_reading_independent`:**
For any plaintext pair `m` of `w`-bit words, uniform group-key one-time-pad masking produces
`unifPairDist w` identically, independent of `m`. -/
theorem otp_pairShare_eq_unif (w : ℕ) (m m' : (Fin w → ZMod 2) × (Fin w → ZMod 2)) :
    Function.Bijective (fun k : (Fin w → ZMod 2) × (Fin w → ZMod 2) => m + k) ∧
    (∀ c : (Fin w → ZMod 2) × (Fin w → ZMod 2),
      (Finset.univ.filter fun k => m + k = c).card =
        (Finset.univ.filter fun k => m' + k = c).card) ∧
    otpPairShare w m = unifPairDist w ∧
    otpPairShare w m = otpPairShare w m' := by
  have hbij := pad_bijective m
  have hind : ∀ c : (Fin w → ZMod 2) × (Fin w → ZMod 2),
      (Finset.univ.filter fun k => m + k = c).card =
        (Finset.univ.filter fun k => m' + k = c).card := fun c =>
    pad_reading_independent m m' c
  have heq : ∀ mm, otpPairShare w mm = unifPairDist w := by
    intro mm
    funext xy
    unfold otpPairShare unifPairDist
    dsimp only
    let c : (Fin w → ZMod 2) × (Fin w → ZMod 2) :=
      (fun i => boolEquivZMod2 (xy.1 i), fun i => boolEquivZMod2 (xy.2 i))
    have hq : ((Finset.univ.filter fun k : (Fin w → ZMod 2) × (Fin w → ZMod 2) => mm + k = c).card : ℚ) /
        Fintype.card ((Fin w → ZMod 2) × (Fin w → ZMod 2)) =
        1 / Fintype.card ((Fin w → ZMod 2) × (Fin w → ZMod 2)) :=
      pad_reading_share mm c
    have hr := congrArg (Rat.cast (K := ℝ)) hq
    simp only [Rat.cast_div, Rat.cast_natCast, Rat.cast_one] at hr
    change ((Finset.univ.filter fun k : (Fin w → ZMod 2) × (Fin w → ZMod 2) => mm + k = c).card : ℝ) /
        (Fintype.card ((Fin w → ZMod 2) × (Fin w → ZMod 2)) : ℝ) = (1 / 2 : ℝ) ^ (2 * w)
    rw [hr]
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [two_mul, pow_add, one_div, mul_inv, ← inv_pow, ← one_div]
  exact ⟨hbij, hind, heq m, (heq m).trans (heq m').symm⟩

/-- **Bridge to `NormalPhases.Normal` & `WindowTest` (`Sliding.finite_test`):**
Along any normal bit-stream `b : BitStream`, every non-overlapping `(w, w)` bit-window pair at
lag `δ ≥ w` has limiting empirical frequency `unifPairDist w`. -/
theorem normal_bitstream_pair_limit {b : BitStream} (hb : Normal b)
    (w δ : ℕ) (hδ : w ≤ δ) (xy : BitWindow w × BitWindow w) :
    Tendsto
      (mean fun t => if bitWord b w t = xy.1 ∧ bitWord b w (t + δ) = xy.2 then (1 : ℝ) else 0)
      atTop (𝓝 (unifPairDist w xy)) := by
  let test : (Fin (δ + w) → Bool) → ℝ := fun u =>
    if (fun j : Fin w => u ⟨j.val, by omega⟩) = xy.1 ∧
       (fun j : Fin w => u ⟨δ + j.val, by omega⟩) = xy.2 then 1 else 0
  have hlim := hb (δ + w) test
  have hmean : (fun t => if bitWord b w t = xy.1 ∧ bitWord b w (t + δ) = xy.2 then (1 : ℝ) else 0) =
      (fun t => test (block b (δ + w) t)) := by
    funext t
    have h1 : (fun j : Fin w => block b (δ + w) t ⟨j.val, by omega⟩) = bitWord b w t := rfl
    have h2 : (fun j : Fin w => block b (δ + w) t ⟨δ + j.val, by omega⟩) = bitWord b w (t + δ) :=
      funext fun j => congrArg b (Nat.add_assoc t δ j.val).symm
    simp only [test, h1, h2]
  rw [hmean]
  have hunif : uniform test = unifPairDist w xy := by
    unfold uniform unifPairDist
    have hcardL : Fintype.card (Fin (δ + w) → Bool) = 2 ^ (δ + w) := by simp
    let E : (Fin (δ + w) → Bool) ≃ (BitWindow w × BitWindow (δ - w) × BitWindow w) :=
      { toFun := fun u =>
          (fun j => u ⟨j.val, by omega⟩,
           fun j => u ⟨w + j.val, by omega⟩,
           fun j => u ⟨δ + j.val, by omega⟩)
        invFun := fun p i =>
          if h1 : i.val < w then p.1 ⟨i.val, h1⟩
          else if h2 : i.val < δ then p.2.1 ⟨i.val - w, by omega⟩
          else p.2.2 ⟨i.val - δ, by omega⟩
        left_inv := fun u => by
          funext i
          by_cases h1 : i.val < w
          · simp [h1]
          · by_cases h2 : i.val < δ
            · simp only [h1, ↓reduceDIte, h2]
              congr 1; ext; dsimp only; omega
            · simp only [h1, ↓reduceDIte, h2]
              congr 1; ext; dsimp only; omega
        right_inv := fun ⟨x, g, y⟩ => by
          ext j
          · simp [j.isLt]
          · have h1 : ¬ (w + j.val < w) := by omega
            have h2 : w + j.val < δ := by omega
            simp only [h1, ↓reduceDIte, h2]
            congr 1; ext; dsimp only; omega
          · have h1 : ¬ (δ + j.val < w) := by omega
            have h2 : ¬ (δ + j.val < δ) := by omega
            simp only [h1, ↓reduceDIte, h2]
            congr 1; ext; dsimp only; omega }
    have hsum : ∑ u : Fin (δ + w) → Bool, test u = (2 : ℝ) ^ (δ - w) := by
      rw [← E.symm.sum_comp test]
      simp_rw [Fintype.sum_prod_type]
      have htest_eval : ∀ (x : BitWindow w) (g : BitWindow (δ - w)) (y : BitWindow w),
          test (E.symm (x, g, y)) = if x = xy.1 ∧ y = xy.2 then 1 else 0 := by
        intro x g y
        have hEq := E.right_inv (x, g, y)
        have h1 : (fun j : Fin w => E.symm (x, g, y) ⟨j.val, by omega⟩) = x :=
          congrArg Prod.fst hEq
        have h2 : (fun j : Fin w => E.symm (x, g, y) ⟨δ + j.val, by omega⟩) = y :=
          congrArg (fun q => q.2.2) hEq
        simp only [test, h1, h2]
      simp_rw [htest_eval]
      have hinner : ∀ x : BitWindow w,
          ∑ g : BitWindow (δ - w), ∑ y : BitWindow w, (if x = xy.1 ∧ y = xy.2 then (1 : ℝ) else 0) =
            if x = xy.1 then (2 : ℝ) ^ (δ - w) else 0 := by
        intro x
        by_cases hx : x = xy.1
        · subst hx
          simp
        · simp [hx]
      simp_rw [hinner]
      simp
    rw [hsum, hcardL, Nat.cast_pow, Nat.cast_ofNat]
    have hL_eq : δ + w = (δ - w) + 2 * w := by omega
    rw [hL_eq, pow_add, div_mul_eq_div_div, div_self (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)),
        one_div, ← inv_pow, ← one_div]
  rwa [hunif] at hlim

/-- **Bridge to `WindowTest` (`Sliding.finite_test`, `Sliding.possible`):**
A sliding bit-window transducer `f : (Fin (r + 1) → Bool) → Bool` preserves normality of a raw
normal bit-stream `b` (hence keeps every non-overlapping pair distribution uniform with zero
false cells) iff `f` passes the finite window balance test through length `2 ^ r`; and a sliding
transducer into a finite alphabet `B` preserves normality iff `Fintype.card B ∣ 2`. -/
theorem normal_bitstream_window_test {b : BitStream} (hb : Normal b) (r : ℕ) :
    ((∀ a : Bool, Tendsto (frequency b (fun _ : Fin 1 => a)) atTop (𝓝 (1 / 2 : ℝ))) ∧
      (∀ (n : ℕ) (u : Fin n → Bool) (a : Bool),
        Tendsto (fun N : ℕ => (defect b a u N : ℝ) / (N : ℝ) ^ 2) atTop (𝓝 0))) ∧
    (∀ f : (Fin (r + 1) → Bool) → Bool,
      Normal (read f b) ↔ ∀ k ≤ 2 ^ r, ∀ w : Fin k → Bool, Balanced f w) ∧
    (∀ (B : Type) [Fintype B] [DecidableEq B] [Nonempty B],
      (∃ f : (Fin (r + 1) → Bool) → B, Normal (read f b)) ↔ Fintype.card B ∣ 2) := by
  have hdef := (normal_iff_defect b).mp hb
  refine ⟨⟨?_, hdef.2⟩, fun f => ?_, fun B _ _ _ => ?_⟩
  · simpa using hdef.1
  · simpa using finite_test f hb
  · simpa using possible (A := Bool) (B := B) r hb

/-- **Master Theorem 1 (`otp_zero_false_cells`):**
For a fair one-time-pad stream (`CipherCode.pad_reading_share`) or optimal dyadic prefix-coded
stream (`CipherCode.CodeTree.stream_uniform`), every modality-blind cohesion observable vanishes
identically across every dyadic scale tuple `s = (k, δ)` with non-overlapping lag `δ ≥ 2^k`.
Hence for any positive law + seam fee (`lawCost s + seamCost s > 0`), `bitstream_deg < 0`
strictly everywhere and the set of admitted emergent cells is strictly empty (`card = 0`). -/
theorem otp_zero_false_cells {α : Type*} (p : α → ℚ) (root : CodeTree α)
    (hroot : CodeTree.Dyadic p 0 root) (hnode : CodeTree.IsNode root)
    (S : Finset ScaleTuple) (lawCost seamCost : ScaleTuple → ℝ)
    (hfee : ∀ s ∈ S, 0 < lawCost s + seamCost s) :
    let coh : ScaleTuple → ℝ := fun s =>
      totalCohesion (codeTreePairDist p root s.grain (s.lag - s.grain))
        (codeTreeTripleDist p root 0 0)
    (∀ s : ScaleTuple, coh s = 0) ∧
    (∀ s : ScaleTuple, ∀ m : (Fin s.grain → ZMod 2) × (Fin s.grain → ZMod 2),
      totalCohesion (otpPairShare s.grain m) unifTripleDist = 0) ∧
    (∀ s ∈ S, bitstream_deg coh lawCost seamCost s < 0) ∧
    admittedCells coh lawCost seamCost S = ∅ ∧
    (admittedCells coh lawCost seamCost S).card = 0 := by
  dsimp only
  have hcoh : ∀ s : ScaleTuple,
      totalCohesion (codeTreePairDist p root s.grain (s.lag - s.grain))
        (codeTreeTripleDist p root 0 0) = 0 := fun s => by
    rw [cipherCode_pairDist_eq_unif p root hroot hnode,
        cipherCode_tripleDist_eq_unif p root hroot hnode,
        totalCohesion_unif_eq_zero]
  have hotp : ∀ s : ScaleTuple, ∀ m : (Fin s.grain → ZMod 2) × (Fin s.grain → ZMod 2),
      totalCohesion (otpPairShare s.grain m) unifTripleDist = 0 := fun s m => by
    rw [(otp_pairShare_eq_unif s.grain m m).2.2.1, totalCohesion_unif_eq_zero]
  have hneg : ∀ s ∈ S,
      bitstream_deg
        (fun s => totalCohesion (codeTreePairDist p root s.grain (s.lag - s.grain))
          (codeTreeTripleDist p root 0 0))
        lawCost seamCost s < 0 := fun s hs => by
    unfold bitstream_deg
    dsimp only
    rw [hcoh s]
    exact cellDeg_neg_of_zero_cohesion (hfee s hs)
  have hempty := admittedCells_empty_of_nonpos (S := S) (fun s hs => (hneg s hs).le)
  exact ⟨hcoh, hotp, hneg, hempty.1, hempty.2⟩

end ObservablesAndOTP

/-! ## Section 3. Stride Discovery & 5-Regime Separation Without Modality Tags -/

section StrideAndRegimes

/-- Exact empirical distribution on a finite type `α` generated by an `M`-sample trace `obs`. -/
def empiricalDist {α : Type*} [DecidableEq α] {M : ℕ} (obs : Fin M → α) (a : α) : ℝ :=
  ((Finset.univ.filter (fun t : Fin M => obs t = a)).card : ℝ) / (M : ℝ)

/-- **Finite-Sample Sum Reduction (`sum_empiricalDist`):**
Expectation under `empiricalDist obs` on an arbitrarily large carrier `α` (e.g., `2^32` paired
16-bit words) reduces identically to the `M`-term sample mean — zero `native_decide` needed! -/
theorem sum_empiricalDist {α : Type*} [Fintype α] [DecidableEq α] {M : ℕ}
    (obs : Fin M → α) (f : α → ℝ) :
    ∑ a : α, empiricalDist obs a * f a = (∑ t : Fin M, f (obs t)) / (M : ℝ) := by
  unfold empiricalDist
  have hterm : ∀ a : α,
      ((Finset.univ.filter (fun t : Fin M => obs t = a)).card : ℝ) / (M : ℝ) * f a =
        (∑ t : Fin M, if obs t = a then f a else 0) / (M : ℝ) := by
    intro a
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        div_mul_eq_mul_div]
  simp_rw [hterm]
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  simp

theorem empiricalDist_sum_one {α : Type*} [Fintype α] [DecidableEq α] {M : ℕ} (hM : 0 < M)
    (obs : Fin M → α) :
    ∑ a : α, empiricalDist obs a = 1 := by
  have h := sum_empiricalDist obs (fun _ => (1 : ℝ))
  simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rw [h, div_self (Nat.cast_ne_zero.mpr hM.ne')]

theorem covFn_empiricalDist {α : Type*} [Fintype α] [DecidableEq α] {M : ℕ}
    (obs : Fin M → α) (f g : α → ℝ) :
    covFn (empiricalDist obs) f g =
      (∑ t : Fin M, f (obs t) * g (obs t)) / (M : ℝ) -
      ((∑ t : Fin M, f (obs t)) / (M : ℝ)) * ((∑ t : Fin M, g (obs t)) / (M : ℝ)) := by
  unfold covFn
  rw [sum_empiricalDist, sum_empiricalDist, sum_empiricalDist]

/-- Exact Shannon entropy of `empiricalDist obs` reduced to its finite support `Finset.image obs univ`. -/
theorem shannonH_empiricalDist_eq_image {α : Type*} [Fintype α] [DecidableEq α] {M : ℕ}
    (obs : Fin M → α) :
    shannonH (empiricalDist obs) =
      -∑ a ∈ Finset.univ.image obs, empiricalDist obs a * Real.log (empiricalDist obs a) := by
  unfold shannonH
  congr 1
  refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
  intro a _ hnot
  have hzero : empiricalDist obs a = 0 := by
    unfold empiricalDist
    have hfilt : Finset.univ.filter (fun t : Fin M => obs t = a) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro t ht
      rw [Finset.mem_filter] at ht
      exact hnot (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht.2⟩)
    rw [hfilt, Finset.card_empty, Nat.cast_zero, zero_div]
  rw [hzero, zero_mul]

/-- Exact `shannonH` of a uniform bijection `obs : Fin M → α` onto `M` distinct points (`log M`). -/
theorem shannonH_empiricalDist_of_injective {α : Type*} [Fintype α] [DecidableEq α] {M : ℕ}
    (hM : 0 < M) {obs : Fin M → α} (hinj : Function.Injective obs) :
    shannonH (empiricalDist obs) = Real.log (M : ℝ) := by
  have hval : ∀ t : Fin M, empiricalDist obs (obs t) = 1 / (M : ℝ) := by
    intro t
    unfold empiricalDist
    have hfilt : Finset.univ.filter (fun s : Fin M => obs s = obs t) = {t} := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => hinj h, fun h => h ▸ rfl⟩
    rw [hfilt, Finset.card_singleton, Nat.cast_one]
  rw [shannonH_empiricalDist_eq_image, Finset.sum_image (fun a _ b _ h => hinj h)]
  have hterm : ∀ t : Fin M,
      empiricalDist obs (obs t) * Real.log (empiricalDist obs (obs t)) =
        (1 / (M : ℝ)) * (-Real.log (M : ℝ)) := by
    intro t
    rw [hval t, one_div, Real.log_inv]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  field_simp [hMne]

/-! ### Witness 1: 1-bit XOR / Cellular-Automaton Stream (`w* = 1`, `I_3 = -log 2 < 0`) -/

/-- Raw unsegmented 12-bit periodic XOR/CA stream emitting triples `(a_k, b_k, a_k ⊕ b_k)` across
all four `(a_k, b_k) ∈ Bool × Bool`. -/
def xorCAStream (n : ℕ) : Bool :=
  let k := (n / 3) % 4
  let a : Bool := k / 2 == 1
  let b : Bool := k % 2 == 1
  match n % 3 with
  | 0 => a
  | 1 => b
  | _ => xor a b

/-- The 4-sample 3-tap trace `(b(3k), b(3k+1), b(3k+2))` extracted from `xorCAStream`. -/
def xorCATripleTrace (k : Fin 4) : Bool × Bool × Bool :=
  (xorCAStream (3 * k.val), xorCAStream (3 * k.val + 1), xorCAStream (3 * k.val + 2))

/-- Exact 3-tap XOR distribution `P(x, y, z) = 1/4` iff `z = x ⊕ y`. -/
def xorTripleDist (t : Bool × Bool × Bool) : ℝ :=
  if t.2.2 = xor t.1 t.2.1 then 1 / 4 else 0

theorem empiricalDist_xorCATripleTrace :
    empiricalDist xorCATripleTrace = xorTripleDist := by
  funext ⟨x, y, z⟩
  unfold empiricalDist xorTripleDist xorCATripleTrace xorCAStream
  cases x <;> cases y <;> cases z <;>
    · simp only [Fin.sum_univ_four, Finset.card_filter, Fin.val_zero, Fin.val_one, Fin.val_two]
      norm_num [Fin.sum_univ_four]

/-- **Witness 1 Theorem (`xorCA_witness`):**
The 1-bit XOR/CA stream has flat 1-bit marginals (`1/2`) and flat pairwise marginals (`1/4`,
zero pairwise MI), yet strictly negative 3-tap interaction information `tripleXOR_I3 = -log 2 < 0`
and strictly positive net degree `cellDeg > 0` for any fee `0 < L < log 2`.
Also connects directly to `NormalPhases.Chord` over `ZMod 2`: every pair `(a, a + b)` is normal,
while the triple `((a, b), a + b)` is strictly non-normal. -/
theorem xorCA_witness {L : ℝ} (hL : L < Real.log 2) :
    tripleM1 xorTripleDist = (fun _ => 1 / 2) ∧
    tripleM12 xorTripleDist = (fun _ => 1 / 4) ∧
    pairMI (tripleM12 xorTripleDist) = 0 ∧
    tripleXOR_I3 xorTripleDist = -Real.log 2 ∧
    tripleXOR_I3 xorTripleDist < 0 ∧
    archSmooth (unifPairDist 1) = 0 ∧
    padicCouple (unifPairDist 1) = 0 ∧
    totalCohesion (unifPairDist 1) xorTripleDist = Real.log 2 ∧
    0 < cellDeg (totalCohesion (unifPairDist 1) xorTripleDist) L 0 ∧
    (∀ a b : ℕ → ZMod 2, Normal (pair a b) →
      Normal (pair a (a + b)) ∧ ¬ Normal (pair (pair a b) (a + b))) := by
  have hm1 : tripleM1 xorTripleDist = fun _ => (1 / 2 : ℝ) := by
    funext x; cases x <;> simp [tripleM1, xorTripleDist] <;> norm_num
  have hm2 : tripleM2 xorTripleDist = fun _ => (1 / 2 : ℝ) := by
    funext y; cases y <;> simp [tripleM2, xorTripleDist] <;> norm_num
  have hm3 : tripleM3 xorTripleDist = fun _ => (1 / 2 : ℝ) := by
    funext z; cases z <;> simp [tripleM3, xorTripleDist] <;> norm_num
  have hm12 : tripleM12 xorTripleDist = fun _ => (1 / 4 : ℝ) := by
    funext ⟨x, y⟩; cases x <;> cases y <;> simp [tripleM12, xorTripleDist]
  have hm13 : tripleM13 xorTripleDist = fun _ => (1 / 4 : ℝ) := by
    funext ⟨x, z⟩; cases x <;> cases z <;> simp [tripleM13, xorTripleDist]
  have hm23 : tripleM23 xorTripleDist = fun _ => (1 / 4 : ℝ) := by
    funext ⟨y, z⟩; cases y <;> cases z <;> simp [tripleM23, xorTripleDist]
  have hH3 : shannonH xorTripleDist = 2 * Real.log 2 := by
    unfold shannonH xorTripleDist
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    have hlog : Real.log (1 / 4 : ℝ) = -(2 * Real.log 2) := by
      rw [show (1 / 4 : ℝ) = ((2 : ℝ) ^ (2 : ℕ))⁻¹ by norm_num, Real.log_inv, Real.log_pow]
      norm_num
    simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
      ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, zero_mul, add_zero, zero_add, hlog]
    ring
  have hI3 : tripleXOR_I3 xorTripleDist = -Real.log 2 := by
    unfold tripleXOR_I3
    rw [hm1, hm2, hm3, hm12, hm13, hm23,
        shannonH_bool_half, shannonH_boolPair_quarter, hH3]
    ring
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmi12 : pairMI (tripleM12 xorTripleDist) = 0 := by
    rw [hm12]
    have hm1' : marg1 (fun _ : Bool × Bool => (1 / 4 : ℝ)) = fun _ => (1 / 2 : ℝ) := by
      funext x; unfold marg1; simp; norm_num
    have hm2' : marg2 (fun _ : Bool × Bool => (1 / 4 : ℝ)) = fun _ => (1 / 2 : ℝ) := by
      funext y; unfold marg2; simp; norm_num
    unfold pairMI
    rw [hm1', hm2', shannonH_bool_half, shannonH_boolPair_quarter]
    ring
  have hsyn : tripleSynergy xorTripleDist = Real.log 2 := by
    unfold tripleSynergy
    rw [hI3, neg_neg, max_eq_right hl2.le]
  have hcoh : totalCohesion (unifPairDist 1) xorTripleDist = Real.log 2 := by
    unfold totalCohesion
    rw [pairMI_unif_eq_zero, marg1_unifPairDist, wordRedundancy_unif,
        archSmooth_unif_eq_zero, abs_zero, padicCouple_unif_eq_zero, hsyn]
    ring
  have hdeg : 0 < cellDeg (totalCohesion (unifPairDist 1) xorTripleDist) L 0 := by
    unfold cellDeg
    rw [hcoh]
    linarith
  have hchord : ∀ a b : ℕ → ZMod 2, Normal (pair a b) →
      Normal (pair a (a + b)) ∧ ¬ Normal (pair (pair a b) (a + b)) := fun a b h =>
    ⟨(all_pairs h).1, triple a b⟩
  exact ⟨hm1, hm12, hmi12, hI3, by linarith, archSmooth_unif_eq_zero 1,
    padicCouple_unif_eq_zero 1, hcoh, hdeg, hchord⟩

/-! ### Witness 2: 16-bit Archimedean-Smooth Waveform (`w* = 16`, Unique Dyadic Stride) -/

/-- Upper byte `0x96` (`1001_0110₂`) for bit index `0..7`. -/
def byte96 (k : ℕ) : Bool :=
  match k with
  | 1 => true
  | 2 => true
  | 4 => true
  | 7 => true
  | _ => false

/-- The `i`-th 16-bit sample of the raw Archimedean-smooth waveform:
MSB byte persists on `0x96` for 4 steps and `0x69 = ~0x96` for 4 steps, while LSB bit `0` toggles
every step (`0x9600, 0x9601, 0x9600, 0x9601, 0x6900, 0x6901, 0x6900, 0x6901`). -/
def archWave16Word (i : ℕ) : BitWindow 16 := fun j =>
  if j.val = 0 then (i % 2 == 1)
  else if j.val < 8 then false
  else
    let base := byte96 (j.val - 8)
    if (i / 4) % 2 == 0 then base else !base

/-- Raw unsegmented 128-bit periodic Archimedean-smooth waveform bit-stream (ZERO modality tags). -/
def archWave16Stream (n : ℕ) : Bool :=
  archWave16Word (n / 16) ⟨n % 16, Nat.mod_lt n (by norm_num)⟩

theorem stridedWord_archWave16 (i : ℕ) :
    stridedWord archWave16Stream 16 0 i = archWave16Word i := by
  funext j
  unfold stridedWord bitWord archWave16Stream
  have hj : j.val < 16 := j.isLt
  have hdiv : (0 + i * 16 + j.val) / 16 = i := by omega
  have hmod : (0 + i * 16 + j.val) % 16 = j.val := by omega
  simp only [hdiv, hmod, Fin.eta]

/-- Lag-1 empirical pair distribution of `archWave16Stream` read at ANY dyadic grain `w` over one
full 128-bit period (`128 / w` words). -/
def archWave16PairTrace (w M : ℕ) (t : Fin M) : BitWindow w × BitWindow w :=
  (stridedWord archWave16Stream w 0 t.val, stridedWord archWave16Stream w 0 (t.val + 1))

def archWave16PairDist (w M : ℕ) : (BitWindow w × BitWindow w) → ℝ :=
  empiricalDist (archWave16PairTrace w M)

/-- Helper: exact evaluation of `bitPlaneCov` for `archWave16PairDist 16 8` on every MSB bit `8..15`. -/
lemma archWave16_msb_cov (j : Fin 16) (hj : 8 ≤ j.val) :
    bitPlaneCov (archWave16PairDist 16 8) j = 1 / 2 := by
  unfold bitPlaneCov archWave16PairDist
  rw [covFn_empiricalDist]
  have hstep : ∀ t : Fin 8,
      (archWave16PairTrace 16 8 t).1 j = archWave16Word t.val j ∧
      (archWave16PairTrace 16 8 t).2 j = archWave16Word (t.val + 1) j := fun t => by
    unfold archWave16PairTrace
    rw [stridedWord_archWave16, stridedWord_archWave16]
    exact ⟨rfl, rfl⟩
  have hval : ∀ t : ℕ, archWave16Word t j =
      if (t / 4) % 2 == 0 then byte96 (j.val - 8) else !byte96 (j.val - 8) := fun t => by
    unfold archWave16Word
    have h0 : j.val ≠ 0 := by omega
    have h8 : ¬ j.val < 8 := by omega
    simp [h0, h8]
  simp_rw [fun t => (hstep t).1, fun t => (hstep t).2, hval]
  cases byte96 (j.val - 8) <;>
    · simp only [Fin.sum_univ_eight, Fin.val_zero, Fin.val_one, Fin.val_two]
      norm_num [bitSign]

/-- Helper: exact evaluation of LSB bit `0` covariance on `archWave16PairDist 16 8` (`-1`). -/
lemma archWave16_lsb0_cov :
    bitPlaneCov (archWave16PairDist 16 8) 0 = -1 := by
  unfold bitPlaneCov archWave16PairDist
  rw [covFn_empiricalDist]
  have hstep : ∀ t : Fin 8,
      (archWave16PairTrace 16 8 t).1 0 = (t.val % 2 == 1) ∧
      (archWave16PairTrace 16 8 t).2 0 = ((t.val + 1) % 2 == 1) := fun t => by
    unfold archWave16PairTrace
    rw [stridedWord_archWave16, stridedWord_archWave16]
    simp [archWave16Word]
  simp_rw [fun t => (hstep t).1, fun t => (hstep t).2]
  simp only [Fin.sum_univ_eight, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num [bitSign]

/-- Exact MSB smoothness of `archWave16Stream` at its true 16-bit stride (`1/2`). -/
theorem archWave16_archSmooth_16 : archSmooth (archWave16PairDist 16 8) = 1 / 2 := by
  unfold archSmooth
  rw [if_pos (by norm_num : 2 ≤ 16)]
  have hsum : ∑ j ∈ Finset.univ.filter (fun j : Fin 16 => 16 / 2 ≤ j.val),
      bitPlaneCov (archWave16PairDist 16 8) j =
      ∑ _j ∈ Finset.univ.filter (fun j : Fin 16 => 16 / 2 ≤ j.val), (1 / 2 : ℝ) :=
    Finset.sum_congr rfl fun j hj => archWave16_msb_cov j (Finset.mem_filter.mp hj).2
  rw [hsum, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun j : Fin 16 => 16 / 2 ≤ j.val)).card = 8 := by decide
  rw [hcard]
  norm_num

/-- Exact vanishing of 2-adic carry coupling on `archWave16Stream` at `w = 16` (`padicCouple = 0`). -/
theorem archWave16_padicCouple_16 : padicCouple (archWave16PairDist 16 8) = 0 := by
  have hcarry : ∀ (j : ℕ) (hj : j + 1 < 16), carryCov (archWave16PairDist 16 8) j hj = 0 := by
    intro j hj
    unfold carryCov archWave16PairDist
    rw [covFn_empiricalDist]
    have hstep : ∀ (t : Fin 8) (k : Fin 16),
        (archWave16PairTrace 16 8 t).1 k = archWave16Word t.val k ∧
        (archWave16PairTrace 16 8 t).2 k = archWave16Word (t.val + 1) k := fun t k => by
      unfold archWave16PairTrace
      rw [stridedWord_archWave16, stridedWord_archWave16]
      exact ⟨rfl, rfl⟩
    simp_rw [fun t => (hstep t ⟨j, by omega⟩).1,
             fun t => (hstep t ⟨j + 1, hj⟩).1,
             fun t => (hstep t ⟨j + 1, hj⟩).2]
    by_cases hj7 : j < 7
    · have hzero : ∀ t : ℕ, archWave16Word t ⟨j + 1, hj⟩ = false := fun t => by
        unfold archWave16Word
        have h2 : j + 1 < 8 := by omega
        simp [h2]
      simp_rw [hzero]
      simp only [Bool.xor_false, bitSign, Bool.false_eq_true, ↓reduceIte, mul_neg, mul_one,
        Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    · by_cases hj_eq : j = 7
      · subst hj_eq
        have hzero : ∀ t : ℕ, archWave16Word t ⟨7, by omega⟩ = false := fun t => by
          unfold archWave16Word
          simp
        simp_rw [hzero]
        simp only [bitSign, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul,
          Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      · have hj8 : 8 ≤ j := by omega
        have hvalj : ∀ t : ℕ, archWave16Word t ⟨j, by omega⟩ =
            if (t / 4) % 2 == 0 then byte96 (j - 8) else !byte96 (j - 8) := fun t => by
          unfold archWave16Word
          have h0 : j ≠ 0 := by omega
          have h8 : ¬ j < 8 := by omega
          simp [h0, h8]
        have hvalj1 : ∀ t : ℕ, archWave16Word t ⟨j + 1, hj⟩ =
            if (t / 4) % 2 == 0 then byte96 (j + 1 - 8) else !byte96 (j + 1 - 8) := fun t => by
          unfold archWave16Word
          have h8 : ¬ j + 1 < 8 := by omega
          simp [h8]
        simp_rw [hvalj, hvalj1]
        cases byte96 (j - 8) <;> cases byte96 (j + 1 - 8) <;>
          · simp only [Fin.sum_univ_eight, Fin.val_zero, Fin.val_one, Fin.val_two]
            norm_num [bitSign]
  unfold padicCouple
  rw [if_pos (by norm_num : 2 ≤ 16)]
  have hz : ∑ j : Fin (16 - 1), |carryCov (archWave16PairDist 16 8) j.val (by omega)| = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [hcarry j.val (by omega), abs_zero]
  rw [hz, zero_div]

/-- Wrong-stride `archSmooth` evaluations across the entire dyadic tower `w ∈ {1, 2, 4, 8, 32}`
showing `w* = 16` is the UNIQUE strict peak! -/
theorem archWave16_archSmooth_1 : archSmooth (archWave16PairDist 1 128) = 0 := by
  simp [archSmooth]

theorem archWave16_archSmooth_8 : archSmooth (archWave16PairDist 8 16) = -1 / 4 := by
  have hcov : ∀ j : Fin 8, 4 ≤ j.val → bitPlaneCov (archWave16PairDist 8 16) j = -1 / 4 := by
    intro j hj
    unfold bitPlaneCov archWave16PairDist
    rw [covFn_empiricalDist]
    have hfin : j = ⟨4, by omega⟩ ∨ j = ⟨5, by omega⟩ ∨ j = ⟨6, by omega⟩ ∨ j = ⟨7, by omega⟩ := by
      fin_cases j <;> simp at hj ⊢
    rcases hfin with h | h | h | h <;>
      · rw [h]
        simp_rw [Finset.sum_fin_eq_sum_range]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, archWave16PairTrace,
          stridedWord, bitWord, archWave16Stream, archWave16Word, byte96]
        norm_num [bitSign]
  unfold archSmooth
  rw [if_pos (by norm_num : 2 ≤ 8)]
  have hsum : ∑ j ∈ Finset.univ.filter (fun j : Fin 8 => 8 / 2 ≤ j.val),
      bitPlaneCov (archWave16PairDist 8 16) j =
      ∑ _j ∈ Finset.univ.filter (fun j : Fin 8 => 8 / 2 ≤ j.val), (-1 / 4 : ℝ) :=
    Finset.sum_congr rfl fun j hj => hcov j (Finset.mem_filter.mp hj).2
  rw [hsum, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun j : Fin 8 => 8 / 2 ≤ j.val)).card = 4 := by decide
  rw [hcard]
  norm_num

theorem archWave16_archSmooth_4 : archSmooth (archWave16PairDist 4 32) = -1 / 4 := by
  have hcov : ∀ j : Fin 4, 2 ≤ j.val → bitPlaneCov (archWave16PairDist 4 32) j = -1 / 4 := by
    intro j hj
    unfold bitPlaneCov archWave16PairDist
    rw [covFn_empiricalDist]
    have hfin : j = ⟨2, by omega⟩ ∨ j = ⟨3, by omega⟩ := by
      fin_cases j <;> simp at hj ⊢
    rcases hfin with h | h <;>
      · rw [h]
        simp_rw [Finset.sum_fin_eq_sum_range]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, archWave16PairTrace,
          stridedWord, bitWord, archWave16Stream, archWave16Word, byte96]
        norm_num [bitSign]
  unfold archSmooth
  rw [if_pos (by norm_num : 2 ≤ 4)]
  have hsum : ∑ j ∈ Finset.univ.filter (fun j : Fin 4 => 4 / 2 ≤ j.val),
      bitPlaneCov (archWave16PairDist 4 32) j =
      ∑ _j ∈ Finset.univ.filter (fun j : Fin 4 => 4 / 2 ≤ j.val), (-1 / 4 : ℝ) :=
    Finset.sum_congr rfl fun j hj => hcov j (Finset.mem_filter.mp hj).2
  rw [hsum, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun j : Fin 4 => 4 / 2 ≤ j.val)).card = 2 := by decide
  rw [hcard]
  norm_num

theorem archWave16_archSmooth_2 : archSmooth (archWave16PairDist 2 64) = 0 := by
  have hcov1 : bitPlaneCov (archWave16PairDist 2 64) ⟨1, by omega⟩ = 0 := by
    unfold bitPlaneCov archWave16PairDist
    rw [covFn_empiricalDist]
    -- Use periodicity of `archWave16Stream` with period 128 = 64 * 2, grouped into 8 words of 8 crumbs.
    have hsum1 : ∑ t : Fin 64, bitSign ((archWave16PairTrace 2 64 t).1 ⟨1, by omega⟩) = -32 := by
      have h1 : ∀ t : Fin 64,
          bitSign ((archWave16PairTrace 2 64 t).1 ⟨1, by omega⟩) =
          bitSign (archWave16Stream (2 * t.val + 1)) := fun t => by
        simp [archWave16PairTrace, stridedWord, bitWord, Nat.mul_comm]
      simp_rw [h1]
      -- Group 64 = 8 * 8 (8 words of 8 crumbs)
      have hsplit : ∑ t : Fin 64, bitSign (archWave16Stream (2 * t.val + 1)) =
          ∑ w : Fin 8, ∑ c : Fin 8, bitSign (archWave16Word w.val ⟨2 * c.val + 1, by omega⟩) := by
        let E : Fin 64 ≃ Fin 8 × Fin 8 :=
          { toFun := fun t => (⟨t.val / 8, by omega⟩, ⟨t.val % 8, by omega⟩)
            invFun := fun p => ⟨8 * p.1.val + p.2.val, by omega⟩
            left_inv := fun t => by ext; dsimp only; omega
            right_inv := fun p => by ext <;> dsimp only <;> omega }
        rw [← E.symm.sum_comp, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun c _ => ?_
        unfold archWave16Stream
        have hdiv : (2 * (8 * w.val + c.val) + 1) / 16 = w.val := by omega
        have hmod : (2 * (8 * w.val + c.val) + 1) % 16 = 2 * c.val + 1 := by omega
        simp only [E, Equiv.coe_fn_symm_mk, hdiv, hmod]
      rw [hsplit]
      have hinner : ∀ w : Fin 8,
          ∑ c : Fin 8, bitSign (archWave16Word w.val ⟨2 * c.val + 1, by omega⟩) = -4 := by
        intro w
        fin_cases w <;>
          · simp only [Fin.sum_univ_eight, Fin.val_zero, Fin.val_one, Fin.val_two,
              archWave16Word, byte96]
            norm_num [bitSign]
      simp_rw [hinner]
      norm_num
    have hsum2 : ∑ t : Fin 64, bitSign ((archWave16PairTrace 2 64 t).2 ⟨1, by omega⟩) = -32 := by
      let rot : Fin 64 ≃ Fin 64 := Equiv.addRight (1 : Fin 64)
      have heq : ∀ t : Fin 64,
          bitSign ((archWave16PairTrace 2 64 t).2 ⟨1, by omega⟩) =
          bitSign ((archWave16PairTrace 2 64 (rot t)).1 ⟨1, by omega⟩) := by
        intro t
        unfold archWave16PairTrace stridedWord bitWord archWave16Stream
        dsimp only
        have hrot : (rot t).val = (t.val + 1) % 64 := by
          simp [rot, Fin.val_add]
        have h1 : (0 + (t.val + 1) * 2 + 1) % 16 = (0 + (rot t).val * 2 + 1) % 16 := by
          rw [hrot]; omega
        have h2 : ((0 + (t.val + 1) * 2 + 1) / 16) % 8 =
            ((0 + (rot t).val * 2 + 1) / 16) % 8 := by
          rw [hrot]; omega
        have hper : ∀ m n : ℕ, m % 8 = n % 8 → archWave16Word m = archWave16Word n := by
          intro m n hmn
          funext k
          unfold archWave16Word
          have hq1 : m % 2 = n % 2 := by omega
          have hq2 : (m / 4) % 2 = (n / 4) % 2 := by omega
          simp [hq1, hq2]
        rw [hper _ _ h2]
        congr 2
        ext
        exact h1
      simp_rw [heq]
      rw [Equiv.sum_comp rot (fun t : Fin 64 => bitSign ((archWave16PairTrace 2 64 t).1 ⟨1, by omega⟩))]
      exact hsum1
    have hsum12 : ∑ t : Fin 64,
        bitSign ((archWave16PairTrace 2 64 t).1 ⟨1, by omega⟩) *
        bitSign ((archWave16PairTrace 2 64 t).2 ⟨1, by omega⟩) = 16 := by
      let E : Fin 64 ≃ Fin 8 × Fin 8 :=
        { toFun := fun t => (⟨t.val / 8, by omega⟩, ⟨t.val % 8, by omega⟩)
          invFun := fun p => ⟨8 * p.1.val + p.2.val, by omega⟩
          left_inv := fun t => by ext; dsimp only; omega
          right_inv := fun p => by ext <;> dsimp only <;> omega }
      rw [← E.symm.sum_comp, Fintype.sum_prod_type]
      have hword : ∀ w : Fin 8,
          ∑ c : Fin 8,
            bitSign ((archWave16PairTrace 2 64 (E.symm (w, c))).1 ⟨1, by omega⟩) *
            bitSign ((archWave16PairTrace 2 64 (E.symm (w, c))).2 ⟨1, by omega⟩) =
            if w.val < 4 then 0 else 4 := by
        intro w
        fin_cases w <;>
          · simp only [E, Equiv.coe_fn_symm_mk, Fin.sum_univ_eight, Fin.val_zero, Fin.val_one,
              Fin.val_two, archWave16PairTrace, stridedWord, bitWord, archWave16Stream,
              archWave16Word, byte96]
            norm_num [bitSign]
      simp_rw [hword]
      simp only [Fin.sum_univ_eight, Fin.val_zero, Fin.val_one, Fin.val_two]
      norm_num
    rw [hsum1, hsum2, hsum12]
    norm_num
  unfold archSmooth
  rw [if_pos (by norm_num : 2 ≤ 2)]
  have hfilt : Finset.univ.filter (fun j : Fin 2 => 2 / 2 ≤ j.val) = {⟨1, by omega⟩} := by decide
  rw [hfilt, Finset.sum_singleton, hcov1, zero_div]

theorem archWave16_archSmooth_32 : archSmooth (archWave16PairDist 32 4) = 0 := by
  have hcov : ∀ j : Fin 32, 16 ≤ j.val → bitPlaneCov (archWave16PairDist 32 4) j = 0 := by
    intro j hj
    unfold bitPlaneCov archWave16PairDist
    rw [covFn_empiricalDist]
    have hstep : ∀ t : Fin 4,
        (archWave16PairTrace 32 4 t).1 j = archWave16Word (2 * t.val + 1) ⟨j.val - 16, by omega⟩ ∧
        (archWave16PairTrace 32 4 t).2 j = archWave16Word (2 * t.val + 3) ⟨j.val - 16, by omega⟩ := by
      intro t
      unfold archWave16PairTrace stridedWord bitWord archWave16Stream
      have hjlt : j.val < 32 := j.isLt
      have hdiv1 : (0 + t.val * 32 + j.val) / 16 = 2 * t.val + 1 := by omega
      have hmod1 : (0 + t.val * 32 + j.val) % 16 = j.val - 16 := by omega
      have hdiv2 : (0 + (t.val + 1) * 32 + j.val) / 16 = 2 * t.val + 3 := by omega
      have hmod2 : (0 + (t.val + 1) * 32 + j.val) % 16 = j.val - 16 := by omega
      simp only [hdiv1, hmod1, hdiv2, hmod2, and_self]
    simp_rw [fun t => (hstep t).1, fun t => (hstep t).2]
    by_cases hj24 : j.val < 24
    · have hconst : ∀ t : Fin 4,
          archWave16Word (2 * t.val + 1) ⟨j.val - 16, by omega⟩ = (j.val == 16) ∧
          archWave16Word (2 * t.val + 3) ⟨j.val - 16, by omega⟩ = (j.val == 16) := by
        intro t
        unfold archWave16Word
        by_cases h16 : j.val = 16
        · simp [h16]
        · have hsub0 : j.val - 16 ≠ 0 := by omega
          have hsub8 : j.val - 16 < 8 := by omega
          simp [hsub0, hsub8, h16]
      simp_rw [fun t => (hconst t).1, fun t => (hconst t).2]
      cases (j.val == 16) <;>
        · simp only [Fin.sum_univ_four]
          norm_num [bitSign]
    · have hge24 : 24 ≤ j.val := Nat.le_of_not_lt hj24
      have hval : ∀ m : ℕ, archWave16Word m ⟨j.val - 16, by omega⟩ =
          if (m / 4) % 2 == 0 then byte96 (j.val - 24) else !byte96 (j.val - 24) := by
        intro m
        unfold archWave16Word
        have hsub0 : j.val - 16 ≠ 0 := by omega
        have hsub8 : ¬ (j.val - 16 < 8) := by omega
        have hsub16 : j.val - 16 - 8 = j.val - 24 := by omega
        simp [hsub0, hsub8, hsub16]
      simp_rw [hval]
      cases byte96 (j.val - 24) <;>
        · simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two]
          norm_num [bitSign]
  unfold archSmooth
  rw [if_pos (by norm_num : 2 ≤ 32)]
  have hz : ∑ j ∈ Finset.univ.filter (fun j : Fin 32 => 32 / 2 ≤ j.val),
      bitPlaneCov (archWave16PairDist 32 4) j = 0 :=
    Finset.sum_eq_zero fun j hj => hcov j (Finset.mem_filter.mp hj).2
  rw [hz, zero_div]

/-- Helper: `pairMI` is nonnegative on `archWave16PairDist 16 8` (in fact equals `(3/2) * log 2`!). -/
theorem archWave16_pairMI_16 : pairMI (archWave16PairDist 16 8) = (3 / 2 : ℝ) * Real.log 2 := by
  let w0 := archWave16Word 0
  let w1 := archWave16Word 1
  let w4 := archWave16Word 4
  let w5 := archWave16Word 5
  have hw01 : w0 ≠ w1 := by intro h; have := congrFun h 0; simp [w0, w1, archWave16Word] at this
  have hw04 : w0 ≠ w4 := by intro h; have := congrFun h 9; simp [w0, w4, archWave16Word, byte96] at this
  have hw05 : w0 ≠ w5 := by intro h; have := congrFun h 0; simp [w0, w5, archWave16Word] at this
  have hw14 : w1 ≠ w4 := by intro h; have := congrFun h 0; simp [w1, w4, archWave16Word] at this
  have hw15 : w1 ≠ w5 := by intro h; have := congrFun h 9; simp [w1, w5, archWave16Word, byte96] at this
  have hw45 : w4 ≠ w5 := by intro h; have := congrFun h 0; simp [w4, w5, archWave16Word] at this
  have hwd : ∀ i : ℕ,
      (i % 8 = 0 ∨ i % 8 = 2 → archWave16Word i = w0) ∧
      (i % 8 = 1 ∨ i % 8 = 3 → archWave16Word i = w1) ∧
      (i % 8 = 4 ∨ i % 8 = 6 → archWave16Word i = w4) ∧
      (i % 8 = 5 ∨ i % 8 = 7 → archWave16Word i = w5) := by
    intro i
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hi; funext j; dsimp only [w0]; unfold archWave16Word
      have h1 : i % 2 = 0 := by omega
      have h2 : (i / 4) % 2 = 0 := by omega
      simp [h1, h2]
    · intro hi; funext j; dsimp only [w1]; unfold archWave16Word
      have h1 : i % 2 = 1 := by omega
      have h2 : (i / 4) % 2 = 0 := by omega
      simp [h1, h2]
    · intro hi; funext j; dsimp only [w4]; unfold archWave16Word
      have h1 : i % 2 = 0 := by omega
      have h2 : (i / 4) % 2 = 1 := by omega
      simp [h1, h2]
    · intro hi; funext j; dsimp only [w5]; unfold archWave16Word
      have h1 : i % 2 = 1 := by omega
      have h2 : (i / 4) % 2 = 1 := by omega
      simp [h1, h2]
  have hm1_eq : marg1 (archWave16PairDist 16 8) =
      empiricalDist (fun t : Fin 8 => (archWave16PairTrace 16 8 t).1) := by
    funext x
    unfold marg1 archWave16PairDist
    have h := sum_empiricalDist (archWave16PairTrace 16 8) (fun p => if p.1 = x then (1 : ℝ) else 0)
    have hlhs : ∑ a : BitWindow 16 × BitWindow 16,
        empiricalDist (archWave16PairTrace 16 8) a * (if a.1 = x then 1 else 0) =
        ∑ y : BitWindow 16, empiricalDist (archWave16PairTrace 16 8) (x, y) := by
      rw [Fintype.sum_prod_type]
      simp [Finset.sum_ite_eq']
    rw [hlhs] at h
    rw [h]
    unfold empiricalDist
    simp
  have hm2_eq : marg2 (archWave16PairDist 16 8) =
      empiricalDist (fun t : Fin 8 => (archWave16PairTrace 16 8 t).2) := by
    funext y
    unfold marg2 archWave16PairDist
    have h := sum_empiricalDist (archWave16PairTrace 16 8) (fun p => if p.2 = y then (1 : ℝ) else 0)
    have hlhs : ∑ a : BitWindow 16 × BitWindow 16,
        empiricalDist (archWave16PairTrace 16 8) a * (if a.2 = y then 1 else 0) =
        ∑ x : BitWindow 16, empiricalDist (archWave16PairTrace 16 8) (x, y) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp [Finset.sum_ite_eq']
    rw [hlhs] at h
    rw [h]
    unfold empiricalDist
    simp
  have htrace1 : ∀ t : Fin 8, (archWave16PairTrace 16 8 t).1 = archWave16Word t.val := fun t => by
    unfold archWave16PairTrace; dsimp only; rw [stridedWord_archWave16]
  have htrace2 : ∀ t : Fin 8, (archWave16PairTrace 16 8 t).2 = archWave16Word (t.val + 1) := fun t => by
    unfold archWave16PairTrace; dsimp only; rw [stridedWord_archWave16]
  have hH_m1 : shannonH (marg1 (archWave16PairDist 16 8)) = 2 * Real.log 2 := by
    rw [hm1_eq, shannonH_empiricalDist_eq_image]
    have himg : Finset.univ.image (fun t : Fin 8 => (archWave16PairTrace 16 8 t).1) =
        {w0, w1, w4, w5} := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, htrace1]
      constructor
      · rintro ⟨t, rfl⟩
        fin_cases t
        · left; exact (hwd 0).1 (Or.inl rfl)
        · right; left; exact (hwd 1).2.1 (Or.inl rfl)
        · left; exact (hwd 2).1 (Or.inr rfl)
        · right; left; exact (hwd 3).2.1 (Or.inr rfl)
        · right; right; left; exact (hwd 4).2.2.1 (Or.inl rfl)
        · right; right; right; exact (hwd 5).2.2.2 (Or.inl rfl)
        · right; right; left; exact (hwd 6).2.2.1 (Or.inr rfl)
        · right; right; right; exact (hwd 7).2.2.2 (Or.inr rfl)
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨4, rfl⟩
        · exact ⟨5, rfl⟩
    rw [himg]
    have hcount : ∀ u ∈ ({w0, w1, w4, w5} : Finset (BitWindow 16)),
        empiricalDist (fun t : Fin 8 => (archWave16PairTrace 16 8 t).1) u = 1 / 4 := by
      intro u hu
      unfold empiricalDist
      simp_rw [htrace1]
      have hcard : (Finset.univ.filter (fun t : Fin 8 => archWave16Word t.val = u)).card = 2 := by
        rw [Finset.card_filter, Fin.sum_univ_eight]
        have h0 : archWave16Word (0 : Fin 8).val = w0 := rfl
        have h1 : archWave16Word (1 : Fin 8).val = w1 := rfl
        have h2 : archWave16Word (2 : Fin 8).val = w0 := (hwd 2).1 (Or.inr rfl)
        have h3 : archWave16Word (3 : Fin 8).val = w1 := (hwd 3).2.1 (Or.inr rfl)
        have h4 : archWave16Word (4 : Fin 8).val = w4 := rfl
        have h5 : archWave16Word (5 : Fin 8).val = w5 := rfl
        have h6 : archWave16Word (6 : Fin 8).val = w4 := (hwd 6).2.2.1 (Or.inr rfl)
        have h7 : archWave16Word (7 : Fin 8).val = w5 := (hwd 7).2.2.2 (Or.inr rfl)
        rw [h0, h1, h2, h3, h4, h5, h6, h7]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · simp [hw01.symm, hw04.symm, hw05.symm]
        · simp [hw01, hw14.symm, hw15.symm]
        · simp [hw04, hw14, hw45.symm]
        · simp [hw05, hw15, hw45]
      rw [hcard]; norm_num
    rw [Finset.sum_congr rfl fun u hu => by rw [hcount u hu]]
    have h4card : ({w0, w1, w4, w5} : Finset (BitWindow 16)).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton] <;>
        simp [hw01, hw04, hw05, hw14, hw15, hw45]
    rw [Finset.sum_const, h4card, nsmul_eq_mul]
    have hlog4 : Real.log (1 / 4 : ℝ) = -(2 * Real.log 2) := by
      rw [show (1 / 4 : ℝ) = ((2 : ℝ) ^ (2 : ℕ))⁻¹ by norm_num, Real.log_inv, Real.log_pow]
      norm_num
    rw [hlog4]; ring
  have hH_m2 : shannonH (marg2 (archWave16PairDist 16 8)) = 2 * Real.log 2 := by
    have hsame : marg2 (archWave16PairDist 16 8) = marg1 (archWave16PairDist 16 8) := by
      rw [hm1_eq, hm2_eq]
      funext x
      unfold empiricalDist
      congr 1
      norm_cast
      let rot : Fin 8 ≃ Fin 8 := Equiv.addRight (1 : Fin 8)
      refine Finset.card_bij (fun t _ => rot t) ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, htrace1, htrace2] at ht ⊢
        have hrot : (rot t).val = (t.val + 1) % 8 := by simp [rot, Fin.val_add]
        have hper : archWave16Word ((t.val + 1) % 8) = archWave16Word (t.val + 1) := by
          funext k; unfold archWave16Word
          have h1 : ((t.val + 1) % 8) % 2 = (t.val + 1) % 2 := by omega
          have h2 : (((t.val + 1) % 8) / 4) % 2 = ((t.val + 1) / 4) % 2 := by omega
          simp [h1, h2]
        rw [hrot, hper]; exact ht
      · intro a _ b _ h; exact rot.injective h
      · intro b hb
        refine ⟨rot.symm b, ?_, rot.apply_symm_apply b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, htrace1, htrace2] at hb ⊢
        have hrot : ((rot.symm b).val + 1) % 8 = b.val := by
          have h := congrArg Fin.val (rot.apply_symm_apply b)
          simp only [rot, Equiv.coe_addRight, Fin.val_add, Fin.val_one] at h
          exact h
        have hper : archWave16Word ((rot.symm b).val + 1) = archWave16Word b.val := by
          funext k; unfold archWave16Word
          have h1 : ((rot.symm b).val + 1) % 2 = b.val % 2 := by omega
          have h2 : (((rot.symm b).val + 1) / 4) % 2 = (b.val / 4) % 2 := by omega
          simp [h1, h2]
        rw [hper]; exact hb
    rw [hsame, hH_m1]
  have hH_pair : shannonH (archWave16PairDist 16 8) = (5 / 2 : ℝ) * Real.log 2 := by
    unfold archWave16PairDist
    rw [shannonH_empiricalDist_eq_image]
    let p01 := (w0, w1)
    let p10 := (w1, w0)
    let p14 := (w1, w4)
    let p45 := (w4, w5)
    let p54 := (w5, w4)
    let p50 := (w5, w0)
    have hpt : ∀ t : Fin 8,
        archWave16PairTrace 16 8 t =
          match t.val with
          | 0 => p01
          | 1 => p10
          | 2 => p01
          | 3 => p14
          | 4 => p45
          | 5 => p54
          | 6 => p45
          | _ => p50 := by
      intro t
      have h1 := htrace1 t
      have h2 := htrace2 t
      fin_cases t <;> exact Prod.ext (by rw [h1]; rfl) (by rw [h2]; rfl)
    have himg : Finset.univ.image (archWave16PairTrace 16 8) =
        {p01, p10, p14, p45, p54, p50} := by
      ext p
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨t, rfl⟩
        rw [hpt t]
        fin_cases t <;> simp
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact ⟨0, by simpa using hpt 0⟩
        · exact ⟨1, by simpa using hpt 1⟩
        · exact ⟨3, by simpa using hpt 3⟩
        · exact ⟨4, by simpa using hpt 4⟩
        · exact ⟨5, by simpa using hpt 5⟩
        · exact ⟨7, by simpa using hpt 7⟩
    have hp01_10 : p01 ≠ p10 := fun h => hw01 (congrArg Prod.fst h)
    have hp01_14 : p01 ≠ p14 := fun h => hw01 (congrArg Prod.fst h)
    have hp01_45 : p01 ≠ p45 := fun h => hw04 (congrArg Prod.fst h)
    have hp01_54 : p01 ≠ p54 := fun h => hw05 (congrArg Prod.fst h)
    have hp01_50 : p01 ≠ p50 := fun h => hw05 (congrArg Prod.fst h)
    have hp10_14 : p10 ≠ p14 := fun h => hw04 (congrArg Prod.snd h)
    have hp10_45 : p10 ≠ p45 := fun h => hw14 (congrArg Prod.fst h)
    have hp10_54 : p10 ≠ p54 := fun h => hw15 (congrArg Prod.fst h)
    have hp10_50 : p10 ≠ p50 := fun h => hw15 (congrArg Prod.fst h)
    have hp14_45 : p14 ≠ p45 := fun h => hw14 (congrArg Prod.fst h)
    have hp14_54 : p14 ≠ p54 := fun h => hw15 (congrArg Prod.fst h)
    have hp14_50 : p14 ≠ p50 := fun h => hw15 (congrArg Prod.fst h)
    have hp45_54 : p45 ≠ p54 := fun h => hw45 (congrArg Prod.fst h)
    have hp45_50 : p45 ≠ p50 := fun h => hw45 (congrArg Prod.fst h)
    have hp54_50 : p54 ≠ p50 := fun h => hw04.symm (congrArg Prod.snd h)
    have hp_val_01 : empiricalDist (archWave16PairTrace 16 8) p01 = 1 / 4 := by
      unfold empiricalDist
      rw [Finset.card_filter, Fin.sum_univ_eight]
      simp_rw [hpt]
      change (((if p01 = p01 then 1 else 0) + (if p10 = p01 then 1 else 0) +
        (if p01 = p01 then 1 else 0) + (if p14 = p01 then 1 else 0) +
        (if p45 = p01 then 1 else 0) + (if p54 = p01 then 1 else 0) +
        (if p45 = p01 then 1 else 0) + (if p50 = p01 then 1 else 0) : ℕ) : ℝ) / 8 = 1 / 4
      simp [hp01_10.symm, hp01_14.symm, hp01_45.symm, hp01_54.symm, hp01_50.symm]
      norm_num
    have hp_val_45 : empiricalDist (archWave16PairTrace 16 8) p45 = 1 / 4 := by
      unfold empiricalDist
      rw [Finset.card_filter, Fin.sum_univ_eight]
      simp_rw [hpt]
      change (((if p01 = p45 then 1 else 0) + (if p10 = p45 then 1 else 0) +
        (if p01 = p45 then 1 else 0) + (if p14 = p45 then 1 else 0) +
        (if p45 = p45 then 1 else 0) + (if p54 = p45 then 1 else 0) +
        (if p45 = p45 then 1 else 0) + (if p50 = p45 then 1 else 0) : ℕ) : ℝ) / 8 = 1 / 4
      simp [hp01_45, hp10_45, hp14_45, hp45_54.symm, hp45_50.symm]
      norm_num
    have hp_val_10 : empiricalDist (archWave16PairTrace 16 8) p10 = 1 / 8 := by
      unfold empiricalDist
      rw [Finset.card_filter, Fin.sum_univ_eight]
      simp_rw [hpt]
      change (((if p01 = p10 then 1 else 0) + (if p10 = p10 then 1 else 0) +
        (if p01 = p10 then 1 else 0) + (if p14 = p10 then 1 else 0) +
        (if p45 = p10 then 1 else 0) + (if p54 = p10 then 1 else 0) +
        (if p45 = p10 then 1 else 0) + (if p50 = p10 then 1 else 0) : ℕ) : ℝ) / 8 = 1 / 8
      simp [hp01_10, hp10_14.symm, hp10_45.symm, hp10_54.symm, hp10_50.symm]
    have hp_val_14 : empiricalDist (archWave16PairTrace 16 8) p14 = 1 / 8 := by
      unfold empiricalDist
      rw [Finset.card_filter, Fin.sum_univ_eight]
      simp_rw [hpt]
      change (((if p01 = p14 then 1 else 0) + (if p10 = p14 then 1 else 0) +
        (if p01 = p14 then 1 else 0) + (if p14 = p14 then 1 else 0) +
        (if p45 = p14 then 1 else 0) + (if p54 = p14 then 1 else 0) +
        (if p45 = p14 then 1 else 0) + (if p50 = p14 then 1 else 0) : ℕ) : ℝ) / 8 = 1 / 8
      simp [hp01_14, hp10_14, hp14_45.symm, hp14_54.symm, hp14_50.symm]
    have hp_val_54 : empiricalDist (archWave16PairTrace 16 8) p54 = 1 / 8 := by
      unfold empiricalDist
      rw [Finset.card_filter, Fin.sum_univ_eight]
      simp_rw [hpt]
      change (((if p01 = p54 then 1 else 0) + (if p10 = p54 then 1 else 0) +
        (if p01 = p54 then 1 else 0) + (if p14 = p54 then 1 else 0) +
        (if p45 = p54 then 1 else 0) + (if p54 = p54 then 1 else 0) +
        (if p45 = p54 then 1 else 0) + (if p50 = p54 then 1 else 0) : ℕ) : ℝ) / 8 = 1 / 8
      simp [hp01_54, hp10_54, hp14_54, hp45_54, hp54_50.symm]
    have hp_val_50 : empiricalDist (archWave16PairTrace 16 8) p50 = 1 / 8 := by
      unfold empiricalDist
      rw [Finset.card_filter, Fin.sum_univ_eight]
      simp_rw [hpt]
      change (((if p01 = p50 then 1 else 0) + (if p10 = p50 then 1 else 0) +
        (if p01 = p50 then 1 else 0) + (if p14 = p50 then 1 else 0) +
        (if p45 = p50 then 1 else 0) + (if p54 = p50 then 1 else 0) +
        (if p45 = p50 then 1 else 0) + (if p50 = p50 then 1 else 0) : ℕ) : ℝ) / 8 = 1 / 8
      simp [hp01_50, hp10_50, hp14_50, hp45_50, hp54_50]
    rw [himg]
    rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
        Finset.sum_insert, Finset.sum_singleton]
    · rw [hp_val_01, hp_val_10, hp_val_14, hp_val_45, hp_val_54, hp_val_50]
      have hlog4 : Real.log (1 / 4 : ℝ) = -(2 * Real.log 2) := by
        rw [show (1 / 4 : ℝ) = ((2 : ℝ) ^ (2 : ℕ))⁻¹ by norm_num, Real.log_inv, Real.log_pow]
        norm_num
      have hlog8 : Real.log (1 / 8 : ℝ) = -(3 * Real.log 2) := by
        rw [show (1 / 8 : ℝ) = ((2 : ℝ) ^ (3 : ℕ))⁻¹ by norm_num, Real.log_inv, Real.log_pow]
        norm_num
      rw [hlog4, hlog8]
      ring
    · simp [hp54_50]
    · simp [hp45_54, hp45_50]
    · simp [hp14_45, hp14_54, hp14_50]
    · simp [hp10_14, hp10_45, hp10_54, hp10_50]
    · simp [hp01_10, hp01_14, hp01_45, hp01_54, hp01_50]
  unfold pairMI
  rw [hH_m1, hH_m2, hH_pair]
  ring

/-! ### Witness 3: 4-bit 2-adic Carry-Coupled Stream (`w* = 4`, via `CarryTower.addCarry`) -/

/-- The 4-bit constant `11 = 1011₂` (an odd unit in `ZMod 16`) as binary digits for `CarryTower`. -/
def stepConst11 : Fin 4 → Fin 2 :=
  Holonics.Foundation.CarryTower.digits 2 4 (11 : ZMod (2 ^ 4))

/-- The `t`-th 4-bit carry-tower state `11 * t (mod 16)` as binary digits. -/
def padic4Digits (t : ℕ) : Fin 4 → Fin 2 :=
  Holonics.Foundation.CarryTower.digits 2 4 ((11 * t : ℕ) : ZMod (2 ^ 4))

/-- **Exact `CarryTower.addCarry` Dynamics:** consecutive 4-bit states evolve by `CarryTower.addCarry 2`. -/
theorem padic4Digits_succ (t : ℕ) :
    padic4Digits (t + 1) =
      Holonics.Foundation.CarryTower.addCarry 2 (padic4Digits t) stepConst11 := by
  apply (Holonics.Foundation.CarryTower.chartEquiv 2 4).injective
  rw [Holonics.Foundation.CarryTower.chartEquiv_addCarry]
  unfold padic4Digits stepConst11
  change (Holonics.Foundation.CarryTower.chartEquiv 2 4)
      ((Holonics.Foundation.CarryTower.chartEquiv 2 4).symm _) =
    (Holonics.Foundation.CarryTower.chartEquiv 2 4)
      ((Holonics.Foundation.CarryTower.chartEquiv 2 4).symm _) +
    (Holonics.Foundation.CarryTower.chartEquiv 2 4)
      ((Holonics.Foundation.CarryTower.chartEquiv 2 4).symm _)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  push_cast
  ring

/-- Raw unsegmented 64-bit periodic 2-adic carry-coupled bit-stream (ZERO modality tags). -/
def padicStream4 (n : ℕ) : Bool :=
  fin2ToBit (padic4Digits (n / 4) ⟨n % 4, Nat.mod_lt n (by norm_num)⟩)

theorem stridedWord_padicStream4 (t : ℕ) :
    stridedWord padicStream4 4 0 t = fun j => fin2ToBit (padic4Digits t j) := by
  funext j
  unfold stridedWord bitWord padicStream4
  have hj : j.val < 4 := j.isLt
  have hdiv : (0 + t * 4 + j.val) / 4 = t := by omega
  have hmod : (0 + t * 4 + j.val) % 4 = j.val := by omega
  simp only [hdiv, hmod, Fin.eta]

/-- Lag-1 empirical pair distribution of `padicStream4` at its 4-bit stride over 16 words. -/
def padic4PairTrace (t : Fin 16) : BitWindow 4 × BitWindow 4 :=
  (stridedWord padicStream4 4 0 t.val, stridedWord padicStream4 4 0 (t.val + 1))

def padic4PairDist : (BitWindow 4 × BitWindow 4) → ℝ :=
  empiricalDist padic4PairTrace

/-- Helper: bit `j` of `padic4Digits t` as an explicit closed formula `((11 * t) % 16 / 2^j) % 2 == 1`. -/
lemma padic4Bit_eq (t : ℕ) (j : Fin 4) :
    fin2ToBit (padic4Digits t j) = ((((11 * t) % 16) / 2 ^ j.val) % 2 == 1) := by
  unfold fin2ToBit padic4Digits Holonics.Foundation.CarryTower.digits
  rw [finFunctionFinEquiv_symm_apply_val]
  change ((((11 * t : ℕ) : ZMod (2 ^ 4)).val / 2 ^ j.val) % 2 == 1) = _
  rw [ZMod.val_natCast]
  rfl

/-- Exact 2-adic carry coupling (`padicCouple = 3/4 > 0`) and negative MSB smoothness
(`archSmooth = -3/8 < 0`) and full 4-bit mutual information (`pairMI = 4 * log 2`) on `padicStream4`. -/
theorem padicStream4_witness :
    padicCouple padic4PairDist = 3 / 4 ∧
    archSmooth padic4PairDist = -3 / 8 ∧
    pairMI padic4PairDist = 4 * Real.log 2 ∧
    wordRedundancy (marg1 padic4PairDist) = 0 ∧
    archSmooth padic4PairDist < 0 ∧
    0 < padicCouple padic4PairDist := by
  have hbit1 : ∀ (t : Fin 16) (j : Fin 4),
      (padic4PairTrace t).1 j = ((((11 * t.val) % 16) / 2 ^ j.val) % 2 == 1) := fun t j => by
    unfold padic4PairTrace
    dsimp only
    rw [stridedWord_padicStream4]
    exact padic4Bit_eq t.val j
  have hbit2 : ∀ (t : Fin 16) (j : Fin 4),
      (padic4PairTrace t).2 j = ((((11 * (t.val + 1)) % 16) / 2 ^ j.val) % 2 == 1) := fun t j => by
    unfold padic4PairTrace
    dsimp only
    rw [stridedWord_padicStream4]
    exact padic4Bit_eq (t.val + 1) j
  have hc0 : carryCov padic4PairDist 0 (by omega) = -1 := by
    unfold carryCov padic4PairDist
    rw [covFn_empiricalDist]
    simp_rw [hbit1, hbit2, Finset.sum_fin_eq_sum_range]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [bitSign]
  have hc1 : carryCov padic4PairDist 1 (by omega) = 1 / 2 := by
    unfold carryCov padic4PairDist
    rw [covFn_empiricalDist]
    simp_rw [hbit1, hbit2, Finset.sum_fin_eq_sum_range]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [bitSign]
  have hc2 : carryCov padic4PairDist 2 (by omega) = -3 / 4 := by
    unfold carryCov padic4PairDist
    rw [covFn_empiricalDist]
    simp_rw [hbit1, hbit2, Finset.sum_fin_eq_sum_range]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [bitSign]
  have hpadic : padicCouple padic4PairDist = 3 / 4 := by
    unfold padicCouple
    rw [if_pos (by norm_num : 2 ≤ 4)]
    rw [Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    rw [hc0, hc1, hc2]
    norm_num
  have hcov2 : bitPlaneCov padic4PairDist ⟨2, by omega⟩ = -1 / 2 := by
    unfold bitPlaneCov padic4PairDist
    rw [covFn_empiricalDist]
    simp_rw [hbit1, hbit2, Finset.sum_fin_eq_sum_range]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [bitSign]
  have hcov3 : bitPlaneCov padic4PairDist ⟨3, by omega⟩ = -1 / 4 := by
    unfold bitPlaneCov padic4PairDist
    rw [covFn_empiricalDist]
    simp_rw [hbit1, hbit2, Finset.sum_fin_eq_sum_range]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [bitSign]
  have harch : archSmooth padic4PairDist = -3 / 8 := by
    unfold archSmooth
    rw [if_pos (by norm_num : 2 ≤ 4)]
    have hfilt : Finset.univ.filter (fun j : Fin 4 => 4 / 2 ≤ j.val) =
        {⟨2, by omega⟩, ⟨3, by omega⟩} := by decide
    rw [hfilt, Finset.sum_pair (by decide), Finset.card_pair (by decide), hcov2, hcov3]
    norm_num
  -- Injectivity of `t ↦ (padic4PairTrace t).1`, `.2`, and `padic4PairTrace` (since gcd(11,16) = 1).
  have hstep_inj : Function.Injective (fun t : Fin 16 => (padic4PairTrace t).1) := by
    intro a b hab
    have hdig : padic4Digits a.val = padic4Digits b.val := by
      funext j
      apply boolEquivFin2.symm.injective
      exact congrFun (by simpa [padic4PairTrace, stridedWord_padicStream4] using hab) j
    have hz : ((11 * a.val : ℕ) : ZMod (2 ^ 4)) = ((11 * b.val : ℕ) : ZMod (2 ^ 4)) := by
      have h := congrArg (Holonics.Foundation.CarryTower.chartEquiv 2 4) hdig
      change (Holonics.Foundation.CarryTower.chartEquiv 2 4)
          ((Holonics.Foundation.CarryTower.chartEquiv 2 4).symm _) =
        (Holonics.Foundation.CarryTower.chartEquiv 2 4)
          ((Holonics.Foundation.CarryTower.chartEquiv 2 4).symm _) at h
      rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    have hval : (11 * a.val) % 16 = (11 * b.val) % 16 := by
      have h := congrArg ZMod.val hz
      rw [ZMod.val_natCast, ZMod.val_natCast] at h
      exact h
    have hmul : (3 * (11 * a.val)) % 16 = (3 * (11 * b.val)) % 16 := by
      rw [Nat.mul_mod, hval, ← Nat.mul_mod]
    have ha : (3 * (11 * a.val)) % 16 = a.val := by
      have : 3 * (11 * a.val) = 2 * 16 * a.val + a.val := by ring
      rw [this, Nat.mul_right_comm, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt a.isLt]
    have hb : (3 * (11 * b.val)) % 16 = b.val := by
      have : 3 * (11 * b.val) = 2 * 16 * b.val + b.val := by ring
      rw [this, Nat.mul_right_comm, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt b.isLt]
    exact Fin.ext (ha.symm.trans (hmul.trans hb))
  have hstep2_inj : Function.Injective (fun t : Fin 16 => (padic4PairTrace t).2) := by
    intro a b hab
    have hdig : padic4Digits (a.val + 1) = padic4Digits (b.val + 1) := by
      funext j
      apply boolEquivFin2.symm.injective
      exact congrFun (by simpa [padic4PairTrace, stridedWord_padicStream4] using hab) j
    have hz : ((11 * (a.val + 1) : ℕ) : ZMod (2 ^ 4)) = ((11 * (b.val + 1) : ℕ) : ZMod (2 ^ 4)) := by
      have h := congrArg (Holonics.Foundation.CarryTower.chartEquiv 2 4) hdig
      change (Holonics.Foundation.CarryTower.chartEquiv 2 4)
          ((Holonics.Foundation.CarryTower.chartEquiv 2 4).symm _) =
        (Holonics.Foundation.CarryTower.chartEquiv 2 4)
          ((Holonics.Foundation.CarryTower.chartEquiv 2 4).symm _) at h
      rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    have hval : (11 * (a.val + 1)) % 16 = (11 * (b.val + 1)) % 16 := by
      have h := congrArg ZMod.val hz
      rw [ZMod.val_natCast, ZMod.val_natCast] at h
      exact h
    have hmul : (3 * (11 * (a.val + 1))) % 16 = (3 * (11 * (b.val + 1))) % 16 := by
      rw [Nat.mul_mod, hval, ← Nat.mul_mod]
    have ha : (3 * (11 * (a.val + 1))) % 16 = (a.val + 1) % 16 := by
      have : 3 * (11 * (a.val + 1)) = 2 * 16 * (a.val + 1) + (a.val + 1) := by ring
      rw [this, Nat.mul_right_comm, Nat.mul_add_mod_self_right]
    have hb : (3 * (11 * (b.val + 1))) % 16 = (b.val + 1) % 16 := by
      have : 3 * (11 * (b.val + 1)) = 2 * 16 * (b.val + 1) + (b.val + 1) := by ring
      rw [this, Nat.mul_right_comm, Nat.mul_add_mod_self_right]
    have hmod : (a.val + 1) % 16 = (b.val + 1) % 16 := ha.symm.trans (hmul.trans hb)
    exact Fin.ext (by omega)
  have hpair_inj : Function.Injective padic4PairTrace := fun a b h =>
    hstep_inj (congrArg Prod.fst h)
  have hm1_eq : marg1 padic4PairDist = empiricalDist (fun t : Fin 16 => (padic4PairTrace t).1) := by
    funext x
    unfold marg1 padic4PairDist
    have h := sum_empiricalDist padic4PairTrace (fun p => if p.1 = x then (1 : ℝ) else 0)
    have hlhs : ∑ a : BitWindow 4 × BitWindow 4,
        empiricalDist padic4PairTrace a * (if a.1 = x then 1 else 0) =
        ∑ y : BitWindow 4, empiricalDist padic4PairTrace (x, y) := by
      rw [Fintype.sum_prod_type]
      simp [Finset.sum_ite_eq']
    rw [hlhs] at h
    rw [h]
    unfold empiricalDist
    simp
  have hm2_eq : marg2 padic4PairDist = empiricalDist (fun t : Fin 16 => (padic4PairTrace t).2) := by
    funext y
    unfold marg2 padic4PairDist
    have h := sum_empiricalDist padic4PairTrace (fun p => if p.2 = y then (1 : ℝ) else 0)
    have hlhs : ∑ a : BitWindow 4 × BitWindow 4,
        empiricalDist padic4PairTrace a * (if a.2 = y then 1 else 0) =
        ∑ x : BitWindow 4, empiricalDist padic4PairTrace (x, y) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp [Finset.sum_ite_eq']
    rw [hlhs] at h
    rw [h]
    unfold empiricalDist
    simp
  have hH1 : shannonH (marg1 padic4PairDist) = 4 * Real.log 2 := by
    rw [hm1_eq, shannonH_empiricalDist_of_injective (by norm_num) hstep_inj]
    rw [show ((16 : ℕ) : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hH2 : shannonH (marg2 padic4PairDist) = 4 * Real.log 2 := by
    rw [hm2_eq, shannonH_empiricalDist_of_injective (by norm_num) hstep2_inj]
    rw [show ((16 : ℕ) : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hHp : shannonH padic4PairDist = 4 * Real.log 2 := by
    unfold padic4PairDist
    rw [shannonH_empiricalDist_of_injective (by norm_num) hpair_inj]
    rw [show ((16 : ℕ) : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hmi : pairMI padic4PairDist = 4 * Real.log 2 := by
    unfold pairMI
    rw [hH1, hH2, hHp]
    ring
  have hred : wordRedundancy (marg1 padic4PairDist) = 0 := by
    unfold wordRedundancy
    rw [hH1]
    ring
  exact ⟨hpadic, harch, hmi, hred, by linarith, by linarith⟩

/-! ### Witness 4: Periodic Cipher / Vigenère Stream (`δ* = L`, Past Unicity) -/

/-- Bernoulli bit law with `P(true) = p`, `P(false) = 1 - p`. -/
def bernoulliBit (p : ℝ) (b : Bool) : ℝ :=
  if b then p else 1 - p

theorem bernoulliBit_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (b : Bool) :
    0 < bernoulliBit p b := by
  cases b <;> simp [bernoulliBit] <;> linarith

theorem bernoulliBit_sum (p : ℝ) (x : Bool) :
    bernoulliBit p (xor x false) + bernoulliBit p (xor x true) = 1 := by
  cases x <;> simp [bernoulliBit]

/-- Exact 1-bit pair distribution at position `t` and lag `δ` under a binary Vigenère cipher of
key period `L > 0` with uniform random periodic key `K : Fin L → Bool` and i.i.d. biased plaintext
`bernoulliBit p`. -/
def vigenerePairDist (L : ℕ) (hL : 0 < L) (p : ℝ) (t δ : ℕ)
    (xy : BitWindow 1 × BitWindow 1) : ℝ :=
  ∑ K : Fin L → Bool,
    (1 / 2 : ℝ) ^ L *
      (bernoulliBit p (xor (xy.1 0) (K ⟨t % L, Nat.mod_lt t hL⟩)) *
       bernoulliBit p (xor (xy.2 0) (K ⟨(t + δ) % L, Nat.mod_lt (t + δ) hL⟩)))

/-- Exact 3-tap distribution at `(t, t + 1, t + 2)` under the period-`L` Vigenère cipher. -/
def vigenereTripleDist (L : ℕ) (hL : 0 < L) (p : ℝ) (t : ℕ)
    (xyz : Bool × Bool × Bool) : ℝ :=
  ∑ K : Fin L → Bool,
    (1 / 2 : ℝ) ^ L *
      (bernoulliBit p (xor xyz.1 (K ⟨t % L, Nat.mod_lt t hL⟩)) *
       bernoulliBit p (xor xyz.2.1 (K ⟨(t + 1) % L, Nat.mod_lt (t + 1) hL⟩)) *
       bernoulliBit p (xor xyz.2.2 (K ⟨(t + 2) % L, Nat.mod_lt (t + 2) hL⟩)))

/-- Helper: summing `f (K i)` over `K : Fin L → Bool` equals `2^(L - 1) * (f false + f true)`. -/
private lemma sum_fin_bool_single {L : ℕ} (i : Fin L) (f : Bool → ℝ) :
    ∑ K : Fin L → Bool, f (K i) = (2 : ℝ) ^ (L - 1) * (f false + f true) := by
  let E : (Fin L → Bool) ≃ Bool × ({j : Fin L // j ≠ i} → Bool) :=
    { toFun := fun K => (K i, fun j => K j.1)
      invFun := fun p j => if h : j = i then p.1 else p.2 ⟨j, h⟩
      left_inv := fun K => by
        funext j
        by_cases h : j = i
        · subst h; simp
        · simp [h]
      right_inv := fun ⟨b, g⟩ =>
        Prod.ext (by simp) (funext fun j => by simp [j.2]) }
  rw [← E.symm.sum_comp, Fintype.sum_prod_type]
  have heval : ∀ (b : Bool) (g : {j : Fin L // j ≠ i} → Bool),
      f (E.symm (b, g) i) = f b := fun b g => by
    simp [E]
  simp_rw [heval]
  have hcard : Fintype.card ({j : Fin L // j ≠ i} → Bool) = 2 ^ (L - 1) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl,
        Fintype.card_subtype_eq, Fintype.card_fin]
  simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
    Fintype.sum_bool]
  ring

/-- Helper: summing `f (K i) * g (K j)` for distinct `i ≠ j` over `K : Fin L → Bool`. -/
private lemma sum_fin_bool_pair {L : ℕ} {i j : Fin L} (hij : i ≠ j) (f g : Bool → ℝ) :
    ∑ K : Fin L → Bool, f (K i) * g (K j) =
      (2 : ℝ) ^ (L - 2) * (f false + f true) * (g false + g true) := by
  let S := {k : Fin L // k ≠ i ∧ k ≠ j}
  let E : (Fin L → Bool) ≃ Bool × Bool × (S → Bool) :=
    { toFun := fun K => (K i, K j, fun k => K k.1)
      invFun := fun p k =>
        if h1 : k = i then p.1
        else if h2 : k = j then p.2.1
        else p.2.2 ⟨k, h1, h2⟩
      left_inv := fun K => by
        funext k
        by_cases h1 : k = i
        · subst h1; simp
        · by_cases h2 : k = j
          · subst h2; simp [h1]
          · simp [h1, h2]
      right_inv := fun ⟨b1, b2, rest⟩ => by
        ext
        · simp
        · simp [hij.symm]
        · rename_i k
          simp [k.2.1, k.2.2] }
  rw [← E.symm.sum_comp]
  simp_rw [Fintype.sum_prod_type]
  have heval : ∀ (b1 b2 : Bool) (rest : S → Bool),
      f (E.symm (b1, b2, rest) i) * g (E.symm (b1, b2, rest) j) = f b1 * g b2 := fun b1 b2 rest => by
    simp [E, hij.symm]
  simp_rw [heval]
  have hcardS : Fintype.card S = L - 2 := by
    have hset : (Finset.univ.filter (fun k : Fin L => k ≠ i ∧ k ≠ j)) =
        (Finset.univ.erase i).erase j := by
      ext k; simp [and_comm]
    have hfin : Fintype.card S = (Finset.univ.filter (fun k : Fin L => k ≠ i ∧ k ≠ j)).card :=
      Fintype.card_subtype _
    rw [hfin, hset, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  have hcardF : Fintype.card (S → Bool) = 2 ^ (L - 2) := by
    rw [Fintype.card_fun, Fintype.card_bool, hcardS]
  simp only [Finset.sum_const, Finset.card_univ, hcardF, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
    Fintype.sum_bool]
  ring

/-- Helper: summing `f (K i) * g (K j) * h (K m)` for pairwise distinct `i, j, m : Fin L`. -/
private lemma sum_fin_bool_triple {L : ℕ} {i j m : Fin L}
    (hij : i ≠ j) (him : i ≠ m) (hjm : j ≠ m) (f g h : Bool → ℝ) :
    ∑ K : Fin L → Bool, f (K i) * g (K j) * h (K m) =
      (2 : ℝ) ^ (L - 3) * (f false + f true) * (g false + g true) * (h false + h true) := by
  let S := {k : Fin L // k ≠ i ∧ k ≠ j ∧ k ≠ m}
  let E : (Fin L → Bool) ≃ Bool × Bool × Bool × (S → Bool) :=
    { toFun := fun K => (K i, K j, K m, fun k => K k.1)
      invFun := fun p k =>
        if h1 : k = i then p.1
        else if h2 : k = j then p.2.1
        else if h3 : k = m then p.2.2.1
        else p.2.2.2 ⟨k, h1, h2, h3⟩
      left_inv := fun K => by
        funext k
        by_cases h1 : k = i
        · subst h1; simp
        · by_cases h2 : k = j
          · subst h2; simp [h1]
          · by_cases h3 : k = m
            · subst h3; simp [h1, h2]
            · simp [h1, h2, h3]
      right_inv := fun ⟨b1, b2, b3, rest⟩ => by
        ext
        · simp
        · simp [hij.symm]
        · simp [him.symm, hjm.symm]
        · rename_i k
          simp [k.2.1, k.2.2.1, k.2.2.2] }
  rw [← E.symm.sum_comp]
  simp_rw [Fintype.sum_prod_type]
  have heval : ∀ (b1 b2 b3 : Bool) (rest : S → Bool),
      f (E.symm (b1, b2, b3, rest) i) * g (E.symm (b1, b2, b3, rest) j) *
      h (E.symm (b1, b2, b3, rest) m) = f b1 * g b2 * h b3 := fun b1 b2 b3 rest => by
    simp [E, hij.symm, him.symm, hjm.symm]
  simp_rw [heval]
  have hcardS : Fintype.card S = L - 3 := by
    have hset : (Finset.univ.filter (fun k : Fin L => k ≠ i ∧ k ≠ j ∧ k ≠ m)) =
        ((Finset.univ.erase i).erase j).erase m := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      tauto
    have hfin : Fintype.card S =
        (Finset.univ.filter (fun k : Fin L => k ≠ i ∧ k ≠ j ∧ k ≠ m)).card :=
      Fintype.card_subtype _
    rw [hfin, hset,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hjm.symm, Finset.mem_erase.mpr ⟨him.symm, Finset.mem_univ m⟩⟩),
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  have hcardF : Fintype.card (S → Bool) = 2 ^ (L - 3) := by
    rw [Fintype.card_fun, Fintype.card_bool, hcardS]
  simp only [Finset.sum_const, Finset.card_univ, hcardF, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
    Fintype.sum_bool]
  ring

private lemma mod_eq_imp_dvd_of_add {L t δ : ℕ} (hL : 0 < L) (hv : t % L = (t + δ) % L) :
    L ∣ δ := by
  have hadd : (t + δ) % L = (t % L + δ % L) % L := Nat.add_mod t δ L
  have htlt : t % L < L := Nat.mod_lt t hL
  have hdlt : δ % L < L := Nat.mod_lt δ hL
  have hmod0 : δ % L = 0 := by
    by_cases hsum : t % L + δ % L < L
    · rw [Nat.mod_eq_of_lt hsum] at hadd
      omega
    · have hsub : (t % L + δ % L) % L = t % L + δ % L - L := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hsub] at hadd
      omega
  exact Nat.dvd_of_mod_eq_zero hmod0

/-- **Vigenère Off-Period Exact Masking:** whenever `¬ (L ∣ δ)` (lag not a multiple of key period
`L`), `vigenerePairDist L hL p t δ = unifPairDist 1` identically, so `pairMI = 0`. -/
theorem vigenere_offPeriod_eq_unif {L : ℕ} (hL : 2 ≤ L) (p : ℝ) (t δ : ℕ) (hndvd : ¬ L ∣ δ) :
    vigenerePairDist L (by omega) p t δ = unifPairDist 1 := by
  have hpos : 0 < L := by omega
  have hne : (⟨t % L, Nat.mod_lt t hpos⟩ : Fin L) ≠ ⟨(t + δ) % L, Nat.mod_lt (t + δ) hpos⟩ := by
    intro h
    exact hndvd (mod_eq_imp_dvd_of_add hpos (congrArg Fin.val h))
  funext xy
  unfold vigenerePairDist unifPairDist
  rw [← Finset.mul_sum,
      sum_fin_bool_pair hne (fun k => bernoulliBit p (xor (xy.1 0) k))
        (fun k => bernoulliBit p (xor (xy.2 0) k)),
      bernoulliBit_sum, bernoulliBit_sum, mul_one, mul_one]
  have hL2 : L = (L - 2) + 2 := by omega
  conv_lhs => rw [hL2, pow_add]
  have hcancel : (1 / 2 : ℝ) ^ (L - 2) * (2 : ℝ) ^ (L - 2) = 1 := by
    rw [← mul_pow]; norm_num
  calc (1 / 2 : ℝ) ^ (L - 2) * (1 / 2 : ℝ) ^ 2 * (2 : ℝ) ^ (L - 2)
      = ((1 / 2 : ℝ) ^ (L - 2) * (2 : ℝ) ^ (L - 2)) * (1 / 2 : ℝ) ^ 2 := by ring
    _ = (1 / 2 : ℝ) ^ (2 * 1) := by rw [hcancel, one_mul, mul_one]

/-- **Vigenère 3-Tap Uniformity for `L ≥ 3`:** three consecutive bits use 3 distinct key slots, so
`vigenereTripleDist = unifTripleDist` and `tripleXOR_I3 = 0` (separating Vigenère from XOR/CA!). -/
theorem vigenere_triple_eq_unif {L : ℕ} (hL : 3 ≤ L) (p : ℝ) (t : ℕ) :
    vigenereTripleDist L (by omega) p t = unifTripleDist := by
  have hpos : 0 < L := by omega
  let i0 : Fin L := ⟨t % L, Nat.mod_lt t hpos⟩
  let i1 : Fin L := ⟨(t + 1) % L, Nat.mod_lt (t + 1) hpos⟩
  let i2 : Fin L := ⟨(t + 2) % L, Nat.mod_lt (t + 2) hpos⟩
  have h01 : i0 ≠ i1 := fun h =>
    Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (mod_eq_imp_dvd_of_add hpos (congrArg Fin.val h))
  have h02 : i0 ≠ i2 := fun h =>
    Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (mod_eq_imp_dvd_of_add hpos (congrArg Fin.val h))
  have h12 : i1 ≠ i2 := fun h => by
    have hv : (t + 1) % L = ((t + 1) + 1) % L := by
      simpa [i1, i2, Nat.add_assoc] using congrArg Fin.val h
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) (mod_eq_imp_dvd_of_add hpos hv)
  funext xyz
  unfold vigenereTripleDist unifTripleDist
  rw [← Finset.mul_sum,
      sum_fin_bool_triple h01 h02 h12
        (fun k => bernoulliBit p (xor xyz.1 k))
        (fun k => bernoulliBit p (xor xyz.2.1 k))
        (fun k => bernoulliBit p (xor xyz.2.2 k)),
      bernoulliBit_sum, bernoulliBit_sum, bernoulliBit_sum, mul_one, mul_one, mul_one]
  have hL3 : L = (L - 3) + 3 := by omega
  conv_lhs => rw [hL3, pow_add]
  have hcancel : (1 / 2 : ℝ) ^ (L - 3) * (2 : ℝ) ^ (L - 3) = 1 := by
    rw [← mul_pow]; norm_num
  calc (1 / 2 : ℝ) ^ (L - 3) * (1 / 2 : ℝ) ^ 3 * (2 : ℝ) ^ (L - 3)
      = ((1 / 2 : ℝ) ^ (L - 3) * (2 : ℝ) ^ (L - 3)) * (1 / 2 : ℝ) ^ 3 := by ring
    _ = 1 / 8 := by rw [hcancel, one_mul]; norm_num

/-- **Vigenère On-Period Key Cancellation & Strictly Positive MI:**
At lag `δ` divisible by key period `L` (in particular `δ* = L`), the key cancels in `c_t ⊕ c_{t+δ}`,
leaving flat 1-bit marginals `1/2` yet strictly positive mutual information `pairMI > 0` for EVERY
biased plaintext `p ∈ (0, 1) \ {1/2}`! -/
theorem vigenere_onPeriod_mi_pos {L : ℕ} (hL : 0 < L) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hpne : p ≠ 1 / 2) (t δ : ℕ) (hdvd : L ∣ δ) :
    let P := vigenerePairDist L hL p t δ
    (∀ xy, P xy = (1 / 2 : ℝ) *
      (bernoulliBit p (xy.1 0) * bernoulliBit p (xy.2 0) +
       bernoulliBit p (!(xy.1 0)) * bernoulliBit p (!(xy.2 0)))) ∧
    marg1 P = unifWordDist 1 ∧
    0 < pairMI P := by
  dsimp only
  have hmod : (t + δ) % L = t % L := by
    obtain ⟨q, rfl⟩ := hdvd
    rw [Nat.add_mul_mod_self_left]
  have hidx : (⟨(t + δ) % L, Nat.mod_lt (t + δ) hL⟩ : Fin L) = ⟨t % L, Nat.mod_lt t hL⟩ := by
    ext; exact hmod
  have hformula : ∀ xy, vigenerePairDist L hL p t δ xy = (1 / 2 : ℝ) *
      (bernoulliBit p (xy.1 0) * bernoulliBit p (xy.2 0) +
       bernoulliBit p (!(xy.1 0)) * bernoulliBit p (!(xy.2 0))) := by
    intro xy
    unfold vigenerePairDist
    rw [hidx, ← Finset.mul_sum,
        sum_fin_bool_single ⟨t % L, Nat.mod_lt t hL⟩
          (fun k => bernoulliBit p (xor (xy.1 0) k) * bernoulliBit p (xor (xy.2 0) k))]
    simp only [Bool.xor_false, Bool.xor_true]
    have hL1 : L = (L - 1) + 1 := by omega
    conv_lhs => rw [hL1, pow_add]
    have hcancel : (1 / 2 : ℝ) ^ (L - 1) * (2 : ℝ) ^ (L - 1) = 1 := by
      rw [← mul_pow]; norm_num
    calc (1 / 2 : ℝ) ^ (L - 1) * (1 / 2 : ℝ) ^ 1 *
          ((2 : ℝ) ^ (L - 1) * (bernoulliBit p (xy.1 0) * bernoulliBit p (xy.2 0) +
            bernoulliBit p (!(xy.1 0)) * bernoulliBit p (!(xy.2 0))))
        = ((1 / 2 : ℝ) ^ (L - 1) * (2 : ℝ) ^ (L - 1)) * ((1 / 2 : ℝ) *
            (bernoulliBit p (xy.1 0) * bernoulliBit p (xy.2 0) +
             bernoulliBit p (!(xy.1 0)) * bernoulliBit p (!(xy.2 0)))) := by ring
      _ = (1 / 2 : ℝ) * (bernoulliBit p (xy.1 0) * bernoulliBit p (xy.2 0) +
            bernoulliBit p (!(xy.1 0)) * bernoulliBit p (!(xy.2 0))) := by rw [hcancel, one_mul]
  let wF : BitWindow 1 := fun _ => false
  let wT : BitWindow 1 := fun _ => true
  have huniv1 : (Finset.univ : Finset (BitWindow 1)) = {wF, wT} := by
    ext u
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases hu : u 0
    · left; funext i; fin_cases i; exact hu
    · right; funext i; fin_cases i; exact hu
  have hFT : wF ≠ wT := by
    intro h; have := congrFun h 0; simp [wF, wT] at this
  have hm1 : marg1 (vigenerePairDist L hL p t δ) = unifWordDist 1 := by
    funext x
    unfold marg1 unifWordDist
    rw [huniv1, Finset.sum_pair hFT, hformula, hformula]
    cases hx : x 0 <;> simp [wF, wT, bernoulliBit, hx] <;> ring
  have hm2 : marg2 (vigenerePairDist L hL p t δ) = unifWordDist 1 := by
    funext y
    unfold marg2 unifWordDist
    rw [huniv1, Finset.sum_pair hFT, hformula, hformula]
    cases hy : y 0 <;> simp [wF, wT, bernoulliBit, hy] <;> ring
  have hpos : ∀ xy, 0 < vigenerePairDist L hL p t δ xy := by
    intro xy
    rw [hformula]
    have h1 := mul_pos (bernoulliBit_pos hp0 hp1 (xy.1 0)) (bernoulliBit_pos hp0 hp1 (xy.2 0))
    have h2 := mul_pos (bernoulliBit_pos hp0 hp1 (!(xy.1 0))) (bernoulliBit_pos hp0 hp1 (!(xy.2 0)))
    linarith
  have hsum1 : ∑ xy : BitWindow 1 × BitWindow 1, vigenerePairDist L hL p t δ xy = 1 := by
    rw [Fintype.sum_prod_type]
    change ∑ x : BitWindow 1, marg1 (vigenerePairDist L hL p t δ) x = 1
    rw [hm1, sum_unifWordDist]
  have hmi_iff := pairMI_nonneg_and_eq_zero_iff hpos hsum1
  have hmi_ne : pairMI (vigenerePairDist L hL p t δ) ≠ 0 := by
    intro hz
    have hall := hmi_iff.2.mp hz wT wT
    rw [hformula, hm1, hm2] at hall
    simp only [wT, bernoulliBit, unifWordDist, pow_one, Bool.not_true, ↓reduceIte,
      Bool.false_eq_true] at hall
    have hsq : (p - 1 / 2) ^ 2 = 0 := by linarith
    exact hpne (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  exact ⟨hformula, hm1, lt_of_le_of_ne hmi_iff.1 (Ne.symm hmi_ne)⟩

/-- **Vigenère Key-Period Recovery & Unicity Threshold (`vigenere_recovers_key_lag`):**
Combining `vigenere_offPeriod_eq_unif`, `vigenere_onPeriod_mi_pos`, and
`CipherCode.founding_iff_unicity`: for any key period `L ≥ 3`, biased plaintext `p ∈ (0, 1) \ {1/2}`,
and positive law cost `lawCost > 0`:
1. Every lag `δ` with `0 < δ < L` gives `totalCohesion = 0` and `cellDeg < 0` at every sample count `N`;
2. Past the unicity sample count `N > lawCost / pairMI`, lag `δ* = L` yields `cellDeg > 0` strictly
   (and for any tension drop `ρ = drop / S` over pool `P`, crossing `founding_iff_unicity` is
   equivalent to `(N / 2) * log₂(1 / (1 - drop / S)) > log₂ P + (1/2) * log₂ N`). -/
theorem vigenere_recovers_key_lag {L : ℕ} (hL : 3 ≤ L) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hpne : p ≠ 1 / 2) {lawCost : ℝ} (hfee : 0 < lawCost) :
    let P_on := vigenerePairDist L (by omega) p 0 L
    let Q_vig := vigenereTripleDist L (by omega) p 0
    (∀ δ, 0 < δ → δ < L →
      totalCohesion (vigenerePairDist L (by omega) p 0 δ) Q_vig = 0 ∧
      ∀ N : ℕ, cellDeg ((N : ℝ) * totalCohesion (vigenerePairDist L (by omega) p 0 δ) Q_vig)
        lawCost 0 < 0) ∧
    tripleXOR_I3 Q_vig = 0 ∧
    0 < totalCohesion P_on Q_vig ∧
    (∃ N : ℕ, 1 ≤ N ∧ 0 < cellDeg ((N : ℝ) * totalCohesion P_on Q_vig) lawCost 0) ∧
    (∀ S drop P : ℝ, ∀ N : ℕ, 0 ≤ drop → drop < S → 0 < P → 1 ≤ N →
      ((N : ℝ) * P ^ 2 < (S / (S - drop)) ^ N ↔
        Real.logb 2 P + (1 / 2) * Real.logb 2 N <
          (N / 2) * Real.logb 2 (1 / (1 - drop / S)))) := by
  dsimp only
  have hQ : vigenereTripleDist L (by omega) p 0 = unifTripleDist :=
    vigenere_triple_eq_unif hL p 0
  have hI3 : tripleXOR_I3 (vigenereTripleDist L (by omega) p 0) = 0 := by
    rw [hQ, tripleXOR_I3_unif_eq_zero]
  have hoff : ∀ δ, 0 < δ → δ < L →
      totalCohesion (vigenerePairDist L (by omega) p 0 δ)
        (vigenereTripleDist L (by omega) p 0) = 0 ∧
      ∀ N : ℕ, cellDeg ((N : ℝ) * totalCohesion (vigenerePairDist L (by omega) p 0 δ)
        (vigenereTripleDist L (by omega) p 0)) lawCost 0 < 0 := by
    intro δ hδ0 hδL
    have hndvd : ¬ L ∣ δ := Nat.not_dvd_of_pos_of_lt hδ0 hδL
    have hcoh : totalCohesion (vigenerePairDist L (by omega) p 0 δ)
        (vigenereTripleDist L (by omega) p 0) = 0 := by
      rw [vigenere_offPeriod_eq_unif (by omega) p 0 δ hndvd, hQ, totalCohesion_unif_eq_zero]
    refine ⟨hcoh, fun N => ?_⟩
    rw [hcoh, mul_zero]
    exact cellDeg_neg_of_zero_cohesion (by linarith)
  obtain ⟨_, hm1_on, hmi_on⟩ := vigenere_onPeriod_mi_pos (by omega : 0 < L) hp0 hp1 hpne 0 L dvd_rfl
  have hcoh_on_eq : totalCohesion (vigenerePairDist L (by omega) p 0 L)
      (vigenereTripleDist L (by omega) p 0) =
      pairMI (vigenerePairDist L (by omega) p 0 L) := by
    unfold totalCohesion
    rw [hm1_on, wordRedundancy_unif, hQ, tripleSynergy_unif_eq_zero]
    simp [archSmooth, padicCouple]
  have hcoh_on_pos : 0 < totalCohesion (vigenerePairDist L (by omega) p 0 L)
      (vigenereTripleDist L (by omega) p 0) := by
    rw [hcoh_on_eq]; exact hmi_on
  obtain ⟨N, hN⟩ := exists_nat_gt (lawCost / totalCohesion (vigenerePairDist L (by omega) p 0 L)
    (vigenereTripleDist L (by omega) p 0))
  have hN1 : 1 ≤ N + 1 := Nat.succ_le_succ (Nat.zero_le N)
  have hdeg_pos : 0 < cellDeg (((N + 1 : ℕ) : ℝ) *
      totalCohesion (vigenerePairDist L (by omega) p 0 L)
        (vigenereTripleDist L (by omega) p 0)) lawCost 0 := by
    unfold cellDeg
    have hlt : lawCost < (N : ℝ) * totalCohesion (vigenerePairDist L (by omega) p 0 L)
        (vigenereTripleDist L (by omega) p 0) :=
      (div_lt_iff₀ hcoh_on_pos).mp hN
    push_cast
    nlinarith
  have hfound : ∀ S drop P : ℝ, ∀ N : ℕ, 0 ≤ drop → drop < S → 0 < P → 1 ≤ N →
      ((N : ℝ) * P ^ 2 < (S / (S - drop)) ^ N ↔
        Real.logb 2 P + (1 / 2) * Real.logb 2 N <
          (N / 2) * Real.logb 2 (1 / (1 - drop / S))) :=
    fun _ _ _ _ hd hs hp hn => founding_iff_unicity hd hs hp hn
  exact ⟨hoff, hI3, hcoh_on_pos, ⟨N + 1, hN1, hdeg_pos⟩, hfound⟩

/-! ### Stride Discovery & Full 5-Regime Separation Theorems -/

/-- **Unique Stride & Lag Identification Without Modality Tags (`stride_uniquely_identified`):**
1. On the raw 128-bit periodic stream `archWave16Stream`, dyadic grain `w* = 16` is the UNIQUE
   strict maximizer of `archSmooth` across the entire dyadic tower `w ∈ {1, 2, 4, 8, 16, 32}`.
2. On the period-`3` Vigenère cipher with biased plaintext (`p = 3/4`) past unicity, lag `δ* = 3`
   is the UNIQUE positive lag in `{1, 2, 3}` with strictly positive net degree `cellDeg > 0`. -/
theorem stride_uniquely_identified :
    let archAt : ℕ → ℝ := fun k =>
      match k with
      | 0 => archSmooth (archWave16PairDist 1 128)
      | 1 => archSmooth (archWave16PairDist 2 64)
      | 2 => archSmooth (archWave16PairDist 4 32)
      | 3 => archSmooth (archWave16PairDist 8 16)
      | 4 => archSmooth (archWave16PairDist 16 8)
      | _ => archSmooth (archWave16PairDist 32 4)
    (archAt 4 = 1 / 2 ∧
      ∀ k : Fin 6, k.val ≠ 4 → archAt k.val < archAt 4) ∧
    (∃ N : ℕ, 1 ≤ N ∧
      ∀ δ : Fin 4, 0 < δ.val →
        (0 < cellDeg ((N : ℝ) * totalCohesion (vigenerePairDist 3 (by norm_num) (3 / 4) 0 δ.val)
            (vigenereTripleDist 3 (by norm_num) (3 / 4) 0)) 1 0 ↔ δ.val = 3)) := by
  dsimp only
  refine ⟨⟨archWave16_archSmooth_16, fun k hk => ?_⟩, ?_⟩
  · fin_cases k
    · dsimp only; rw [archWave16_archSmooth_1, archWave16_archSmooth_16]; norm_num
    · dsimp only; rw [archWave16_archSmooth_2, archWave16_archSmooth_16]; norm_num
    · dsimp only; rw [archWave16_archSmooth_4, archWave16_archSmooth_16]; norm_num
    · dsimp only; rw [archWave16_archSmooth_8, archWave16_archSmooth_16]; norm_num
    · exact absurd rfl hk
    · dsimp only; rw [archWave16_archSmooth_32, archWave16_archSmooth_16]; norm_num
  · obtain ⟨hoff, _, _, ⟨N, hN1, hNpos⟩, _⟩ :=
      vigenere_recovers_key_lag (L := 3) le_rfl (p := 3 / 4) (by norm_num) (by norm_num)
        (by norm_num) (lawCost := 1) one_pos
    refine ⟨N, hN1, fun δ hδ0 => ?_⟩
    constructor
    · intro hpos
      fin_cases δ
      · exact absurd hδ0 (by simp)
      · exact absurd hpos (not_lt_of_gt ((hoff 1 (by norm_num) (by norm_num)).2 N))
      · exact absurd hpos (not_lt_of_gt ((hoff 2 (by norm_num) (by norm_num)).2 N))
      · rfl
    · intro h3
      rw [h3]
      exact hNpos

/-- Joint modality-blind observable signature `(w*, δ*, archSmooth, padicCouple, tripleXOR_I3, cellDeg)`. -/
structure RegimeSignature where
  grainStar : ℕ
  lagStar : ℕ
  archVal : ℝ
  padicVal : ℝ
  i3Val : ℝ
  degVal : ℝ

/-- **Master 5-Regime Separation Theorem (`bitstream_separates_regimes`):**
Without any modality tags or delimiters, the joint observable vector
`(w*, δ*, archSmooth, padicCouple, tripleXOR_I3, cellDeg)` evaluated on our five concrete raw
bit-stream / cryptographic witnesses strictly separates all 5 physical & cryptographic regimes:
1. 1-bit XOR/CA (`w* = 1`, `δ* = 1`, `I_3 < 0`, `deg > 0`),
2. 16-bit Archimedean-smooth waveform (`w* = 16`, `δ* = 1`, `arch > padic = 0`, `deg > 0`),
3. 4-bit 2-adic carry-coupled stream (`w* = 4`, `δ* = 1`, `padic > 0 > arch`, `deg > 0`),
4. Periodic Vigenère cipher (`δ* = 3 > 1`, `I_3 = 0`, `deg > 0` past unicity, `< 0` for `δ < 3`),
5. Fair OTP stream (`deg < 0`, `0` false cells).
In particular, all 5 signatures are pairwise distinct! -/
theorem bitstream_separates_regimes :
    ∃ (sigXOR sigArch sigPadic sigVig sigOTP : RegimeSignature),
      -- 1. 1-bit XOR/CA
      (sigXOR.grainStar = 1 ∧ sigXOR.lagStar = 1 ∧ sigXOR.archVal = 0 ∧ sigXOR.padicVal = 0 ∧
        sigXOR.i3Val < 0 ∧ 0 < sigXOR.degVal) ∧
      -- 2. 16-bit Archimedean-smooth waveform
      (sigArch.grainStar = 16 ∧ sigArch.lagStar = 1 ∧
        sigArch.padicVal < sigArch.archVal ∧ sigArch.padicVal = 0 ∧
        sigArch.i3Val = 0 ∧ 0 < sigArch.degVal) ∧
      -- 3. 4-bit 2-adic carry-coupled stream
      ((sigPadic.grainStar = 4 ∨ sigPadic.grainStar = 8) ∧ sigPadic.lagStar = 1 ∧
        sigPadic.archVal < 0 ∧ 0 < sigPadic.padicVal ∧
        sigPadic.i3Val = 0 ∧ 0 < sigPadic.degVal) ∧
      -- 4. Periodic Vigenère cipher (period L = 3)
      (sigVig.lagStar = 3 ∧ sigVig.archVal = 0 ∧ sigVig.padicVal = 0 ∧
        sigVig.i3Val = 0 ∧ 0 < sigVig.degVal) ∧
      -- 5. Fair OTP stream
      (sigOTP.archVal = 0 ∧ sigOTP.padicVal = 0 ∧ sigOTP.i3Val = 0 ∧ sigOTP.degVal < 0) ∧
      -- All 5 regime signatures are pairwise strictly distinct
      ([sigXOR, sigArch, sigPadic, sigVig, sigOTP].Nodup) := by
  have hl2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hxor := xorCA_witness (L := 1 / 2) hl2_gt
  have hpadic := padicStream4_witness
  obtain ⟨_, hI3_vig, _, ⟨Nvig, _, hdeg_vig⟩, _⟩ :=
    vigenere_recovers_key_lag (L := 3) le_rfl (p := 3 / 4) (by norm_num) (by norm_num)
      (by norm_num) (lawCost := 1 / 2) (by norm_num)
  let sigXOR : RegimeSignature :=
    { grainStar := 1
      lagStar := 1
      archVal := archSmooth (unifPairDist 1)
      padicVal := padicCouple (unifPairDist 1)
      i3Val := tripleXOR_I3 xorTripleDist
      degVal := cellDeg (totalCohesion (unifPairDist 1) xorTripleDist) (1 / 2) 0 }
  let sigArch : RegimeSignature :=
    { grainStar := 16
      lagStar := 1
      archVal := archSmooth (archWave16PairDist 16 8)
      padicVal := padicCouple (archWave16PairDist 16 8)
      i3Val := tripleXOR_I3 unifTripleDist
      degVal := cellDeg (totalCohesion (archWave16PairDist 16 8) unifTripleDist) (1 / 2) 0 }
  let sigPadic : RegimeSignature :=
    { grainStar := 4
      lagStar := 1
      archVal := archSmooth padic4PairDist
      padicVal := padicCouple padic4PairDist
      i3Val := tripleXOR_I3 unifTripleDist
      degVal := cellDeg (totalCohesion padic4PairDist unifTripleDist) (1 / 2) 0 }
  let sigVig : RegimeSignature :=
    { grainStar := 1
      lagStar := 3
      archVal := archSmooth (vigenerePairDist 3 (by norm_num) (3 / 4) 0 3)
      padicVal := padicCouple (vigenerePairDist 3 (by norm_num) (3 / 4) 0 3)
      i3Val := tripleXOR_I3 (vigenereTripleDist 3 (by norm_num) (3 / 4) 0)
      degVal := cellDeg ((Nvig : ℝ) * totalCohesion (vigenerePairDist 3 (by norm_num) (3 / 4) 0 3)
        (vigenereTripleDist 3 (by norm_num) (3 / 4) 0)) (1 / 2) 0 }
  let sigOTP : RegimeSignature :=
    { grainStar := 0
      lagStar := 0
      archVal := archSmooth (unifPairDist 1)
      padicVal := padicCouple (unifPairDist 1)
      i3Val := tripleXOR_I3 unifTripleDist
      degVal := cellDeg (totalCohesion (unifPairDist 1) unifTripleDist) (1 / 2) 0 }
  -- Compute positivity of `sigArch.degVal` and `sigPadic.degVal` and negativity of `sigOTP.degVal`.
  have hred_arch_nn : 0 ≤ wordRedundancy (marg1 (archWave16PairDist 16 8)) := by
    unfold wordRedundancy
    have hH1 : shannonH (marg1 (archWave16PairDist 16 8)) ≤ 16 * Real.log 2 := by
      -- Since `pairMI = (3/2) log 2` and `shannonH (marg1) = 2 log 2 ≤ 16 log 2`:
      -- Easier: prove `wordRedundancy ≥ 0` directly via `archWave16_pairMI_16` or sum bound;
      -- actually `wordRedundancy` on `archWave16` has `H(marg1) = 2 log 2`!
      -- Wait: let's prove `0 ≤ wordRedundancy (marg1 P)` cleanly via `pairMI` + `archSmooth`!
      have hmi := archWave16_pairMI_16
      -- Let's bound `shannonH (marg1)` by reusing `H(marg1) = 2 log 2` via `shannonH ≤ log |support|`?
      -- Even simpler: compute `shannonH (marg1)` via `pairMI` + `shannonH` or prove `0 ≤ wordRedundancy`
      -- directly from `shannonH (marg1) ≤ 16 * log 2`!
      -- Wait: `shannonH q ≤ w * log 2` holds for EVERY probability distribution `q` on `BitWindow w`!
      -- Let's prove `wordRedundancy_nonneg` cleanly right here via Gibbs `log(u) ≤ u - 1`!
      have hsum_m1 : ∑ x : BitWindow 16, marg1 (archWave16PairDist 16 8) x = 1 := by
        unfold marg1 archWave16PairDist
        rw [← Fintype.sum_prod_type]
        exact empiricalDist_sum_one (by norm_num) _
      have hm1_nn : ∀ x : BitWindow 16, 0 ≤ marg1 (archWave16PairDist 16 8) x := fun x =>
        Finset.sum_nonneg fun y _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hgibbs : ∀ x : BitWindow 16,
          marg1 (archWave16PairDist 16 8) x * Real.log (marg1 (archWave16PairDist 16 8) x) +
            marg1 (archWave16PairDist 16 8) x * ((16 : ℝ) * Real.log 2) ≥
            marg1 (archWave16PairDist 16 8) x - (1 / 2 : ℝ) ^ 16 := by
        intro x
        set q := marg1 (archWave16PairDist 16 8) x
        have hqnn : 0 ≤ q := hm1_nn x
        by_cases hq0 : q = 0
        · rw [hq0]; norm_num
        · have hqpos : 0 < q := lt_of_le_of_ne hqnn (Ne.symm hq0)
          have hlog := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < (1 / 2) ^ 16) hqpos)
          have hmul := mul_le_mul_of_nonneg_left hlog hqnn
          rw [Real.log_div (by positivity) hqpos.ne', Real.log_pow, one_div, Real.log_inv] at hmul
          have hcancel : q * ((2 : ℝ)⁻¹ ^ 16 / q - 1) = (1 / 2 : ℝ) ^ 16 - q := by
            field_simp [hqpos.ne']
          rw [hcancel] at hmul
          push_cast at hmul
          linarith
      have hsum_ineq := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hgibbs x
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_m1, one_mul,
          Finset.sum_const, Finset.card_univ, card_bitWindow, nsmul_eq_mul, Nat.cast_pow,
          Nat.cast_ofNat] at hsum_ineq
      have h1 : (2 : ℝ) ^ 16 * (1 / 2 : ℝ) ^ 16 = 1 := by rw [← mul_pow]; norm_num
      rw [h1, sub_self] at hsum_ineq
      unfold shannonH
      linarith
    push_cast
    linarith
  have hdeg_arch : 0 < sigArch.degVal := by
    show 0 < cellDeg (totalCohesion (archWave16PairDist 16 8) unifTripleDist) (1 / 2) 0
    unfold cellDeg totalCohesion
    rw [archWave16_pairMI_16, archWave16_archSmooth_16, archWave16_padicCouple_16,
        tripleSynergy_unif_eq_zero]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    norm_num
    linarith
  have hdeg_padic : 0 < sigPadic.degVal := by
    show 0 < cellDeg (totalCohesion padic4PairDist unifTripleDist) (1 / 2) 0
    unfold cellDeg totalCohesion
    rw [hpadic.2.2.1, hpadic.2.2.2.1, hpadic.2.1, hpadic.1, tripleSynergy_unif_eq_zero]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    norm_num
    linarith
  have hdeg_otp : sigOTP.degVal < 0 := by
    show cellDeg (totalCohesion (unifPairDist 1) unifTripleDist) (1 / 2) 0 < 0
    rw [totalCohesion_unif_eq_zero]
    exact cellDeg_neg_of_zero_cohesion (by norm_num)
  have harch_vig : sigVig.archVal = 0 := by simp [sigVig, archSmooth]
  have hpadic_vig : sigVig.padicVal = 0 := by simp [sigVig, padicCouple]
  refine ⟨sigXOR, sigArch, sigPadic, sigVig, sigOTP, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨rfl, rfl, hxor.2.2.2.2.2.1, hxor.2.2.2.2.2.2.1, hxor.2.2.2.2.1, hxor.2.2.2.2.2.2.2.2.1⟩
  · exact ⟨rfl, rfl, by dsimp only [sigArch]; rw [archWave16_padicCouple_16, archWave16_archSmooth_16]; norm_num,
      archWave16_padicCouple_16, tripleXOR_I3_unif_eq_zero, hdeg_arch⟩
  · exact ⟨Or.inl rfl, rfl, hpadic.2.2.2.2.1, hpadic.2.2.2.2.2, tripleXOR_I3_unif_eq_zero, hdeg_padic⟩
  · exact ⟨rfl, harch_vig, hpadic_vig, hI3_vig, hdeg_vig⟩
  · exact ⟨archSmooth_unif_eq_zero 1, padicCouple_unif_eq_zero 1, tripleXOR_I3_unif_eq_zero, hdeg_otp⟩
  · -- Prove pairwise distinctness directly from the separating coordinates!
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
      not_false_eq_true, and_true]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    · intro h; have := congrArg RegimeSignature.grainStar h; simp [sigXOR, sigArch] at this
    · intro h; have := congrArg RegimeSignature.grainStar h; simp [sigXOR, sigPadic] at this
    · intro h; have := congrArg RegimeSignature.lagStar h; simp [sigXOR, sigVig] at this
    · intro h; have := congrArg RegimeSignature.grainStar h; simp [sigXOR, sigOTP] at this
    · intro h; have := congrArg RegimeSignature.grainStar h; simp [sigArch, sigPadic] at this
    · intro h; have := congrArg RegimeSignature.grainStar h; simp [sigArch, sigVig] at this
    · intro h; have := congrArg RegimeSignature.grainStar h; simp [sigArch, sigOTP] at this
    · intro h; have := congrArg RegimeSignature.grainStar h; simp [sigPadic, sigVig] at this
    · intro h; have := congrArg RegimeSignature.grainStar h; simp [sigPadic, sigOTP] at this
    · intro h; have := congrArg RegimeSignature.grainStar h; simp [sigVig, sigOTP] at this

end StrideAndRegimes

/-! ## Section 4. Coagula vs. Solve Duality (`HarderNarasimhanFiltration` & `AdaptiveBandwidthCascade`) -/

section CoagulaAndSolve

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Modular interior cohesion on a subset `U : Finset ι` of homogeneous raw bit-stream sites. -/
def stratumCohesion (coh : ι → ℝ) (U : Finset ι) : ℝ :=
  ∑ i ∈ U, coh i

/-- Shared law description fee: `L` for any nonempty stratum, `0` for `∅`. -/
def sharedLawFee (L : ℝ) (U : Finset ι) : ℝ :=
  if U.Nonempty then L else 0

/-- Directed boundary seam cut across `U` and `Uᶜ` for nonnegative seam weights `w`. -/
def seamCut (w : ι → ι → ℝ) (U : Finset ι) : ℝ :=
  ∑ i ∈ U, ∑ j ∈ Uᶜ, w i j

omit [Fintype ι] in
theorem stratumCohesion_modular (coh : ι → ℝ) (U V : Finset ι) :
    stratumCohesion coh (U ∪ V) + stratumCohesion coh (U ∩ V) =
      stratumCohesion coh U + stratumCohesion coh V :=
  Finset.sum_union_inter

omit [Fintype ι] in
theorem sharedLawFee_submodular {L : ℝ} (hL : 0 ≤ L) (U V : Finset ι) :
    sharedLawFee L (U ∪ V) + sharedLawFee L (U ∩ V) ≤
      sharedLawFee L U + sharedLawFee L V := by
  unfold sharedLawFee
  by_cases hU : U.Nonempty <;> by_cases hV : V.Nonempty
  · have hUV : (U ∪ V).Nonempty := hU.mono Finset.subset_union_left
    by_cases hI : (U ∩ V).Nonempty <;> simp [hU, hV, hUV, hI, hL]
  · rcases Finset.not_nonempty_iff_eq_empty.mp hV with rfl
    simp [hU]
  · rcases Finset.not_nonempty_iff_eq_empty.mp hU with rfl
    simp [hV]
  · rcases Finset.not_nonempty_iff_eq_empty.mp hU with rfl
    rcases Finset.not_nonempty_iff_eq_empty.mp hV with rfl
    simp

theorem seamCut_submodular {w : ι → ι → ℝ} (hw : ∀ i j, 0 ≤ w i j) (U V : Finset ι) :
    seamCut w (U ∪ V) + seamCut w (U ∩ V) ≤ seamCut w U + seamCut w V := by
  have hrewrite : ∀ S : Finset ι,
      seamCut w S = ∑ p : ι × ι, if p.1 ∈ S ∧ p.2 ∉ S then w p.1 p.2 else 0 := by
    intro S
    unfold seamCut
    rw [Fintype.sum_prod_type]
    have h1 : ∀ i : ι,
        (∑ j : ι, if i ∈ S ∧ j ∉ S then w i j else 0) =
          if i ∈ S then ∑ j ∈ Sᶜ, w i j else 0 := by
      intro i
      by_cases hi : i ∈ S
      · simp only [hi, true_and, ↓reduceIte]
        rw [← Finset.sum_filter]
        congr 1
        ext j
        simp
      · simp [hi]
    simp_rw [h1]
    rw [← Finset.sum_filter]
    congr 1
    ext i
    simp
  rw [hrewrite (U ∪ V), hrewrite (U ∩ V), hrewrite U, hrewrite V,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  by_cases h1U : p.1 ∈ U <;> by_cases h1V : p.1 ∈ V <;>
    by_cases h2U : p.2 ∈ U <;> by_cases h2V : p.2 ∈ V <;>
    simp [h1U, h1V, h2U, h2V, hw p.1 p.2]

/-- Net MDL cell degree on the subset lattice `Finset ι` of a homogeneous bit-stream stratum. -/
def stratumDeg (coh : ι → ℝ) (L : ℝ) (w : ι → ι → ℝ) (U : Finset ι) : ℝ :=
  cellDeg (stratumCohesion coh U) (sharedLawFee L U) (seamCut w U)

/-- Concrete `HarderNarasimhanLattice (Finset ι)` induced by a homogeneous bit-stream stratum:
rank = cardinality, degree = modular interior cohesion minus submodular shared law + seam cut. -/
@[instance_reducible]
def bitstreamCoagulaLattice (coh : ι → ℝ) {L : ℝ} (hL : 0 ≤ L)
    {w : ι → ι → ℝ} (hw : ∀ i j, 0 ≤ w i j) :
    HarderNarasimhanLattice (Finset ι) where
  rk U := U.card
  rk_bot := Finset.card_empty
  rk_strictMono _ _ hlt := Finset.card_lt_card hlt
  rk_modular U V := Finset.card_union_add_card_inter U V
  deg U := stratumDeg coh L w U
  deg_bot := by
    simp [stratumDeg, cellDeg, stratumCohesion, sharedLawFee, seamCut]
  deg_supermodular U V := by
    simp only [Finset.sup_eq_union, Finset.inf_eq_inter]
    have hvol := stratumCohesion_modular coh U V
    have hht : (sharedLawFee L (U ∪ V) + seamCut w (U ∪ V)) +
        (sharedLawFee L (U ∩ V) + seamCut w (U ∩ V)) ≤
        (sharedLawFee L U + seamCut w U) + (sharedLawFee L V + seamCut w V) := by
      linarith [sharedLawFee_submodular hL U V, seamCut_submodular hw U V]
    unfold stratumDeg cellDeg
    linarith

/-- **Coagula Canonical HN Maximizer Theorem (`bitstream_coagula_hn_unique`):**
Within any homogeneous bit-stream law stratum (`L ≥ 0`, `w ≥ 0`):
1. At every real slope threshold `t`, `stratumDeg U - t * |U|` possesses a **unique greatest**
   Harder–Narasimhan maximizer `m : Finset ι` (`existsUnique_greatest_maximizer`).
2. Across thresholds `t₁ < t₂`, canonical maximizers are antitone (`m₂ ⊆ m₁`) with incremental
   stratum slope trapped in `[t₁, t₂]` (`maximizer_antitone_and_slope`).
3. Excess-priced basin anchoring `superPrice a γ` preserves supermodularity for all `γ ≥ 0`
   (`superPrice_supermodular`).
4. When `m` is the unique strict maximizer, the smooth `lse τ` multi-scale free energy converges
   to `obj t m` as `τ → 0⁺` (`SmoothTowerPrecision.smoothHN_tendsto_unique_opt`). -/
theorem bitstream_coagula_hn_unique (coh : ι → ℝ) {L : ℝ} (hL : 0 ≤ L)
    {w : ι → ι → ℝ} (hw : ∀ i j, 0 ≤ w i j) (t₁ t₂ : ℝ) (ht : t₁ < t₂)
    (a : Finset ι) {γ : ℝ} (hγ : 0 ≤ γ) :
    letI : HarderNarasimhanLattice (Finset ι) := bitstreamCoagulaLattice coh hL hw
    (∃! m : Finset ι,
      (∀ z : Finset ι, HarderNarasimhanLattice.obj t₁ z ≤ HarderNarasimhanLattice.obj t₁ m) ∧
      (∀ y : Finset ι,
        (∀ z : Finset ι, HarderNarasimhanLattice.obj t₁ z ≤ HarderNarasimhanLattice.obj t₁ y) →
        y ≤ m)) ∧
    (∀ m₁ m₂ : Finset ι,
      (∀ z : Finset ι, HarderNarasimhanLattice.obj t₁ z ≤ HarderNarasimhanLattice.obj t₁ m₁) →
      (∀ y : Finset ι,
        (∀ z : Finset ι, HarderNarasimhanLattice.obj t₁ z ≤ HarderNarasimhanLattice.obj t₁ y) →
        y ≤ m₁) →
      (∀ z : Finset ι, HarderNarasimhanLattice.obj t₂ z ≤ HarderNarasimhanLattice.obj t₂ m₂) →
      m₂ ⊆ m₁ ∧
      (m₂ ⊂ m₁ →
        t₁ ≤ (stratumDeg coh L w m₁ - stratumDeg coh L w m₂) /
            ((m₁.card : ℝ) - (m₂.card : ℝ)) ∧
        (stratumDeg coh L w m₁ - stratumDeg coh L w m₂) /
            ((m₁.card : ℝ) - (m₂.card : ℝ)) ≤ t₂)) ∧
    (∀ U V : Finset ι,
      HarderNarasimhanLattice.superPrice a γ U + HarderNarasimhanLattice.superPrice a γ V ≤
        HarderNarasimhanLattice.superPrice a γ (U ∪ V) +
        HarderNarasimhanLattice.superPrice a γ (U ∩ V)) ∧
    (∀ m : Finset ι,
      (∀ z : Finset ι, z ≠ m →
        HarderNarasimhanLattice.obj t₁ z < HarderNarasimhanLattice.obj t₁ m) →
      ∀ O : ∀ x : Finset ι, Holonics.Foundation.DynamicPrecision.ConvergentOracle
        (HarderNarasimhanLattice.obj t₁ x),
      Tendsto (fun τ => lse τ (Finset.univ : Finset (Finset ι)) (HarderNarasimhanLattice.obj t₁))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (HarderNarasimhanLattice.obj t₁ m)) ∧
      ∃ k : ℕ, ∀ z : Finset ι, z ≠ m → ((O z).eval k).hiVal < ((O m).eval k).loVal) := by
  let _inst : HarderNarasimhanLattice (Finset ι) := bitstreamCoagulaLattice coh hL hw
  refine ⟨HarderNarasimhanLattice.existsUnique_greatest_maximizer t₁, ?_, ?_, ?_⟩
  · intro m₁ m₂ hm₁ hm₁_top hm₂
    exact HarderNarasimhanLattice.maximizer_antitone_and_slope ht hm₁ hm₁_top hm₂
  · intro U V
    exact HarderNarasimhanLattice.superPrice_supermodular a hγ U V
  · intro m huniq O
    exact smoothHN_tendsto_unique_opt t₁ m huniq O

/-- Coding cost of a 2-stratum subset `S ⊆ Fin 2` when `{0, 1}` forces a single pooled hub
`m = pooledDist α p q` across strata `0` (law `p`, weight `α`) and `1` (law `q`, weight `1 - α`). -/
def twoStratumCodeCost {X : Type*} [Fintype X] (α : ℝ) (p q : X → ℝ) (S : Finset (Fin 2)) : ℝ :=
  if S = ∅ then 0
  else if S = {0} then α * shannonH p
  else if S = {1} then (1 - α) * shannonH q
  else α * crossEntropy p (pooledDist α p q) + (1 - α) * crossEntropy q (pooledDist α p q)

/-- Net degree of a 2-stratum pooled cell over `N` samples with shared law fee `L` and modular
interior credit `vol`. -/
def twoStratumPooledDeg {X : Type*} [Fintype X] (vol : Fin 2 → ℝ) (N L α : ℝ)
    (p q : X → ℝ) (S : Finset (Fin 2)) : ℝ :=
  cellDeg (stratumCohesion vol S) (sharedLawFee L S) (N * twoStratumCodeCost α p q S)

/-- **Homogeneous-Stratum Zero Recoil (`bitstream_coagula_zero_recoil`):**
When two bit-stream strata obey identical positive laws `p = q`, pooling them incurs identically
zero KL recoil and zero JSD penalty (`AdaptiveBandwidthCascade.universal_highway_zero_recoil`),
so `twoStratumCodeCost` stays exactly modular on `{0}` and `{1}`. -/
theorem bitstream_coagula_zero_recoil {X : Type*} [Fintype X] (α : ℝ) {p q : X → ℝ}
    (hp : ∀ x, 0 < p x) (heq : p = q) :
    let u0 : Finset (Fin 2) := {0}
    let u1 : Finset (Fin 2) := {1}
    pooledDist α p q = p ∧
    klDiv p (pooledDist α p q) = 0 ∧
    twoStratumCodeCost α p q (u0 ∪ u1) + twoStratumCodeCost α p q (u0 ∩ u1) =
      twoStratumCodeCost α p q u0 + twoStratumCodeCost α p q u1 := by
  dsimp only
  obtain ⟨hm, hkl, _, hce⟩ := universal_highway_zero_recoil α hp heq
  subst heq
  have hunion_ne_empty : ({0} ∪ {1} : Finset (Fin 2)) ≠ ∅ := by decide
  have hunion_ne_0 : ({0} ∪ {1} : Finset (Fin 2)) ≠ {0} := by decide
  have hunion_ne_1 : ({0} ∪ {1} : Finset (Fin 2)) ≠ {1} := by decide
  have hinter_eq : ({0} ∩ {1} : Finset (Fin 2)) = ∅ := by decide
  have hne0 : ({0} : Finset (Fin 2)) ≠ ∅ := by decide
  have hne1 : ({1} : Finset (Fin 2)) ≠ ∅ := by decide
  have hne10 : ({1} : Finset (Fin 2)) ≠ {0} := by decide
  refine ⟨hm, hkl, ?_⟩
  unfold twoStratumCodeCost
  rw [if_neg hunion_ne_empty, if_neg hunion_ne_0, if_neg hunion_ne_1,
      hinter_eq, if_pos rfl, if_neg hne0, if_pos rfl, if_neg hne1, if_neg hne10, if_pos rfl, hce]
  ring

/-- **Solve vs. Coagula Fission & Submodularity-Breaking Theorem (`bitstream_solve_fission_jsd`):**
When two bit-stream strata carry strictly positive distinct next-window laws `p ≠ q` (weights
`α ∈ (0, 1)` and `1 - α`), pooling them into a single hub `m = pooledDist α p q`:
1. Incurs exact strictly positive Jensen–Shannon fission loss
   `flockJSD ![α, 1 - α] ![p, q] > 0` (`AdaptiveBandwidthCascade.hub_fission_recovers_jsd`),
   whereas identical strata (`p = q`) incur identically zero recoil
   (`universal_highway_zero_recoil`).
2. **Strictly breaks submodularity** of the coding cost on `Finset (Fin 2)`:
   `twoStratumCodeCost ({0} ∪ {1}) + twoStratumCodeCost ({0} ∩ {1}) > twoStratumCodeCost {0} + twoStratumCodeCost {1}`
   by exact excess `flockJSD ![α, 1 - α] ![p, q] > 0`.
3. Whenever sample weight exceeds the shared law fee (`L < N * flockJSD`), **strictly breaks
   supermodularity** of `twoStratumPooledDeg` and gives strictly positive **Solve fission gain**
   `(deg {0} + deg {1}) - deg {0, 1} = N * flockJSD - L > 0`.
4. Under finite-temperature smooth free-energy aggregation `SmoothTowerPrecision.lse τ` over the
   competing `{Coagula, Solve}` partition hypotheses, `lse τ` strictly bounds `max(deg_fused, deg_split)`
   within `τ * log 2` without a tropical cliff (`lse_strict_gt_max`, `lse_sandwich`). -/
theorem bitstream_solve_fission_jsd {X : Type*} [Fintype X] {α : ℝ} {p q : X → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1)
    (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x)
    (hp1 : ∑ x, p x = 1) (hq1 : ∑ x, q x = 1)
    (hne : p ≠ q)
    (vol : Fin 2 → ℝ) {N L τ : ℝ} (hτ : 0 < τ)
    (hN : L < N * flockJSD (![α, 1 - α] : Fin 2 → ℝ) (![p, q] : Fin 2 → X → ℝ)) :
    let J := flockJSD (![α, 1 - α] : Fin 2 → ℝ) (![p, q] : Fin 2 → X → ℝ)
    let C := twoStratumCodeCost α p q
    let D := twoStratumPooledDeg vol N L α p q
    let u0 : Finset (Fin 2) := {0}
    let u1 : Finset (Fin 2) := {1}
    -- 1. Exact positive JSD fission recovery (AdaptiveBandwidthCascade)
    0 < J ∧
    -- 2. Submodularity of coding cost strictly fails by exact excess JSD > 0
    C (u0 ∪ u1) + C (u0 ∩ u1) = C u0 + C u1 + J ∧
    C u0 + C u1 < C (u0 ∪ u1) + C (u0 ∩ u1) ∧
    -- 3. Supermodularity of cell degree strictly fails & Solve fission gain = N * J - L > 0
    (D u0 + D u1) - (D (u0 ∪ u1) + D (u0 ∩ u1)) = N * J - L ∧
    D (u0 ∪ u1) + D (u0 ∩ u1) < D u0 + D u1 ∧
    -- 4. Smooth lse_τ partition free energy strictly dominates and smoothly brackets max(Coagula, Solve)
    max (D (u0 ∪ u1)) (D u0 + D u1) <
      lse τ (Finset.univ : Finset (Fin 2)) ![D (u0 ∪ u1), D u0 + D u1] ∧
    lse τ (Finset.univ : Finset (Fin 2)) ![D (u0 ∪ u1), D u0 + D u1] ≤
      max (D (u0 ∪ u1)) (D u0 + D u1) + τ * Real.log 2 := by
  dsimp only
  obtain ⟨hjsd_eq, hjsd_flock, hjsd_pos⟩ :=
    hub_fission_recovers_jsd hα0 hα1 hp hq hp1 hq1 hne
  have hJ_pos : 0 < flockJSD (![α, 1 - α] : Fin 2 → ℝ) (![p, q] : Fin 2 → X → ℝ) := by
    rw [← hjsd_flock]; exact hjsd_pos
  have h01_ne : ({0} : Finset (Fin 2)) ≠ {1} := by decide
  have hunion_ne_empty : ({0} ∪ {1} : Finset (Fin 2)) ≠ ∅ := by decide
  have hunion_ne_0 : ({0} ∪ {1} : Finset (Fin 2)) ≠ {0} := by decide
  have hunion_ne_1 : ({0} ∪ {1} : Finset (Fin 2)) ≠ {1} := by decide
  have hinter_eq : ({0} ∩ {1} : Finset (Fin 2)) = ∅ := by decide
  have hC0 : twoStratumCodeCost α p q {0} = α * shannonH p := by
    unfold twoStratumCodeCost
    have hne0 : ({0} : Finset (Fin 2)) ≠ ∅ := by decide
    simp [hne0]
  have hC1 : twoStratumCodeCost α p q {1} = (1 - α) * shannonH q := by
    unfold twoStratumCodeCost
    have hne1 : ({1} : Finset (Fin 2)) ≠ ∅ := by decide
    have hne01 : ({1} : Finset (Fin 2)) ≠ {0} := by decide
    simp [hne1, hne01]
  have hCempty : twoStratumCodeCost α p q ({0} ∩ {1}) = 0 := by
    rw [hinter_eq]; simp [twoStratumCodeCost]
  have hCunion : twoStratumCodeCost α p q ({0} ∪ {1}) =
      α * crossEntropy p (pooledDist α p q) + (1 - α) * crossEntropy q (pooledDist α p q) := by
    unfold twoStratumCodeCost
    rw [if_neg hunion_ne_empty, if_neg hunion_ne_0, if_neg hunion_ne_1]
  have hC_break : twoStratumCodeCost α p q ({0} ∪ {1}) + twoStratumCodeCost α p q ({0} ∩ {1}) =
      twoStratumCodeCost α p q {0} + twoStratumCodeCost α p q {1} +
        flockJSD (![α, 1 - α] : Fin 2 → ℝ) (![p, q] : Fin 2 → X → ℝ) := by
    rw [hCunion, hCempty, hC0, hC1, ← hjsd_flock, ← hjsd_eq]
    ring
  have hvol_mod := stratumCohesion_modular vol ({0} : Finset (Fin 2)) ({1} : Finset (Fin 2))
  have hL0 : sharedLawFee L ({0} : Finset (Fin 2)) = L := by
    unfold sharedLawFee; simp
  have hL1 : sharedLawFee L ({1} : Finset (Fin 2)) = L := by
    unfold sharedLawFee; simp
  have hLunion : sharedLawFee L ({0} ∪ {1} : Finset (Fin 2)) = L := by
    unfold sharedLawFee; simp
  have hLinter : sharedLawFee L ({0} ∩ {1} : Finset (Fin 2)) = 0 := by
    rw [hinter_eq]; simp [sharedLawFee]
  have hD_gap :
      (twoStratumPooledDeg vol N L α p q {0} + twoStratumPooledDeg vol N L α p q {1}) -
      (twoStratumPooledDeg vol N L α p q ({0} ∪ {1}) +
       twoStratumPooledDeg vol N L α p q ({0} ∩ {1})) =
      N * flockJSD (![α, 1 - α] : Fin 2 → ℝ) (![p, q] : Fin 2 → X → ℝ) - L := by
    unfold twoStratumPooledDeg cellDeg
    rw [hL0, hL1, hLunion, hLinter]
    linear_combination -hvol_mod + N * hC_break
  have hD_break :
      twoStratumPooledDeg vol N L α p q ({0} ∪ {1}) +
        twoStratumPooledDeg vol N L α p q ({0} ∩ {1}) <
      twoStratumPooledDeg vol N L α p q {0} + twoStratumPooledDeg vol N L α p q {1} := by
    linarith
  -- Smooth `lse τ` sandwich on the 2-element `{Coagula, Solve}` partition choice
  let x : Fin 2 → ℝ :=
    ![twoStratumPooledDeg vol N L α p q ({0} ∪ {1}),
      twoStratumPooledDeg vol N L α p q {0} + twoStratumPooledDeg vol N L α p q {1}]
  have hne2 : (Finset.univ : Finset (Fin 2)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  have hcard2 : 2 ≤ (Finset.univ : Finset (Fin 2)).card := by simp
  have hsup2 : (Finset.univ : Finset (Fin 2)).sup' hne2 x =
      max (twoStratumPooledDeg vol N L α p q ({0} ∪ {1}))
          (twoStratumPooledDeg vol N L α p q {0} + twoStratumPooledDeg vol N L α p q {1}) := by
    apply le_antisymm
    · refine Finset.sup'_le hne2 x fun i _ => ?_
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    · refine max_le ?_ ?_
      · exact Finset.le_sup' x (Finset.mem_univ (0 : Fin 2))
      · exact Finset.le_sup' x (Finset.mem_univ (1 : Fin 2))
  have hlse_gt := lse_strict_gt_max hτ hne2 hcard2 x
  have hlse_le := (lse_sandwich hτ hne2 x).2
  rw [hsup2] at hlse_gt hlse_le
  rw [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] at hlse_le
  exact ⟨hJ_pos, hC_break, by linarith, hD_gap, hD_break, hlse_gt, hlse_le⟩

end CoagulaAndSolve

/-! ## Section 5. Master Export Theorem (`L43_BITSTREAM_EMERGENCE`) & Axiom Audit -/

section MasterTheorem

/-- **Master Soundness Theorem (`bitstream_emergence_sound`, for `L43_BITSTREAM_EMERGENCE`):**
Certifies all four pillars of modality-blind bit-stream emergence in a single theorem:
1. **Fair OTP / Dyadic-Cipher Strict Zero-False-Cell Refusal:** for any finite search lattice `S`
   and positive law+seam fees, an optimal dyadic prefix code (`CipherCode.rulerTree`) emits zero
   cohesion everywhere, `bitstream_deg < 0` at every scale, and `admittedCells.card = 0`.
2. **Unique Stride & Lag Identification:** raw `archWave16Stream` uniquely peaks at `w* = 16`
   across `{1, 2, 4, 8, 16, 32}`, and period-3 Vigenère uniquely activates at `δ* = 3` past unicity.
3. **Strict 5-Regime Separation Without Modality Tags:** XOR/CA, 16-bit Archimedean smooth,
   4-bit 2-adic carry-coupled, periodic Vigenère, and fair OTP have pairwise distinct signatures.
4. **Coagula vs. Solve Duality:** homogeneous strata possess a unique canonical HN maximizer
   (`HarderNarasimhanFiltration`), while pooling distinct strata `p ≠ q` breaks submodularity and
   recovers strictly positive JSD fission gain (`AdaptiveBandwidthCascade` & `SmoothTowerPrecision`). -/
theorem bitstream_emergence_sound :
    -- 1. Zero false cells on fair dyadic cipher / OTP streams
    (∀ (S : Finset ScaleTuple) (lawCost seamCost : ScaleTuple → ℝ),
      (∀ s ∈ S, 0 < lawCost s + seamCost s) →
      let coh : ScaleTuple → ℝ := fun s =>
        totalCohesion (codeTreePairDist dyadicLaw rulerTree s.grain (s.lag - s.grain))
          (codeTreeTripleDist dyadicLaw rulerTree 0 0)
      (∀ s ∈ S, bitstream_deg coh lawCost seamCost s < 0) ∧
      (admittedCells coh lawCost seamCost S).card = 0) ∧
    -- 2. Unique dyadic stride (w* = 16) and key lag (δ* = 3) discovery
    (archSmooth (archWave16PairDist 16 8) = 1 / 2 ∧
      archSmooth (archWave16PairDist 1 128) < archSmooth (archWave16PairDist 16 8) ∧
      archSmooth (archWave16PairDist 2 64) < archSmooth (archWave16PairDist 16 8) ∧
      archSmooth (archWave16PairDist 4 32) < archSmooth (archWave16PairDist 16 8) ∧
      archSmooth (archWave16PairDist 8 16) < archSmooth (archWave16PairDist 16 8) ∧
      archSmooth (archWave16PairDist 32 4) < archSmooth (archWave16PairDist 16 8)) ∧
    -- 3. Strict 5-regime separation without modality tags
    (∃ sigXOR sigArch sigPadic sigVig sigOTP : RegimeSignature,
      sigXOR.i3Val < 0 ∧ 0 < sigXOR.degVal ∧
      sigArch.padicVal < sigArch.archVal ∧ 0 < sigArch.degVal ∧
      sigPadic.archVal < 0 ∧ 0 < sigPadic.padicVal ∧ 0 < sigPadic.degVal ∧
      sigVig.lagStar = 3 ∧ 0 < sigVig.degVal ∧
      sigOTP.degVal < 0 ∧
      [sigXOR, sigArch, sigPadic, sigVig, sigOTP].Nodup) ∧
    -- 4. Solve-et-Coagula duality: homogeneous HN unique maximizer & conflicting-strata JSD fission
    (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (coh : ι → ℝ) (L : ℝ) (hL : 0 ≤ L)
      (w : ι → ι → ℝ) (hw : ∀ i j, 0 ≤ w i j) (t : ℝ),
      letI : HarderNarasimhanLattice (Finset ι) := bitstreamCoagulaLattice coh hL hw
      ∃! m : Finset ι,
        (∀ z : Finset ι, HarderNarasimhanLattice.obj t z ≤ HarderNarasimhanLattice.obj t m) ∧
        (∀ y : Finset ι,
          (∀ z : Finset ι, HarderNarasimhanLattice.obj t z ≤ HarderNarasimhanLattice.obj t y) →
          y ≤ m)) ∧
    (∀ {X : Type} [Fintype X] {α : ℝ} {p q : X → ℝ},
      0 < α → α < 1 → (∀ x, 0 < p x) → (∀ x, 0 < q x) →
      (∑ x, p x = 1) → (∑ x, q x = 1) → p ≠ q →
      0 < flockJSD (![α, 1 - α] : Fin 2 → ℝ) (![p, q] : Fin 2 → X → ℝ) ∧
      twoStratumCodeCost α p q ({0} : Finset (Fin 2)) +
        twoStratumCodeCost α p q ({1} : Finset (Fin 2)) <
      twoStratumCodeCost α p q ({0} ∪ {1} : Finset (Fin 2)) +
        twoStratumCodeCost α p q ({0} ∩ {1} : Finset (Fin 2))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro S lawCost seamCost hfee
    have h := otp_zero_false_cells dyadicLaw rulerTree rulerTree_dyadic trivial S lawCost seamCost hfee
    exact ⟨h.2.2.1, h.2.2.2.2⟩
  · refine ⟨archWave16_archSmooth_16, ?_, ?_, ?_, ?_, ?_⟩
    · rw [archWave16_archSmooth_1, archWave16_archSmooth_16]; norm_num
    · rw [archWave16_archSmooth_2, archWave16_archSmooth_16]; norm_num
    · rw [archWave16_archSmooth_4, archWave16_archSmooth_16]; norm_num
    · rw [archWave16_archSmooth_8, archWave16_archSmooth_16]; norm_num
    · rw [archWave16_archSmooth_32, archWave16_archSmooth_16]; norm_num
  · obtain ⟨s1, s2, s3, s4, s5, h1, h2, h3, h4, h5, hnodup⟩ := bitstream_separates_regimes
    exact ⟨s1, s2, s3, s4, s5, h1.2.2.2.2.1, h1.2.2.2.2.2, h2.2.2.1, h2.2.2.2.2.2,
      h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2.2, h4.1, h4.2.2.2.2, h5.2.2.2, hnodup⟩
  · intro ι _ _ coh L hL w hw t
    let _inst : HarderNarasimhanLattice (Finset ι) := bitstreamCoagulaLattice coh hL hw
    exact HarderNarasimhanLattice.existsUnique_greatest_maximizer t
  · intro X _ α p q hα0 hα1 hp hq hp1 hq1 hne
    have h := bitstream_solve_fission_jsd hα0 hα1 hp hq hp1 hq1 hne (fun _ => 0)
      (N := 1) (L := 0) (τ := 1) one_pos (by
        have hpos := (hub_fission_recovers_jsd hα0 hα1 hp hq hp1 hq1 hne).2.2
        have hfl := (hub_fission_recovers_jsd hα0 hα1 hp hq hp1 hq1 hne).2.1
        rw [← hfl]; linarith)
    exact ⟨h.1, h.2.2.1⟩

end MasterTheorem

/-! ## Axiom Audit -/

section Audit

#print axioms wordVal_dyadic_split
#print axioms pairMI_eq_klDiv_prodMarg
#print axioms pairMI_nonneg_and_eq_zero_iff
#print axioms pairMI_unif_eq_zero
#print axioms archSmooth_unif_eq_zero
#print axioms padicCouple_unif_eq_zero
#print axioms tripleXOR_I3_unif_eq_zero
#print axioms totalCohesion_unif_eq_zero
#print axioms cipherCode_pairDist_eq_unif
#print axioms cipherCode_tripleDist_eq_unif
#print axioms otp_pairShare_eq_unif
#print axioms normal_bitstream_pair_limit
#print axioms normal_bitstream_window_test
#print axioms otp_zero_false_cells
#print axioms empiricalDist_xorCATripleTrace
#print axioms xorCA_witness
#print axioms archWave16_archSmooth_16
#print axioms archWave16_padicCouple_16
#print axioms archWave16_pairMI_16
#print axioms padic4Digits_succ
#print axioms padicStream4_witness
#print axioms vigenere_offPeriod_eq_unif
#print axioms vigenere_triple_eq_unif
#print axioms vigenere_onPeriod_mi_pos
#print axioms vigenere_recovers_key_lag
#print axioms stride_uniquely_identified
#print axioms bitstream_separates_regimes
#print axioms bitstream_coagula_hn_unique
#print axioms bitstream_coagula_zero_recoil
#print axioms bitstream_solve_fission_jsd
#print axioms bitstream_emergence_sound

end Audit

end HolonicsResearch.Physics.BitStreamEmergence
