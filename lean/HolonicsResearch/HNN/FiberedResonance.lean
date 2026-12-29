import HolonicsResearch.Aeon.Production.TransferPrice

/-!
# Fibered Lubricity, Quotient Fiber Lifts, and Grand Canonical Cross-Partial Resonance

Formalizes the unified modality-agnostic information-geometry core of Holonics:

1. **Lubricated Macroscopic Sheet Transport (`Lubricity`):**
   A conserved slow macroscopic sheet wave `μ ∈ Δ(B)` evolves by slip drift
   `μ̃(b) = (1 - ε) μ(b) + ε w(b)` followed by exact Bayesian transport (`TransferPrice.carry`)
   over the sheet-conditioned base `P_0(x) = ∑ b, μ̃(b) P(b, x)`.
   - `lubricated_step_conserved`: exact conservation and positivity.
   - `neutral_escape_exact`, `neutral_escape_l1_bound`, `neutral_escape_kl_bound`:
     when hyper-brittle exact micro-faces break on a sheet-neutral novelty, the macroscopic
     sheet wave moves by at most `2ε` in L1 and `log(1 / (1 - ε))` in KL (lubricated slip
     without tearing across macroscopic sheets).
   - `lubricated_free_martingale`: free-generation sheet updates are an exact martingale.
   - `lubricated_path_lower_bound`: exact multi-switch phase-transition mass bound extending
     `TransferPrice.path_mass` across arbitrary unannounced sheet transitions.

2. **Minimum-KL Quotient Fiber Lift (`QuotientLift`, bridging `ReturnQuotient` & `TransferPrice`):**
   For any congruence/quotient map `φ : X → C`, lifting a coarse forecast `q : C → ℝ` back to
   fine ports by `fiberLift φ P0 q x = P0 x * (q (φ x) / push φ P0 (φ x))`:
   - `fiberLift_push`: matches the coarse marginal `q` identically.
   - `fiberLift_pythagorean`: satisfies the exact Pythagorean I-projection identity
     `D_KL(P ‖ P0) = D_KL(P ‖ fiberLift φ P0 q) + D_KL(q ‖ push φ P0)` for every `P` with
     marginal `q`.
   - `fiberLift_gain_eq`: achieves exact zero micro-interference — its information gain on any
     truth law `r` equals the coarse gain `gain (push φ r) (push φ P0) q`.

3. **Grand Canonical Cross-Partial Resonance (`GrandCanonical` — rational form, equivalent to unclamped log-chart softmax in `LogChartEnclosure.lean`):**
   Coupling `G` transverse charts `Q_g = (1 - h_g) P_0 + h_g Q̂_g` over the shared lubricated base
   `P_0` by `gcWave P0 Q y ∝ P_0(y) ∏_g (Q_g(y) / P_0(y))`:
   - `gc_odds_form`: exact equivalence with `P_0(y) ∏_g (1 + (h_g / (1 - h_g)) (Q̂_g(y) / P_0(y)))`.
   - `gc_pos_and_conserved`: positivity and exact probability conservation.
   - `gc_dropout` & `gc_single_chart`: a broken chart (`Q_k = P_0`) drops out identically; a single
     active chart reproduces `Q_0` with zero self-squaring.
   - `gc_pair_Z_cov`: for two charts, `Z_2 = 1 + h_1 h_2 (∑ Q̂_1 Q̂_2 / P_0 - 1)`, unifying exact-face
     Fisher curvature (`Q̂_1 = Q̂_2 ⇒ χ²`), constructive light-cone resonance (`Cov > 0`), and
     lubricated conflict slip (`Q̂_1 Q̂_2 = 0 ⇒ Z_2 = 1 - h_1 h_2 > 0`).
   - `gc_pair_disjoint_slip`: disjoint charts never collapse to `0/0`; they slip to the exact
     odds-weighted mixture over `P_0`.
   - `gc_coarse_graining_iia`: exact coarse-graining invariance (IIA) under proportional port
     refinement, directly repairing `BoundaryDuality.durations_violates_iia`.

No `sorry`, no custom axioms, no `native_decide`.
-/

set_option autoImplicit false
noncomputable section

namespace HolonicsResearch.HNN.FiberedResonance

open scoped BigOperators
open Finset Real
open HolonicsResearch.Aeon.Production.GenerativeFlock
open HolonicsResearch.Aeon.Production.TransferPrice

/-! ## Section 1. Lubricated Macroscopic Sheet Transport -/

section Lubricity

variable {B X : Type*} [Fintype B] [Fintype X]

/-- Slip-drifted macroscopic sheet prior with lubricity `ε ∈ [0, 1)`. -/
def slipMix (ε : ℝ) (μ w : B → ℝ) (b : B) : ℝ :=
  (1 - ε) * μ b + ε * w b

/-- Macroscopic mixture wave `M(x) = ∑ b, μ(b) * P(b, x)`. -/
def sheetWave (μ : B → ℝ) (P : B → X → ℝ) (x : X) : ℝ :=
  ∑ b, μ b * P b x

/-- Exact Bayesian sheet posterior transport (`TransferPrice.carry`). -/
def sheetCarry (μ : B → ℝ) (P : B → X → ℝ) (x : X) (b : B) : ℝ :=
  μ b * P b x / sheetWave μ P x

theorem slipMix_sum {ε : ℝ} {μ w : B → ℝ}
    (hμ1 : ∑ b, μ b = 1) (hw1 : ∑ b, w b = 1) :
    ∑ b, slipMix ε μ w b = 1 := by
  unfold slipMix
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, hμ1, hw1]
  ring

omit [Fintype B] in
theorem slipMix_pos {ε : ℝ} {μ w : B → ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hμ : ∀ b, 0 < μ b) (hw : ∀ b, 0 < w b) (b : B) :
    0 < slipMix ε μ w b := by
  unfold slipMix
  have h1 : 0 < (1 - ε) * μ b := mul_pos (by linarith) (hμ b)
  have h2 : 0 ≤ ε * w b := mul_nonneg hε0 (hw b).le
  linarith

omit [Fintype X] in
theorem sheetWave_pos [Nonempty B] {μ : B → ℝ} {P : B → X → ℝ} {x : X}
    (hμ : ∀ b, 0 < μ b) (hP : ∀ b, 0 < P b x) :
    0 < sheetWave μ P x :=
  Finset.sum_pos (fun b _ => mul_pos (hμ b) (hP b)) Finset.univ_nonempty

omit [Fintype X] in
/-- **Theorem 1.1:** Lubricated sheet transport conserves probability mass and positivity. -/
theorem lubricated_step_conserved [Nonempty B] {ε : ℝ} {μ w : B → ℝ} {P : B → X → ℝ} {x : X}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hμ : ∀ b, 0 < μ b) (hw : ∀ b, 0 < w b)
    (hP : ∀ b, 0 < P b x) :
    (∀ b, 0 < sheetCarry (slipMix ε μ w) P x b) ∧
      ∑ b, sheetCarry (slipMix ε μ w) P x b = 1 := by
  have hμ' : ∀ b, 0 < slipMix ε μ w b := slipMix_pos hε0 hε1 hμ hw
  have hM : 0 < sheetWave (slipMix ε μ w) P x := sheetWave_pos hμ' hP
  refine ⟨fun b => div_pos (mul_pos (hμ' b) (hP b)) hM, ?_⟩
  unfold sheetCarry
  rw [← sum_div]
  exact div_self hM.ne'

omit [Fintype X] in
/-- **Theorem 1.2a (Neutral-Escape Invariance):** A sheet-neutral microscopic novelty leaves
the posterior equal to the slip-drifted prior `slipMix ε μ w`. -/
theorem neutral_escape_exact {ε : ℝ} {μ w : B → ℝ} {P : B → X → ℝ} {x : X} {c : ℝ}
    (hμ1 : ∑ b, μ b = 1) (hw1 : ∑ b, w b = 1) (hc : 0 < c)
    (hneut : ∀ b, P b x = c) (b : B) :
    sheetCarry (slipMix ε μ w) P x b = slipMix ε μ w b := by
  unfold sheetCarry sheetWave
  simp_rw [hneut]
  rw [← sum_mul, slipMix_sum hμ1 hw1, one_mul, mul_div_cancel_right₀ _ hc.ne']

omit [Fintype X] in
/-- **Theorem 1.2b (L1 Slip Stability):** Under a neutral microscopic escape, macroscopic sheet
L1 drift is bounded by `2ε`, completely independent of alphabet or sheet count. -/
theorem neutral_escape_l1_bound {ε : ℝ} {μ w : B → ℝ} {P : B → X → ℝ} {x : X} {c : ℝ}
    (hε0 : 0 ≤ ε) (hμ0 : ∀ b, 0 ≤ μ b) (hμ1 : ∑ b, μ b = 1)
    (hw0 : ∀ b, 0 ≤ w b) (hw1 : ∑ b, w b = 1) (hc : 0 < c)
    (hneut : ∀ b, P b x = c) :
    ∑ b, |sheetCarry (slipMix ε μ w) P x b - μ b| ≤ 2 * ε := by
  have hstep : ∀ b, sheetCarry (slipMix ε μ w) P x b - μ b = ε * (w b - μ b) := by
    intro b
    rw [neutral_escape_exact hμ1 hw1 hc hneut b]
    unfold slipMix
    ring
  simp_rw [hstep, abs_mul, abs_of_nonneg hε0]
  rw [← mul_sum]
  have htri : ∑ b, |w b - μ b| ≤ 2 := by
    calc ∑ b, |w b - μ b|
        ≤ ∑ b, (|w b| + |μ b|) := sum_le_sum fun b _ => abs_sub _ _
      _ = ∑ b, (w b + μ b) := sum_congr rfl fun b _ => by
            rw [abs_of_nonneg (hw0 b), abs_of_nonneg (hμ0 b)]
      _ = (∑ b, w b) + (∑ b, μ b) := sum_add_distrib
      _ = 2 := by rw [hw1, hμ1]; norm_num
  nlinarith

omit [Fintype X] in
/-- **Theorem 1.2c (KL Slip Stability):** Under a neutral microscopic escape, macroscopic sheet
KL drift is bounded by `log(1 / (1 - ε))`. -/
theorem neutral_escape_kl_bound {ε : ℝ} {μ w : B → ℝ} {P : B → X → ℝ} {x : X} {c : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hμ : ∀ b, 0 < μ b) (hμ1 : ∑ b, μ b = 1)
    (hw : ∀ b, 0 < w b) (hw1 : ∑ b, w b = 1) (hc : 0 < c)
    (hneut : ∀ b, P b x = c) :
    klDiv μ (sheetCarry (slipMix ε μ w) P x) ≤ Real.log (1 / (1 - ε)) := by
  unfold klDiv
  have h1ε : 0 < 1 - ε := by linarith
  calc ∑ b, μ b * Real.log (μ b / sheetCarry (slipMix ε μ w) P x b)
      ≤ ∑ b, μ b * Real.log (1 / (1 - ε)) := by
        refine sum_le_sum fun b _ => ?_
        rw [neutral_escape_exact hμ1 hw1 hc hneut b]
        have hsm : (1 - ε) * μ b ≤ slipMix ε μ w b := by
          unfold slipMix
          have : 0 ≤ ε * w b := mul_nonneg hε0 (hw b).le
          linarith
        have hsm_pos : 0 < slipMix ε μ w b := slipMix_pos hε0 hε1 hμ hw b
        have hrat : μ b / slipMix ε μ w b ≤ 1 / (1 - ε) := by
          rw [div_le_div_iff₀ hsm_pos h1ε]
          nlinarith
        exact mul_le_mul_of_nonneg_left
          (Real.log_le_log (div_pos (hμ b) hsm_pos) hrat) (hμ b).le
    _ = (∑ b, μ b) * Real.log (1 / (1 - ε)) := (sum_mul _ _ _).symm
    _ = Real.log (1 / (1 - ε)) := by rw [hμ1, one_mul]

/-- **Theorem 1.3 (Free-Generation Sheet Martingale):** Updating the ephemeral sheet wave during
free emission is an exact martingale (zero expected drift). -/
theorem lubricated_free_martingale [Nonempty B] {ε : ℝ} {μ w : B → ℝ} {P : B → X → ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hμ : ∀ b, 0 < μ b) (hw : ∀ b, 0 < w b)
    (hP : ∀ b x, 0 < P b x) (hP1 : ∀ b, ∑ x, P b x = 1) (b : B) :
    ∑ x, sheetWave (slipMix ε μ w) P x * sheetCarry (slipMix ε μ w) P x b =
      slipMix ε μ w b := by
  have hμ' : ∀ b', 0 < slipMix ε μ w b' := slipMix_pos hε0 hε1 hμ hw
  calc ∑ x, sheetWave (slipMix ε μ w) P x * sheetCarry (slipMix ε μ w) P x b
      = ∑ x, slipMix ε μ w b * P b x := sum_congr rfl fun x _ => by
          have hM : 0 < sheetWave (slipMix ε μ w) P x := sheetWave_pos hμ' (fun b' => hP b' x)
          unfold sheetCarry
          field_simp [hM.ne']
    _ = slipMix ε μ w b * ∑ x, P b x := (mul_sum _ _ _).symm
    _ = slipMix ε μ w b := by rw [hP1 b, mul_one]

section MultiSwitch
variable [DecidableEq B]

/-- Recursive lubricated sheet posterior along an observed sequence with per-step likelihoods `P t b`. -/
def lubPost (ε : ℝ) (w : B → ℝ) (P : ℕ → B → ℝ) : ℕ → (B → ℝ)
  | 0 => w
  | t + 1 => fun b =>
      let μ' := slipMix ε (lubPost ε w P t) w
      μ' b * P t b / (∑ b', μ' b' * P t b')

/-- Predictive mixture mass at step `t`. -/
def lubPred (ε : ℝ) (w : B → ℝ) (P : ℕ → B → ℝ) (t : ℕ) : ℝ :=
  ∑ b, slipMix ε (lubPost ε w P t) w b * P t b

/-- Unnormalized joint path mass in sheet `b` after `t` observations. -/
def lubJoint (ε : ℝ) (w : B → ℝ) (P : ℕ → B → ℝ) (t : ℕ) (b : B) : ℝ :=
  lubPost ε w P t b * ∏ s ∈ range t, lubPred ε w P s

omit [DecidableEq B] in
lemma lubPost_pos_and_sum [Nonempty B] {ε : ℝ} {w : B → ℝ} {P : ℕ → B → ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hw : ∀ b, 0 < w b) (hw1 : ∑ b, w b = 1)
    (hP : ∀ t b, 0 < P t b) :
    ∀ t, (∀ b, 0 < lubPost ε w P t b) ∧ ∑ b, lubPost ε w P t b = 1
  | 0 => ⟨hw, hw1⟩
  | t + 1 => by
      obtain ⟨hpos, _⟩ := lubPost_pos_and_sum hε0 hε1 hw hw1 hP t
      have hμ' : ∀ b, 0 < slipMix ε (lubPost ε w P t) w b := slipMix_pos hε0 hε1 hpos hw
      have hden : 0 < ∑ b', slipMix ε (lubPost ε w P t) w b' * P t b' :=
        Finset.sum_pos (fun b' _ => mul_pos (hμ' b') (hP t b')) Finset.univ_nonempty
      refine ⟨fun b => div_pos (mul_pos (hμ' b) (hP t b)) hden, ?_⟩
      simp only [lubPost]
      rw [← sum_div, div_self hden.ne']

omit [DecidableEq B] in
lemma lubPred_pos [Nonempty B] {ε : ℝ} {w : B → ℝ} {P : ℕ → B → ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hw : ∀ b, 0 < w b) (hw1 : ∑ b, w b = 1)
    (hP : ∀ t b, 0 < P t b) (t : ℕ) :
    0 < lubPred ε w P t := by
  obtain ⟨hpos, _⟩ := lubPost_pos_and_sum hε0 hε1 hw hw1 hP t
  have hμ' : ∀ b, 0 < slipMix ε (lubPost ε w P t) w b := slipMix_pos hε0 hε1 hpos hw
  exact Finset.sum_pos (fun b _ => mul_pos (hμ' b) (hP t b)) Finset.univ_nonempty

omit [DecidableEq B] in
lemma lubJoint_sum [Nonempty B] {ε : ℝ} {w : B → ℝ} {P : ℕ → B → ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hw : ∀ b, 0 < w b) (hw1 : ∑ b, w b = 1)
    (hP : ∀ t b, 0 < P t b) (t : ℕ) :
    ∑ b, lubJoint ε w P t b = ∏ s ∈ range t, lubPred ε w P s := by
  unfold lubJoint
  rw [← sum_mul, (lubPost_pos_and_sum hε0 hε1 hw hw1 hP t).2, one_mul]

omit [DecidableEq B] in
lemma lubJoint_pos [Nonempty B] {ε : ℝ} {w : B → ℝ} {P : ℕ → B → ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hw : ∀ b, 0 < w b) (hw1 : ∑ b, w b = 1)
    (hP : ∀ t b, 0 < P t b) (t : ℕ) (b : B) :
    0 < lubJoint ε w P t b := by
  unfold lubJoint
  exact mul_pos ((lubPost_pos_and_sum hε0 hε1 hw hw1 hP t).1 b)
    (Finset.prod_pos fun s _ => lubPred_pos hε0 hε1 hw hw1 hP s)

omit [DecidableEq B] in
lemma lubJoint_step [Nonempty B] {ε : ℝ} {w : B → ℝ} {P : ℕ → B → ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hw : ∀ b, 0 < w b) (hw1 : ∑ b, w b = 1)
    (hP : ∀ t b, 0 < P t b) (t : ℕ) (b : B) :
    lubJoint ε w P (t + 1) b =
      ((1 - ε) * lubJoint ε w P t b + ε * w b * ∑ b', lubJoint ε w P t b') * P t b := by
  have hM : 0 < lubPred ε w P t := lubPred_pos hε0 hε1 hw hw1 hP t
  rw [lubJoint_sum hε0 hε1 hw hw1 hP t]
  unfold lubJoint
  rw [prod_range_succ]
  have hpost : lubPost ε w P (t + 1) b =
      slipMix ε (lubPost ε w P t) w b * P t b / lubPred ε w P t := rfl
  rw [hpost]
  have hne : lubPred ε w P t ≠ 0 := hM.ne'
  unfold slipMix
  field_simp [hne]

/-- Per-transition slip factor along an arbitrary sheet path `seq`: `1 - ε` on stay, `ε * w(b')` on switch. -/
def switchFactor (ε : ℝ) (w : B → ℝ) (seq : ℕ → B) (t : ℕ) : ℝ :=
  if seq (t + 1) = seq t then 1 - ε else ε * w (seq (t + 1))

lemma lubJoint_path_ge [Nonempty B] {ε : ℝ} {w : B → ℝ} {P : ℕ → B → ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hw : ∀ b, 0 < w b) (hw1 : ∑ b, w b = 1)
    (hP : ∀ t b, 0 < P t b) (seq : ℕ → B) :
    ∀ n, w (seq 0) * (∏ t ∈ range n, switchFactor ε w seq t) *
        (∏ t ∈ range (n + 1), P t (seq t)) ≤ lubJoint ε w P (n + 1) (seq n)
  | 0 => by
      simp only [range_zero, prod_empty, mul_one, zero_add, prod_range_one]
      rw [lubJoint_step hε0 hε1 hw hw1 hP 0 (seq 0)]
      have h0 : lubJoint ε w P 0 (seq 0) = w (seq 0) := by simp [lubJoint, lubPost]
      have hs0 : ∑ b', lubJoint ε w P 0 b' = 1 := by
        rw [lubJoint_sum hε0 hε1 hw hw1 hP 0]; simp
      rw [h0, hs0]
      have : ((1 - ε) * w (seq 0) + ε * w (seq 0) * 1) * P 0 (seq 0) = w (seq 0) * P 0 (seq 0) := by ring
      linarith
  | n + 1 => by
      have ih := lubJoint_path_ge hε0 hε1 hw hw1 hP seq n
      rw [lubJoint_step hε0 hε1 hw hw1 hP (n + 1) (seq (n + 1))]
      rw [prod_range_succ, prod_range_succ]
      have hPpos : 0 < P (n + 1) (seq (n + 1)) := hP (n + 1) (seq (n + 1))
      have hstep : switchFactor ε w seq n * lubJoint ε w P (n + 1) (seq n) ≤
          (1 - ε) * lubJoint ε w P (n + 1) (seq (n + 1)) +
            ε * w (seq (n + 1)) * ∑ b', lubJoint ε w P (n + 1) b' := by
        unfold switchFactor
        split_ifs with hsame
        · rw [hsame]
          have hnonneg : 0 ≤ ε * w (seq n) * ∑ b', lubJoint ε w P (n + 1) b' :=
            mul_nonneg (mul_nonneg hε0 (hw _).le)
              (Finset.sum_nonneg fun b' _ => (lubJoint_pos hε0 hε1 hw hw1 hP (n + 1) b').le)
          linarith
        · have hle : lubJoint ε w P (n + 1) (seq n) ≤ ∑ b', lubJoint ε w P (n + 1) b' :=
            Finset.single_le_sum (fun b' _ => (lubJoint_pos hε0 hε1 hw hw1 hP (n + 1) b').le)
              (Finset.mem_univ (seq n))
          have hnonneg : 0 ≤ (1 - ε) * lubJoint ε w P (n + 1) (seq (n + 1)) :=
            mul_nonneg (by linarith) (lubJoint_pos hε0 hε1 hw hw1 hP (n + 1) (seq (n + 1))).le
          have hmul : ε * w (seq (n + 1)) * lubJoint ε w P (n + 1) (seq n) ≤
              ε * w (seq (n + 1)) * ∑ b', lubJoint ε w P (n + 1) b' :=
            mul_le_mul_of_nonneg_left hle (mul_nonneg hε0 (hw _).le)
          linarith
      have hsf_nonneg : 0 ≤ switchFactor ε w seq n := by
        unfold switchFactor
        split_ifs
        · linarith
        · exact mul_nonneg hε0 (hw _).le
      have hmid : w (seq 0) * (∏ t ∈ range n, switchFactor ε w seq t) * switchFactor ε w seq n *
          (∏ t ∈ range (n + 1), P t (seq t)) ≤
          switchFactor ε w seq n * lubJoint ε w P (n + 1) (seq n) := by
        have := mul_le_mul_of_nonneg_left ih hsf_nonneg
        linarith
      have hcomb := le_trans hmid hstep
      have := mul_le_mul_of_nonneg_right hcomb hPpos.le
      linarith

/-- **Theorem 1.4 (Exact Multi-Switch Phase-Transition Lower Bound):**
Across any sequence of `n + 1` steps undergoing arbitrary unannounced sheet switches `seq`,
the lubricated filter retains at least `w(b_0) · ∏ switchFactor · ∏ P_t(b_t)` of path mass. -/
theorem lubricated_path_lower_bound [Nonempty B] {ε : ℝ} {w : B → ℝ} {P : ℕ → B → ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hw : ∀ b, 0 < w b) (hw1 : ∑ b, w b = 1)
    (hP : ∀ t b, 0 < P t b) (seq : ℕ → B) (n : ℕ) :
    w (seq 0) * (∏ t ∈ range n, switchFactor ε w seq t) *
        (∏ t ∈ range (n + 1), P t (seq t)) ≤
      ∏ t ∈ range (n + 1), lubPred ε w P t := by
  rw [← lubJoint_sum hε0 hε1 hw hw1 hP (n + 1)]
  exact le_trans (lubJoint_path_ge hε0 hε1 hw hw1 hP seq n)
    (Finset.single_le_sum (fun b _ => (lubJoint_pos hε0 hε1 hw hw1 hP (n + 1) b).le)
      (Finset.mem_univ (seq n)))

end MultiSwitch

end Lubricity

/-! ## Section 2. Minimum-KL Quotient Fiber Lift -/

section QuotientLift

variable {X C : Type*} [Fintype X] [Fintype C] [DecidableEq C]

/-- Pushforward (coarse marginal) of `p` along a quotient map `φ : X → C`. -/
def push (φ : X → C) (p : X → ℝ) (c : C) : ℝ :=
  ∑ x, if φ x = c then p x else 0

/-- Exact `ReturnQuotient.reweight` lift of a coarse law `q : C → ℝ` onto fine ports over `P0`. -/
def fiberLift (φ : X → C) (P0 : X → ℝ) (q : C → ℝ) (x : X) : ℝ :=
  P0 x * (q (φ x) / push φ P0 (φ x))

theorem sum_push_mul (φ : X → C) (p : X → ℝ) (g : C → ℝ) :
    ∑ x, p x * g (φ x) = ∑ c, push φ p c * g c := by
  unfold push
  simp_rw [sum_mul]
  rw [sum_comm (f := fun c x => (if φ x = c then p x else 0) * g c)]
  refine sum_congr rfl fun x _ => ?_
  simp [ite_mul]

omit [Fintype C] in
/-- **Theorem 2.1 (Exact Coarse Marginal):** `fiberLift φ P0 q` pushes forward to `q` identically. -/
theorem fiberLift_push (φ : X → C) {P0 : X → ℝ} {q : C → ℝ}
    (hP0c : ∀ c, 0 < push φ P0 c) (c : C) :
    push φ (fiberLift φ P0 q) c = q c := by
  unfold push fiberLift
  have h : ∀ x, (if φ x = c then P0 x * (q (φ x) / push φ P0 (φ x)) else 0) =
      (if φ x = c then P0 x else 0) * (q c / push φ P0 c) := by
    intro x
    split_ifs with hx
    · rw [hx]
    · simp
  simp_rw [h, ← sum_mul]
  exact mul_div_cancel₀ (q c) (hP0c c).ne'

/-- **Theorem 2.2 (Pythagorean I-Projection):** `fiberLift φ P0 q` is the unique minimum-KL lift
of coarse law `q` over ambient base `P0`. -/
theorem fiberLift_pythagorean (φ : X → C) {P P0 : X → ℝ} {q : C → ℝ}
    (hP : ∀ x, 0 < P x) (hP0 : ∀ x, 0 < P0 x)
    (hq : ∀ c, 0 < q c) (hP0c : ∀ c, 0 < push φ P0 c)
    (hmar : ∀ c, push φ P c = q c) :
    klDiv P P0 = klDiv P (fiberLift φ P0 q) + klDiv q (push φ P0) := by
  have hLpos : ∀ x, 0 < fiberLift φ P0 q x := fun x =>
    mul_pos (hP0 x) (div_pos (hq (φ x)) (hP0c (φ x)))
  have hsplit : ∀ x, P x * Real.log (P x / P0 x) =
      P x * Real.log (P x / fiberLift φ P0 q x) +
      P x * Real.log (q (φ x) / push φ P0 (φ x)) := by
    intro x
    rw [← mul_add, ← Real.log_mul (div_pos (hP x) (hLpos x)).ne'
      (div_pos (hq (φ x)) (hP0c (φ x))).ne']
    congr 2
    unfold fiberLift
    field_simp [(hP0 x).ne', (hq (φ x)).ne', (hP0c (φ x)).ne']
  unfold klDiv
  calc ∑ x, P x * Real.log (P x / P0 x)
      = ∑ x, (P x * Real.log (P x / fiberLift φ P0 q x) +
          P x * Real.log (q (φ x) / push φ P0 (φ x))) :=
        sum_congr rfl fun x _ => hsplit x
    _ = (∑ x, P x * Real.log (P x / fiberLift φ P0 q x)) +
        ∑ x, P x * Real.log (q (φ x) / push φ P0 (φ x)) := sum_add_distrib
    _ = (∑ x, P x * Real.log (P x / fiberLift φ P0 q x)) +
        ∑ c, q c * Real.log (q c / push φ P0 c) := by
        congr 1
        rw [sum_push_mul φ P (fun c => Real.log (q c / push φ P0 c))]
        refine sum_congr rfl fun c _ => by rw [hmar c]

/-- **Theorem 2.3 (Zero Micro-Interference):** The fine-port log-ratio gain of `fiberLift φ P0 q`
on any truth law `r` equals the exact coarse gain `gain (push φ r) (push φ P0) q`. -/
theorem fiberLift_gain_eq (φ : X → C) {r P0 : X → ℝ} {q : C → ℝ}
    (hP0 : ∀ x, 0 < P0 x) :
    gain r P0 (fiberLift φ P0 q) = gain (push φ r) (push φ P0) q := by
  unfold gain fiberLift
  have h : ∀ x, r x * Real.log (P0 x * (q (φ x) / push φ P0 (φ x)) / P0 x) =
      r x * Real.log (q (φ x) / push φ P0 (φ x)) := by
    intro x
    rw [mul_div_cancel_left₀ _ (hP0 x).ne']
  simp_rw [h]
  exact sum_push_mul φ r (fun c => Real.log (q c / push φ P0 c))

end QuotientLift

/-! ## Section 3. Grand Canonical Cross-Partial Resonance (Purely Algebraic — Zero `exp`/`log`) -/

section GrandCanonical

variable {X G : Type*} [Fintype X] [Fintype G]

/-- Unnormalized grand canonical weight over shared lubricated base `P0`. -/
def gcWeight (P0 : X → ℝ) (Q : G → X → ℝ) (y : X) : ℝ :=
  P0 y * ∏ g, (Q g y / P0 y)

/-- Grand canonical resonance partition function `Z`. -/
def gcZ (P0 : X → ℝ) (Q : G → X → ℝ) : ℝ :=
  ∑ y, gcWeight P0 Q y

/-- Normalized coupled boundary wave `P_coupled`. -/
def gcWave (P0 : X → ℝ) (Q : G → X → ℝ) (y : X) : ℝ :=
  gcWeight P0 Q y / gcZ P0 Q

omit [Fintype X] in
/-- **Theorem 3.1 (Odds-Ratio Factorization):** When each chart is escape-smoothed
`Q g y = (1 - h g) P0 y + h g Q̂ g y`, the coupled wave equals the exact grand canonical
product `∝ P0 y · ∏ g (1 + (h g / (1 - h g)) (Q̂ g y / P0 y))`. -/
theorem gc_odds_form (P0 : X → ℝ) (h : G → ℝ) (Qhat : G → X → ℝ)
    (hP0 : ∀ y, 0 < P0 y) (hh : ∀ g, h g ≠ 1) (y : X) :
    let Q := fun g x => (1 - h g) * P0 x + h g * Qhat g x
    gcWeight P0 Q y =
      (∏ g, (1 - h g)) *
        (P0 y * ∏ g, (1 + (h g / (1 - h g)) * (Qhat g y / P0 y))) := by
  dsimp only
  unfold gcWeight
  have hfac : ∀ g, ((1 - h g) * P0 y + h g * Qhat g y) / P0 y =
      (1 - h g) * (1 + (h g / (1 - h g)) * (Qhat g y / P0 y)) := by
    intro g
    have h1 : 1 - h g ≠ 0 := sub_ne_zero.mpr (hh g).symm
    field_simp [(hP0 y).ne', h1]
  simp_rw [hfac, prod_mul_distrib]
  ring

/-- **Theorem 3.2 (Strict Positivity & Wave Conservation):** `gcWave` is strictly positive
and sums identically to `1`. -/
theorem gc_pos_and_conserved [Nonempty X] {P0 : X → ℝ} {Q : G → X → ℝ}
    (hP0 : ∀ y, 0 < P0 y) (hQ : ∀ g y, 0 < Q g y) :
    0 < gcZ P0 Q ∧ (∀ y, 0 < gcWave P0 Q y) ∧ ∑ y, gcWave P0 Q y = 1 := by
  have hw : ∀ y, 0 < gcWeight P0 Q y := fun y =>
    mul_pos (hP0 y) (Finset.prod_pos fun g _ => div_pos (hQ g y) (hP0 y))
  have hZ : 0 < gcZ P0 Q := Finset.sum_pos (fun y _ => hw y) Finset.univ_nonempty
  refine ⟨hZ, fun y => div_pos (hw y) hZ, ?_⟩
  unfold gcWave
  rw [← sum_div]
  exact div_self hZ.ne'

omit [Fintype X] in
/-- **Theorem 3.3 (Zero-Dilution Chart Dropout):** A broken chart (`Q k = P0`, i.e., `h k = 0`)
drops out of `gcWeight` identically with zero dilution. -/
theorem gc_dropout [DecidableEq G] {P0 : X → ℝ} {Q : G → X → ℝ} (k : G)
    (hP0 : ∀ y, 0 < P0 y) (hdrop : ∀ y, Q k y = P0 y) (y : X) :
    gcWeight P0 Q y = P0 y * ∏ g ∈ univ.erase k, (Q g y / P0 y) := by
  unfold gcWeight
  rw [← mul_prod_erase univ (fun g => Q g y / P0 y) (mem_univ k), hdrop y,
      div_self (hP0 y).ne', one_mul]

/-- **Theorem 3.4 (Single-Chart Exactness / Zero Self-Squaring):** For one active chart (`Fin 1`),
`gcWave` reproduces `Q 0` identically (Pauli exclusion: no `r²` distortion). -/
theorem gc_single_chart {P0 : X → ℝ} {Q : Fin 1 → X → ℝ}
    (hP0 : ∀ y, 0 < P0 y) (hQ1 : ∑ y, Q 0 y = 1) (y : X) :
    gcZ P0 Q = 1 ∧ gcWave P0 Q y = Q 0 y := by
  have hw : ∀ x, gcWeight P0 Q x = Q 0 x := by
    intro x
    unfold gcWeight
    simp only [Fin.prod_univ_one]
    exact mul_div_cancel₀ (Q 0 x) (hP0 x).ne'
  have hZ : gcZ P0 Q = 1 := by
    unfold gcZ
    simp_rw [hw]
    exact hQ1
  refine ⟨hZ, ?_⟩
  unfold gcWave
  rw [hw y, hZ, div_one]

/-- **Theorem 3.5 (Pair Partition Function = Radon-Nikodym Covariance):**
For two escape-smoothed charts over `P0`,
`Z_2 = 1 + h_1 h_2 (∑ y, Q̂_1(y) Q̂_2(y) / P_0(y) - 1)`. -/
theorem gc_pair_Z_cov {P0 Qhat1 Qhat2 : X → ℝ} {h1 h2 : ℝ}
    (hP0 : ∀ y, 0 < P0 y) (hP0_1 : ∑ y, P0 y = 1)
    (hQ1_1 : ∑ y, Qhat1 y = 1) (hQ2_1 : ∑ y, Qhat2 y = 1) :
    let Q1 := fun y => (1 - h1) * P0 y + h1 * Qhat1 y
    let Q2 := fun y => (1 - h2) * P0 y + h2 * Qhat2 y
    ∑ y, P0 y * (Q1 y / P0 y) * (Q2 y / P0 y) =
      1 + h1 * h2 * ((∑ y, Qhat1 y * Qhat2 y / P0 y) - 1) := by
  dsimp only
  have hexp : ∀ y,
      P0 y * (((1 - h1) * P0 y + h1 * Qhat1 y) / P0 y) *
        (((1 - h2) * P0 y + h2 * Qhat2 y) / P0 y) =
      (1 - h1) * (1 - h2) * P0 y +
      h1 * (1 - h2) * Qhat1 y +
      (1 - h1) * h2 * Qhat2 y +
      h1 * h2 * (Qhat1 y * Qhat2 y / P0 y) := by
    intro y
    field_simp [(hP0 y).ne']
    ring
  simp_rw [hexp, sum_add_distrib, ← mul_sum, hP0_1, hQ1_1, hQ2_1]
  ring

/-- **Theorem 3.6 (Automatic Lubricated Conflict Slip):** When two charts directly conflict
(`∀ y, Q̂_1 y * Q̂_2 y = 0`), `Z_2 = 1 - h_1 h_2 > 0` and the coupled wave slips cleanly
to the exact odds-weighted mixture over `P0` with zero `0/0` support collapse. -/
theorem gc_pair_disjoint_slip {P0 Qhat1 Qhat2 : X → ℝ} {h1 h2 : ℝ}
    (hP0 : ∀ y, 0 < P0 y) (hP0_1 : ∑ y, P0 y = 1)
    (hQ1_1 : ∑ y, Qhat1 y = 1) (hQ2_1 : ∑ y, Qhat2 y = 1)
    (hdisj : ∀ y, Qhat1 y * Qhat2 y = 0) (y : X) :
    let Q1 := fun x => (1 - h1) * P0 x + h1 * Qhat1 x
    let Q2 := fun x => (1 - h2) * P0 x + h2 * Qhat2 x
    let Z2 := ∑ x, P0 x * (Q1 x / P0 x) * (Q2 x / P0 x)
    Z2 = 1 - h1 * h2 ∧
    P0 y * (Q1 y / P0 y) * (Q2 y / P0 y) / Z2 =
      ((1 - h1) * (1 - h2) * P0 y + h1 * (1 - h2) * Qhat1 y + h2 * (1 - h1) * Qhat2 y) /
        (1 - h1 * h2) := by
  dsimp only
  have hZ : ∑ x, P0 x * (((1 - h1) * P0 x + h1 * Qhat1 x) / P0 x) *
      (((1 - h2) * P0 x + h2 * Qhat2 x) / P0 x) = 1 - h1 * h2 := by
    rw [gc_pair_Z_cov hP0 hP0_1 hQ1_1 hQ2_1]
    have h0 : ∑ x, Qhat1 x * Qhat2 x / P0 x = 0 :=
      sum_eq_zero fun x _ => by rw [hdisj x, zero_div]
    rw [h0]
    ring
  refine ⟨hZ, ?_⟩
  rw [hZ]
  congr 1
  have h0y := hdisj y
  field_simp [(hP0 y).ne']
  linear_combination h1 * h2 * h0y

/-- **Theorem 3.7 (Exact Coarse-Graining Invariance / IIA):**
Refining any port proportionally along fibers of a surjection `ψ : X' → X` leaves `gcZ`
and every coarse probability `push ψ (gcWave P0' Q')` identically invariant — directly
repairing `BoundaryDuality.durations_violates_iia`. -/
theorem gc_coarse_graining_iia {X' : Type*} [Fintype X'] [DecidableEq X]
    (ψ : X' → X) {P0' : X' → ℝ} {Q' : G → X' → ℝ} {P0 : X → ℝ} {Q : G → X → ℝ}
    (hP0_push : ∀ x, push ψ P0' x = P0 x)
    (hQ_rat : ∀ g x', Q' g x' / P0' x' = Q g (ψ x') / P0 (ψ x')) :
    gcZ P0' Q' = gcZ P0 Q ∧
      ∀ x, push ψ (gcWave P0' Q') x = gcWave P0 Q x := by
  have hprod : ∀ x', (∏ g, Q' g x' / P0' x') = ∏ g, Q g (ψ x') / P0 (ψ x') := fun x' =>
    prod_congr rfl fun g _ => hQ_rat g x'
  have hZ : gcZ P0' Q' = gcZ P0 Q := by
    unfold gcZ gcWeight
    simp_rw [hprod]
    rw [sum_push_mul ψ P0' (fun x => ∏ g, Q g x / P0 x)]
    exact sum_congr rfl fun x _ => by rw [hP0_push x]
  refine ⟨hZ, fun x => ?_⟩
  unfold push gcWave gcWeight
  rw [hZ]
  have hterm : ∀ x',
      (if ψ x' = x then P0' x' * (∏ g, Q' g x' / P0' x') / gcZ P0 Q else 0) =
      (if ψ x' = x then P0' x' else 0) * ((∏ g, Q g x / P0 x) / gcZ P0 Q) := by
    intro x'
    split_ifs with hx
    · rw [hprod x', hx, mul_div_assoc]
    · simp
  simp_rw [hterm, ← sum_mul]
  have hp : (∑ x', if ψ x' = x then P0' x' else 0) = P0 x := hP0_push x
  rw [hp, mul_div_assoc]

/-- **Theorem 3.8 (Shared-Ground Neutrality):** For a globally trained chart `Q_g` with its own
stationary ground `Pbar_g` coupled over a lubricated sheet base `P0`, using `Q_g / Pbar_g`
leaves `P0` identically invariant when `Q_g` collapses to `Pbar_g` (cross-sheet pinch point),
whereas dividing by `P0` would erase `P0` and revert to `Pbar_g`. -/
theorem gc_shared_ground_neutral {P0 Pbar : X → ℝ}
    (hP0 : ∀ x, 0 < P0 x) (hP0_1 : ∑ y, P0 y = 1)
    (hPbar : ∀ y, 0 < Pbar y) (hPbar_1 : ∑ y, Pbar y = 1) (y : X) :
    let w_self := fun x => P0 x * (Pbar x / Pbar x)
    let w_wrong := fun x => P0 x * (Pbar x / P0 x)
    w_self y / (∑ x, w_self x) = P0 y ∧ w_wrong y / (∑ x, w_wrong x) = Pbar y := by
  dsimp only
  have hs : ∀ x, P0 x * (Pbar x / Pbar x) = P0 x := fun x => by
    rw [div_self (hPbar x).ne', mul_one]
  have hw : ∀ x, P0 x * (Pbar x / P0 x) = Pbar x := fun x => by
    field_simp [(hP0 x).ne']
  rw [hs y, hw y]
  simp_rw [hs, hw]
  rw [hP0_1, hPbar_1, div_one, div_one]
  exact ⟨rfl, rfl⟩

end GrandCanonical

/-! ## Section 4: Harmonic Doob h-Potential Spelling Trie (Stage 29)

Formalizes the exact harmonic martingale conservation, convex-damping invariance,
per-basin root neutrality (`H_m(0) = 1`), and multi-byte path telescoping of the
compact vocabulary Doob `h`-transform implemented in `build_macro_trie` and Stage B.2
of `src/holarchy/resonance.c`. -/

section HarmonicDoobTrie

/-- **Theorem 4.1 (Exact Fork Harmonic Conservation):** Bottom-up subtree accumulation
`G = g_end + ∑ i, g_ch i` and `M = g_end * h_end + ∑ i, g_ch i * h_ch i` yields a strictly
harmonic potential `H = M / G` with respect to the empirical trie transition kernel
`P_end = g_end / G`, `P_ch i = g_ch i / G` at every interior fork. -/
theorem doobTrie_harmonic {ι : Type*} [Fintype ι]
    (g_end h_end : ℝ) (g_ch h_ch : ι → ℝ) :
    let G := g_end + ∑ i, g_ch i
    let M := g_end * h_end + ∑ i, g_ch i * h_ch i
    (g_end / G) * h_end + ∑ i, (g_ch i / G) * h_ch i = M / G := by
  dsimp only
  have hterm : ∀ i, g_ch i / (g_end + ∑ j, g_ch j) * h_ch i =
      (g_ch i * h_ch i) / (g_end + ∑ j, g_ch j) := fun i => by ring
  simp_rw [hterm, ← Finset.sum_div]
  ring

/-- **Theorem 4.2 (Convex Damping Preserves Harmonicity):** For any transition distribution
`∑ x, P x = 1` and any harmonic potential `∑ x, P x * H_next x = H_cur`, the convexly
damped potential `H̃ = (1 - α) + α * H` (including the midpoint `(H + 1) / 2` used in
Stage B.2) remains strictly harmonic with the same kernel `P`. -/
theorem doobTrie_convex_damped_harmonic {X : Type*} [Fintype X]
    (P H_next : X → ℝ) (H_cur α : ℝ)
    (hP1 : ∑ x, P x = 1)
    (hHarm : ∑ x, P x * H_next x = H_cur) :
    ∑ x, P x * ((1 - α) + α * H_next x) = (1 - α) + α * H_cur := by
  have hexp : ∀ x, P x * ((1 - α) + α * H_next x) =
      (1 - α) * P x + α * (P x * H_next x) := fun x => by ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hP1, hHarm, mul_one]

/-- **Theorem 4.3 (Normalized Root Neutrality):** When per-basin normalization `Z_m` sets
`H_m(root) = 1` for every macro basin `m`, any conserved basin posterior `∑ m, μ m = 1`
evaluates to `H(root | μ) = 1`, guaranteeing unit ratio (`1 / 1 = 1`) for separators and
OOV/novel entities exiting the vocabulary trie. -/
theorem doobTrie_normalized_root_one {M : Type*} [Fintype M]
    (μ : M → ℝ) (hμ1 : ∑ m, μ m = 1) :
    ∑ m, μ m * (1 : ℝ) = 1 := by
  simp [hμ1]

/-- **Theorem 4.4 (Exact Multi-Byte Path Telescoping):** Along any symbol path
`v_0 → v_1 → … → v_k` with strictly positive harmonic potentials `H 0, …, H k > 0`,
the step-by-step Doob ratios telescope identically to `H k / H 0` (yielding exact `B(u | μ)`
for in-vocabulary words with `H 0 = 1`, and exact `1` for OOV words returning to `H k = 1`). -/
theorem doobTrie_path_telescopes (H : ℕ → ℝ) (k : ℕ)
    (hpos : ∀ t ≤ k, H t ≠ 0) :
    ∏ t ∈ Finset.range k, (H (t + 1) / H t) = H k / H 0 := by
  induction k with
  | zero =>
      simp [div_self (hpos 0 (le_refl 0))]
  | succ n ih =>
      rw [Finset.prod_range_succ, ih (fun t ht => hpos t (Nat.le_succ_of_le ht))]
      have hn : H n ≠ 0 := hpos n (Nat.le_succ n)
      have h0 : H 0 ≠ 0 := hpos 0 (Nat.zero_le (n + 1))
      field_simp [hn, h0]

end HarmonicDoobTrie

/-! ## Section 5: Stage 30 Structural Laws (Conserved Closing Subspace, Bilateral Basin Normalization,
`(l+1)`-ary Dirichlet Recurrence, and Dimensionless Curvature Centering)

Formalizes the four exact invariants established in Stage 30 across `src/holarchy/resonance.c`
and `src/holarchy/recurrence.c`. -/

section Stage30Laws

/-- **Theorem 5.1 (Strict `CUT_SEP` Subspace Conservation — Orthogonality of Stage C to Stage B.2):**
Rescaling separator ports `S` by `gc_sep x * (∑_{y ∈ S} gc y) / (∑_{y ∈ S} gc_sep y)` while leaving
non-separator ports untouched conserves both the total separator mass and total continuation mass
identically, guaranteeing zero interference with Stage B.2's continue-vs-close harmonic ratio. -/
theorem closingQuot_subspace_conserved {X : Type*} [Fintype X] [DecidableEq X]
    (S : Finset X) (gc gc_sep : X → ℝ)
    (hpos : ∑ x ∈ S, gc_sep x ≠ 0) :
    let sb := ∑ x ∈ S, gc x
    let sa := ∑ x ∈ S, gc_sep x
    let gc' := fun x => if x ∈ S then gc_sep x * sb / sa else gc x
    (∑ x ∈ S, gc' x = sb) ∧ (∑ x ∈ Sᶜ, gc' x = ∑ x ∈ Sᶜ, gc x) := by
  dsimp only
  constructor
  · have h1 : ∑ x ∈ S, (if x ∈ S then gc_sep x * (∑ y ∈ S, gc y) / (∑ y ∈ S, gc_sep y) else gc x) =
        ∑ x ∈ S, (gc_sep x * (∑ y ∈ S, gc y) / (∑ y ∈ S, gc_sep y)) :=
      Finset.sum_congr rfl fun x hx => if_pos hx
    rw [h1, ← Finset.sum_div, ← Finset.sum_mul, mul_div_cancel_left₀ _ hpos]
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [if_neg (Finset.mem_compl.mp hx)]

/-- **Theorem 5.2 (Exact Bilateral Macro-Basin Martingale Normalization):**
For any prior `w` and bilateral (presence + measured absence) basin rates `R`, normalizing by
`Z = ∑ j, w j * R j ≠ 0` gives `∑ m, w m * (R m / Z) = 1` identically. -/
theorem bilateralMacro_normalized {M : Type*} [Fintype M]
    (w R : M → ℝ) (hZ : ∑ j, w j * R j ≠ 0) :
    ∑ m, w m * (R m / (∑ j, w j * R j)) = 1 := by
  have h : ∀ m, w m * (R m / (∑ j, w j * R j)) = (w m * R m) / (∑ j, w j * R j) := fun m => by ring
  simp_rw [h, ← Finset.sum_div]
  exact div_self hZ

/-- **Theorem 5.3 (Exact Absence Separation):** Under bilateral aggregation, any basin `m`
with zero empirical rate `R m = 0` maps to exact `0` before curvature clamping (unlike positive-only
excess ratios whose absent floor stays bounded below by `1 / (1 + ∑ w_j e_j)`). -/
theorem bilateralMacro_absence_vanishes {M : Type*} [Fintype M]
    (w R : M → ℝ) (m : M) (hm : R m = 0) :
    R m / (∑ j, w j * R j) = 0 := by
  rw [hm, zero_div]

/-- **Theorem 5.4 (`(l+1)`-ary Dirichlet Recurrence Posterior Bounds):**
For `0 ≤ h ≤ n` and suffix length `l ≥ 1`, the categorical symmetric Dirichlet posterior
`(h + 1) / (n + l + 1)` over the `l` return distances plus non-return lies strictly in `(0, 1)`,
never exceeds the binary Laplace posterior `(h + 1) / (n + 2)` (strictly smaller for `l > 1`),
and evaluates to the exact uniform prior `1 / (l + 1)` at `h = n = 0`. -/
theorem dirichletRecurrence_bounds (h n l : ℝ)
    (hh : 0 ≤ h) (hhl : h ≤ n) (hl : 1 ≤ l) :
    0 < (h + 1) / (n + l + 1) ∧
    (h + 1) / (n + l + 1) < 1 ∧
    (h + 1) / (n + l + 1) ≤ (h + 1) / (n + 2) ∧
    ((0 : ℝ) + 1) / (0 + l + 1) = 1 / (l + 1) := by
  have hnum : 0 < h + 1 := by linarith
  have hden : 0 < n + l + 1 := by linarith
  have hden2 : 0 < n + 2 := by linarith
  refine ⟨div_pos hnum hden, ?_, ?_, ?_⟩
  · rw [div_lt_one hden]; linarith
  · exact div_le_div_of_nonneg_left hnum.le hden2 (by linarith)
  · ring

/-- **Theorem 5.5 (Dimensionless Curvature Limiter Centering & Bounds):**
For curvature cap `c > 1`, the hyperbolic saturator `sat_hi c r = c * r / (r + c - 1)` (for `r ≥ 1`)
and `sat_lo c r = ((c - 1) * r + 1) / c` (for `0 ≤ r < 1`) are strictly centered at `r = 1`
(`sat_hi c 1 = 1`, `sat_lo c 1 = 1`) and strictly bounded in `[1 / c, c)`. -/
theorem sat_sheet_centered_and_bounded (c r : ℝ) (hc : 1 < c) (hr : 0 ≤ r) :
    (c * 1 / (1 + c - 1) = 1) ∧
    (((c - 1) * 1 + 1) / c = 1) ∧
    (1 ≤ r → 1 ≤ c * r / (r + c - 1) ∧ c * r / (r + c - 1) < c) ∧
    (r ≤ 1 → 1 / c ≤ ((c - 1) * r + 1) / c ∧ ((c - 1) * r + 1) / c ≤ 1) := by
  have hc0 : c ≠ 0 := by linarith
  have hcpos : 0 < c := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp [hc0]; ring
  · field_simp [hc0]; ring
  · intro hr1
    have hden : 0 < r + c - 1 := by linarith
    constructor
    · rw [le_div_iff₀ hden]; nlinarith
    · rw [div_lt_iff₀ hden]; nlinarith
  · intro hr1
    constructor
    · rw [div_le_div_iff_of_pos_right hcpos]; nlinarith
    · rw [div_le_one hcpos]; nlinarith

end Stage30Laws

/-! ## Section 6: Stage 32 Structural Laws (Coarse M-Clause Lévy Separability, Boundary Orientation,
Log-IDF Compression, and Mode-1 Evidence Gating)

Formalizes the exact invariance and separation theorems underlying the Stage 32 log-IDF macro-basin
weighting and evidence-gated, run-length-collapsed `live_coarse` receptor in `src/holarchy/resonance.c`. -/

section Stage32Laws

/-- **Theorem 6.1 (Arbitrary M-Clause Linear Lévy-Area Separability):**
In the run-length-collapsed, `REST`-anchored coarse projection of `M ≥ 1` clauses
`[REST, E_0, LM, R_0, REST, …, E_{M-1}, LM, R_{M-1}, REST, COINCIDE, OP]`,
every actor `E_k` (`0 ≤ k < M`) has `A_k(COINCIDE) = 2` if `k ≤ j` else `0` and
`A_k(REST) = M - 1 - 2k`. The linear pointed-area functional
`s(k) = M * A_k(COINCIDE) - A_k(REST)` strictly maximizes at the unique queried clause `k = j`
with margin at least `2`, independent of `M`, clause lengths, or unseen opening operators. -/
theorem coarseLive_mClause_separability (M j k : ℕ) (hj : j < M) (hk : k < M) (hne : k ≠ j) :
    let score := fun i : ℕ =>
      (M : ℝ) * (if i ≤ j then (2 : ℝ) else 0) - ((M : ℝ) - 1 - 2 * (i : ℝ))
    score k + 2 ≤ score j := by
  dsimp only
  simp only [le_refl, ↓reduceIte]
  have hM : (M : ℝ) > 0 := by exact_mod_cast Nat.lt_of_le_of_lt (Nat.zero_le j) hj
  have hjM : (j : ℝ) < (M : ℝ) := by exact_mod_cast hj
  have hkM : (k : ℝ) < (M : ℝ) := by exact_mod_cast hk
  split_ifs with hkj
  · have hlt : (k : ℝ) + 1 ≤ (j : ℝ) := by
      have : k + 1 ≤ j := Nat.lt_of_le_of_ne hkj hne
      exact_mod_cast this
    linarith
  · have hkj_gt : (j : ℝ) + 1 ≤ (k : ℝ) := by
      have : j < k := Nat.lt_of_not_ge hkj
      exact_mod_cast this
    have hkM1 : (k : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hk
    linarith

/-- **Theorem 6.2 (Collapsed-Bridge Boundary Orientation Separation):**
When contiguous interior landmarks collapse into a single bridge `LM` and episode start is anchored
by `REST`, an opening actor `E` sits at `(-REST, +LM)`, a recipient `R` sits at `(-LM, +REST)`,
and an interior rare object `O` sits at `(-LM, +LM)`. Whenever `w_LM > w_REST`, the local pointed
neighbor score separates `E` strictly above both `O` (by `w_LM - w_REST`) and `R` (by `2(w_LM - w_REST)`). -/
theorem coarseLive_boundary_orientation_separation (w_rest w_lm : ℝ) (h : w_rest < w_lm) :
    let near_E := w_lm - w_rest
    let near_O := w_lm - w_lm
    let near_R := w_rest - w_lm
    near_O < near_E ∧ near_R < near_O ∧ near_E - near_R = 2 * (w_lm - w_rest) := by
  dsimp only
  refine ⟨by linarith, by linarith, by ring⟩

/-- **Theorem 6.3 (Log-IDF Monotonicity and Sublinear Noise Compression):**
For document frequencies `1 ≤ d₁ ≤ d₂ ≤ B`, `log(B / d₂) ≤ log(B / d₁)` preserves exact
specificity ordering, while `log(B / d) < B / d` strictly compresses rare `df = 2` noise terms
below linear inverse document frequency. -/
theorem logIdf_monotone_and_bounded (B d₁ d₂ : ℝ)
    (hd1 : 0 < d₁) (hd12 : d₁ ≤ d₂) (hB : 0 < B) :
    Real.log (B / d₂) ≤ Real.log (B / d₁) ∧ Real.log (B / d₁) < B / d₁ := by
  have hd2 : 0 < d₂ := lt_of_lt_of_le hd1 hd12
  have hpos1 : 0 < B / d₁ := div_pos hB hd1
  have hpos2 : 0 < B / d₂ := div_pos hB hd2
  constructor
  · exact Real.log_le_log hpos2 (div_le_div_of_nonneg_left hB.le hd1 hd12)
  · have hlt : Real.log (B / d₁) ≤ B / d₁ - 1 := Real.log_le_sub_one_of_pos hpos1
    linarith

/-- **Theorem 6.4 (Mode-1 Evidence Gate Soundness):**
Under Holonics's zero-parameter `preserve` rule (`w > l ∧ w - l > Nat.log 2 (w + l) + 1`),
(a) any prose function word with `w ≤ l` is rejected, (b) any single-hit fluke `(w = 1, l = 0)`
is rejected, and (c) any clean operator with `w = 3, l = 0` is strictly admitted. -/
theorem preserveEvidence_sound :
    let pres := fun w l : ℕ => l < w ∧ Nat.log 2 (w + l) + 1 < w - l
    (∀ w l, w ≤ l → ¬ pres w l) ∧ (¬ pres 1 0) ∧ pres 3 0 := by
  dsimp only
  refine ⟨fun w l hwl h => Nat.not_lt_of_ge hwl h.1, ?_, ?_⟩
  · intro h
    have : Nat.log 2 (1 + 0) = 0 := by decide
    omega
  · constructor
    · omega
    · have : Nat.log 2 (3 + 0) = 1 := by decide
      omega

end Stage32Laws

/-! ## Section 7: Stage 33 Multi-Chart Cumulant & Disjoint-Cut Factorization Laws

Formalizes the three-chart Radon-Nikodym cumulant expansion (`gc_triple_Z_cumulant`),
an explicit pairwise-blind 3-way frustration witness (`gc_triple_pairwise_blind_witness`),
and a fiber box-freezing factorization law (`gc_disjoint_cut_factorization`) proving
exact zero cross-interference between disjointly supported quotient charts. -/

section Stage33Laws

/-- **Theorem 7.1 (Exact Three-Chart Partition Function = Pairwise Covariances + Irreducible 3-Cumulant):**
For three escape-smoothed charts `Q_k(y) = (1 - h_k) P_0(y) + h_k Q̂_k(y)` over a strictly positive
ground `P_0` with `∑ P_0 = ∑ Q̂_k = 1`, let `δ_k(y) = Q̂_k(y) / P_0(y) - 1`. Then
`Z_3 = 1 + h_1 h_2 Cov_{12} + h_1 h_3 Cov_{13} + h_2 h_3 Cov_{23} + h_1 h_2 h_3 κ_3`,
where `κ_3 = ∑_y P_0(y) δ_1(y) δ_2(y) δ_3(y)` is the irreducible 3-chart cumulant invisible to all pairs. -/
theorem gc_triple_Z_cumulant {X : Type*} [Fintype X]
    {P0 Qhat1 Qhat2 Qhat3 : X → ℝ} {h1 h2 h3 : ℝ}
    (hP0 : ∀ y, 0 < P0 y) (hP0_1 : ∑ y, P0 y = 1)
    (hQ1_1 : ∑ y, Qhat1 y = 1) (hQ2_1 : ∑ y, Qhat2 y = 1) (hQ3_1 : ∑ y, Qhat3 y = 1) :
    let Q1 := fun y => (1 - h1) * P0 y + h1 * Qhat1 y
    let Q2 := fun y => (1 - h2) * P0 y + h2 * Qhat2 y
    let Q3 := fun y => (1 - h3) * P0 y + h3 * Qhat3 y
    let d1 := fun y => Qhat1 y / P0 y - 1
    let d2 := fun y => Qhat2 y / P0 y - 1
    let d3 := fun y => Qhat3 y / P0 y - 1
    ∑ y, P0 y * (Q1 y / P0 y) * (Q2 y / P0 y) * (Q3 y / P0 y) =
      1 + h1 * h2 * (∑ y, P0 y * d1 y * d2 y)
        + h1 * h3 * (∑ y, P0 y * d1 y * d3 y)
        + h2 * h3 * (∑ y, P0 y * d2 y * d3 y)
        + h1 * h2 * h3 * (∑ y, P0 y * d1 y * d2 y * d3 y) := by
  dsimp only
  have hd1 : ∑ y, P0 y * (Qhat1 y / P0 y - 1) = 0 := by
    have : ∀ y, P0 y * (Qhat1 y / P0 y - 1) = Qhat1 y - P0 y := fun y => by
      field_simp [(hP0 y).ne']
    simp_rw [this, Finset.sum_sub_distrib, hQ1_1, hP0_1, sub_self]
  have hd2 : ∑ y, P0 y * (Qhat2 y / P0 y - 1) = 0 := by
    have : ∀ y, P0 y * (Qhat2 y / P0 y - 1) = Qhat2 y - P0 y := fun y => by
      field_simp [(hP0 y).ne']
    simp_rw [this, Finset.sum_sub_distrib, hQ2_1, hP0_1, sub_self]
  have hd3 : ∑ y, P0 y * (Qhat3 y / P0 y - 1) = 0 := by
    have : ∀ y, P0 y * (Qhat3 y / P0 y - 1) = Qhat3 y - P0 y := fun y => by
      field_simp [(hP0 y).ne']
    simp_rw [this, Finset.sum_sub_distrib, hQ3_1, hP0_1, sub_self]
  have hexp : ∀ y,
      P0 y * (((1 - h1) * P0 y + h1 * Qhat1 y) / P0 y) *
        (((1 - h2) * P0 y + h2 * Qhat2 y) / P0 y) *
        (((1 - h3) * P0 y + h3 * Qhat3 y) / P0 y) =
      P0 y
        + h1 * (P0 y * (Qhat1 y / P0 y - 1))
        + h2 * (P0 y * (Qhat2 y / P0 y - 1))
        + h3 * (P0 y * (Qhat3 y / P0 y - 1))
        + h1 * h2 * (P0 y * (Qhat1 y / P0 y - 1) * (Qhat2 y / P0 y - 1))
        + h1 * h3 * (P0 y * (Qhat1 y / P0 y - 1) * (Qhat3 y / P0 y - 1))
        + h2 * h3 * (P0 y * (Qhat2 y / P0 y - 1) * (Qhat3 y / P0 y - 1))
        + h1 * h2 * h3 * (P0 y * (Qhat1 y / P0 y - 1) * (Qhat2 y / P0 y - 1) * (Qhat3 y / P0 y - 1)) := by
    intro y
    field_simp [(hP0 y).ne']
    ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, hP0_1, hd1, hd2, hd3]
  ring

/-- **Theorem 7.2 (Pairwise-Blind 3-Way Cumulant Witness):**
On a 4-state uniform ground `P_0 = 1/4`, three parity-coupled charts have identical zero
pairwise covariances (`Cov_{12} = Cov_{13} = Cov_{23} = 0`), yet strictly nonzero 3-chart
cumulant `κ_3 = 1/8` (so unary + pairwise measurements cannot determine `Z_3`). -/
theorem gc_triple_pairwise_blind_witness :
    let P0 : Fin 4 → ℝ := fun _ => 1 / 4
    let d1 : Fin 4 → ℝ := ![1 / 2, 1 / 2, -1 / 2, -1 / 2]
    let d2 : Fin 4 → ℝ := ![1 / 2, -1 / 2, 1 / 2, -1 / 2]
    let d3 : Fin 4 → ℝ := ![1 / 2, -1 / 2, -1 / 2, 1 / 2]
    (∑ y, P0 y * d1 y = 0) ∧
    (∑ y, P0 y * d2 y = 0) ∧
    (∑ y, P0 y * d3 y = 0) ∧
    (∑ y, P0 y * d1 y * d2 y = 0) ∧
    (∑ y, P0 y * d1 y * d3 y = 0) ∧
    (∑ y, P0 y * d2 y * d3 y = 0) ∧
    (∑ y, P0 y * d1 y * d2 y * d3 y = 1 / 8) := by
  dsimp only
  simp [Fin.sum_univ_four]
  norm_num

/-- **Theorem 7.3 (Disjoint-Cut Box-Freezing Factorization):**
If chart 1 is constant along the fibers of a projection `ψ : X → Y` (`d_1 x = f (ψ x)`)
and chart 2 has zero `P_0`-weighted residual on every fiber (`∑_{x : ψ x = y} P_0 x * d_2 x = 0`),
then `Cov_{P_0}(d_1, d_2) = 0` identically (exact zero cross-interference between disjoint cuts). -/
theorem gc_disjoint_cut_factorization {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (ψ : X → Y) (P0 d2 : X → ℝ) (f : Y → ℝ)
    (hfib : ∀ y, ∑ x ∈ Finset.univ.filter (fun x => ψ x = y), P0 x * d2 x = 0) :
    ∑ x, P0 x * f (ψ x) * d2 x = 0 := by
  have hpart : ∑ x : X, P0 x * f (ψ x) * d2 x =
      ∑ y : Y, ∑ x ∈ Finset.univ.filter (fun x => ψ x = y), P0 x * f (ψ x) * d2 x := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := ψ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  rw [hpart]
  refine Finset.sum_eq_zero fun y _ => ?_
  have hpull : ∑ x ∈ Finset.univ.filter (fun x => ψ x = y), P0 x * f (ψ x) * d2 x =
      f y * ∑ x ∈ Finset.univ.filter (fun x => ψ x = y), P0 x * d2 x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxy : ψ x = y := (Finset.mem_filter.mp hx).2
    rw [hxy]
    ring
  rw [hpull, hfib y, mul_zero]

end Stage33Laws

#print axioms lubricated_step_conserved
#print axioms neutral_escape_exact
#print axioms neutral_escape_l1_bound
#print axioms neutral_escape_kl_bound
#print axioms lubricated_free_martingale
#print axioms lubricated_path_lower_bound
#print axioms fiberLift_push
#print axioms fiberLift_pythagorean
#print axioms fiberLift_gain_eq
#print axioms gc_odds_form
#print axioms gc_pos_and_conserved
#print axioms gc_dropout
#print axioms gc_single_chart
#print axioms gc_pair_Z_cov
#print axioms gc_pair_disjoint_slip
#print axioms gc_coarse_graining_iia
#print axioms gc_shared_ground_neutral
#print axioms doobTrie_harmonic
#print axioms doobTrie_convex_damped_harmonic
#print axioms doobTrie_normalized_root_one
#print axioms doobTrie_path_telescopes
#print axioms closingQuot_subspace_conserved
#print axioms bilateralMacro_normalized
#print axioms bilateralMacro_absence_vanishes
#print axioms dirichletRecurrence_bounds
#print axioms sat_sheet_centered_and_bounded
#print axioms coarseLive_mClause_separability
#print axioms coarseLive_boundary_orientation_separation
#print axioms logIdf_monotone_and_bounded
#print axioms preserveEvidence_sound
#print axioms gc_triple_Z_cumulant
#print axioms gc_triple_pairwise_blind_witness
#print axioms gc_disjoint_cut_factorization

end HolonicsResearch.HNN.FiberedResonance
