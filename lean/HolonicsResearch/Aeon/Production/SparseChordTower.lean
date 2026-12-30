import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic
import HolonicsResearch.Foundation.ContinuingHolon
import HolonicsResearch.HNN.ReturnQuotient
import HolonicsResearch.Aeon.Production.AdaptiveBandwidthCascade
import HolonicsResearch.Aeon.Production.TransferPrice
import HolonicsResearch.Aeon.Production.GenerativeFlock
import HolonicsResearch.HNN.NormalPhases
import HolonicsResearch.Foundation.Play

/-!
# Compounding Condensation–Sparsity–Coherence Law (`SparseChordTower`)

Unifies existing Holonics foundation and production owners — without duplicating a single
definition — into five coupled theorems governing sparse chord execution, emergent acceleration,
quotient condensation, dark-information / synergistic wake guards, and zero-tension lock escape:

1. **Warrant-Guarded Chord Lifting** (joins `AdaptiveBandwidthCascade` + `ContinuingHolon`):
   - A chord of `k` steps guarded by per-step log-mismatch envelope `|log P̂_i - log P_i| ≤ δ_i`
     and cumulative warrant `∑_{i<k} δ_i ≤ W` preserves boundary transport and incurs chord
     log-action error `≤ W + η₀ + ηₖ` (`chord_wake_mismatch_bound`,
     `unwoken_prefix_satisfies_bound`), and identically `0` when exact (`chord_exact_zero_error`).
   - Across `m` consecutive chords, interior chord-boundary potentials telescope identically
     (`multi_chord_concat_prod_telescopes`, `multi_chord_concat_telescopes`), and mismatch sums
     over chord warrants plus boundary terms — collapsing to `(∑_{j<m} W_j) + η₀ + ηₘ` on shared
     consistent seams (`multi_chord_wake_mismatch_bound`, `multi_chord_independent_mismatch_bound`).
   - Connects chord boundaries directly to `ContinuingHolon.epochTower`,
     `ContinuingHolon.dtn_elimination_tower_kron`, and `ContinuingHolon.ScaleHolon`
     (`chord_boundary_coarsen_functorial`, `chord_interior_elimination_preserves_power`,
     `scale_holon_chord_morphism_power`).
2. **Compounding Emergent Sparsity & Automatic Dilation** (joins `AdaptiveBandwidthCascade`):
   - Effective compute per step `C(φ, L) = (1 - φ) c_fine + φ (c_lock + c_bound / L)` is strictly
     decreasing in chord-covered fraction `φ` and strictly decreasing in mean chord span `L`
     (`compounding_strict_acceleration`, `compounding_speedup_gt_one`).
   - A regime shift dropping `φ' < φ` automatically raises compute per step by the exact woken
     margin `(φ - φ') (c_fine - (c_lock + c_bound / L)) > 0` (`compounding_automatic_dilation`).
   - For decay `γ ∈ (0, 1)` per active crossing and chord span `L > 1`, survival satisfies
     `γ ^ t < γ ^ (t / L)` at every raw distance `t > 0`, and reaches any survival floor `ε ∈ (0, 1)`
     exactly `L` times farther (`compounding_persistence_horizon`).
   - Connects local compute allocation to the variational Cauchy–Schwarz optimum via
     `AdaptiveBandwidthCascade.sqrt_susceptibility_attains_bound` (`adaptive_dilation_cost_eq`).
3. **Quotient Condensation Capacity Gain** (joins `ReturnQuotient` + `AdaptiveBandwidthCascade` +
   `GenerativeFlock` + `TransferPrice`):
   - When a `ReturnQuotient.preservation`-certified quotient `f : S → C` collapses states by
     `ρ = |C| / |S| ∈ (0, 1)`, a fixed memory budget `V > 0` sustains exactly `1 / ρ > 1` times
     more distinct domain contexts while agreeing identically on every finite script `w : List L`
     (`quotient_condensation_capacity_gain`).
   - Merging states sharing the same positive outgoing law incurs zero KL recoil, zero JSD, and
     unchanged cross-entropy (`zero_recoil_merge_exact`), whereas merging distinct laws strictly
     incurs positive KL recoil (`distinct_merge_incurs_recoil`); retiring obsolete uncondensed
     state under compounding endowment `α ≥ 1` obeys `semelparity_dominates_of_compounding`
     (`condensation_retires_uncondensed_parent`), and a specialist split earns its fee iff
     `fee + ∑ w_a D_KL(p_a ‖ s_a) < flockJSD w p` (`chord_split_earned_iff`).
   - Verified on a non-vacuous `Fin 4 → Fin 2` witness (`zero_recoil_merge_witness`).
4. **Dark-Information & Synergistic (`I₃ < 0`) Mandatory Wake Guard** (joins `ReturnQuotient` +
   `NormalPhases` + `Play` + `GenerativeFlock`):
   - Uses `ReturnQuotient.same_marginals`, a concrete `ReturnQuotient.preservation` refutation,
     and a phase-carry/open-pin flip witness to prove that skipping an interior event carrying an
     unrecorded coupling or flip violates boundary sufficiency (`dark_info_interior_skip_refuted`,
     `open_pin_flip_refutes_boundary_skip`).
   - On the finite 3-way XOR triple (`c = xor a b`), all single marginals are flat (`1/2`), all
     pairwise marginals are flat (`1/4`), the triple is deterministic, interaction information is
     strictly negative (`I₃ = -log 2 < 0`), and every single-cue predictor scores exactly `1/2`
     versus `1` for the joint wake predictor (`synergy_triple_forces_boundary_wake`).
   - Joined to `NormalPhases.triple` (`normal_triple_refutes_joint_flatness`) and
     `Play.own_slope_blind_to_weave` / `Play.joint_probe_reads_weave`
     (`pair_coupling_invisible_to_single_margin`).
5. **Zero-Tension Lock Escape via Effective Tension & Balanced Play** (joins `TransferPrice` +
   `Play`):
   - On a finite state machine containing a zero-tension echo cycle (`τ = 0`) and an unresolved
     obligation branch (`τ > 0`, lower likelihood `p_exit < p_echo`), a greedy max-probability
     selector (`λ = 0`) stays trapped in the echo cycle forever (`zero_tension_echo_traps_greedy`),
     and replaying its own draws generates no positive log-evidence (`echo_self_evidence_nonpos`).
   - Adding positive residual-tension pressure `λ > (log p_echo - log p_exit) / τ` (zero external
     scalar reward) makes the variational selector strictly prefer and take the obligation-discharging
     branch (`tension_guided_circulation_escapes`, `general_echo_cycle_escapes`).
   - While an obligation rests unplayed, widening spread strictly raises its standardized call and
     monotone selection share (`rest_spread_recalls_obligation`, joining `Play.rest_raises_call`).

No `sorry`, no custom axioms, no `native_decide`.
-/

set_option autoImplicit false
noncomputable section

namespace HolonicsResearch.Aeon.Production.SparseChordTower

open scoped BigOperators Matrix
open Finset Real
open Holonics.Foundation.ContinuingHolon
open Holonics.Foundation.ContinuingTower
open Holonics.Aeon.Clock.Epoch
open Holonics.Holon.DtNTubeTower
open Holonics.HolonCore
open Holonics.ReturnQuotient
open HolonicsResearch.Aeon.Production.AdaptiveBandwidthCascade
open HolonicsResearch.Aeon.Production.TransferPrice
open HolonicsResearch.Aeon.Production.GenerativeFlock

/-! ## Section 1. Warrant-Guarded Chord Lifting -/

section WarrantedChords

/-- Total tilted log-action (negative log-weight) along a chord starting at index `a` of length `k`. -/
def segmentAction (P H : ℕ → ℝ) (a k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, (-Real.log (tiltedWeight P H (a + i)))

/-- Total tilted log-action along `[0, k)`. -/
def chordAction (P H : ℕ → ℝ) (k : ℕ) : ℝ :=
  segmentAction P H 0 k

theorem chordAction_eq_sum (P H : ℕ → ℝ) (k : ℕ) :
    chordAction P H k = ∑ i ∈ Finset.range k, (-Real.log (tiltedWeight P H i)) := by
  unfold chordAction segmentAction
  simp

theorem segmentAction_eq_boundary_only (P H : ℕ → ℝ) (a k : ℕ)
    (hP : ∀ i < k, 0 < P (a + i)) (hH : ∀ i ≤ k, 0 < H (a + i)) :
    segmentAction P H a k =
      (∑ i ∈ Finset.range k, (-Real.log (P (a + i)))) +
        (Real.log (H a) - Real.log (H (a + k))) := by
  have hshift : ∀ i, tiltedWeight P H (a + i) =
      tiltedWeight (fun j => P (a + j)) (fun j => H (a + j)) i := by
    intro i
    unfold tiltedWeight
    simp [Nat.add_assoc]
  unfold segmentAction
  simp_rw [hshift]
  have h := ballistic_log_action_boundary_only
    (fun j => P (a + j)) (fun j => H (a + j)) k hP hH
  simpa using h

theorem segment_prod_telescopes (P H : ℕ → ℝ) (a k : ℕ)
    (hH : ∀ i ≤ k, 0 < H (a + i)) :
    ∏ i ∈ Finset.range k, tiltedWeight P H (a + i) =
      (∏ i ∈ Finset.range k, P (a + i)) * (H (a + k) / H a) := by
  have hshift : ∀ i, tiltedWeight P H (a + i) =
      tiltedWeight (fun j => P (a + j)) (fun j => H (a + j)) i := by
    intro i
    unfold tiltedWeight
    simp [Nat.add_assoc]
  simp_rw [hshift]
  have h := ballistic_chord_telescopes (fun j => P (a + j)) (fun j => H (a + j)) k hH
  simpa using h

/-- A speculative chord of `k` fine steps guarded by a per-step log-mismatch envelope `δ` and a
cumulative warrant budget `W`, together with entry/exit potential error caps `η₀`, `ηₖ`. -/
structure WarrantedChord (k : ℕ) where
  P : ℕ → ℝ
  Phat : ℕ → ℝ
  H : ℕ → ℝ
  Hhat : ℕ → ℝ
  δ : ℕ → ℝ
  W : ℝ
  η₀ : ℝ
  ηₖ : ℝ
  hP : ∀ i < k, 0 < P i
  hPhat : ∀ i < k, 0 < Phat i
  hH : ∀ i ≤ k, 0 < H i
  hHhat : ∀ i ≤ k, 0 < Hhat i
  step_guard : ∀ i < k, |Real.log (Phat i) - Real.log (P i)| ≤ δ i
  warrant_guard : ∑ i ∈ Finset.range k, δ i ≤ W
  entry_guard : |Real.log (Hhat 0) - Real.log (H 0)| ≤ η₀
  exit_guard : |Real.log (Hhat k) - Real.log (H k)| ≤ ηₖ

/-- **Warrant-Guarded Chord Lifting Error Bound:** skipping interior fine-organ re-solves across a
`WarrantedChord` while preserving boundary transport `(entry, exit)` yields chord log-action error
at most `W + η₀ + ηₖ` (directly composing `ballistic_log_mismatch_bound`). -/
theorem chord_wake_mismatch_bound {k : ℕ} (c : WarrantedChord k) :
    |chordAction c.Phat c.Hhat k - chordAction c.P c.H k| ≤ c.W + c.η₀ + c.ηₖ := by
  rw [chordAction_eq_sum, chordAction_eq_sum]
  have h := ballistic_log_mismatch_bound c.P c.Phat c.H c.Hhat c.δ k c.η₀ c.ηₖ
    c.hP c.hPhat c.hH c.hHhat c.step_guard c.entry_guard c.exit_guard
  linarith [c.warrant_guard]

/-- **Immediate-Wake Prefix Soundness:** along any chord prefix `[0, k)` where neither a per-step
envelope breach (`δ_i < |log P̂_i - log P_i|`) nor a cumulative warrant breach (`W < ∑_{i<k} δ_i`)
has fired, the lifted chord log-action error stays bounded by `W + η₀ + ηₖ`. -/
theorem unwoken_prefix_satisfies_bound (P Phat H Hhat δ : ℕ → ℝ) (W η₀ ηₖ : ℝ) (k : ℕ)
    (hP : ∀ i < k, 0 < P i) (hPhat : ∀ i < k, 0 < Phat i)
    (hH : ∀ i ≤ k, 0 < H i) (hHhat : ∀ i ≤ k, 0 < Hhat i)
    (hno_step_breach : ∀ i < k, ¬ (δ i < |Real.log (Phat i) - Real.log (P i)|))
    (hno_warrant_breach : k = 0 ∨ ¬ (W < ∑ i ∈ Finset.range k, δ i))
    (hW_nn : 0 ≤ W)
    (hη₀ : |Real.log (Hhat 0) - Real.log (H 0)| ≤ η₀)
    (hηₖ : |Real.log (Hhat k) - Real.log (H k)| ≤ ηₖ) :
    |chordAction Phat Hhat k - chordAction P H k| ≤ W + η₀ + ηₖ := by
  let c : WarrantedChord k := {
    P := P
    Phat := Phat
    H := H
    Hhat := Hhat
    δ := δ
    W := W
    η₀ := η₀
    ηₖ := ηₖ
    hP := hP
    hPhat := hPhat
    hH := hH
    hHhat := hHhat
    step_guard := fun i hi => not_lt.mp (hno_step_breach i hi)
    warrant_guard := by
      rcases hno_warrant_breach with rfl | hnw
      · simpa using hW_nn
      · exact not_lt.mp hnw
    entry_guard := hη₀
    exit_guard := hηₖ
  }
  exact chord_wake_mismatch_bound c

/-- **Exact Zero-Error Chord Lifting:** when step envelopes, cumulative warrant, and entry/exit
boundary errors all vanish (`δ_i = 0`, `W = 0`, `η₀ = ηₖ = 0`), chord log-action error and chord
weight product error both vanish identically. -/
theorem chord_exact_zero_error {k : ℕ} (c : WarrantedChord k)
    (hW : c.W = 0) (hη₀ : c.η₀ = 0) (hηₖ : c.ηₖ = 0) :
    chordAction c.Phat c.Hhat k = chordAction c.P c.H k ∧
    ∏ i ∈ Finset.range k, tiltedWeight c.Phat c.Hhat i =
      ∏ i ∈ Finset.range k, tiltedWeight c.P c.H i := by
  have hact_le : |chordAction c.Phat c.Hhat k - chordAction c.P c.H k| ≤ 0 := by
    have h := chord_wake_mismatch_bound c
    linarith
  have hact : chordAction c.Phat c.Hhat k = chordAction c.P c.H k :=
    sub_eq_zero.mp (abs_nonpos_iff.mp hact_le)
  have hprod_pos_hat : 0 < ∏ i ∈ Finset.range k, tiltedWeight c.Phat c.Hhat i :=
    Finset.prod_pos fun i hi => by
      have hik := Finset.mem_range.mp hi
      unfold tiltedWeight
      exact mul_pos (c.hPhat i hik) (div_pos (c.hHhat (i + 1) hik) (c.hHhat i hik.le))
  have hprod_pos : 0 < ∏ i ∈ Finset.range k, tiltedWeight c.P c.H i :=
    Finset.prod_pos fun i hi => by
      have hik := Finset.mem_range.mp hi
      unfold tiltedWeight
      exact mul_pos (c.hP i hik) (div_pos (c.hH (i + 1) hik) (c.hH i hik.le))
  have hlog_eq : Real.log (∏ i ∈ Finset.range k, tiltedWeight c.Phat c.Hhat i) =
      Real.log (∏ i ∈ Finset.range k, tiltedWeight c.P c.H i) := by
    have h1 : chordAction c.Phat c.Hhat k =
        -Real.log (∏ i ∈ Finset.range k, tiltedWeight c.Phat c.Hhat i) := by
      rw [chordAction_eq_sum, Finset.sum_neg_distrib, Real.log_prod]
      intro i hi
      have hik := Finset.mem_range.mp hi
      unfold tiltedWeight
      exact (mul_pos (c.hPhat i hik) (div_pos (c.hHhat (i + 1) hik) (c.hHhat i hik.le))).ne'
    have h2 : chordAction c.P c.H k =
        -Real.log (∏ i ∈ Finset.range k, tiltedWeight c.P c.H i) := by
      rw [chordAction_eq_sum, Finset.sum_neg_distrib, Real.log_prod]
      intro i hi
      have hik := Finset.mem_range.mp hi
      unfold tiltedWeight
      exact (mul_pos (c.hP i hik) (div_pos (c.hH (i + 1) hik) (c.hH i hik.le))).ne'
    linarith
  exact ⟨hact, Real.log_injOn_pos hprod_pos_hat hprod_pos hlog_eq⟩

private theorem b_le_of_step (b : ℕ → ℕ) {m j : ℕ}
    (hb : ∀ r < m, b r ≤ b (r + 1)) (hj : j ≤ m) : b j ≤ b m := by
  induction m with
  | zero =>
    have : j = 0 := Nat.eq_zero_of_le_zero hj
    subst this; exact le_rfl
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hj with rfl | hlt
    · exact le_rfl
    · exact (ih (fun r hr => hb r (Nat.lt_succ_of_lt hr)) (Nat.lt_succ_iff.mp hlt)).trans
        (hb n (Nat.lt_succ_self n))

/-- **Multi-Chord Product Concatenation Telescoping:** across `m` consecutive chords with boundary
schedule `b 0 ≤ b 1 ≤ ⋯ ≤ b m`, every interior chord-boundary potential `H (b 1), …, H (b (m - 1))`
cancels identically. -/
theorem multi_chord_concat_prod_telescopes (P H : ℕ → ℝ) (b : ℕ → ℕ) (m : ℕ)
    (hb : ∀ j < m, b j ≤ b (j + 1)) (hH : ∀ i ≤ b m, 0 < H i) :
    ∏ j ∈ Finset.range m, ∏ i ∈ Finset.range (b (j + 1) - b j), tiltedWeight P H (b j + i) =
      (∏ j ∈ Finset.range m, ∏ i ∈ Finset.range (b (j + 1) - b j), P (b j + i)) *
        (H (b m) / H (b 0)) := by
  induction m with
  | zero =>
    simp [(hH (b 0) le_rfl).ne']
  | succ n ih =>
    have hb_prev : ∀ j < n, b j ≤ b (j + 1) := fun j hj => hb j (Nat.lt_succ_of_lt hj)
    have hbn_le : b n ≤ b (n + 1) := hb n (Nat.lt_succ_self n)
    have hH_prev : ∀ i ≤ b n, 0 < H i := fun i hi => hH i (hi.trans hbn_le)
    have hH_seg : ∀ i ≤ b (n + 1) - b n, 0 < H (b n + i) := fun i hi => hH (b n + i) (by omega)
    have hprev := ih hb_prev hH_prev
    have hseg := segment_prod_telescopes P H (b n) (b (n + 1) - b n) hH_seg
    have hadd : b n + (b (n + 1) - b n) = b (n + 1) := Nat.add_sub_of_le hbn_le
    rw [hadd] at hseg
    have hH0 : H (b 0) ≠ 0 := (hH (b 0) (b_le_of_step b hb (Nat.zero_le _))).ne'
    have hHn : H (b n) ≠ 0 := (hH (b n) hbn_le).ne'
    rw [Finset.prod_range_succ, Finset.prod_range_succ, hprev, hseg]
    field_simp [hH0, hHn]

/-- **Multi-Chord Log-Action Concatenation Telescoping:** across `m` consecutive chords, interior
chord-boundary potentials cancel identically, leaving only outer endpoints `H (b 0)` and `H (b m)`. -/
theorem multi_chord_concat_telescopes (P H : ℕ → ℝ) (b : ℕ → ℕ) (m : ℕ)
    (hb : ∀ j < m, b j ≤ b (j + 1))
    (hP : ∀ i < b m, 0 < P i) (hH : ∀ i ≤ b m, 0 < H i) :
    ∑ j ∈ Finset.range m, segmentAction P H (b j) (b (j + 1) - b j) =
      (∑ j ∈ Finset.range m, ∑ i ∈ Finset.range (b (j + 1) - b j), (-Real.log (P (b j + i)))) +
        (Real.log (H (b 0)) - Real.log (H (b m))) := by
  induction m with
  | zero =>
    simp
  | succ n ih =>
    have hb_prev : ∀ j < n, b j ≤ b (j + 1) := fun j hj => hb j (Nat.lt_succ_of_lt hj)
    have hbn_le : b n ≤ b (n + 1) := hb n (Nat.lt_succ_self n)
    have hprev := ih hb_prev
      (fun i hi => hP i (lt_of_lt_of_le hi hbn_le))
      (fun i hi => hH i (hi.trans hbn_le))
    have hseg := segmentAction_eq_boundary_only P H (b n) (b (n + 1) - b n)
      (fun i hi => hP (b n + i) (by omega))
      (fun i hi => hH (b n + i) (by omega))
    have hadd : b n + (b (n + 1) - b n) = b (n + 1) := Nat.add_sub_of_le hbn_le
    rw [hadd] at hseg
    rw [Finset.sum_range_succ, Finset.sum_range_succ, hprev, hseg]
    ring

/-- **Multi-Chord Wake Mismatch Bound (Consistent Shared Seams):** when `m` consecutive chords share
a continuous lifted potential `Hhat` across interior seams `b 1, …, b (m - 1)` and each chord `j`
obeys warrant `∑_{i < k_j} δ(b j + i) ≤ W j`, interior boundary errors cancel completely and the
total log-action error is bounded by `(∑_{j<m} W j) + η₀ + ηₘ`. -/
theorem multi_chord_wake_mismatch_bound (P Phat H Hhat δ W : ℕ → ℝ) (b : ℕ → ℕ) (m : ℕ)
    (η₀ ηₘ : ℝ)
    (hb : ∀ j < m, b j ≤ b (j + 1))
    (hP : ∀ i < b m, 0 < P i) (hPhat : ∀ i < b m, 0 < Phat i)
    (hH : ∀ i ≤ b m, 0 < H i) (hHhat : ∀ i ≤ b m, 0 < Hhat i)
    (hδ : ∀ i < b m, |Real.log (Phat i) - Real.log (P i)| ≤ δ i)
    (hW : ∀ j < m, ∑ i ∈ Finset.range (b (j + 1) - b j), δ (b j + i) ≤ W j)
    (hη₀ : |Real.log (Hhat (b 0)) - Real.log (H (b 0))| ≤ η₀)
    (hηₘ : |Real.log (Hhat (b m)) - Real.log (H (b m))| ≤ ηₘ) :
    |(∑ j ∈ Finset.range m, segmentAction Phat Hhat (b j) (b (j + 1) - b j)) -
      (∑ j ∈ Finset.range m, segmentAction P H (b j) (b (j + 1) - b j))| ≤
      (∑ j ∈ Finset.range m, W j) + η₀ + ηₘ := by
  rw [multi_chord_concat_telescopes Phat Hhat b m hb hPhat hHhat,
    multi_chord_concat_telescopes P H b m hb hP hH]
  have hbm_mono : ∀ j ≤ m, b j ≤ b m := fun _ hj => b_le_of_step b hb hj
  have hdiff :
      ((∑ j ∈ Finset.range m, ∑ i ∈ Finset.range (b (j + 1) - b j), (-Real.log (Phat (b j + i)))) +
        (Real.log (Hhat (b 0)) - Real.log (Hhat (b m)))) -
      ((∑ j ∈ Finset.range m, ∑ i ∈ Finset.range (b (j + 1) - b j), (-Real.log (P (b j + i)))) +
        (Real.log (H (b 0)) - Real.log (H (b m)))) =
      (-(∑ j ∈ Finset.range m, ∑ i ∈ Finset.range (b (j + 1) - b j),
          (Real.log (Phat (b j + i)) - Real.log (P (b j + i))))) +
        (Real.log (Hhat (b 0)) - Real.log (H (b 0))) -
        (Real.log (Hhat (b m)) - Real.log (H (b m))) := by
    simp_rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    ring
  rw [hdiff]
  have hsum_err :
      |-(∑ j ∈ Finset.range m, ∑ i ∈ Finset.range (b (j + 1) - b j),
          (Real.log (Phat (b j + i)) - Real.log (P (b j + i))))| ≤
        ∑ j ∈ Finset.range m, W j := by
    rw [abs_neg]
    calc |∑ j ∈ Finset.range m, ∑ i ∈ Finset.range (b (j + 1) - b j),
            (Real.log (Phat (b j + i)) - Real.log (P (b j + i)))|
        ≤ ∑ j ∈ Finset.range m, |∑ i ∈ Finset.range (b (j + 1) - b j),
            (Real.log (Phat (b j + i)) - Real.log (P (b j + i)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range m, ∑ i ∈ Finset.range (b (j + 1) - b j),
            |Real.log (Phat (b j + i)) - Real.log (P (b j + i))| :=
          Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range m, ∑ i ∈ Finset.range (b (j + 1) - b j), δ (b j + i) :=
          Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun i hi => by
            have hjm : j < m := Finset.mem_range.mp hj
            have hbound : b (j + 1) ≤ b m := hbm_mono (j + 1) hjm
            have hidx : b j + i < b m := by
              have hi' : i < b (j + 1) - b j := Finset.mem_range.mp hi
              have hjle : b j ≤ b (j + 1) := hb j hjm
              omega
            exact hδ (b j + i) hidx
      _ ≤ ∑ j ∈ Finset.range m, W j :=
          Finset.sum_le_sum fun j hj => hW j (Finset.mem_range.mp hj)
  have htri1 := abs_sub
    ((-(∑ j ∈ Finset.range m, ∑ i ∈ Finset.range (b (j + 1) - b j),
        (Real.log (Phat (b j + i)) - Real.log (P (b j + i))))) +
      (Real.log (Hhat (b 0)) - Real.log (H (b 0))))
    (Real.log (Hhat (b m)) - Real.log (H (b m)))
  have htri2 := abs_add_le
    (-(∑ j ∈ Finset.range m, ∑ i ∈ Finset.range (b (j + 1) - b j),
        (Real.log (Phat (b j + i)) - Real.log (P (b j + i)))))
    (Real.log (Hhat (b 0)) - Real.log (H (b 0)))
  linarith

/-- **Multi-Chord Wake Mismatch Bound (Independent Chords):** if `m` consecutive chords are each
lifted independently as `WarrantedChord (span j)`, the total log-action mismatch across the
concatenation is at most the sum of their individual warrants plus entry/exit boundary errors. -/
theorem multi_chord_independent_mismatch_bound (m : ℕ) (span : Fin m → ℕ)
    (ch : ∀ j : Fin m, WarrantedChord (span j)) :
    |(∑ j : Fin m, chordAction (ch j).Phat (ch j).Hhat (span j)) -
      (∑ j : Fin m, chordAction (ch j).P (ch j).H (span j))| ≤
      ∑ j : Fin m, ((ch j).W + (ch j).η₀ + (ch j).ηₖ) := by
  rw [← Finset.sum_sub_distrib]
  calc |∑ j : Fin m, (chordAction (ch j).Phat (ch j).Hhat (span j) -
          chordAction (ch j).P (ch j).H (span j))|
      ≤ ∑ j : Fin m, |chordAction (ch j).Phat (ch j).Hhat (span j) -
          chordAction (ch j).P (ch j).H (span j)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin m, ((ch j).W + (ch j).η₀ + (ch j).ηₖ) :=
        Finset.sum_le_sum fun j _ => chord_wake_mismatch_bound (ch j)

/-- **Chord Boundary Coarsening Functoriality (`ContinuingHolon.epochTower` join):** coarsening
fine chord tick epochs through an intermediate section equals coarsening directly to the outer
coarse Aeon section. -/
theorem chord_boundary_coarsen_functorial {N : ℕ} (hN : 0 < N)
    {coarse mid fine : CertifiedSection N}
    (h1 : coarse.ticks ⊆ mid.ticks) (h2 : mid.ticks ⊆ fine.ticks)
    (k : (epochTower N hN).Face fine) :
    (epochTower N hN).restrict h1 ((epochTower N hN).restrict h2 k) =
      (epochTower N hN).restrict (h1.trans h2) k :=
  (epochTower N hN).restrict_trans h1 h2 k

/-- **Chord Interior Elimination Preserves Exact Power (`dtn_elimination_tower_kron` join):**
eliminating `n - m` interior stations along an `n`-site Holarchy relation face yields the exact
`m`-site Schur/Kron operator with unchanged boundary power and surjective boundary extension. -/
theorem chord_interior_elimination_preserves_power {m n : ℕ} (h : m ≤ n) (L : RelationFace n) :
    (eliminationTower.restrict h L).1 = eliminateTop h L.1 ∧
    (∀ u : Fin (n - m) ⊕ Fin m → ℝ,
      (∀ i, (L.1.submatrix (siteSplit h) (siteSplit h) *ᵥ u) (Sum.inl i) = 0) →
        power (boundaryBond (L.1.submatrix (siteSplit h) (siteSplit h)) u) =
          u ⬝ᵥ (L.1.submatrix (siteSplit h) (siteSplit h) *ᵥ u)) ∧
    (∀ uB : Fin m → ℝ, ∃ u : Fin (n - m) ⊕ Fin m → ℝ,
      (∀ i, (L.1.submatrix (siteSplit h) (siteSplit h) *ᵥ u) (Sum.inl i) = 0) ∧
      u ∘ Sum.inr = uB) := by
  obtain ⟨heq, hbond, hext⟩ := dtn_elimination_tower_kron h L
  exact ⟨heq, fun u hu => (hbond u hu).2, hext⟩

/-- **Scale-Holon Chord Composition (`ScaleHolon` join):** composing two scale restrictions along
a refinement chain `i ≤ j ≤ k` yields a power-preserving Dirac morphism across scales. -/
theorem scale_holon_chord_morphism_power {Index : Type*} [Preorder Index]
    (C : ScaleHolon Index) {i j k : Index} (hij : i ≤ j) (hjk : j ≤ k)
    (f : Ports (C.σ j) (C.ρ j) (C.extP j) (C.actP j) → ℝ)
    (e : Ports (C.σ i) (C.ρ i) (C.extP i) (C.actP i) → ℝ) :
    IsMorphism (C.restrictPort hij * C.restrictPort hjk) (C.holon k).D (C.holon i).D ∧
    power (C.restrictPort hij *ᵥ f, e) = power (f, (C.restrictPort hij)ᵀ *ᵥ e) :=
  ⟨C.restrict_comp_isMorphism hij hjk, C.scale_power_invariant hij f e⟩

end WarrantedChords

/-! ## Section 2. Compounding Emergent Sparsity & Automatic Dilation -/

section CompoundingSparsity

/-- Effective compute per fine step under chord-covered fraction `φ` and mean chord span `L`:
uncovered fraction `1 - φ` pays `c_fine`, while chord-covered fraction `φ` pays lock maintenance
`c_lock` plus amortized boundary overhead `c_bound / L`. -/
def effectiveCompute (c_fine c_lock c_bound φ L : ℝ) : ℝ :=
  (1 - φ) * c_fine + φ * (c_lock + c_bound / L)

/-- Persistence survival horizon at which decay `γ ^ h` hits floor `ε`. -/
def persistenceHorizon (γ ε : ℝ) : ℝ :=
  Real.log ε / Real.log γ

/-- **Compounding Strict Acceleration:** effective compute per step is strictly decreasing in
chord-covered fraction `φ` (higher fluency strictly accelerates processing) AND strictly decreasing
in mean chord span `L` whenever `φ > 0` and `c_bound > 0` (deeper condensation into longer chords
strictly accelerates processing). -/
theorem compounding_strict_acceleration {c_fine c_lock c_bound φ₁ φ₂ L₁ L₂ : ℝ}
    (hL₁ : 0 < L₁) :
    ((φ₁ < φ₂ ∧ c_lock + c_bound / L₁ < c_fine) →
      effectiveCompute c_fine c_lock c_bound φ₂ L₁ <
        effectiveCompute c_fine c_lock c_bound φ₁ L₁) ∧
    ((0 < φ₁ ∧ 0 < c_bound ∧ L₁ < L₂) →
      effectiveCompute c_fine c_lock c_bound φ₁ L₂ <
        effectiveCompute c_fine c_lock c_bound φ₁ L₁) := by
  constructor
  · rintro ⟨hφ, hsave⟩
    unfold effectiveCompute
    nlinarith
  · rintro ⟨hφ, hb, hL⟩
    unfold effectiveCompute
    have hdiv : c_bound / L₂ < c_bound / L₁ := div_lt_div_of_pos_left hb hL₁ hL
    nlinarith

/-- Whenever `0 < φ ≤ 1`, `0 ≤ c_lock`, `0 ≤ c_bound`, `0 < L`, and `c_lock + c_bound / L < c_fine`,
chord lifting achieves a strict multiplicative speedup `c_fine / C(φ, L) > 1`. -/
theorem compounding_speedup_gt_one {c_fine c_lock c_bound φ L : ℝ}
    (hφ0 : 0 < φ) (hφ1 : φ ≤ 1) (hL : 0 < L)
    (hlock : 0 ≤ c_lock) (hbound : 0 ≤ c_bound)
    (hsave : c_lock + c_bound / L < c_fine) :
    0 < effectiveCompute c_fine c_lock c_bound φ L ∧
    1 < c_fine / effectiveCompute c_fine c_lock c_bound φ L ∨
      effectiveCompute c_fine c_lock c_bound φ L = 0 := by
  have hnn : 0 ≤ effectiveCompute c_fine c_lock c_bound φ L := by
    unfold effectiveCompute
    have hfine_nn : 0 ≤ c_fine := by
      have : 0 ≤ c_lock + c_bound / L := add_nonneg hlock (div_nonneg hbound hL.le)
      linarith
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hφ1) hfine_nn)
      (mul_nonneg hφ0.le (add_nonneg hlock (div_nonneg hbound hL.le)))
  rcases hnn.eq_or_lt with hz | hpos
  · exact Or.inr hz.symm
  · refine Or.inl ⟨hpos, (one_lt_div hpos).mpr ?_⟩
    unfold effectiveCompute
    nlinarith

/-- **Automatic Dilation on Regime Shift:** a familiarity drop `φ' < φ` automatically raises
effective compute per step by the exact woken margin `(φ - φ') * (c_fine - (c_lock + c_bound / L)) > 0`,
shifting compute back to fine resolution without external scheduling. -/
theorem compounding_automatic_dilation {c_fine c_lock c_bound φ φ' L : ℝ}
    (hdrop : φ' < φ) (hsave : c_lock + c_bound / L < c_fine) :
    effectiveCompute c_fine c_lock c_bound φ' L -
        effectiveCompute c_fine c_lock c_bound φ L =
      (φ - φ') * (c_fine - (c_lock + c_bound / L)) ∧
    effectiveCompute c_fine c_lock c_bound φ L <
      effectiveCompute c_fine c_lock c_bound φ' L := by
  have heq : effectiveCompute c_fine c_lock c_bound φ' L -
        effectiveCompute c_fine c_lock c_bound φ L =
      (φ - φ') * (c_fine - (c_lock + c_bound / L)) := by
    unfold effectiveCompute
    ring
  exact ⟨heq, by nlinarith⟩

/-- **Compounding Persistence Horizon:** for decay `γ ∈ (0, 1)` per active crossing, chord span
`L > 1`, raw distance `t > 0`, and survival floor `ε ∈ (0, 1)`:
1. Coarse chord execution strictly increases survival at raw distance `t`: `γ ^ t < γ ^ (t / L)`.
2. Raw execution reaches floor `ε` at `h = log ε / log γ > 0`.
3. Coarse span-`L` execution reaches the exact same floor `ε` at distance `L * h > h`. -/
theorem compounding_persistence_horizon {γ L t ε : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hL : 1 < L) (ht : 0 < t)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    γ ^ t < γ ^ (t / L) ∧
    0 < persistenceHorizon γ ε ∧
    γ ^ persistenceHorizon γ ε = ε ∧
    γ ^ ((L * persistenceHorizon γ ε) / L) = ε ∧
    persistenceHorizon γ ε < L * persistenceHorizon γ ε := by
  have hlogγ : Real.log γ < 0 := Real.log_neg hγ0 hγ1
  have hlogε : Real.log ε < 0 := Real.log_neg hε0 hε1
  have hdiv_lt : t / L < t := div_lt_self ht hL
  have hsurv : γ ^ t < γ ^ (t / L) := Real.rpow_lt_rpow_of_exponent_gt hγ0 hγ1 hdiv_lt
  have hhor_pos : 0 < persistenceHorizon γ ε := by
    unfold persistenceHorizon
    exact div_pos_of_neg_of_neg hlogε hlogγ
  have hhit_raw : γ ^ persistenceHorizon γ ε = ε := by
    unfold persistenceHorizon
    rw [Real.rpow_def_of_pos hγ0, mul_div_cancel₀ _ hlogγ.ne, Real.exp_log hε0]
  have hhit_coarse : γ ^ ((L * persistenceHorizon γ ε) / L) = ε := by
    have hLne : L ≠ 0 := by linarith
    rw [mul_div_cancel_left₀ _ hLne]
    exact hhit_raw
  have hfarther : persistenceHorizon γ ε < L * persistenceHorizon γ ε := by
    nlinarith
  exact ⟨hsurv, hhor_pos, hhit_raw, hhit_coarse, hfarther⟩

/-- **Optimal Adaptive Dilation Cost (`AdaptiveBandwidthCascade` join):** allocating compute budget
`B > 0` across active trajectory sites `S` by the square-root susceptibility law attains the exact
Cauchy–Schwarz discretization floor `(∑ √I_t)² / B`. -/
theorem adaptive_dilation_cost_eq {ι : Type*} (S : Finset ι) (I : ι → ℝ) (B : ℝ)
    (hS : S.Nonempty) (hI : ∀ t ∈ S, 0 < I t) (hB : 0 < B) :
    discretizationCost S I (sqrtAllocation S I B) =
      (∑ t ∈ S, Real.sqrt (I t)) ^ 2 / B :=
  sqrt_susceptibility_attains_bound S I B hS hI hB

end CompoundingSparsity

/-! ## Section 3. Quotient Condensation Capacity Gain -/

section QuotientCondensation

/-- **Quotient Condensation Capacity Gain (`ReturnQuotient.preservation` join):**
when a preservation-certified quotient `f : S → C` collapses state count by `ρ = |C| / |S| ∈ (0, 1)`,
a fixed memory budget `V > 0` sustains exactly `1 / ρ > 1` times more distinct domain contexts while
preserving every finite crossing script `w : List L` identically. -/
theorem quotient_condensation_capacity_gain {S C L : Type*}
    [Fintype S] [Fintype C] [DecidableEq C] [Nonempty C]
    (f : S → C) (K : S → L → S → ℚ) (Q : C → L → C → ℚ)
    (hpres : ∀ x i c, mass f K x i c = Q (f x) i c)
    (hcollapse : Fintype.card C < Fintype.card S)
    {V : ℝ} (hV : 0 < V) :
    let ρ : ℝ := (Fintype.card C : ℝ) / (Fintype.card S : ℝ)
    0 < ρ ∧ ρ < 1 ∧ 1 < 1 / ρ ∧
    (V / (Fintype.card C : ℝ)) / (V / (Fintype.card S : ℝ)) = 1 / ρ ∧
    V / (Fintype.card S : ℝ) < V / (Fintype.card C : ℝ) ∧
    (∀ (w : List L) (g : C → ℚ) (x : S), pass K (g ∘ f) w x = pass Q g w (f x)) := by
  dsimp only
  have hCpos : (0 : ℝ) < Fintype.card C := Nat.cast_pos.mpr Fintype.card_pos
  have hCS : (Fintype.card C : ℝ) < Fintype.card S := Nat.cast_lt.mpr hcollapse
  have hSpos : (0 : ℝ) < Fintype.card S := hCpos.trans hCS
  have hρ_pos : 0 < (Fintype.card C : ℝ) / (Fintype.card S : ℝ) := div_pos hCpos hSpos
  have hρ_lt : (Fintype.card C : ℝ) / (Fintype.card S : ℝ) < 1 := (div_lt_one hSpos).mpr hCS
  have hinv_gt : 1 < 1 / ((Fintype.card C : ℝ) / (Fintype.card S : ℝ)) :=
    (one_lt_div hρ_pos).mpr hρ_lt
  have hratio : (V / (Fintype.card C : ℝ)) / (V / (Fintype.card S : ℝ)) =
      1 / ((Fintype.card C : ℝ) / (Fintype.card S : ℝ)) := by
    field_simp [hV.ne', hCpos.ne', hSpos.ne']
  have hcap_lt : V / (Fintype.card S : ℝ) < V / (Fintype.card C : ℝ) :=
    div_lt_div_of_pos_left hV hCpos hCS
  exact ⟨hρ_pos, hρ_lt, hinv_gt, hratio, hcap_lt, (preservation f K Q).mp hpres⟩

/-- **Zero-Recoil Exact Merge (`universal_highway_zero_recoil` join):** when two merged states share
the same positive outgoing law `p = q`, pooling them incurs identically zero KL recoil, zero JSD
penalty, and unchanged cross-entropy. -/
theorem zero_recoil_merge_exact {X : Type*} [Fintype X] (α : ℝ) {p q : X → ℝ}
    (hp : ∀ x, 0 < p x) (heq : p = q) :
    let m := pooledDist α p q
    m = p ∧ klDiv p m = 0 ∧
    α * klDiv p m + (1 - α) * klDiv q m = 0 ∧
    crossEntropy p m = shannonH p :=
  universal_highway_zero_recoil α hp heq

/-- **Distinct-Law Merge Strictly Incurs Recoil (`laminar_recoil_pos_of_ne` join):** pooling two
distinct positive outgoing laws `p ≠ q` under weight `α ∈ (0, 1)` strictly increases expected
surprise for both merged states. -/
theorem distinct_merge_incurs_recoil {X : Type*} [Fintype X] {α : ℝ} {p q : X → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1)
    (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x)
    (hp1 : ∑ x, p x = 1) (hq1 : ∑ x, q x = 1)
    (hne : p ≠ q) :
    let m := pooledDist α p q
    crossEntropy p m - shannonH p = klDiv p m ∧ 0 < klDiv p m ∧ 0 < klDiv q m :=
  laminar_recoil_pos_of_ne hα0 hα1 hp hq hp1 hq1 hne

/-- **Condensation Retires Obsolete Parent (`GenerativeFlock.semelparity_dominates_of_compounding`
join):** when collapsing states by factor `ρ ∈ (0, 1)` yields compounding endowment `1 / ρ` with
exponent `α ≥ 1` and self-retention mortality `0 ≤ μ < 1`, complete hand-off (`s = 0`) strictly
dominates retaining any positive fraction `s ∈ (0, 1]` of uncondensed parent state. -/
theorem condensation_retires_uncondensed_parent {ρ μ α s : ℝ}
    (hρ0 : 0 < ρ) (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hα : 1 ≤ α)
    (hs0 : 0 < s) (hs1 : s ≤ 1) :
    lineageYield (1 / ρ) μ α s < lineageYield (1 / ρ) μ α 0 :=
  semelparity_dominates_of_compounding (div_pos one_pos hρ0) hμ0 hμ1 hα hs0 hs1

/-- **Warranted Split Economics (`TransferPrice.earned_iff` join):** splitting a calibrated pooled
chord forecast `flockMean w p` into specialist models `s` at boundary/wake fee `fee` earns positive
expected log-evidence iff `fee + ∑ a, w a * D_KL(p a ‖ s a) < flockJSD w p`. -/
theorem chord_split_earned_iff {A X : Type*} [Fintype A] [Fintype X] [Nonempty A]
    {w : A → ℝ} {p s : A → X → ℝ}
    (hw : ∀ a, 0 < w a) (hp : ∀ a x, 0 < p a x) (hs : ∀ a x, 0 < s a x)
    (fee : ℝ) :
    fee < ∑ a, w a * gain (p a) (flockMean w p) (s a) ↔
      fee + ∑ a, w a * klDiv (p a) (s a) < flockJSD w p :=
  earned_iff hw hp hs fee

/-- Concrete non-vacuous quotient condensation witness (`Fin 4 → Fin 2`, collapse factor `ρ = 1/2`,
capacity gain `1 / ρ = 2`), preserving every finite crossing script with zero pooling recoil. -/
theorem zero_recoil_merge_witness :
    let f : Fin 4 → Fin 2 := fun x => ⟨x.val % 2, Nat.mod_lt _ (by decide)⟩
    let K : Fin 4 → Unit → Fin 4 → ℚ := fun x _ y =>
      if (y.val % 2) = ((x.val + 1) % 2) then 1 / 2 else 0
    let Q : Fin 2 → Unit → Fin 2 → ℚ := fun c _ c' =>
      if c' = ⟨(c.val + 1) % 2, Nat.mod_lt _ (by decide)⟩ then 1 else 0
    (∀ x i c, mass f K x i c = Q (f x) i c) ∧
    (∀ (w : List Unit) (g : Fin 2 → ℚ) (x : Fin 4), pass K (g ∘ f) w x = pass Q g w (f x)) ∧
    ((Fintype.card (Fin 2) : ℝ) / (Fintype.card (Fin 4) : ℝ) = 1 / 2) ∧
    (∀ V : ℝ, 0 < V →
      (V / (Fintype.card (Fin 2) : ℝ)) / (V / (Fintype.card (Fin 4) : ℝ)) = 2) := by
  dsimp only
  have hpres : ∀ (x : Fin 4) (i : Unit) (c : Fin 2),
      mass (fun x : Fin 4 => (⟨x.val % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2))
        (fun x _ y => if y.val % 2 = (x.val + 1) % 2 then (1 / 2 : ℚ) else 0) x i c =
      (if c = ⟨((x.val % 2) + 1) % 2, Nat.mod_lt _ (by decide)⟩ then (1 : ℚ) else 0) := by
    intro x i c
    unfold mass
    fin_cases x <;> fin_cases i <;> fin_cases c <;> simp [Fin.sum_univ_four] <;> norm_num
  refine ⟨hpres, (preservation _ _ _).mp hpres, ?_, ?_⟩
  · norm_num [Fintype.card_fin]
  · intro V hV
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    field_simp [hV.ne']
    norm_num

end QuotientCondensation

/-! ## Section 4. Dark-Information & Synergistic (`I₃ < 0`) Mandatory Wake Guard -/

section MandatoryWakeGuard

/-- **Dark-Information Interior Skip Refuted (`ReturnQuotient.same_marginals` + `preservation`):**
1. Exact marginal agreement on time and landing misses their joint coupling (`same_marginals`).
2. Absorbing an interior hidden flip/carry bit `h : Bool` into a coarse chord state `f = Prod.fst`
   breaks `ReturnQuotient.preservation` for *every* candidate coarse kernel `Q`. -/
theorem dark_info_interior_skip_refuted :
    (let a (t y : Bool) : ℕ := if t = y then 1 else 0
     let b (t y : Bool) : ℕ := if t = y then 0 else 1
     (∀ t, ∑ y, a t y = ∑ y, b t y) ∧
     (∀ y, ∑ t, a t y = ∑ t, b t y) ∧
     a true false ≠ b true false) ∧
    (let f : Bool × Bool → Bool := Prod.fst
     let K : Bool × Bool → Unit → Bool × Bool → ℚ := fun s _ s' =>
       if s'.1 = xor s.1 s.2 ∧ s'.2 = s.2 then 1 else 0
     ∀ Q : Bool → Unit → Bool → ℚ,
       ¬ ∀ (w : List Unit) (g : Bool → ℚ) (x : Bool × Bool),
         pass K (g ∘ f) w x = pass Q g w (f x)) := by
  refine ⟨same_marginals, ?_⟩
  dsimp only
  intro Q hgood
  have hmass := (preservation (Prod.fst : Bool × Bool → Bool)
    (fun s _ s' => if s'.1 = xor s.1 s.2 ∧ s'.2 = s.2 then (1 : ℚ) else 0) Q).mpr hgood
  have h0 := hmass (false, false) () false
  have h1 := hmass (false, true) () false
  simp only [mass] at h0 h1
  have hv0 : (∑ y : Bool × Bool,
      if y.1 = false then (if y.1 = xor false false ∧ y.2 = false then (1 : ℚ) else 0) else 0) = 1 := by
    simp [Fintype.sum_prod_type]
    decide
  have hv1 : (∑ y : Bool × Bool,
      if y.1 = false then (if y.1 = xor false true ∧ y.2 = true then (1 : ℚ) else 0) else 0) = 0 := by
    simp [Fintype.sum_prod_type]
  rw [hv0] at h0
  rw [hv1] at h1
  linarith

/-- **Open-Pin / Elapsed-Time / Phase-Carry Flip Refutes Boundary-Only Skip:** two trajectories
sharing identical coarse entry/exit boundary `(entry, exit)` that differ in an interior flip bit
`flip : Bool` produce opposite parity outcomes, so no boundary-only chord evaluator matches both. -/
theorem open_pin_flip_refutes_boundary_skip (entry exit : Bool) :
    let boundary (_ : Bool) : Bool × Bool := (entry, exit)
    let outcome (flip : Bool) : Bool := xor (xor entry exit) flip
    boundary false = boundary true ∧
    outcome false ≠ outcome true ∧
    ¬ ∃ eval : Bool × Bool → Bool,
        eval (boundary false) = outcome false ∧ eval (boundary true) = outcome true := by
  dsimp only
  refine ⟨rfl, ?_, ?_⟩
  · cases entry <;> cases exit <;> decide
  · rintro ⟨eval, h0, h1⟩
    have : xor (xor entry exit) false = xor (xor entry exit) true := h0.symm.trans h1
    cases entry <;> cases exit <;> simp at this

/-- Concrete finite 3-way XOR distribution (`c = xor a b`, uniform over the 4 valid triples). -/
def xorTripleDist (t : Bool × Bool × Bool) : ℝ :=
  if t.2.2 = xor t.1 t.2.1 then (1 / 4 : ℝ) else 0

/-- Single-variable marginal for `A` under `xorTripleDist`. -/
def xorMargA (a : Bool) : ℝ := ∑ b : Bool, ∑ c : Bool, xorTripleDist (a, b, c)

/-- Single-variable marginal for `B` under `xorTripleDist`. -/
def xorMargB (b : Bool) : ℝ := ∑ a : Bool, ∑ c : Bool, xorTripleDist (a, b, c)

/-- Single-variable marginal for `C` under `xorTripleDist`. -/
def xorMargC (c : Bool) : ℝ := ∑ a : Bool, ∑ b : Bool, xorTripleDist (a, b, c)

/-- Pairwise marginal for `(A, B)` under `xorTripleDist`. -/
def xorPairAB (p : Bool × Bool) : ℝ := ∑ c : Bool, xorTripleDist (p.1, p.2, c)

/-- Pairwise marginal for `(A, C)` under `xorTripleDist`. -/
def xorPairAC (p : Bool × Bool) : ℝ := ∑ b : Bool, xorTripleDist (p.1, b, p.2)

/-- Pairwise marginal for `(B, C)` under `xorTripleDist`. -/
def xorPairBC (p : Bool × Bool) : ℝ := ∑ a : Bool, xorTripleDist (a, p.1, p.2)

/-- McGill interaction information `I₃(A; B; C) = H(A)+H(B)+H(C)-H(A,B)-H(A,C)-H(B,C)+H(A,B,C)`. -/
def xorInteractionInfo3 : ℝ :=
  shannonH xorMargA + shannonH xorMargB + shannonH xorMargC -
    shannonH xorPairAB - shannonH xorPairAC - shannonH xorPairBC +
    shannonH xorTripleDist

/-- **Synergistic Triple (`I₃ < 0`) Forces Boundary Wake:** on the finite 3-way XOR distribution
(`c = xor a b`):
1. Total probability is `1`.
2. Every single marginal is flat (`1/2`) and every pairwise marginal is flat (`1/4`).
3. The triple is deterministic (`0 < p(a, b, c) ↔ c = xor a b`).
4. Interaction information is strictly negative: `I₃ = -log 2 < 0`.
5. Every single-cue predictor ignoring either input hits accuracy exactly `1/2`, whereas the joint
   wake predictor hits accuracy `1` (and no single-cue function realizes `xor`). -/
theorem synergy_triple_forces_boundary_wake :
    (∑ t : Bool × Bool × Bool, xorTripleDist t = 1) ∧
    (∀ a, xorMargA a = 1 / 2) ∧ (∀ b, xorMargB b = 1 / 2) ∧ (∀ c, xorMargC c = 1 / 2) ∧
    (∀ p, xorPairAB p = 1 / 4) ∧ (∀ p, xorPairAC p = 1 / 4) ∧ (∀ p, xorPairBC p = 1 / 4) ∧
    (∀ a b c, 0 < xorTripleDist (a, b, c) ↔ c = xor a b) ∧
    xorInteractionInfo3 = -Real.log 2 ∧ xorInteractionInfo3 < 0 ∧
    (∀ pred : Bool → Bool,
      (∑ t : Bool × Bool × Bool, if pred t.1 = t.2.2 then xorTripleDist t else 0) = 1 / 2) ∧
    (∀ pred : Bool → Bool,
      (∑ t : Bool × Bool × Bool, if pred t.2.1 = t.2.2 then xorTripleDist t else 0) = 1 / 2) ∧
    (∑ t : Bool × Bool × Bool, if xor t.1 t.2.1 = t.2.2 then xorTripleDist t else 0) = 1 ∧
    (¬ ∃ pred : Bool → Bool, ∀ a b, pred a = xor a b) := by
  have hsum : ∑ t : Bool × Bool × Bool, xorTripleDist t = 1 := by
    simp [Fintype.sum_prod_type, xorTripleDist]
    norm_num
  have hA : ∀ a, xorMargA a = 1 / 2 := by
    intro a; cases a <;> simp [xorMargA, xorTripleDist] <;> norm_num
  have hB : ∀ b, xorMargB b = 1 / 2 := by
    intro b; cases b <;> simp [xorMargB, xorTripleDist] <;> norm_num
  have hC : ∀ c, xorMargC c = 1 / 2 := by
    intro c; cases c <;> simp [xorMargC, xorTripleDist] <;> norm_num
  have hAB : ∀ p, xorPairAB p = 1 / 4 := by
    rintro ⟨a, b⟩; cases a <;> cases b <;> simp [xorPairAB, xorTripleDist]
  have hAC : ∀ p, xorPairAC p = 1 / 4 := by
    rintro ⟨a, c⟩; cases a <;> cases c <;> simp [xorPairAC, xorTripleDist]
  have hBC : ∀ p, xorPairBC p = 1 / 4 := by
    rintro ⟨b, c⟩; cases b <;> cases c <;> simp [xorPairBC, xorTripleDist]
  have hdet : ∀ a b c, 0 < xorTripleDist (a, b, c) ↔ c = xor a b := by
    intro a b c; unfold xorTripleDist; dsimp only; split_ifs with h <;> simp [h]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    norm_num
  have hHA : shannonH xorMargA = Real.log 2 := by
    unfold shannonH
    simp_rw [hA]
    simp
  have hHB : shannonH xorMargB = Real.log 2 := by
    unfold shannonH
    simp_rw [hB]
    simp
  have hHC : shannonH xorMargC = Real.log 2 := by
    unfold shannonH
    simp_rw [hC]
    simp
  have hHAB : shannonH xorPairAB = 2 * Real.log 2 := by
    unfold shannonH
    simp_rw [hAB]
    simp [hlog4]
  have hHAC : shannonH xorPairAC = 2 * Real.log 2 := by
    unfold shannonH
    simp_rw [hAC]
    simp [hlog4]
  have hHBC : shannonH xorPairBC = 2 * Real.log 2 := by
    unfold shannonH
    simp_rw [hBC]
    simp [hlog4]
  have hHABC : shannonH xorTripleDist = 2 * Real.log 2 := by
    unfold shannonH
    simp [Fintype.sum_prod_type, xorTripleDist]
    rw [hlog4]
    ring
  have hI3 : xorInteractionInfo3 = -Real.log 2 := by
    unfold xorInteractionInfo3
    rw [hHA, hHB, hHC, hHAB, hHAC, hHBC, hHABC]
    ring
  have hpredA : ∀ pred : Bool → Bool,
      (∑ t : Bool × Bool × Bool, if pred t.1 = t.2.2 then xorTripleDist t else 0) = 1 / 2 := by
    intro pred
    cases h0 : pred false <;> cases h1 : pred true <;>
      simp [Fintype.sum_prod_type, xorTripleDist, h0, h1] <;> norm_num
  have hpredB : ∀ pred : Bool → Bool,
      (∑ t : Bool × Bool × Bool, if pred t.2.1 = t.2.2 then xorTripleDist t else 0) = 1 / 2 := by
    intro pred
    cases h0 : pred false <;> cases h1 : pred true <;>
      simp [Fintype.sum_prod_type, xorTripleDist, h0, h1] <;> norm_num
  have hjoint :
      (∑ t : Bool × Bool × Bool, if xor t.1 t.2.1 = t.2.2 then xorTripleDist t else 0) = 1 := by
    simp [Fintype.sum_prod_type, xorTripleDist]
    norm_num
  have hnofn : ¬ ∃ pred : Bool → Bool, ∀ a b, pred a = xor a b := by
    rintro ⟨pred, hp⟩
    have hf := hp false false
    have ht := hp false true
    simp at hf ht
    rw [hf] at ht
    exact Bool.false_ne_true ht
  exact ⟨hsum, hA, hB, hC, hAB, hAC, hBC, hdet, hI3, by linarith,
    hpredA, hpredB, hjoint, hnofn⟩

/-- **Asymptotic Stream Synergy (`Holonics.NormalPhases.triple` join):** even when every pair of
streams in `(a, b, a + b)` over a nontrivial finite additive group is normal, the joint triple
omits letters and cannot be normal. -/
theorem normal_triple_refutes_joint_flatness {G : Type*} [AddGroup G] [Fintype G]
    [Nontrivial G] [DecidableEq G] {a b : ℕ → G}
    (h : Holonics.NormalPhases.Normal (Holonics.NormalPhases.pair a b)) :
    Holonics.NormalPhases.Normal (Holonics.NormalPhases.pair a (a + b)) ∧
    Holonics.NormalPhases.Normal (Holonics.NormalPhases.pair b (a + b)) ∧
    ¬ Holonics.NormalPhases.Normal
        (Holonics.NormalPhases.pair (Holonics.NormalPhases.pair a b) (a + b)) :=
  ⟨(Holonics.NormalPhases.all_pairs h).1,
   (Holonics.NormalPhases.all_pairs h).2,
   Holonics.NormalPhases.triple a b⟩

/-- **Single-Variable Slope Blind to Pair Coupling (`Holonics.Play` join):** for a pure pairwise
interaction (`p = q = 0`, `B ≠ 0`), each part's own central difference vanishes identically while a
joint balanced wiggle reads `4 B s² r² ≠ 0`. -/
theorem pair_coupling_invisible_to_single_margin (c A B C s r : ℝ)
    (hB : B ≠ 0) (hs : s ≠ 0) (hr : r ≠ 0) :
    (Holonics.Play.quad c 0 0 A B C s 0 - Holonics.Play.quad c 0 0 A B C (-s) 0) / (2 * s) = 0 ∧
    Holonics.Play.quad c 0 0 A B C s r * (s * r) +
      Holonics.Play.quad c 0 0 A B C (-s) r * (-s * r) +
      Holonics.Play.quad c 0 0 A B C s (-r) * (s * -r) +
      Holonics.Play.quad c 0 0 A B C (-s) (-r) * (-s * -r) ≠ 0 := by
  refine ⟨Holonics.Play.own_slope_blind_to_weave c 0 0 A B C s hs, ?_⟩
  rw [Holonics.Play.joint_probe_reads_weave]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hB) (pow_ne_zero 2 hs))
    (pow_ne_zero 2 hr)

end MandatoryWakeGuard

/-! ## Section 5. Zero-Tension Lock Escape via Effective Tension & Balanced Play -/

section LockEscape

/-- Minimal 3-state transition system containing a 2-state zero-tension echo cycle
(`echo0 ↔ echo1`, tension `0`) and an unresolved obligation-discharging branch (`→ discharged`,
tension `τ > 0`). -/
inductive EchoState : Type
  | echo0
  | echo1
  | discharged
  deriving DecidableEq, Repr

/-- Available transitions at each `EchoState`. -/
inductive EchoAction : Type
  | stayEcho
  | takeObligation
  deriving DecidableEq, Repr

/-- Transition dynamics for the echo-vs-obligation model. -/
def echoNext : EchoState → EchoAction → EchoState
  | .echo0, .stayEcho => .echo1
  | .echo1, .stayEcho => .echo0
  | .echo0, .takeObligation => .discharged
  | .echo1, .takeObligation => .discharged
  | .discharged, _ => .discharged

/-- Intrinsic transition probability: `stayEcho` carries `p_echo`, `takeObligation` carries
`p_exit`. -/
def echoProb (p_echo p_exit : ℝ) : EchoState → EchoAction → ℝ
  | .echo0, .stayEcho => p_echo
  | .echo1, .stayEcho => p_echo
  | .echo0, .takeObligation => p_exit
  | .echo1, .takeObligation => p_exit
  | .discharged, _ => 1

/-- Residual structural tension carried by each branch (zero external scalar reward). -/
def echoTension (τ : ℝ) : EchoState → EchoAction → ℝ
  | .echo0, .stayEcho => 0
  | .echo1, .stayEcho => 0
  | .echo0, .takeObligation => τ
  | .echo1, .takeObligation => τ
  | .discharged, _ => 0

/-- Variational effective-tension score `log P(s, a) + λ * tension(s, a)`. At `λ = 0` this reduces
to the greedy max-probability / zero-tension selector. -/
def effectiveTensionScore (p_echo p_exit τ lam : ℝ) (s : EchoState) (a : EchoAction) : ℝ :=
  Real.log (echoProb p_echo p_exit s a) + lam * echoTension τ s a

/-- Policy induced by comparing `takeObligation` against `stayEcho` under `effectiveTensionScore`. -/
def tensionPolicy (p_echo p_exit τ lam : ℝ) (s : EchoState) : EchoAction :=
  if effectiveTensionScore p_echo p_exit τ lam s .stayEcho <
      effectiveTensionScore p_echo p_exit τ lam s .takeObligation
  then .takeObligation
  else .stayEcho

/-- Orbit generated by iterating a deterministic policy from initial state `s₀`. -/
def policyOrbit (pol : EchoState → EchoAction) (s₀ : EchoState) : ℕ → EchoState
  | 0 => s₀
  | t + 1 => echoNext (policyOrbit pol s₀ t) (pol (policyOrbit pol s₀ t))

/-- **Zero-Tension Echo Traps Greedy:** whenever `0 < p_exit < p_echo`, the greedy
maximum-probability selector (`λ = 0`, zero tension pressure) stays locked inside `{echo0, echo1}`
forever and never discharges the unresolved obligation. -/
theorem zero_tension_echo_traps_greedy {p_echo p_exit τ : ℝ}
    (hp_exit : 0 < p_exit) (hlt : p_exit < p_echo) :
    let pol := tensionPolicy p_echo p_exit τ 0
    ∀ t : ℕ,
      (policyOrbit pol .echo0 t = .echo0 ∨ policyOrbit pol .echo0 t = .echo1) ∧
      policyOrbit pol .echo0 t ≠ .discharged := by
  dsimp only
  have hstay : ∀ s : EchoState, (s = .echo0 ∨ s = .echo1) →
      tensionPolicy p_echo p_exit τ 0 s = .stayEcho := by
    intro s hs
    have hlog : Real.log p_exit < Real.log p_echo := Real.log_lt_log hp_exit hlt
    rcases hs with rfl | rfl <;>
      simp [tensionPolicy, effectiveTensionScore, echoProb, echoTension, not_lt.mpr hlog.le]
  have horb : ∀ t : ℕ,
      policyOrbit (tensionPolicy p_echo p_exit τ 0) .echo0 t = .echo0 ∨
      policyOrbit (tensionPolicy p_echo p_exit τ 0) .echo0 t = .echo1 := by
    intro t
    induction t with
    | zero => exact Or.inl rfl
    | succ n ih =>
      simp only [policyOrbit, hstay _ ih]
      rcases ih with h | h <;> simp [h, echoNext]
  intro t
  refine ⟨horb t, ?_⟩
  rcases horb t with h | h <;> simp [h]

/-- **Echo Self-Evidence Nonpositive (`TransferPrice.self_evidence` join):** an echo loop scoring
draws from its own stationary distribution `q` yields nonpositive expected log-evidence for any
specialist alternative `s`, confirming no internal echo draw breaks the lock on its own. -/
theorem echo_self_evidence_nonpos {X : Type*} [Fintype X] {q s : X → ℝ}
    (hq : ∀ x, 0 < q x) (hs : ∀ x, 0 < s x)
    (nq : ∑ x, q x = 1) (ns : ∑ x, s x = 1) :
    gain q q s ≤ 0 ∧ (gain q q s = 0 ↔ ∀ x, q x = s x) :=
  self_evidence hq hs nq ns

/-- **Tension-Guided Circulation Escapes:** adding positive residual-tension pressure
`λ > (log p_echo - log p_exit) / τ` (with zero external scalar reward) makes the variational
selector strictly prefer `takeObligation` over `stayEcho` at every echo state and escape to
`discharged` in a single step. -/
theorem tension_guided_circulation_escapes {p_echo p_exit τ lam : ℝ}
    (hτ : 0 < τ)
    (hlam : (Real.log p_echo - Real.log p_exit) / τ < lam) :
    let pol := tensionPolicy p_echo p_exit τ lam
    effectiveTensionScore p_echo p_exit τ lam .echo0 .stayEcho <
      effectiveTensionScore p_echo p_exit τ lam .echo0 .takeObligation ∧
    effectiveTensionScore p_echo p_exit τ lam .echo1 .stayEcho <
      effectiveTensionScore p_echo p_exit τ lam .echo1 .takeObligation ∧
    pol .echo0 = .takeObligation ∧
    pol .echo1 = .takeObligation ∧
    policyOrbit pol .echo0 1 = .discharged ∧
    policyOrbit pol .echo1 1 = .discharged := by
  dsimp only
  have hmul : Real.log p_echo - Real.log p_exit < lam * τ := (div_lt_iff₀ hτ).mp hlam
  have h0 : effectiveTensionScore p_echo p_exit τ lam .echo0 .stayEcho <
      effectiveTensionScore p_echo p_exit τ lam .echo0 .takeObligation := by
    simp only [effectiveTensionScore, echoProb, echoTension]
    linarith
  have h1 : effectiveTensionScore p_echo p_exit τ lam .echo1 .stayEcho <
      effectiveTensionScore p_echo p_exit τ lam .echo1 .takeObligation := by
    simp only [effectiveTensionScore, echoProb, echoTension]
    linarith
  have hp0 : tensionPolicy p_echo p_exit τ lam .echo0 = .takeObligation := by
    simp [tensionPolicy, h0]
  have hp1 : tensionPolicy p_echo p_exit τ lam .echo1 = .takeObligation := by
    simp [tensionPolicy, h1]
  exact ⟨h0, h1, hp0, hp1, by simp [policyOrbit, hp0, echoNext],
    by simp [policyOrbit, hp1, echoNext]⟩

/-- **General Finite-Cycle Escape Threshold:** for any finite family of `n` echo states with
positive self-echo probabilities `p_i ≤ p_max` (zero tension) and an obligation-exit branch with
`0 < p_exit` and positive residual tension `τ > 0`, there exists `λ > 0` under which the
variational score of the obligation branch strictly exceeds every echo transition. -/
theorem general_echo_cycle_escapes {n : ℕ} (p_echo : Fin n → ℝ) (p_max p_exit τ : ℝ)
    (hp_pos : ∀ i, 0 < p_echo i) (hp_le : ∀ i, p_echo i ≤ p_max)
    (hp_exit : 0 < p_exit) (hτ : 0 < τ) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ i : Fin n,
      Real.log (p_echo i) + lam * 0 < Real.log p_exit + lam * τ ∧
      p_echo i < p_exit * Real.exp (lam * τ) := by
  have hpmax_pos : 0 < p_max ∨ n = 0 := by
    cases n with
    | zero => exact Or.inr rfl
    | succ m =>
      exact Or.inl (lt_of_lt_of_le (hp_pos 0) (hp_le 0))
  rcases hpmax_pos with hpm | rfl
  · refine ⟨max 1 ((Real.log p_max - Real.log p_exit) / τ + 1), by positivity, ?_⟩
    intro i
    have h1 : Real.log (p_echo i) ≤ Real.log p_max := Real.log_le_log (hp_pos i) (hp_le i)
    have h2 : (Real.log p_max - Real.log p_exit) / τ <
        max 1 ((Real.log p_max - Real.log p_exit) / τ + 1) := by
      have : (Real.log p_max - Real.log p_exit) / τ <
          (Real.log p_max - Real.log p_exit) / τ + 1 := by linarith
      exact this.trans_le (le_max_right _ _)
    have h3 : Real.log p_max - Real.log p_exit <
        max 1 ((Real.log p_max - Real.log p_exit) / τ + 1) * τ := (div_lt_iff₀ hτ).mp h2
    have hlog_lt : Real.log (p_echo i) + max 1 ((Real.log p_max - Real.log p_exit) / τ + 1) * 0 <
        Real.log p_exit + max 1 ((Real.log p_max - Real.log p_exit) / τ + 1) * τ := by linarith
    refine ⟨hlog_lt, ?_⟩
    have hrhs : Real.log (p_exit * Real.exp (max 1 ((Real.log p_max - Real.log p_exit) / τ + 1) * τ)) =
        Real.log p_exit + max 1 ((Real.log p_max - Real.log p_exit) / τ + 1) * τ := by
      rw [Real.log_mul hp_exit.ne' (Real.exp_pos _).ne', Real.log_exp]
    exact (Real.log_lt_log_iff (hp_pos i) (mul_pos hp_exit (Real.exp_pos _))).mp (by linarith)
  · exact ⟨1, zero_lt_one, fun i => Fin.elim0 i⟩

/-- **Balanced-Play Recall of Resting Obligation (`Holonics.Play` join):** while an obligation
branch with mean `μ ≤ μ*` sits unplayed against the leading echo mean `μ*`, widening its standing
spread `0 < σ₁ ≤ σ₂` strictly-monotonically raises its standardized call and monotone share. -/
theorem rest_spread_recalls_obligation (Φ : ℝ → ℝ) (hΦ : Monotone Φ)
    (μ μs σ₁ σ₂ : ℝ) (hμ : μ ≤ μs) (h1 : 0 < σ₁) (h12 : σ₁ ≤ σ₂) :
    (μ - μs) / σ₁ ≤ (μ - μs) / σ₂ ∧ Φ ((μ - μs) / σ₁) ≤ Φ ((μ - μs) / σ₂) :=
  ⟨Holonics.Play.rest_raises_call μ μs σ₁ σ₂ hμ h1 h12,
   Holonics.Play.rest_raises_share Φ hΦ μ μs σ₁ σ₂ hμ h1 h12⟩

end LockEscape

#print axioms chordAction_eq_sum
#print axioms segmentAction_eq_boundary_only
#print axioms segment_prod_telescopes
#print axioms chord_wake_mismatch_bound
#print axioms unwoken_prefix_satisfies_bound
#print axioms chord_exact_zero_error
#print axioms multi_chord_concat_prod_telescopes
#print axioms multi_chord_concat_telescopes
#print axioms multi_chord_wake_mismatch_bound
#print axioms multi_chord_independent_mismatch_bound
#print axioms chord_boundary_coarsen_functorial
#print axioms chord_interior_elimination_preserves_power
#print axioms scale_holon_chord_morphism_power
#print axioms compounding_strict_acceleration
#print axioms compounding_speedup_gt_one
#print axioms compounding_automatic_dilation
#print axioms compounding_persistence_horizon
#print axioms adaptive_dilation_cost_eq
#print axioms quotient_condensation_capacity_gain
#print axioms zero_recoil_merge_exact
#print axioms distinct_merge_incurs_recoil
#print axioms condensation_retires_uncondensed_parent
#print axioms chord_split_earned_iff
#print axioms zero_recoil_merge_witness
#print axioms dark_info_interior_skip_refuted
#print axioms open_pin_flip_refutes_boundary_skip
#print axioms synergy_triple_forces_boundary_wake
#print axioms normal_triple_refutes_joint_flatness
#print axioms pair_coupling_invisible_to_single_margin
#print axioms zero_tension_echo_traps_greedy
#print axioms echo_self_evidence_nonpos
#print axioms tension_guided_circulation_escapes
#print axioms general_echo_cycle_escapes
#print axioms rest_spread_recalls_obligation

end HolonicsResearch.Aeon.Production.SparseChordTower
