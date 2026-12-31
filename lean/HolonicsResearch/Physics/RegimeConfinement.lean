import Mathlib.Tactic
import HolonicsResearch.Physics.CoherentTransport
import HolonicsResearch.Aeon.Production.AdaptiveBandwidthCascade
import HolonicsResearch.Physics.SmithChart
import HolonicsResearch.Foundation.CarryTower

/-!
# Regime Confinement (`L45_REGIME_CONFINEMENT`)

Formalizes the four exact mathematical theorems governing Holonics Phase v6, composing cleanly with
existing `HolonicsResearch` owners (`Physics.CoherentTransport`, `Aeon.Production.AdaptiveBandwidthCascade`,
`Aeon.Production.GenerativeFlock`, `Aeon.Production.ReturnScales`, `Physics.SmithChart`,
`HNN.BoundaryDuality`, `HNN.FiberedResonance`, `HNN.LogChartEnclosure`, and `Foundation.CarryTower`):

1. **Stratified Non-Interference vs. Global Union Cut Shattering**
   (`stratified_cut_zero_shatter`, `global_union_cut_strict_loss`,
   `stratified_boundary_perm_equivariant`):
   - Models two disjoint codec/domain strata with distinct boundary sets `B₁, B₂ ⊆ Σ` where some
     cross-stratum boundary symbol `c ∈ B₁ \ B₂` occurs strictly inside an intact unit of stratum 2.
   - Proves that applying the global union mask `B₁ ∪ B₂` strictly increases the shatter/boundary-split
     count and fragment count on stratum 2 and incurs strictly positive KL/coding penalty
     (via `GenerativeFlock.klDiv` / `ReturnScales.hidden`), whereas regime-scoped boundary masks
     keyed by positive seam JSD (`Solve`, via `AdaptiveBandwidthCascade.hub_fission_recovers_jsd`)
     incur strictly zero cross-stratum shattering and strictly lower coding cost.
   - Proves exact gauge equivariance under every alphabet bijection `σ : Equiv.Perm Σ` (composing
     with `CoherentTransport.canonChart` / `canonChart_map_perm`), plus permutation invariance of
     seam JSD.

2. **Causal Phase-Interference Confinement & Zero-Leakage `BoundaryDuality`**
   (`phase_confined_zero_tunnel`, `phase_confined_boundary_duality`,
   `phase_confined_perm_equivariant`, `phase_confined_s256_equivariant`):
   - Models multiplicative `LogChartEnclosure.gcLogScore` (`FiberedResonance.gcWeight`) resonance
     combined with live Gaussian-rational complex phase-interference weights
     `w_phase(p) = |Z(p)|² ≥ 0` (`H.0216` causal superposition before squaring, bridging
     `TriadGauge` / `SmithChart` `GaussianInt`) and strict zero-floor preservation
     (`gc_w[p] = 0 → p_out[p] = 0`, retiring 1-cell floor leakage on certified-zero ports).
   - Proves: (a) any port whose net phase amplitude vanishes (e.g., destructive interference) or
     which is certified-banned receives strictly zero posterior probability and zero ANS emission
     mass (`phase_confined_zero_tunnel`), strictly eliminating the `|B| / W > 0` escape mass of a
     1-cell floor `PortTiling`; (b) applying the identical coupled phase-confined operator on both
     `say` and `heed` preserves `TV = 0` and exact two-sided `BoundaryDuality` on all active ports
     (`phase_confined_boundary_duality`); and (c) the operator is strictly equivariant under every
     port bijection `σ : Equiv.Perm V`, and in particular under `S_256 = Equiv.Perm (Fin 256)`
     (`phase_confined_s256_equivariant`).

3. **Stratified Reservoir Bounded Recall vs. FIFO Window Amnesia**
   (`fifo_window_total_amnesia`, `stratified_reservoir_bounded_loss`):
   - Models a contiguous multi-stratum stream of `M ≥ 2` nonempty strata whose total length strictly
     exceeds fixed archive capacity `W`, with final stratum length `≥ W`.
   - Proves: (a) a pure FIFO trailing window of size `W` retains `0` observations from every earlier
     stratum `0, ..., M - 2`, collapsing worst-case stratum recall to `0` (`fifo_window_total_amnesia`);
     (b) a stratified reservoir allocating balanced capacity `⌊W / M⌋ ≥ 1` per stratum strictly obeys
     the total capacity budget `≤ W`, retains strictly positive support for every stratum `0, ..., M - 1`,
     bounds per-stratum recall loss strictly below `1`, and strictly beats FIFO in worst-case stratum
     recall (`stratified_reservoir_bounded_loss`).

4. **Carry-Witness Precedence**
   (`carry_indistinguishable_below_base`, `carry_witness_separates_mod`,
   `premature_positional_lock_mispredicts_wrap`):
   - Over modulus `m ≥ 2`, proves that on all pairs `(a, b)` with `a + b < m`, ordinary positional
     addition `a + b` and modular addition `(a + b) % m` coincide identically (and have zero top carry
     in `CarryTower`), whereas every carry witness `m ≤ a + b < 2 * m` strictly separates them
     (`(a + b) % m < a + b`, top carry `= 1`).
   - Proves that prematurely locking to non-modular positional carry (`mod 0`) without a carry
     witness strictly mispredicts 100% of wrapping pairs `m ≤ a + b`, whereas deferring lock-in
     until a carry witness is observed uniquely resolves `mod 0` vs. `mod m` with zero error.

5. **Unified Master Theorem** (`regime_confinement_unified_sound`) packaging all four pillars.

Zero `sorry`, zero custom axioms, zero `native_decide`, zero warnings.
-/

set_option autoImplicit false
noncomputable section

namespace HolonicsResearch.Physics.RegimeConfinement

open Finset Real
open scoped BigOperators
open HolonicsResearch.Physics.CoherentTransport
open HolonicsResearch.HNN.FiberedResonance
open Holonics.HNN.LogChartEnclosure
open HolonicsResearch.Aeon.Production.GenerativeFlock
open HolonicsResearch.Aeon.Production.AdaptiveBandwidthCascade
open Holonics.Foundation.CarryTower

/-! ## Section 1. Stratified Non-Interference vs. Global Union Cut Shattering -/

section StratifiedCutting

variable {α : Type*}

/-- Split a stream `w` at every symbol belonging to a finite boundary mask `B : Finset α`.
Generalizes `CoherentTransport.splitChart` from a singleton separator `{s}` to arbitrary masks. -/
def splitMask [DecidableEq α] (B : Finset α) : List α → List (List α)
  | [] => [[]]
  | x :: xs =>
      if x ∈ B then [] :: splitMask B xs
      else match splitMask B xs with
        | [] => [[x]]
        | h :: t => (x :: h) :: t

/-- Number of interior boundary cuts inflicted on a unit `u` by a separator mask `B`. -/
def shatterCount [DecidableEq α] (B : Finset α) (u : List α) : ℕ :=
  u.countP (fun x => decide (x ∈ B))

/-- Total cross-stratum shatter count inflicted by separator mask `B` across a list of intact units. -/
def totalShatter [DecidableEq α] (B : Finset α) (U : List (List α)) : ℕ :=
  (U.map (shatterCount B)).sum

/-- Total number of fragments produced by applying separator mask `B` across a list of intact units. -/
def totalFragments [DecidableEq α] (B : Finset α) (U : List (List α)) : ℕ :=
  (U.map (fun u => (splitMask B u).length)).sum

/-- Aggregate KL coding penalty caused by interior shatters resetting context from sharp interior
law `p_int` to unconditioned boundary prior `q_cut`. -/
def shatterKLPenalty [DecidableEq α] {Y : Type*} [Fintype Y]
    (B : Finset α) (U : List (List α)) (p_int q_cut : Y → ℝ) : ℝ :=
  (totalShatter B U : ℝ) * klDiv p_int q_cut

/-- Seam-JSD-keyed regime-scoped mask gate (`Solve`): when seam JSD exceeds threshold `thresh`,
confine boundary cutting to the stratum-local mask `B_local`; otherwise fall back to `B_union`. -/
def seamScopedMask [DecidableEq α] (seamJSD thresh : ℝ) (B_local B_union : Finset α) : Finset α :=
  if thresh < seamJSD then B_local else B_union

/-- Local canonical boundary-mask induction depending strictly on the equality-and-position pattern
`CoherentTransport.canonChart w`. -/
def induceLocalMask [DecidableEq α] (choosePos : List ℕ → Finset ℕ) (w : List α) : Finset α :=
  (choosePos (canonChart w)).biUnion fun i =>
    match w[i]? with
    | some a => {a}
    | none => ∅

lemma splitMask_ne_nil [DecidableEq α] (B : Finset α) (w : List α) :
    splitMask B w ≠ [] := by
  induction w with
  | nil => simp [splitMask]
  | cons x xs _ =>
      unfold splitMask
      split_ifs
      · exact List.cons_ne_nil _ _
      · cases splitMask B xs with
        | nil => exact List.cons_ne_nil _ _
        | cons h t => exact List.cons_ne_nil _ _

/-- `splitMask` on a singleton `{s}` coincides identically with `CoherentTransport.splitChart s`. -/
theorem splitMask_singleton_eq_splitChart [DecidableEq α] (s : α) (w : List α) :
    splitMask {s} w = splitChart s w := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
      simp only [splitMask, splitChart, Finset.mem_singleton, ih]
      split_ifs <;> rfl

/-- Applying `splitMask B` to `w` produces exactly `shatterCount B w + 1` fragments. -/
theorem splitMask_length [DecidableEq α] (B : Finset α) (w : List α) :
    (splitMask B w).length = shatterCount B w + 1 := by
  induction w with
  | nil =>
      simp [splitMask, shatterCount]
  | cons x xs ih =>
      unfold splitMask shatterCount
      rw [List.countP_cons]
      by_cases hx : x ∈ B
      · simp only [if_pos hx, decide_eq_true hx, ↓reduceIte, List.length_cons]
        have hih : (splitMask B xs).length = xs.countP (fun y => decide (y ∈ B)) + 1 := ih
        omega
      · simp only [if_neg hx, decide_eq_false hx, Bool.false_eq_true, ↓reduceIte, add_zero]
        have hne : splitMask B xs ≠ [] := splitMask_ne_nil B xs
        cases hsp : splitMask B xs with
        | nil => exact absurd hsp hne
        | cons h t =>
            simp only [List.length_cons]
            have hih : (h :: t).length = xs.countP (fun y => decide (y ∈ B)) + 1 := by
              rw [← hsp]; exact ih
            simp only [List.length_cons] at hih
            omega

/-- Any intact unit containing no symbols from `B` remains completely unsplit (`[u]`). -/
theorem splitMask_eq_singleton_of_disjoint [DecidableEq α] (B : Finset α) (u : List α)
    (hdisj : ∀ x ∈ u, x ∉ B) :
    splitMask B u = [u] := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
      have hx : x ∉ B := hdisj x List.mem_cons_self
      have hxs : ∀ y ∈ xs, y ∉ B := fun y hy => hdisj y (List.mem_cons_of_mem x hy)
      simp only [splitMask, if_neg hx, ih hxs]

theorem shatterCount_eq_zero_iff [DecidableEq α] (B : Finset α) (u : List α) :
    shatterCount B u = 0 ↔ ∀ x ∈ u, x ∉ B := by
  unfold shatterCount
  rw [List.countP_eq_zero]
  simp

theorem shatterCount_pos_of_mem [DecidableEq α] (B : Finset α) (u : List α) {c : α}
    (hcu : c ∈ u) (hcB : c ∈ B) :
    0 < shatterCount B u := by
  unfold shatterCount
  rw [List.countP_pos_iff]
  exact ⟨c, hcu, decide_eq_true hcB⟩

theorem totalFragments_eq [DecidableEq α] (B : Finset α) (U : List (List α)) :
    totalFragments B U = U.length + totalShatter B U := by
  induction U with
  | nil => simp [totalFragments, totalShatter]
  | cons u us ih =>
      simp only [totalFragments, totalShatter, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
      rw [splitMask_length]
      omega

theorem totalShatter_eq_zero_of_intact [DecidableEq α] (B : Finset α) (U : List (List α))
    (hintact : ∀ u ∈ U, ∀ x ∈ u, x ∉ B) :
    totalShatter B U = 0 := by
  induction U with
  | nil => rfl
  | cons u us ih =>
      have hu : shatterCount B u = 0 :=
        (shatterCount_eq_zero_iff B u).mpr (hintact u List.mem_cons_self)
      have hus : totalShatter B us = 0 :=
        ih (fun v hv => hintact v (List.mem_cons_of_mem u hv))
      simp only [totalShatter, List.map_cons, List.sum_cons] at hus ⊢
      omega

theorem totalShatter_pos_of_mem [DecidableEq α] (B : Finset α) (U : List (List α))
    {u₀ : List α} {c : α} (hu₀ : u₀ ∈ U) (hcu : c ∈ u₀) (hcB : c ∈ B) :
    0 < totalShatter B U := by
  have hmem : shatterCount B u₀ ∈ U.map (shatterCount B) := List.mem_map_of_mem hu₀
  have hle : shatterCount B u₀ ≤ (U.map (shatterCount B)).sum := List.le_sum_of_mem hmem
  exact lt_of_lt_of_le (shatterCount_pos_of_mem B u₀ hcu hcB) hle

/-- **Theorem 1.1 (`stratified_cut_zero_shatter`):**
Given two disjoint codec/domain strata with boundary sets `B₁, B₂ ⊆ α`, intact unit lists `U₁, U₂`
(`u ∈ U_k → ∀ x ∈ u, x ∉ B_k`), and distinct positive stratum distributions `p₁ ≠ p₂` on outcome
alphabet `X` (mixture weights `α₀ ∈ (0, 1)` and `1 - α₀`):
1. Seam JSD `J = flockJSD ![α₀, 1 - α₀] ![p₁, p₂]` is strictly positive (`AdaptiveBandwidthCascade.hub_fission_recovers_jsd`).
2. For any seam threshold `thresh ≤ 0` (more generally `thresh < J`), the `Solve`-gated regime-scoped
   selector `seamScopedMask` chooses `B₁` on stratum 1 and `B₂` on stratum 2 (never pooling into
   `B₁ ∪ B₂`).
3. Both strata suffer strictly zero cross-stratum shattering (`totalShatter = 0`), every intact unit
   remains unsplit (`splitMask B_k u = [u]`), fragment counts equal unit counts, and interior shatter
   KL penalty vanishes identically (`shatterKLPenalty = 0`). -/
theorem stratified_cut_zero_shatter [DecidableEq α] {X Y : Type*} [Fintype X] [Fintype Y]
    (B₁ B₂ : Finset α) (U₁ U₂ : List (List α))
    (hU₁ : ∀ u ∈ U₁, ∀ x ∈ u, x ∉ B₁)
    (hU₂ : ∀ u ∈ U₂, ∀ x ∈ u, x ∉ B₂)
    {α₀ thresh : ℝ} (hα0 : 0 < α₀) (hα1 : α₀ < 1)
    {p₁ p₂ : X → ℝ} (hp₁ : ∀ x, 0 < p₁ x) (hp₂ : ∀ x, 0 < p₂ x)
    (hp₁1 : ∑ x, p₁ x = 1) (hp₂1 : ∑ x, p₂ x = 1) (hne : p₁ ≠ p₂)
    (hthresh : thresh < flockJSD (![α₀, 1 - α₀] : Fin 2 → ℝ) (![p₁, p₂] : Fin 2 → X → ℝ))
    (p_int q_cut : Y → ℝ) :
    let J := flockJSD (![α₀, 1 - α₀] : Fin 2 → ℝ) (![p₁, p₂] : Fin 2 → X → ℝ)
    let M₁ := seamScopedMask J thresh B₁ (B₁ ∪ B₂)
    let M₂ := seamScopedMask J thresh B₂ (B₁ ∪ B₂)
    0 < J ∧
    M₁ = B₁ ∧ M₂ = B₂ ∧
    totalShatter M₁ U₁ = 0 ∧ totalShatter M₂ U₂ = 0 ∧
    (∀ u ∈ U₁, splitMask M₁ u = [u]) ∧
    (∀ u ∈ U₂, splitMask M₂ u = [u]) ∧
    totalFragments M₂ U₂ = U₂.length ∧
    shatterKLPenalty M₂ U₂ p_int q_cut = 0 := by
  dsimp only
  obtain ⟨_, hjsd_eq, hjsd_pos⟩ := hub_fission_recovers_jsd hα0 hα1 hp₁ hp₂ hp₁1 hp₂1 hne
  have hJ_pos : 0 < flockJSD (![α₀, 1 - α₀] : Fin 2 → ℝ) (![p₁, p₂] : Fin 2 → X → ℝ) := by
    rw [← hjsd_eq]; exact hjsd_pos
  have hM₁ : seamScopedMask (flockJSD (![α₀, 1 - α₀] : Fin 2 → ℝ) (![p₁, p₂] : Fin 2 → X → ℝ))
      thresh B₁ (B₁ ∪ B₂) = B₁ := if_pos hthresh
  have hM₂ : seamScopedMask (flockJSD (![α₀, 1 - α₀] : Fin 2 → ℝ) (![p₁, p₂] : Fin 2 → X → ℝ))
      thresh B₂ (B₁ ∪ B₂) = B₂ := if_pos hthresh
  have hsh₁ : totalShatter B₁ U₁ = 0 := totalShatter_eq_zero_of_intact B₁ U₁ hU₁
  have hsh₂ : totalShatter B₂ U₂ = 0 := totalShatter_eq_zero_of_intact B₂ U₂ hU₂
  refine ⟨hJ_pos, hM₁, hM₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hM₁]; exact hsh₁
  · rw [hM₂]; exact hsh₂
  · intro u hu; rw [hM₁]; exact splitMask_eq_singleton_of_disjoint B₁ u (hU₁ u hu)
  · intro u hu; rw [hM₂]; exact splitMask_eq_singleton_of_disjoint B₂ u (hU₂ u hu)
  · rw [hM₂, totalFragments_eq, hsh₂, add_zero]
  · rw [hM₂]; unfold shatterKLPenalty; rw [hsh₂]; simp

/-- **Theorem 1.2 (`global_union_cut_strict_loss`):**
When a cross-stratum boundary symbol `c ∈ B₁ \ B₂` occurs inside an intact unit `u₀ ∈ U₂` of
stratum 2, applying the global union mask `B₁ ∪ B₂` (instead of the seam-JSD regime-scoped mask):
1. Strictly increases shatter count (`0 = totalShatter M_scoped U₂ < totalShatter (B₁ ∪ B₂) U₂`).
2. Strictly increases fragment count (`totalFragments M_scoped U₂ < totalFragments (B₁ ∪ B₂) U₂`)
   and shatters the intact unit `u₀` into at least 2 pieces (`2 ≤ (splitMask (B₁ ∪ B₂) u₀).length`).
3. Whenever false interior cuts reset continuation law from sharp `p_int` to distinct boundary prior
   `q_cut` (`p_int ≠ q_cut`), incurs strictly positive KL divergence `klDiv p_int q_cut > 0`
   (via `ReturnScales.hidden` / `klDiv_nonneg_and_eq_zero_iff`) and strictly positive shatter KL
   penalty `0 = shatterKLPenalty M_scoped U₂ < shatterKLPenalty (B₁ ∪ B₂) U₂`.
4. Strictly increases total coding cost over the seam-JSD regime-scoped `Solve` policy, both from
   interior shattering alone and when combined with the positive seam pooling JSD `J > 0`. -/
theorem global_union_cut_strict_loss [DecidableEq α] {X Y : Type*} [Fintype X] [Fintype Y]
    (B₁ B₂ : Finset α) (U₂ : List (List α))
    (hU₂ : ∀ u ∈ U₂, ∀ x ∈ u, x ∉ B₂)
    {u₀ : List α} {c : α} (hu₀ : u₀ ∈ U₂) (hcu : c ∈ u₀) (hcB₁ : c ∈ B₁) (_hcB₂ : c ∉ B₂)
    {α₀ thresh : ℝ} (hα0 : 0 < α₀) (hα1 : α₀ < 1)
    {p₁ p₂ : X → ℝ} (hp₁ : ∀ x, 0 < p₁ x) (hp₂ : ∀ x, 0 < p₂ x)
    (hp₁1 : ∑ x, p₁ x = 1) (hp₂1 : ∑ x, p₂ x = 1) (hne : p₁ ≠ p₂)
    (hthresh : thresh < flockJSD (![α₀, 1 - α₀] : Fin 2 → ℝ) (![p₁, p₂] : Fin 2 → X → ℝ))
    {p_int q_cut : Y → ℝ} (hpint : ∀ y, 0 < p_int y) (hqcut : ∀ y, 0 < q_cut y)
    (hpint1 : ∑ y, p_int y = 1) (hqcut1 : ∑ y, q_cut y = 1) (hcut_ne : p_int ≠ q_cut)
    (H_base : ℝ) :
    let J := flockJSD (![α₀, 1 - α₀] : Fin 2 → ℝ) (![p₁, p₂] : Fin 2 → X → ℝ)
    let M_scoped := seamScopedMask J thresh B₂ (B₁ ∪ B₂)
    let M_union := B₁ ∪ B₂
    totalShatter M_scoped U₂ = 0 ∧
    totalShatter M_scoped U₂ < totalShatter M_union U₂ ∧
    totalFragments M_scoped U₂ < totalFragments M_union U₂ ∧
    2 ≤ (splitMask M_union u₀).length ∧
    0 < klDiv p_int q_cut ∧
    shatterKLPenalty M_scoped U₂ p_int q_cut = 0 ∧
    0 < shatterKLPenalty M_union U₂ p_int q_cut ∧
    H_base + shatterKLPenalty M_scoped U₂ p_int q_cut <
      H_base + shatterKLPenalty M_union U₂ p_int q_cut ∧
    H_base + shatterKLPenalty M_scoped U₂ p_int q_cut <
      H_base + J + shatterKLPenalty M_union U₂ p_int q_cut := by
  dsimp only
  obtain ⟨_, hjsd_eq, hjsd_pos⟩ := hub_fission_recovers_jsd hα0 hα1 hp₁ hp₂ hp₁1 hp₂1 hne
  have hJ_pos : 0 < flockJSD (![α₀, 1 - α₀] : Fin 2 → ℝ) (![p₁, p₂] : Fin 2 → X → ℝ) := by
    rw [← hjsd_eq]; exact hjsd_pos
  have hM : seamScopedMask (flockJSD (![α₀, 1 - α₀] : Fin 2 → ℝ) (![p₁, p₂] : Fin 2 → X → ℝ))
      thresh B₂ (B₁ ∪ B₂) = B₂ := if_pos hthresh
  have hsh_sc : totalShatter B₂ U₂ = 0 := totalShatter_eq_zero_of_intact B₂ U₂ hU₂
  have hcU : c ∈ B₁ ∪ B₂ := Finset.mem_union_left B₂ hcB₁
  have hsh_un_pos : 0 < totalShatter (B₁ ∪ B₂) U₂ :=
    totalShatter_pos_of_mem (B₁ ∪ B₂) U₂ hu₀ hcu hcU
  have hu₀_sh : 0 < shatterCount (B₁ ∪ B₂) u₀ :=
    shatterCount_pos_of_mem (B₁ ∪ B₂) u₀ hcu hcU
  have hkl_pair := klDiv_nonneg_and_eq_zero_iff hpint hqcut hpint1 hqcut1
  have hkl_ne : klDiv p_int q_cut ≠ 0 := by
    intro hz
    exact hcut_ne (funext (hkl_pair.2.mp hz))
  have hkl_pos : 0 < klDiv p_int q_cut := lt_of_le_of_ne hkl_pair.1 (Ne.symm hkl_ne)
  have hpen_sc : shatterKLPenalty B₂ U₂ p_int q_cut = 0 := by
    unfold shatterKLPenalty; rw [hsh_sc]; simp
  have hpen_un_pos : 0 < shatterKLPenalty (B₁ ∪ B₂) U₂ p_int q_cut := by
    unfold shatterKLPenalty
    have hnat_pos : (0 : ℝ) < (totalShatter (B₁ ∪ B₂) U₂ : ℝ) := by exact_mod_cast hsh_un_pos
    exact mul_pos hnat_pos hkl_pos
  refine ⟨?_, ?_, ?_, ?_, hkl_pos, ?_, hpen_un_pos, ?_, ?_⟩
  · rw [hM]; exact hsh_sc
  · rw [hM, hsh_sc]; exact hsh_un_pos
  · rw [hM, totalFragments_eq, totalFragments_eq, hsh_sc]; omega
  · rw [splitMask_length]; omega
  · rw [hM]; exact hpen_sc
  · rw [hM, hpen_sc]; linarith
  · rw [hM, hpen_sc]; linarith

/-! ### Gauge Equivariance of Stratified Boundary Induction under Alphabet Bijections -/

lemma induceLocalMask_map_perm [DecidableEq α]
    (choosePos : List ℕ → Finset ℕ) (σ : Equiv.Perm α) (w : List α) :
    induceLocalMask choosePos (w.map σ) = (induceLocalMask choosePos w).map σ.toEmbedding := by
  unfold induceLocalMask
  rw [canonChart_map_perm]
  ext y
  simp only [Finset.mem_biUnion, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨i, hi, hy⟩
    rw [List.getElem?_map] at hy
    cases hget : w[i]? with
    | none => simp [hget] at hy
    | some a =>
        simp only [hget, Option.map_some, Finset.mem_singleton] at hy
        refine ⟨a, ⟨i, hi, ?_⟩, hy.symm⟩
        simp [hget]
  · rintro ⟨a, ⟨i, hi, ha⟩, rfl⟩
    refine ⟨i, hi, ?_⟩
    rw [List.getElem?_map]
    cases hget : w[i]? with
    | none => simp [hget] at ha
    | some b =>
        simp only [hget, Finset.mem_singleton] at ha
        subst ha
        simp

lemma splitMask_map_perm [DecidableEq α] (σ : Equiv.Perm α) (B : Finset α) (w : List α) :
    splitMask (B.map σ.toEmbedding) (w.map σ) = (splitMask B w).map (List.map σ) := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
      have hmem : σ x ∈ B.map σ.toEmbedding ↔ x ∈ B := by simp
      simp only [List.map_cons, splitMask, hmem, ih]
      split_ifs with h
      · rfl
      · cases splitMask B xs with
        | nil => rfl
        | cons hd tl => rfl

lemma shatterCount_map_perm [DecidableEq α] (σ : Equiv.Perm α) (B : Finset α) (u : List α) :
    shatterCount (B.map σ.toEmbedding) (u.map σ) = shatterCount B u := by
  unfold shatterCount
  rw [List.countP_map]
  congr 1
  funext x
  simp [Function.comp]

lemma totalShatter_map_perm [DecidableEq α] (σ : Equiv.Perm α) (B : Finset α) (U : List (List α)) :
    totalShatter (B.map σ.toEmbedding) (U.map (List.map σ)) = totalShatter B U := by
  unfold totalShatter
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun u _ => ?_
  exact shatterCount_map_perm σ B u

lemma klDiv_perm_invariant {X : Type*} [Fintype X] (τ : Equiv.Perm X) (p q : X → ℝ) :
    klDiv (p ∘ τ) (q ∘ τ) = klDiv p q := by
  unfold klDiv
  exact Equiv.sum_comp τ (fun x => p x * Real.log (p x / q x))

lemma flockJSD_perm_invariant {A X : Type*} [Fintype A] [Fintype X]
    (τ : Equiv.Perm X) (wt : A → ℝ) (p : A → X → ℝ) :
    flockJSD wt (fun a => p a ∘ τ) = flockJSD wt p := by
  unfold flockJSD flockMutualLoss
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  have hmean : flockMean wt (fun b => p b ∘ τ) = flockMean wt p ∘ τ := by
    funext x; rfl
  rw [hmean]
  exact klDiv_perm_invariant τ (p a) (flockMean wt p)

/-- **Theorem 1.3 (`stratified_boundary_perm_equivariant`):**
Permuting the symbol alphabet by any bijection `σ : Equiv.Perm α` (and outcome alphabet by any
bijection `τ : Equiv.Perm X`) commutes strictly with canonical local boundary-mask induction,
seam-JSD-keyed regime-scoped mask selection, mask splitting, and cross-stratum shatter counts. -/
theorem stratified_boundary_perm_equivariant [DecidableEq α] {A X : Type*} [Fintype A] [Fintype X]
    (choosePos : List ℕ → Finset ℕ) (σ : Equiv.Perm α) (τ : Equiv.Perm X)
    (wt : A → ℝ) (p : A → X → ℝ) (thresh : ℝ)
    (w₁ w₂ u : List α) (U₂ : List (List α)) :
    let B₁ := induceLocalMask choosePos w₁
    let B₂ := induceLocalMask choosePos w₂
    let B₁' := induceLocalMask choosePos (w₁.map σ)
    let B₂' := induceLocalMask choosePos (w₂.map σ)
    let J := flockJSD wt p
    let J' := flockJSD wt (fun a => p a ∘ τ)
    B₂' = B₂.map σ.toEmbedding ∧
    J' = J ∧
    seamScopedMask J' thresh B₂' (B₁' ∪ B₂') =
      (seamScopedMask J thresh B₂ (B₁ ∪ B₂)).map σ.toEmbedding ∧
    splitMask B₂' (u.map σ) = (splitMask B₂ u).map (List.map σ) ∧
    totalShatter B₂' (U₂.map (List.map σ)) = totalShatter B₂ U₂ := by
  dsimp only
  have hB₁ : induceLocalMask choosePos (w₁.map σ) =
      (induceLocalMask choosePos w₁).map σ.toEmbedding := induceLocalMask_map_perm choosePos σ w₁
  have hB₂ : induceLocalMask choosePos (w₂.map σ) =
      (induceLocalMask choosePos w₂).map σ.toEmbedding := induceLocalMask_map_perm choosePos σ w₂
  have hJ : flockJSD wt (fun a => p a ∘ τ) = flockJSD wt p := flockJSD_perm_invariant τ wt p
  refine ⟨hB₂, hJ, ?_, ?_, ?_⟩
  · unfold seamScopedMask
    rw [hJ, hB₁, hB₂, ← Finset.map_union]
    split_ifs <;> rfl
  · rw [hB₂]
    exact splitMask_map_perm σ (induceLocalMask choosePos w₂) u
  · rw [hB₂]
    exact totalShatter_map_perm σ (induceLocalMask choosePos w₂) U₂

/-- Concrete two-codec witness: Codec 1 uses `' '` as boundary (`B₁ = {' '}`), Codec 2 uses `'\n'`
(`B₂ = {'\n'}`), and stratum 2 contains intact unit `['a', ' ', 'b']`. Regime-scoped `B₂` inflicts
`0` shatters (1 fragment), whereas global union `B₁ ∪ B₂` inflicts `1` shatter (2 fragments). -/
theorem two_codec_shatter_witness :
    let B₁ : Finset Char := {' '}
    let B₂ : Finset Char := {'\n'}
    let U₂ : List (List Char) := [['a', ' ', 'b']]
    totalShatter B₂ U₂ = 0 ∧
    totalShatter (B₁ ∪ B₂) U₂ = 1 ∧
    totalFragments B₂ U₂ = 1 ∧
    totalFragments (B₁ ∪ B₂) U₂ = 2 := by
  decide

end StratifiedCutting

/-! ## Section 2. Causal Phase-Interference Confinement & Zero-Leakage `BoundaryDuality` -/

section PhaseConfinement

/-- Exact Gaussian-rational complex amplitude `re + i * im ∈ ℚ[i]`, matching the causal `H.0216`
superposition carrier and bridging `GaussianInt` (`TriadGauge` / `SmithChart`). -/
structure GaussianRat where
  re : ℚ
  im : ℚ
  deriving DecidableEq, Repr

namespace GaussianRat

def zero : GaussianRat := ⟨0, 0⟩

def add (a b : GaussianRat) : GaussianRat := ⟨a.re + b.re, a.im + b.im⟩

def neg (a : GaussianRat) : GaussianRat := ⟨-a.re, -a.im⟩

/-- Embed a Gaussian integer `g : GaussianInt` at rational scale `d : ℕ` into `GaussianRat`. -/
def ofGaussianInt (g : GaussianInt) (d : ℕ) : GaussianRat :=
  ⟨(g.re : ℚ) / (d : ℚ), (g.im : ℚ) / (d : ℚ)⟩

/-- Embedding `ℚ[i] → ℂ`. -/
def toComplex (z : GaussianRat) : ℂ :=
  (z.re : ℂ) + (z.im : ℂ) * Complex.I

/-- Exact rational squared modulus `|z|² = re² + im² ∈ ℚ`. -/
def normSqQ (z : GaussianRat) : ℚ :=
  z.re ^ 2 + z.im ^ 2

theorem normSqQ_nonneg (z : GaussianRat) : 0 ≤ z.normSqQ := by
  unfold normSqQ
  positivity

theorem normSqQ_eq_zero_iff (z : GaussianRat) : z.normSqQ = 0 ↔ z = zero := by
  unfold normSqQ zero
  constructor
  · intro h
    have hre : z.re = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
    have him : z.im = 0 := by nlinarith [sq_nonneg z.re, sq_nonneg z.im]
    cases z
    simp only at hre him
    simp [hre, him]
  · intro h
    rw [h]
    norm_num

theorem normSqQ_cast_eq_complex (z : GaussianRat) :
    (z.normSqQ : ℝ) = Complex.normSq z.toComplex := by
  unfold normSqQ toComplex
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ratCast_re, Complex.ratCast_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    sub_zero, add_zero, zero_add]
  push_cast
  ring

theorem ofGaussianInt_normSqQ (g : GaussianInt) {d : ℕ} (hd : d ≠ 0) :
    (ofGaussianInt g d).normSqQ = ((g.re ^ 2 + g.im ^ 2 : ℤ) : ℚ) / ((d : ℚ) ^ 2) := by
  unfold ofGaussianInt normSqQ
  have hdq : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd
  push_cast
  field_simp [hdq]

end GaussianRat

/-- Causal `H.0216` complex amplitude superposition across a finite family of routes `R`:
sums signed `ℚ[i]` amplitudes BEFORE squaring so opposing routes cancel identically to `0`. -/
def netPhaseAmp {R V : Type*} [Fintype R] (routes : R → V → GaussianRat) (p : V) : GaussianRat :=
  ⟨∑ r : R, (routes r p).re, ∑ r : R, (routes r p).im⟩

/-- Live phase-interference weight `w_phase(p) = |Z(p)|² ≥ 0`. -/
def phaseWeight {V : Type*} (Z : V → GaussianRat) (p : V) : ℝ :=
  ((Z p).normSqQ : ℝ)

theorem phaseWeight_eq_normSq {V : Type*} (Z : V → GaussianRat) (p : V) :
    phaseWeight Z p = Complex.normSq (Z p).toComplex :=
  GaussianRat.normSqQ_cast_eq_complex (Z p)

theorem phaseWeight_nonneg {V : Type*} (Z : V → GaussianRat) (p : V) :
    0 ≤ phaseWeight Z p := by
  unfold phaseWeight
  exact_mod_cast GaussianRat.normSqQ_nonneg (Z p)

theorem phaseWeight_eq_zero_iff {V : Type*} (Z : V → GaussianRat) (p : V) :
    phaseWeight Z p = 0 ↔ Z p = GaussianRat.zero := by
  unfold phaseWeight
  rw [Rat.cast_eq_zero]
  exact GaussianRat.normSqQ_eq_zero_iff (Z p)

/-- Destructive interference under causal superposition: two opposing equal routes `z` and `-z`
(`z ≠ 0`) cancel identically to `0` before squaring, whereas incoherent squared addition stays
strictly positive `2 |z|² > 0`. -/
theorem destructive_interference_vanishes {V : Type*} (z : V → GaussianRat) (p : V)
    (hz : z p ≠ GaussianRat.zero) :
    let routes : Fin 2 → V → GaussianRat := ![z, fun q => (z q).neg]
    netPhaseAmp routes p = GaussianRat.zero ∧
    phaseWeight (netPhaseAmp routes) p = 0 ∧
    0 < phaseWeight (routes 0) p + phaseWeight (routes 1) p := by
  dsimp only
  have hnet : netPhaseAmp (![z, fun q => (z q).neg] : Fin 2 → V → GaussianRat) p =
      GaussianRat.zero := by
    unfold netPhaseAmp GaussianRat.zero GaussianRat.neg
    simp [Fin.sum_univ_two]
  have hpw0 : phaseWeight (netPhaseAmp (![z, fun q => (z q).neg] : Fin 2 → V → GaussianRat)) p = 0 :=
    (phaseWeight_eq_zero_iff _ p).mpr hnet
  have hpos0 : 0 < phaseWeight z p := by
    have hnn := phaseWeight_nonneg z p
    have hne : phaseWeight z p ≠ 0 := fun h => hz ((phaseWeight_eq_zero_iff z p).mp h)
    exact lt_of_le_of_ne hnn (Ne.symm hne)
  have hpos1 : 0 ≤ phaseWeight (fun q => (z q).neg) p := phaseWeight_nonneg _ p
  exact ⟨hnet, hpw0, by simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; linarith⟩

/-- Bridge linking `LogChartEnclosure.gcLogScore` directly to `FiberedResonance.gcWeight`. -/
theorem exp_gcLogScore_eq_gcWeight {V G : Type*} [Fintype G]
    {P0 : V → ℝ} {Q : G → V → ℝ}
    (hP0 : ∀ p, 0 < P0 p) (hQ : ∀ g p, 0 < Q g p) (p : V) :
    Real.exp (gcLogScore P0 Q p) = gcWeight P0 Q p := by
  unfold gcLogScore gcWeight
  rw [Real.exp_add, Real.exp_log (hP0 p), Real.exp_sum]
  congr 1
  refine Finset.prod_congr rfl fun g _ => ?_
  rw [Real.exp_sub, Real.exp_log (hQ g p), Real.exp_log (hP0 p)]

/-- Unnormalized causal phase-confined grand-canonical resonance weight (`gc_w[p]`):
combines multiplicative `gcLogScore` resonance (`exp(gcLogScore P0 Q p)`) with causal
phase-interference weight `w_phase(p) = |Z(p)|²` and strict certified-ban zeroing (`p ∈ B → 0`). -/
def gcPhaseWeight {V G : Type*} [Fintype G] [DecidableEq V]
    (P0 : V → ℝ) (Q : G → V → ℝ) (Z : V → GaussianRat) (B : Finset V) (p : V) : ℝ :=
  if p ∈ B then 0 else Real.exp (gcLogScore P0 Q p) * phaseWeight Z p

/-- Partition sum `Z_phase = ∑ p, gcPhaseWeight P0 Q Z B p`. -/
def gcPhaseZ {V G : Type*} [Fintype V] [Fintype G] [DecidableEq V]
    (P0 : V → ℝ) (Q : G → V → ℝ) (Z : V → GaussianRat) (B : Finset V) : ℝ :=
  ∑ p : V, gcPhaseWeight P0 Q Z B p

/-- Strict zero-floor confined posterior operator (`p_out[p]`): normalizes `gcPhaseWeight` with
zero floor leakage (`gc_w[p] = 0 → p_out[p] = 0`). -/
def phaseConfinedLaw {V G : Type*} [Fintype V] [Fintype G] [DecidableEq V]
    (P0 : V → ℝ) (Q : G → V → ℝ) (Z : V → GaussianRat) (B : Finset V) (p : V) : ℝ :=
  gcPhaseWeight P0 Q Z B p / gcPhaseZ P0 Q Z B

/-- The exact set of confined-zero ports: certified-banned OR zero net phase amplitude. -/
def confinedZeroSet {V : Type*} [Fintype V] [DecidableEq V]
    (Z : V → GaussianRat) (B : Finset V) : Finset V :=
  Finset.univ.filter (fun p => p ∈ B ∨ Z p = GaussianRat.zero)

/-- Total variation distance `TV(p, q) = (1/2) ∑_x |p(x) - q(x)|` between two port laws. -/
def tvDist {V : Type*} [Fintype V] (p q : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : V, |p x - q x|

theorem tvDist_self {V : Type*} [Fintype V] (p : V → ℝ) :
    tvDist p p = 0 := by
  unfold tvDist
  simp

theorem tvDist_nonneg {V : Type*} [Fintype V] (p q : V → ℝ) :
    0 ≤ tvDist p q := by
  unfold tvDist
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => abs_nonneg _)

theorem tvDist_eq_zero_iff {V : Type*} [Fintype V] (p q : V → ℝ) :
    tvDist p q = 0 ↔ p = q := by
  unfold tvDist
  constructor
  · intro h
    have hsum : ∑ x : V, |p x - q x| = 0 := by linarith
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => abs_nonneg (p x - q x))).mp hsum
    funext x
    have hx := hall x (Finset.mem_univ x)
    exact sub_eq_zero.mp (abs_eq_zero.mp hx)
  · intro h
    subst h
    simp

theorem tvDist_pos_of_ne {V : Type*} [Fintype V] {p q : V → ℝ} (hne : p ≠ q) :
    0 < tvDist p q :=
  lt_of_le_of_ne (tvDist_nonneg p q) (fun h => hne ((tvDist_eq_zero_iff p q).mp h.symm))

/-- Zero-floor integer ANS probability tiling of wave `W > 0` across port alphabet `V` with
certified-zero / banned set `B`: retires the 1-cell escape floor on `B` (`w p = 0` for `p ∈ B`)
while keeping exact active-port tiling (`1 ≤ w p` for `p ∉ B`, pairwise disjoint arcs, `∑ w = W`). -/
structure ConfinedPortTiling (V : Type*) [Fintype V] [DecidableEq V] (W : ℕ) (B : Finset V) where
  lo : V → ℕ
  w : V → ℕ
  hzero : ∀ p ∈ B, w p = 0
  hpos : ∀ p, p ∉ B → 1 ≤ w p
  harc : ∀ p, lo p + w p ≤ W
  hsum : ∑ p, w p = W
  hdisj : ∀ p q, p ≠ q → p ∉ B → q ∉ B → lo p + w p ≤ lo q ∨ lo q + w q ≤ lo p

lemma gcPhaseWeight_nonneg {V G : Type*} [Fintype G] [DecidableEq V]
    (P0 : V → ℝ) (Q : G → V → ℝ) (Z : V → GaussianRat) (B : Finset V) (p : V) :
    0 ≤ gcPhaseWeight P0 Q Z B p := by
  unfold gcPhaseWeight
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (Real.exp_pos _).le (phaseWeight_nonneg Z p)

lemma gcPhaseWeight_eq_zero_iff {V G : Type*} [Fintype G] [DecidableEq V]
    (P0 : V → ℝ) (Q : G → V → ℝ) (Z : V → GaussianRat) (B : Finset V) (p : V) :
    gcPhaseWeight P0 Q Z B p = 0 ↔ p ∈ B ∨ Z p = GaussianRat.zero := by
  unfold gcPhaseWeight
  by_cases hB : p ∈ B
  · simp [hB]
  · rw [if_neg hB, mul_eq_zero]
    simp [hB, (Real.exp_pos _).ne', phaseWeight_eq_zero_iff]

lemma gcPhaseZ_pos_of_active {V G : Type*} [Fintype V] [Fintype G] [DecidableEq V]
    (P0 : V → ℝ) (Q : G → V → ℝ) (Z : V → GaussianRat) (B : Finset V)
    {p₀ : V} (hp₀B : p₀ ∉ B) (hp₀Z : Z p₀ ≠ GaussianRat.zero) :
    0 < gcPhaseZ P0 Q Z B := by
  unfold gcPhaseZ
  have hpos : 0 < gcPhaseWeight P0 Q Z B p₀ := by
    have hnn := gcPhaseWeight_nonneg P0 Q Z B p₀
    have hne : gcPhaseWeight P0 Q Z B p₀ ≠ 0 := by
      intro h
      rcases (gcPhaseWeight_eq_zero_iff P0 Q Z B p₀).mp h with hb | hz
      · exact hp₀B hb
      · exact hp₀Z hz
    exact lt_of_le_of_ne hnn (Ne.symm hne)
  exact lt_of_lt_of_le hpos
    (Finset.single_le_sum (fun q _ => gcPhaseWeight_nonneg P0 Q Z B q) (Finset.mem_univ p₀))

/-- **Theorem 2.1 (`phase_confined_zero_tunnel`):**
Under causal multiplicative `gcLogScore` resonance weighted by `w_phase(p) = |Z(p)|²` with strict
zero-floor preservation:
1. Strict zero-floor preservation: `gcPhaseWeight = 0 → phaseConfinedLaw = 0`.
2. Any certified-banned port `p ∈ B` OR port whose net complex phase amplitude vanishes (`Z p = 0`)
   receives strictly zero posterior probability (`phaseConfinedLaw = 0`).
3. Total posterior mass on `confinedZeroSet Z B` is identically `0`.
4. Whenever at least one active port survives (`p₀ ∉ B ∧ Z p₀ ≠ 0`), `phaseConfinedLaw` is a valid
   normalized probability distribution whose zero set is EXACTLY `{p | p ∈ B ∨ Z p = 0}`.
5. On any `ConfinedPortTiling V W B_eff` (`0 < W`), total forbidden ANS tiling mass is `0` and no
   carried phase residue `r` can land in a forbidden arc — strictly eliminating the `|B_eff| / W > 0`
   leakage of any 1-cell-floor `CoherentTransport.PortTiling` whenever `B_eff.Nonempty`. -/
theorem phase_confined_zero_tunnel {V G : Type*} [Fintype V] [Fintype G] [DecidableEq V]
    (P0 : V → ℝ) (Q : G → V → ℝ) (Z : V → GaussianRat) (B : Finset V)
    {p₀ : V} (hp₀B : p₀ ∉ B) (hp₀Z : Z p₀ ≠ GaussianRat.zero)
    {W : ℕ} (hW : 0 < W) (T : ConfinedPortTiling V W (confinedZeroSet Z B)) :
    let B_eff := confinedZeroSet Z B
    let law := phaseConfinedLaw P0 Q Z B
    (∀ p, gcPhaseWeight P0 Q Z B p = 0 → law p = 0) ∧
    (∀ p, p ∈ B ∨ Z p = GaussianRat.zero → law p = 0) ∧
    (∑ p ∈ B_eff, law p = 0) ∧
    (∀ p, 0 ≤ law p) ∧
    (∑ p : V, law p = 1) ∧
    (∀ p, law p = 0 ↔ p ∈ B ∨ Z p = GaussianRat.zero) ∧
    (∑ p ∈ B_eff, (T.w p : ℝ) / (W : ℝ) = 0) ∧
    (∀ p ∈ B_eff, ∀ r : ℕ, ¬ (T.lo p ≤ r ∧ r < T.lo p + T.w p)) ∧
    (B_eff.Nonempty → ∀ Q_floor : PortTiling V W, (∀ p ∈ B_eff, Q_floor.w p = 1) →
      ∑ p ∈ B_eff, (T.w p : ℝ) / (W : ℝ) < ∑ p ∈ B_eff, (Q_floor.w p : ℝ) / (W : ℝ)) := by
  dsimp only
  have hZpos : 0 < gcPhaseZ P0 Q Z B := gcPhaseZ_pos_of_active P0 Q Z B hp₀B hp₀Z
  have hzero_pres : ∀ p, gcPhaseWeight P0 Q Z B p = 0 → phaseConfinedLaw P0 Q Z B p = 0 := by
    intro p hw
    unfold phaseConfinedLaw
    rw [hw, zero_div]
  have hban_zero : ∀ p, p ∈ B ∨ Z p = GaussianRat.zero → phaseConfinedLaw P0 Q Z B p = 0 := by
    intro p hp
    exact hzero_pres p ((gcPhaseWeight_eq_zero_iff P0 Q Z B p).mpr hp)
  have hsum_zero : ∑ p ∈ confinedZeroSet Z B, phaseConfinedLaw P0 Q Z B p = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    exact hban_zero p (Finset.mem_filter.mp hp).2
  have hnn : ∀ p, 0 ≤ phaseConfinedLaw P0 Q Z B p := fun p =>
    div_nonneg (gcPhaseWeight_nonneg P0 Q Z B p) hZpos.le
  have hsum1 : ∑ p : V, phaseConfinedLaw P0 Q Z B p = 1 := by
    unfold phaseConfinedLaw
    rw [← Finset.sum_div]
    exact div_self hZpos.ne'
  have hiff : ∀ p, phaseConfinedLaw P0 Q Z B p = 0 ↔ p ∈ B ∨ Z p = GaussianRat.zero := by
    intro p
    unfold phaseConfinedLaw
    rw [div_eq_zero_iff, or_iff_left hZpos.ne']
    exact gcPhaseWeight_eq_zero_iff P0 Q Z B p
  have hTzero : ∑ p ∈ confinedZeroSet Z B, (T.w p : ℝ) / (W : ℝ) = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [T.hzero p hp]
    simp
  have hTnoarc : ∀ p ∈ confinedZeroSet Z B, ∀ r : ℕ, ¬ (T.lo p ≤ r ∧ r < T.lo p + T.w p) := by
    intro p hp r h
    rw [T.hzero p hp] at h
    omega
  refine ⟨hzero_pres, hban_zero, hsum_zero, hnn, hsum1, hiff, hTzero, hTnoarc, ?_⟩
  intro hne Q_floor hfloor
  have hbd := (band_gap_escape_and_duality hW Q_floor (confinedZeroSet Z B) hfloor).2.2.2.2
  rw [hTzero, hbd]
  have hcard : (0 : ℝ) < ((confinedZeroSet Z B).card : ℝ) := by exact_mod_cast hne.card_pos
  have hWr : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW
  exact div_pos hcard hWr

/-- **Theorem 2.2 (`phase_confined_boundary_duality`):**
Applying the identical coupled phase-confined operator `π = phaseConfinedLaw P0 Q Z B` on both
`say` (free emission) and `heed` (clamped reception) over a shared `ConfinedPortTiling`:
1. Preserves exact `say`/`heed` agreement: `tvDist π π = 0` (`TV = 0`), while any mismatched pair
   `π_say ≠ π_heed` incurs strictly positive `0 < tvDist π_say π_heed`.
2. Preserves exact two-sided `BoundaryDuality` (`crossPop ∘ crossPush = id`, `crossPush ∘ crossPop = id`,
   and unique port decodability from `x' % W`) on every active port `p ∉ confinedZeroSet Z B`.
3. Guarantees normalized active tiling `∑ p, T.w p / W = 1` with zero leakage on certified-zero
   ports (`∑ p ∈ B_eff, T.w p / W = 0`). -/
theorem phase_confined_boundary_duality {V G : Type*} [Fintype V] [Fintype G] [DecidableEq V]
    (P0 : V → ℝ) (Q : G → V → ℝ) (Z : V → GaussianRat) (B : Finset V)
    {p₀ : V} (hp₀B : p₀ ∉ B) (hp₀Z : Z p₀ ≠ GaussianRat.zero)
    {W : ℕ} (hW : 0 < W) (T : ConfinedPortTiling V W (confinedZeroSet Z B)) :
    let B_eff := confinedZeroSet Z B
    let π_say := phaseConfinedLaw P0 Q Z B
    let π_heed := phaseConfinedLaw P0 Q Z B
    tvDist π_say π_heed = 0 ∧
    (∀ π' : V → ℝ, π' ≠ π_heed → 0 < tvDist π' π_heed) ∧
    (∑ p : V, π_say p = 1) ∧
    (∑ p : V, (T.w p : ℝ) / (W : ℝ) = 1) ∧
    (∑ p ∈ B_eff, (T.w p : ℝ) / (W : ℝ) = 0) ∧
    (∀ p, p ∉ B_eff → ∀ x,
      BoundaryDuality.crossPop W (T.lo p) (T.w p)
        (BoundaryDuality.crossPush W (T.lo p) (T.w p) x) = x) ∧
    (∀ p, p ∉ B_eff → ∀ x', T.lo p ≤ x' % W → x' % W < T.lo p + T.w p →
      BoundaryDuality.crossPush W (T.lo p) (T.w p)
        (BoundaryDuality.crossPop W (T.lo p) (T.w p) x') = x') ∧
    (∀ p q, p ∉ B_eff → q ∉ B_eff → ∀ x y,
      BoundaryDuality.crossPush W (T.lo p) (T.w p) x % W =
        BoundaryDuality.crossPush W (T.lo q) (T.w q) y % W → p = q) := by
  dsimp only
  have hzt := phase_confined_zero_tunnel P0 Q Z B hp₀B hp₀Z hW T
  have hWr : (W : ℝ) ≠ 0 := by exact_mod_cast hW.ne'
  refine ⟨tvDist_self _, fun π' hne => tvDist_pos_of_ne hne, hzt.2.2.2.2.1, ?_, hzt.2.2.2.2.2.2.1,
    ?_, ?_, ?_⟩
  · rw [← Finset.sum_div]
    have hs : (∑ p : V, (T.w p : ℝ)) = (W : ℝ) := by exact_mod_cast T.hsum
    rw [hs, div_self hWr]
  · intro p hp x
    exact BoundaryDuality.pop_push_exact W (T.lo p) (T.w p) x (T.hpos p hp) (T.harc p)
  · intro p hp x' hlo hhi
    exact BoundaryDuality.push_pop_exact W (T.lo p) (T.w p) x' (T.hpos p hp) (T.harc p) hlo hhi
  · intro p q hp hq x y heq
    by_contra hpq
    have hap := BoundaryDuality.push_mod_in_arc W (T.lo p) (T.w p) x (T.hpos p hp) (T.harc p)
    have haq := BoundaryDuality.push_mod_in_arc W (T.lo q) (T.w q) y (T.hpos q hq) (T.harc q)
    rw [heq] at hap
    rcases T.hdisj p q hpq hp hq with h | h <;> omega

/-- **Theorem 2.3a (`phase_confined_perm_equivariant`):**
For ANY finite port alphabet `V` and ANY port bijection `σ : Equiv.Perm V`, the causal
phase-confined resonance operator commutes strictly with relabelling ports (both pushforward and
pullback forms), leaving the partition sum `gcPhaseZ` identically invariant. -/
theorem phase_confined_perm_equivariant {V G : Type*} [Fintype V] [Fintype G] [DecidableEq V]
    (σ : Equiv.Perm V)
    (P0 : V → ℝ) (Q : G → V → ℝ) (Z : V → GaussianRat) (B : Finset V) :
    (∀ p : V,
      gcPhaseWeight (P0 ∘ σ.symm) (fun g => Q g ∘ σ.symm) (Z ∘ σ.symm) (B.map σ.toEmbedding) (σ p) =
        gcPhaseWeight P0 Q Z B p) ∧
    gcPhaseZ (P0 ∘ σ.symm) (fun g => Q g ∘ σ.symm) (Z ∘ σ.symm) (B.map σ.toEmbedding) =
      gcPhaseZ P0 Q Z B ∧
    (∀ p : V,
      phaseConfinedLaw (P0 ∘ σ.symm) (fun g => Q g ∘ σ.symm) (Z ∘ σ.symm) (B.map σ.toEmbedding) (σ p) =
        phaseConfinedLaw P0 Q Z B p) ∧
    (∀ p : V,
      phaseConfinedLaw (P0 ∘ σ) (fun g => Q g ∘ σ) (Z ∘ σ) (B.map σ.symm.toEmbedding) p =
        phaseConfinedLaw P0 Q Z B (σ p)) := by
  have hwt : ∀ p : V,
      gcPhaseWeight (P0 ∘ σ.symm) (fun g => Q g ∘ σ.symm) (Z ∘ σ.symm) (B.map σ.toEmbedding) (σ p) =
        gcPhaseWeight P0 Q Z B p := by
    intro p
    have hmem : σ p ∈ B.map σ.toEmbedding ↔ p ∈ B := by simp
    have hscore : gcLogScore (P0 ∘ σ.symm) (fun g => Q g ∘ σ.symm) (σ p) = gcLogScore P0 Q p := by
      unfold gcLogScore
      simp [Function.comp]
    have hpw : phaseWeight (Z ∘ σ.symm) (σ p) = phaseWeight Z p := by
      unfold phaseWeight
      simp [Function.comp]
    unfold gcPhaseWeight
    simp only [hmem, hscore, hpw]
  have hZ : gcPhaseZ (P0 ∘ σ.symm) (fun g => Q g ∘ σ.symm) (Z ∘ σ.symm) (B.map σ.toEmbedding) =
      gcPhaseZ P0 Q Z B := by
    unfold gcPhaseZ
    rw [← Equiv.sum_comp σ]
    exact Finset.sum_congr rfl fun p _ => hwt p
  have hpush : ∀ p : V,
      phaseConfinedLaw (P0 ∘ σ.symm) (fun g => Q g ∘ σ.symm) (Z ∘ σ.symm) (B.map σ.toEmbedding) (σ p) =
        phaseConfinedLaw P0 Q Z B p := by
    intro p
    unfold phaseConfinedLaw
    rw [hwt p, hZ]
  have hpull : ∀ p : V,
      phaseConfinedLaw (P0 ∘ σ) (fun g => Q g ∘ σ) (Z ∘ σ) (B.map σ.symm.toEmbedding) p =
        phaseConfinedLaw P0 Q Z B (σ p) := by
    intro p
    have hwt' : ∀ q : V,
        gcPhaseWeight (P0 ∘ σ) (fun g => Q g ∘ σ) (Z ∘ σ) (B.map σ.symm.toEmbedding) q =
          gcPhaseWeight P0 Q Z B (σ q) := by
      intro q
      have hmem : q ∈ B.map σ.symm.toEmbedding ↔ σ q ∈ B := by
        simp only [Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨b, hb, rfl⟩; simpa using hb
        · intro h; exact ⟨σ q, h, σ.symm_apply_apply q⟩
      unfold gcPhaseWeight gcLogScore phaseWeight
      simp only [hmem, Function.comp]
    have hZ' : gcPhaseZ (P0 ∘ σ) (fun g => Q g ∘ σ) (Z ∘ σ) (B.map σ.symm.toEmbedding) =
        gcPhaseZ P0 Q Z B := by
      unfold gcPhaseZ
      calc ∑ q : V, gcPhaseWeight (P0 ∘ σ) (fun g => Q g ∘ σ) (Z ∘ σ) (B.map σ.symm.toEmbedding) q
          = ∑ q : V, gcPhaseWeight P0 Q Z B (σ q) := Finset.sum_congr rfl fun q _ => hwt' q
        _ = ∑ q : V, gcPhaseWeight P0 Q Z B q := Equiv.sum_comp σ _
    unfold phaseConfinedLaw
    rw [hwt' p, hZ']
  exact ⟨hwt, hZ, hpush, hpull⟩

/-- **Theorem 2.3b (`phase_confined_s256_equivariant`):**
Full `S_256` (`Equiv.Perm (Fin 256)`) byte-alphabet equivariance of the causal phase-confined
resonance operator: relabelling the 256 byte ports by any bijection commutes strictly with
`phaseConfinedLaw` and leaves `gcPhaseZ` identically invariant. -/
theorem phase_confined_s256_equivariant {G : Type*} [Fintype G]
    (σ : Equiv.Perm (Fin 256))
    (P0 : Fin 256 → ℝ) (Q : G → Fin 256 → ℝ) (Z : Fin 256 → GaussianRat) (B : Finset (Fin 256)) :
    gcPhaseZ (P0 ∘ σ.symm) (fun g => Q g ∘ σ.symm) (Z ∘ σ.symm) (B.map σ.toEmbedding) =
      gcPhaseZ P0 Q Z B ∧
    (∀ p : Fin 256,
      phaseConfinedLaw (P0 ∘ σ.symm) (fun g => Q g ∘ σ.symm) (Z ∘ σ.symm) (B.map σ.toEmbedding) (σ p) =
        phaseConfinedLaw P0 Q Z B p) ∧
    (∀ p : Fin 256,
      phaseConfinedLaw (P0 ∘ σ) (fun g => Q g ∘ σ) (Z ∘ σ) (B.map σ.symm.toEmbedding) p =
        phaseConfinedLaw P0 Q Z B (σ p)) := by
  have h := phase_confined_perm_equivariant σ P0 Q Z B
  exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

end PhaseConfinement

/-! ## Section 3. Stratified Reservoir Bounded Recall vs. FIFO Window Amnesia -/

section StratifiedReservoir

/-- Contiguous multi-stratum stream concatenating stratum blocks `0, 1, ..., M - 1` in order,
tagging each observation with its originating stratum index `s : Fin M`. -/
def stratumStream {M : ℕ} {α : Type*} (blocks : Fin M → List α) : List (Fin M × α) :=
  (List.finRange M).flatMap (fun s => (blocks s).map (fun x => (s, x)))

/-- Pure FIFO trailing window retaining only the most recent `W` observations of stream `xs`. -/
def fifoWindow {β : Type*} (W : ℕ) (xs : List β) : List β :=
  xs.drop (xs.length - W)

/-- Stratified reservoir of total capacity `W` allocating balanced per-stratum quota `⌊W / M⌋`
to each of the `M` detected strata. -/
def stratifiedReservoir {M : ℕ} {α : Type*} (W : ℕ) (blocks : Fin M → List α) :
    List (Fin M × α) :=
  (List.finRange M).flatMap (fun s => ((blocks s).take (W / M)).map (fun x => (s, x)))

/-- Number of observations from stratum `s` retained in archive `arch`. -/
def retainedCount {M : ℕ} {α : Type*} (s : Fin M) (arch : List (Fin M × α)) : ℕ :=
  arch.countP (fun p => p.1 == s)

/-- Per-stratum recall fraction `retainedCount s arch / |blocks s|`. -/
def stratumRecall {M : ℕ} {α : Type*} (blocks : Fin M → List α)
    (arch : List (Fin M × α)) (s : Fin M) : ℝ :=
  (retainedCount s arch : ℝ) / ((blocks s).length : ℝ)

/-- Per-stratum recall loss `1 - stratumRecall blocks arch s`. -/
def recallLoss {M : ℕ} {α : Type*} (blocks : Fin M → List α)
    (arch : List (Fin M × α)) (s : Fin M) : ℝ :=
  1 - stratumRecall blocks arch s

/-- Worst-case stratum recall `min_s stratumRecall blocks arch s` across all `M > 0` strata. -/
def worstStratumRecall {M : ℕ} [NeZero M] {α : Type*} (blocks : Fin M → List α)
    (arch : List (Fin M × α)) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (stratumRecall blocks arch)

/-- Number of strata with strictly positive retained support in archive `arch`. -/
def coveredStrataCount {M : ℕ} {α : Type*} (arch : List (Fin M × α)) : ℕ :=
  (Finset.univ.filter (fun s : Fin M => 0 < retainedCount s arch)).card

private lemma finRange_split_last {M : ℕ} (hM : 0 < M) :
    List.finRange M =
      (List.finRange (M - 1)).map (fun i => (⟨i.val, by omega⟩ : Fin M)) ++
        [(⟨M - 1, by omega⟩ : Fin M)] := by
  refine List.ext_getElem ?_ ?_
  · simp; omega
  · intro i hi1 hi2
    simp only [List.getElem_finRange]
    by_cases hlt : i < M - 1
    · have hlen : i < ((List.finRange (M - 1)).map (fun j => (⟨j.val, by omega⟩ : Fin M))).length := by
        simpa using hlt
      rw [List.getElem_append_left hlen]
      simp
    · have heq : i = M - 1 := by
        simp only [List.length_finRange] at hi1
        omega
      have hlen : ((List.finRange (M - 1)).map (fun j => (⟨j.val, by omega⟩ : Fin M))).length ≤ i := by
        simp; omega
      rw [List.getElem_append_right hlen]
      simp [heq]

private lemma length_flatMap_finRange {M : ℕ} {β : Type*} (f : Fin M → List β) :
    ((List.finRange M).flatMap f).length = ∑ s : Fin M, (f s).length := by
  rw [List.length_flatMap]
  have hsum : (((List.finRange M).map (fun s => (f s).length)).sum) =
      ∑ s ∈ (List.finRange M).toFinset, (f s).length := by
    rw [List.sum_toFinset _ (List.nodup_finRange M)]
  rw [hsum]
  congr 1
  ext s
  simp

private lemma retainedCount_flatMap_tagged {M : ℕ} {α : Type*} (f : Fin M → List α) (s : Fin M) :
    retainedCount s ((List.finRange M).flatMap (fun t => (f t).map (fun x => (t, x)))) =
      (f s).length := by
  unfold retainedCount
  rw [List.countP_flatMap]
  have hterm : ∀ t : Fin M,
      ((f t).map (fun x => (t, x))).countP (fun p => p.1 == s) =
        if t = s then (f t).length else 0 := by
    intro t
    rw [List.countP_map]
    by_cases hts : t = s
    · subst hts
      simp [Function.comp]
    · simp [hts]
  have hmap :
      (List.finRange M).map ((List.countP (fun p : Fin M × α => p.1 == s)) ∘
          fun t => (f t).map (fun x => (t, x))) =
        (List.finRange M).map (fun t => if t = s then (f t).length else 0) :=
    List.map_congr_left fun t _ => hterm t
  rw [hmap]
  have hsum : ((List.finRange M).map (fun t => if t = s then (f t).length else 0)).sum =
      ∑ t ∈ (List.finRange M).toFinset, (if t = s then (f t).length else 0) := by
    rw [List.sum_toFinset _ (List.nodup_finRange M)]
  rw [hsum]
  have hfin : (List.finRange M).toFinset = Finset.univ := by
    ext t; simp
  rw [hfin, Finset.sum_ite_eq']
  simp

theorem stratumStream_length {M : ℕ} {α : Type*} (blocks : Fin M → List α) :
    (stratumStream blocks).length = ∑ s : Fin M, (blocks s).length := by
  unfold stratumStream
  rw [length_flatMap_finRange]
  exact Finset.sum_congr rfl fun s _ => List.length_map _

/-- **Theorem 3.1 (`fifo_window_total_amnesia`):**
On a contiguous multi-stratum stream of `M ≥ 2` nonempty strata where the final stratum has length
`≥ W`:
1. Total stream length strictly exceeds archive capacity `W`, and the FIFO trailing window has
   exact length `W`.
2. Every earlier stratum `s` (`s.val < M - 1`, i.e., `s ≠ lastIdx`) retains `0` observations in the
   FIFO window (`retainedCount = 0`, `stratumRecall = 0`, `recallLoss = 1` — total amnesia).
3. Combined retained observations across all `M - 1` earlier strata equal `0`.
4. Worst-case stratum recall collapses identically to `0`, and at most `1` of the `M` strata is
   covered (`coveredStrataCount ≤ 1 < M`). -/
theorem fifo_window_total_amnesia {M : ℕ} {α : Type*} (hM : 2 ≤ M) (W : ℕ)
    (blocks : Fin M → List α)
    (hne : ∀ s : Fin M, 0 < (blocks s).length)
    (hlast : W ≤ (blocks ⟨M - 1, by omega⟩).length) :
    have : NeZero M := ⟨by omega⟩
    let lastIdx : Fin M := ⟨M - 1, by omega⟩
    let win := fifoWindow W (stratumStream blocks)
    W < (stratumStream blocks).length ∧
    win.length = W ∧
    (∀ s : Fin M, s ≠ lastIdx →
      retainedCount s win = 0 ∧
      stratumRecall blocks win s = 0 ∧
      recallLoss blocks win s = 1) ∧
    (∑ s ∈ Finset.univ.erase lastIdx, retainedCount s win = 0) ∧
    worstStratumRecall blocks win = 0 ∧
    coveredStrataCount win ≤ 1 ∧ coveredStrataCount win < M := by
  have : NeZero M := ⟨by omega⟩
  dsimp only
  set lastIdx : Fin M := ⟨M - 1, by omega⟩
  set firstIdx : Fin M := ⟨0, by omega⟩
  have hfirst_ne : firstIdx ≠ lastIdx := by
    intro h
    have hv := congrArg Fin.val h
    simp only [firstIdx, lastIdx] at hv
    omega
  have hMpos : 0 < M := by omega
  have hlen_gt : W < (stratumStream blocks).length := by
    rw [stratumStream_length]
    have hsub : ({firstIdx, lastIdx} : Finset (Fin M)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset hsub (f := fun s : Fin M => (blocks s).length)
    rw [Finset.sum_pair hfirst_ne] at hle
    have hf := hne firstIdx
    omega
  have hwin_len : (fifoWindow W (stratumStream blocks)).length = W := by
    unfold fifoWindow
    rw [List.length_drop]
    omega
  -- Split stratumStream into prefix (all strata < M - 1) ++ lastBlock
  let pref : List (Fin M × α) :=
    ((List.finRange (M - 1)).map (fun i => (⟨i.val, by omega⟩ : Fin M))).flatMap
      (fun s => (blocks s).map (fun x => (s, x)))
  let lastBlk : List (Fin M × α) := (blocks lastIdx).map (fun x => (lastIdx, x))
  have hsplit : stratumStream blocks = pref ++ lastBlk := by
    unfold stratumStream
    rw [finRange_split_last hMpos, List.flatMap_append]
    simp [pref, lastBlk, lastIdx]
  have hlastBlk_len : lastBlk.length = (blocks lastIdx).length := List.length_map _
  have hwin_eq : fifoWindow W (stratumStream blocks) = lastBlk.drop (lastBlk.length - W) := by
    unfold fifoWindow
    rw [hsplit, List.length_append, List.drop_append]
    have hge : pref.length ≤ pref.length + lastBlk.length - W := by omega
    rw [List.drop_eq_nil_of_le hge, List.nil_append]
    congr 1
    omega
  have hall_last : ∀ p ∈ fifoWindow W (stratumStream blocks), p.1 = lastIdx := by
    intro p hp
    rw [hwin_eq] at hp
    have hmem : p ∈ lastBlk := List.mem_of_mem_drop hp
    rcases List.mem_map.mp hmem with ⟨x, _, rfl⟩
    rfl
  have hzero_earlier : ∀ s : Fin M, s ≠ lastIdx →
      retainedCount s (fifoWindow W (stratumStream blocks)) = 0 ∧
      stratumRecall blocks (fifoWindow W (stratumStream blocks)) s = 0 ∧
      recallLoss blocks (fifoWindow W (stratumStream blocks)) s = 1 := by
    intro s hs
    have hcnt : retainedCount s (fifoWindow W (stratumStream blocks)) = 0 := by
      unfold retainedCount
      rw [List.countP_eq_zero]
      intro p hp
      simp only [beq_iff_eq]
      rw [hall_last p hp]
      exact hs.symm
    have hrec : stratumRecall blocks (fifoWindow W (stratumStream blocks)) s = 0 := by
      unfold stratumRecall
      rw [hcnt]
      simp
    have hloss : recallLoss blocks (fifoWindow W (stratumStream blocks)) s = 1 := by
      unfold recallLoss
      rw [hrec, sub_zero]
    exact ⟨hcnt, hrec, hloss⟩
  have hsum_earlier :
      ∑ s ∈ Finset.univ.erase lastIdx, retainedCount s (fifoWindow W (stratumStream blocks)) = 0 := by
    refine Finset.sum_eq_zero fun s hs => ?_
    exact (hzero_earlier s (Finset.ne_of_mem_erase hs)).1
  have hworst : worstStratumRecall blocks (fifoWindow W (stratumStream blocks)) = 0 := by
    unfold worstStratumRecall
    apply le_antisymm
    · calc Finset.univ.inf' Finset.univ_nonempty
              (stratumRecall blocks (fifoWindow W (stratumStream blocks)))
          ≤ stratumRecall blocks (fifoWindow W (stratumStream blocks)) firstIdx :=
            Finset.inf'_le _ (Finset.mem_univ firstIdx)
        _ = 0 := (hzero_earlier firstIdx hfirst_ne).2.1
    · rw [Finset.le_inf'_iff]
      intro s _
      unfold stratumRecall
      positivity
  have hcov_le : coveredStrataCount (fifoWindow W (stratumStream blocks)) ≤ 1 := by
    unfold coveredStrataCount
    have hsub : Finset.univ.filter
        (fun s : Fin M => 0 < retainedCount s (fifoWindow W (stratumStream blocks))) ⊆ {lastIdx} := by
      intro s hs
      have hpos := (Finset.mem_filter.mp hs).2
      rw [Finset.mem_singleton]
      by_contra hne_last
      have hz := (hzero_earlier s hne_last).1
      omega
    calc (Finset.univ.filter
            (fun s : Fin M => 0 < retainedCount s (fifoWindow W (stratumStream blocks)))).card
        ≤ ({lastIdx} : Finset (Fin M)).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton lastIdx
  exact ⟨hlen_gt, hwin_len, hzero_earlier, hsum_earlier, hworst, hcov_le, by omega⟩

/-- **Theorem 3.2 (`stratified_reservoir_bounded_loss`):**
Under the same multi-stratum stream (`2 ≤ M`, `M ≤ W` so per-stratum quota `⌊W / M⌋ ≥ 1`,
all strata nonempty with upper length bound `L_max > 0`, and final stratum length `≥ W`),
the stratified reservoir `stratifiedReservoir W blocks`:
1. Strictly obeys fixed total archive capacity: `res.length ≤ W`.
2. Retains exact balanced support `min |blocks s| (W / M) ≥ 1` for EVERY stratum `s : Fin M`.
3. Covers 100% of strata (`coveredStrataCount res = M`).
4. Guarantees strictly positive per-stratum recall bounded below by `min 1 ((W / M) / L_max) > 0`
   and recall loss strictly bounded below `1` for every stratum `s : Fin M`.
5. Strictly dominates pure FIFO in worst-case stratum recall (`0 = worst(FIFO) < worst(reservoir)`). -/
theorem stratified_reservoir_bounded_loss {M : ℕ} {α : Type*} (hM : 2 ≤ M) {W L_max : ℕ}
    (hMW : M ≤ W) (hLmax_pos : 0 < L_max)
    (blocks : Fin M → List α)
    (hne : ∀ s : Fin M, 0 < (blocks s).length)
    (hbound : ∀ s : Fin M, (blocks s).length ≤ L_max)
    (hlast : W ≤ (blocks ⟨M - 1, by omega⟩).length) :
    have : NeZero M := ⟨by omega⟩
    let res := stratifiedReservoir W blocks
    let win := fifoWindow W (stratumStream blocks)
    res.length ≤ W ∧
    (∀ s : Fin M, retainedCount s res = min (blocks s).length (W / M)) ∧
    (∀ s : Fin M, 1 ≤ retainedCount s res) ∧
    coveredStrataCount res = M ∧
    (∀ s : Fin M,
      min (1 : ℝ) (((W / M : ℕ) : ℝ) / (L_max : ℝ)) ≤ stratumRecall blocks res s ∧
      0 < stratumRecall blocks res s ∧
      recallLoss blocks res s ≤ 1 - min (1 : ℝ) (((W / M : ℕ) : ℝ) / (L_max : ℝ)) ∧
      recallLoss blocks res s < 1) ∧
    worstStratumRecall blocks win = 0 ∧
    0 < worstStratumRecall blocks res ∧
    worstStratumRecall blocks win < worstStratumRecall blocks res := by
  have : NeZero M := ⟨by omega⟩
  dsimp only
  have hMpos : 0 < M := by omega
  have hq_pos : 1 ≤ W / M := (Nat.le_div_iff_mul_le hMpos).mpr (by omega)
  have hcap : (stratifiedReservoir W blocks).length ≤ W := by
    unfold stratifiedReservoir
    rw [length_flatMap_finRange]
    calc ∑ s : Fin M, (((blocks s).take (W / M)).map (fun x => (s, x))).length
        = ∑ s : Fin M, min (W / M) (blocks s).length := by
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [List.length_map, List.length_take]
      _ ≤ ∑ _s : Fin M, (W / M) := Finset.sum_le_sum fun s _ => Nat.min_le_left _ _
      _ = M * (W / M) := by simp
      _ ≤ W := Nat.mul_div_le W M
  have hret : ∀ s : Fin M,
      retainedCount s (stratifiedReservoir W blocks) = min (blocks s).length (W / M) := by
    intro s
    unfold stratifiedReservoir
    rw [retainedCount_flatMap_tagged (fun t => (blocks t).take (W / M)) s, List.length_take,
      Nat.min_comm]
  have hret_pos : ∀ s : Fin M, 1 ≤ retainedCount s (stratifiedReservoir W blocks) := by
    intro s
    rw [hret s]
    exact le_min (hne s) hq_pos
  have hcov : coveredStrataCount (stratifiedReservoir W blocks) = M := by
    unfold coveredStrataCount
    have heq : Finset.univ.filter
        (fun s : Fin M => 0 < retainedCount s (stratifiedReservoir W blocks)) = Finset.univ := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have h1 := hret_pos s
      omega
    rw [heq, Finset.card_univ, Fintype.card_fin]
  have hrec_bounds : ∀ s : Fin M,
      min (1 : ℝ) (((W / M : ℕ) : ℝ) / (L_max : ℝ)) ≤
        stratumRecall blocks (stratifiedReservoir W blocks) s ∧
      0 < stratumRecall blocks (stratifiedReservoir W blocks) s ∧
      recallLoss blocks (stratifiedReservoir W blocks) s ≤
        1 - min (1 : ℝ) (((W / M : ℕ) : ℝ) / (L_max : ℝ)) ∧
      recallLoss blocks (stratifiedReservoir W blocks) s < 1 := by
    intro s
    have hLs_pos : (0 : ℝ) < ((blocks s).length : ℝ) := by exact_mod_cast hne s
    have hLs_le : ((blocks s).length : ℝ) ≤ (L_max : ℝ) := by exact_mod_cast hbound s
    have hLmax_r : (0 : ℝ) < (L_max : ℝ) := by exact_mod_cast hLmax_pos
    have hq_r : (0 : ℝ) < ((W / M : ℕ) : ℝ) := by exact_mod_cast hq_pos
    have hrec_eq : stratumRecall blocks (stratifiedReservoir W blocks) s =
        min ((blocks s).length : ℝ) ((W / M : ℕ) : ℝ) / ((blocks s).length : ℝ) := by
      unfold stratumRecall
      rw [hret s, Nat.cast_min]
    have hlb : min (1 : ℝ) (((W / M : ℕ) : ℝ) / (L_max : ℝ)) ≤
        stratumRecall blocks (stratifiedReservoir W blocks) s := by
      rw [hrec_eq]
      by_cases hcmp : (blocks s).length ≤ W / M
      · have hmin : min ((blocks s).length : ℝ) ((W / M : ℕ) : ℝ) = ((blocks s).length : ℝ) :=
          min_eq_left (by exact_mod_cast hcmp)
        rw [hmin, div_self hLs_pos.ne']
        exact min_le_left _ _
      · have hmin : min ((blocks s).length : ℝ) ((W / M : ℕ) : ℝ) = ((W / M : ℕ) : ℝ) :=
          min_eq_right (by exact_mod_cast Nat.le_of_not_ge hcmp)
        rw [hmin]
        calc min (1 : ℝ) (((W / M : ℕ) : ℝ) / (L_max : ℝ))
            ≤ ((W / M : ℕ) : ℝ) / (L_max : ℝ) := min_le_right _ _
          _ ≤ ((W / M : ℕ) : ℝ) / ((blocks s).length : ℝ) :=
              div_le_div_of_nonneg_left hq_r.le hLs_pos hLs_le
    have hlb_pos : 0 < min (1 : ℝ) (((W / M : ℕ) : ℝ) / (L_max : ℝ)) :=
      lt_min zero_lt_one (div_pos hq_r hLmax_r)
    have hrec_pos : 0 < stratumRecall blocks (stratifiedReservoir W blocks) s :=
      lt_of_lt_of_le hlb_pos hlb
    have hloss_le : recallLoss blocks (stratifiedReservoir W blocks) s ≤
        1 - min (1 : ℝ) (((W / M : ℕ) : ℝ) / (L_max : ℝ)) := by
      unfold recallLoss; linarith
    have hloss_lt : recallLoss blocks (stratifiedReservoir W blocks) s < 1 := by
      unfold recallLoss; linarith
    exact ⟨hlb, hrec_pos, hloss_le, hloss_lt⟩
  have hfifo_worst : worstStratumRecall blocks (fifoWindow W (stratumStream blocks)) = 0 :=
    (fifo_window_total_amnesia hM W blocks hne hlast).2.2.2.2.1
  have hres_worst_pos : 0 < worstStratumRecall blocks (stratifiedReservoir W blocks) := by
    unfold worstStratumRecall
    rw [Finset.lt_inf'_iff]
    intro s _
    exact (hrec_bounds s).2.1
  exact ⟨hcap, hret, hret_pos, hcov, hrec_bounds, hfifo_worst, hres_worst_pos, by linarith⟩

end StratifiedReservoir

/-! ## Section 4. Carry-Witness Precedence -/

section CarryWitnessPrecedence

/-- Non-modular ordinary positional addition (`mod 0`). -/
def positionalAdd (a b : ℕ) : ℕ := a + b

/-- Modular wrap-around addition modulo `m`. -/
def modularAdd (m a b : ℕ) : ℕ := (a + b) % m

/-- Empirical misprediction count of predictor `pred` against ground-truth law `truth` on finite
pair dataset `T`. -/
def mispredictionCount (pred truth : ℕ → ℕ → ℕ) (T : Finset (ℕ × ℕ)) : ℕ :=
  (T.filter (fun p => pred p.1 p.2 ≠ truth p.1 p.2)).card

/-- Deferred carry-witness lock policy: waits for a carry witness `(a, b, y_obs)` with `m ≤ a + b`
before locking between `modularAdd m` and `positionalAdd` (`mod 0`). -/
def deferredCarryLock (m : ℕ) (witness : Option (ℕ × ℕ × ℕ)) : ℕ → ℕ → ℕ :=
  match witness with
  | none => positionalAdd
  | some (a, b, y) => if y = (a + b) % m then modularAdd m else positionalAdd

/-- **Theorem 4.1 (`carry_indistinguishable_below_base`):**
Over any modulus `m ≥ 2`:
1. On every pair `(a, b) ∈ ℕ²` with `a + b < m`, ordinary positional addition and modular addition
   are identically equal: `a + b = (a + b) % m`.
2. On every finite observation dataset `S` with `∀ p ∈ S, p.1 + p.2 < m`, `positionalAdd` and
   `modularAdd m` have zero mutual mispredictions (strictly indistinguishable without a carry).
3. Bridging `Holonics.Foundation.CarryTower`: for any 1-digit base-`m` words `w, w' : Fin 1 → Fin m`
   with `value m w + value m w' < m`, the top carry `carry m w w' 1` equals `0` and
   `value m (addCarry m w w') = value m w + value m w'`. -/
theorem carry_indistinguishable_below_base {m : ℕ} (hm : 2 ≤ m) :
    have : NeZero m := ⟨by omega⟩
    (∀ a b : ℕ, a + b < m → positionalAdd a b = modularAdd m a b) ∧
    (∀ S : Finset (ℕ × ℕ), (∀ p ∈ S, p.1 + p.2 < m) →
      mispredictionCount positionalAdd (modularAdd m) S = 0 ∧
      mispredictionCount (modularAdd m) positionalAdd S = 0) ∧
    (∀ w w' : Fin 1 → Fin m, value m w + value m w' < m →
      carry m w w' 1 = 0 ∧ value m (addCarry m w w') = value m w + value m w') := by
  have : NeZero m := ⟨by omega⟩
  have hpt : ∀ a b : ℕ, a + b < m → positionalAdd a b = modularAdd m a b := by
    intro a b hlt
    unfold positionalAdd modularAdd
    exact (Nat.mod_eq_of_lt hlt).symm
  refine ⟨hpt, ?_, ?_⟩
  · intro S hS
    constructor
    · unfold mispredictionCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p hp
      simp [hpt p.1 p.2 (hS p hp)]
    · unfold mispredictionCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p hp
      simp [(hpt p.1 p.2 (hS p hp)).symm]
  · intro w w' hlt
    have hcar : carry m w w' 1 = 0 := by
      rw [topCarry_eq m w w', pow_one]
      exact Nat.div_eq_of_lt hlt
    have hval : value m (addCarry m w w') = value m w + value m w' := by
      rw [value_addCarry_eq_mod m w w', pow_one]
      exact Nat.mod_eq_of_lt hlt
    exact ⟨hcar, hval⟩

/-- **Theorem 4.2 (`carry_witness_separates_mod`):**
Over any modulus `m ≥ 2`:
1. Every single-carry witness `(a, b)` with `m ≤ a + b < 2 * m` satisfies
   `(a + b) % m = a + b - m`, strictly separates modular addition from positional addition
   (`(a + b) % m < a + b`), and exhibits exact gap `(a + b) - (a + b) % m = m`.
2. Every wrapping pair `m ≤ a + b` strictly separates modular addition from positional addition
   (`(a + b) % m < m ≤ a + b`).
3. A single-digit carry witness `(a, b)` with `a < m`, `b < m`, `m ≤ a + b < 2 * m` always exists.
4. Bridging `Holonics.Foundation.CarryTower`: for any 1-digit base-`m` words `w, w' : Fin 1 → Fin m`
   with `m ≤ value m w + value m w'`, the top carry `carry m w w' 1` equals `1` and
   `value m (addCarry m w w') < value m w + value m w'`. -/
theorem carry_witness_separates_mod {m : ℕ} (hm : 2 ≤ m) :
    have : NeZero m := ⟨by omega⟩
    (∀ a b : ℕ, m ≤ a + b → a + b < 2 * m →
      modularAdd m a b = a + b - m ∧
      modularAdd m a b < positionalAdd a b ∧
      modularAdd m a b ≠ positionalAdd a b ∧
      positionalAdd a b - modularAdd m a b = m) ∧
    (∀ a b : ℕ, m ≤ a + b →
      modularAdd m a b < m ∧
      modularAdd m a b < positionalAdd a b ∧
      modularAdd m a b ≠ positionalAdd a b) ∧
    (∃ a b : ℕ, a < m ∧ b < m ∧ m ≤ a + b ∧ a + b < 2 * m ∧
      modularAdd m a b < positionalAdd a b) ∧
    (∀ w w' : Fin 1 → Fin m, m ≤ value m w + value m w' →
      carry m w w' 1 = 1 ∧
      value m (addCarry m w w') + m = value m w + value m w' ∧
      value m (addCarry m w w') < value m w + value m w') := by
  have : NeZero m := ⟨by omega⟩
  have hmpos : 0 < m := by omega
  have hsingle : ∀ a b : ℕ, m ≤ a + b → a + b < 2 * m →
      modularAdd m a b = a + b - m ∧
      modularAdd m a b < positionalAdd a b ∧
      modularAdd m a b ≠ positionalAdd a b ∧
      positionalAdd a b - modularAdd m a b = m := by
    intro a b hlo hhi
    unfold modularAdd positionalAdd
    have hsub_lt : a + b - m < m := by omega
    have hmod : (a + b) % m = a + b - m := by
      have hdecomp : a + b = (a + b - m) + m := by omega
      conv_lhs => rw [hdecomp]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt]
    refine ⟨hmod, ?_, ?_, ?_⟩ <;> omega
  have hgen : ∀ a b : ℕ, m ≤ a + b →
      modularAdd m a b < m ∧
      modularAdd m a b < positionalAdd a b ∧
      modularAdd m a b ≠ positionalAdd a b := by
    intro a b hlo
    unfold modularAdd positionalAdd
    have hlt : (a + b) % m < m := Nat.mod_lt (a + b) hmpos
    refine ⟨hlt, ?_, ?_⟩ <;> omega
  refine ⟨hsingle, hgen, ?_, ?_⟩
  · refine ⟨m - 1, 1, by omega, by omega, by omega, by omega, ?_⟩
    exact (hsingle (m - 1) 1 (by omega) (by omega)).2.1
  · intro w w' hge
    have hw1 : value m w < m := by simpa only [pow_one] using value_lt m w
    have hw2 : value m w' < m := by simpa only [pow_one] using value_lt m w'
    have hcar : carry m w w' 1 = 1 := by
      rw [topCarry_eq m w w', pow_one]
      have h1 : 1 ≤ (value m w + value m w') / m :=
        (Nat.le_div_iff_mul_le hmpos).mpr (by omega)
      have h2 : (value m w + value m w') / m < 2 :=
        (Nat.div_lt_iff_lt_mul hmpos).mpr (by omega)
      omega
    have hadd := value_addCarry m w w'
    rw [hcar, one_mul, pow_one] at hadd
    exact ⟨hcar, hadd, by omega⟩

/-- **Theorem 4.3 (`premature_positional_lock_mispredicts_wrap`):**
Locking a rule to non-modular positional carry (`mod 0`, i.e., `positionalAdd`) after observing
only witness-free pairs `S` (`∀ p ∈ S, p.1 + p.2 < m`):
1. Rests on zero separating evidence on `S` (`mispredictionCount positionalAdd (modularAdd m) S = 0`),
2. Strictly mispredicts EVERY wrapping pair `p ∈ T` (`m ≤ p.1 + p.2`), suffering 100% error on any
   nonempty wrapping evaluation set `T` (`mispredictionCount = T.card > 0`),
3. Whereas deferring lock-in until a carry witness `(a₀, b₀)` with `m ≤ a₀ + b₀` is observed
   identifies `modularAdd m` vs. `positionalAdd` uniquely with `0` mispredictions on `T`. -/
theorem premature_positional_lock_mispredicts_wrap {m : ℕ} (hm : 2 ≤ m)
    (S T : Finset (ℕ × ℕ))
    (hS : ∀ p ∈ S, p.1 + p.2 < m)
    (hT_ne : T.Nonempty) (hT : ∀ p ∈ T, m ≤ p.1 + p.2)
    {a₀ b₀ : ℕ} (hwit : m ≤ a₀ + b₀) :
    mispredictionCount positionalAdd (modularAdd m) S = 0 ∧
    (∀ p ∈ T, positionalAdd p.1 p.2 ≠ modularAdd m p.1 p.2 ∧
      modularAdd m p.1 p.2 < positionalAdd p.1 p.2) ∧
    mispredictionCount positionalAdd (modularAdd m) T = T.card ∧
    0 < mispredictionCount positionalAdd (modularAdd m) T ∧
    mispredictionCount (deferredCarryLock m (some (a₀, b₀, modularAdd m a₀ b₀))) (modularAdd m) T = 0 ∧
    mispredictionCount (deferredCarryLock m (some (a₀, b₀, positionalAdd a₀ b₀))) positionalAdd T = 0 := by
  have hind := (carry_indistinguishable_below_base hm).2.1 S hS
  have hsep := (carry_witness_separates_mod hm).2.1
  have hT_all : ∀ p ∈ T, positionalAdd p.1 p.2 ≠ modularAdd m p.1 p.2 ∧
      modularAdd m p.1 p.2 < positionalAdd p.1 p.2 := by
    intro p hp
    have h := hsep p.1 p.2 (hT p hp)
    exact ⟨h.2.2.symm, h.2.1⟩
  have hT_card : mispredictionCount positionalAdd (modularAdd m) T = T.card := by
    unfold mispredictionCount
    have hfilt : T.filter (fun p => positionalAdd p.1 p.2 ≠ modularAdd m p.1 p.2) = T := by
      rw [Finset.filter_eq_self]
      intro p hp
      exact (hT_all p hp).1
    rw [hfilt]
  have hlock_mod : deferredCarryLock m (some (a₀, b₀, modularAdd m a₀ b₀)) = modularAdd m := by
    unfold deferredCarryLock modularAdd
    simp
  have hlock_pos : deferredCarryLock m (some (a₀, b₀, positionalAdd a₀ b₀)) = positionalAdd := by
    unfold deferredCarryLock
    have hne : positionalAdd a₀ b₀ ≠ (a₀ + b₀) % m := (hsep a₀ b₀ hwit).2.2.symm
    simp [hne]
  refine ⟨hind.1, hT_all, hT_card, hT_card ▸ hT_ne.card_pos, ?_, ?_⟩
  · rw [hlock_mod]
    unfold mispredictionCount
    simp
  · rw [hlock_pos]
    unfold mispredictionCount
    simp

end CarryWitnessPrecedence

/-! ## Section 5. Unified Master Theorem (`L45_REGIME_CONFINEMENT`) -/

section MasterTheorem

/-- **Master Unification Theorem (`regime_confinement_unified_sound`, for `L45_REGIME_CONFINEMENT`):**
Certifies all four exact mathematical pillars of Holonics Phase v6 in a single theorem audited to
depend strictly on standard Lean axioms `[propext, Classical.choice, Quot.sound]`:
1. **Stratified Non-Interference vs. Global Union Cut Shattering & Gauge Equivariance:**
   seam-JSD-keyed regime-scoped masks inflict `0` shatters and `0` KL shatter penalty, whereas the
   global union mask `B₁ ∪ B₂` strictly increases shatters, fragments, and KL coding cost whenever
   `c ∈ B₁ \ B₂` lies inside an intact stratum-2 unit; canonical boundary induction commutes
   strictly with every alphabet bijection `σ : Equiv.Perm α`.
2. **Causal Phase-Interference Confinement, Zero-Leakage `BoundaryDuality`, & `S_256` Equivariance:**
   vanishing net Gaussian-rational phase amplitudes and certified-banned ports receive strictly
   `0` posterior mass and `0` ANS tiling mass, applying the identical confined operator on `say`
   and `heed` preserves `TV = 0` and exact two-sided `BoundaryDuality` on active ports, and the
   operator is strictly equivariant under every `σ : Equiv.Perm (Fin 256)`.
3. **Stratified Reservoir Bounded Recall vs. FIFO Window Amnesia:**
   on any contiguous stream of `M ≥ 2` nonempty strata with final length `≥ W ≥ M`, pure FIFO
   collapses recall to `0` on all earlier strata (`worst = 0`), whereas a balanced stratified
   reservoir obeys `length ≤ W`, preserves `≥ 1` support on every stratum, and strictly improves
   worst-case stratum recall over FIFO (`0 < worst(reservoir)`).
4. **Carry-Witness Precedence:**
   for every modulus `m ≥ 2`, positional addition and modular addition coincide identically below
   `m` (`a + b = (a + b) % m`), separate strictly on every carry witness `m ≤ a + b < 2 * m`
   (`(a + b) % m < a + b`), and premature `mod 0` lock-in suffers 100% misprediction on wrapping
   pairs whereas deferred carry-witness lock-in resolves `mod 0` vs. `mod m` with `0` error. -/
theorem regime_confinement_unified_sound :
    -- 1. Stratified non-interference vs. global union cut shattering & gauge equivariance
    (∀ {α X Y : Type} [DecidableEq α] [Fintype X] [Fintype Y]
      (B₁ B₂ : Finset α) (U₁ U₂ : List (List α))
      (_hU₁ : ∀ u ∈ U₁, ∀ x ∈ u, x ∉ B₁) (_hU₂ : ∀ u ∈ U₂, ∀ x ∈ u, x ∉ B₂)
      (u₀ : List α) (c : α) (_hu₀ : u₀ ∈ U₂) (_hcu : c ∈ u₀) (_hcB₁ : c ∈ B₁) (_hcB₂ : c ∉ B₂)
      (α₀ thresh : ℝ) (_hα0 : 0 < α₀) (_hα1 : α₀ < 1)
      (p₁ p₂ : X → ℝ) (_hp₁ : ∀ x, 0 < p₁ x) (_hp₂ : ∀ x, 0 < p₂ x)
      (_hp₁1 : ∑ x, p₁ x = 1) (_hp₂1 : ∑ x, p₂ x = 1) (_hne : p₁ ≠ p₂)
      (_hthresh : thresh < flockJSD (![α₀, 1 - α₀] : Fin 2 → ℝ) (![p₁, p₂] : Fin 2 → X → ℝ))
      (p_int q_cut : Y → ℝ) (_hpint : ∀ y, 0 < p_int y) (_hqcut : ∀ y, 0 < q_cut y)
      (_hpint1 : ∑ y, p_int y = 1) (_hqcut1 : ∑ y, q_cut y = 1) (_hcut_ne : p_int ≠ q_cut),
      let J := flockJSD (![α₀, 1 - α₀] : Fin 2 → ℝ) (![p₁, p₂] : Fin 2 → X → ℝ)
      let M₂ := seamScopedMask J thresh B₂ (B₁ ∪ B₂)
      totalShatter M₂ U₂ = 0 ∧
      totalShatter M₂ U₂ < totalShatter (B₁ ∪ B₂) U₂ ∧
      shatterKLPenalty M₂ U₂ p_int q_cut = 0 ∧
      0 < shatterKLPenalty (B₁ ∪ B₂) U₂ p_int q_cut) ∧
    (∀ {α : Type} [DecidableEq α] (choosePos : List ℕ → Finset ℕ) (σ : Equiv.Perm α) (w : List α),
      induceLocalMask choosePos (w.map σ) = (induceLocalMask choosePos w).map σ.toEmbedding) ∧
    -- 2. Causal phase-interference confinement, zero-leakage BoundaryDuality, & S_256 equivariance
    (∀ {G : Type} [Fintype G]
      (P0 : Fin 256 → ℝ) (Q : G → Fin 256 → ℝ) (Z : Fin 256 → GaussianRat) (B : Finset (Fin 256))
      (p₀ : Fin 256) (_hp₀B : p₀ ∉ B) (_hp₀Z : Z p₀ ≠ GaussianRat.zero)
      (W : ℕ) (_hW : 0 < W) (T : ConfinedPortTiling (Fin 256) W (confinedZeroSet Z B))
      (σ : Equiv.Perm (Fin 256)),
      let law := phaseConfinedLaw P0 Q Z B
      (∀ p, p ∈ B ∨ Z p = GaussianRat.zero → law p = 0) ∧
      tvDist law law = 0 ∧
      (∑ p ∈ confinedZeroSet Z B, (T.w p : ℝ) / (W : ℝ) = 0) ∧
      (∀ p, p ∉ confinedZeroSet Z B → ∀ x,
        BoundaryDuality.crossPop W (T.lo p) (T.w p)
          (BoundaryDuality.crossPush W (T.lo p) (T.w p) x) = x) ∧
      (∀ p : Fin 256,
        phaseConfinedLaw (P0 ∘ σ.symm) (fun g => Q g ∘ σ.symm) (Z ∘ σ.symm)
          (B.map σ.toEmbedding) (σ p) = law p)) ∧
    -- 3. Stratified reservoir bounded recall vs. FIFO window amnesia
    (∀ {M : ℕ} {α : Type} (_hM : 2 ≤ M) (W L_max : ℕ) (_hMW : M ≤ W) (_hL : 0 < L_max)
      (blocks : Fin M → List α)
      (_hne : ∀ s : Fin M, 0 < (blocks s).length)
      (_hb : ∀ s : Fin M, (blocks s).length ≤ L_max)
      (_hlast : W ≤ (blocks ⟨M - 1, by omega⟩).length),
      have : NeZero M := ⟨by omega⟩
      let win := fifoWindow W (stratumStream blocks)
      let res := stratifiedReservoir W blocks
      (∀ s : Fin M, s ≠ ⟨M - 1, by omega⟩ → retainedCount s win = 0) ∧
      res.length ≤ W ∧
      (∀ s : Fin M, 1 ≤ retainedCount s res) ∧
      worstStratumRecall blocks win = 0 ∧
      worstStratumRecall blocks win < worstStratumRecall blocks res) ∧
    -- 4. Carry-witness precedence
    (∀ {m : ℕ} (_hm : 2 ≤ m),
      (∀ a b : ℕ, a + b < m → positionalAdd a b = modularAdd m a b) ∧
      (∀ a b : ℕ, m ≤ a + b → a + b < 2 * m → modularAdd m a b < positionalAdd a b) ∧
      (∀ (S T : Finset (ℕ × ℕ)), (∀ p ∈ S, p.1 + p.2 < m) → T.Nonempty → (∀ p ∈ T, m ≤ p.1 + p.2) →
        ∀ a₀ b₀ : ℕ, m ≤ a₀ + b₀ →
        mispredictionCount positionalAdd (modularAdd m) S = 0 ∧
        mispredictionCount positionalAdd (modularAdd m) T = T.card ∧
        mispredictionCount (deferredCarryLock m (some (a₀, b₀, modularAdd m a₀ b₀)))
          (modularAdd m) T = 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro α X Y _ _ _ B₁ B₂ U₁ U₂ _hU₁ hU₂ u₀ c hu₀ hcu hcB₁ hcB₂ α₀ thresh hα0 hα1
      p₁ p₂ hp₁ hp₂ hp₁1 hp₂1 hne hthresh p_int q_cut hpint hqcut hpint1 hqcut1 hcut_ne
    have h := global_union_cut_strict_loss B₁ B₂ U₂ hU₂ hu₀ hcu hcB₁ hcB₂ hα0 hα1
      hp₁ hp₂ hp₁1 hp₂1 hne hthresh hpint hqcut hpint1 hqcut1 hcut_ne 0
    exact ⟨h.1, h.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩
  · intro α _ choosePos σ w
    exact induceLocalMask_map_perm choosePos σ w
  · intro G _ P0 Q Z B p₀ hp₀B hp₀Z W hW T σ
    have hzt := phase_confined_zero_tunnel P0 Q Z B hp₀B hp₀Z hW T
    have hbd := phase_confined_boundary_duality P0 Q Z B hp₀B hp₀Z hW T
    have heq := phase_confined_s256_equivariant σ P0 Q Z B
    exact ⟨hzt.2.1, hbd.1, hbd.2.2.2.2.1, hbd.2.2.2.2.2.1, heq.2.1⟩
  · intro M α hM W L_max hMW hL blocks hne hb hlast
    have : NeZero M := ⟨by omega⟩
    have hf := fifo_window_total_amnesia hM W blocks hne hlast
    have hr := stratified_reservoir_bounded_loss hM hMW hL blocks hne hb hlast
    exact ⟨fun s hs => (hf.2.2.1 s hs).1, hr.1, hr.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.2⟩
  · intro m hm
    refine ⟨(carry_indistinguishable_below_base hm).1,
      fun a b hlo hhi => ((carry_witness_separates_mod hm).1 a b hlo hhi).2.1, ?_⟩
    intro S T hS hT_ne hT a₀ b₀ hwit
    have h := premature_positional_lock_mispredicts_wrap hm S T hS hT_ne hT hwit
    exact ⟨h.1, h.2.2.1, h.2.2.2.2.1⟩

end MasterTheorem

end HolonicsResearch.Physics.RegimeConfinement
