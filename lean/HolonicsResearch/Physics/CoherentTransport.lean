import Mathlib.Tactic
import HolonicsResearch.HNN.HandedCycle
import HolonicsResearch.HNN.BoundaryDuality
import HolonicsResearch.HNN.FiberedResonance
import HolonicsResearch.HNN.LogChartEnclosure
import HolonicsResearch.Compression.Relabelling
import HolonicsResearch.HNN.ExchangeWitness

/-!
# Coherent Transport: `Perm`-Covariant Chirality, Band-Gap Duality, and Codec Relativity

Formalizes the three structural invariants of Phase v5.1 without duplicating existing proofs:

1. **Joint `Perm`-Covariant Chirality vs. Index-Order Failure**
   - Builds on `Holonics.HandedCycle.bmul`, `bmul_assoc`, `depth`, `depth_bmul`,
     `open_then_close`, `close_then_open`, and `Holonics.ExchangeWitness.three`.
   - Defines the intrinsic polycyclic (`bmul`) reduction deficit and orientation chirality score
     on finite streams `w : List α`, proving exact `Equiv.Perm α` equivariance
     (`perm_covariant_bmul_chirality`), functorial composition (`bmulFold_append`), and
     orientation-selector equivariance (`bmulOrient_perm_covariant`).
   - Proves constructively that assigning opener/closer by numeric index order `a < b` (as in
     `src/ring/counters.c:165,251`) violates `Perm`-covariance on every `Fin n` with `2 ≤ n`
     (`index_order_breaks_perm_covariance`).
   - Proves `Equiv.Perm α` invariance of the directed 3-cycle cyclic contrast
     `c(a, b, c) - c(a, c, b)` both for empirical 3-subsequence counts (`three_cycle_perm_covariant`)
     and for `ExchangeWitness.three` under relabelled pairwise costs
     (`exchange_three_cycle_contrast_perm_covariant`).

2. **Unified `resolve()` Multiplicative Band-Gap Confinement & `BoundaryDuality`**
   - Builds on `BoundaryDuality.crossPush`, `crossPop`, `push_mod_in_arc`, `pop_push_exact`,
     `push_pop_exact`, `HolonicsResearch.HNN.FiberedResonance.gcWeight`, `gcZ`, `gcWave`, and
     `Holonics.HNN.LogChartEnclosure.gcLogScore`, `gcWave_eq_logChart_softmax`.
   - Proves exact `clamped == free` bijection, unique port decodability, and single-step escape
     mass `|B| / W` when certified forbidden ports `p ∈ B` each hold one ANS escape atom `1` out of
     wave `W` (`band_gap_escape_and_duality`), plus `|B| / 2^32 ≤ 2^(-24) < 2^(-16)` for
     `|B| ≤ 256` (`band_gap_escape_below_2_neg_16`).
   - Proves the `T`-step rollout splice union bound (`rollout_splice_union_bound`) and
     `30 * 2^(-24) < 1 / 1000` (`rollout_splice_below_one_per_mille`).
   - Refutes additive and `√`-amplitude (`isqrt`) mixing of a sharp certified low law with an
     unconditioned upper law (`additive_isqrt_leak_refuted`), showing forbidden mass stays
     bounded below uniformly as `ε → 0⁺`, whereas multiplicative grand-canonical odds
     (`gcWave` = `gcLogScore` softmax) decay strictly as `O(ε) → 0`.

3. **Local-Chart Codec Relativity**
   - Builds on `Holonics.Compression.Relabelling.idxOf_map_perm`.
   - Encodes every equality-and-position relation inside an active unsplit chart via its canonical
     first-occurrence pattern `canonChart w = w.map w.idxOf`, proving `Perm`-equivariance of
     local separator predicates (`local_chart_sep_equivariant`), selectors
     (`local_chart_selector_equivariant`), and chart splitting (`splitChart_map_perm`).
   - Constructs the exact `sigma1 = Equiv.swap '\n' ' '` witness proving that global
     cross-codec separator exclusion (`s ≠ tokSepA`) violates `Perm`-equivariance
     (`global_cross_codec_exclusion_breaks_equivariance`).

No `sorry`, no warnings, no custom axioms, no `native_decide`.
-/

set_option autoImplicit false

namespace HolonicsResearch.Physics.CoherentTransport

open scoped BigOperators Topology
open Finset Filter
open Holonics.HandedCycle
open HolonicsResearch.HNN.FiberedResonance
open Holonics.HNN.LogChartEnclosure

/-! ## Section 1. Joint `Perm`-Covariant Chirality vs. Index-Order Failure -/

section Chirality

variable {α : Type*}

/-- One step of the polycyclic bracket word homomorphism testing `(a → open, b → close)`.
An opener encodes as `(0, 1)`, a closer as `(1, 0)`, and all other symbols as identity `(0, 0)`. -/
def bmulStep [DecidableEq α] (a b x : α) : ℕ × ℕ :=
  if x = a then (0, 1)
  else if x = b then (1, 0)
  else (0, 0)

/-- Polycyclic (`bmul`) reduction of a finite stream `w` for ordered bracket pair `(a, b)`. -/
def bmulFold [DecidableEq α] (a b : α) (w : List α) : ℕ × ℕ :=
  w.foldl (fun acc x => bmul acc (bmulStep a b x)) (0, 0)

/-- Total unmatched bracket count `(closers + openers)` remaining after `bmul` reduction.
Smaller deficit means tighter nested closure under `(a → open, b → close)`. -/
def bmulDeficit [DecidableEq α] (a b : α) (w : List α) : ℕ :=
  (bmulFold a b w).1 + (bmulFold a b w).2

/-- Intrinsic polycyclic orientation chirality score comparing `(a → open, b → close)` against
`(b → open, a → close)`. Positive means `a` opens and `b` closes more cleanly than the reverse. -/
def bmulChirality [DecidableEq α] (a b : α) (w : List α) : ℤ :=
  (bmulDeficit b a w : ℤ) - (bmulDeficit a b w : ℤ)

/-- Intrinsic orientation selector: returns `some (a, b)` when `(a → open, b → close)` has
strictly lower unmatched deficit, `some (b, a)` when reversed, and `none` on an exact tie. -/
def bmulOrient [DecidableEq α] (w : List α) (a b : α) : Option (α × α) :=
  let s := bmulChirality a b w
  if 0 < s then some (a, b)
  else if s < 0 then some (b, a)
  else none

lemma bmul_zero_left (x : ℕ × ℕ) : bmul (0, 0) x = x := by
  obtain ⟨c, d⟩ := x
  simp only [bmul, Prod.mk.injEq]
  omega

lemma bmul_zero_right (x : ℕ × ℕ) : bmul x (0, 0) = x := by
  obtain ⟨a, b⟩ := x
  simp only [bmul, Prod.mk.injEq]
  omega

private lemma bmulFold_aux [DecidableEq α] (a b : α) (w : List α) (acc : ℕ × ℕ) :
    w.foldl (fun r x => bmul r (bmulStep a b x)) acc = bmul acc (bmulFold a b w) := by
  induction w generalizing acc with
  | nil =>
      simp [bmulFold, bmul_zero_right]
  | cons x xs ih =>
      simp only [List.foldl_cons, bmulFold]
      rw [ih (bmul acc (bmulStep a b x)), ih (bmul (0, 0) (bmulStep a b x)),
        bmul_zero_left, bmul_assoc]

/-- Polycyclic stream reduction respects concatenation via `HandedCycle.bmul_assoc`. -/
theorem bmulFold_append [DecidableEq α] (a b : α) (w₁ w₂ : List α) :
    bmulFold a b (w₁ ++ w₂) = bmul (bmulFold a b w₁) (bmulFold a b w₂) := by
  unfold bmulFold
  rw [List.foldl_append]
  exact bmulFold_aux a b w₂ (w₁.foldl (fun r x => bmul r (bmulStep a b x)) (0, 0))

/-- Linking `bmulFold` to `HandedCycle.depth_bmul`: net nesting depth is `count a - count b`. -/
theorem depth_bmulFold [DecidableEq α] (a b : α) (hab : a ≠ b) (w : List α) :
    depth (bmulFold a b w) = (w.count a : ℤ) - (w.count b : ℤ) := by
  induction w with
  | nil =>
      simp [bmulFold, depth]
  | cons x xs ih =>
      have hstep : bmulFold a b (x :: xs) = bmul (bmulStep a b x) (bmulFold a b xs) := by
        simpa [bmulFold, bmul_zero_left] using bmulFold_append a b [x] xs
      rw [hstep, depth_bmul, ih]
      unfold bmulStep
      by_cases hxa : x = a
      · subst hxa
        simp [depth, List.count_cons_self, hab]
        omega
      · by_cases hxb : x = b
        · subst hxb
          simp [hab.symm, depth, List.count_cons_self]
          omega
        · simp [hxa, hxb, depth]

lemma bmulStep_map_perm [DecidableEq α] (σ : Equiv.Perm α) (a b x : α) :
    bmulStep (σ a) (σ b) (σ x) = bmulStep a b x := by
  simp only [bmulStep, σ.injective.eq_iff]

lemma bmulFold_map_perm [DecidableEq α] (σ : Equiv.Perm α) (a b : α) (w : List α) :
    bmulFold (σ a) (σ b) (w.map σ) = bmulFold a b w := by
  unfold bmulFold
  rw [List.foldl_map]
  simp_rw [bmulStep_map_perm]

lemma bmulDeficit_map_perm [DecidableEq α] (σ : Equiv.Perm α) (a b : α) (w : List α) :
    bmulDeficit (σ a) (σ b) (w.map σ) = bmulDeficit a b w := by
  simp only [bmulDeficit, bmulFold_map_perm]

/-- **Theorem 1.1 (`perm_covariant_bmul_chirality`):**
The intrinsic polycyclic (`bmul`) pair-orientation chirality score is strictly `S_K`-equivariant:
relabelling both the stream and the pair by any bijection `σ : Equiv.Perm α` leaves the score
identically unchanged. -/
theorem perm_covariant_bmul_chirality [DecidableEq α]
    (σ : Equiv.Perm α) (a b : α) (w : List α) :
    bmulChirality (σ a) (σ b) (w.map σ) = bmulChirality a b w := by
  simp only [bmulChirality, bmulDeficit_map_perm]

/-- Chirality is strictly antisymmetric under swapping the candidate pair. -/
theorem bmulChirality_antisymm [DecidableEq α] (a b : α) (w : List α) :
    bmulChirality b a w = -bmulChirality a b w := by
  unfold bmulChirality
  ring

/-- On `[a, b]` with `a ≠ b`, `bmulChirality` strictly prefers `(a → open, b → close)` with score
`+2`, directly combining `HandedCycle.open_then_close` and `HandedCycle.close_then_open`. -/
theorem bmulChirality_pair_open_close [DecidableEq α] (a b : α) (hab : a ≠ b) :
    bmulChirality a b [a, b] = 2 ∧ bmulChirality b a [a, b] = -2 := by
  have h1 : bmulFold a b [a, b] = (0, 0) := by
    simp only [bmulFold, List.foldl_cons, List.foldl_nil, bmulStep, if_true, hab.symm, if_false,
      bmul_zero_left]
    exact open_then_close
  have h2 : bmulFold b a [a, b] = (1, 1) := by
    simp only [bmulFold, List.foldl_cons, List.foldl_nil, bmulStep, hab, if_false, if_true,
      bmul_zero_left]
    exact close_then_open.1
  constructor
  · simp [bmulChirality, bmulDeficit, h1, h2]
  · simp [bmulChirality, bmulDeficit, h1, h2]

/-- The intrinsic polycyclic orientation selector `bmulOrient` is strictly `Perm`-equivariant
on all streams and pairs (including ties). -/
theorem bmulOrient_perm_covariant [DecidableEq α]
    (σ : Equiv.Perm α) (w : List α) (a b : α) :
    bmulOrient (w.map σ) (σ a) (σ b) = (bmulOrient w a b).map (fun p => (σ p.1, σ p.2)) := by
  unfold bmulOrient
  rw [perm_covariant_bmul_chirality]
  dsimp only
  split_ifs <;> rfl

/-- The index-order assignment rule used in `src/ring/counters.c:165,251`, which orders opener and
closer solely by numeric index `a < b`. -/
def indexOrderAssign {n : ℕ} (a b : Fin n) : Fin n × Fin n :=
  if a < b then (a, b) else (b, a)

/-- **Theorem 1.2 (`index_order_breaks_perm_covariance`):**
For every alphabet size `n ≥ 2`, assigning opener/closer by numeric index order `a < b` violates
`Perm`-covariance under `Equiv.swap 0 1` (and does so on every stream `w`, including `[0, 1]`). -/
theorem index_order_breaks_perm_covariance (n : ℕ) (hn : 2 ≤ n) :
    ∃ (σ : Equiv.Perm (Fin n)) (a b : Fin n),
      a ≠ b ∧
      indexOrderAssign (σ a) (σ b) ≠
        (σ (indexOrderAssign a b).1, σ (indexOrderAssign a b).2) := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by
    intro h
    have hv := congrArg Fin.val h
    simp [a, b] at hv
  refine ⟨Equiv.swap a b, a, b, hab, ?_⟩
  have hlt : a < b := by
    change (0 : ℕ) < 1
    omega
  have hnlt : ¬ b < a := by
    change ¬ (1 : ℕ) < 0
    omega
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, indexOrderAssign, if_pos hlt,
    if_neg hnlt]
  intro h
  have hfst := congrArg Prod.fst h
  exact hab hfst

/-- Ordered 2-subsequence count `#{i < j | w[i] = a ∧ w[j] = b}`. -/
def count2Subseq [DecidableEq α] (a b : α) : List α → ℕ
  | [] => 0
  | x :: xs => (if x = a then xs.count b else 0) + count2Subseq a b xs

/-- Ordered 3-subsequence count `#{i < j < k | w[i] = a ∧ w[j] = b ∧ w[k] = c}`. -/
def count3Subseq [DecidableEq α] (a b c : α) : List α → ℕ
  | [] => 0
  | x :: xs => (if x = a then count2Subseq b c xs else 0) + count3Subseq a b c xs

/-- Directed 3-cycle cyclic contrast `c(a, b, c) - c(a, c, b)`. -/
def threeCycleContrast (c : α → α → α → ℤ) (a b d : α) : ℤ :=
  c a b d - c a d b

lemma count2Subseq_map_perm [DecidableEq α] (σ : Equiv.Perm α) (a b : α) (w : List α) :
    count2Subseq (σ a) (σ b) (w.map σ) = count2Subseq a b w := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons, count2Subseq, σ.injective.eq_iff,
        List.count_map_of_injective _ _ σ.injective, ih]

lemma count3Subseq_map_perm [DecidableEq α] (σ : Equiv.Perm α) (a b c : α) (w : List α) :
    count3Subseq (σ a) (σ b) (σ c) (w.map σ) = count3Subseq a b c w := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons, count3Subseq, σ.injective.eq_iff, count2Subseq_map_perm, ih]

/-- **Theorem 1.3 (`three_cycle_perm_covariant`):**
The directed 3-cycle cyclic contrast `c(a, b, c) - c(a, c, b)` of ordered 3-subsequence counts is
strictly invariant under every bijection `σ : Equiv.Perm α`. -/
theorem three_cycle_perm_covariant [DecidableEq α]
    (σ : Equiv.Perm α) (w : List α) (a b c : α) :
    threeCycleContrast (fun x y z => (count3Subseq x y z (w.map σ) : ℤ)) (σ a) (σ b) (σ c) =
      threeCycleContrast (fun x y z => (count3Subseq x y z w : ℤ)) a b c := by
  simp only [threeCycleContrast, count3Subseq_map_perm]

/-- Relabel a pairwise cost matrix `C` along a bijection `σ : Equiv.Perm α`. -/
def relabelCost (σ : Equiv.Perm α) (C : α → α → ℤ) (i j : α) : ℤ :=
  C (σ.symm i) (σ.symm j)

/-- Linking to `Holonics.ExchangeWitness.three`: the oriented 3-cycle contrast of a relabelled
pairwise exchange matrix is strictly invariant under every `σ : Equiv.Perm α`. -/
theorem exchange_three_cycle_contrast_perm_covariant
    (σ : Equiv.Perm α) (C : α → α → ℤ) (a b c : α) :
    threeCycleContrast (Holonics.ExchangeWitness.three (relabelCost σ C)) (σ a) (σ b) (σ c) =
      threeCycleContrast (Holonics.ExchangeWitness.three C) a b c := by
  simp only [threeCycleContrast, Holonics.ExchangeWitness.three, relabelCost,
    Equiv.symm_apply_apply]

end Chirality

/-! ## Section 2. Unified `resolve()` Multiplicative Band-Gap Confinement & `BoundaryDuality` -/

section BandGapDuality

/-- A single integer ANS probability tiling `Q` of wave `W > 0` across a finite port alphabet `V`.
Every port receives at least one escape atom (`1 ≤ w p`), arcs fit inside `[0, W)`, are pairwise
disjoint, and tile `W` exactly (`∑ p, w p = W`). -/
structure PortTiling (V : Type*) [Fintype V] [DecidableEq V] (W : ℕ) where
  lo : V → ℕ
  w : V → ℕ
  hpos : ∀ p, 1 ≤ w p
  harc : ∀ p, lo p + w p ≤ W
  hsum : ∑ p, w p = W
  hdisj : ∀ p q, p ≠ q → lo p + w p ≤ lo q ∨ lo q + w q ≤ lo p

/-- **Theorem 2.1 (`band_gap_escape_and_duality`):**
Under a single probability tiling `Q` of `W > 0` shared by `clamped` and `free` boundary crossings,
assigning each certified forbidden port `p ∈ B` to one ANS escape atom (`w p = 1`) preserves:
1. exact two-sided `crossPop`/`crossPush` bijection (`BoundaryDuality.pop_push_exact`,
   `push_pop_exact`, `push_mod_in_arc`),
2. unique port decodability from the residue `x' % W`,
3. exact normalization `∑ p, w p / W = 1`, and
4. exact single-step forbidden escape mass `∑ p ∈ B, w p / W = |B| / W`. -/
theorem band_gap_escape_and_duality {V : Type*} [Fintype V] [DecidableEq V]
    {W : ℕ} (hW : 0 < W) (Q : PortTiling V W) (B : Finset V)
    (hforbid : ∀ p ∈ B, Q.w p = 1) :
    (∀ p x, BoundaryDuality.crossPop W (Q.lo p) (Q.w p)
        (BoundaryDuality.crossPush W (Q.lo p) (Q.w p) x) = x) ∧
    (∀ p x', Q.lo p ≤ x' % W → x' % W < Q.lo p + Q.w p →
        BoundaryDuality.crossPush W (Q.lo p) (Q.w p)
          (BoundaryDuality.crossPop W (Q.lo p) (Q.w p) x') = x') ∧
    (∀ p q x y,
        BoundaryDuality.crossPush W (Q.lo p) (Q.w p) x % W =
          BoundaryDuality.crossPush W (Q.lo q) (Q.w q) y % W → p = q) ∧
    (∑ p, (Q.w p : ℝ) / (W : ℝ) = 1) ∧
    (∑ p ∈ B, (Q.w p : ℝ) / (W : ℝ) = (B.card : ℝ) / (W : ℝ)) := by
  have hWr : (W : ℝ) ≠ 0 := by exact_mod_cast hW.ne'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p x
    exact BoundaryDuality.pop_push_exact W (Q.lo p) (Q.w p) x (Q.hpos p) (Q.harc p)
  · intro p x' hlo hhi
    exact BoundaryDuality.push_pop_exact W (Q.lo p) (Q.w p) x' (Q.hpos p) (Q.harc p) hlo hhi
  · intro p q x y heq
    by_contra hpq
    have hp := BoundaryDuality.push_mod_in_arc W (Q.lo p) (Q.w p) x (Q.hpos p) (Q.harc p)
    have hq := BoundaryDuality.push_mod_in_arc W (Q.lo q) (Q.w q) y (Q.hpos q) (Q.harc q)
    rw [heq] at hp
    rcases Q.hdisj p q hpq with h | h <;> omega
  · rw [← Finset.sum_div]
    have hs : (∑ p, (Q.w p : ℝ)) = (W : ℝ) := by exact_mod_cast Q.hsum
    rw [hs, div_self hWr]
  · rw [← Finset.sum_div]
    have hB : ∑ p ∈ B, (Q.w p : ℝ) = (B.card : ℝ) := by
      calc ∑ p ∈ B, (Q.w p : ℝ)
          = ∑ _p ∈ B, (1 : ℝ) := Finset.sum_congr rfl fun p hp => by
              exact_mod_cast hforbid p hp
        _ = (B.card : ℝ) := by simp
    rw [hB]

/-- **Corollary (`band_gap_escape_below_2_neg_16`):**
For at most `256` certified forbidden ports in a `W = 2^32` ANS wave, single-step forbidden escape
mass satisfies `|B| / 2^32 ≤ 2^(-24) < 2^(-16)`. -/
theorem band_gap_escape_below_2_neg_16 {V : Type*} [Fintype V] [DecidableEq V]
    (B : Finset V) (hB : B.card ≤ 256) :
    (B.card : ℝ) / ((2 : ℕ) ^ 32 : ℝ) ≤ (2 : ℝ) ^ (-24 : ℤ) ∧
    (B.card : ℝ) / ((2 : ℕ) ^ 32 : ℝ) < (2 : ℝ) ^ (-16 : ℤ) := by
  have hBr : (B.card : ℝ) ≤ 256 := by exact_mod_cast hB
  constructor
  · norm_num
    linarith
  · norm_num
    linarith

private lemma sum_biUnion_le_sum {ι Ω : Type*} [DecidableEq ι] [DecidableEq Ω]
    (s : Finset ι) (t : ι → Finset Ω) (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) :
    ∑ ω ∈ s.biUnion t, μ ω ≤ ∑ i ∈ s, ∑ ω ∈ t i, μ ω := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hi]
      have h := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := μ)
      have hint : 0 ≤ ∑ ω ∈ t i ∩ s.biUnion t, μ ω := Finset.sum_nonneg fun ω _ => hμ ω
      linarith

/-- **Theorem 2.2 (`rollout_splice_union_bound`):**
Across any `T`-step open rollout on a finite probability space `(Ω, μ)` where each step's splice
event has mass at most `ε`, the probability of any splice occurring across the `T` steps is at
most `T * ε`. -/
theorem rollout_splice_union_bound {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (T : ℕ) (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω)
    (splice : Fin T → Finset Ω) (ε : ℝ)
    (hstep : ∀ t, ∑ ω ∈ splice t, μ ω ≤ ε) :
    ∑ ω ∈ Finset.univ.biUnion splice, μ ω ≤ (T : ℝ) * ε := by
  calc ∑ ω ∈ Finset.univ.biUnion splice, μ ω
      ≤ ∑ t : Fin T, ∑ ω ∈ splice t, μ ω := sum_biUnion_le_sum Finset.univ splice μ hμ
    _ ≤ ∑ _t : Fin T, ε := Finset.sum_le_sum fun t _ => hstep t
    _ = (T : ℝ) * ε := by simp

/-- Bernoulli/independent complement form of the `T`-step union bound:
`1 - (1 - ε)^T ≤ T * ε` for `0 ≤ ε ≤ 1`. -/
theorem rollout_survival_bernoulli_bound (T : ℕ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    1 - (1 - ε) ^ T ≤ (T : ℝ) * ε := by
  induction T with
  | zero => simp
  | succ n ih =>
      have h1 : 0 ≤ 1 - ε := by linarith
      have hpow_le : (1 - ε) ^ n ≤ 1 := pow_le_one₀ h1 (by linarith)
      rw [pow_succ, Nat.cast_succ]
      nlinarith

/-- For `T = 30` and `ε = 2^(-24)`, total splice probability stays strictly below `1 / 1000`. -/
theorem rollout_splice_below_one_per_mille :
    (30 : ℝ) * (2 : ℝ) ^ (-24 : ℤ) < (1 : ℝ) / 1000 := by
  norm_num

/-- Linear additive mixing of a sharp certified low law `P_low` and an unconditioned upper law
`P_ord`. -/
noncomputable def addMix {X : Type*} (k₁ k₂ : ℝ) (P_low P_ord : X → ℝ) (x : X) : ℝ :=
  (k₁ * P_low x + k₂ * P_ord x) / (k₁ + k₂)

/-- Unnormalized `√`-amplitude (`isqrt`) mixing weight `(√(k₁ P_low x) + √(k₂ P_ord x))²`,
matching the additive `isqrt` branch that leaked mass on `c2_spaced`. -/
noncomputable def sqrtMixWeight {X : Type*} (k₁ k₂ : ℝ) (P_low P_ord : X → ℝ) (x : X) : ℝ :=
  (Real.sqrt (k₁ * P_low x) + Real.sqrt (k₂ * P_ord x)) ^ 2

/-- Normalized `√`-amplitude (`isqrt`) mixing distribution. -/
noncomputable def sqrtMix {X : Type*} [Fintype X] (k₁ k₂ : ℝ) (P_low P_ord : X → ℝ) (x : X) : ℝ :=
  sqrtMixWeight k₁ k₂ P_low P_ord x / ∑ y, sqrtMixWeight k₁ k₂ P_low P_ord y

/-- **Theorem 2.3 (`additive_isqrt_leak_refuted`):**
Combining a sharp certified low law `P_low ε` (`P_low ε b = ε`) with an unconditioned upper law
`P_ord` (`P_ord b = q > 0`) via either linear additive mixing (`addMix`) or `√`-amplitude mixing
(`sqrtMix`) leaves forbidden mass at `b` bounded below by strictly positive constants
`k₂ * q / (k₁ + k₂)` and `k₂ * q / (2 * (k₁ + k₂))` **independent of `ε`**.
In contrast, multiplicative grand-canonical odds (`FiberedResonance.gcWave`, identically equal to
the `LogChartEnclosure.gcLogScore` softmax) satisfy `gcWave ≤ (R / r_min) * ε` and strictly converge
to `0` as `ε → 0⁺`. -/
theorem additive_isqrt_leak_refuted {X : Type*} [Fintype X] [Nonempty X]
    (b : X) (k₁ k₂ q r_min R : ℝ)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hq : 0 < q) (hrmin : 0 < r_min) (hR : 0 < R)
    (P_ord ratio : X → ℝ)
    (hPord_nn : ∀ x, 0 ≤ P_ord x) (hPord_sum : ∑ x, P_ord x = 1) (hPord_b : P_ord b = q)
    (hratio_lo : ∀ x, r_min ≤ ratio x) (hratio_hi : ratio b ≤ R)
    (P_low : ℝ → X → ℝ)
    (hPlow_pos : ∀ ε, 0 < ε → ε < 1 → ∀ x, 0 < P_low ε x)
    (hPlow_sum : ∀ ε, 0 < ε → ε < 1 → ∑ x, P_low ε x = 1)
    (hPlow_b : ∀ ε, 0 < ε → ε < 1 → P_low ε b = ε) :
    let Q := fun ε (_ : Fin 1) x => P_low ε x * ratio x
    (∀ ε, 0 < ε → ε < 1 →
      k₂ * q / (k₁ + k₂) ≤ addMix k₁ k₂ (P_low ε) P_ord b) ∧
    (∀ ε, 0 < ε → ε < 1 →
      k₂ * q / (2 * (k₁ + k₂)) ≤ sqrtMix k₁ k₂ (P_low ε) P_ord b) ∧
    (∀ ε, 0 < ε → ε < 1 →
      gcWave (P_low ε) (Q ε) b =
        Real.exp (gcLogScore (P_low ε) (Q ε) b) /
          ∑ x, Real.exp (gcLogScore (P_low ε) (Q ε) x) ∧
      gcWave (P_low ε) (Q ε) b ≤ (R / r_min) * ε) ∧
    Tendsto (fun ε => gcWave (P_low ε) (Q ε) b) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  dsimp only
  have hQ_pos : ∀ ε, 0 < ε → ε < 1 → ∀ (g : Fin 1) x, 0 < P_low ε x * ratio x := by
    intro ε h0 h1 _ x
    exact mul_pos (hPlow_pos ε h0 h1 x) (lt_of_lt_of_le hrmin (hratio_lo x))
  have hadd : ∀ ε, 0 < ε → ε < 1 →
      k₂ * q / (k₁ + k₂) ≤ addMix k₁ k₂ (P_low ε) P_ord b := by
    intro ε h0 h1
    unfold addMix
    rw [hPlow_b ε h0 h1, hPord_b]
    exact div_le_div_of_nonneg_right (by nlinarith) (by linarith)
  have hsqrt : ∀ ε, 0 < ε → ε < 1 →
      k₂ * q / (2 * (k₁ + k₂)) ≤ sqrtMix k₁ k₂ (P_low ε) P_ord b := by
    intro ε h0 h1
    have hnum_ge : k₂ * q ≤ sqrtMixWeight k₁ k₂ (P_low ε) P_ord b := by
      unfold sqrtMixWeight
      rw [hPlow_b ε h0 h1, hPord_b]
      have hsq1 : 0 ≤ Real.sqrt (k₁ * ε) := Real.sqrt_nonneg _
      have hsq2 : 0 ≤ Real.sqrt (k₂ * q) := Real.sqrt_nonneg _
      have hsq2_eq : Real.sqrt (k₂ * q) ^ 2 = k₂ * q := Real.sq_sqrt (by positivity)
      nlinarith
    have hden_pos : 0 < ∑ y, sqrtMixWeight k₁ k₂ (P_low ε) P_ord y := by
      have hterm_nn : ∀ y, 0 ≤ sqrtMixWeight k₁ k₂ (P_low ε) P_ord y := fun y => by
        unfold sqrtMixWeight; positivity
      have hb_pos : 0 < sqrtMixWeight k₁ k₂ (P_low ε) P_ord b :=
        lt_of_lt_of_le (mul_pos hk₂ hq) hnum_ge
      exact lt_of_lt_of_le hb_pos (Finset.single_le_sum (fun y _ => hterm_nn y) (Finset.mem_univ b))
    have hden_le : ∑ y, sqrtMixWeight k₁ k₂ (P_low ε) P_ord y ≤ 2 * (k₁ + k₂) := by
      have hpt : ∀ y, sqrtMixWeight k₁ k₂ (P_low ε) P_ord y ≤
          2 * (k₁ * P_low ε y + k₂ * P_ord y) := by
        intro y
        unfold sqrtMixWeight
        have h1y : 0 ≤ k₁ * P_low ε y := mul_nonneg hk₁.le (hPlow_pos ε h0 h1 y).le
        have h2y : 0 ≤ k₂ * P_ord y := mul_nonneg hk₂.le (hPord_nn y)
        have hs1 : Real.sqrt (k₁ * P_low ε y) ^ 2 = k₁ * P_low ε y := Real.sq_sqrt h1y
        have hs2 : Real.sqrt (k₂ * P_ord y) ^ 2 = k₂ * P_ord y := Real.sq_sqrt h2y
        nlinarith [sq_nonneg (Real.sqrt (k₁ * P_low ε y) - Real.sqrt (k₂ * P_ord y))]
      calc ∑ y, sqrtMixWeight k₁ k₂ (P_low ε) P_ord y
          ≤ ∑ y, 2 * (k₁ * P_low ε y + k₂ * P_ord y) := Finset.sum_le_sum fun y _ => hpt y
        _ = 2 * (k₁ * ∑ y, P_low ε y + k₂ * ∑ y, P_ord y) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = 2 * (k₁ + k₂) := by
            rw [hPlow_sum ε h0 h1, hPord_sum]
            ring
    unfold sqrtMix
    calc k₂ * q / (2 * (k₁ + k₂))
        ≤ k₂ * q / ∑ y, sqrtMixWeight k₁ k₂ (P_low ε) P_ord y :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
      _ ≤ sqrtMixWeight k₁ k₂ (P_low ε) P_ord b / ∑ y, sqrtMixWeight k₁ k₂ (P_low ε) P_ord y :=
          div_le_div_of_nonneg_right hnum_ge hden_pos.le
  have hgc : ∀ ε, 0 < ε → ε < 1 →
      gcWave (P_low ε) (fun (_ : Fin 1) x => P_low ε x * ratio x) b =
        Real.exp (gcLogScore (P_low ε) (fun (_ : Fin 1) x => P_low ε x * ratio x) b) /
          ∑ x, Real.exp (gcLogScore (P_low ε) (fun (_ : Fin 1) x => P_low ε x * ratio x) x) ∧
      gcWave (P_low ε) (fun (_ : Fin 1) x => P_low ε x * ratio x) b ≤ (R / r_min) * ε := by
    intro ε h0 h1
    refine ⟨gcWave_eq_logChart_softmax (hPlow_pos ε h0 h1) (hQ_pos ε h0 h1) b, ?_⟩
    have hwt : ∀ x, gcWeight (P_low ε) (fun (_ : Fin 1) y => P_low ε y * ratio y) x =
        P_low ε x * ratio x := by
      intro x
      unfold gcWeight
      simp only [Fin.prod_univ_one]
      exact mul_div_cancel₀ _ (hPlow_pos ε h0 h1 x).ne'
    have hZ_ge : r_min ≤ gcZ (P_low ε) (fun (_ : Fin 1) y => P_low ε y * ratio y) := by
      unfold gcZ
      simp_rw [hwt]
      calc r_min = (∑ x, P_low ε x) * r_min := by rw [hPlow_sum ε h0 h1, one_mul]
        _ = ∑ x, P_low ε x * r_min := Finset.sum_mul _ _ _
        _ ≤ ∑ x, P_low ε x * ratio x := Finset.sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_left (hratio_lo x) (hPlow_pos ε h0 h1 x).le
    have hnum_le : gcWeight (P_low ε) (fun (_ : Fin 1) y => P_low ε y * ratio y) b ≤ R * ε := by
      rw [hwt b, hPlow_b ε h0 h1]
      nlinarith
    unfold gcWave
    calc gcWeight (P_low ε) (fun (_ : Fin 1) y => P_low ε y * ratio y) b /
            gcZ (P_low ε) (fun (_ : Fin 1) y => P_low ε y * ratio y)
        ≤ (R * ε) / r_min :=
          div_le_div₀ (by positivity) hnum_le hrmin hZ_ge
      _ = (R / r_min) * ε := by ring
  refine ⟨hadd, hsqrt, hgc, ?_⟩
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)
  refine squeeze_zero' (g := fun ε : ℝ => (R / r_min) * ε) ?_ ?_ ?_
  · filter_upwards [hmem] with ε hε
    exact (gc_pos_and_conserved (hPlow_pos ε hε.1 hε.2) (hQ_pos ε hε.1 hε.2)).2.1 b |>.le
  · filter_upwards [hmem] with ε hε
    exact (hgc ε hε.1 hε.2).2
  · have ht : Tendsto (fun ε : ℝ => (R / r_min) * ε) (nhds (0 : ℝ)) (nhds ((R / r_min) * 0)) :=
      (continuous_const.mul continuous_id).continuousAt.tendsto
    rw [mul_zero] at ht
    exact tendsto_nhdsWithin_of_tendsto_nhds ht

/-- Concrete two-port witness illustrating `additive_isqrt_leak_refuted`:
for `k₁ = k₂ = 1`, `P_ord = ![1/2, 1/2]`, `P_low ε = ![ε, 1 - ε]`, and `ratio = ![1, 1]`,
`addMix` leaks at least `1/4` and `sqrtMix` leaks at least `1/8` uniformly as `ε → 0⁺`,
while multiplicative `gcWave` equals `ε` identically and vanishes. -/
theorem c2_spaced_style_leak_witness :
    let P_ord : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let P_low : ℝ → Fin 2 → ℝ := fun ε => ![ε, 1 - ε]
    let ratio : Fin 2 → ℝ := ![1, 1]
    let Q := fun ε (_ : Fin 1) x => P_low ε x * ratio x
    (∀ ε, 0 < ε → ε < 1 →
      (1 : ℝ) / 4 ≤ addMix 1 1 (P_low ε) P_ord 0 ∧
      (1 : ℝ) / 8 ≤ sqrtMix 1 1 (P_low ε) P_ord 0 ∧
      gcWave (P_low ε) (Q ε) 0 ≤ ε) ∧
    Tendsto (fun ε => gcWave (P_low ε) (Q ε) 0) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  dsimp only
  have h := additive_isqrt_leak_refuted (X := Fin 2) 0 1 1 (1 / 2) 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ![1 / 2, 1 / 2] ![1, 1]
    (by intro x; fin_cases x <;> norm_num)
    (by simp [Fin.sum_univ_two]; norm_num)
    (by rfl)
    (by intro x; fin_cases x <;> norm_num)
    (by norm_num)
    (fun ε => ![ε, 1 - ε])
    (by intro ε h0 h1 x; fin_cases x <;> simp <;> linarith)
    (by intro ε h0 h1; simp [Fin.sum_univ_two])
    (by intro ε h0 h1; rfl)
  refine ⟨?_, h.2.2.2⟩
  intro ε h0 h1
  refine ⟨?_, ?_, ?_⟩
  · have h1' := h.1 ε h0 h1; norm_num at h1' ⊢; exact h1'
  · have h2' := h.2.1 ε h0 h1; norm_num at h2' ⊢; exact h2'
  · have h3' := (h.2.2.1 ε h0 h1).2; norm_num at h3' ⊢; exact h3'

end BandGapDuality

/-! ## Section 3. Local-Chart Codec Relativity -/

section CodecRelativity

variable {α : Type*}

/-- The canonical equality-and-position pattern of an active unsplit chart `w`: each position holds
the index of the first occurrence of its symbol in `w`. -/
def canonChart [DecidableEq α] (w : List α) : List ℕ :=
  w.map w.idxOf

/-- Reusing `Holonics.Compression.Relabelling.idxOf_map_perm`: the canonical equality-and-position
pattern of an active unsplit chart is strictly invariant under every `σ : Equiv.Perm α`. -/
theorem canonChart_map_perm [DecidableEq α] (σ : Equiv.Perm α) (w : List α) :
    canonChart (w.map σ) = canonChart w := by
  unfold canonChart
  rw [List.map_map]
  exact List.map_congr_left fun a _ =>
    Holonics.Compression.Relabelling.idxOf_map_perm σ w a

/-- `canonChart w` faithfully captures every pairwise equality relation inside `w`. -/
theorem eq_iff_canonChart_eq [DecidableEq α] (w : List α) (i j : ℕ)
    (hi : i < w.length) (hj : j < w.length) :
    w[i] = w[j] ↔ (canonChart w)[i]'(by simpa [canonChart] using hi) =
      (canonChart w)[j]'(by simpa [canonChart] using hj) := by
  simp only [canonChart, List.getElem_map]
  constructor
  · intro h; rw [h]
  · intro h
    have hi_lt : w.idxOf w[i] < w.length := List.idxOf_lt_length_of_mem (List.getElem_mem hi)
    have hj_lt : w.idxOf w[j] < w.length := List.idxOf_lt_length_of_mem (List.getElem_mem hj)
    have hgi : w[w.idxOf w[i]]'hi_lt = w[i] := List.getElem_idxOf hi_lt
    have hgj : w[w.idxOf w[j]]'hj_lt = w[j] := List.getElem_idxOf hj_lt
    rw [← hgi, ← hgj]
    simp only [h]

private lemma count_map_eq_of_inj_at [DecidableEq α] {β : Type*} [DecidableEq β]
    (l : List α) (f : α → β) (s : α) (hf : ∀ a ∈ l, f a = f s ↔ a = s) :
    (l.map f).count (f s) = l.count s := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      have ih' := ih (fun a ha => hf a (List.mem_cons_of_mem x ha))
      simp only [List.map_cons, List.count_cons, beq_iff_eq, hf x List.mem_cons_self, ih']

/-- Occurrence counts inside `w` are already determined by `canonChart w` and `w.idxOf s`. -/
theorem count_eq_canonChart_count [DecidableEq α] (w : List α) (s : α) (hs : s ∈ w) :
    w.count s = (canonChart w).count (w.idxOf s) := by
  symm
  refine count_map_eq_of_inj_at w w.idxOf s fun a ha => ?_
  constructor
  · intro h
    have ha_lt : w.idxOf a < w.length := List.idxOf_lt_length_of_mem ha
    have hs_lt : w.idxOf s < w.length := List.idxOf_lt_length_of_mem hs
    rw [← List.getElem_idxOf ha_lt, ← List.getElem_idxOf hs_lt]
    simp only [h]
  · intro h; rw [h]

/-- A local separator-selection predicate depending solely on equality-and-position relations
inside the active unsplit chart `w` (its `canonChart`) and the candidate's first-occurrence slot. -/
def localSepPred [DecidableEq α] (φ : List ℕ → ℕ → Prop) (w : List α) (s : α) : Prop :=
  s ∈ w ∧ φ (canonChart w) (w.idxOf s)

/-- **Theorem 3.1 (`local_chart_sep_equivariant`):**
For every bijection `σ : Equiv.Perm α`, every local separator-selection predicate depending solely on
equality/position relations inside the active unsplit chart `w` commutes with `w.map σ`. -/
theorem local_chart_sep_equivariant [DecidableEq α]
    (φ : List ℕ → ℕ → Prop) (σ : Equiv.Perm α) (w : List α) (s : α) :
    localSepPred φ (w.map σ) (σ s) ↔ localSepPred φ w s := by
  unfold localSepPred
  rw [canonChart_map_perm, Holonics.Compression.Relabelling.idxOf_map_perm]
  simp [List.mem_map, σ.injective.eq_iff]

/-- A local separator selector that picks a winning position inside `w` strictly from `canonChart w`
and returns the symbol occupying that position. -/
def selectLocalSep [DecidableEq α] (choosePos : List ℕ → Option ℕ) (w : List α) : Option α :=
  (choosePos (canonChart w)).bind (fun p => w[p]?)

/-- Every local position-based separator selector commutes strictly with `w.map σ`. -/
theorem local_chart_selector_equivariant [DecidableEq α]
    (choosePos : List ℕ → Option ℕ) (σ : Equiv.Perm α) (w : List α) :
    selectLocalSep choosePos (w.map σ) = (selectLocalSep choosePos w).map σ := by
  unfold selectLocalSep
  rw [canonChart_map_perm]
  cases choosePos (canonChart w) with
  | none => rfl
  | some p => simp [List.getElem?_map]

/-- Splitting an active chart `w` on its chosen local separator `s`. -/
def splitChart [DecidableEq α] (s : α) : List α → List (List α)
  | [] => [[]]
  | x :: xs =>
      if x = s then [] :: splitChart s xs
      else match splitChart s xs with
        | [] => [[x]]
        | h :: t => (x :: h) :: t

/-- Chart splitting itself is strictly `Perm`-equivariant whenever the separator transforms with `σ`. -/
theorem splitChart_map_perm [DecidableEq α] (σ : Equiv.Perm α) (s : α) (w : List α) :
    splitChart (σ s) (w.map σ) = (splitChart s w).map (List.map σ) := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons, splitChart, σ.injective.eq_iff, ih]
      split_ifs with h
      · rfl
      · cases splitChart s xs with
        | nil => rfl
        | cons hd tl => rfl

/-- Record separator of Codec A (`'\n'`). -/
def recSepA : Char := '\n'

/-- Token separator of Codec A (`' '`). -/
def tokSepA : Char := ' '

/-- Cross-role byte cipher `sigma1` swapping `'\n'` and `' '`. -/
def sigma1 : Equiv.Perm Char := Equiv.swap recSepA tokSepA

/-- A separator predicate that globally excludes another codec's fixed separator `tokSep`. -/
def globalExcludedSep (tokSep : Char) (localOk : List Char → Char → Prop)
    (w : List Char) (s : Char) : Prop :=
  s ≠ tokSep ∧ localOk w s

/-- **Theorem 3.2 (`global_cross_codec_exclusion_breaks_equivariance`):**
For any `Perm`-equivariant local separator predicate `localOk` accepting `recSepA` (`'\n'`) on a
chart `w`, globally rejecting `tokSepA` (`' '`) violates `Perm`-equivariance under the cross-role
cipher `sigma1 = Equiv.swap '\n' ' '`. -/
theorem global_cross_codec_exclusion_breaks_equivariance
    (localOk : List Char → Char → Prop)
    (hlocal : ∀ (σ : Equiv.Perm Char) (w : List Char) (s : Char),
      localOk (w.map σ) (σ s) ↔ localOk w s)
    (w : List Char) (hacc : localOk w recSepA) :
    sigma1 recSepA = tokSepA ∧
    localOk (w.map sigma1) (sigma1 recSepA) ∧
    globalExcludedSep tokSepA localOk w recSepA ∧
    ¬ globalExcludedSep tokSepA localOk (w.map sigma1) (sigma1 recSepA) ∧
    ¬ (∀ (σ : Equiv.Perm Char) (u : List Char) (s : Char),
        globalExcludedSep tokSepA localOk (u.map σ) (σ s) ↔
          globalExcludedSep tokSepA localOk u s) := by
  have hmap : sigma1 recSepA = tokSepA := Equiv.swap_apply_left recSepA tokSepA
  have hne : recSepA ≠ tokSepA := by decide
  have hstill : localOk (w.map sigma1) (sigma1 recSepA) := (hlocal sigma1 w recSepA).mpr hacc
  have hgood : globalExcludedSep tokSepA localOk w recSepA := ⟨hne, hacc⟩
  have hbad : ¬ globalExcludedSep tokSepA localOk (w.map sigma1) (sigma1 recSepA) := by
    intro h
    exact h.1 hmap
  have hfail : ¬ (∀ (σ : Equiv.Perm Char) (u : List Char) (s : Char),
      globalExcludedSep tokSepA localOk (u.map σ) (σ s) ↔
        globalExcludedSep tokSepA localOk u s) := by
    intro hall
    exact hbad ((hall sigma1 w recSepA).mpr hgood)
  exact ⟨hmap, hstill, hgood, hbad, hfail⟩

/-- Concrete witness instantiating `global_cross_codec_exclusion_breaks_equivariance` on
`['a', '\n', 'b', '\n', 'c']` with the local multiplicity predicate `2 ≤ count s`. -/
theorem global_cross_codec_concrete_witness :
    let φ : List ℕ → ℕ → Prop := fun c idx => 2 ≤ c.count idx
    let localOk : List Char → Char → Prop := localSepPred φ
    let w : List Char := ['a', '\n', 'b', '\n', 'c']
    sigma1 recSepA = tokSepA ∧
    globalExcludedSep tokSepA localOk w recSepA ∧
    ¬ globalExcludedSep tokSepA localOk (w.map sigma1) (sigma1 recSepA) := by
  dsimp only
  have hmem : recSepA ∈ (['a', '\n', 'b', '\n', 'c'] : List Char) := by decide
  have hcnt : 2 ≤ (canonChart (['a', '\n', 'b', '\n', 'c'] : List Char)).count
      ((['a', '\n', 'b', '\n', 'c'] : List Char).idxOf recSepA) := by
    rw [← count_eq_canonChart_count _ _ hmem]
    decide
  have h := global_cross_codec_exclusion_breaks_equivariance
    (localSepPred (fun c idx => 2 ≤ c.count idx))
    (local_chart_sep_equivariant (fun c idx => 2 ≤ c.count idx))
    ['a', '\n', 'b', '\n', 'c']
    ⟨hmem, hcnt⟩
  exact ⟨h.1, h.2.2.1, h.2.2.2.1⟩

end CodecRelativity

/-! ## Axiom Audit -/

section Audit

#print axioms perm_covariant_bmul_chirality
#print axioms bmulFold_append
#print axioms depth_bmulFold
#print axioms bmulChirality_pair_open_close
#print axioms bmulOrient_perm_covariant
#print axioms index_order_breaks_perm_covariance
#print axioms three_cycle_perm_covariant
#print axioms exchange_three_cycle_contrast_perm_covariant
#print axioms band_gap_escape_and_duality
#print axioms band_gap_escape_below_2_neg_16
#print axioms rollout_splice_union_bound
#print axioms rollout_survival_bernoulli_bound
#print axioms rollout_splice_below_one_per_mille
#print axioms additive_isqrt_leak_refuted
#print axioms c2_spaced_style_leak_witness
#print axioms canonChart_map_perm
#print axioms eq_iff_canonChart_eq
#print axioms count_eq_canonChart_count
#print axioms local_chart_sep_equivariant
#print axioms local_chart_selector_equivariant
#print axioms splitChart_map_perm
#print axioms global_cross_codec_exclusion_breaks_equivariance
#print axioms global_cross_codec_concrete_witness

end Audit

end HolonicsResearch.Physics.CoherentTransport
