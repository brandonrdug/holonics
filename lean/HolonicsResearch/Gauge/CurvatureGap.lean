import Mathlib

/-!
# Curvature gives a gap: a chain that contracts slopes has every mode but the constant below the contraction

[proved-standard] Source: the record of December 5 on curvature and the gap
(`research/records/2026-12-05_A_CHAIN_THAT_SHRINKS_EVERY_SLOPE_HAS_ITS_GAP_AND_STRONG_COUPLING_IS_THE_INFLUENCE_BELOW_ONE.md`),
step 5b of landmark 5 of the plan for the five statements. The statement is Ollivier's (*Ricci curvature of Markov chains on
metric spaces*, arXiv math/0701886: positive curvature gives a spectral gap) and Dobrushin's (contraction by a coupling); the
proofs here are written from the definitions.

What is proved.

1. **Contraction bounds every mode** (`mode_le_of_contraction`): on a finite metric space, if a map of functions sends every
   `K`-Lipschitz function to a `c·K`-Lipschitz one, then every function it multiplies by `μ` that is not constant has `‖μ‖ ≤ c`.
   The proof reads the slope at the pair where the function is steepest.
2. **A coupling contracts** (`contraction_of_coupling`): if the steps from `x` and from `y` can be coupled with mean distance at
   most `c·d(x, y)`, the chain sends `K`-Lipschitz functions to `c·K`-Lipschitz ones. Curvature is `κ = 1 − c`.
3. **Moves with a matching** (`contraction_of_moves`): the same for a chain that applies one of finitely many moves, the moves at
   `x` matched to the moves at `y` by a bijection.
4. **A group's own translations see no curvature** (`translation_flat`): with an invariant distance, the common translation keeps
   every distance, so the matching by the same move gives `c = 1` exactly. A ring is flat to this coupling.
5. **The cube's gap is its curvature** (`cube_contracts`, `cube_mode_le`, `cube_mode_sharp`): the chain on `n` bits that resets
   one bit at random contracts by `1 − 1/n`, so every mode but the constant is at most `1 − 1/n`, and the first bit's sign is a
   mode with multiple exactly `1 − 1/n`.
6. **Strong coupling is an influence below one** (`dobrushin_cost`): resetting one site at random, where site `i`'s new value
   disagrees between two configurations with weight at most `∑_j C i j` over the sites `j` where they differ, costs at most
   `(1 − (1 − α)/n)·d` when every column of influences sums to at most `α`. The curvature is `(1 − α)/n`, positive exactly when
   `α < 1`: the resetting of each site from its own law is the curvature, the influence is what the action's coupling takes
   from it. This is the discrete form of Shen, Zhu and Zhu's condition `Ric − Hess S ≥ K_S > 0` (arXiv 2204.12737).

Limits: the symmetric group's coupling (the edge's transposition matched to staying, every other transposition to its conjugate
by the edge; curvature `2/(k+1)` with `k` transpositions, the record's receipts) is not built, nor is the step from edges to all
pairs on a graph; a heat bath's coupling from its conditional laws (total variation) is taken as the hypothesis of
`dobrushin_cost`, not built.

Computational object: a receiver whose step shrinks every slope; the shrink is a floor under the slowest mode.

Consumers: atlas `ym.curvature-gives-the-gap`.

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Holonics.Gauge.CurvatureGap

open Finset

/-! ## 1. Contraction bounds every mode -/

section Gap

variable {X : Type*} [Fintype X] [MetricSpace X]

/-- [proved-standard] **Contraction bounds every mode**: if `P` sends every `K`-Lipschitz function to a `c·K`-Lipschitz one, then
every function that `P` multiplies by `μ` and that is not constant has `‖μ‖ ≤ c`. -/
theorem mode_le_of_contraction (P : (X → ℂ) → (X → ℂ)) (c : NNReal)
    (hP : ∀ (f : X → ℂ) (K : NNReal), LipschitzWith K f → LipschitzWith (c * K) (P f))
    {f : X → ℂ} {μ : ℂ} (hf : P f = μ • f) {x y : X} (hxy : f x ≠ f y) : ‖μ‖ ≤ c := by
  classical
  set S : Finset (X × X) := univ.filter (fun q => q.1 ≠ q.2) with hS
  have hxy' : x ≠ y := fun h => hxy (h ▸ rfl)
  have hmem : (x, y) ∈ S := by simp [hS, hxy']
  set g : X × X → ℝ := fun q => ‖f q.1 - f q.2‖ / dist q.1 q.2 with hg
  obtain ⟨q, hqS, hq⟩ := S.exists_max_image g ⟨_, hmem⟩
  have hq1 : q.1 ≠ q.2 := by simpa [hS] using hqS
  have hdq : 0 < dist q.1 q.2 := dist_pos.mpr hq1
  set L : ℝ := g q with hLdef
  have hL0 : 0 ≤ L := div_nonneg (norm_nonneg _) dist_nonneg
  have hLpos : 0 < L := by
    have : 0 < g (x, y) := div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)) (dist_pos.mpr hxy')
    exact lt_of_lt_of_le this (hq _ hmem)
  have hlip : LipschitzWith (Real.toNNReal L) f := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [Real.coe_toNNReal _ hL0]
    by_cases hab : a = b
    · subst hab; simp
    · have hd : 0 < dist a b := dist_pos.mpr hab
      have h1 : g (a, b) ≤ L := hq (a, b) (by simp [hS, hab])
      rw [dist_eq_norm]
      simp only [hg] at h1
      rwa [div_le_iff₀ hd] at h1
  have h2 := (hP f _ hlip).dist_le_mul q.1 q.2
  rw [hf, dist_eq_norm] at h2
  simp only [Pi.smul_apply, ← smul_sub, norm_smul] at h2
  rw [NNReal.coe_mul, Real.coe_toNNReal _ hL0] at h2
  have hnq : ‖f q.1 - f q.2‖ = L * dist q.1 q.2 := by
    simp only [hLdef, hg]
    field_simp
  rw [hnq] at h2
  have hpos : 0 < L * dist q.1 q.2 := mul_pos hLpos hdq
  nlinarith

end Gap

/-! ## 2. A coupling contracts -/

section Coupling

variable {X : Type*} [Fintype X] [PseudoMetricSpace X]

/-- [definition] The chain of a kernel `p`: `(P f)(x) = ∑_z p(x, z)·f(z)`. -/
noncomputable def chain (p : X → X → ℝ) (f : X → ℂ) : X → ℂ := fun x => ∑ z, (p x z : ℂ) * f z

/-- [proved-standard] **A coupling contracts**: if for every `x` and `y` some coupling `π` of the steps from `x` and from `y` has
mean distance at most `c·d(x, y)`, the chain sends `K`-Lipschitz functions to `c·K`-Lipschitz ones. -/
theorem contraction_of_coupling (p : X → X → ℝ) (c : NNReal)
    (hπ : ∀ x y, ∃ π : X → X → ℝ, (∀ z w, 0 ≤ π z w) ∧ (∀ z, ∑ w, π z w = p x z) ∧ (∀ w, ∑ z, π z w = p y w) ∧
      ∑ z, ∑ w, π z w * dist z w ≤ c * dist x y) :
    ∀ (f : X → ℂ) (K : NNReal), LipschitzWith K f → LipschitzWith (c * K) (chain p f) := by
  intro f K hf
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  obtain ⟨π, h0, h1, h2, hc⟩ := hπ x y
  have hdiff : chain p f x - chain p f y = ∑ z, ∑ w, (π z w : ℂ) * (f z - f w) := by
    simp only [chain, mul_sub, Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun z _ => ?_
      rw [← Finset.sum_mul, ← h1 z]
      push_cast
      rfl
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Finset.sum_mul, ← h2 w]
      push_cast
      rfl
  rw [dist_eq_norm, hdiff]
  calc ‖∑ z, ∑ w, (π z w : ℂ) * (f z - f w)‖ ≤ ∑ z, ∑ w, ‖(π z w : ℂ) * (f z - f w)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => norm_sum_le _ _)
    _ ≤ ∑ z, ∑ w, π z w * (K * dist z w) := by
        refine Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun w _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (h0 z w), ← dist_eq_norm]
        exact mul_le_mul_of_nonneg_left (hf.dist_le_mul z w) (h0 z w)
    _ = K * ∑ z, ∑ w, π z w * dist z w := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        ring
    _ ≤ K * (c * dist x y) := by gcongr
    _ = ((c * K : NNReal) : ℝ) * dist x y := by push_cast; ring

end Coupling

/-! ## 3. Moves with a matching -/

section Moves

variable {X : Type*} [PseudoMetricSpace X] {M : Type*} [Fintype M] [Nonempty M]

/-- [definition] The chain of finitely many moves: the mean of `f` over the moves. -/
noncomputable def moveChain (mv : M → X → X) (f : X → ℂ) : X → ℂ :=
  fun x => (Fintype.card M : ℂ)⁻¹ * ∑ m, f (mv m x)

/-- [proved-standard] **Moves with a matching contract**: if for every `x` and `y` a bijection `σ` of the moves keeps the mean
distance `(1/|M|)·∑_m d(m x, σ(m) y)` at most `c·d(x, y)`, the chain of the moves contracts slopes by `c`. -/
theorem contraction_of_moves (mv : M → X → X) (c : NNReal)
    (hc : ∀ x y, ∃ σ : M ≃ M, (Fintype.card M : ℝ)⁻¹ * ∑ m, dist (mv m x) (mv (σ m) y) ≤ c * dist x y) :
    ∀ (f : X → ℂ) (K : NNReal), LipschitzWith K f → LipschitzWith (c * K) (moveChain mv f) := by
  intro f K hf
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  obtain ⟨σ, hσ⟩ := hc x y
  have hM : (0 : ℝ) < Fintype.card M := by exact_mod_cast Fintype.card_pos
  have hre : moveChain mv f x - moveChain mv f y =
      (Fintype.card M : ℂ)⁻¹ * ∑ m, (f (mv m x) - f (mv (σ m) y)) := by
    simp only [moveChain, Finset.sum_sub_distrib, mul_sub]
    congr 2
    exact (Equiv.sum_comp σ (fun m => f (mv m y))).symm
  rw [dist_eq_norm, hre]
  calc ‖(Fintype.card M : ℂ)⁻¹ * ∑ m, (f (mv m x) - f (mv (σ m) y))‖
      ≤ (Fintype.card M : ℝ)⁻¹ * ∑ m, ‖f (mv m x) - f (mv (σ m) y)‖ := by
        rw [norm_mul, norm_inv, Complex.norm_natCast]
        gcongr
        exact norm_sum_le _ _
    _ ≤ (Fintype.card M : ℝ)⁻¹ * ∑ m, K * dist (mv m x) (mv (σ m) y) := by
        gcongr with m
        rw [← dist_eq_norm]
        exact hf.dist_le_mul _ _
    _ = K * ((Fintype.card M : ℝ)⁻¹ * ∑ m, dist (mv m x) (mv (σ m) y)) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ K * (c * dist x y) := by gcongr
    _ = ((c * K : NNReal) : ℝ) * dist x y := by push_cast; ring

/-- [proved-standard] **A group's own translations see no curvature**: with an invariant distance, matching each translation to
itself keeps the mean distance at `d(x, y)` exactly, so this coupling gives `c = 1`. -/
theorem translation_flat {G : Type*} [AddGroup G] [PseudoMetricSpace G]
    (hinv : ∀ a x y : G, dist (x + a) (y + a) = dist x y) (s : M → G) (x y : G) :
    (Fintype.card M : ℝ)⁻¹ * ∑ m, dist (x + s m) (y + s m) = dist x y := by
  have hM : (Fintype.card M : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [hinv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

end Moves

section MovesGap

variable {X : Type*} [Fintype X] [MetricSpace X] {M : Type*} [Fintype M] [Nonempty M]

/-- [proved-standard] **Curvature gives a gap, for moves**: under the matching condition with constant `c`, every mode of the
chain of moves but the constant has multiple at most `c`. -/
theorem mode_le_of_moves (mv : M → X → X) (c : NNReal)
    (hc : ∀ x y, ∃ σ : M ≃ M, (Fintype.card M : ℝ)⁻¹ * ∑ m, dist (mv m x) (mv (σ m) y) ≤ c * dist x y)
    {f : X → ℂ} {μ : ℂ} (hf : moveChain mv f = μ • f) {x y : X} (hxy : f x ≠ f y) : ‖μ‖ ≤ c :=
  mode_le_of_contraction (moveChain mv) c (contraction_of_moves mv c hc) hf hxy

end MovesGap

/-! ## 4. The cube -/

section Cube

open Hamming

variable {n : ℕ}

/-- [definition] The cube of `n` bits with the Hamming distance. -/
abbrev Cube (n : ℕ) := Hamming (fun _ : Fin n => Bool)

/-- [definition] Reset bit `i` to `b`. -/
def reset (q : Fin n × Bool) (x : Cube n) : Cube n := toHamming (Function.update (ofHamming x) q.1 q.2)

theorem hammingDist_reset (i : Fin n) (b : Bool) (x y : Fin n → Bool) :
    hammingDist (Function.update x i b) (Function.update y i b) + (if x i ≠ y i then 1 else 0) = hammingDist x y := by
  classical
  unfold hammingDist
  have hset : (univ.filter fun j => Function.update x i b j ≠ Function.update y i b j) =
      (univ.filter fun j => x j ≠ y j).erase i := by
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [hset]
  split_ifs with h
  · exact Finset.card_erase_add_one (by simpa using h)
  · rw [add_zero, Finset.erase_eq_of_notMem (by simpa using h)]

theorem sum_reset_dist (x y : Cube n) :
    ∑ q : Fin n × Bool, dist (reset q x) (reset q y) = 2 * ((n : ℝ) - 1) * dist x y := by
  classical
  have h1 : ∀ q : Fin n × Bool, dist (reset q x) (reset q y) =
      (hammingDist (ofHamming x) (ofHamming y) : ℝ) - (if ofHamming x q.1 ≠ ofHamming y q.1 then 1 else 0) := by
    intro q
    rw [Hamming.dist_eq_hammingDist, reset, reset, ofHamming_toHamming, ofHamming_toHamming,
      ← hammingDist_reset q.1 q.2 (ofHamming x) (ofHamming y)]
    push_cast
    split_ifs <;> simp
  have h2 : ∑ i : Fin n, (if ofHamming x i ≠ ofHamming y i then (1 : ℝ) else 0) =
      (hammingDist (ofHamming x) (ofHamming y) : ℝ) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    rfl
  rw [Fintype.sum_prod_type]
  simp only [h1, Fintype.sum_bool]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, h2, Hamming.dist_eq_hammingDist]
  ring

/-- [proved-standard] **The cube contracts by `1 − 1/n`**: matching each reset to itself. -/
theorem cube_contracts (hn : 0 < n) (x y : Cube n) :
    (Fintype.card (Fin n × Bool) : ℝ)⁻¹ * ∑ q : Fin n × Bool, dist (reset q x) (reset q y) =
      (1 - 1 / (n : ℝ)) * dist x y := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [sum_reset_dist, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  push_cast
  field_simp

theorem cube_c_coe (hn : 0 < n) : (((1 - 1 / (n : ℝ)).toNNReal : NNReal) : ℝ) = 1 - 1 / (n : ℝ) := by
  apply Real.coe_toNNReal
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [sub_nonneg, div_le_one (by linarith)]
  exact this

/-- [proved-standard] **Every mode of the cube but the constant is at most `1 − 1/n`.** -/
theorem cube_mode_le [NeZero n] {f : Cube n → ℂ} {μ : ℂ} (hf : moveChain reset f = μ • f) {x y : Cube n}
    (hxy : f x ≠ f y) : ‖μ‖ ≤ 1 - 1 / (n : ℝ) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have := mode_le_of_moves reset (1 - 1 / (n : ℝ)).toNNReal
    (fun x y => ⟨Equiv.refl _, by simp only [Equiv.refl_apply]; rw [cube_c_coe hn, cube_contracts hn]⟩) hf hxy
  rwa [cube_c_coe hn] at this

/-- [definition] The sign of the first bit. -/
def firstSign (x : Cube (n + 1)) : ℂ := if ofHamming x 0 then -1 else 1

/-- [proved-standard] **The bound is reached**: the sign of the first bit is a mode with multiple exactly `1 − 1/(n+1)`. -/
theorem cube_mode_sharp : moveChain reset (firstSign (n := n)) = ((1 - 1 / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) • firstSign := by
  funext x
  have hreset : ∀ q : Fin (n + 1) × Bool, firstSign (reset q x) =
      if q.1 = 0 then (if q.2 then -1 else 1) else firstSign x := by
    rintro ⟨i, b⟩
    by_cases hi : i = 0
    · subst hi
      cases b <;> simp [firstSign, reset]
    · have h0 : ofHamming (reset (i, b) x) 0 = ofHamming x 0 := by
        simp only [reset, Hamming.ofHamming_toHamming]
        exact Function.update_of_ne (Ne.symm hi) _ _
      simp only [firstSign, hi, if_false, h0]
  simp only [moveChain, hreset, Fintype.sum_prod_type, Fintype.sum_bool]
  rw [Fin.sum_univ_succ]
  simp only [if_true, Fin.succ_ne_zero, if_false, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul, Pi.smul_apply, smul_eq_mul]
  push_cast
  field_simp
  ring

end Cube

/-! ## 5. Strong coupling: the influence below one -/

/-- [proved-standard] **Strong coupling is an influence below one (Dobrushin)**: resetting a site chosen at random among `n`,
when the new value at `i` disagrees with weight at most `∑_(j ∈ D) C i j` and the other differing sites stay, costs at most
`(1 − (1 − α)/n)·|D|` where every column of influences sums to at most `α`. -/
theorem dobrushin_cost {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (D : Finset ι) (C : ι → ι → ℝ)
    {α : ℝ} (hα : ∀ j, ∑ i, C i j ≤ α) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ i, (((D.erase i).card : ℝ) + ∑ j ∈ D, C i j) ≤
      (1 - (1 - α) / Fintype.card ι) * D.card := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h1 : ∑ i, ((D.erase i).card : ℝ) = (Fintype.card ι : ℝ) * D.card - D.card := by
    have : ∀ i, ((D.erase i).card : ℝ) = D.card - (if i ∈ D then 1 else 0) := by
      intro i
      split_ifs with h
      · rw [Finset.card_erase_of_mem h, Nat.cast_sub (Finset.card_pos.mpr ⟨i, h⟩)]; simp
      · rw [Finset.erase_eq_of_notMem h]; simp
    simp only [this, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Finset.sum_ite_mem, Finset.univ_inter, mul_one]
  have h2 : ∑ i, ∑ j ∈ D, C i j ≤ α * D.card := by
    rw [Finset.sum_comm]
    calc ∑ j ∈ D, ∑ i, C i j ≤ ∑ j ∈ D, α := Finset.sum_le_sum fun j _ => hα j
      _ = α * D.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [Finset.sum_add_distrib, h1]
  rw [inv_mul_le_iff₀ hn]
  have : (Fintype.card ι : ℝ) * ((1 - (1 - α) / Fintype.card ι) * D.card) =
      (Fintype.card ι : ℝ) * D.card - D.card + α * D.card := by
    field_simp
    ring
  rw [this]
  linarith

end Holonics.Gauge.CurvatureGap
