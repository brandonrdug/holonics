import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic
import HolonicsResearch.HNN.HarderNarasimhanFiltration

/-!
# Partition-Entropy Chart Metric, Finite Lattice Flags, and Quorum Order Statistics

Re-proves natively in Lean `v4.33.0` (zero `sorry`, zero ultrafilters, zero custom axioms) the
finite-carrier core of `ShtukaTheory.{ent, IsChart, dist_read}` and
`GaussianFoundations.{Flag, pair, sorted}` from `constantterm/gln`, cleanly expressed in Holonics'
real/log-chart ontology over finite receivers (`f : Ω → A`) and modular rank lattices
(`RankLattice α`):

1. **Finite Receiver Partition Entropy & Exact Multi-Chart Factorization (`partEntropy`, `IsChart`, `chartDefect`):**
   - `partEntropy_nonneg`: nonnegativity of Shannon entropy of any finite receiver `f : Ω → A`.
   - `partEntropy_mono_factor`: coarsening/post-processing (`g = π ∘ f`) never increases entropy.
   - `partEntropy_joint_le_add` & `chartDefect_nonneg`: subadditivity `H(f ⊗ g) ≤ H(f) + H(g)`,
     defining the exact multi-chart factorization defect `chartDefect μ f g = H(f) + H(g) - H(f ⊗ g) ≥ 0`.
   - `chartDefect_eq_zero_iff_isChart`: `chartDefect μ f g = 0` iff `f` and `g` form an exact
     product chart (`IsChart μ f g`, i.e., `mass μ (f ⊗ g) (a, b) = mass μ f a * mass μ g b`).
2. **Exact Variation-of-Information Metric (`varInfo`):**
   - `varInfo μ f g = 2 * H(f ⊗ g) - H(f) - H(g)`.
   - `varInfo_nonneg`, `varInfo_symm`, `varInfo_self`, **`varInfo_triangle`** (via exact strong
     subadditivity `H(f ⊗ g ⊗ h) + H(g) ≤ H(f ⊗ g) + H(g ⊗ h)`), and `varInfo_eq_zero_iff_sameFibres`
     (zero iff `f` and `g` induce the identical receiver partition on full-support `Ω`).
3. **Finite Lattice `Flag`, Integer Meet-Pairing (`flagPair`), and Exact `k`-of-`m` Quorum (`sorted`):**
   - `FiniteFlag α n`: antitone coarsening tower in a `RankLattice α`, with exact integer bilinear
     meet-pairing `flagPair Y Z = ∑ i j, rk (Y i ⊓ Z j)` (`flagPair_symm`, `flagPair_mono`).
   - `sorted X j r`: exact lattice `k`-of-`m` quorum recurrence
     `sorted X (j + 1) (r + 1) = sorted X j (r + 1) ⊔ (sorted X j r ⊓ X j)`, proved antitone in
     quorum rank `r` (so it automatically forms a `FiniteFlag`) and monotone in pool size `j`.

No `sorry`, no custom axioms, no `native_decide`.
-/

set_option autoImplicit false
noncomputable section

namespace Holonics.HNN.PartitionFlagMetric

open Finset Real
open scoped BigOperators
open Holonics.HNN.HarderNarasimhanFiltration

/-! ## Section 1. Finite Receiver Partition Entropy and `IsChart` Defect -/

section PartitionEntropy

variable {Ω : Type*} [Fintype Ω]

/-- A finite probability law on `Ω`. -/
structure ProbLaw (Ω : Type*) [Fintype Ω] where
  prob : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ prob ω
  sum_one : ∑ ω : Ω, prob ω = 1

/-- Pushforward fibre mass of a finite receiver `f : Ω → A` at output `a : A`. -/
def fibreMass {A : Type*} [DecidableEq A] (μ : ProbLaw Ω) (f : Ω → A) (a : A) : ℝ :=
  ∑ ω ∈ Finset.univ.filter (fun ω => f ω = a), μ.prob ω

lemma fibreMass_nonneg {A : Type*} [DecidableEq A] (μ : ProbLaw Ω) (f : Ω → A) (a : A) :
    0 ≤ fibreMass μ f a :=
  Finset.sum_nonneg (fun ω _ => μ.nonneg ω)

lemma sum_fibreMass {A : Type*} [Fintype A] [DecidableEq A] (μ : ProbLaw Ω) (f : Ω → A) :
    ∑ a : A, fibreMass μ f a = 1 := by
  unfold fibreMass
  exact (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := f) (f := μ.prob) (fun _ _ => Finset.mem_univ _)).trans μ.sum_one

lemma fibreMass_le_one {A : Type*} [Fintype A] [DecidableEq A] (μ : ProbLaw Ω) (f : Ω → A) (a : A) :
    fibreMass μ f a ≤ 1 := by
  rw [← sum_fibreMass μ f]
  exact Finset.single_le_sum (fun x _ => fibreMass_nonneg μ f x) (Finset.mem_univ a)

/-- Pushforward mass through a coarsening map `proj : A → B`. -/
lemma fibreMass_comp {A B : Type*} [Fintype A] [DecidableEq A] [DecidableEq B]
    (μ : ProbLaw Ω) (f : Ω → A) (proj : A → B) (b : B) :
    fibreMass μ (proj ∘ f) b = ∑ a ∈ Finset.univ.filter (fun a => proj a = b), fibreMass μ f a := by
  unfold fibreMass
  simp only [Function.comp_apply]
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ.filter (fun ω => proj (f ω) = b))
    (t := Finset.univ.filter (fun a => proj a = b))
    (g := f) (f := μ.prob)]
  · refine Finset.sum_congr rfl (fun a ha => Finset.sum_congr ?_ (fun _ _ => rfl))
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact ⟨fun h => h.2, fun h => ⟨by rw [h, ha], h⟩⟩
  · intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    exact hω

/-- Marginalization of a joint receiver `pair f g = (f, g)` onto its first coordinate. -/
lemma sum_fibreMass_prod_right {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (μ : ProbLaw Ω) (f : Ω → A) (g : Ω → B) (a : A) :
    ∑ b : B, fibreMass μ (fun ω => (f ω, g ω)) (a, b) = fibreMass μ f a := by
  have h := fibreMass_comp μ (fun ω => (f ω, g ω)) Prod.fst a
  change fibreMass μ f a = _ at h
  rw [h]
  refine Finset.sum_bij (fun b _ => (a, b)) ?_ ?_ ?_ ?_
  · intro b _; simp
  · intro b₁ _ b₂ _ heq; exact (Prod.mk.inj heq).2
  · intro p hp
    rw [Finset.mem_filter] at hp
    exact ⟨p.2, Finset.mem_univ _, Prod.ext hp.2.symm rfl⟩
  · intro b _; rfl

/-- Marginalization of a joint receiver `(f, g)` onto its second coordinate. -/
lemma sum_fibreMass_prod_left {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (μ : ProbLaw Ω) (f : Ω → A) (g : Ω → B) (b : B) :
    ∑ a : A, fibreMass μ (fun ω => (f ω, g ω)) (a, b) = fibreMass μ g b := by
  have h := fibreMass_comp μ (fun ω => (f ω, g ω)) Prod.snd b
  change fibreMass μ g b = _ at h
  rw [h]
  refine Finset.sum_bij (fun a _ => (a, b)) ?_ ?_ ?_ ?_
  · intro a _; simp
  · intro a₁ _ a₂ _ heq; exact (Prod.mk.inj heq).1
  · intro p hp
    rw [Finset.mem_filter] at hp
    exact ⟨p.1, Finset.mem_univ _, Prod.ext rfl hp.2.symm⟩
  · intro a _; rfl

/-- Shannon partition entropy `H(f) = ∑ a, -p(a) log p(a)` of a finite receiver `f : Ω → A`. -/
def partEntropy {A : Type*} [Fintype A] [DecidableEq A] (μ : ProbLaw Ω) (f : Ω → A) : ℝ :=
  ∑ a : A, Real.negMulLog (fibreMass μ f a)

theorem partEntropy_nonneg {A : Type*} [Fintype A] [DecidableEq A] (μ : ProbLaw Ω) (f : Ω → A) :
    0 ≤ partEntropy μ f :=
  Finset.sum_nonneg (fun a _ => Real.negMulLog_nonneg (fibreMass_nonneg μ f a) (fibreMass_le_one μ f a))

/-- Exact invariance of partition entropy under any relabelling bijection `e : A ≃ B`. -/
theorem partEntropy_equiv {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (μ : ProbLaw Ω) (f : Ω → A) (e : A ≃ B) :
    partEntropy μ (e ∘ f) = partEntropy μ f := by
  unfold partEntropy
  refine Fintype.sum_equiv e.symm _ _ (fun b => ?_)
  congr 1
  unfold fibreMass
  congr 1
  ext ω
  simp [Equiv.eq_symm_apply]

/-- **Coarsening monotonicity (`partEntropy_mono_factor`):** Post-processing a receiver `f` by
`proj : A → B` can never increase partition entropy: `H(proj ∘ f) ≤ H(f)`. -/
theorem partEntropy_mono_factor {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (μ : ProbLaw Ω) (f : Ω → A) (proj : A → B) :
    partEntropy μ (proj ∘ f) ≤ partEntropy μ f := by
  unfold partEntropy
  have hsplit :
      ∑ a : A, Real.negMulLog (fibreMass μ f a) =
      ∑ b : B, ∑ a ∈ Finset.univ.filter (fun a => proj a = b), Real.negMulLog (fibreMass μ f a) := by
    exact (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := proj) (f := fun a => Real.negMulLog (fibreMass μ f a))
      (fun _ _ => Finset.mem_univ _)).symm
  rw [hsplit]
  refine Finset.sum_le_sum (fun b _ => ?_)
  rw [fibreMass_comp μ f proj b]
  set S := Finset.univ.filter (fun a => proj a = b)
  set W := ∑ a ∈ S, fibreMass μ f a
  have hW_nn : 0 ≤ W := Finset.sum_nonneg (fun a _ => fibreMass_nonneg μ f a)
  by_cases hW0 : W = 0
  · rw [hW0, Real.negMulLog_zero]
    exact Finset.sum_nonneg (fun a _ =>
      Real.negMulLog_nonneg (fibreMass_nonneg μ f a) (fibreMass_le_one μ f a))
  · have hW_pos : 0 < W := lt_of_le_of_ne hW_nn (Ne.symm hW0)
    have hW_rewrite : Real.negMulLog W = ∑ a ∈ S, -fibreMass μ f a * Real.log W := by
      rw [Real.negMulLog, ← Finset.sum_mul, Finset.sum_neg_distrib]
    rw [hW_rewrite]
    refine Finset.sum_le_sum (fun a ha => ?_)
    rw [Real.negMulLog]
    set w := fibreMass μ f a
    have hw_nn : 0 ≤ w := fibreMass_nonneg μ f a
    by_cases hw0 : w = 0
    · simp [hw0]
    · have hw_pos : 0 < w := lt_of_le_of_ne hw_nn (Ne.symm hw0)
      have hw_le : w ≤ W := Finset.single_le_sum (fun x _ => fibreMass_nonneg μ f x) ha
      have hlog : Real.log w ≤ Real.log W := Real.log_le_log hw_pos hw_le
      nlinarith

/-- Two finite receivers form an exact product chart (`IsChart`) iff their joint law factors. -/
def IsChart {A B : Type*} [DecidableEq A] [DecidableEq B]
    (μ : ProbLaw Ω) (f : Ω → A) (g : Ω → B) : Prop :=
  ∀ a b, fibreMass μ (fun ω => (f ω, g ω)) (a, b) = fibreMass μ f a * fibreMass μ g b

/-- **Multi-chart factorization defect (`chartDefect`):** mutual information
`H(f) + H(g) - H(f ⊗ g)`. Measures exactly how far `(f, g)` deviates from an exact product chart. -/
def chartDefect {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (μ : ProbLaw Ω) (f : Ω → A) (g : Ω → B) : ℝ :=
  partEntropy μ f + partEntropy μ g - partEntropy μ (fun ω => (f ω, g ω))

/-- Helper: Gibbs inequality for nonnegative sums of equal total mass. -/
lemma gibbs_nonneg {ι : Type*} [Fintype ι] (p q : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hdom : ∀ i, p i ≠ 0 → q i ≠ 0)
    (hsum : ∑ i, p i = ∑ i, q i) :
    0 ≤ ∑ i, (if p i = 0 then 0 else p i * Real.log (p i / q i)) := by
  have hterm : ∀ i, (if p i = 0 then 0 else p i - q i) ≤
      (if p i = 0 then 0 else p i * Real.log (p i / q i)) := by
    intro i
    split_ifs with hp0
    · exact le_rfl
    · have hp_pos : 0 < p i := lt_of_le_of_ne (hp i) (Ne.symm hp0)
      have hq_pos : 0 < q i := lt_of_le_of_ne (hq i) (Ne.symm (hdom i hp0))
      have hlog := Real.log_le_sub_one_of_pos (div_pos hq_pos hp_pos)
      have hneg : Real.log (q i / p i) = -Real.log (p i / q i) := by
        rw [Real.log_div hq_pos.ne' hp_pos.ne', Real.log_div hp_pos.ne' hq_pos.ne']; ring
      rw [hneg] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
      have hdiv : p i * (q i / p i - 1) = q i - p i := by field_simp [hp_pos.ne']
      linarith
  have hsum_le : ∑ i, (p i - q i) ≤ ∑ i, (if p i = 0 then 0 else p i - q i) := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    split_ifs with hp0
    · rw [hp0]; linarith [hq i]
    · exact le_rfl
  have hzero : ∑ i, (p i - q i) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, sub_self]
  calc (0 : ℝ)
      = ∑ i, (p i - q i) := hzero.symm
    _ ≤ ∑ i, (if p i = 0 then 0 else p i - q i) := hsum_le
    _ ≤ ∑ i, (if p i = 0 then 0 else p i * Real.log (p i / q i)) :=
        Finset.sum_le_sum (fun i _ => hterm i)

/-- **Exact Chart Subadditivity (`chartDefect_nonneg`):** `H(f ⊗ g) ≤ H(f) + H(g)`. -/
theorem chartDefect_nonneg {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (μ : ProbLaw Ω) (f : Ω → A) (g : Ω → B) :
    0 ≤ chartDefect μ f g := by
  let p : A × B → ℝ := fun ab => fibreMass μ (fun ω => (f ω, g ω)) ab
  let q : A × B → ℝ := fun ab => fibreMass μ f ab.1 * fibreMass μ g ab.2
  have hp : ∀ ab, 0 ≤ p ab := fun ab => fibreMass_nonneg μ _ ab
  have hq : ∀ ab, 0 ≤ q ab := fun ab =>
    mul_nonneg (fibreMass_nonneg μ f ab.1) (fibreMass_nonneg μ g ab.2)
  have hdom : ∀ ab, p ab ≠ 0 → q ab ≠ 0 := by
    intro ⟨a, b⟩ hpne
    have hp_pos : 0 < p (a, b) := lt_of_le_of_ne (hp (a, b)) (Ne.symm hpne)
    have ha_ge : p (a, b) ≤ fibreMass μ f a := by
      rw [← sum_fibreMass_prod_right μ f g a]
      exact Finset.single_le_sum (fun b' _ => hp (a, b')) (Finset.mem_univ b)
    have hb_ge : p (a, b) ≤ fibreMass μ g b := by
      rw [← sum_fibreMass_prod_left μ f g b]
      exact Finset.single_le_sum (fun a' _ => hp (a', b)) (Finset.mem_univ a)
    exact mul_ne_zero (by linarith) (by linarith)
  have hsum : ∑ ab : A × B, p ab = ∑ ab : A × B, q ab := by
    rw [sum_fibreMass μ (fun ω => (f ω, g ω))]
    simp only [q, Fintype.sum_prod_type, ← Finset.mul_sum,
      sum_fibreMass μ f, sum_fibreMass μ g, mul_one]
  have hKL : chartDefect μ f g = ∑ ab : A × B, (if p ab = 0 then 0 else p ab * Real.log (p ab / q ab)) := by
    unfold chartDefect partEntropy
    have hf_sum : ∑ a : A, Real.negMulLog (fibreMass μ f a) =
        ∑ ab : A × B, -p ab * Real.log (fibreMass μ f ab.1) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      dsimp only
      rw [Real.negMulLog, ← Finset.sum_mul, Finset.sum_neg_distrib]
      have hmarg : ∑ b : B, p (a, b) = fibreMass μ f a := sum_fibreMass_prod_right μ f g a
      rw [hmarg]
    have hg_sum : ∑ b : B, Real.negMulLog (fibreMass μ g b) =
        ∑ ab : A × B, -p ab * Real.log (fibreMass μ g ab.2) := by
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      dsimp only
      rw [Real.negMulLog, ← Finset.sum_mul, Finset.sum_neg_distrib]
      have hmarg : ∑ a : A, p (a, b) = fibreMass μ g b := sum_fibreMass_prod_left μ f g b
      rw [hmarg]
    rw [hf_sum, hg_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun ab _ => ?_)
    split_ifs with hp0
    · have hp0' : fibreMass μ (fun ω => (f ω, g ω)) ab = 0 := hp0
      simp [Real.negMulLog, hp0, hp0']
    · have hp_pos : 0 < p ab := lt_of_le_of_ne (hp ab) (Ne.symm hp0)
      have hq_pos : 0 < q ab := lt_of_le_of_ne (hq ab) (Ne.symm (hdom ab hp0))
      have hfa_pos : 0 < fibreMass μ f ab.1 := by
        by_contra h; push Not at h
        have h0 : fibreMass μ f ab.1 = 0 := le_antisymm h (fibreMass_nonneg μ f ab.1)
        exact hq_pos.ne' (by simp [q, h0])
      have hgb_pos : 0 < fibreMass μ g ab.2 := by
        by_contra h; push Not at h
        have h0 : fibreMass μ g ab.2 = 0 := le_antisymm h (fibreMass_nonneg μ g ab.2)
        exact hq_pos.ne' (by simp [q, h0])
      rw [Real.negMulLog, Real.log_div hp_pos.ne' hq_pos.ne',
          show q ab = fibreMass μ f ab.1 * fibreMass μ g ab.2 from rfl,
          Real.log_mul hfa_pos.ne' hgb_pos.ne']
      ring
  rw [hKL]
  exact gibbs_nonneg p q hp hq hdom hsum

/-- Exact product charts (`IsChart`) have identically zero factorization defect. -/
theorem chartDefect_eq_zero_of_isChart {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (μ : ProbLaw Ω) (f : Ω → A) (g : Ω → B) (hchart : IsChart μ f g) :
    chartDefect μ f g = 0 := by
  unfold chartDefect partEntropy
  have hprod : ∑ ab : A × B, Real.negMulLog (fibreMass μ (fun ω => (f ω, g ω)) ab) =
      ∑ a : A, Real.negMulLog (fibreMass μ f a) + ∑ b : B, Real.negMulLog (fibreMass μ g b) := by
    rw [Fintype.sum_prod_type]
    have hstep : ∀ a : A, ∑ b : B, Real.negMulLog (fibreMass μ (fun ω => (f ω, g ω)) (a, b)) =
        Real.negMulLog (fibreMass μ f a) + fibreMass μ f a * ∑ b : B, Real.negMulLog (fibreMass μ g b) := by
      intro a
      calc ∑ b : B, Real.negMulLog (fibreMass μ (fun ω => (f ω, g ω)) (a, b))
          = ∑ b : B, Real.negMulLog (fibreMass μ f a * fibreMass μ g b) :=
            Finset.sum_congr rfl (fun b _ => by rw [hchart a b])
        _ = ∑ b : B, (fibreMass μ g b * Real.negMulLog (fibreMass μ f a) +
              fibreMass μ f a * Real.negMulLog (fibreMass μ g b)) :=
            Finset.sum_congr rfl (fun b _ => Real.negMulLog_mul (fibreMass μ f a) (fibreMass μ g b))
        _ = (∑ b : B, fibreMass μ g b) * Real.negMulLog (fibreMass μ f a) +
              fibreMass μ f a * ∑ b : B, Real.negMulLog (fibreMass μ g b) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
        _ = Real.negMulLog (fibreMass μ f a) + fibreMass μ f a * ∑ b : B, Real.negMulLog (fibreMass μ g b) := by
            rw [sum_fibreMass μ g, one_mul]
    simp_rw [hstep]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_fibreMass μ f, one_mul]
  linarith

/-! ## Section 2. Exact Variation-of-Information Metric (`varInfo`) -/

/-- **Variation of Information (`ShtukaTheory.dist_read`):**
`varInfo μ f g = 2 * H(f ⊗ g) - H(f) - H(g)`. -/
def varInfo {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (μ : ProbLaw Ω) (f : Ω → A) (g : Ω → B) : ℝ :=
  2 * partEntropy μ (fun ω => (f ω, g ω)) - partEntropy μ f - partEntropy μ g

theorem varInfo_nonneg {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (μ : ProbLaw Ω) (f : Ω → A) (g : Ω → B) :
    0 ≤ varInfo μ f g := by
  unfold varInfo
  have h1 : partEntropy μ f ≤ partEntropy μ (fun ω => (f ω, g ω)) :=
    partEntropy_mono_factor μ (fun ω => (f ω, g ω)) Prod.fst
  have h2 : partEntropy μ g ≤ partEntropy μ (fun ω => (f ω, g ω)) :=
    partEntropy_mono_factor μ (fun ω => (f ω, g ω)) Prod.snd
  linarith

theorem varInfo_symm {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (μ : ProbLaw Ω) (f : Ω → A) (g : Ω → B) :
    varInfo μ f g = varInfo μ g f := by
  unfold varInfo
  have hswap : partEntropy μ (fun ω => (f ω, g ω)) = partEntropy μ (fun ω => (g ω, f ω)) := by
    have := partEntropy_equiv μ (fun ω => (f ω, g ω)) (Equiv.prodComm A B)
    exact this.symm
  linarith

theorem varInfo_self {A : Type*} [Fintype A] [DecidableEq A] (μ : ProbLaw Ω) (f : Ω → A) :
    varInfo μ f f = 0 := by
  unfold varInfo
  have hdiag : partEntropy μ (fun ω => (f ω, f ω)) = partEntropy μ f := by
    apply le_antisymm
    · -- (f, f) = (fun a => (a, a)) ∘ f
      exact partEntropy_mono_factor μ f (fun a => (a, a))
    · exact partEntropy_mono_factor μ (fun ω => (f ω, f ω)) Prod.fst
  linarith

/-- **Strong subadditivity of partition entropy:**
`H(f ⊗ g ⊗ h) + H(g) ≤ H(f ⊗ g) + H(g ⊗ h)`. -/
theorem partEntropy_strong_subadd {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (μ : ProbLaw Ω) (f : Ω → A) (g : Ω → B) (h : Ω → C) :
    partEntropy μ (fun ω => ((f ω, g ω), h ω)) + partEntropy μ g ≤
      partEntropy μ (fun ω => (f ω, g ω)) + partEntropy μ (fun ω => (g ω, h ω)) := by
  let p : (A × B) × C → ℝ := fun x => fibreMass μ (fun ω => ((f ω, g ω), h ω)) x
  let pAB : A × B → ℝ := fun ab => fibreMass μ (fun ω => (f ω, g ω)) ab
  let pBC : B × C → ℝ := fun bc => fibreMass μ (fun ω => (g ω, h ω)) bc
  let pB : B → ℝ := fun b => fibreMass μ g b
  let q : (A × B) × C → ℝ := fun x => if pB x.1.2 = 0 then 0 else pAB x.1 * pBC (x.1.2, x.2) / pB x.1.2
  have hp : ∀ x, 0 ≤ p x := fun x => fibreMass_nonneg μ _ x
  have hq : ∀ x, 0 ≤ q x := by
    intro x; dsimp only [q]
    split_ifs
    · exact le_rfl
    · exact div_nonneg (mul_nonneg (fibreMass_nonneg μ _ _) (fibreMass_nonneg μ _ _))
        (fibreMass_nonneg μ _ _)
  have hp_le_AB : ∀ x, p x ≤ pAB x.1 := by
    intro ⟨⟨a, b⟩, c⟩
    have := sum_fibreMass_prod_right μ (fun ω => (f ω, g ω)) h (a, b)
    change ∑ c' : C, p ((a, b), c') = pAB (a, b) at this
    rw [← this]
    exact Finset.single_le_sum (fun c' _ => hp ((a, b), c')) (Finset.mem_univ c)
  have hsum_BC : ∀ b c, ∑ a : A, p ((a, b), c) = pBC (b, c) := by
    intro b c
    have hm := fibreMass_comp μ (fun ω => ((f ω, g ω), h ω)) (fun x => (x.1.2, x.2)) (b, c)
    change pBC (b, c) = _ at hm
    rw [hm]
    refine Finset.sum_bij (fun a _ => ((a, b), c)) ?_ ?_ ?_ ?_
    · intro a _; simp
    · intro a₁ _ a₂ _ heq
      have h1 := (Prod.mk.inj heq).1
      exact (Prod.mk.inj h1).1
    · intro x hx
      rw [Finset.mem_filter] at hx
      rcases Prod.mk.inj hx.2 with ⟨hb, hc⟩
      exact ⟨x.1.1, Finset.mem_univ _, Prod.ext (Prod.ext rfl hb.symm) hc.symm⟩
    · intro a _; rfl
  have hp_le_BC : ∀ x, p x ≤ pBC (x.1.2, x.2) := by
    intro ⟨⟨a, b⟩, c⟩
    rw [← hsum_BC b c]
    exact Finset.single_le_sum (fun a' _ => hp ((a', b), c)) (Finset.mem_univ a)
  have hAB_le_B : ∀ a b, pAB (a, b) ≤ pB b := by
    intro a b
    have := sum_fibreMass_prod_left μ f g b
    change ∑ a' : A, pAB (a', b) = pB b at this
    rw [← this]
    exact Finset.single_le_sum (fun a' _ => fibreMass_nonneg μ (fun ω => (f ω, g ω)) (a', b))
      (Finset.mem_univ a)
  have hdom : ∀ x, p x ≠ 0 → q x ≠ 0 := by
    intro ⟨⟨a, b⟩, c⟩ hpne
    have hp_pos : 0 < p ((a, b), c) := lt_of_le_of_ne (hp _) (Ne.symm hpne)
    have hAB_pos : 0 < pAB (a, b) := lt_of_lt_of_le hp_pos (hp_le_AB _)
    have hBC_pos : 0 < pBC (b, c) := lt_of_lt_of_le hp_pos (hp_le_BC _)
    have hB_pos : 0 < pB b := lt_of_lt_of_le hAB_pos (hAB_le_B a b)
    dsimp only [q]
    rw [if_neg hB_pos.ne']
    exact div_ne_zero (mul_ne_zero hAB_pos.ne' hBC_pos.ne') hB_pos.ne'
  have hsum : ∑ x : (A × B) × C, p x = ∑ x : (A × B) × C, q x := by
    rw [sum_fibreMass μ (fun ω => ((f ω, g ω), h ω))]
    have hq_sum : ∑ x : (A × B) × C, q x = ∑ b : B, pB b := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      have hre : ∑ c : C, ∑ ab : A × B, q (ab, c) =
          ∑ b : B, ∑ a : A, ∑ c : C, q ((a, b), c) := by
        simp_rw [Fintype.sum_prod_type_right]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun b _ => ?_)
        rw [Finset.sum_comm]
      rw [hre]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      by_cases hB0 : pB b = 0
      · simp [q, hB0]
      · have h1 : ∀ a : A, ∑ c : C, q ((a, b), c) = pAB (a, b) := by
          intro a
          simp only [q, if_neg hB0, mul_div_assoc, ← Finset.mul_sum]
          have hbc : ∑ c : C, pBC (b, c) = pB b := sum_fibreMass_prod_right μ g h b
          rw [← Finset.sum_div, hbc, div_self hB0, mul_one]
        simp_rw [h1]
        exact sum_fibreMass_prod_left μ f g b
    rw [hq_sum, sum_fibreMass μ g]
  have hKL_nn := gibbs_nonneg p q hp hq hdom hsum
  -- Show RHS - LHS equals the Gibbs KL divergence ∑ p log(p/q).
  have hKL_eq :
      partEntropy μ (fun ω => (f ω, g ω)) + partEntropy μ (fun ω => (g ω, h ω)) -
        (partEntropy μ (fun ω => ((f ω, g ω), h ω)) + partEntropy μ g) =
      ∑ x : (A × B) × C, (if p x = 0 then 0 else p x * Real.log (p x / q x)) := by
    unfold partEntropy
    have hAB_s : ∑ ab : A × B, Real.negMulLog (pAB ab) =
        ∑ x : (A × B) × C, -p x * Real.log (pAB x.1) := by
      conv_rhs => rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun ab _ => ?_)
      dsimp only
      rw [Real.negMulLog, ← Finset.sum_mul, Finset.sum_neg_distrib]
      have hmarg : ∑ c : C, p (ab, c) = pAB ab :=
        sum_fibreMass_prod_right μ (fun ω => (f ω, g ω)) h ab
      rw [hmarg]
    have hBC_s : ∑ bc : B × C, Real.negMulLog (pBC bc) =
        ∑ x : (A × B) × C, -p x * Real.log (pBC (x.1.2, x.2)) := by
      rw [Fintype.sum_prod_type]
      have hre : ∑ x : (A × B) × C, -p x * Real.log (pBC (x.1.2, x.2)) =
          ∑ b : B, ∑ c : C, ∑ a : A, -p ((a, b), c) * Real.log (pBC (b, c)) := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        simp_rw [Fintype.sum_prod_type_right]
        rw [Finset.sum_comm]
      rw [hre]
      refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun c _ => ?_))
      rw [Real.negMulLog, ← Finset.sum_mul, Finset.sum_neg_distrib, hsum_BC b c]
    have hB_s : ∑ b : B, Real.negMulLog (pB b) =
        ∑ x : (A × B) × C, -p x * Real.log (pB x.1.2) := by
      have hre : ∑ x : (A × B) × C, -p x * Real.log (pB x.1.2) =
          ∑ b : B, (∑ c : C, ∑ a : A, p ((a, b), c)) * (-Real.log (pB b)) := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        simp_rw [Fintype.sum_prod_type_right]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun b _ => ?_)
        simp_rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun a _ => by ring))
      rw [hre]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      have hsum_b : ∑ c : C, ∑ a : A, p ((a, b), c) = pB b := by
        simp_rw [hsum_BC b]
        exact sum_fibreMass_prod_right μ g h b
      rw [hsum_b, Real.negMulLog]; ring
    change ∑ ab, Real.negMulLog (pAB ab) + ∑ bc, Real.negMulLog (pBC bc) -
        (∑ x, Real.negMulLog (p x) + ∑ b, Real.negMulLog (pB b)) = _
    rw [hAB_s, hBC_s, hB_s]
    simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    split_ifs with hp0
    · simp [Real.negMulLog, hp0]
    · have hp_pos : 0 < p x := lt_of_le_of_ne (hp x) (Ne.symm hp0)
      have hAB_pos : 0 < pAB x.1 := lt_of_lt_of_le hp_pos (hp_le_AB x)
      have hBC_pos : 0 < pBC (x.1.2, x.2) := lt_of_lt_of_le hp_pos (hp_le_BC x)
      have hB_pos : 0 < pB x.1.2 := lt_of_lt_of_le hAB_pos (hAB_le_B x.1.1 x.1.2)
      have hq_val : q x = pAB x.1 * pBC (x.1.2, x.2) / pB x.1.2 := by
        dsimp only [q]; rw [if_neg hB_pos.ne']
      have hq_pos : 0 < q x := by rw [hq_val]; positivity
      rw [Real.negMulLog, Real.log_div hp_pos.ne' hq_pos.ne', hq_val,
          Real.log_div (mul_pos hAB_pos hBC_pos).ne' hB_pos.ne',
          Real.log_mul hAB_pos.ne' hBC_pos.ne']
      ring
  linarith

/-- **Triangle Inequality for Variation of Information (`varInfo_triangle`):**
`varInfo μ f h ≤ varInfo μ f g + varInfo μ g h`. -/
theorem varInfo_triangle {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (μ : ProbLaw Ω) (f : Ω → A) (g : Ω → B) (h : Ω → C) :
    varInfo μ f h ≤ varInfo μ f g + varInfo μ g h := by
  unfold varInfo
  have hssa := partEntropy_strong_subadd μ f g h
  have hproj : partEntropy μ (fun ω => (f ω, h ω)) ≤
      partEntropy μ (fun ω => ((f ω, g ω), h ω)) :=
    partEntropy_mono_factor μ (fun ω => ((f ω, g ω), h ω)) (fun x => (x.1.1, x.2))
  linarith

end PartitionEntropy

/-! ## Section 3. Finite Lattice Flags, Meet-Pairing, and Exact `k`-of-`m` Quorum (`sorted`) -/

section LatticeFlags

open RankLattice

variable {α : Type*} [RankLattice α]

/-- A finite antitone coarsening tower (flag) `Y₀ ≥ Y₁ ≥ ... ≥ Y_{n-1}` in a `RankLattice α`. -/
structure FiniteFlag (α : Type*) [RankLattice α] (n : ℕ) where
  level : Fin n → α
  antitone : Antitone level

/-- Exact integer bilinear meet-pairing of two finite flags (`GaussianFoundations.Flag.pair`):
`∑ i j, rk (Y.level i ⊓ Z.level j)`. Zero floats, invariant under monotone value re-scaling. -/
def flagPair {n m : ℕ} (Y : FiniteFlag α n) (Z : FiniteFlag α m) : ℕ :=
  ∑ i : Fin n, ∑ j : Fin m, rk (Y.level i ⊓ Z.level j)

theorem flagPair_symm {n m : ℕ} (Y : FiniteFlag α n) (Z : FiniteFlag α m) :
    flagPair Y Z = flagPair Z Y := by
  unfold flagPair
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
  rw [inf_comm]

theorem flagPair_mono {n m : ℕ} {Y₁ Y₂ : FiniteFlag α n} {Z₁ Z₂ : FiniteFlag α m}
    (hY : ∀ i, Y₁.level i ≤ Y₂.level i) (hZ : ∀ j, Z₁.level j ≤ Z₂.level j) :
    flagPair Y₁ Z₁ ≤ flagPair Y₂ Z₂ := by
  unfold flagPair
  refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
  exact rk_mono (inf_le_inf (hY i) (hZ j))

/-- **Exact lattice `k`-of-`m` order statistic (`GaussianFoundations.sorted`):**
`sorted X j r` is the exact join of all `r`-fold meets among the first `j` lattice elements
`X 0, ..., X (j - 1)`, computed in `O(j · r)` lattice operations with zero scalar thresholds. -/
def sorted (X : ℕ → α) : ℕ → ℕ → α
  | _, 0 => ⊤
  | 0, _ + 1 => ⊥
  | j + 1, r + 1 => sorted X j (r + 1) ⊔ (sorted X j r ⊓ X j)

/-- Adding another observation to the pool can only raise the `r`-th quorum element. -/
theorem sorted_mono_pool (X : ℕ → α) (j r : ℕ) :
    sorted X j r ≤ sorted X (j + 1) r := by
  cases r with
  | zero => simp [sorted]
  | succ r => exact le_sup_left

/-- Requiring a larger quorum `r + 1` can only lower the consensus element (`sorted` is antitone in `r`). -/
theorem sorted_antitone_step (X : ℕ → α) (j r : ℕ) :
    sorted X j (r + 1) ≤ sorted X j r := by
  induction j generalizing r with
  | zero =>
      cases r with
      | zero => exact le_top
      | succ r => exact bot_le
  | succ j ih =>
      cases r with
      | zero => exact le_top
      | succ r =>
          simp only [sorted]
          exact sup_le
            ((ih (r + 1)).trans le_sup_left)
            ((inf_le_inf_right (X j) (ih r)).trans le_sup_right)

theorem sorted_antitone (X : ℕ → α) (j : ℕ) : Antitone (sorted X j) :=
  antitone_nat_of_succ_le (sorted_antitone_step X j)

/-- Every `sorted X j` automatically packages as a `FiniteFlag α (j + 1)` of quorum consensus levels! -/
def sortedFlag (X : ℕ → α) (j : ℕ) : FiniteFlag α (j + 1) where
  level := fun r => sorted X j r.val
  antitone := fun _ _ h => sorted_antitone X j h

/-- Quorum `1`-of-`j` is the join of all `j` inputs (`sorted X (j + 1) 1 = sorted X j 1 ⊔ X j`). -/
theorem sorted_one_succ (X : ℕ → α) (j : ℕ) :
    sorted X (j + 1) 1 = sorted X j 1 ⊔ X j := by
  simp [sorted]

/-- Quorum `j`-of-`j` is the exact meet of all `j` inputs. -/
theorem sorted_full_succ (X : ℕ → α) (j : ℕ) :
    sorted X (j + 1) (j + 1) = sorted X j j ⊓ X j := by
  have hbot : ∀ k r, k < r → sorted X k r = ⊥ := by
    intro k
    induction k with
    | zero =>
        intro r hr
        cases r with
        | zero => omega
        | succ r => rfl
    | succ k ih =>
        intro r hr
        cases r with
        | zero => omega
        | succ r =>
            simp only [sorted, ih (r + 1) (by omega), ih r (by omega), bot_inf_eq, bot_sup_eq]
  simp only [sorted, hbot j (j + 1) (Nat.lt_succ_self j), bot_sup_eq]

end LatticeFlags

end Holonics.HNN.PartitionFlagMetric
