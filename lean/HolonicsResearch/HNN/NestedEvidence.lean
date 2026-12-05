import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Module.Basic
import Mathlib.Tactic

/-!
# Nested evidence: increments telescope on a chain, and the joints are where it is counted twice

The level's face (`docs/THE_LEVEL.md`, the face line; `crates/hnn/src/level.rs`, `Level::by_gain` and `Level::references`; the
level record of December 5, §§23, 26 and 27) reads each standing contact `c` by what it adds over the contact it extends,
`w_c (ℓ_c − ℓ_ref(c))`, where before it took every contact's whole ratio `ℓ_c`. Two things were asked of Lean: that the
increments with exponents of one telescope to the deepest contact's own ratio, and a bound on how a product of nested experts
counts the same evidence again. This file proves both, and then says where the count goes wrong once the contacts are not a
chain: at the joints.

[proved-standard; formal-checked] What is proved.

1. **The chain.** `joint_increments_telescope`: `ℓ₀ + Σ_(j<k) (ℓ_(j+1) − ℓ_j) = ℓ_k`. `exponent_residual`: with exponents
   `w_j` the face is `ℓ_k + Σ_j (w_j − 1)(ℓ_(j+1) − ℓ_j)`, so what the exponents change is the `(w − 1)`-weighted increments
   and nothing else. `loop_holonomy`: around a closed path of contacts the same weighted sum is all that remains, so exponents
   of one are flat and any other exponent is curvature on the loop.
2. **Whole ratios count again.** `whole_ratios_count_again`: `Σ_(j<k) (ℓ_(j+1) − ℓ₀) = Σ_(i<k) (k − i)(ℓ_(i+1) − ℓ_i)`. The
   increment that enters at depth `i + 1` is counted once by every contact at or below it, `k − i` times.
   `calibrating_exponent`: on one symbol whose increments are not negative, the one exponent that turns the whole-ratio sum into
   the deepest ratio is `w* = Σd / Σ(k − i)d`, the inverse of the increments' mean multiplicity, and it lies in `[1/k, 1]`
   (one when all the evidence enters at the deepest step, `1/k` when all of it enters at the first). An exponent near `0.3`
   says the evidence on the arrived symbol is counted about three times. `sibling_exponent_floor`: `m` contacts extending one
   reference whose increments each lie in `[0, D]`, `D` the increment of their joint context, need an exponent of at least
   `1/m`; `sibling_exponent_redundant`: exactly `1/m` when each carries all of `D`.
3. **The forest of references.** Each contact keeps one reference, so the references form a forest. `forest_face_coefficients`:
   with exponents of one the face is `Σ_c (1 − ch(c)) ℓ_c`, `ch(c)` the number of contacts whose reference is `c`.
   `forest_coefficients_count_roots`: those coefficients sum to the number of contacts with no reference, the forest's
   vertices less its edges.
4. **What each piece of evidence is counted.** Write each contact's ratio as the sum of the interaction terms it sees,
   `ℓ_c = Σ_(t below c) φ_t` (any family of ratios has such terms, by inclusion–exclusion over its sources; not proved here). `face_counts`: a face
   `Σ_c κ_c ℓ_c` counts `φ_t` by the sum of `κ` over the contacts above `t`. `counting_face_counts_each_once`: if that sum is
   one over every standing contact (counting numbers) and every term has a least standing contact above it, the face is
   `Σ_t φ_t`, each term once. `forest_upset_weight`: the forest's coefficients summed over the contacts above `s` are the
   number of those contacts whose reference is not above `s`: `s` itself, and every **joint** above `s` whose reference took
   another branch. So the forest counts the evidence of `s` once per such joint, and is a set of counting numbers exactly where
   no joint leaves a branch.
5. **The diamond.** `diamond_face`, `diamond_forest_counts_twice`, `diamond_counting_once`: contacts `{1}`, `{1,2}`, `{1,3}`, `{1,2,3}`, the
   last extending `{1,2}`. The forest's coefficients are `(−1, 0, 1, 1)`: the face is `ℓ_123 + ℓ_13 − ℓ_1`, and the evidence of
   source 3 (everything at or above `{1,3}`) is counted twice. The counting numbers are `(0, 0, 0, 1)`: the face is `ℓ_123`.
6. **Curvature sits at the joints.** `angle_defect_at_joints`: a closed polyhedral surface whose faces are flat polygons, with
   angles counted in half-turns (a face with `n` corners has `n − 2`, a full turn at a vertex is `2`), has total defect
   `2V − Σ_f (n_f − 2) = 2(V − E + F)`. The faces carry no curvature; all of it sits at the vertices, and its total is fixed by
   the same count of vertices less edges (plus faces) as item 3.

The reading for the level (`agent-inferred`; a premise to read on saved states, not measured here). With `by_gain` the chain's
multiplicity is one, so calibrated exponents near one are what a chain predicts; §27 reads them still at 0.2 to 0.4. Item 4
names two places where evidence is still counted again, both joints. A standing contact with two standing parents keeps one
reference and counts the other branch again (the diamond); counting numbers over the contacts that hold the place, computed by
inclusion–exclusion on their sources, remove it where those contacts are closed under shared sources. Siblings that extend one
reference and carry the same evidence lack the negative interaction of their joint, which is not standing; there the exponent
is the only thing that shrinks, to `1/m` for `m` siblings carrying it all (item 2). Reading, at each place, the forest's
up-set roots and the siblings holding it tells the two apart.

Sources, `from training`: telescoping and summation by parts; inclusion–exclusion and the Möbius function of a finite order
(Rota 1964); counting numbers of a region graph and Kikuchi's cluster variation method (Kikuchi 1951; Yedidia, Freeman and
Weiss 2005); Descartes' total angle defect. The readings on the machine are `agent-inferred`.

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Holonics.HNN.NestedEvidence

open Finset

section Chain

variable {G : Type*} [AddCommGroup G]

/-- [proved-standard; formal-checked] **The increments telescope:** on a chain of nested contacts the joint increments with
exponents of one sum, over the shallowest contact's ratio, to the deepest contact's own ratio. -/
theorem joint_increments_telescope (ℓ : ℕ → G) (k : ℕ) :
    ℓ 0 + ∑ j ∈ range k, (ℓ (j + 1) - ℓ j) = ℓ k := by
  rw [sum_range_sub]
  abel

/-- [proved-standard; formal-checked] **What the exponents change:** only the `(w − 1)`-weighted increments. -/
theorem exponent_residual {R : Type*} [Ring R] [Module R G] (ℓ : ℕ → G) (w : ℕ → R) (k : ℕ) :
    ℓ 0 + ∑ j ∈ range k, w j • (ℓ (j + 1) - ℓ j)
      = ℓ k + ∑ j ∈ range k, (w j - 1) • (ℓ (j + 1) - ℓ j) := by
  have h := joint_increments_telescope ℓ k
  have e : ∀ j ∈ range k, w j • (ℓ (j + 1) - ℓ j) = (w j - 1) • (ℓ (j + 1) - ℓ j) + (ℓ (j + 1) - ℓ j) := by
    intro j _
    rw [sub_smul, one_smul]
    abel
  rw [sum_congr rfl e, sum_add_distrib, ← h]
  abel

/-- [proved-standard; formal-checked] **Exponents of one are flat:** around a closed path of contacts the weighted increments
sum to the `(w − 1)`-weighted increments alone. -/
theorem loop_holonomy {α R : Type*} [Ring R] [Module R G] (ℓ : α → G) (v : ℕ → α) (w : ℕ → R) (n : ℕ)
    (hloop : v n = v 0) :
    ∑ i ∈ range n, w i • (ℓ (v (i + 1)) - ℓ (v i))
      = ∑ i ∈ range n, (w i - 1) • (ℓ (v (i + 1)) - ℓ (v i)) := by
  have h : ∑ i ∈ range n, (ℓ (v (i + 1)) - ℓ (v i)) = 0 := by
    rw [sum_range_sub (fun i => ℓ (v i)), hloop, sub_self]
  simp only [sub_smul, one_smul, sum_sub_distrib, h, sub_zero]

/-- [proved-standard; formal-checked] **Whole ratios count again:** the increment entering at depth `i + 1` is counted by
every contact at or below it, `k − i` times. -/
theorem whole_ratios_count_again (ℓ : ℕ → G) (k : ℕ) :
    ∑ j ∈ range k, (ℓ (j + 1) - ℓ 0) = ∑ i ∈ range k, (k - i) • (ℓ (i + 1) - ℓ i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hs : ∀ i ∈ range k, (k + 1 - i) • (ℓ (i + 1) - ℓ i)
        = (k - i) • (ℓ (i + 1) - ℓ i) + (ℓ (i + 1) - ℓ i) := by
      intro i hi
      rw [mem_range] at hi
      rw [show k + 1 - i = (k - i) + 1 by omega, succ_nsmul]
    rw [sum_range_succ, ih, sum_range_succ (fun i => (k + 1 - i) • (ℓ (i + 1) - ℓ i)), sum_congr rfl hs,
      sum_add_distrib, sum_range_sub, show k + 1 - k = 1 by omega, one_smul]
    abel

end Chain

section Exponent

/-- [proved-standard; formal-checked] **The calibrating exponent** on one symbol with increments `d_i ≥ 0`: it is the inverse
of their mean multiplicity, between `1/k` and `1`. -/
theorem calibrating_exponent (d : ℕ → ℝ) (k : ℕ) (hd : ∀ i ∈ range k, 0 ≤ d i)
    (hpos : 0 < ∑ i ∈ range k, d i) :
    1 / (k : ℝ) ≤ (∑ i ∈ range k, d i) / ∑ i ∈ range k, ((k - i : ℕ) : ℝ) * d i ∧
      (∑ i ∈ range k, d i) / ∑ i ∈ range k, ((k - i : ℕ) : ℝ) * d i ≤ 1 := by
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp at hpos
    · exact h
  have hlo : ∑ i ∈ range k, d i ≤ ∑ i ∈ range k, ((k - i : ℕ) : ℝ) * d i := by
    apply sum_le_sum
    intro i hi
    have hi' := mem_range.mp hi
    have h1 : (1 : ℝ) ≤ ((k - i : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k - i by omega)
    nlinarith [hd i hi]
  have hhi : ∑ i ∈ range k, ((k - i : ℕ) : ℝ) * d i ≤ (k : ℝ) * ∑ i ∈ range k, d i := by
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have h1 : ((k - i : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k i
    nlinarith [hd i hi]
  have hM : 0 < ∑ i ∈ range k, ((k - i : ℕ) : ℝ) * d i := lt_of_lt_of_le hpos hlo
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  constructor
  · rw [div_le_div_iff₀ hkR hM]
    linarith
  · exact (div_le_one hM).mpr hlo

/-- [proved-standard; formal-checked] **Siblings:** `m` contacts extending one reference, each adding at most the increment
`D` of their joint context, need an exponent of at least `1/m` to bring their sum down to `D`. -/
theorem sibling_exponent_floor {ι : Type*} (A : Finset ι) (d : ι → ℝ) (D : ℝ)
    (hd : ∀ a ∈ A, 0 ≤ d a ∧ d a ≤ D) (hpos : 0 < ∑ a ∈ A, d a) :
    1 / (A.card : ℝ) ≤ D / ∑ a ∈ A, d a := by
  have hle : ∑ a ∈ A, d a ≤ (A.card : ℝ) * D := by
    have := sum_le_sum (fun a ha => (hd a ha).2)
    simpa [sum_const, nsmul_eq_mul] using this
  have hA : (0 : ℝ) < A.card := by
    have : A.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      simp [h] at hpos
    exact_mod_cast this.card_pos
  rw [div_le_div_iff₀ hA hpos]
  linarith

/-- [proved-standard; formal-checked] **Siblings that carry all of it:** with each of the `m` increments equal to `D`, the
calibrating exponent is `1/m`. -/
theorem sibling_exponent_redundant {ι : Type*} (A : Finset ι) (hA : A.Nonempty) (D : ℝ) (hD : 0 < D) :
    D / ∑ _a ∈ A, D = 1 / (A.card : ℝ) := by
  have hc : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  rw [sum_const, nsmul_eq_mul]
  field_simp

end Exponent

section Forest

variable {α G : Type*} [DecidableEq α] [AddCommGroup G]

/-- [definition] The number of contacts of `S` whose reference is `c`. -/
def children (S : Finset α) (r : α → Option α) (c : α) : ℕ :=
  (S.filter (fun c' => r c' = some c)).card

/-- [definition] The face with exponents of one: each contact's ratio less its reference's, where it has one. -/
def forestFace (S : Finset α) (r : α → Option α) (ℓ : α → G) : G :=
  ∑ c ∈ S, (ℓ c - (r c).elim 0 ℓ)

theorem sum_reference (S : Finset α) (r : α → Option α) (ℓ : α → G)
    (hr : ∀ c ∈ S, ∀ p, r c = some p → p ∈ S) :
    ∑ c ∈ S, (r c).elim 0 ℓ = ∑ d ∈ S, children S r d • ℓ d := by
  have h1 : ∀ c ∈ S, (r c).elim 0 ℓ = ∑ d ∈ S, if r c = some d then ℓ d else 0 := by
    intro c hc
    cases hrc : r c with
    | none => simp
    | some p =>
      simp only [Option.elim_some, Option.some.injEq]
      rw [sum_ite_eq S p ℓ, if_pos (hr c hc p hrc)]
  rw [sum_congr rfl h1, sum_comm]
  apply sum_congr rfl
  intro d _
  rw [← sum_filter, sum_const]
  rfl

/-- [proved-standard; formal-checked] **The forest's coefficients:** with exponents of one the face is
`Σ_c (1 − ch(c)) ℓ_c`. -/
theorem forest_face_coefficients (S : Finset α) (r : α → Option α) (ℓ : α → G)
    (hr : ∀ c ∈ S, ∀ p, r c = some p → p ∈ S) :
    forestFace S r ℓ = ∑ c ∈ S, ((1 : ℤ) - children S r c) • ℓ c := by
  unfold forestFace
  rw [sum_sub_distrib, sum_reference S r ℓ hr, ← sum_sub_distrib]
  apply sum_congr rfl
  intro c _
  rw [sub_smul, one_smul, natCast_zsmul]

/-- [proved-standard; formal-checked] **Vertices less edges:** the forest's coefficients sum to the number of contacts with no
reference. -/
theorem forest_coefficients_count_roots (S : Finset α) (r : α → Option α)
    (hr : ∀ c ∈ S, ∀ p, r c = some p → p ∈ S) :
    ∑ c ∈ S, ((1 : ℤ) - children S r c) = ((S.filter (fun c => r c = none)).card : ℤ) := by
  have h := forest_face_coefficients S r (fun _ => (1 : ℤ)) hr
  unfold forestFace at h
  simp only [smul_eq_mul, mul_one] at h
  rw [← h, card_eq_sum_ones, Nat.cast_sum, sum_filter]
  apply sum_congr rfl
  intro c _
  cases r c <;> simp

omit [DecidableEq α] in
/-- [proved-standard; formal-checked] **What a face counts:** a face `Σ_c κ_c ℓ_c`, with each ratio the sum of the interaction
terms below it, counts each term by the sum of `κ` over the contacts above it. -/
theorem face_counts {β : Type*} (S : Finset α) (T : Finset β) (below : β → α → Prop) [∀ t, DecidablePred (below t)]
    (κ : α → ℤ) (φ : β → G) :
    ∑ c ∈ S, κ c • ∑ t ∈ T.filter (fun t => below t c), φ t
      = ∑ t ∈ T, (∑ c ∈ S.filter (below t), κ c) • φ t := by
  simp only [smul_sum, sum_filter, sum_smul]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  apply sum_congr rfl
  intro c _
  split_ifs <;> simp

omit [DecidableEq α] in
/-- [definition] Counting numbers: over every standing contact `s`, the contacts at or above it carry weight one in all. -/
def IsCounting (S : Finset α) (le : α → α → Prop) [DecidableRel le] (κ : α → ℤ) : Prop :=
  ∀ s ∈ S, ∑ c ∈ S.filter (le s), κ c = 1

omit [DecidableEq α] in
/-- [proved-standard; formal-checked] **Each piece of evidence once:** with counting numbers, and a least standing contact
above every interaction term, the face is the sum of the terms, each once. -/
theorem counting_face_counts_each_once {β : Type*} (S : Finset α) (T : Finset β) (le : α → α → Prop) [DecidableRel le]
    (below : β → α → Prop) [∀ t, DecidablePred (below t)] (κ : α → ℤ) (hκ : IsCounting S le κ) (φ : β → G)
    (hmin : ∀ t ∈ T, ∃ m ∈ S, ∀ c ∈ S, below t c ↔ le m c) :
    ∑ c ∈ S, κ c • ∑ t ∈ T.filter (fun t => below t c), φ t = ∑ t ∈ T, φ t := by
  rw [face_counts]
  apply sum_congr rfl
  intro t ht
  obtain ⟨m, hm, hiff⟩ := hmin t ht
  rw [filter_congr (fun c hc => hiff c hc), hκ m hm, one_smul]

/-- [definition] A contact whose reference, if it has one, is not above `s`. -/
def OffBranch (r : α → Option α) (le : α → α → Prop) (s c : α) : Prop :=
  ∀ p, r c = some p → ¬ le s p

instance (r : α → Option α) (le : α → α → Prop) [DecidableRel le] (s : α) :
    DecidablePred (OffBranch r le s) := fun c =>
  match h : r c with
  | none => isTrue (fun p hp => by rw [h] at hp; cases hp)
  | some q =>
    if hq : le s q then isFalse (fun H => H q h hq)
    else isTrue (fun p hp => by rw [h] at hp; cases hp; exact hq)

/-- [proved-standard; formal-checked] **The forest over an up-set:** summed over the contacts above `s`, the forest's
coefficients count the contacts above `s` whose reference is not above `s` (`s` itself, and every joint above `s` whose
reference took another branch). The hypotheses: references lie in `S`, and a contact is above whatever its reference is above. -/
theorem forest_upset_weight (S : Finset α) (r : α → Option α) (le : α → α → Prop) [DecidableRel le]
    (hr : ∀ c ∈ S, ∀ p, r c = some p → p ∈ S)
    (hle : ∀ c ∈ S, ∀ p, r c = some p → ∀ s, le s p → le s c) (s : α) :
    ∑ c ∈ S.filter (le s), ((1 : ℤ) - children S r c)
      = (((S.filter (le s)).filter (OffBranch r le s)).card : ℤ) := by
  set U := S.filter (le s) with hUdef
  have hch : ∀ c ∈ U, children S r c = (U.filter (fun c' => r c' = some c)).card := by
    intro c hc
    unfold children
    congr 1
    ext c'
    simp only [mem_filter, hUdef]
    constructor
    · rintro ⟨hc', hrc⟩
      exact ⟨⟨hc', hle c' hc' c hrc s (mem_filter.mp hc).2⟩, hrc⟩
    · rintro ⟨⟨hc', _⟩, hrc⟩
      exact ⟨hc', hrc⟩
  have hsum : ∑ c ∈ U, ((U.filter (fun c' => r c' = some c)).card : ℤ)
      = ((U.filter (fun c => ¬ OffBranch r le s c)).card : ℤ) := by
    have e1 : ∀ c ∈ U, ((U.filter (fun c' => r c' = some c)).card : ℤ)
        = ∑ c' ∈ U, if r c' = some c then (1 : ℤ) else 0 := by
      intro c _
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rw [sum_congr rfl e1, sum_comm]
    conv_rhs => rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
    apply sum_congr rfl
    intro c' hc'
    have hoff : OffBranch r le s c' ↔ ∀ p, r c' = some p → ¬ le s p := Iff.rfl
    cases hrc : r c' with
    | none =>
      have : OffBranch r le s c' := fun p hp => by rw [hrc] at hp; cases hp
      simp [this]
    | some p =>
      have hpS : p ∈ S := hr c' (mem_filter.mp hc').1 p hrc
      have hiff : ¬ OffBranch r le s c' ↔ le s p := by
        constructor
        · intro h
          by_contra hn
          exact h (fun q hq => by rw [hrc] at hq; cases hq; exact hn)
        · intro h H
          exact H p hrc h
      simp only [Option.some.injEq]
      rw [sum_ite_eq U p (fun _ => (1 : ℤ))]
      by_cases hp : le s p
      · rw [if_pos (mem_filter.mpr ⟨hpS, hp⟩), if_pos (hiff.mpr hp), Nat.cast_one]
      · rw [if_neg (fun h => hp (mem_filter.mp h).2), if_neg (fun h => hp (hiff.mp h))]
  have hcount := card_filter_add_card_filter_not (s := U) (p := OffBranch r le s)
  have h2 : ∑ c ∈ U, ((children S r c : ℕ) : ℤ) = ∑ c ∈ U, ((U.filter (fun c' => r c' = some c)).card : ℤ) :=
    sum_congr rfl (fun c hc => by rw [hch c hc])
  rw [sum_sub_distrib, h2, hsum, sum_const, nsmul_eq_mul, mul_one]
  have : ((U.filter (OffBranch r le s)).card : ℤ) + ((U.filter (fun c => ¬ OffBranch r le s c)).card : ℤ)
      = (U.card : ℤ) := by exact_mod_cast hcount
  linarith

end Forest

section Diamond

/-- [definition] The diamond's contacts: `0 = {1}`, `1 = {1,2}`, `2 = {1,3}`, `3 = {1,2,3}`; `diamondLe a b` when the sources of
`a` are a part of those of `b`. -/
def diamondLe : Fin 4 → Fin 4 → Prop := fun a b => a = b ∨ a = 0 ∨ b = 3

instance : DecidableRel diamondLe := fun a b => by unfold diamondLe; infer_instance

/-- [definition] The references: `{1,2}` and `{1,3}` extend `{1}`, and the joint `{1,2,3}` extends `{1,2}`. -/
def diamondRef : Fin 4 → Option (Fin 4) := ![none, some 0, some 0, some 1]

/-- [proved-standard; formal-checked] **The diamond's face** with exponents of one: `ℓ_123 + ℓ_13 − ℓ_1`. -/
theorem diamond_face {G : Type*} [AddCommGroup G] (ℓ : Fin 4 → G) :
    forestFace univ diamondRef ℓ = ℓ 3 + ℓ 2 - ℓ 0 := by
  simp [forestFace, Fin.sum_univ_four, diamondRef]
  abel

/-- [proved-standard; formal-checked] **The forest counts the branch not taken twice:** coefficients `(−1, 0, 1, 1)`, weight
two over the contacts above `{1,3}`, so they are not counting numbers. -/
theorem diamond_forest_counts_twice :
    (∀ c, (1 : ℤ) - children univ diamondRef c = ![-1, 0, 1, 1] c) ∧
      ∑ c ∈ univ.filter (diamondLe 2), ((1 : ℤ) - children univ diamondRef c) = 2 ∧
      ¬ IsCounting univ diamondLe (fun c => (1 : ℤ) - children univ diamondRef c) := by
  refine ⟨by decide, by decide, ?_⟩
  unfold IsCounting
  decide

/-- [proved-standard; formal-checked] **Counting numbers count once:** on the diamond they are `(0, 0, 0, 1)`, the joint
alone. -/
theorem diamond_counting_once : IsCounting univ diamondLe ![0, 0, 0, 1] := by
  unfold IsCounting
  decide

end Diamond

section Defect

/-- [proved-standard; formal-checked] **Curvature sits at the joints** (Descartes, in half-turns): flat faces with `n_f`
corners carry `n_f − 2` half-turns each, every edge borders two faces, and the defect summed over the vertices is
`2(V − E + F)`. -/
theorem angle_defect_at_joints {ι : Type*} (faces : Finset ι) (n : ι → ℤ) (V E : ℤ)
    (hE : ∑ f ∈ faces, n f = 2 * E) :
    2 * V - ∑ f ∈ faces, (n f - 2) = 2 * (V - E + faces.card) := by
  rw [sum_sub_distrib, hE, sum_const, nsmul_eq_mul]
  ring

end Defect

end Holonics.HNN.NestedEvidence
