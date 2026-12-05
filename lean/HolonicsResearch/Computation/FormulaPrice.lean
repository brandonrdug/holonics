import Mathlib

/-!
# A formula pays the square of its cut contacts, depth adds under composition, and the tower's price per level has a limit

[proved-standard] Source: the record of December 5 on the price that composes
(`research/records/2026-12-05_A_FORMULA_PAYS_THE_SQUARE_OF_ITS_CUT_CONTACTS_DEPTH_ADDS_UNDER_COMPOSITION_AND_THE_TOWERS_PRICE_PER_LEVEL_HAS_A_LIMIT_PARITY_MEETS_AT_TWICE_ITS_LOGARITHM.md`),
steps 3b and 3c of landmark 3 of the plan for the five statements. A formula reads two-valued inputs through literals joined by
two-input conjunctions and disjunctions; its price is its count of leaves or its depth. Take a set `A` of inputs it accepts and a
set `B` it rejects. A contact across the cut is a pair `(a, b) ∈ A × B` at distance one: the inputs differ in one place.

What is proved.

1. **Khrapchenko's price** (`khrapchenko`): `E(A, B)² ≤ L·|A|·|B|`, with `E(A, B)` the contacts across the cut and `L` the
   leaves. A literal holds at most one contact per input on either side (`lit_contacts_le`); a conjunction splits the rejected
   side, a disjunction the accepted side, and the contacts add while the price adds (`sq_add_le`, Cauchy and Schwarz in whole
   numbers).
2. **Parity costs `n²`** (`parity_price`, `parity_depth`): a formula that computes the parity of `n ≥ 1` inputs has at least
   `n²` leaves and so depth at least `2·log₂ n`.
3. **Depth adds under composition** (`depth_compose`, `depthPrice_compose`): a block composition's depth price is at most the sum
   of the prices, the upper half of Karchmer, Raz and Wigderson. Every function of a nonempty finite set of inputs has a formula
   (`exists_formula`).
4. **The tower's limit price** (`tower_add`, `towerPrice_subadditive`, `tendsto_limitPrice`, `limitPrice_le_depthPrice`): the
   tower of height `k + l` is the tower of height `k` read on towers of height `l`, so the price per level tends to a limit
   (Fekete) at most the price of the base function.
5. **Parity's limit price is at least `2·log₂ n`** (`tower_parity`, `parity_limitPrice`), and for two inputs the limit price and
   the price are both two (`limitPrice_parity_two`).
6. **Parity's limit price is `2·log₂ n` at every `n`** (`parity_fin_depth`, `parity_depthPrice_le`, `limitPrice_parity`): halving
   gives parity of `N ≤ 2^m` inputs a formula of depth `2·m`, so the tower of height `k` costs at most `2·⌈k·log₂ n⌉`, and the
   rounding is lost per level. **The limit price is not the price past two inputs** (`parity_three`): parity of three inputs has
   price four and limit price `2·log₂ 3 < 4`. The limit price is the smooth quantity and the depth its rounding up (a correction
   of December 5, on the Fable thread's read: the first text called the composition conjecture "the limit price equals the
   price").

Limits. The game of Karchmer and Wigderson (step 3a) is not stated. Khrapchenko's price is local, a count of pairs over a
rectangle, and cannot pass `n²`. The composition conjecture is stated against the price with a bounded loss,
`depthPrice f − c ≤ limitPrice f`, and is not proved; parity of three forces `c ≥ 4 − 2·log₂ 3`. The second source of these
statements is the record `research/records/2026-12-05_A_MOVES_LOOPS_ON_THE_COSETS_ARE_A_CLASS_FUNCTION_SUMMED_OVER_THE_SUBGROUP_AND_TWO_COPRIME_RINGS_GAUSS_SUMS_READ_THE_RECIPROCITY_SIGN.md`.

Computational object: the pair contact read across a cut, and the tower. The accepted and rejected inputs are two regions of the
input cube; the contacts are the pairs a single place tells apart; bridging `E` contacts across sides `|A|` and `|B|` costs at
least `E²/(|A|·|B|)` reads, and a tower of one law pays per level a price that has a limit.

Consumers: atlas `key.formula-pays-the-square-of-its-cut-contacts`, `key.depth-of-a-tower-has-a-limit-price`.

No `sorry`, no `axiom`, no `native_decide`.
-/

namespace Holonics.Computation.FormulaPrice

open Finset

variable {ι : Type*}

/-- [definition] A formula over inputs indexed by `ι`: literals, joined by two-input conjunction and disjunction. `lit i c` reads
`x i = c`. -/
inductive Formula (ι : Type*)
  | lit : ι → Bool → Formula ι
  | conj : Formula ι → Formula ι → Formula ι
  | disj : Formula ι → Formula ι → Formula ι

namespace Formula

/-- [definition] The value of a formula on an input. -/
def eval : Formula ι → (ι → Bool) → Bool
  | lit i c, x => x i == c
  | conj f g, x => f.eval x && g.eval x
  | disj f g, x => f.eval x || g.eval x

/-- [definition] The price: the count of leaves. -/
def leaves : Formula ι → ℕ
  | lit _ _ => 1
  | conj f g => f.leaves + g.leaves
  | disj f g => f.leaves + g.leaves

/-- [definition] The depth. -/
def depth : Formula ι → ℕ
  | lit _ _ => 0
  | conj f g => max f.depth g.depth + 1
  | disj f g => max f.depth g.depth + 1

/-- [proved-standard] A formula of depth `d` has at most `2^d` leaves. -/
theorem leaves_le_pow_depth : ∀ f : Formula ι, f.leaves ≤ 2 ^ f.depth
  | lit _ _ => by simp [leaves, depth]
  | conj f g => by
    have hf := leaves_le_pow_depth f
    have hg := leaves_le_pow_depth g
    have h1 : 2 ^ f.depth ≤ 2 ^ max f.depth g.depth := Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    have h2 : 2 ^ g.depth ≤ 2 ^ max f.depth g.depth := Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    simp only [leaves, depth, pow_succ]
    omega
  | disj f g => by
    have hf := leaves_le_pow_depth f
    have hg := leaves_le_pow_depth g
    have h1 : 2 ^ f.depth ≤ 2 ^ max f.depth g.depth := Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    have h2 : 2 ^ g.depth ≤ 2 ^ max f.depth g.depth := Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    simp only [leaves, depth, pow_succ]
    omega

end Formula

open Formula

/-! ## Contacts across a cut -/

variable [Fintype ι] [DecidableEq ι]

/-- [definition] The places where two inputs differ. -/
def diff (a b : ι → Bool) : Finset ι := univ.filter (fun i => a i ≠ b i)

/-- [definition] The contacts across the cut between `A` and `B`: the pairs at distance one. -/
def contacts (A B : Finset (ι → Bool)) : Finset ((ι → Bool) × (ι → Bool)) :=
  (A ×ˢ B).filter (fun p => (diff p.1 p.2).card = 1)

omit [DecidableEq ι] in
theorem contacts_union_right (A B₁ B₂ : Finset (ι → Bool)) (h : Disjoint B₁ B₂) :
    (contacts A (B₁ ∪ B₂)).card = (contacts A B₁).card + (contacts A B₂).card := by
  rw [contacts, product_union, filter_union, card_union_of_disjoint]
  · rfl
  · exact disjoint_filter_filter (disjoint_product.mpr (Or.inr h))

omit [DecidableEq ι] in
theorem contacts_union_left (A₁ A₂ B : Finset (ι → Bool)) (h : Disjoint A₁ A₂) :
    (contacts (A₁ ∪ A₂) B).card = (contacts A₁ B).card + (contacts A₂ B).card := by
  rw [contacts, union_product, filter_union, card_union_of_disjoint]
  · rfl
  · exact disjoint_filter_filter (disjoint_product.mpr (Or.inl h))

omit [DecidableEq ι] in
/-- [proved-standard] Two inputs at distance one that differ at `i` agree everywhere else. -/
theorem diff_eq_single {a b : ι → Bool} {i : ι} (h1 : (diff a b).card = 1) (hi : a i ≠ b i) :
    ∀ j, j ≠ i → a j = b j := by
  obtain ⟨k, hk⟩ := card_eq_one.mp h1
  have hik : i = k := by
    have : i ∈ diff a b := by simp [diff, hi]
    rw [hk] at this
    exact mem_singleton.mp this
  intro j hj
  by_contra hne
  have : j ∈ diff a b := by simp [diff, hne]
  rw [hk, ← hik] at this
  exact hj (mem_singleton.mp this)

/-- [proved-standard] **A literal holds at most one contact per input on either side.** -/
theorem lit_contacts_le (A B : Finset (ι → Bool)) (i : ι) (c : Bool) (hA : ∀ a ∈ A, a i = c)
    (hB : ∀ b ∈ B, b i ≠ c) : (contacts A B).card ≤ A.card ∧ (contacts A B).card ≤ B.card := by
  have hmem : ∀ p ∈ contacts A B, p.1 ∈ A ∧ p.2 ∈ B ∧ (diff p.1 p.2).card = 1 := by
    intro p hp
    simp only [contacts, mem_filter, mem_product] at hp
    exact ⟨hp.1.1, hp.1.2, hp.2⟩
  -- each side determines the other: flip the place `i`
  have hdet : ∀ p ∈ contacts A B, ∀ q ∈ contacts A B, (p.1 = q.1 ∨ p.2 = q.2) → p = q := by
    intro p hp q hq hpq
    obtain ⟨hp1, hp2, hpd⟩ := hmem p hp
    obtain ⟨hq1, hq2, hqd⟩ := hmem q hq
    have hpi : p.1 i ≠ p.2 i := by rw [hA _ hp1]; exact fun h => hB _ hp2 h.symm
    have hqi : q.1 i ≠ q.2 i := by rw [hA _ hq1]; exact fun h => hB _ hq2 h.symm
    have hp' := diff_eq_single hpd hpi
    have hq' := diff_eq_single hqd hqi
    have hai : p.1 i = q.1 i := by rw [hA _ hp1, hA _ hq1]
    have hbi : p.2 i = q.2 i := by
      have h1 := hB _ hp2
      have h2 := hB _ hq2
      cases hpc : p.2 i <;> cases hqc : q.2 i <;> cases c <;> simp_all
    rcases hpq with h | h
    · have h2 : p.2 = q.2 := by
        funext j
        by_cases hj : j = i
        · rw [hj, hbi]
        · rw [← hp' j hj, ← hq' j hj, h]
      exact Prod.ext h h2
    · have h1 : p.1 = q.1 := by
        funext j
        by_cases hj : j = i
        · rw [hj, hai]
        · rw [hp' j hj, hq' j hj, h]
      exact Prod.ext h1 h
  constructor
  · refine card_le_card_of_injOn Prod.fst (fun p hp => (hmem p hp).1) ?_
    intro p hp q hq h
    exact hdet p hp q hq (Or.inl h)
  · refine card_le_card_of_injOn Prod.snd (fun p hp => (hmem p hp).2.1) ?_
    intro p hp q hq h
    exact hdet p hp q hq (Or.inr h)

/-- [proved-standard] **Cauchy and Schwarz in whole numbers:** `e₁² ≤ l₁·y₁` and `e₂² ≤ l₂·y₂` give
`(e₁ + e₂)² ≤ (l₁ + l₂)·(y₁ + y₂)`. -/
theorem sq_add_le (e₁ e₂ l₁ l₂ y₁ y₂ : ℕ) (h₁ : e₁ ^ 2 ≤ l₁ * y₁) (h₂ : e₂ ^ 2 ≤ l₂ * y₂) :
    (e₁ + e₂) ^ 2 ≤ (l₁ + l₂) * (y₁ + y₂) := by
  have key : 2 * e₁ * e₂ ≤ l₁ * y₂ + l₂ * y₁ := by
    have h3 : e₁ ^ 2 * e₂ ^ 2 ≤ (l₁ * y₁) * (l₂ * y₂) := Nat.mul_le_mul h₁ h₂
    have h4 : 4 * ((l₁ * y₁) * (l₂ * y₂)) ≤ (l₁ * y₂ + l₂ * y₁) ^ 2 := by
      zify
      nlinarith [sq_nonneg ((l₁ : ℤ) * y₂ - l₂ * y₁)]
    have hsq : (2 * e₁ * e₂) ^ 2 ≤ (l₁ * y₂ + l₂ * y₁) ^ 2 := by
      calc (2 * e₁ * e₂) ^ 2 = 4 * (e₁ ^ 2 * e₂ ^ 2) := by ring
        _ ≤ 4 * ((l₁ * y₁) * (l₂ * y₂)) := Nat.mul_le_mul_left 4 h3
        _ ≤ _ := h4
    exact (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by norm_num : (2 : ℕ) ≠ 0)).mp hsq
  nlinarith [key, h₁, h₂]

/-- [proved-standard] **Khrapchenko's price:** for a formula that accepts every input of `A` and rejects every input of `B`, the
contacts across the cut satisfy `E(A, B)² ≤ L·|A|·|B|`. -/
theorem khrapchenko : ∀ (f : Formula ι) (A B : Finset (ι → Bool)), (∀ a ∈ A, f.eval a = true) →
    (∀ b ∈ B, f.eval b = false) → (contacts A B).card ^ 2 ≤ f.leaves * (A.card * B.card)
  | lit i c, A, B, hA, hB => by
    have hA' : ∀ a ∈ A, a i = c := fun a ha => by simpa [eval] using hA a ha
    have hB' : ∀ b ∈ B, b i ≠ c := fun b hb => by simpa [eval] using hB b hb
    obtain ⟨h1, h2⟩ := lit_contacts_le A B i c hA' hB'
    simp only [leaves, one_mul, sq]
    exact Nat.mul_le_mul h1 h2
  | conj f g, A, B, hA, hB => by
    classical
    set B₁ := B.filter (fun b => f.eval b = false)
    set B₂ := B.filter (fun b => ¬ f.eval b = false)
    have hB12 : B₁ ∪ B₂ = B := filter_union_filter_not_eq _ B
    have hdisj : Disjoint B₁ B₂ := disjoint_filter_filter_not _ _ _
    have hAf : ∀ a ∈ A, f.eval a = true := fun a ha => by
      have := hA a ha; simp only [eval, Bool.and_eq_true] at this; exact this.1
    have hAg : ∀ a ∈ A, g.eval a = true := fun a ha => by
      have := hA a ha; simp only [eval, Bool.and_eq_true] at this; exact this.2
    have hB₁ : ∀ b ∈ B₁, f.eval b = false := fun b hb => (mem_filter.mp hb).2
    have hB₂ : ∀ b ∈ B₂, g.eval b = false := fun b hb => by
      obtain ⟨hbB, hfb⟩ := mem_filter.mp hb
      have := hB b hbB
      simp only [eval] at this
      simp only [Bool.not_eq_false] at hfb
      rw [hfb, Bool.true_and] at this
      exact this
    have ih1 := khrapchenko f A B₁ hAf hB₁
    have ih2 := khrapchenko g A B₂ hAg hB₂
    have hc : (contacts A B).card = (contacts A B₁).card + (contacts A B₂).card := by
      rw [← hB12, contacts_union_right _ _ _ hdisj]
    have hcard : B.card = B₁.card + B₂.card := by rw [← hB12, card_union_of_disjoint hdisj]
    rw [hc, hcard, leaves, mul_add]
    exact sq_add_le _ _ _ _ _ _ ih1 ih2
  | disj f g, A, B, hA, hB => by
    classical
    set A₁ := A.filter (fun a => f.eval a = true)
    set A₂ := A.filter (fun a => ¬ f.eval a = true)
    have hA12 : A₁ ∪ A₂ = A := filter_union_filter_not_eq _ A
    have hdisj : Disjoint A₁ A₂ := disjoint_filter_filter_not _ _ _
    have hBf : ∀ b ∈ B, f.eval b = false := fun b hb => by
      have := hB b hb; simp only [eval, Bool.or_eq_false_iff] at this; exact this.1
    have hBg : ∀ b ∈ B, g.eval b = false := fun b hb => by
      have := hB b hb; simp only [eval, Bool.or_eq_false_iff] at this; exact this.2
    have hA₁ : ∀ a ∈ A₁, f.eval a = true := fun a ha => (mem_filter.mp ha).2
    have hA₂ : ∀ a ∈ A₂, g.eval a = true := fun a ha => by
      obtain ⟨haA, hfa⟩ := mem_filter.mp ha
      have := hA a haA
      simp only [eval] at this
      simp only [Bool.not_eq_true] at hfa
      rw [hfa, Bool.false_or] at this
      exact this
    have ih1 := khrapchenko f A₁ B hA₁ hBf
    have ih2 := khrapchenko g A₂ B hA₂ hBg
    have hc : (contacts A B).card = (contacts A₁ B).card + (contacts A₂ B).card := by
      rw [← hA12, contacts_union_left _ _ _ hdisj]
    have hcard : A.card = A₁.card + A₂.card := by rw [← hA12, card_union_of_disjoint hdisj]
    rw [hc, hcard, leaves, Nat.add_mul A₁.card A₂.card B.card]
    exact sq_add_le _ _ _ _ _ _ ih1 ih2

/-! ## Parity costs `n²` -/

/-- [definition] The parity of an input, as a residue modulo two. -/
def parity (x : ι → Bool) : ZMod 2 := ∑ i, if x i then 1 else 0

/-- [definition] The input with the place `i` turned over. -/
def flip (x : ι → Bool) (i : ι) : ι → Bool := Function.update x i (!x i)

/-- [proved-standard] Turning one place over changes the parity. -/
theorem parity_flip (x : ι → Bool) (i : ι) : parity (flip x i) = parity x + 1 := by
  classical
  have h : ∀ y : ι → Bool, parity y = (if y i then 1 else 0) + ∑ j ∈ univ.erase i, if y j then 1 else 0 := by
    intro y
    rw [parity, ← add_sum_erase _ _ (mem_univ i)]
  rw [h, h x]
  have hrest : ∑ j ∈ univ.erase i, (if flip x i j then (1 : ZMod 2) else 0) =
      ∑ j ∈ univ.erase i, if x j then 1 else 0 := by
    refine sum_congr rfl fun j hj => ?_
    have hji : j ≠ i := ne_of_mem_erase hj
    simp [flip, Function.update_of_ne hji]
  rw [hrest]
  cases hx : x i
  · simp [flip, hx]; ring
  · simp [flip, hx]
    have : (1 : ZMod 2) + 1 = 0 := by decide
    rw [add_comm (1 : ZMod 2), add_assoc, this, add_zero]

/-- [proved-standard] An input at distance one from `x` is a turn-over of one place of `x`. -/
theorem dist_one_iff (x y : ι → Bool) : (diff x y).card = 1 ↔ ∃ i, y = flip x i := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := card_eq_one.mp h
    have hmem : i ∈ diff x y := by rw [hi]; exact mem_singleton_self i
    have hxi : x i ≠ y i := (mem_filter.mp hmem).2
    refine ⟨i, ?_⟩
    funext j
    by_cases hj : j = i
    · subst hj
      simp only [flip, Function.update_self]
      cases hx : x j <;> cases hy : y j <;> simp_all
    · simp only [flip, Function.update_of_ne hj]
      exact (diff_eq_single h hxi j hj).symm
  · rintro ⟨i, rfl⟩
    rw [card_eq_one]
    refine ⟨i, ?_⟩
    ext j
    simp only [diff, mem_filter, mem_univ, true_and, mem_singleton]
    by_cases hj : j = i
    · subst hj; simp [flip]
    · simp [flip, hj]

omit [Fintype ι] in
/-- [proved-standard] Turning different places over gives different inputs. -/
theorem flip_injective (x : ι → Bool) : Function.Injective (flip x) := by
  intro i j h
  by_contra hij
  have := congrFun h i
  simp only [flip, Function.update_self, Function.update_of_ne hij] at this
  cases hx : x i <;> simp [hx] at this

/-- [definition] The odd inputs. -/
def oddInputs (ι : Type*) [Fintype ι] [DecidableEq ι] : Finset (ι → Bool) := univ.filter (fun x => parity x = 1)

/-- [definition] The even inputs. -/
def evenInputs (ι : Type*) [Fintype ι] [DecidableEq ι] : Finset (ι → Bool) := univ.filter (fun x => parity x = 0)

/-- [proved-standard] With at least one input, the odd and even inputs are equal in number. -/
theorem card_odd_eq_card_even [Nonempty ι] : (oddInputs ι).card = (evenInputs ι).card := by
  let i : ι := Classical.arbitrary ι
  refine card_nbij' (fun x => flip x i) (fun x => flip x i) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [oddInputs, evenInputs, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    rw [parity_flip, hx]; decide
  · intro x hx
    simp only [oddInputs, evenInputs, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
    rw [parity_flip, hx]; decide
  · intro x _
    funext j
    by_cases hj : j = i
    · subst hj; simp [flip]
    · simp [flip, Function.update_of_ne hj]
  · intro x _
    funext j
    by_cases hj : j = i
    · subst hj; simp [flip]
    · simp [flip, Function.update_of_ne hj]

/-- [proved-standard] Every odd input touches exactly `n` even inputs, so `E = n·|A|`, with `n` the count of places. -/
theorem contacts_parity :
    (contacts (oddInputs ι) (evenInputs ι)).card = Fintype.card ι * (oddInputs ι).card := by
  classical
  have h : ∀ a ∈ oddInputs ι, ((evenInputs ι).filter (fun b => (diff a b).card = 1)).card = Fintype.card ι := by
    intro a ha
    have ha1 : parity a = 1 := (mem_filter.mp ha).2
    have hset : (evenInputs ι).filter (fun b => (diff a b).card = 1) = univ.image (flip a) := by
      ext b
      simp only [mem_filter, evenInputs, mem_univ, true_and, mem_image, dist_one_iff]
      constructor
      · rintro ⟨_, i, rfl⟩; exact ⟨i, rfl⟩
      · rintro ⟨i, rfl⟩
        refine ⟨?_, i, rfl⟩
        rw [parity_flip, ha1]; decide
    rw [hset, card_image_of_injective _ (flip_injective a), card_univ]
  rw [contacts, card_filter, sum_product]
  have h' : ∀ a ∈ oddInputs ι,
      (∑ b ∈ evenInputs ι, if (diff (a, b).1 (a, b).2).card = 1 then 1 else 0) = Fintype.card ι := by
    intro a ha
    have := h a ha
    rw [card_filter] at this
    exact this
  rw [sum_congr rfl h', sum_const, smul_eq_mul, mul_comm]

/-- [proved-standard] **Parity costs `n²` leaves** (Khrapchenko): a formula that computes the parity of `n ≥ 1` inputs has at
least `n²` leaves, with `n` the count of places. -/
theorem parity_price [Nonempty ι] (f : Formula ι) (hf : ∀ x, f.eval x = decide (parity x = 1)) :
    Fintype.card ι ^ 2 ≤ f.leaves := by
  have hA : ∀ a ∈ oddInputs ι, f.eval a = true := fun a ha => by
    rw [hf]; exact decide_eq_true (mem_filter.mp ha).2
  have hB : ∀ b ∈ evenInputs ι, f.eval b = false := fun b hb => by
    rw [hf]
    have : parity b = 0 := (mem_filter.mp hb).2
    rw [this]; decide
  have hk := khrapchenko f _ _ hA hB
  rw [contacts_parity, ← card_odd_eq_card_even] at hk
  set n := Fintype.card ι
  have hpos : 0 < (oddInputs ι).card := by
    let i₀ : ι := Classical.arbitrary ι
    refine card_pos.mpr ⟨fun j => decide (j = i₀), mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    unfold parity
    rw [sum_eq_single i₀]
    · simp
    · intro j _ hj
      simp [hj]
    · intro h0; exact absurd (mem_univ _) h0
  have hsq : n ^ 2 * ((oddInputs ι).card * (oddInputs ι).card) ≤ f.leaves * ((oddInputs ι).card * (oddInputs ι).card) := by
    calc n ^ 2 * ((oddInputs ι).card * (oddInputs ι).card) = (n * (oddInputs ι).card) ^ 2 := by ring
      _ ≤ _ := hk
  exact Nat.le_of_mul_le_mul_right hsq (Nat.mul_pos hpos hpos)

/-- [proved-standard] **Parity needs depth `2·log₂ n`:** `n² ≤ 2^depth`. -/
theorem parity_depth [Nonempty ι] (f : Formula ι) (hf : ∀ x, f.eval x = decide (parity x = 1)) :
    Fintype.card ι ^ 2 ≤ 2 ^ f.depth :=
  (parity_price f hf).trans (leaves_le_pow_depth f)

/-! ## The price composes: a composition's depth is at most the sum, and the tower has a limit price -/

namespace Formula

variable {α β γ : Type*}

/-- [definition] Rewire a formula's inputs along `e`. -/
def map (e : α → β) : Formula α → Formula β
  | lit i c => lit (e i) c
  | conj f g => conj (map e f) (map e g)
  | disj f g => disj (map e f) (map e g)

theorem eval_map (e : α → β) : ∀ (f : Formula α) (x : β → Bool), (map e f).eval x = f.eval (x ∘ e)
  | lit _ _, _ => rfl
  | conj f g, x => by simp [map, eval, eval_map e f, eval_map e g]
  | disj f g, x => by simp [map, eval, eval_map e f, eval_map e g]

theorem depth_map (e : α → β) : ∀ f : Formula α, (map e f).depth = f.depth
  | lit _ _ => rfl
  | conj f g => by simp [map, depth, depth_map e f, depth_map e g]
  | disj f g => by simp [map, depth, depth_map e f, depth_map e g]

/-- [definition] The formula turned around (De Morgan): each literal turned over, conjunction and disjunction exchanged. -/
def neg : Formula α → Formula α
  | lit i c => lit i (!c)
  | conj f g => disj (neg f) (neg g)
  | disj f g => conj (neg f) (neg g)

theorem eval_neg : ∀ (f : Formula α) (x : α → Bool), (neg f).eval x = !(f.eval x)
  | lit i c, x => by simp only [neg, eval]; cases x i <;> cases c <;> rfl
  | conj f g, x => by simp [neg, eval, eval_neg f, eval_neg g]
  | disj f g, x => by simp [neg, eval, eval_neg f, eval_neg g]

theorem depth_neg : ∀ f : Formula α, (neg f).depth = f.depth
  | lit _ _ => rfl
  | conj f g => by simp [neg, depth, depth_neg f, depth_neg g]
  | disj f g => by simp [neg, depth, depth_neg f, depth_neg g]

/-- [definition] Put a formula in place of each literal. -/
def subst (σ : α → Bool → Formula β) : Formula α → Formula β
  | lit i c => σ i c
  | conj f g => conj (subst σ f) (subst σ g)
  | disj f g => disj (subst σ f) (subst σ g)

theorem eval_subst (σ : α → Bool → Formula β) (x : α → Bool) (y : β → Bool)
    (hσ : ∀ i c, (σ i c).eval y = (x i == c)) : ∀ f : Formula α, (subst σ f).eval y = f.eval x
  | lit i c => hσ i c
  | conj f g => by simp [subst, eval, eval_subst σ x y hσ f, eval_subst σ x y hσ g]
  | disj f g => by simp [subst, eval, eval_subst σ x y hσ f, eval_subst σ x y hσ g]

theorem depth_subst (σ : α → Bool → Formula β) (d : ℕ) (hσ : ∀ i c, (σ i c).depth ≤ d) :
    ∀ f : Formula α, (subst σ f).depth ≤ f.depth + d
  | lit i c => by simpa [subst, depth] using hσ i c
  | conj f g => by
    have h1 := depth_subst σ d hσ f
    have h2 := depth_subst σ d hσ g
    simp only [subst, depth]
    omega
  | disj f g => by
    have h1 := depth_subst σ d hσ f
    have h2 := depth_subst σ d hσ g
    simp only [subst, depth]
    omega

/-- [definition] The block composition of formulas: `a` reads blocks, and each of its literals is the formula `b` read on that
block (turned around for a negative literal). The wiring `φ u w` names the input the `w`-th place of the `u`-th block reads. -/
def compose (φ : α → β → γ) (a : Formula α) (b : Formula β) : Formula γ :=
  a.subst (fun u c => if c then b.map (φ u) else (b.map (φ u)).neg)

theorem eval_compose (φ : α → β → γ) (a : Formula α) (b : Formula β) (x : γ → Bool) :
    (compose φ a b).eval x = a.eval (fun u => b.eval (fun w => x (φ u w))) := by
  refine eval_subst _ _ _ (fun u c => ?_) a
  cases c
  · simp only [Bool.false_eq_true, if_false, eval_neg, eval_map, Function.comp_def]
    cases b.eval (fun w => x (φ u w)) <;> rfl
  · simp only [if_true, eval_map, Function.comp_def]
    cases b.eval (fun w => x (φ u w)) <;> rfl

/-- [proved-standard] **The depth of a composition is at most the sum of the depths.** -/
theorem depth_compose (φ : α → β → γ) (a : Formula α) (b : Formula β) :
    (compose φ a b).depth ≤ a.depth + b.depth := by
  refine depth_subst _ _ (fun u c => ?_) a
  cases c <;> simp [depth_neg, depth_map]

end Formula

section Price

variable {α β γ : Type*}

/-- [definition] The formula `f` computes the function `H`. -/
def Computes (f : Formula γ) (H : (γ → Bool) → Bool) : Prop := ∀ x, f.eval x = H x

/-- [definition] The block composition of functions: `A` read on blocks, each block read by `B` through the wiring `φ`. -/
def composeFn (φ : α → β → γ) (A : (α → Bool) → Bool) (B : (β → Bool) → Bool) : (γ → Bool) → Bool :=
  fun x => A (fun u => B (fun w => x (φ u w)))

theorem computes_compose (φ : α → β → γ) {a : Formula α} {b : Formula β} {A : (α → Bool) → Bool} {B : (β → Bool) → Bool}
    (ha : Computes a A) (hb : Computes b B) : Computes (a.compose φ b) (composeFn φ A B) := by
  intro x
  rw [Formula.eval_compose, ha]
  simp only [composeFn]
  congr 1
  funext u
  exact hb _

/-- [proved-standard] With at least one input, a disjunction of computable functions over a nonempty finite set is computable. -/
theorem exists_any {δ : Type*} (S : Finset δ) (hS : S.Nonempty) (P : δ → (γ → Bool) → Bool)
    (hP : ∀ b ∈ S, ∃ f : Formula γ, Computes f (P b)) :
    ∃ f : Formula γ, Computes f (fun x => decide (∃ b ∈ S, P b x = true)) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hS (by simp)
  | insert a s ha ih =>
    obtain ⟨fa, hfa⟩ := hP a (mem_insert_self a s)
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨fa, fun x => by simp [hfa x]⟩
    · obtain ⟨fs, hfs⟩ := ih hs (fun b hb => hP b (mem_insert_of_mem hb))
      refine ⟨Formula.disj fa fs, fun x => ?_⟩
      simp only [Formula.eval, hfa x, hfs x, mem_insert]
      cases hPa : P a x <;> simp [hPa]

/-- [proved-standard] The same for a conjunction. -/
theorem exists_all {δ : Type*} (S : Finset δ) (hS : S.Nonempty) (P : δ → (γ → Bool) → Bool)
    (hP : ∀ b ∈ S, ∃ f : Formula γ, Computes f (P b)) :
    ∃ f : Formula γ, Computes f (fun x => decide (∀ b ∈ S, P b x = true)) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hS (by simp)
  | insert a s ha ih =>
    obtain ⟨fa, hfa⟩ := hP a (mem_insert_self a s)
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨fa, fun x => by simp [hfa x]⟩
    · obtain ⟨fs, hfs⟩ := ih hs (fun b hb => hP b (mem_insert_of_mem hb))
      refine ⟨Formula.conj fa fs, fun x => ?_⟩
      simp only [Formula.eval, hfa x, hfs x, mem_insert]
      cases hPa : P a x <;> simp [hPa]

/-- [proved-standard] **Every function of a nonempty finite set of inputs has a formula** (a disjunction over the accepted inputs
of the conjunction that names each). -/
theorem exists_formula [Fintype γ] [DecidableEq γ] [Nonempty γ] (H : (γ → Bool) → Bool) : ∃ f : Formula γ, Computes f H := by
  classical
  have hpt : ∀ a : γ → Bool, ∃ f : Formula γ, Computes f (fun x => decide (x = a)) := by
    intro a
    obtain ⟨f, hf⟩ := exists_all univ univ_nonempty (fun i x => x i == a i)
      (fun i _ => ⟨Formula.lit i (a i), fun _ => rfl⟩)
    refine ⟨f, fun x => ?_⟩
    rw [hf x, decide_eq_decide]
    simp [funext_iff]
  rcases (univ.filter (fun a => H a = true)).eq_empty_or_nonempty with h0 | hne
  · let i : γ := Classical.arbitrary γ
    refine ⟨Formula.conj (Formula.lit i true) (Formula.lit i false), fun x => ?_⟩
    have hx : H x = false := by
      by_contra h
      have : x ∈ univ.filter (fun a => H a = true) := mem_filter.mpr ⟨mem_univ _, by simpa using h⟩
      rw [h0] at this
      exact absurd this (notMem_empty x)
    rw [hx]
    simp only [Formula.eval]
    cases x i <;> rfl
  · obtain ⟨f, hf⟩ := exists_any _ hne (fun a x => decide (x = a)) (fun a _ => hpt a)
    refine ⟨f, fun x => ?_⟩
    rw [hf x]
    by_cases hHx : H x = true <;> simp [hHx]

/-- [definition] The depth price of a function: the least depth of a formula that computes it. -/
noncomputable def depthPrice (H : (γ → Bool) → Bool) : ℕ := sInf {d | ∃ f : Formula γ, Computes f H ∧ f.depth = d}

theorem depthPrice_le {H : (γ → Bool) → Bool} {f : Formula γ} (hf : Computes f H) : depthPrice H ≤ f.depth :=
  Nat.sInf_le ⟨f, hf, rfl⟩

theorem exists_depthPrice {H : (γ → Bool) → Bool} (h : ∃ f : Formula γ, Computes f H) :
    ∃ f : Formula γ, Computes f H ∧ f.depth = depthPrice H := by
  obtain ⟨f, hf⟩ := h
  have hne : ({d | ∃ f : Formula γ, Computes f H ∧ f.depth = d} : Set ℕ).Nonempty := ⟨f.depth, f, hf, rfl⟩
  exact Nat.sInf_mem hne

/-- [proved-standard] **The price of a composition is at most the sum of the prices** (the easy half of Karchmer, Raz and
Wigderson). -/
theorem depthPrice_compose (φ : α → β → γ) {A : (α → Bool) → Bool} {B : (β → Bool) → Bool}
    (hA : ∃ a : Formula α, Computes a A) (hB : ∃ b : Formula β, Computes b B) :
    depthPrice (composeFn φ A B) ≤ depthPrice A + depthPrice B := by
  obtain ⟨a, ha, hda⟩ := exists_depthPrice hA
  obtain ⟨b, hb, hdb⟩ := exists_depthPrice hB
  calc depthPrice (composeFn φ A B) ≤ (a.compose φ b).depth := depthPrice_le (computes_compose φ ha hb)
    _ ≤ a.depth + b.depth := Formula.depth_compose φ a b
    _ = _ := by rw [hda, hdb]

end Price

/-! ### The tower and its limit price -/

section Tower

variable {ι : Type*}

/-- [definition] The tower of `F`: `F` read on `k` levels of blocks; an input's address is its row of `k` digits, the last digit
naming the place inside the lowest block. -/
def tower (F : (ι → Bool) → Bool) : (k : ℕ) → ((Fin k → ι) → Bool) → Bool
  | 0, x => x Fin.elim0
  | k + 1, x => tower F k (fun u => F (fun i => x (Fin.snoc u i)))

theorem tower_succ (F : (ι → Bool) → Bool) (k : ℕ) :
    tower F (k + 1) = composeFn (fun u i => Fin.snoc u i) (tower F k) F := rfl

/-- [proved-standard] **The tower of height `k + l` is the tower of height `k` read on towers of height `l`.** -/
theorem tower_add (F : (ι → Bool) → Bool) (k : ℕ) :
    ∀ l : ℕ, tower F (k + l) = composeFn (fun u w => Fin.append u w) (tower F k) (tower F l)
  | 0 => by
    funext x
    simp only [composeFn, tower, Fin.append_elim0]
    rfl
  | l + 1 => by
    funext x
    show tower F (k + l) (fun v => F (fun i => x (Fin.snoc v i))) = _
    rw [tower_add F k l]
    simp only [composeFn, tower, Fin.append_snoc]

/-- [definition] The price of the tower of height `k`. -/
noncomputable def towerPrice (F : (ι → Bool) → Bool) (k : ℕ) : ℝ := depthPrice (tower F k)

theorem towerPrice_bddBelow (F : (ι → Bool) → Bool) : BddBelow (Set.range fun k => towerPrice F k / k) :=
  ⟨0, by rintro _ ⟨k, rfl⟩; unfold towerPrice; positivity⟩

variable [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- [proved-standard] **The tower's price is subadditive.** -/
theorem towerPrice_subadditive (F : (ι → Bool) → Bool) : Subadditive (towerPrice F) := by
  intro k l
  unfold towerPrice
  rw [tower_add F k l]
  have h := depthPrice_compose (fun u w => Fin.append u w) (exists_formula (tower F k)) (exists_formula (tower F l))
  exact_mod_cast h

/-- [definition] **The limit price** of `F`: the limit of the tower's price per level (Fekete). -/
noncomputable def limitPrice (F : (ι → Bool) → Bool) : ℝ := (towerPrice_subadditive F).lim

/-- [proved-standard] **The limit price exists:** the tower's price per level tends to it. -/
theorem tendsto_limitPrice (F : (ι → Bool) → Bool) :
    Filter.Tendsto (fun k => towerPrice F k / k) Filter.atTop (nhds (limitPrice F)) :=
  (towerPrice_subadditive F).tendsto_lim (towerPrice_bddBelow F)

/-- [proved-standard] The limit price is at most the price of `F` itself. -/
theorem limitPrice_le_depthPrice (F : (ι → Bool) → Bool) : limitPrice F ≤ depthPrice F := by
  have h1 := (towerPrice_subadditive F).lim_le_div (towerPrice_bddBelow F) one_ne_zero
  have h2 : depthPrice (tower F 1) ≤ depthPrice F := by
    obtain ⟨f, hf, hd⟩ := exists_depthPrice (exists_formula F)
    rw [← hd]
    let e : ι → (Fin 1 → ι) := fun i _ => i
    have hc : Computes (f.map e) (tower F 1) := fun x => by
      rw [Formula.eval_map, hf]
      simp only [tower]
      congr 1
    calc depthPrice (tower F 1) ≤ (f.map e).depth := depthPrice_le hc
      _ = f.depth := Formula.depth_map _ f
  unfold limitPrice
  simp only [towerPrice, Nat.cast_one, div_one] at h1
  exact h1.trans (by exact_mod_cast h2)

end Tower

/-! ### Parity's limit price is at least `2·log₂ n`: Khrapchenko's price survives the tower -/

section ParityTower

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- [definition] Parity, read as a value. -/
def parityFn (ι : Type*) [Fintype ι] [DecidableEq ι] : (ι → Bool) → Bool := fun x => decide (parity x = 1)

theorem ite_decide_eq (s : ZMod 2) : (if decide (s = 1) = true then (1 : ZMod 2) else 0) = s := by
  fin_cases s <;> rfl

/-- [proved-standard] **The tower of parity is parity of all the inputs.** -/
theorem tower_parity : ∀ k : ℕ, tower (parityFn ι) k = parityFn (Fin k → ι)
  | 0 => by
    funext x
    simp only [tower, parityFn, parity, Fintype.sum_unique]
    have : (default : Fin 0 → ι) = Fin.elim0 := Subsingleton.elim _ _
    rw [this]
    cases x Fin.elim0 <;> decide
  | k + 1 => by
    funext x
    rw [tower_succ, tower_parity k]
    simp only [composeFn, parityFn, parity, ite_decide_eq]
    congr 2
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    exact (Fin.snocEquiv (fun _ => ι)).sum_comp (fun v => if x v then (1 : ZMod 2) else 0)

/-- [proved-standard] Every level of parity's tower pays Khrapchenko's price in full: `(n^k)² ≤ 2^(price)`. -/
theorem parity_tower_depth [Nonempty ι] (k : ℕ) :
    (Fintype.card ι ^ k) ^ 2 ≤ 2 ^ depthPrice (tower (parityFn ι) k) := by
  obtain ⟨f, hf, hd⟩ := exists_depthPrice (exists_formula (tower (parityFn ι) k))
  rw [tower_parity] at hf
  have := parity_depth f hf
  rw [Fintype.card_fun, Fintype.card_fin, hd] at this
  exact this

/-- [proved-standard] **Parity's limit price is at least `2·log₂ n`**, with `n` the count of inputs: the price of a pair count
over a rectangle composes with no loss. -/
theorem parity_limitPrice [Nonempty ι] :
    2 * Real.logb 2 (Fintype.card ι) ≤ limitPrice (parityFn ι) := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  refine ge_of_tendsto (tendsto_limitPrice (parityFn ι)) ?_
  rw [Filter.eventually_atTop]
  refine ⟨1, fun k hk => ?_⟩
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [le_div_iff₀ hk']
  have h := parity_tower_depth (ι := ι) k
  have hR : ((Fintype.card ι : ℝ) ^ k) ^ 2 ≤ (2 : ℝ) ^ depthPrice (tower (parityFn ι) k) := by exact_mod_cast h
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hR
  rw [← pow_mul, Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hlog
  unfold towerPrice
  push_cast at hlog ⊢
  linarith

/-- [definition] Parity of two inputs by one turn of each literal: `(x₀ ∧ ¬x₁) ∨ (¬x₀ ∧ x₁)`, depth two. -/
def xorTwo : Formula (Fin 2) :=
  .disj (.conj (.lit 0 true) (.lit 1 false)) (.conj (.lit 0 false) (.lit 1 true))

theorem xorTwo_computes : Computes xorTwo (parityFn (Fin 2)) := by
  intro x
  simp only [xorTwo, Formula.eval, parityFn, parity, Fin.sum_univ_two]
  cases x 0 <;> cases x 1 <;> rfl

/-- [proved-standard] **For parity of two inputs the limit price equals the price, two:** Karchmer, Raz and Wigderson's
equality holds in the smallest case, with Khrapchenko's price as the floor and one turn of each literal as the ceiling. -/
theorem limitPrice_parity_two : limitPrice (parityFn (Fin 2)) = 2 ∧ depthPrice (parityFn (Fin 2)) = 2 := by
  have hle : depthPrice (parityFn (Fin 2)) ≤ 2 := depthPrice_le xorTwo_computes
  have hge : 2 ≤ depthPrice (parityFn (Fin 2)) := by
    obtain ⟨f, hf, hd⟩ := exists_depthPrice (exists_formula (parityFn (Fin 2)))
    have h := parity_depth f hf
    rw [Fintype.card_fin, hd] at h
    by_contra hlt
    push Not at hlt
    have : 2 ^ depthPrice (parityFn (Fin 2)) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hprice : depthPrice (parityFn (Fin 2)) = 2 := le_antisymm hle hge
  refine ⟨le_antisymm ?_ ?_, hprice⟩
  · have := limitPrice_le_depthPrice (parityFn (Fin 2))
    rw [hprice] at this
    exact_mod_cast this
  · have := parity_limitPrice (ι := Fin 2)
    rw [Fintype.card_fin, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num)] at this
    linarith

end ParityTower


/-! ### Parity's limit price is `2·log₂ n` at every `n`; parity of three inputs has price four -/

section ParityCeiling

/-- [definition] The turn of two formulas, `(p ∧ ¬q) ∨ (¬p ∧ q)`: two levels above the deeper one. -/
def xorF {α : Type*} (p q : Formula α) : Formula α := .disj (.conj p q.neg) (.conj p.neg q)

theorem eval_xorF {α : Type*} (p q : Formula α) (x : α → Bool) : (xorF p q).eval x = xor (p.eval x) (q.eval x) := by
  simp only [xorF, Formula.eval, Formula.eval_neg]
  cases p.eval x <;> cases q.eval x <;> rfl

theorem depth_xorF {α : Type*} (p q : Formula α) : (xorF p q).depth = max p.depth q.depth + 2 := by
  simp only [xorF, Formula.depth, Formula.depth_neg]
  omega

/-- [proved-standard] Parity of a joined row is the turn of the two parts' parities. -/
theorem parity_split (a b : ℕ) (x : Fin (a + b) → Bool) :
    parityFn (Fin (a + b)) x =
      xor (parityFn (Fin a) (fun i => x (Fin.castAdd b i))) (parityFn (Fin b) (fun i => x (Fin.natAdd a i))) := by
  have hs : parity x = parity (fun i => x (Fin.castAdd b i)) + parity (fun i => x (Fin.natAdd a i)) := by
    simp only [parity]
    exact Fin.sum_univ_add _
  simp only [parityFn]
  rw [hs]
  generalize parity (fun i => x (Fin.castAdd b i)) = s
  generalize parity (fun i => x (Fin.natAdd a i)) = t
  fin_cases s <;> fin_cases t <;> rfl

/-- [proved-standard] Parity does not see how the places are named. -/
theorem parity_reindex {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (e : α ≃ β) (x : β → Bool) :
    parityFn α (x ∘ e) = parityFn β x := by
  simp only [parityFn, parity, Function.comp_apply]
  rw [e.sum_comp (fun j => if x j then (1 : ZMod 2) else 0)]
  congr

theorem lit_computes_parity_one : Computes (.lit 0 true : Formula (Fin 1)) (parityFn (Fin 1)) := by
  intro x
  simp only [Formula.eval, parityFn, parity, Fin.sum_univ_one]
  cases x 0 <;> rfl

/-- [proved-standard] **Parity of `N ≤ 2^m` inputs has a formula of depth `2·m`**, by halving: each half's parity, turned
against the other's. -/
theorem parity_fin_depth (m : ℕ) : ∀ N : ℕ, 0 < N → N ≤ 2 ^ m →
    ∃ f : Formula (Fin N), Computes f (parityFn (Fin N)) ∧ f.depth ≤ 2 * m := by
  induction m with
  | zero =>
    intro N hN hle
    have h1 : N = 1 := by simp at hle; omega
    subst h1
    exact ⟨_, lit_computes_parity_one, by simp [Formula.depth]⟩
  | succ m ih =>
    intro N hN hle
    by_cases h1 : N = 1
    · subst h1
      exact ⟨_, lit_computes_parity_one, by simp [Formula.depth]⟩
    · rw [pow_succ] at hle
      obtain ⟨fa, hfa, hda⟩ := ih ((N + 1) / 2) (by omega) (by omega)
      obtain ⟨fb, hfb, hdb⟩ := ih (N / 2) (by omega) (by omega)
      have hab : (N + 1) / 2 + N / 2 = N := by omega
      refine ⟨(xorF (fa.map (Fin.castAdd (N / 2))) (fb.map (Fin.natAdd ((N + 1) / 2)))).map (Fin.cast hab), ?_, ?_⟩
      · intro x
        rw [Formula.eval_map, eval_xorF, Formula.eval_map, Formula.eval_map, hfa, hfb]
        rw [← parity_reindex (finCongr hab) x]
        exact (parity_split _ _ _).symm
      · rw [Formula.depth_map, depth_xorF, Formula.depth_map, Formula.depth_map]
        omega

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- [proved-standard] **Parity's price is at most `2·⌈log₂ n⌉`.** -/
theorem parity_depthPrice_le [Nonempty ι] : depthPrice (parityFn ι) ≤ 2 * Nat.clog 2 (Fintype.card ι) := by
  obtain ⟨f, hf, hd⟩ := parity_fin_depth (Nat.clog 2 (Fintype.card ι)) (Fintype.card ι) Fintype.card_pos
    (Nat.le_pow_clog (by norm_num) _)
  let e := Fintype.equivFin ι
  have hc : Computes (f.map e.symm) (parityFn ι) := fun x => by
    rw [Formula.eval_map, hf, parity_reindex]
  exact (depthPrice_le hc).trans (by rw [Formula.depth_map]; exact hd)

theorem clog_le_logb (M : ℕ) (hM : 0 < M) : (Nat.clog 2 M : ℝ) ≤ Real.logb 2 M + 1 := by
  rcases Nat.lt_or_ge 1 M with h | h
  · have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h
    have h2 : ((2 : ℝ) ^ (Nat.clog 2 M).pred) < M := by exact_mod_cast h1
    have h3 := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) h2
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h3
    have hpos := Nat.clog_pos (b := 2) (by norm_num) h
    have h4 : ((Nat.clog 2 M).pred : ℝ) = (Nat.clog 2 M : ℝ) - 1 := by
      rw [Nat.pred_eq_sub_one, Nat.cast_sub hpos, Nat.cast_one]
    linarith
  · have : M = 1 := by omega
    subst this
    simp [Nat.clog_one_right]

/-- [proved-standard] **Parity's limit price is `2·log₂ n` at every `n`:** Khrapchenko's floor survives the tower
(`parity_limitPrice`), and halving gives the ceiling `2·⌈log₂ n^k⌉` at the height `k`, whose rounding is lost per level as `k`
grows. -/
theorem limitPrice_parity [Nonempty ι] : limitPrice (parityFn ι) = 2 * Real.logb 2 (Fintype.card ι) := by
  refine le_antisymm ?_ parity_limitPrice
  set L := Real.logb 2 (Fintype.card ι)
  have hup : ∀ k : ℕ, 1 ≤ k → towerPrice (parityFn ι) k / k ≤ 2 * L + 2 / k := by
    intro k hk
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    unfold towerPrice
    rw [tower_parity]
    have h1 := parity_depthPrice_le (ι := Fin k → ι)
    rw [Fintype.card_fun, Fintype.card_fin] at h1
    have h2 := clog_le_logb (Fintype.card ι ^ k) (pow_pos Fintype.card_pos k)
    rw [Nat.cast_pow, Real.logb_pow] at h2
    have h1' : (depthPrice (parityFn (Fin k → ι)) : ℝ) ≤ 2 * (Nat.clog 2 (Fintype.card ι ^ k) : ℝ) := by
      exact_mod_cast h1
    rw [div_le_iff₀ hk']
    have e : (2 * L + 2 / k) * k = 2 * (k * L + 1) := by field_simp
    rw [e]
    linarith
  have ht : Filter.Tendsto (fun k : ℕ => 2 * L + 2 / (k : ℝ)) Filter.atTop (nhds (2 * L)) := by
    simpa using (tendsto_const_nhds (x := 2 * L)).add (tendsto_const_div_atTop_nhds_zero_nat (2 : ℝ))
  refine le_of_tendsto_of_tendsto (tendsto_limitPrice _) ht ?_
  rw [Filter.EventuallyLE, Filter.eventually_atTop]
  exact ⟨1, hup⟩

/-- [definition] Parity of three inputs by two turns: depth four. -/
def xorThree : Formula (Fin 3) := xorF (xorF (.lit 0 true) (.lit 1 true)) (.lit 2 true)

theorem xorThree_computes : Computes xorThree (parityFn (Fin 3)) := by
  intro x
  simp only [xorThree, eval_xorF, Formula.eval, parityFn, parity, Fin.sum_univ_three]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> rfl

/-- [proved-standard] **The limit price is not the price past two inputs:** parity of three inputs has price four (Khrapchenko's
`9 ≤ 2^depth` forbids three, two turns give four) and limit price `2·log₂ 3 < 4`. The limit price is the smooth quantity and the
depth its rounding up; the composition conjecture is stated against the price with a bounded loss. -/
theorem parity_three :
    depthPrice (parityFn (Fin 3)) = 4 ∧ limitPrice (parityFn (Fin 3)) = 2 * Real.logb 2 3 ∧
      limitPrice (parityFn (Fin 3)) < depthPrice (parityFn (Fin 3)) := by
  have hle : depthPrice (parityFn (Fin 3)) ≤ 4 := by
    have := depthPrice_le xorThree_computes
    have hd : xorThree.depth = 4 := by simp [xorThree, depth_xorF, Formula.depth]
    omega
  have hge : 4 ≤ depthPrice (parityFn (Fin 3)) := by
    obtain ⟨f, hf, hd⟩ := exists_depthPrice (exists_formula (parityFn (Fin 3)))
    have h := parity_depth f hf
    rw [Fintype.card_fin, hd] at h
    by_contra hlt
    push Not at hlt
    have : 2 ^ depthPrice (parityFn (Fin 3)) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hprice : depthPrice (parityFn (Fin 3)) = 4 := le_antisymm hle hge
  have hlim : limitPrice (parityFn (Fin 3)) = 2 * Real.logb 2 3 := by
    rw [limitPrice_parity, Fintype.card_fin, Nat.cast_ofNat]
  refine ⟨hprice, hlim, ?_⟩
  rw [hprice, hlim]
  have h3 : Real.logb 2 3 < Real.logb 2 4 := Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  have h4 : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  push_cast
  linarith

end ParityCeiling

end Holonics.Computation.FormulaPrice
