import Mathlib

/-!
# An adder's place is the two blends at once, and exactly one of three is the place they do not share

[proved-standard] The source is the record of December 2
(`research/records/2026-12-02_ONE_STEP_AT_EVERY_GRADE_A_PLACE_IS_NAMED_AGAINST_LANDMARKS_A_PATH_IS_PRICED_IN_ITS_MEDIUMS_CURRENT_A_CLASS_THE_TURN_KEEPS_CONDENSES_AND_A_SEARCH_IS_A_RELAXATION_WHERE_ITS_PARTIAL_ANSWERS_BLEND.md`
§6; atlas `key.adder-place-is-the-two-blends`). It stands beside the place complex (`HolonicsResearch.Mathematics.PlaceComplex`),
where carrying solves for a boundary, and the unfolding (`HolonicsResearch.Mathematics.Unfolding`), where a table's entry is a
turn and a winding.

A blend is an operation that takes several answers of a relation, place by place, to an answer. A relation with a blend is
solved by a relaxation that carries what stays possible from place to place, or by elimination; the theorem of the finite
constraint languages (Schaefer 1978 on two values; Bulatov 2017 and Zhuk 2017 on every finite set) is that a language with no
blend holds satisfiability. That theorem is not proved here. What is proved, on bits:

1. **A place of an adder is a carry and a digit** (`adder_place`): `a + b + c = 2 · majority + parity`.
2. **The carry is the blend of agreement** (`majority_nearUnanimity`): where all but one of its arguments agree it returns what
   they agree on. Taken place by place over three rows of two places it returns one of the rows (`majority_is_a_row`), so it
   keeps every relation of two places (`majority_keeps_binary`), and it keeps the relation that a place's carry is zero
   (`majority_keeps_carry_zero`).
3. **The digit is the blend of difference** (`parity_maltsev`): `parity x y y = x = parity y y x`. Taken place by place it keeps
   every parity equation (`parity_keeps_affine`), the relation that a place's digit is one among them.
4. **Each blend breaks the other's relation** (`majority_breaks_parity`, `parity_breaks_clause`).
5. **Exactly one of three is the adder's place read whole** (`oneInThree_iff`): its digit is one and its carry is zero. Each
   half has its blend, and the two together have neither, nor the meet, nor the join, nor a constant
   (`oneInThree_no_majority`, `oneInThree_no_parity`, `oneInThree_no_meet`, `oneInThree_no_join`,
   `oneInThree_no_constant`): the turn and the winding of one place, asked for together, are the relation that none of the
   six blends of two values keeps.
-/

namespace Holonics.AdderBlends

/-- [definition] The carry of three bits: what two of them agree on. -/
def majority (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

/-- [definition] The digit of three bits: their sum on the circle of two. -/
def parity (a b c : Bool) : Bool := xor (xor a b) c

/-- [proved-standard] A place of an adder: three bits are twice their carry and their digit. -/
theorem adder_place (a b c : Bool) :
    a.toNat + b.toNat + c.toNat = 2 * (majority a b c).toNat + (parity a b c).toNat := by
  cases a <;> cases b <;> cases c <;> rfl

/-- [proved-standard] The carry returns what all but one of its arguments agree on. -/
theorem majority_nearUnanimity (x y : Bool) :
    majority x x y = x ∧ majority x y x = x ∧ majority y x x = x := by
  cases x <;> cases y <;> decide

/-- [proved-standard] The digit undoes a repeated argument on either side. -/
theorem parity_maltsev (x y : Bool) : parity x y y = x ∧ parity y y x = x := by
  cases x <;> cases y <;> decide

/-- [proved-standard] Taken place by place over three rows of two places, the carry is one of the rows: two of three agree
with it at each place, and two pairs out of three share a row. -/
theorem majority_is_a_row (a₁ a₂ a₃ b₁ b₂ b₃ : Bool) :
    (majority a₁ a₂ a₃ = a₁ ∧ majority b₁ b₂ b₃ = b₁) ∨ (majority a₁ a₂ a₃ = a₂ ∧ majority b₁ b₂ b₃ = b₂) ∨
      (majority a₁ a₂ a₃ = a₃ ∧ majority b₁ b₂ b₃ = b₃) := by
  cases a₁ <;> cases a₂ <;> cases a₃ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> decide

/-- [proved-standard] So the carry keeps every relation of two places: three answers blend to an answer. -/
theorem majority_keeps_binary (R : Bool → Bool → Prop) {a₁ a₂ a₃ b₁ b₂ b₃ : Bool}
    (h₁ : R a₁ b₁) (h₂ : R a₂ b₂) (h₃ : R a₃ b₃) : R (majority a₁ a₂ a₃) (majority b₁ b₂ b₃) := by
  rcases majority_is_a_row a₁ a₂ a₃ b₁ b₂ b₃ with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb] <;> assumption

/-- [proved-standard] The digit taken place by place is the digit of the rows' digits. -/
theorem parity_interchange (x₁ y₁ z₁ x₂ y₂ z₂ x₃ y₃ z₃ : Bool) :
    parity (parity x₁ x₂ x₃) (parity y₁ y₂ y₃) (parity z₁ z₂ z₃) =
      parity (parity x₁ y₁ z₁) (parity x₂ y₂ z₂) (parity x₃ y₃ z₃) := by
  cases x₁ <;> cases y₁ <;> cases z₁ <;> cases x₂ <;> cases y₂ <;> cases z₂ <;> cases x₃ <;> cases y₃ <;> cases z₃ <;> rfl

/-- [proved-standard] So the digit keeps every parity equation: three answers of `x + y + z = d` blend to an answer. -/
theorem parity_keeps_affine {x₁ y₁ z₁ x₂ y₂ z₂ x₃ y₃ z₃ d : Bool}
    (h₁ : parity x₁ y₁ z₁ = d) (h₂ : parity x₂ y₂ z₂ = d) (h₃ : parity x₃ y₃ z₃ = d) :
    parity (parity x₁ x₂ x₃) (parity y₁ y₂ y₃) (parity z₁ z₂ z₃) = d := by
  rw [parity_interchange, h₁, h₂, h₃]
  cases d <;> rfl

/-- [proved-standard] The carry keeps the relation that a place's carry is zero (no two of its three bits stand). -/
theorem majority_keeps_carry_zero {a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : Bool}
    (h₁ : majority a₁ b₁ c₁ = false) (h₂ : majority a₂ b₂ c₂ = false) (h₃ : majority a₃ b₃ c₃ = false) :
    majority (majority a₁ a₂ a₃) (majority b₁ b₂ b₃) (majority c₁ c₂ c₃) = false := by
  revert h₁ h₂ h₃
  cases a₁ <;> cases b₁ <;> cases c₁ <;> cases a₂ <;> cases b₂ <;> cases c₂ <;> cases a₃ <;> cases b₃ <;> cases c₃ <;> decide

/-- [counterexample] The carry does not keep a parity equation: three answers of `x + y + z = 1` blend to none. -/
theorem majority_breaks_parity :
    parity true false false = true ∧ parity false true false = true ∧ parity false false true = true ∧
      parity (majority true false false) (majority false true false) (majority false false true) = false := by
  decide

/-- [counterexample] The digit does not keep a clause of two places: three answers of `x or y` blend to none. -/
theorem parity_breaks_clause :
    (true || false) = true ∧ (false || true) = true ∧ (true || true) = true ∧
      (parity true false true || parity false true true) = false := by
  decide

/-- [definition] Exactly one of three bits stands. -/
def oneInThree (a b c : Bool) : Prop := a.toNat + b.toNat + c.toNat = 1

/-- [proved-standard] Exactly one of three is the adder's place read whole: its digit is one and its carry is zero. -/
theorem oneInThree_iff (a b c : Bool) : oneInThree a b c ↔ parity a b c = true ∧ majority a b c = false := by
  unfold oneInThree
  cases a <;> cases b <;> cases c <;> decide

/-- [counterexample] Its three answers blend, under the carry, to no answer. -/
theorem oneInThree_no_majority :
    oneInThree true false false ∧ oneInThree false true false ∧ oneInThree false false true ∧
      ¬ oneInThree (majority true false false) (majority false true false) (majority false false true) := by
  unfold oneInThree
  decide

/-- [counterexample] Nor under the digit. -/
theorem oneInThree_no_parity :
    ¬ oneInThree (parity true false false) (parity false true false) (parity false false true) := by
  unfold oneInThree
  decide

/-- [counterexample] Nor under the meet of two answers. -/
theorem oneInThree_no_meet : ¬ oneInThree (true && false) (false && true) (false && false) := by
  unfold oneInThree
  decide

/-- [counterexample] Nor under their join. -/
theorem oneInThree_no_join : ¬ oneInThree (true || false) (false || true) (false || false) := by
  unfold oneInThree
  decide

/-- [counterexample] Nor does a constant answer it. With the four above these are the six blends of Schaefer's theorem on two
values: the two constants, the meet, the join, the carry and the digit. -/
theorem oneInThree_no_constant : ¬ oneInThree false false false ∧ ¬ oneInThree true true true := by
  unfold oneInThree
  decide

end Holonics.AdderBlends
