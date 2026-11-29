import Mathlib

/-!
# Agreement is the carry: one reset monoid on a held value

Source: the record
`2026-11-29_AGREEMENT_IS_THE_CARRY_ONE_RESET_ON_A_HELD_BIT_HER_LEADING_PLACE_IS_A_SMEARED_PHASE_AND_A_STEPS_BUDGET_IS_ITS_CHAINS`
§2 (atlas `lang.agreement-is-the-carry`).

A unit of a passage acts on a held value in one of two ways: it sets the value, whatever was held, or it passes what is held. A
move is `Option α`: `some v` sets `v`, `none` passes. A carry is that move on a bit, read from the pair of digits at a place
(generate sets one, kill sets zero, propagate passes), and an agreement is the same move on a feature, read from a word (the
controller sets its number, a word that bears none passes, the target reads what is held). `Mathematics/LevelLaws` counts the
propagating pairs (`card_propagate`); `Mathematics/CarryChainEulerian` holds the carry's chain over uniform digits.

[proved-derived; formal-checked] What is proved.

1. **The moves compose as maps of the held value** (`act_comp`): acting by `comp u v` (first `v`, then `u`) is acting by `v`
   and then by `u`.
2. **They form a monoid with the pass as its unit** (`comp_assoc`, `pass_comp`, `comp_pass`), and a set forgets what came
   before it (`set_comp`, a left zero). So a word's move (`word`) is read by any bracketing of its parts (`word_append`) and
   the value read after it is the fold of its moves (`act_word`): the scan is schedule-free.
3. **The carry is that move** (`carry_out_eq`): for digits `x, y < b` and a carry `c ≤ 1` in, the carry out
   `⌊(x + y + c)/b⌋` is the act of the pair's kind on `c`, with `b ≤ x + y` setting one, `x + y + 1 = b` passing and the rest
   setting zero.
4. **A leaky turn is a set or a pass only at its ends** (`affine_const_iff`, `affine_id_iff`): the held update
   `h ↦ γ h + β` forgets `h` exactly when `γ = 0` and passes it exactly when `γ = 1` and `β = 0`. A store that relaxes by
   `|γ| = 1/(1 + d)` with `0 < d` holds a value only as a decaying phase, never as a set or a pass.

What is cited and not proved here: every finite semigroup divides a cascade (wreath product) of finite simple groups dividing it
and copies of the reset monoid on two points (Krohn–Rhodes 1965), so the syntactic monoid of every regular language is built from
turns (the groups) and resets (this file's moves).
-/

namespace Holonics.Mathematics.ResetCarry

/-- A move on a held value: `none` passes it, `some v` sets it to `v`. -/
abbrev Move (α : Type*) := Option α

variable {α : Type*}

/-- A move's action on the held value. -/
def act : Move α → α → α
  | none, h => h
  | some v, _ => v

/-- `comp u v`: the move `v`, then the move `u`. -/
def comp : Move α → Move α → Move α
  | none, v => v
  | some w, _ => some w

theorem act_comp (u v : Move α) (h : α) : act (comp u v) h = act u (act v h) := by
  cases u <;> cases v <;> rfl

theorem comp_assoc (u v w : Move α) : comp (comp u v) w = comp u (comp v w) := by
  cases u <;> cases v <;> rfl

theorem pass_comp (v : Move α) : comp none v = v := rfl

theorem comp_pass (u : Move α) : comp u none = u := by
  cases u <;> rfl

theorem set_comp (w : α) (v : Move α) : comp (some w) v = some w := rfl

/-- A word's move, its units read in order (the head first). -/
def word : List (Move α) → Move α
  | [] => none
  | u :: us => comp (word us) u

theorem act_word (us : List (Move α)) (h : α) :
    act (word us) h = us.foldl (fun h u => act u h) h := by
  induction us generalizing h with
  | nil => rfl
  | cons u us ih => simp only [word, act_comp, List.foldl_cons, ih]

theorem word_append (us vs : List (Move α)) : word (us ++ vs) = comp (word vs) (word us) := by
  induction us with
  | nil => simp [word, comp_pass]
  | cons u us ih => simp only [List.cons_append, word, ih, comp_assoc]

/-- The kind of the two digits `x`, `y` at one place in base `b`: generate sets the carry, propagate passes it, kill clears it. -/
def kind (b x y : ℕ) : Move Bool :=
  if b ≤ x + y then some true else if x + y + 1 = b then none else some false

theorem carry_out_eq {b x y c : ℕ} (hx : x < b) (hy : y < b) (hc : c ≤ 1) :
    (x + y + c) / b = (act (kind b x y) (decide (c = 1))).toNat := by
  unfold kind
  split_ifs with h1 h2
  · have e : (x + y + c) / b = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [e]; rfl
  · interval_cases c
    · have e : (x + y + 0) / b = 0 := Nat.div_eq_of_lt (by omega)
      rw [e]; rfl
    · have e : (x + y + 1) / b = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      rw [e]; rfl
  · have e : (x + y + c) / b = 0 := Nat.div_eq_of_lt (by omega)
    rw [e]; rfl

theorem affine_const_iff {K : Type*} [Field K] (γ β : K) :
    (∀ x y : K, γ * x + β = γ * y + β) ↔ γ = 0 := by
  constructor
  · intro h
    simpa using h 1 0
  · rintro rfl x y
    simp

theorem affine_id_iff {K : Type*} [Field K] (γ β : K) :
    (∀ x : K, γ * x + β = x) ↔ γ = 1 ∧ β = 0 := by
  constructor
  · intro h
    have h0 := h 0
    simp only [mul_zero, zero_add] at h0
    subst h0
    have h1 := h 1
    simp only [mul_one, add_zero] at h1
    exact ⟨h1, rfl⟩
  · rintro ⟨rfl, rfl⟩ x
    simp

end Holonics.Mathematics.ResetCarry
