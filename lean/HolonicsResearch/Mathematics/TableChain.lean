import Mathlib

/-!
# An evaluation under a table: a step replaces one meeting by its value, and the chain ends at the value named

[proved-standard] The source is the record of December 3
(`research/records/2026-12-03_A_TABLE_THAT_STANDS_IN_THE_PASSAGE_IS_THE_WHOLE_LAW_OF_AN_EVALUATION_A_STEP_REPLACES_ONE_MEETING_BY_ITS_VALUE_A_QUESTION_IS_THE_QUESTION_ABOVE_IT_WITH_A_SLIP_AND_A_WORD_UNDER_A_TABLE_IS_A_WALK.md`;
atlas `radix.table-chain-one-meeting-a-step`). It stands beside the unfolding (`HolonicsResearch.Mathematics.Unfolding`), where a
product's chain keeps its class at every step, and the adder's blends (`HolonicsResearch.Mathematics.AdderBlends`).

An expression is a value, or two expressions under a sign. A table gives, for each sign, a value for every two values that
meet under it. Nothing else is assumed of a table: it need not be associative, commutative or a group's.

1. **A step keeps the value named** (`eval_step`): replacing the first meeting, the first place from the left where two values
   stand under one sign, by the table's value for it leaves the expression's value as it was. Every line of a chain names one
   value, under every table.
2. **A step spends one value** (`leaves_step`), so **the chain ends at the value, in one step less than the expression holds
   values, never at a count handed in** (`chain_ends`).
3. **A word is a run** (`eval_word`): an expression with every right side a single value is a fold of the table along the
   word: a machine of finitely many states run on its input, the state the value so far.
4. **Where a table's rows commute, a word's end reads only the count of each value** (`walk_reads_counts`): the walk has a
   blend, the multiset of its input, and no order need be kept. The foundation holds the statement for any family of
   transports, in both directions (`Holonics.Foundation.Chronology.orderBlind_iff_commute`); this is its reading at a
   table's fold. A commutative and associative table is such a one (`commutative_associative_rows_commute`); a ring of
   values under its sum is the plain case.
5. **Where they do not, order is part of the answer** (`order_is_read_where_rows_do_not_commute`): under implication on two
   values, two words of the same counts from the same start end apart.
-/

namespace Holonics.TableChain

/-- An expression: a value, or two expressions under a sign. -/
inductive Expr (σ α : Type) where
  | value : α → Expr σ α
  | meet : Expr σ α → σ → Expr σ α → Expr σ α

namespace Expr

variable {σ α : Type}

/-- The value an expression names under a table. -/
def eval (op : σ → α → α → α) : Expr σ α → α
  | value a => a
  | meet l s r => op s (eval op l) (eval op r)

/-- The count of an expression's values. -/
def leaves : Expr σ α → ℕ
  | value _ => 1
  | meet l _ r => leaves l + leaves r

/-- One step: the first meeting, the first place from the left where two values stand under one sign, replaced by the
table's value for it. An operation's operands are values before it applies, the left one first. -/
def step (op : σ → α → α → α) : Expr σ α → Expr σ α
  | value a => value a
  | meet (value a) s (value b) => value (op s a b)
  | meet (value a) s (meet l t r) => meet (value a) s (step op (meet l t r))
  | meet (meet l t r) s r' => meet (step op (meet l t r)) s r'

theorem leaves_pos (e : Expr σ α) : 0 < leaves e := by
  induction e with
  | value a => exact Nat.one_pos
  | meet l s r ihl _ => exact Nat.add_pos_left ihl _

/-- A step keeps the value named: every line of a chain names one value. -/
theorem eval_step (op : σ → α → α → α) (e : Expr σ α) : eval op (step op e) = eval op e := by
  induction e with
  | value a => rfl
  | meet l s r ihl ihr =>
    cases l with
    | value a =>
      cases r with
      | value b => rfl
      | meet rl t rr =>
        show op s a (eval op (step op (meet rl t rr))) = op s a (eval op (meet rl t rr))
        rw [ihr]
    | meet ll t lr =>
      show op s (eval op (step op (meet ll t lr))) (eval op r) = op s (eval op (meet ll t lr)) (eval op r)
      rw [ihl]

/-- A step spends one value. -/
theorem leaves_step (op : σ → α → α → α) (e : Expr σ α) (h : 1 < leaves e) : leaves (step op e) + 1 = leaves e := by
  induction e with
  | value a => exact absurd h (lt_irrefl 1)
  | meet l s r ihl ihr =>
    cases l with
    | value a =>
      cases r with
      | value b => rfl
      | meet rl t rr =>
        have hr : 1 < leaves (meet rl t rr) := by
          have := leaves_pos rl
          have := leaves_pos rr
          show 1 < leaves rl + leaves rr
          omega
        have := ihr hr
        show 1 + leaves (step op (meet rl t rr)) + 1 = 1 + leaves (meet rl t rr)
        omega
    | meet ll t lr =>
      have hl : 1 < leaves (meet ll t lr) := by
        have := leaves_pos ll
        have := leaves_pos lr
        show 1 < leaves ll + leaves lr
        omega
      have := ihl hl
      show leaves (step op (meet ll t lr)) + leaves r + 1 = leaves (meet ll t lr) + leaves r
      omega

/-- The chain ends at the value named, in one step less than the expression holds values. -/
theorem chain_ends (op : σ → α → α → α) : ∀ (n : ℕ) (e : Expr σ α), leaves e = n + 1 → (step op)^[n] e = value (eval op e)
  | 0, e, h => by
    cases e with
    | value a => rfl
    | meet l s r =>
      have := leaves_pos l
      have := leaves_pos r
      have h' : leaves l + leaves r = 0 + 1 := h
      omega
  | n + 1, e, h => by
    have hs := leaves_step op e (by omega)
    rw [Function.iterate_succ_apply, chain_ends op n (step op e) (by omega), eval_step]

/-- A word: a first value, then signs and values, the expression written `a s₁ b₁ s₂ b₂ …`. -/
def word (a : α) (w : List (σ × α)) : Expr σ α :=
  w.foldl (fun e p => meet e p.1 (value p.2)) (value a)

theorem eval_foldl (op : σ → α → α → α) (w : List (σ × α)) (e : Expr σ α) :
    eval op (w.foldl (fun e p => meet e p.1 (value p.2)) e) = w.foldl (fun q p => op p.1 q p.2) (eval op e) := by
  induction w generalizing e with
  | nil => rfl
  | cons p w ih => exact ih (meet e p.1 (value p.2))

/-- A word is a run: its value is the table folded along it, the state the value so far. -/
theorem eval_word (op : σ → α → α → α) (a : α) (w : List (σ × α)) :
    eval op (word a w) = w.foldl (fun q p => op p.1 q p.2) a :=
  eval_foldl op w (value a)

end Expr

/-- A commutative and associative table's rows commute. -/
theorem commutative_associative_rows_commute {α : Type} (f : α → α → α) (comm : ∀ a b, f a b = f b a)
    (assoc : ∀ a b c, f (f a b) c = f a (f b c)) (q a b : α) : f (f q a) b = f (f q b) a := by
  rw [assoc, comm a b, ← assoc]

/-- Where a table's rows commute, a word's end reads only the count of each value: two words that hold the same values as
often end at one value from one start. -/
theorem walk_reads_counts {α : Type} (f : α → α → α) (rows : ∀ q a b, f (f q a) b = f (f q b) a) {w w' : List α}
    (p : w.Perm w') (a : α) : w.foldl f a = w'.foldl f a :=
  haveI : RightCommutative f := ⟨rows⟩
  p.foldl_eq a

/-- Where they do not, order is part of the answer: under implication on two values, two words of the same counts from the
same start end apart. -/
theorem order_is_read_where_rows_do_not_commute :
    ∃ w w' : List Bool, w.Perm w' ∧ w.foldl (fun q a => !q || a) true ≠ w'.foldl (fun q a => !q || a) true :=
  ⟨[false, true], [true, false], List.Perm.swap true false [], by decide⟩

end Holonics.TableChain
