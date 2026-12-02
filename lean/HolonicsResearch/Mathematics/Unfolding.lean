import Mathlib

/-!
# An evaluation unfolds as a head walking a strand

[proved-standard] The source is the record of December 2
(`research/records/2026-12-02_AN_EVALUATION_UNFOLDS_AS_A_HEAD_WALKING_A_STRAND_EVERY_STEP_IS_ONE_DIVISION_WITH_REMAINDER_A_QUOTIENT_IS_THE_PRODUCTS_CHAIN_READ_UPWARD_AND_A_WRITTEN_SYMBOL_IS_THE_LOCK_HER_STORES_LACK.md`,
§4; atlas `radix.unfolding-class-kept`, `radix.quotient-product-chain`, `radix.unfolding-radix-free`). It extends the place complex
(`HolonicsResearch.Mathematics.PlaceComplex`): a number is a class of digit chains and carrying solves for the boundary; here the
chain is walked one boundary a step, and the walk is read in both directions.

What is proved, at every radix `b` and multiplier `m`.

1. **The class is kept** (`cls_step`). A state is the operand not yet spent, the head's carry, the settled digits and their count,
   and names `(X m + c) b^k + D`. The head's step to the left, one division by the radix, keeps it.
2. **The head is finite** (`carry_lt`): a carry under the multiplier stays under it. **The settled digits stay digits**
   (`settled_lt`), and **the operand is spent** (`operand_lt`), so the chain ends by its source and never by a count.
3. **A quotient is the product's chain read upward** (`up_step`, `step_up`): the step to the right, one division by the divisor, is
   the inverse of the step to the left wherever the carry is under the divisor, so the carry of the one is the remainder of the
   other. Where the settled digits are spent the state is Euclid's division (`spent_is_division`).
4. **Two strands under one head** (`cls_sumStep`): a sum's step keeps `(X + Y + c) b^k + D`.
5. **The class names no radix** (`step_sq`): two steps at radix `b` are one step at radix `b²`, state for state, so a coarser
   chain is the same law.
6. **A fold's unfolding is its scan** (`fold_scan`): the state `(s, rest)` names `foldl f s rest` at every step.
7. **A meeting that is the same at every place is one table** (`meeting_is_one_table`; the record §11.3; atlas
   `helical.meeting-is-one-table-at-every-place`). A step is moves and a meeting. A move that serves every set of symbols only
   chooses the place (`Holonics.Sufficiency.reusable_move_is_scalar`). Its other half: a map of streams that commutes with every
   move of place, and whose value at one place reads the stream through a finite window by a table, is that one table read through
   that window at every place. **Held apart they cost their sum, fused their product** (`factored_le_fused`): a receiver that
   keeps a table for each relation of places pays the product of the two counts, and a table kept at one relation of places says
   nothing at another.
8. **A table's entry is a turn and a winding, and only the turn is free of the frame** (the record §11.8; atlas
   `radix.turn-moves-freely-winding-reads-the-frame`). The turn of a product reads only the turns of its factors
   (`turn_reads_turns`), so it is one table in every frame. The winding is no function of the turns (`winding_reads_lift`): it
   reads the lift, which a frame supplies. A reading that keeps the turn and takes the lift from another sheet is off by a whole
   number of windings (`kept_turn_slip`): at radix ten, a leading digit off by one with the last digit kept.
9. **A chain she writes is answered line by line** (the record §11.9; atlas `radix.answered-chain-splits-by-line`). For any
   quantity a step keeps and any lines she writes, the quantity's whole change is the sum, over her lines, of each line's own
   difference from the step of the line above it (`answered_chain_splits`; the product chain's, `answered_product_chain_splits`),
   so a chain whose every line is the step of the line above names the question's value at its last line
   (`answered_chain_whole`). Held against the chain the question fixes, one differing line stands as the same difference at
   every line below it, though each of those lines follows from hers (`reference_counts_a_slip_at_every_line`).
-/

namespace Holonics.Unfolding

/-- A product chain's state: the operand not yet spent, the head's carry, the settled digits' value and their count. -/
structure State where
  operand : ℕ
  carry : ℕ
  settled : ℕ
  count : ℕ
  deriving DecidableEq, Repr

/-- The class a state names at radix `b` under the multiplier `m`. -/
def cls (b m : ℕ) (s : State) : ℕ := (s.operand * m + s.carry) * b ^ s.count + s.settled

/-- The head's step to the left: the operand's last digit by the multiplier with the carry, divided by the radix; the quotient
stays with the head and the remainder joins the settled digits. -/
def step (b m : ℕ) (s : State) : State where
  operand := s.operand / b
  carry := (s.operand % b * m + s.carry) / b
  settled := (s.operand % b * m + s.carry) % b * b ^ s.count + s.settled
  count := s.count + 1

/-- The head's step to the right: the carry with the top settled digit, divided by the divisor; the quotient joins the operand
and the remainder stays with the head. -/
def up (b m : ℕ) (s : State) : State where
  operand := s.operand * b + (s.carry * b + s.settled / b ^ (s.count - 1)) / m
  carry := (s.carry * b + s.settled / b ^ (s.count - 1)) % m
  settled := s.settled % b ^ (s.count - 1)
  count := s.count - 1

/-- **The class is kept**: every line of an unfolding names the question's value. -/
theorem cls_step (b m : ℕ) (s : State) : cls b m (step b m s) = cls b m s := by
  obtain ⟨X, c, D, k⟩ := s
  simp only [cls, step]
  have hX := Nat.div_add_mod X b
  have hT := Nat.div_add_mod (X % b * m + c) b
  calc (X / b * m + (X % b * m + c) / b) * b ^ (k + 1) + ((X % b * m + c) % b * b ^ k + D)
      = (b * (X / b) * m + (b * ((X % b * m + c) / b) + (X % b * m + c) % b)) * b ^ k + D := by ring
    _ = (b * (X / b) * m + (X % b * m + c)) * b ^ k + D := by rw [hT]
    _ = ((b * (X / b) + X % b) * m + c) * b ^ k + D := by ring
    _ = (X * m + c) * b ^ k + D := by rw [hX]

/-- **The head is finite**: a carry under the multiplier stays under it. -/
theorem carry_lt (b m : ℕ) (s : State) (hc : s.carry < m) : (step b m s).carry < m := by
  obtain ⟨X, c, D, k⟩ := s
  have hc' : c < m := hc
  simp only [step]
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [Nat.div_zero]; omega
  · apply Nat.div_lt_of_lt_mul
    have hd : X % b + 1 ≤ b := Nat.mod_lt _ hb
    have h := Nat.mul_le_mul_right m hd
    nlinarith

/-- **The settled digits stay digits.** -/
theorem settled_lt (b m : ℕ) (s : State) (hb : 0 < b) (hD : s.settled < b ^ s.count) :
    (step b m s).settled < b ^ (step b m s).count := by
  obtain ⟨X, c, D, k⟩ := s
  have hD' : D < b ^ k := hD
  simp only [step]
  have he : (X % b * m + c) % b + 1 ≤ b := Nat.mod_lt _ hb
  have h := Nat.mul_le_mul_right (b ^ k) he
  rw [pow_succ]
  nlinarith

/-- **The operand is spent**: each step shortens it, so the chain ends by its source. -/
theorem operand_lt (b m : ℕ) (s : State) (hb : 1 < b) (hX : 0 < s.operand) : (step b m s).operand < s.operand :=
  Nat.div_lt_self hX hb

/-- **A quotient is the product's chain read upward**: the step to the right undoes the step to the left. -/
theorem up_step (b m : ℕ) (s : State) (hb : 0 < b) (hc : s.carry < m) (hD : s.settled < b ^ s.count) :
    up b m (step b m s) = s := by
  obtain ⟨X, c, D, k⟩ := s
  have hc' : c < m := hc
  have hD' : D < b ^ k := hD
  have hm : 0 < m := by omega
  have hp : 0 < b ^ k := pow_pos hb _
  have h1 : ((X % b * m + c) % b * b ^ k + D) / b ^ k = (X % b * m + c) % b := by
    rw [Nat.mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt hD', Nat.add_zero]
  have h2 : ((X % b * m + c) % b * b ^ k + D) % b ^ k = D := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hD']
  have h3 : (X % b * m + c) / b * b + (X % b * m + c) % b = X % b * m + c := Nat.div_add_mod' _ _
  have h4 : (X % b * m + c) / m = X % b := by
    rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hc', Nat.add_zero]
  have h5 : (X % b * m + c) % m = c := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc']
  have h6 : X / b * b + X % b = X := Nat.div_add_mod' _ _
  simp only [up, step, Nat.add_sub_cancel, h1, h2, h3, h4, h5, h6]

/-- **The product's chain is the quotient's read downward**: the step to the left undoes the step to the right. -/
theorem step_up (b m : ℕ) (s : State) (hb : 0 < b) (hk : 0 < s.count) (hc : s.carry < m)
    (hD : s.settled < b ^ s.count) : step b m (up b m s) = s := by
  obtain ⟨X, c, D, k⟩ := s
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have : 0 < k := hk; omega⟩
  have hc' : c < m := hc
  have hD' : D < b ^ (j + 1) := hD
  have hp : 0 < b ^ j := pow_pos hb _
  have he : D / b ^ j < b := by
    rw [Nat.div_lt_iff_lt_mul hp, Nat.mul_comm, ← pow_succ]
    exact hD'
  -- the head's operand with the top settled digit, and its division by the divisor
  have hq : (c * b + D / b ^ j) / m < b := by
    apply Nat.div_lt_of_lt_mul
    have h := Nat.mul_le_mul_right b (show c + 1 ≤ m from hc')
    nlinarith
  have h1 : (X * b + (c * b + D / b ^ j) / m) % b = (c * b + D / b ^ j) / m := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hq]
  have h2 : (X * b + (c * b + D / b ^ j) / m) / b = X := by
    rw [Nat.mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt hq, Nat.add_zero]
  have h3 : (c * b + D / b ^ j) / m * m + (c * b + D / b ^ j) % m = c * b + D / b ^ j := Nat.div_add_mod' _ _
  have h4 : (c * b + D / b ^ j) / b = c := by
    rw [Nat.mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt he, Nat.add_zero]
  have h5 : (c * b + D / b ^ j) % b = D / b ^ j := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt he]
  have h6 : D / b ^ j * b ^ j + D % b ^ j = D := Nat.div_add_mod' _ _
  simp only [up, step, Nat.add_sub_cancel, h1, h2, h3, h4, h5, h6]

/-- **Where the settled digits are spent, the state is Euclid's division** of the class by the divisor. -/
theorem spent_is_division (b m : ℕ) (s : State) (hk : s.count = 0) (hD : s.settled < b ^ s.count)
    (hc : s.carry < m) : s.operand = cls b m s / m ∧ s.carry = cls b m s % m := by
  obtain ⟨X, c, D, k⟩ := s
  obtain rfl : k = 0 := hk
  have hc' : c < m := hc
  have hD' : D = 0 := by have : D < b ^ 0 := hD; simpa using this
  have hm : 0 < m := by omega
  subst hD'
  simp only [cls, pow_zero, Nat.mul_one, Nat.add_zero]
  constructor
  · rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hc', Nat.add_zero]
  · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc']

/-- A sum's state: two strands, the head's carry, the settled digits and their count. -/
structure SumState where
  left : ℕ
  right : ℕ
  carry : ℕ
  settled : ℕ
  count : ℕ
  deriving DecidableEq, Repr

/-- The class a sum's state names. -/
def sumCls (b : ℕ) (s : SumState) : ℕ := (s.left + s.right + s.carry) * b ^ s.count + s.settled

/-- The head's step over two strands. -/
def sumStep (b : ℕ) (s : SumState) : SumState where
  left := s.left / b
  right := s.right / b
  carry := (s.left % b + s.right % b + s.carry) / b
  settled := (s.left % b + s.right % b + s.carry) % b * b ^ s.count + s.settled
  count := s.count + 1

/-- **Two strands under one head**: a sum's step keeps its class. -/
theorem cls_sumStep (b : ℕ) (s : SumState) : sumCls b (sumStep b s) = sumCls b s := by
  obtain ⟨X, Y, c, D, k⟩ := s
  simp only [sumCls, sumStep]
  have hX := Nat.div_add_mod X b
  have hY := Nat.div_add_mod Y b
  have hT := Nat.div_add_mod (X % b + Y % b + c) b
  calc (X / b + Y / b + (X % b + Y % b + c) / b) * b ^ (k + 1) + ((X % b + Y % b + c) % b * b ^ k + D)
      = (b * (X / b) + b * (Y / b) + (b * ((X % b + Y % b + c) / b) + (X % b + Y % b + c) % b)) * b ^ k + D := by ring
    _ = (b * (X / b) + b * (Y / b) + (X % b + Y % b + c)) * b ^ k + D := by rw [hT]
    _ = ((b * (X / b) + X % b) + (b * (Y / b) + Y % b) + c) * b ^ k + D := by ring
    _ = (X + Y + c) * b ^ k + D := by rw [hX, hY]

/-- **The class names no radix**: two steps at radix `b` are one step at radix `b²`, state for state (a count of settled digits
at radix `b²` is twice that count at radix `b`), so a chain that settles two places a line is the same law. -/
theorem step_sq (b m X c D k : ℕ) (hb : 0 < b) :
    step b m (step b m ⟨X, c, D, 2 * k⟩) =
      ⟨(step (b * b) m ⟨X, c, D, k⟩).operand, (step (b * b) m ⟨X, c, D, k⟩).carry,
        (step (b * b) m ⟨X, c, D, k⟩).settled, 2 * k + 1 + 1⟩ := by
  -- the operand's two low digits, and the head's two divisions as one
  have hlow : X % (b * b) = b * (X / b % b) + X % b := by
    rw [Nat.mod_mul, Nat.add_comm]
  have hT := Nat.div_add_mod (X % b * m + c) b
  have hsplit : X % (b * b) * m + c = b * (X / b % b * m + (X % b * m + c) / b) + (X % b * m + c) % b := by
    rw [hlow]
    calc (b * (X / b % b) + X % b) * m + c
        = b * (X / b % b * m) + (X % b * m + c) := by ring
      _ = b * (X / b % b * m) + (b * ((X % b * m + c) / b) + (X % b * m + c) % b) := by rw [hT]
      _ = b * (X / b % b * m + (X % b * m + c) / b) + (X % b * m + c) % b := by ring
  have hr : (X % b * m + c) % b < b := Nat.mod_lt _ hb
  have hdiv : (X % (b * b) * m + c) / (b * b) = (X / b % b * m + (X % b * m + c) / b) / b := by
    rw [hsplit, ← Nat.div_div_eq_div_mul, Nat.mul_add_div hb, Nat.div_eq_of_lt hr, Nat.add_zero]
  have hmod : (X % (b * b) * m + c) % (b * b)
      = b * ((X / b % b * m + (X % b * m + c) / b) % b) + (X % b * m + c) % b := by
    rw [hsplit, Nat.mod_mul, Nat.mul_add_mod, Nat.mod_eq_of_lt hr, Nat.mul_add_div hb, Nat.div_eq_of_lt hr,
      Nat.add_zero, Nat.add_comm]
  have hpow : (b * b) ^ k = b ^ (2 * k) := by rw [← pow_two, ← pow_mul]
  have h1 : X / b / b = X / (b * b) := Nat.div_div_eq_div_mul _ _ _
  have h3 : (X / b % b * m + (X % b * m + c) / b) % b * b ^ (2 * k + 1) + ((X % b * m + c) % b * b ^ (2 * k) + D)
      = (X % (b * b) * m + c) % (b * b) * (b * b) ^ k + D := by
    rw [hmod, hpow]; ring
  simp only [step]
  rw [h1, hdiv, h3]

/-- **A fold's unfolding is its scan**: the state `(s, rest)` names `foldl f s rest`, and a step keeps it. -/
theorem fold_scan {α β : Type*} (f : β → α → β) (s : β) (x : α) (rest : List α) :
    List.foldl f (f s x) rest = List.foldl f s (x :: rest) := rfl

/-- **A meeting that is the same at every place is one table.** `F` takes a stream of symbols to a stream of results. If it
commutes with every move of place (`hshift`) and its value at place `0` reads the stream through the window `w` by the table `g`
(`hlocal`), then at every place `i` it is `g` read through `w` moved to `i`. -/
theorem meeting_is_one_table {α β : Type*} (F : (ℤ → α) → (ℤ → β)) (w : List ℤ) (g : List α → β)
    (hshift : ∀ (x : ℤ → α) (d : ℤ), F (fun i => x (i + d)) = fun i => F x (i + d))
    (hlocal : ∀ x : ℤ → α, F x 0 = g (w.map x)) (x : ℤ → α) (i : ℤ) :
    F x i = g (w.map fun o => x (o + i)) := by
  have h := congrFun (hshift x i) 0
  simp only [zero_add] at h
  rw [← h, hlocal]

/-- **Held apart, a move and a table cost their sum; fused, their product.** With at least two relations of places and at least
two entries of the table, the factored count is no more than the fused one. -/
theorem factored_le_fused (places table : ℕ) (hp : 2 ≤ places) (ht : 2 ≤ table) :
    places + table ≤ places * table := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le ht
  nlinarith [Nat.zero_le (a * b)]

/-- **The turn of a product reads only the turns.** Factors that agree in their residues give products that agree in theirs, so
the last digit of a table's entry is the same table in every frame. -/
theorem turn_reads_turns (n a a' b b' : ℕ) (ha : a % n = a' % n) (hb : b % n = b' % n) :
    (a * b) % n = (a' * b') % n := by
  rw [Nat.mul_mod, ha, hb, ← Nat.mul_mod]

/-- **The winding reads the lift.** At a modulus of two or more there are factors that agree in every residue and whose products
wind differently, so the winding is no function of the turns: it is read against a lift, which the frame supplies. -/
theorem winding_reads_lift (n : ℕ) (hn : 2 ≤ n) :
    ∃ a a' b : ℕ, a % n = a' % n ∧ (a * b) / n ≠ (a' * b) / n := by
  have hpos : 0 < n := by omega
  refine ⟨0, n, 1, by simp, ?_⟩
  simp [Nat.div_self hpos]

/-- **A slip that keeps the turn is a whole number of windings.** Two readings with one residue differ by a multiple of the
modulus: with the last digit kept, a reading taken on the neighbouring sheet is off by one in its leading digit. -/
theorem kept_turn_slip (n t t' : ℕ) (h : t % n = t' % n) :
    ∃ k : ℤ, (t' : ℤ) = t + n * k := by
  have h1 : (n : ℤ) * ((t / n : ℕ) : ℤ) + ((t % n : ℕ) : ℤ) = t := by exact_mod_cast Nat.div_add_mod t n
  have h2 : (n : ℤ) * ((t' / n : ℕ) : ℤ) + ((t' % n : ℕ) : ℤ) = t' := by exact_mod_cast Nat.div_add_mod t' n
  have h' : ((t % n : ℕ) : ℤ) = ((t' % n : ℕ) : ℤ) := by exact_mod_cast h
  exact ⟨((t' / n : ℕ) : ℤ) - ((t / n : ℕ) : ℤ), by linear_combination h1 - h2 - h'⟩

/-- **A chain she writes is answered line by line.** For any quantity `q` a step `T` keeps and any lines `s 0, …, s n`, the
quantity's whole change is the sum over the lines of each line's own difference from the step of the line above it: no line's
difference is counted at another line. -/
theorem answered_chain_splits {σ : Type*} (q : σ → ℤ) (T : σ → σ) (hT : ∀ s, q (T s) = q s) (s : ℕ → σ) (n : ℕ) :
    q (s n) - q (s 0) = ∑ k ∈ Finset.range n, (q (s (k + 1)) - q (T (s k))) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ← ih, hT]; ring

/-- A chain whose every line is the step of the line above it names the question's value at its last line. -/
theorem answered_chain_whole {σ : Type*} (q : σ → ℤ) (T : σ → σ) (hT : ∀ s, q (T s) = q s) (s : ℕ → σ) (n : ℕ)
    (h : ∀ k < n, s (k + 1) = T (s k)) : q (s n) = q (s 0) := by
  have hsum := answered_chain_splits q T hT s n
  have h0 : ∑ k ∈ Finset.range n, (q (s (k + 1)) - q (T (s k))) = 0 :=
    Finset.sum_eq_zero (fun k hk => by rw [h k (Finset.mem_range.mp hk)]; ring)
  linarith

/-- The product chain's instance: the class her last state names less the question's is the sum of her states' own differences
from the head's step of the state above. -/
theorem answered_product_chain_splits (b m : ℕ) (s : ℕ → State) (n : ℕ) :
    (cls b m (s n) : ℤ) - cls b m (s 0)
      = ∑ k ∈ Finset.range n, ((cls b m (s (k + 1)) : ℤ) - cls b m (step b m (s k))) :=
  answered_chain_splits (fun s => (cls b m s : ℤ)) (step b m) (fun s => by simp only [cls_step]) s n

/-- **Held against the chain the question fixes, one differing line is counted at every line below it.** Her chain `s` leaves
the step at one line `j` and follows it at every other; the reference `r` follows it at every line from the same question. At
every line below `j` her line and the reference's differ by the one difference line `j` made. -/
theorem reference_counts_a_slip_at_every_line {σ : Type*} (q : σ → ℤ) (T : σ → σ) (hT : ∀ s, q (T s) = q s) (s r : ℕ → σ)
    (j : ℕ) (hr : ∀ k, r (k + 1) = T (r k)) (h0 : s 0 = r 0) (hs : ∀ k, k ≠ j → s (k + 1) = T (s k)) (k : ℕ) (hk : j < k) :
    q (s k) - q (r k) = q (s (j + 1)) - q (T (s j)) := by
  have hrq : ∀ i, q (r i) = q (r 0) := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [hr, hT, ih]
  have hlow : ∀ i, i ≤ j → q (s i) = q (s 0) := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih => intro hi; rw [hs i (by omega), hT]; exact ih (by omega)
  have hhigh : ∀ d, q (s (j + 1 + d)) = q (s (j + 1)) := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih => rw [show j + 1 + (d + 1) = (j + 1 + d) + 1 by ring, hs (j + 1 + d) (by omega), hT, ih]
  obtain ⟨d, rfl⟩ : ∃ d, k = j + 1 + d := ⟨k - (j + 1), by omega⟩
  rw [hhigh d, hrq, hT, hlow j le_rfl, h0]

end Holonics.Unfolding
