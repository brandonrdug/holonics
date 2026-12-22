/-
  Exact integer laws for discrete waves over `List Nat`.
  Core Lean only: no Mathlib, Int, floats, sorry, or custom axioms.


  Hypotheses made explicit, because the laws are false without them:
  * Zero preservation in (1) needs `phase < total` (automatic for phase 0, total > 0).
  * Zero preservation in (3) needs a live receiver, `0 < q`: sending a quantum
    to a zero entry would turn that entry into 1.
-/

namespace DiscreteWave

def sum : List Nat → Nat
  | [] => 0
  | w :: ws => w + sum ws

def sumSq : List Nat → Nat
  | [] => 0
  | w :: ws => w * w + sumSq ws

/-! ## 1. Exact carried proportional division -/

/-- `quotaList budget total phase weights`: each share is the quotient of
    `phase + budget * w` by `total`; the remainder is carried forward. -/
def quotaList (budget total : Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | phase, w :: ws =>
      ((phase + budget * w) / total) ::
        quotaList budget total ((phase + budget * w) % total) ws

/-- The carry left over after the whole list is processed. -/
def quotaCarry (budget total : Nat) : Nat → List Nat → Nat
  | phase, [] => phase
  | phase, w :: ws => quotaCarry budget total ((phase + budget * w) % total) ws

/-- Conservation invariant, valid for every phase and every total. -/
theorem quota_invariant (W T : Nat) : ∀ (ws : List Nat) (c : Nat),
    T * sum (quotaList W T c ws) + quotaCarry W T c ws = c + W * sum ws := by
  intro ws
  induction ws with
  | nil => intro c; simp [quotaList, quotaCarry, sum]
  | cons w ws ih =>
    intro c
    have h := ih ((c + W * w) % T)
    have d := Nat.div_add_mod (c + W * w) T
    simp only [quotaList, quotaCarry, sum, Nat.mul_add]
    omega

theorem quotaCarry_lt (W T : Nat) (hT : 0 < T) : ∀ (ws : List Nat) (c : Nat),
    c < T → quotaCarry W T c ws < T := by
  intro ws
  induction ws with
  | nil => intro c hc; simp only [quotaCarry]; exact hc
  | cons w ws ih =>
    intro c _
    simp only [quotaCarry]
    exact ih _ (Nat.mod_lt _ hT)

/-- The final carry remainder is exactly `0`. -/
theorem quota_carry_zero (W T : Nat) (ws : List Nat)
    (hT : T = sum ws) (hpos : 0 < T) : quotaCarry W T 0 ws = 0 := by
  have h := quota_invariant W T ws 0
  have hlt := quotaCarry_lt W T hpos ws 0 hpos
  rw [← hT] at h
  have h' : T * sum (quotaList W T 0 ws) + quotaCarry W T 0 ws = W * T := by omega
  have h1 : (T * sum (quotaList W T 0 ws) + quotaCarry W T 0 ws) % T
      = quotaCarry W T 0 ws % T := by rw [Nat.mul_add_mod]
  rw [h', Nat.mul_mod_left, Nat.mod_eq_of_lt hlt] at h1
  exact h1.symm

/-- Exact wave conservation: the shares sum to the budget. -/
theorem quota_conservation (W T : Nat) (ws : List Nat)
    (hT : T = sum ws) (hpos : 0 < T) : sum (quotaList W T 0 ws) = W := by
  have h := quota_invariant W T ws 0
  have hC := quota_carry_zero W T ws hT hpos
  rw [hC, ← hT, Nat.mul_comm W T] at h
  have h' : T * sum (quotaList W T 0 ws) = T * W := by omega
  exact Nat.eq_of_mul_eq_mul_left hpos h'

/-- A zero weight emits a zero share and leaves the carry untouched. -/
theorem quotaList_zero_cons (W T c : Nat) (ws : List Nat) (hc : c < T) :
    quotaList W T c (0 :: ws) = 0 :: quotaList W T c ws := by
  simp [quotaList, Nat.div_eq_of_lt hc, Nat.mod_eq_of_lt hc]

/-- Strict zero preservation at every position. -/
theorem quota_zero_share (W T : Nat) : ∀ (ws : List Nat) (c i : Nat),
    c < T → ws[i]? = some 0 → (quotaList W T c ws)[i]? = some 0 := by
  intro ws
  induction ws with
  | nil => intro c i _ h; simp at h
  | cons w ws ih =>
    intro c i hc h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      rw [quotaList_zero_cons W T c ws hc, List.getElem?_cons_zero]
    | succ i =>
      have hT : 0 < T := by omega
      simp only [List.getElem?_cons_succ] at h
      simp only [quotaList, List.getElem?_cons_succ]
      exact ih _ i (Nat.mod_lt _ hT) h

/-! ## 2. Multiplicative odds -/

def mulOdds (ws r1 r2 : List Nat) : List Nat :=
  List.zipWith (fun (w : Nat) (p : Nat × Nat) => w * p.1 * p.2) ws (List.zip r1 r2)

theorem mulOdds_cons (w a b : Nat) (ws r1 r2 : List Nat) :
    mulOdds (w :: ws) (a :: r1) (b :: r2) = (w * a * b) :: mulOdds ws r1 r2 := rfl

/-- The order in which evidence is applied does not matter. -/
theorem mulOdds_comm : ∀ (ws r1 r2 : List Nat),
    mulOdds ws r1 r2 = mulOdds ws r2 r1 := by
  intro ws
  induction ws with
  | nil => intro r1 r2; simp [mulOdds]
  | cons w ws ih =>
    intro r1 r2
    cases r1 with
    | nil => simp [mulOdds]
    | cons a r1 =>
      cases r2 with
      | nil => simp [mulOdds]
      | cons b r2 =>
        rw [mulOdds_cons, mulOdds_cons, ih r1 r2, Nat.mul_right_comm w a b]

/-- Pointwise value of the product wave. -/
theorem mulOdds_get : ∀ (ws r1 r2 : List Nat) (i w a b : Nat),
    ws[i]? = some w → r1[i]? = some a → r2[i]? = some b →
    (mulOdds ws r1 r2)[i]? = some (w * a * b) := by
  intro ws
  induction ws with
  | nil => intro r1 r2 i w a b hw _ _; simp at hw
  | cons v ws ih =>
    intro r1 r2 i w a b hw h1 h2
    cases r1 with
    | nil => simp at h1
    | cons x r1 =>
      cases r2 with
      | nil => simp at h2
      | cons y r2 =>
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hw h1 h2
          rw [mulOdds_cons, List.getElem?_cons_zero, hw, h1, h2]
        | succ i =>
          simp only [List.getElem?_cons_succ] at hw h1 h2
          rw [mulOdds_cons, List.getElem?_cons_succ]
          exact ih r1 r2 i w a b hw h1 h2

/-- A zero in the first ratio list vetoes the entry. -/
theorem mulOdds_veto_left (ws r1 r2 : List Nat) (i w b : Nat)
    (hw : ws[i]? = some w) (h1 : r1[i]? = some 0) (h2 : r2[i]? = some b) :
    (mulOdds ws r1 r2)[i]? = some 0 := by
  rw [mulOdds_get ws r1 r2 i w 0 b hw h1 h2, Nat.mul_zero, Nat.zero_mul]

/-- A zero in the second ratio list vetoes the entry. -/
theorem mulOdds_veto_right (ws r1 r2 : List Nat) (i w a : Nat)
    (hw : ws[i]? = some w) (h1 : r1[i]? = some a) (h2 : r2[i]? = some 0) :
    (mulOdds ws r1 r2)[i]? = some 0 := by
  rw [mulOdds_get ws r1 r2 i w a 0 hw h1 h2, Nat.mul_zero]

/-- A weight that is already zero stays zero. -/
theorem mulOdds_zero_weight (ws r1 r2 : List Nat) (i a b : Nat)
    (hw : ws[i]? = some 0) (h1 : r1[i]? = some a) (h2 : r2[i]? = some b) :
    (mulOdds ws r1 r2)[i]? = some 0 := by
  rw [mulOdds_get ws r1 r2 i 0 a b hw h1 h2, Nat.zero_mul, Nat.zero_mul]

/-! ## 3. Anti-collapse `Lambda` collision reduction -/

/-- Move one quantum from position `i` (value `p`) to position `j` (value `q`). -/
def transfer (ws : List Nat) (i j p q : Nat) : List Nat :=
  (ws.set i (p - 1)).set j (q + 1)

theorem sq_succ (n : Nat) : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
  omega

theorem le_sq (n : Nat) : n ≤ n * n := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ m => rw [sq_succ m]; omega

theorem sum_le_sumSq (ws : List Nat) : sum ws ≤ sumSq ws := by
  induction ws with
  | nil => simp [sum, sumSq]
  | cons w ws ih =>
    have h := le_sq w
    simp only [sum, sumSq]
    omega

theorem sum_set : ∀ (ws : List Nat) (i p v : Nat),
    ws[i]? = some p → sum (ws.set i v) + p = sum ws + v := by
  intro ws
  induction ws with
  | nil => intro i p v h; simp at h
  | cons w ws ih =>
    intro i p v h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      simp only [List.set_cons_zero, sum]
      omega
    | succ i =>
      simp only [List.getElem?_cons_succ] at h
      have h' := ih i p v h
      simp only [List.set_cons_succ, sum]
      omega

theorem sumSq_set : ∀ (ws : List Nat) (i p v : Nat),
    ws[i]? = some p → sumSq (ws.set i v) + p * p = sumSq ws + v * v := by
  intro ws
  induction ws with
  | nil => intro i p v h; simp at h
  | cons w ws ih =>
    intro i p v h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [List.set_cons_zero, sumSq]
      omega
    | succ i =>
      simp only [List.getElem?_cons_succ] at h
      have h' := ih i p v h
      simp only [List.set_cons_succ, sumSq]
      omega

/-- Different values live at different positions. -/
theorem index_ne {ws : List Nat} {i j a b : Nat}
    (hi : ws[i]? = some a) (hj : ws[j]? = some b) (hab : a ≠ b) : i ≠ j := by
  intro e
  rw [e] at hi
  exact hab (Option.some.inj (hi.symm.trans hj))

/-- The receiver is unaffected by the donor's update. -/
theorem receiver_get {ws : List Nat} {i j p q : Nat}
    (hi : ws[i]? = some p) (hj : ws[j]? = some q) (hpq : q + 1 < p) :
    (ws.set i (p - 1))[j]? = some q := by
  have hij : i ≠ j := index_ne hi hj (by omega)
  rw [List.getElem?_set_ne hij]
  exact hj

/-- The transfer preserves the total. -/
theorem transfer_sum (ws : List Nat) (i j p q : Nat)
    (hi : ws[i]? = some p) (hj : ws[j]? = some q) (hpq : q + 1 < p) :
    sum (transfer ws i j p q) = sum ws := by
  have h1 := sum_set ws i p (p - 1) hi
  have h2 : sum (transfer ws i j p q) + q = sum (ws.set i (p - 1)) + (q + 1) :=
    sum_set (ws.set i (p - 1)) j q (q + 1) (receiver_get hi hj hpq)
  omega

/-- With a live receiver, every zero entry stays zero. -/
theorem transfer_zero (ws : List Nat) (i j p q k : Nat)
    (hi : ws[i]? = some p) (hj : ws[j]? = some q) (hpq : q + 1 < p)
    (hq : 0 < q) (hk : ws[k]? = some 0) :
    (transfer ws i j p q)[k]? = some 0 := by
  have hik : i ≠ k := index_ne hi hk (by omega)
  have hjk : j ≠ k := index_ne hj hk (by omega)
  unfold transfer
  rw [List.getElem?_set_ne hjk, List.getElem?_set_ne hik]
  exact hk

/-- Exact collision drop: `sumSq` falls by precisely `2 * (p - q - 1)`. -/
theorem transfer_sumSq (ws : List Nat) (i j p q : Nat)
    (hi : ws[i]? = some p) (hj : ws[j]? = some q) (hpq : q + 1 < p) :
    sumSq (transfer ws i j p q) + 2 * (p - q - 1) = sumSq ws := by
  have h1 := sumSq_set ws i p (p - 1) hi
  have h2 : sumSq (transfer ws i j p q) + q * q
      = sumSq (ws.set i (p - 1)) + (q + 1) * (q + 1) :=
    sumSq_set (ws.set i (p - 1)) j q (q + 1) (receiver_get hi hj hpq)
  rw [sq_succ q] at h2
  have hp : p - 1 + 1 = p := by omega
  have e1 := sq_succ (p - 1)
  rw [hp] at e1
  omega

/-- The drop is positive, so the collision sum strictly decreases. -/
theorem transfer_sumSq_lt (ws : List Nat) (i j p q : Nat)
    (hi : ws[i]? = some p) (hj : ws[j]? = some q) (hpq : q + 1 < p) :
    0 < 2 * (p - q - 1) ∧ sumSq (transfer ws i j p q) < sumSq ws := by
  have h := transfer_sumSq ws i j p q hi hj hpq
  constructor <;> omega

theorem mul_lt_of_gap {k a d b : Nat} (hk : 0 < k) (hd : 0 < d) (h : a + d = b) :
    k * a < k * b := by
  rw [← h, Nat.mul_add]
  exact Nat.lt_add_of_pos_right (Nat.mul_pos hk hd)

/-- Renyi-2 effective degree strictly rises. With both denominators positive,
    `W^2 / S < W'^2 / S'` is stated exactly as `W^2 * S' < W'^2 * S`. -/
theorem transfer_renyi2 (ws : List Nat) (i j p q : Nat)
    (hi : ws[i]? = some p) (hj : ws[j]? = some q) (hpq : q + 1 < p) :
    0 < sumSq ws ∧ 0 < sumSq (transfer ws i j p q) ∧
    (sum ws * sum ws) * sumSq (transfer ws i j p q)
      < (sum (transfer ws i j p q) * sum (transfer ws i j p q)) * sumSq ws := by
  have hs := transfer_sum ws i j p q hi hj hpq
  have hd := transfer_sumSq ws i j p q hi hj hpq
  have h0 := sum_set ws i p 0 hi
  have hW : 0 < sum ws := by omega
  have hl := sum_le_sumSq ws
  have hl' := sum_le_sumSq (transfer ws i j p q)
  refine ⟨by omega, by omega, ?_⟩
  rw [hs]
  exact mul_lt_of_gap (Nat.mul_pos hW hW) (by omega) hd

end DiscreteWave

/- Expected: at most Lean's standard `propext`, `Classical.choice`, `Quot.sound`. -/
