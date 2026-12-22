namespace FinMatroid

/-!
  Matroid non-premature pruning and exact turn-character support theorems
  for Athena's `Steps` linear-equation organ (`src/ring/ring.c`).

  Pure Core Lean 4: zero imports, zero `sorry`, zero custom axioms.

  1. `circuit_rk_del`, `circuit_redundancy`, `circuit_span`, `circuit_closure`:
     Any element `e` belonging to a matroid circuit `C ⊆ S` (a corroborated /
     `leaned` observation) cannot reduce the rank or shrink the closure when
     deleted; hence `mend()` need never test removing a corroborated line.
  2. `unmendable_of_empty_inter`, `monotone_unmendable`,
     `turn_unmendable_of_empty_inter`, `universal_turn_closure`:
     If the collision supports `(S_q)` of a try (or of `READ_PLACED` on the
     collisions untouched by turn character `c`) have empty common intersection,
     then no single-line deletion `e` can eliminate all collisions, permanently
     for all extensions of the passage list and (when `unseen_dead` holds) for
     every turn character outside `⋃_q chars_q`, certifying `Retired { m, NONE }`.
-/

/-! ### Finite sets as Boolean predicates -/

def b2n : Bool → Nat
  | true => 1
  | false => 0

/-- Cardinality of a subset of `Fin n`. -/
def card : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, S => b2n (S 0) + card n (fun i => S i.succ)

def emp {n : Nat} : Fin n → Bool := fun _ => false

/-- `S \ {e}` -/
def del {n : Nat} (S : Fin n → Bool) (e : Fin n) : Fin n → Bool :=
  fun i => if i = e then false else S i

/-- `S ∪ {x}` -/
def ins {n : Nat} (S : Fin n → Bool) (x : Fin n) : Fin n → Bool :=
  fun i => if i = x then true else S i

def cup {n : Nat} (S T : Fin n → Bool) : Fin n → Bool := fun i => S i || T i
def cap {n : Nat} (S T : Fin n → Bool) : Fin n → Bool := fun i => S i && T i

def Sub {n : Nat} (S T : Fin n → Bool) : Prop := ∀ i, S i = true → T i = true

/-! ### Membership lemmas -/

theorem del_self {n : Nat} (S : Fin n → Bool) (e : Fin n) :
    del S e e = false := by
  simp [del]

theorem del_ne {n : Nat} (S : Fin n → Bool) {e i : Fin n} (h : i ≠ e) :
    del S e i = S i := by
  simp [del, h]

theorem mem_del {n : Nat} {S : Fin n → Bool} {e i : Fin n}
    (h : del S e i = true) : i ≠ e ∧ S i = true := by
  by_cases hie : i = e
  · rw [hie, del_self] at h
    exact absurd h (by decide)
  · exact ⟨hie, (del_ne S hie).symm.trans h⟩

theorem del_intro {n : Nat} {S : Fin n → Bool} {e i : Fin n}
    (hne : i ≠ e) (h : S i = true) : del S e i = true :=
  (del_ne S hne).trans h

theorem del_sub {n : Nat} (S : Fin n → Bool) (e : Fin n) : Sub (del S e) S :=
  fun _ hi => (mem_del hi).2

theorem ins_of_eq {n : Nat} (S : Fin n → Bool) {x i : Fin n} (h : i = x) :
    ins S x i = true := by
  simp [ins, h]

theorem ins_ne {n : Nat} (S : Fin n → Bool) {x i : Fin n} (h : i ≠ x) :
    ins S x i = S i := by
  simp [ins, h]

theorem sub_ins {n : Nat} (S : Fin n → Bool) (x : Fin n) : Sub S (ins S x) := by
  intro i hi
  by_cases hx : i = x
  · exact ins_of_eq S hx
  · exact (ins_ne S hx).trans hi

theorem cup_left {n : Nat} {S T : Fin n → Bool} {i : Fin n}
    (h : S i = true) : cup S T i = true := by
  simp [cup, h]

theorem cup_right {n : Nat} {S T : Fin n → Bool} {i : Fin n}
    (h : T i = true) : cup S T i = true := by
  simp [cup, h]

theorem cap_intro {n : Nat} {S T : Fin n → Bool} {i : Fin n}
    (h₁ : S i = true) (h₂ : T i = true) : cap S T i = true := by
  simp [cap, h₁, h₂]

/-! ### Deleting a member lowers cardinality by exactly one -/

theorem card_del : ∀ (n : Nat) (S : Fin n → Bool) (e : Fin n),
    S e = true → card n (del S e) + 1 = card n S := by
  intro n
  induction n with
  | zero =>
    intro S e _
    exact e.elim0
  | succ n ih =>
    intro S e h
    cases e using Fin.cases with
    | zero =>
      have hL : card (n + 1) (del S 0)
          = b2n (del S 0 0) + card n (fun i : Fin n => del S 0 i.succ) := rfl
      have hR : card (n + 1) S
          = b2n (S 0) + card n (fun i : Fin n => S i.succ) := rfl
      have hfun : (fun i : Fin n => del S 0 i.succ)
          = (fun i : Fin n => S i.succ) := by
        funext i
        exact del_ne S (Fin.succ_ne_zero i)
      have htail : card n (fun i : Fin n => del S 0 i.succ)
          = card n (fun i : Fin n => S i.succ) := congrArg (card n) hfun
      have h0 : b2n (del S 0 0) = 0 := by simp [del_self, b2n]
      have h1 : b2n (S 0) = 1 := by simp [h, b2n]
      omega
    | succ j =>
      have hL : card (n + 1) (del S j.succ)
          = b2n (del S j.succ 0)
            + card n (fun i : Fin n => del S j.succ i.succ) := rfl
      have hR : card (n + 1) S
          = b2n (S 0) + card n (fun i : Fin n => S i.succ) := rfl
      have hfun : (fun i : Fin n => del S j.succ i.succ)
          = del (fun k : Fin n => S k.succ) j := by
        funext i
        by_cases hij : i = j
        · subst hij
          exact (del_self S _).trans (del_self _ _).symm
        · have hne : i.succ ≠ j.succ := fun h' => hij (Fin.succ_inj.mp h')
          exact (del_ne S hne).trans
            (del_ne (fun k : Fin n => S k.succ) hij).symm
      have htail : card n (fun i : Fin n => del S j.succ i.succ)
          = card n (del (fun k : Fin n => S k.succ) j) :=
        congrArg (card n) hfun
      have hhead : del S j.succ 0 = S 0 :=
        del_ne S (Fin.succ_ne_zero j).symm
      have h0 : b2n (del S j.succ 0) = b2n (S 0) := congrArg b2n hhead
      have ih' : card n (del (fun k : Fin n => S k.succ) j) + 1
          = card n (fun k : Fin n => S k.succ) :=
        ih (fun k : Fin n => S k.succ) j h
      omega

/-! ### Matroid rank functions, closure, circuits -/

structure RankMatroid (n : Nat) where
  rk : (Fin n → Bool) → Nat
  rk_empty : rk emp = 0
  mono : ∀ S T, Sub S T → rk S ≤ rk T
  unit_step : ∀ S x, rk (ins S x) ≤ rk S + 1
  submod : ∀ S T, rk (cup S T) + rk (cap S T) ≤ rk S + rk T

/-- `x ∈ closure S` iff adding `x` does not increase the rank. -/
def closure {n : Nat} (M : RankMatroid n) (S : Fin n → Bool) : Fin n → Bool :=
  fun x => decide (M.rk (ins S x) = M.rk S)

/-- A circuit is a minimal dependent set: it is dependent, and every
proper subset is independent. -/
def isCircuit {n : Nat} (M : RankMatroid n) (C : Fin n → Bool) : Prop :=
  M.rk C < card n C ∧
  ∀ T, Sub T C → (∃ i, C i = true ∧ T i = false) → M.rk T = card n T

/-! ### Circuit redundancy and closure invariance -/

/-- Lemma 1: `rk (C \ {e}) = rk C` for `e` in a circuit `C`. -/
theorem circuit_rk_del {n : Nat} (M : RankMatroid n)
    {C : Fin n → Bool} {e : Fin n}
    (hC : isCircuit M C) (he : C e = true) :
    M.rk (del C e) = M.rk C := by
  obtain ⟨hdep, hmin⟩ := hC
  have hind : M.rk (del C e) = card n (del C e) :=
    hmin (del C e) (del_sub C e) ⟨e, he, del_self C e⟩
  have hcard : card n (del C e) + 1 = card n C := card_del n C e he
  have hmono : M.rk (del C e) ≤ M.rk C := M.mono _ _ (del_sub C e)
  omega

/-- Circuit Redundancy: `rk (S \ {e}) = rk S`. -/
theorem circuit_redundancy {n : Nat} (M : RankMatroid n)
    {S C : Fin n → Bool} {e : Fin n}
    (hC : isCircuit M C) (hCS : Sub C S) (he : C e = true) :
    M.rk (del S e) = M.rk S := by
  have h1 : Sub S (cup (del S e) C) := by
    intro i hi
    by_cases h : i = e
    · have hCi : C i = true := by
        rw [h]
        exact he
      exact cup_right hCi
    · exact cup_left (del_intro h hi)
  have h2 : Sub (del C e) (cap (del S e) C) := by
    intro i hi
    have hm := mem_del hi
    exact cap_intro (del_intro hm.1 (hCS i hm.2)) hm.2
  have hsub := M.submod (del S e) C
  have hcup : M.rk S ≤ M.rk (cup (del S e) C) := M.mono _ _ h1
  have hcap : M.rk (del C e) ≤ M.rk (cap (del S e) C) := M.mono _ _ h2
  have hle : M.rk (del S e) ≤ M.rk S := M.mono _ _ (del_sub S e)
  have hcirc : M.rk (del C e) = M.rk C := circuit_rk_del M hC he
  omega

/-- Span preservation: `rk ((S \ {e}) ∪ {x}) = rk (S ∪ {x})` for every `x`. -/
theorem circuit_span {n : Nat} (M : RankMatroid n)
    {S C : Fin n → Bool} {e : Fin n}
    (hC : isCircuit M C) (hCS : Sub C S) (he : C e = true) (x : Fin n) :
    M.rk (ins (del S e) x) = M.rk (ins S x) := by
  have hCS' : Sub C (ins S x) := fun i hi => sub_ins S x i (hCS i hi)
  have hred : M.rk (del (ins S x) e) = M.rk (ins S x) :=
    circuit_redundancy M hC hCS' he
  have h1 : Sub (del (ins S x) e) (ins (del S e) x) := by
    intro i hi
    have hm := mem_del hi
    by_cases hx : i = x
    · exact ins_of_eq (del S e) hx
    · have hS : S i = true := (ins_ne S hx).symm.trans hm.2
      exact (ins_ne (del S e) hx).trans (del_intro hm.1 hS)
  have h2 : Sub (ins (del S e) x) (ins S x) := by
    intro i hi
    by_cases hx : i = x
    · exact ins_of_eq S hx
    · have hd : del S e i = true := (ins_ne (del S e) hx).symm.trans hi
      exact (ins_ne S hx).trans (mem_del hd).2
  have hlo : M.rk (del (ins S x) e) ≤ M.rk (ins (del S e) x) := M.mono _ _ h1
  have hhi : M.rk (ins (del S e) x) ≤ M.rk (ins S x) := M.mono _ _ h2
  omega

/-- Circuit Compression: the closure is unchanged. -/
theorem circuit_closure {n : Nat} (M : RankMatroid n)
    {S C : Fin n → Bool} {e : Fin n}
    (hC : isCircuit M C) (hCS : Sub C S) (he : C e = true) :
    closure M (del S e) = closure M S := by
  funext x
  have h1 := circuit_span M hC hCS he x
  have h2 := circuit_redundancy M hC hCS he
  show decide (M.rk (ins (del S e) x) = M.rk (del S e))
      = decide (M.rk (ins S x) = M.rk S)
  rw [h1, h2]

/-! ### Exact Collision Support Intersection & Turn-Character Support Theorems -/

/-- A collision witness in a `n`-passage linear system consists of the passage support `supp`
    used to derive a collision `label(a) ≡ label(b)` and the set of label symbols `chars`
    occurring in `label(a)`, `label(b)`, or any passage in `supp`. -/
structure CollisionWitness (n : Nat) where
  supp : Fin n → Bool
  chars : Nat → Bool

/-- A single-line deletion `e` breaks witness `w` only if `e ∈ w.supp`. -/
def survivesDel {n : Nat} (w : CollisionWitness n) (e : Fin n) : Prop :=
  w.supp e = false

/-- A witness `w` is untouched by turn character `c` when `c ∉ w.chars`, so every equation
    in `w.supp` and both colliding labels are identical in `READ_TURNED + c` and `READ_PLACED`. -/
def untouchedBy {n : Nat} (w : CollisionWitness n) (c : Nat) : Prop :=
  w.chars c = false

/-- A family of witnesses is unmendable by any 1-line deletion if no single line hits every witness. -/
def Unmendable {n : Nat} (W : List (CollisionWitness n)) : Prop :=
  ∀ e : Fin n, ∃ w, w ∈ W ∧ survivesDel w e

/-- Common intersection of supports is empty iff every single-line deletion leaves a witness intact. -/
theorem unmendable_of_empty_inter {n : Nat} (W : List (CollisionWitness n))
    (hempty : ∀ e : Fin n, ¬ ∀ w, w ∈ W → w.supp e = true) :
    Unmendable W := by
  intro e
  have hnot := hempty e
  clear hempty
  induction W with
  | nil =>
    exact False.elim (hnot (fun _ hw => nomatch hw))
  | cons w ws ih =>
    cases hwe : w.supp e with
    | false =>
      exact ⟨w, List.Mem.head ws, hwe⟩
    | true =>
      have hws : ¬ ∀ u, u ∈ ws → u.supp e = true := by
        intro hall
        apply hnot
        intro u hu
        cases hu with
        | head => exact hwe
        | tail _ hmem => exact hall u hmem
      obtain ⟨u, hmem, hsurv⟩ := ih hws
      exact ⟨u, List.Mem.tail w hmem, hsurv⟩

/-- Monotonicity: adding further witnesses (or passages) preserves unmendability. -/
theorem monotone_unmendable {n : Nat} {W₁ W₂ : List (CollisionWitness n)}
    (hsub : ∀ w, w ∈ W₁ → w ∈ W₂) (hunm : Unmendable W₁) :
    Unmendable W₂ := by
  intro e
  obtain ⟨w, hw, hsurv⟩ := hunm e
  exact ⟨w, hsub w hw, hsurv⟩

/-- Extending the passage list from `n` to `n + m` preserves unmendability: any deletion in
    the new tail `≥ n` misses every earlier support `supp`, while deletions `< n` leave a witness intact. -/
def liftWitness {n m : Nat} (w : CollisionWitness n) : CollisionWitness (n + m) where
  supp := fun i =>
    if h : i.val < n then w.supp ⟨i.val, h⟩ else false
  chars := w.chars

theorem monotone_extend_passages {n m : Nat} (W : List (CollisionWitness n))
    (hunm : Unmendable W) (hne : ∃ w, w ∈ W) :
    Unmendable (W.map (liftWitness (m := m))) := by
  intro e
  by_cases hlt : e.val < n
  · obtain ⟨w, hw, hsurv⟩ := hunm ⟨e.val, hlt⟩
    refine ⟨liftWitness (m := m) w, List.mem_map_of_mem hw, ?_⟩
    show (if h : e.val < n then w.supp ⟨e.val, h⟩ else false) = false
    rw [dif_pos hlt]
    exact hsurv
  · obtain ⟨w, hw⟩ := hne
    refine ⟨liftWitness (m := m) w, List.mem_map_of_mem hw, ?_⟩
    show (if h : e.val < n then w.supp ⟨e.val, h⟩ else false) = false
    rw [dif_neg hlt]

/-- Exact Turn-Character Support Theorem (`turned_prune`): if the subset of `READ_PLACED`
    collision witnesses untouched by turn character `c` has empty support intersection,
    then for every 1-line deletion `e`, some witness survives untouched in `(READ_TURNED + c) \ {e}`. -/
theorem turn_unmendable_of_empty_inter {n : Nat} (W : List (CollisionWitness n)) (c : Nat)
    (hempty : ∀ e : Fin n, ¬ ∀ w, w ∈ W → untouchedBy w c → w.supp e = true) :
    ∀ e : Fin n, ∃ w, w ∈ W ∧ untouchedBy w c ∧ survivesDel w e := by
  intro e
  have hnot := hempty e
  clear hempty
  induction W with
  | nil =>
    exact False.elim (hnot (fun _ hw => nomatch hw))
  | cons w ws ih =>
    cases hwc : w.chars c with
    | true =>
      have hws : ¬ ∀ u, u ∈ ws → untouchedBy u c → u.supp e = true := by
        intro hall
        apply hnot
        intro u hu huc
        cases hu with
        | head =>
          unfold untouchedBy at huc
          rw [hwc] at huc
          exact absurd huc (by decide)
        | tail _ hmem => exact hall u hmem huc
      obtain ⟨u, hmem, huc, hsurv⟩ := ih hws
      exact ⟨u, List.Mem.tail w hmem, huc, hsurv⟩
    | false =>
      cases hwe : w.supp e with
      | false =>
        exact ⟨w, List.Mem.head ws, hwc, hwe⟩
      | true =>
        have hws : ¬ ∀ u, u ∈ ws → untouchedBy u c → u.supp e = true := by
          intro hall
          apply hnot
          intro u hu huc
          cases hu with
          | head => exact hwe
          | tail _ hmem => exact hall u hmem huc
        obtain ⟨u, hmem, huc, hsurv⟩ := ih hws
        exact ⟨u, List.Mem.tail w hmem, huc, hsurv⟩

/-- Universal Turn-Closure Theorem (`Retired { m, NONE }`): if `W` is unmendable and
    turn character `c` never occurs in any witness of `W` (including any future symbol
    introduced by `steps_widen`), then `(READ_TURNED + c) \ {e}` always retains a witness. -/
theorem universal_turn_closure {n : Nat} (W : List (CollisionWitness n)) (c : Nat)
    (hunm : Unmendable W) (hunseen : ∀ w, w ∈ W → untouchedBy w c) :
    ∀ e : Fin n, ∃ w, w ∈ W ∧ untouchedBy w c ∧ survivesDel w e := by
  intro e
  obtain ⟨w, hw, hsurv⟩ := hunm e
  exact ⟨w, hw, hunseen w hw, hsurv⟩

/-- Two-Half Disjoint Witness Theorem (`half_collides`): if two disjoint subsets `A` and `B`
    of passages each independently witness a collision (`wA.supp ⊆ A`, `wB.supp ⊆ B`), then
    no single-line deletion `e` can break both witnesses — certifying unmendability without
    constructing the dense `made[]` linear-combination matrix. -/
theorem unmendable_of_disjoint_pair {n : Nat} (A B : Fin n → Bool)
    (hdisj : ∀ e : Fin n, ¬ (A e = true ∧ B e = true))
    (wA wB : CollisionWitness n)
    (hA : Sub wA.supp A) (hB : Sub wB.supp B) :
    Unmendable [wA, wB] := by
  intro e
  cases hwe : wA.supp e with
  | false => exact ⟨wA, List.Mem.head [wB], hwe⟩
  | true =>
    cases hwb : wB.supp e with
    | false => exact ⟨wB, List.Mem.tail wA (List.Mem.head []), hwb⟩
    | true => exact False.elim (hdisj e ⟨hA e hwe, hB e hwb⟩)

end FinMatroid

#print axioms FinMatroid.circuit_rk_del
#print axioms FinMatroid.circuit_redundancy
#print axioms FinMatroid.circuit_span
#print axioms FinMatroid.circuit_closure
#print axioms FinMatroid.unmendable_of_empty_inter
#print axioms FinMatroid.monotone_unmendable
#print axioms FinMatroid.monotone_extend_passages
#print axioms FinMatroid.turn_unmendable_of_empty_inter
#print axioms FinMatroid.universal_turn_closure
#print axioms FinMatroid.unmendable_of_disjoint_pair
