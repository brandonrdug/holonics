/-
  Stage 9.C Formal Invariants for the Unified 4-Mode Multi-Fiber Field:
  1. Private spend overlay isolation & read-only zero-credit invariance (`all-read == no-read`,
     Fiber A debits never leak into Fiber B or shared snapshot).
  2. Strict separation of direction, provenance, and external seal authority:
     - self-seals and peer echoes across mailboxes are unconditionally denied;
     - explicit VERDICT_REJECT and VERDICT_EXPIRED emit zero accepted hearing commits;
     - seals are idempotent after closure and guarded by `(origin_id, origin_gen, seq_id)`.
  3. Exact equivalence between immutable shared-root remainder stack `(root, cursor, spill)`
     and a full private stack copy of arbitrary depth (supporting 1,336+ saved words with zero root copy).
  4. Canonical logical-ID reduction & double-buffered mailbox order invariance under arbitrary
     physical lane permutation (including physical lane reversal).
  5. Lane-local opening clock duration exactness vs shared mutable `last_step` corruption.
  6. Dynamic coupling stability: refutation of per-edge `< 1` coupling (`3/4` three-node loop sends
     all-ones to `3/2`) and proof of `L_inf` contraction under a conserved outgoing budget with escape.

  Pure Lean 4 core (`Init`): zero Mathlib imports, zero sorry, zero custom axioms.
-/

set_option autoImplicit false

namespace Stage9CProofs

/-! ### Part 1: 4-Mode Fiber Boundary & Private Spend Overlay Isolation -/

inductive FiberMode where
  | observe
  | navigate
  | probe
  | propose
  deriving DecidableEq, Repr

inductive Provenance where
  | external
  | self
  | peer
  deriving DecidableEq, Repr

inductive Verdict where
  | none
  | accept
  | reject
  | expired
  deriving DecidableEq, Repr

inductive EpisodeState where
  | openEp
  | accepted
  | rejected
  | expired
  deriving DecidableEq, Repr

inductive SealStatus where
  | okAccepted
  | okRejected
  | okExpired
  | denyAuth
  | denyStale
  | noopDup
  deriving DecidableEq, Repr

/-- Immutable frozen snapshot count lookup. -/
abbrev SharedSnap := Nat → Nat

/-- Lane-private sparse spend overlay (edge index → debited delta). -/
abbrev SpendOverlay := Nat → Nat

/-- Effective count seen by a fiber with private overlay `ov` over immutable `snap`. -/
def effCount (snap : SharedSnap) (ov : SpendOverlay) (e : Nat) : Nat :=
  snap e - ov e

/-- Record one private spend on edge `e0` inside a single fiber's overlay. -/
def spendPrivate (ov : SpendOverlay) (e0 : Nat) : SpendOverlay :=
  fun e => if e = e0 then ov e + 1 else ov e

/-- **Theorem 1A (`private_spend_isolated_between_fibers`)**:
    Debiting edge `e0` in Fiber A's private overlay leaves both the frozen snapshot `snap`
    and Fiber B's effective count on the exact same edge `e0` identically unchanged. -/
theorem private_spend_isolated_between_fibers
    (snap : SharedSnap) (ovA ovB : SpendOverlay) (e0 e : Nat) :
    effCount snap ovB e = snap e - ovB e ∧
    (ovB e0 = 0 → effCount snap ovB e0 = snap e0) ∧
    (ovA e0 + 1 ≤ snap e0 → effCount snap (spendPrivate ovA e0) e0 + 1 = effCount snap ovA e0) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro h0
    unfold effCount
    rw [h0]
    exact Nat.sub_zero _
  · intro hle
    unfold effCount spendPrivate
    simp only [ite_true]
    omega

/-- Persistent shared commit delta produced directly by one frozen step of mode `m`. -/
def directCommitDelta (m : FiberMode) (sym : Nat) : Option Nat :=
  match m with
  | .observe  => some sym
  | .navigate => none
  | .probe    => none
  | .propose  => none

/-- **Theorem 1B (`read_and_propose_zero_direct_commit`)**:
    `navigate`, `probe`, and unsealed `propose` produce zero direct shared commits
    (`all-read == no-read`, and `mixed external+read == external-only` on committed deltas). -/
theorem read_and_propose_zero_direct_commit (sym : Nat) :
    directCommitDelta .navigate sym = none ∧
    directCommitDelta .probe sym = none ∧
    directCommitDelta .propose sym = none := by
  exact ⟨rfl, rfl, rfl⟩

/-- Filter only external commit deltas from a batch of `(mode, sym)` fibers. -/
def batchCommits (fibers : List (FiberMode × Nat)) : List Nat :=
  fibers.filterMap (fun p => directCommitDelta p.1 p.2)

/-- **Theorem 1C (`all_read_equals_no_read`)**:
    A batch containing only `navigate`, `probe`, and unsealed `propose` fibers
    commits zero symbols to the shared medium. -/
theorem all_read_equals_no_read (fibers : List (FiberMode × Nat))
    (h : ∀ p ∈ fibers, p.1 ≠ .observe) :
    batchCommits fibers = [] := by
  induction fibers with
  | nil => rfl
  | cons hd tl ih =>
    have hhd : hd.1 ≠ .observe := h hd (List.mem_cons_self ..)
    have htl : ∀ p ∈ tl, p.1 ≠ .observe := fun p hp => h p (List.mem_cons_of_mem _ hp)
    cases hm : hd.1 with
    | observe => exact False.elim (hhd hm)
    | navigate =>
      simp only [batchCommits, List.filterMap_cons, hm, directCommitDelta]
      exact ih htl
    | probe =>
      simp only [batchCommits, List.filterMap_cons, hm, directCommitDelta]
      exact ih htl
    | propose =>
      simp only [batchCommits, List.filterMap_cons, hm, directCommitDelta]
      exact ih htl

/-! ### Part 2: External Seal Authority, Anti-Self-Reward, Reject Safety & Idempotence -/

structure Episode where
  originId : Nat
  originGen : Nat
  episodeId : Nat
  seqId : Nat
  state : EpisodeState
  verdict : Verdict
  syms : List Nat
  deriving DecidableEq, Repr

/-- Exact pure specification of `field_seal` (`src/simplex/field.c`).
    Returns `(status, updatedEpisode, committedSymbols)`. -/
def sealEpisode
    (prov : Provenance) (authId : Nat)
    (reqOrigin reqGen reqEp reqSeq curFiberGen : Nat)
    (v : Verdict) (ep : Episode) : SealStatus × Episode × List Nat :=
  if v = .none then
    (.denyStale, ep, [])
  else if prov ≠ .external ∨ authId = ep.originId then
    (.denyAuth, ep, [])
  else if ep.episodeId ≠ reqEp ∨ ep.originId ≠ reqOrigin ∨ ep.originGen ≠ reqGen ∨ ep.seqId ≠ reqSeq then
    (.denyStale, ep, [])
  else if curFiberGen ≠ reqGen then
    let ep' := if ep.state = .openEp then { ep with state := .expired, verdict := .expired } else ep
    (.denyStale, ep', [])
  else if ep.state ≠ .openEp then
    (.noopDup, ep, [])
  else match v with
    | .accept => (.okAccepted, { ep with state := .accepted, verdict := .accept }, ep.syms)
    | .reject => (.okRejected, { ep with state := .rejected, verdict := .reject }, [])
    | .expired => (.okExpired, { ep with state := .expired, verdict := .expired }, [])
    | .none => (.denyStale, ep, [])

/-- **Theorem 2A (`external_seal_blocks_self_and_peer`)**:
    Neither `self`, nor `peer` (mailbox echo), nor an authority matching `ep.originId`
    can ever authorize a seal or emit committed symbols. -/
theorem external_seal_blocks_self_and_peer
    (prov : Provenance) (authId reqOrigin reqGen reqEp reqSeq curFiberGen : Nat)
    (v : Verdict) (ep : Episode) (hv : v ≠ .none)
    (hbad : prov ≠ .external ∨ authId = ep.originId) :
    let res := sealEpisode prov authId reqOrigin reqGen reqEp reqSeq curFiberGen v ep
    res.1 = .denyAuth ∧ res.2.1 = ep ∧ res.2.2 = [] := by
  simp [sealEpisode, hv, hbad]

/-- **Theorem 2B (`reject_verdict_zero_hearing_replay`)**:
    An explicit `Verdict.reject` (even from a valid external authority on a valid open episode)
    NEVER replays the recorded continuation as accepted hearing (`commits = []`). -/
theorem reject_verdict_zero_hearing_replay
    (prov : Provenance) (authId reqOrigin reqGen reqEp reqSeq curFiberGen : Nat)
    (ep : Episode) :
    (sealEpisode prov authId reqOrigin reqGen reqEp reqSeq curFiberGen .reject ep).2.2 = [] := by
  unfold sealEpisode
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · rfl

/-- **Theorem 2C (`seal_idempotent_after_close`)**:
    A duplicate seal on any already-closed episode (`ep.state ≠ .openEp`) with matching
    external authority and keys is a strict no-op emitting zero commits. -/
theorem seal_idempotent_after_close
    (authId : Nat) (v : Verdict) (ep : Episode)
    (hv : v ≠ .none) (hauth : authId ≠ ep.originId) (hclosed : ep.state ≠ .openEp) :
    let res := sealEpisode .external authId ep.originId ep.originGen ep.episodeId ep.seqId ep.originGen v ep
    res.1 = .noopDup ∧ res.2.1 = ep ∧ res.2.2 = [] := by
  simp [sealEpisode, hv, hauth, hclosed]

/-- **Theorem 2D (`stale_generation_denied`)**:
    After a fiber slot is recycled (`curFiberGen ≠ ep.originGen`), any delayed external seal
    against the old generation is denied and emits zero commits. -/
theorem stale_generation_denied
    (authId curFiberGen : Nat) (v : Verdict) (ep : Episode)
    (hv : v ≠ .none) (hauth : authId ≠ ep.originId) (hgen : curFiberGen ≠ ep.originGen) :
    let res := sealEpisode .external authId ep.originId ep.originGen ep.episodeId ep.seqId curFiberGen v ep
    res.1 = .denyStale ∧ res.2.2 = [] := by
  simp [sealEpisode, hv, hauth, hgen]

/-! ### Part 3: Immutable Shared-Root Remainder Stack Exact Equivalence (1,336+ Words) -/

/-- Shared-root stack: immutable `root` (bottom-to-top, matching `Simplex.places[0..root_len)`),
    private `cursor ≤ root.length`, and private `spill` (top-to-bottom). -/
structure SharedStack where
  root : List Nat
  cursor : Nat
  spill : List Nat
  deriving DecidableEq, Repr

/-- Materialize `(root, cursor, spill)` as a single top-to-bottom stack list. -/
def materialize (s : SharedStack) : List Nat :=
  s.spill ++ (s.root.take s.cursor).reverse

def stackPush (s : SharedStack) (w : Nat) : SharedStack :=
  { s with spill := w :: s.spill }

def stackPop (s : SharedStack) : Option (Nat × SharedStack) :=
  match s.spill with
  | w :: rest => some (w, { s with spill := rest })
  | [] =>
    match s.cursor with
    | 0 => none
    | c + 1 =>
      match s.root[c]? with
      | some w => some (w, { s with cursor := c })
      | none => none

private theorem take_succ_eq_append (xs : List Nat) (c : Nat) (w : Nat)
    (hget : xs[c]? = some w) :
    xs.take (c + 1) = xs.take c ++ [w] := by
  induction xs generalizing c with
  | nil => simp at hget
  | cons hd tl ih =>
    cases c with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      rfl
    | succ c' =>
      simp only [List.getElem?_cons_succ] at hget
      simp only [List.take_succ_cons, List.cons_append]
      exact congrArg (List.cons hd) (ih c' hget)

/-- **Theorem 3A (`shared_root_stack_push_equiv`)**:
    Pushing `w` onto `SharedStack` leaves `root` untouched and matches pushing onto a full copy. -/
theorem shared_root_stack_push_equiv (s : SharedStack) (w : Nat) :
    (stackPush s w).root = s.root ∧
    materialize (stackPush s w) = w :: materialize s := by
  exact ⟨rfl, rfl⟩

/-- **Theorem 3B (`shared_root_stack_pop_equiv`)**:
    Popping from `SharedStack` (when `cursor ≤ root.length`) leaves `root` untouched and matches
    popping the head of `materialize s` identically at arbitrary depth (including 1,336+ words). -/
theorem shared_root_stack_pop_equiv (s : SharedStack) (hcur : s.cursor ≤ s.root.length) :
    match stackPop s, materialize s with
    | none, [] => True
    | some (w, s'), w' :: rest => s'.root = s.root ∧ w = w' ∧ materialize s' = rest
    | _, _ => False := by
  cases hsp : s.spill with
  | cons hd tl =>
    simp [stackPop, materialize, hsp]
  | nil =>
    cases hc : s.cursor with
    | zero =>
      simp [stackPop, materialize, hsp, hc]
    | succ c =>
      have hlt : c < s.root.length := by omega
      have hget : s.root[c]? = some s.root[c] := List.getElem?_eq_getElem hlt
      have htake : s.root.take (c + 1) = s.root.take c ++ [s.root[c]] :=
        take_succ_eq_append s.root c s.root[c] hget
      have hrev : (s.root.take (c + 1)).reverse = s.root[c] :: (s.root.take c).reverse := by
        rw [htake, List.reverse_append, List.reverse_singleton, List.singleton_append]
      simp only [stackPop, materialize, hsp, hc, hget, List.nil_append, hrev]
      exact ⟨trivial, trivial, trivial⟩

/-! ### Part 4: Canonical Logical-ID Reduction & Mailbox Order Invariance -/

structure Keyed (α : Type) where
  key : Nat
  val : α
  deriving DecidableEq, Repr

def insertKeyed {α : Type} (x : Keyed α) : List (Keyed α) → List (Keyed α)
  | [] => [x]
  | y :: ys => if x.key ≤ y.key then x :: y :: ys else y :: insertKeyed x ys

def canonSort {α : Type} : List (Keyed α) → List (Keyed α)
  | [] => []
  | x :: xs => insertKeyed x (canonSort xs)

/-- Insertion of two distinct-key elements strictly commutes. -/
theorem insertKeyed_comm {α : Type} (a b : Keyed α) (xs : List (Keyed α)) (hne : a.key ≠ b.key) :
    insertKeyed a (insertKeyed b xs) = insertKeyed b (insertKeyed a xs) := by
  induction xs with
  | nil =>
    simp only [insertKeyed]
    by_cases h : a.key ≤ b.key
    · have hnb : ¬(b.key ≤ a.key) := by omega
      simp [h, hnb]
    · have hb : b.key ≤ a.key := by omega
      simp [h, hb]
  | cons y ys ih =>
    simp only [insertKeyed]
    by_cases ha : a.key ≤ y.key <;> by_cases hb : b.key ≤ y.key
    · by_cases hab : a.key ≤ b.key
      · have hba : ¬(b.key ≤ a.key) := by omega
        simp [insertKeyed, ha, hb, hab, hba]
      · have hba : b.key ≤ a.key := by omega
        simp [insertKeyed, ha, hb, hab, hba]
    · have hba : ¬(b.key ≤ a.key) := by omega
      simp [insertKeyed, ha, hb, hba]
    · have hab : ¬(a.key ≤ b.key) := by omega
      simp [insertKeyed, ha, hb, hab]
    · simp only [ha, hb, ite_false, insertKeyed]
      exact congrArg (List.cons y) ih

/-- Helper: inserting `a` into `canonSort (xs ++ [b])` vs `canonSort (a :: xs)`. -/
private theorem canonSort_append_singleton {α : Type} (xs : List (Keyed α)) (b : Keyed α)
    (hdisj : ∀ x ∈ xs, x.key ≠ b.key) :
    canonSort (xs ++ [b]) = insertKeyed b (canonSort xs) := by
  induction xs with
  | nil => rfl
  | cons x tl ih =>
    have hxb : x.key ≠ b.key := hdisj x (List.mem_cons_self ..)
    have htl : ∀ z ∈ tl, z.key ≠ b.key := fun z hz => hdisj z (List.mem_cons_of_mem _ hz)
    simp only [List.cons_append, canonSort, ih htl]
    exact insertKeyed_comm x b (canonSort tl) hxb

/-- Distinct canonical keys across a list. -/
def DistinctKeys {α : Type} : List (Keyed α) → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, x.key ≠ y.key) ∧ DistinctKeys xs

/-- **Theorem 4 (`canonSort_reverse_invariant`)**:
    Reversing physical lane order (`xs.reverse`) while preserving distinct logical IDs
    yields the EXACT SAME canonically sorted commit list and mailbox inbox order. -/
theorem canonSort_reverse_invariant {α : Type} (xs : List (Keyed α)) (hd : DistinctKeys xs) :
    canonSort xs.reverse = canonSort xs := by
  induction xs with
  | nil => rfl
  | cons x tl ih =>
    rcases hd with ⟨hnot, htl⟩
    rw [List.reverse_cons]
    have hdisj : ∀ z ∈ tl.reverse, z.key ≠ x.key := by
      intro z hz
      have hmem : z ∈ tl := List.mem_reverse.mp hz
      exact fun heq => hnot z hmem heq.symm
    rw [canonSort_append_singleton tl.reverse x hdisj, ih htl]
    rfl

/-! ### Part 5: Lane-Local Opening Clocks vs Shared Mutable `last_step` -/

/-- **Theorem 5 (`local_clock_beats_shared_cell`)**:
    When two fibers visit an edge whose prior time was `2` at simultaneous current time `9`,
    lane-local clocks give BOTH fibers elapsed interval `7`, whereas a shared mutable
    `last_step` cell updated sequentially gives `(7, 0)`. -/
theorem local_clock_beats_shared_cell :
    let tPrev := 2
    let tNow := 9
    let localA := tNow - tPrev
    let localB := tNow - tPrev
    let sharedA := tNow - tPrev
    let sharedLastAfterA := tNow
    let sharedB := tNow - sharedLastAfterA
    localA = 7 ∧ localB = 7 ∧ sharedA = 7 ∧ sharedB = 0 ∧ localB ≠ sharedB := by
  decide

/-! ### Part 6: Coupling Stability — Unnormalized Loop Blow-Up vs Conserved Outgoing Budget -/

/-- **Theorem 6A (`three_node_loop_blows_up`)**:
    Bounding each coupling separately by `< 1` (`3/4`) is insufficient for dynamic stability:
    on a 3-node loop where each node receives `3/4` from each of its two peers, the all-4s
    vector `(4, 4, 4)` maps to `(6, 6, 6)` (a `3/2` amplification per step). -/
theorem three_node_loop_blows_up :
    let x := 4
    let next := (3 * x + 3 * x) / 4
    next = 6 ∧ next > x := by
  decide

/-- Weighted integer step for one node under a conserved outgoing/incoming budget `D > 0`
    with explicit escape `esc` (`sumWeights + esc = D`). -/
def budgetStep (w1 w2 x1 x2 D : Nat) : Nat :=
  (w1 * x1 + w2 * x2) / D

/-- **Theorem 6B (`conserved_budget_contraction`)**:
    When nonnegative integer couplings `w1, w2` plus an explicit positive escape `esc ≥ 1`
    satisfy the conserved budget `w1 + w2 + esc = D`, any state bounded by `M` remains
    bounded by `M`, and strictly contracts below `M` whenever `M ≥ 1` and `esc * M ≥ D`
    (or stays `≤ ((D - esc) * M) / D < M` for every `M ≥ 1` since `(D - esc) * M < D * M`). -/
theorem conserved_budget_contraction
    (w1 w2 esc D x1 x2 M : Nat)
    (hD : 0 < D) (hesc : 1 ≤ esc) (hbudget : w1 + w2 + esc = D)
    (hx1 : x1 ≤ M) (hx2 : x2 ≤ M) :
    budgetStep w1 w2 x1 x2 D ≤ M ∧
    (0 < M → budgetStep w1 w2 x1 x2 D < M) := by
  unfold budgetStep
  have h1 : w1 * x1 ≤ w1 * M := Nat.mul_le_mul_left w1 hx1
  have h2 : w2 * x2 ≤ w2 * M := Nat.mul_le_mul_left w2 hx2
  have hsum : w1 * x1 + w2 * x2 ≤ (w1 + w2) * M := by
    rw [Nat.add_mul]
    exact Nat.add_le_add h1 h2
  have hlt_w : w1 + w2 < D := by omega
  constructor
  · have hle_D : (w1 + w2) * M ≤ D * M := Nat.mul_le_mul_right M (Nat.le_of_lt hlt_w)
    have hnum : w1 * x1 + w2 * x2 ≤ D * M := Nat.le_trans hsum hle_D
    exact (Nat.div_le_iff_le_mul_add_pred hD).mpr (by omega)
  · intro hM
    have hstrict : (w1 + w2) * M < D * M := Nat.mul_lt_mul_of_pos_right hlt_w hM
    have hnum : w1 * x1 + w2 * x2 < D * M := Nat.lt_of_le_of_lt hsum hstrict
    exact (Nat.div_lt_iff_lt_mul hD).mpr (by rw [Nat.mul_comm M D]; exact hnum)

#print axioms private_spend_isolated_between_fibers
#print axioms all_read_equals_no_read
#print axioms external_seal_blocks_self_and_peer
#print axioms reject_verdict_zero_hearing_replay
#print axioms seal_idempotent_after_close
#print axioms stale_generation_denied
#print axioms shared_root_stack_push_equiv
#print axioms shared_root_stack_pop_equiv
#print axioms canonSort_reverse_invariant
#print axioms local_clock_beats_shared_cell
#print axioms three_node_loop_blows_up
#print axioms conserved_budget_contraction

end Stage9CProofs
