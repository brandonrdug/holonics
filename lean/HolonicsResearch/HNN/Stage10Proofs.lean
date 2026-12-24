/-
  Stage 10 Formal Invariants (Holonics Phase 10):
  1. Sparse Join-Closed Cube Support (`JointSupport`):
     - `closed_iff_pair_support`: a 3-way binary support `T` is a product of pairwise supports
       iff `T` is join-closed under its three 2-way projections.
     - `cube_000_011_101_false_positive`: the cube `{000, 011, 101}` passes the parity-product
       equation `0 = 0` yet is not join-closed (`001` is implied by all three projections but absent),
       certifying `causal_cube_support_closed()` in `src/holarchy/causal.c`.
  2. Order-Independent Opening Survival Ledger:
     - `opening_conservation`: across all opening outcomes `{live, returned, displaced, censored, superseded}`,
       the exact conservation identity `opened = live + returned + displaced + censored + superseded` holds.
     - `unique_open_id_count_reverse`: counting distinct closed `open_id`s in two-phase discharge is
       strictly invariant under reversing the face list (unary-before-binary vs binary-before-unary).
  3. Autonomous Joint Continuation Simplex & Anti-Marginalization:
     - `cont_simplex_conservation`: normalized continuation counts across `2*m` candidate `(origin, side)`
       outcomes plus explicit `outside` sum strictly to `obs`.
     - `repeat_vs_exchange_same_marginals_disjoint_joint`: balanced repeat-verb (`[[1,0],[0,1]]`) and
       exchange-verb (`[[0,1],[1,0]]`) worlds have identical row and column marginals yet strictly
       disjoint joint supports, proving why joint `(prev_op, origin, side, next_op, dest)` laws are
       strictly more expressive than marginal or actor-only continuation.
  4. Unified Field Lifecycle Invariants (Stage 10.C):
     - `snapshot_advance_denies_old_seal`: advancing `snapGen` causes seals on old-snapshot episodes
       to return `denyStale` with zero commits.
     - `recycled_target_drops_mail`: target-generation-stamped mailbox delivery drops pre-recycle mail
       once the target fiber's generation increments.
     - `propose_mode_break_opens_fresh`: leaving `propose` mode clears `activeEpisode`, so
       `propose -> probe -> propose` strictly opens a fresh episode.
     - `commit_order_independent_of_seal_arrival`: canonical commit sorting by
       `(openingEpoch, originId, episodeId, subSeq)` yields the identical commit order whether
       two episodes are sealed in order `(e1, e2)` or `(e2, e1)`.

  Pure Lean 4 core (`Init`): zero Mathlib imports, zero sorry, zero custom axioms.
-/

set_option autoImplicit false

namespace Stage10Proofs

/-! ### Part 1: Sparse Join-Closed Cube Support (`CausalCube`) -/

section JointSupport

variable {A B C : Type}

def PairSupport (T : A → B → C → Prop) : Prop :=
  ∃ (ab : A → B → Prop) (ac : A → C → Prop) (bc : B → C → Prop),
    ∀ a b c, T a b c ↔ ab a b ∧ ac a c ∧ bc b c

/-- No tuple is implied by the three pair projections unless it is jointly present. -/
def JoinClosed (T : A → B → C → Prop) : Prop :=
  ∀ a b c, (∃ k, T a b k) → (∃ j, T a j c) → (∃ i, T i b c) → T a b c

theorem closed_iff_pair_support (T : A → B → C → Prop) :
    JoinClosed T ↔ PairSupport T := by
  constructor
  · intro h
    refine ⟨(fun a b => ∃ c, T a b c), (fun a c => ∃ b, T a b c),
      (fun b c => ∃ a, T a b c), ?_⟩
    intro a b c
    exact ⟨fun t => ⟨⟨c, t⟩, ⟨b, t⟩, ⟨a, t⟩⟩, fun t => h a b c t.1 t.2.1 t.2.2⟩
  · rintro ⟨ab, ac, bc, h⟩ a b c ⟨k, hk⟩ ⟨j, hj⟩ ⟨i, hi⟩
    exact (h a b c).2 ⟨((h a b k).1 hk).1, ((h a j c).1 hj).2.1, ((h i b c).1 hi).2.2⟩

def threeCube (x y z : Bool) : Prop :=
  (x, y, z) = (false, false, false) ∨
  (x, y, z) = (false, true, true) ∨
  (x, y, z) = (true, false, true)

def threeCount (x y z : Bool) : Nat :=
  if (x, y, z) == (false, false, false) ||
     (x, y, z) == (false, true, true) ||
     (x, y, z) == (true, false, true) then 1 else 0

theorem three_agrees (x y z : Bool) : (threeCount x y z = 1) ↔ threeCube x y z := by
  cases x <;> cases y <;> cases z <;> simp [threeCount, threeCube]

/-- `{000, 011, 101}` satisfies the 4-way parity product equality `0 = 0` yet has no pairwise support. -/
theorem cube_000_011_101_false_positive :
    threeCount false false false * threeCount false true true *
      threeCount true false true * threeCount true true false =
    threeCount false false true * threeCount false true false *
      threeCount true false false * threeCount true true true ∧
    ¬PairSupport threeCube := by
  refine ⟨by decide, ?_⟩
  intro h
  have e := (closed_iff_pair_support threeCube).2 h false false true
    ⟨false, Or.inl rfl⟩ ⟨true, Or.inr (Or.inl rfl)⟩ ⟨true, Or.inr (Or.inr rfl)⟩
  simp [threeCube] at e

end JointSupport

/-! ### Part 2: Order-Independent Opening Survival Conservation -/

inductive OpenOutcome where
  | live
  | returned
  | displaced
  | censored
  | superseded
  deriving DecidableEq, Repr

def countOutcome (target : OpenOutcome) : List OpenOutcome → Nat
  | [] => 0
  | x :: xs => (if x = target then 1 else 0) + countOutcome target xs

/-- Exact ledger conservation: every opened `open_id` occupies exactly one terminal or live state. -/
theorem opening_conservation (xs : List OpenOutcome) :
    xs.length =
      countOutcome .live xs +
      countOutcome .returned xs +
      countOutcome .displaced xs +
      countOutcome .censored xs +
      countOutcome .superseded xs := by
  induction xs with
  | nil => rfl
  | cons x tl ih =>
    cases x <;> simp [countOutcome] <;> omega

/-- Deduplicated insertion of a closed `open_id` into a canonical ascending set list. -/
def insertUnique (k : Nat) : List Nat → List Nat
  | [] => [k]
  | x :: xs =>
    if k < x then k :: x :: xs
    else if k = x then x :: xs
    else x :: insertUnique k xs

def uniqueOpenIds : List Nat → List Nat
  | [] => []
  | k :: ks => insertUnique k (uniqueOpenIds ks)

private theorem insertUnique_comm (a b : Nat) (xs : List Nat) :
    insertUnique a (insertUnique b xs) = insertUnique b (insertUnique a xs) := by
  induction xs with
  | nil =>
    simp only [insertUnique]
    by_cases hab : a < b
    · have hba : ¬(b < a) := by omega
      have hne : b ≠ a := by omega
      simp [hab, hba, hne]
    · by_cases heq : a = b
      · subst heq; simp
      · have hba : b < a := by omega
        simp [hab, heq, hba]
  | cons y ys ih =>
    simp only [insertUnique]
    by_cases hay : a < y <;> by_cases hby : b < y
    · by_cases hab : a < b
      · have hba : ¬(b < a) := by omega
        have hne : b ≠ a := by omega
        simp [insertUnique, hay, hby, hab, hba, hne]
      · by_cases heq : a = b
        · subst heq; simp [insertUnique, hay]
        · have hba : b < a := by omega
          simp [insertUnique, hay, hby, hab, heq, hba]
    · by_cases hbe : b = y
      · subst hbe
        have hba : ¬(b < a) := by omega
        have hne : b ≠ a := by omega
        simp [insertUnique, hay, hba, hne]
      · have hba : ¬(b < a) := by omega
        have hne : b ≠ a := by omega
        simp [insertUnique, hay, hby, hbe, hba, hne]
    · by_cases hae : a = y
      · subst hae
        have hab : ¬(a < b) := by omega
        have hne : a ≠ b := by omega
        simp [insertUnique, hby, hab, hne]
      · have hab : ¬(a < b) := by omega
        have hne : a ≠ b := by omega
        simp [insertUnique, hay, hby, hae, hab, hne]
    · by_cases hae : a = y <;> by_cases hbe : b = y
      · subst hae; subst hbe; simp [insertUnique]
      · subst hae; simp [insertUnique, hby, hbe]
      · subst hbe; simp [insertUnique, hay, hae]
      · simp only [hay, hby, hae, hbe, ite_false, insertUnique]
        exact congrArg (List.cons y) ih

private theorem uniqueOpenIds_append_singleton (xs : List Nat) (k : Nat) :
    uniqueOpenIds (xs ++ [k]) = insertUnique k (uniqueOpenIds xs) := by
  induction xs with
  | nil => rfl
  | cons x tl ih =>
    simp only [List.cons_append, uniqueOpenIds, ih]
    exact insertUnique_comm x k (uniqueOpenIds tl)

/-- Two-phase discharge deduplication of `open_id`s is strictly invariant to face-list reversal
    (so unary-before-binary and binary-before-unary always record the exact same return set and count). -/
theorem unique_open_id_reverse_invariant (xs : List Nat) :
    uniqueOpenIds xs.reverse = uniqueOpenIds xs := by
  induction xs with
  | nil => rfl
  | cons x tl ih =>
    rw [List.reverse_cons, uniqueOpenIds_append_singleton, ih]
    rfl

/-- Concrete receipt matching `ledger.c`: a 3-face opening `{oid, oid, oid}` records exactly `1` return
    whether ordered `[unary, unary, binary]` or reversed `[binary, unary, unary]`. -/
theorem single_origin_three_faces_records_one (oid : Nat) :
    (uniqueOpenIds [oid, oid, oid]).length = 1 ∧
    (uniqueOpenIds [oid, oid, oid].reverse).length = 1 := by
  simp [uniqueOpenIds, insertUnique]

/-! ### Part 3: Autonomous Joint Continuation Simplex & Anti-Marginalization -/

structure ContOriginCounts where
  hit0 : Nat
  hit1 : Nat
  deriving DecidableEq, Repr

def sumOriginHits : List ContOriginCounts → Nat
  | [] => 0
  | c :: cs => c.hit0 + c.hit1 + sumOriginHits cs

/-- Each observation of a frontier of `m` competing origins hits at most one `(origin, side)` slot
    or falls into `outside`, conserving exact total count `obs`. -/
theorem cont_simplex_conservation
    (origins : List ContOriginCounts) (outside obs : Nat)
    (hpart : sumOriginHits origins + outside = obs) :
    (origins.map (fun c => c.hit0 + c.hit1)).foldl (· + ·) 0 + outside = obs := by
  have hfold : ∀ (l : List ContOriginCounts) (acc : Nat),
      (l.map (fun c => c.hit0 + c.hit1)).foldl (· + ·) acc = acc + sumOriginHits l := by
    intro l
    induction l with
    | nil => intro acc; simp [sumOriginHits]
    | cons c tl ih =>
      intro acc
      simp only [List.map_cons, List.foldl_cons, sumOriginHits, ih]
      omega
  rw [hfold origins 0, Nat.zero_add]
  exact hpart

/-- Balanced repeat-verb world (`prev_op = next_op`): `(0,0) -> 1, (1,1) -> 1`. -/
def repeatWorld (prevOp nextOp : Bool) : Nat :=
  if prevOp = nextOp then 1 else 0

/-- Balanced exchange-verb world (`prev_op ≠ next_op`): `(0,1) -> 1, (1,0) -> 1`. -/
def exchangeWorld (prevOp nextOp : Bool) : Nat :=
  if prevOp ≠ nextOp then 1 else 0

/-- **Anti-Marginalization Theorem (`repeat_vs_exchange_same_marginals_disjoint_joint`)**:
    `repeatWorld` and `exchangeWorld` have identical total mass, identical `prevOp` marginals,
    and identical `nextOp` marginals, yet strictly disjoint joint supports.
    Any marginal or actor-only predictor cannot separate them; a joint `(prevOp, nextOp)` law does. -/
theorem repeat_vs_exchange_same_marginals_disjoint_joint :
    (∀ u : Bool, repeatWorld u false + repeatWorld u true = exchangeWorld u false + exchangeWorld u true) ∧
    (∀ v : Bool, repeatWorld false v + repeatWorld true v = exchangeWorld false v + exchangeWorld true v) ∧
    (∀ u v : Bool, repeatWorld u v > 0 → exchangeWorld u v = 0) := by
  decide

/-! ### Part 4: Stage 10.C Unified Field Lifecycle Invariants -/

inductive FieldMode where
  | observe
  | navigate
  | probe
  | propose
  deriving DecidableEq, Repr

inductive FieldSealStatus where
  | okAccepted
  | denyAuth
  | denyStale
  | noopDup
  deriving DecidableEq, Repr

structure FieldEp where
  originId : Nat
  originGen : Nat
  snapGen : Nat
  episodeId : Nat
  openingEpoch : Nat
  isOpen : Bool
  syms : List Nat
  deriving DecidableEq, Repr

def sealWithSnap (curSnapGen curFiberGen authId : Nat) (ep : FieldEp) :
    FieldSealStatus × List Nat :=
  if authId = ep.originId then (.denyAuth, [])
  else if ep.snapGen ≠ curSnapGen ∨ ep.originGen ≠ curFiberGen then (.denyStale, [])
  else if !ep.isOpen then (.noopDup, [])
  else (.okAccepted, ep.syms)

/-- **Theorem 4A (`snapshot_advance_denies_old_seal`)**:
    Once `field_snap_freeze` advances `curSnapGen` past `ep.snapGen`, sealing `ep` is denied
    (`denyStale`) and emits zero commits. -/
theorem snapshot_advance_denies_old_seal
    (curSnapGen curFiberGen authId : Nat) (ep : FieldEp)
    (hauth : authId ≠ ep.originId) (hsnap : ep.snapGen ≠ curSnapGen) :
    sealWithSnap curSnapGen curFiberGen authId ep = (.denyStale, []) := by
  simp [sealWithSnap, hauth, hsnap]

structure TargetedMail where
  senderId : Nat
  targetId : Nat
  targetGen : Nat
  seq : Nat
  deriving DecidableEq, Repr

def deliverIfCurrentGen (dstGen : Nat) (m : TargetedMail) : Option TargetedMail :=
  if m.targetGen = dstGen then some m else none

/-- **Theorem 4B (`recycled_target_drops_mail`)**:
    Recycling a target fiber increments its generation (`dstGen = m.targetGen + 1`),
    causing pre-recycle mail to be dropped at delivery. -/
theorem recycled_target_drops_mail (m : TargetedMail) :
    deliverIfCurrentGen (m.targetGen + 1) m = none := by
  unfold deliverIfCurrentGen
  simp

/-- Mode transition rule for `field_fiber_set_mode`: leaving `propose` clears `activeEpisode`. -/
def setModeActiveEp (oldMode newMode : FieldMode) (activeEp : Option Nat) : Option Nat :=
  if oldMode ≠ newMode ∧ oldMode = .propose then none else activeEp

/-- **Theorem 4C (`propose_mode_break_opens_fresh`)**:
    A `propose -> probe -> propose` mode transition clears the prior active episode handle,
    so the second `propose` segment strictly opens a fresh episode rather than merging into the first. -/
theorem propose_mode_break_opens_fresh (epId : Nat) :
    let afterProbe := setModeActiveEp .propose .probe (some epId)
    let afterReturn := setModeActiveEp .probe .propose afterProbe
    afterProbe = none ∧ afterReturn = none := by
  simp [setModeActiveEp]

/-- Canonical commit entry keyed by `(openingEpoch, logicalId, episodeId, subSeq)`. -/
structure CommitEntry where
  openingEpoch : Nat
  logicalId : Nat
  episodeId : Nat
  subSeq : Nat
  sym : Nat
  deriving DecidableEq, Repr

def commitKeyLt (a b : CommitEntry) : Bool :=
  if a.openingEpoch != b.openingEpoch then decide (a.openingEpoch < b.openingEpoch)
  else if a.logicalId != b.logicalId then decide (a.logicalId < b.logicalId)
  else if a.episodeId != b.episodeId then decide (a.episodeId < b.episodeId)
  else decide (a.subSeq < b.subSeq)

def commitKeyEq (a b : CommitEntry) : Prop :=
  a.openingEpoch = b.openingEpoch ∧ a.logicalId = b.logicalId ∧
  a.episodeId = b.episodeId ∧ a.subSeq = b.subSeq

def insertCommit (x : CommitEntry) : List CommitEntry → List CommitEntry
  | [] => [x]
  | y :: ys => if commitKeyLt x y then x :: y :: ys else y :: insertCommit x ys

def sortCommits : List CommitEntry → List CommitEntry
  | [] => []
  | x :: xs => insertCommit x (sortCommits xs)

private theorem commitKeyLt_antisym (a b : CommitEntry) (hne : ¬commitKeyEq a b) :
    (commitKeyLt a b = true ∧ commitKeyLt b a = false) ∨
    (commitKeyLt a b = false ∧ commitKeyLt b a = true) := by
  unfold commitKeyLt commitKeyEq at *
  by_cases h1 : a.openingEpoch = b.openingEpoch
  · by_cases h2 : a.logicalId = b.logicalId
    · by_cases h3 : a.episodeId = b.episodeId
      · have h4 : a.subSeq ≠ b.subSeq := fun h => hne ⟨h1, h2, h3, h⟩
        by_cases hlt : a.subSeq < b.subSeq
        · left; simp [h1, h2, h3, hlt]; omega
        · right; simp [h1, h2, h3, hlt]; omega
      · by_cases hlt : a.episodeId < b.episodeId
        · left; simp [h1, h2, h3, Ne.symm h3, hlt]; omega
        · right; simp [h1, h2, h3, Ne.symm h3, hlt]; omega
    · by_cases hlt : a.logicalId < b.logicalId
      · left; simp [h1, h2, Ne.symm h2, hlt]; omega
      · right; simp [h1, h2, Ne.symm h2, hlt]; omega
  · by_cases hlt : a.openingEpoch < b.openingEpoch
    · left; simp [h1, Ne.symm h1, hlt]; omega
    · right; simp [h1, Ne.symm h1, hlt]; omega

private theorem commitKeyLt_trans {a b c : CommitEntry}
    (hab : commitKeyLt a b = true) (hbc : commitKeyLt b c = true) :
    commitKeyLt a c = true := by
  unfold commitKeyLt at *
  by_cases h1 : a.openingEpoch = b.openingEpoch <;> by_cases h1' : b.openingEpoch = c.openingEpoch
  · simp [h1] at hab; simp [h1'] at hbc
    have h1ac : a.openingEpoch = c.openingEpoch := h1.trans h1'
    simp [h1ac]
    by_cases h2 : a.logicalId = b.logicalId <;> by_cases h2' : b.logicalId = c.logicalId
    · simp [h2] at hab; simp [h2'] at hbc
      have h2ac : a.logicalId = c.logicalId := h2.trans h2'
      simp [h2ac]
      by_cases h3 : a.episodeId = b.episodeId <;> by_cases h3' : b.episodeId = c.episodeId
      · simp [h3] at hab; simp [h3'] at hbc
        have h3ac : a.episodeId = c.episodeId := h3.trans h3'
        simp [h3ac]; omega
      · simp [h3] at hab; simp [h3'] at hbc
        have h3ac : a.episodeId ≠ c.episodeId := by omega
        simp [h3ac]; omega
      · simp [h3] at hab; simp [h3'] at hbc
        have h3ac : a.episodeId ≠ c.episodeId := by omega
        simp [h3ac]; omega
      · simp [h3] at hab; simp [h3'] at hbc
        have h3ac : a.episodeId ≠ c.episodeId := by omega
        simp [h3ac]; omega
    · simp [h2] at hab; simp [h2'] at hbc
      have h2ac : a.logicalId ≠ c.logicalId := by omega
      simp [h2ac]; omega
    · simp [h2] at hab; simp [h2'] at hbc
      have h2ac : a.logicalId ≠ c.logicalId := by omega
      simp [h2ac]; omega
    · simp [h2] at hab; simp [h2'] at hbc
      have h2ac : a.logicalId ≠ c.logicalId := by omega
      simp [h2ac]; omega
  · simp [h1] at hab; simp [h1'] at hbc
    have h1ac : a.openingEpoch ≠ c.openingEpoch := by omega
    simp [h1ac]; omega
  · simp [h1] at hab; simp [h1'] at hbc
    have h1ac : a.openingEpoch ≠ c.openingEpoch := by omega
    simp [h1ac]; omega
  · simp [h1] at hab; simp [h1'] at hbc
    have h1ac : a.openingEpoch ≠ c.openingEpoch := by omega
    simp [h1ac]; omega

private theorem insertCommit_comm (a b : CommitEntry) (xs : List CommitEntry)
    (hne : ¬commitKeyEq a b) :
    insertCommit a (insertCommit b xs) = insertCommit b (insertCommit a xs) := by
  induction xs with
  | nil =>
    rcases commitKeyLt_antisym a b hne with ⟨hab, hba⟩ | ⟨hab, hba⟩ <;>
      simp [insertCommit, hab, hba]
  | cons y ys ih =>
    simp only [insertCommit]
    cases hay : commitKeyLt a y <;> cases hby : commitKeyLt b y
    · simp only [insertCommit, hay, hby, Bool.false_eq_true, ite_false]
      exact congrArg (List.cons y) ih
    · have hba : commitKeyLt b a = true := by
        rcases commitKeyLt_antisym a b hne with ⟨hab, _⟩ | ⟨_, hba⟩
        · exact False.elim (by
            have : commitKeyLt a y = true := commitKeyLt_trans hab hby
            rw [hay] at this; cases this)
        · exact hba
      have hab : commitKeyLt a b = false := by
        rcases commitKeyLt_antisym a b hne with ⟨_, hba'⟩ | ⟨hab', _⟩
        · rw [hba] at hba'; cases hba'
        · exact hab'
      simp [insertCommit, hay, hby, hab]
    · have hab : commitKeyLt a b = true := by
        rcases commitKeyLt_antisym a b hne with ⟨hab, _⟩ | ⟨_, hba⟩
        · exact hab
        · exact False.elim (by
            have : commitKeyLt b y = true := commitKeyLt_trans hba hay
            rw [hby] at this; cases this)
      have hba : commitKeyLt b a = false := by
        rcases commitKeyLt_antisym a b hne with ⟨_, hba'⟩ | ⟨hab', _⟩
        · exact hba'
        · rw [hab] at hab'; cases hab'
      simp [insertCommit, hay, hby, hba]
    · rcases commitKeyLt_antisym a b hne with ⟨hab, hba⟩ | ⟨hab, hba⟩ <;>
        simp [insertCommit, hay, hby, hab, hba]

/-- **Theorem 4D (`commit_order_independent_of_seal_arrival`)**:
    Sealing two distinct-episode commit batches `xs` and `ys` in order `xs ++ ys` versus
    `ys ++ xs` produces the EXACT SAME canonically sorted commit sequence. -/
theorem commit_order_independent_of_seal_arrival
    (xs ys : List CommitEntry)
    (hdisj : ∀ a ∈ xs, ∀ b ∈ ys, ¬commitKeyEq a b) :
    sortCommits (xs ++ ys) = sortCommits (ys ++ xs) := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    have htl : ∀ x ∈ tl, ∀ b ∈ ys, ¬commitKeyEq x b :=
      fun x hx b hb => hdisj x (List.mem_cons_of_mem _ hx) b hb
    have ha : ∀ b ∈ ys, ¬commitKeyEq a b := fun b hb => hdisj a (List.mem_cons_self ..) b hb
    simp only [List.cons_append, sortCommits, ih htl]
    clear ih htl hdisj
    induction ys with
    | nil => simp [sortCommits]
    | cons b ytl ihy =>
      have hab : ¬commitKeyEq a b := ha b (List.mem_cons_self ..)
      have hay : ∀ z ∈ ytl, ¬commitKeyEq a z := fun z hz => ha z (List.mem_cons_of_mem _ hz)
      simp only [List.cons_append, sortCommits, ← ihy hay]
      exact insertCommit_comm a b (sortCommits (ytl ++ tl)) hab

#print axioms closed_iff_pair_support
#print axioms three_agrees
#print axioms cube_000_011_101_false_positive
#print axioms opening_conservation
#print axioms unique_open_id_reverse_invariant
#print axioms single_origin_three_faces_records_one
#print axioms cont_simplex_conservation
#print axioms repeat_vs_exchange_same_marginals_disjoint_joint
#print axioms snapshot_advance_denies_old_seal
#print axioms recycled_target_drops_mail
#print axioms propose_mode_break_opens_fresh
#print axioms commit_order_independent_of_seal_arrival

end Stage10Proofs
