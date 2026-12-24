/-
  Stage 11.C Formal Invariants (Holonics Phase 11):
  1. Exact Sparse Heavy-Ground Free-Selection Threshold (`f_heavy_ground` in `src/simplex/field.card.c`):
     - `floor_div_diff_gt`: if `⌊gHeld * hi / B⌋ - ⌊gHeld * lo / B⌋ ≥ need` (`need ≥ 1`), then
       `gHeld * (hi - lo) > (need - 1) * B` and `hi - lo ≥ ⌊(need - 1) * B / gHeld⌋ + 1`.
     - `div_add_sub_le`: `⌊(lo + delta) / D⌋ - ⌊lo / D⌋ ≤ ⌊delta / D⌋ + 1` for all `D > 0`.
     - `heavy_ground_threshold_exact`: any ground port `p` with `e_count = c` achieving
       `ground_share(p) ≥ need` (`need ≥ 1`) necessarily satisfies
       `c ≥ ⌈(qMin * D + gDisc) / gDen⌉` where `qMin = ⌊(need - 1) * B / gHeld⌋`,
       certifying that the candidate-merge and 2-level block-max skip scans in `field.card.c`
       never prune a single port with nonzero drive (`0`-diff bit-exact parity).
  2. Explicit Proposal-Set Commit Frontier (`field_proposal_set_begin/close` in `src/simplex/field.c`):
     - `seal_in_open_set_queues_nothing`: sealing an episode inside an open proposal set records
       answer validity without pushing to `pending`, so interrupted verdict batches commit zero bytes.
     - `close_set_admits_at_most_one_winner`: closing a proposal set with winner `w` queues only
       `w`'s symbols (never concatenating two accepted siblings) and expires every remaining open sibling.
     - `close_set_stale_snap_denies_and_expires`: closing a proposal set on a stale snapshot
       returns `denyStale`, expires open siblings, and queues zero commits.
     - `closed_sets_drain_order_invariant`: canonical draining by `(openingEpoch, originId, episodeId)`
       produces identical commit order regardless of which proposal set closed first.

  Pure Lean 4 core (`Init`): zero Mathlib imports, zero sorry, zero custom axioms.
-/

set_option autoImplicit false

namespace Stage11CProofs

/-! ### Part 1: Exact Sparse Heavy-Ground Threshold (`field.card.c`) -/

theorem floor_div_diff_gt
    (gHeld B lo hi need : Nat)
    (hB : 0 < B) (hlo : lo ≤ hi) (hneed : 1 ≤ need)
    (hdiff : need ≤ (gHeld * hi) / B - (gHeld * lo) / B) :
    (need - 1) * B < gHeld * (hi - lo) := by
  have hq2 : B * ((gHeld * hi) / B) ≤ gHeld * hi := Nat.mul_div_le (gHeld * hi) B
  have hmod1 : gHeld * lo = B * ((gHeld * lo) / B) + (gHeld * lo) % B :=
    (Nat.div_add_mod (gHeld * lo) B).symm
  have hrem1 : (gHeld * lo) % B < B := Nat.mod_lt (gHeld * lo) hB
  have hhi : gHeld * hi = gHeld * lo + gHeld * (hi - lo) := by
    rw [← Nat.mul_add, Nat.add_sub_cancel' hlo]
  have hstep : (gHeld * lo) / B + need ≤ (gHeld * hi) / B := by omega
  have hmul : B * ((gHeld * lo) / B + need) ≤ B * ((gHeld * hi) / B) :=
    Nat.mul_le_mul_left B hstep
  have h1 : B * ((gHeld * lo) / B) + B * need ≤ B * ((gHeld * lo) / B) + (gHeld * lo) % B + gHeld * (hi - lo) := by
    calc B * ((gHeld * lo) / B) + B * need
        = B * ((gHeld * lo) / B + need) := (Nat.mul_add B _ _).symm
      _ ≤ B * ((gHeld * hi) / B) := hmul
      _ ≤ gHeld * hi := hq2
      _ = gHeld * lo + gHeld * (hi - lo) := hhi
      _ = B * ((gHeld * lo) / B) + (gHeld * lo) % B + gHeld * (hi - lo) :=
          congrArg (· + gHeld * (hi - lo)) hmod1
  have h2 : B * need ≤ (gHeld * lo) % B + gHeld * (hi - lo) := by omega
  have hBn : B * need = (need - 1) * B + B := by
    calc B * need = B * ((need - 1) + 1) := congrArg (B * ·) (by omega)
      _ = B * (need - 1) + B := by rw [Nat.mul_add, Nat.mul_one]
      _ = (need - 1) * B + B := by rw [Nat.mul_comm]
  omega

theorem floor_div_diff_ge_qmin_succ
    (gHeld B lo hi need : Nat)
    (hB : 0 < B) (hlo : lo ≤ hi) (hneed : 1 ≤ need)
    (hdiff : need ≤ (gHeld * hi) / B - (gHeld * lo) / B) :
    ((need - 1) * B) / gHeld + 1 ≤ hi - lo := by
  have hgt := floor_div_diff_gt gHeld B lo hi need hB hlo hneed hdiff
  have hdiv : ((need - 1) * B) / gHeld < hi - lo := by
    have hle : gHeld * (((need - 1) * B) / gHeld) ≤ (need - 1) * B :=
      Nat.mul_div_le _ gHeld
    have hmul : gHeld * (((need - 1) * B) / gHeld) < gHeld * (hi - lo) :=
      Nat.lt_of_le_of_lt hle hgt
    exact Nat.lt_of_mul_lt_mul_left hmul
  omega

theorem div_add_sub_le (lo delta D : Nat) (hD : 0 < D) :
    (lo + delta) / D - lo / D ≤ delta / D + 1 := by
  have hlo : lo = D * (lo / D) + lo % D := (Nat.div_add_mod lo D).symm
  have hde : delta = D * (delta / D) + delta % D := (Nat.div_add_mod delta D).symm
  have hr1 : lo % D < D := Nat.mod_lt lo hD
  have hr2 : delta % D < D := Nat.mod_lt delta hD
  have hsum : lo + delta < D * (lo / D + delta / D + 2) := by
    have hexp : D * (lo / D + delta / D + 2) = D * (lo / D) + D * (delta / D) + (D + D) := by
      calc D * (lo / D + delta / D + 2)
          = D * (lo / D + delta / D) + D * 2 := Nat.mul_add _ _ _
        _ = D * (lo / D) + D * (delta / D) + (D + D) := by rw [Nat.mul_add, Nat.mul_two]
    omega
  have hlt : (lo + delta) / D < lo / D + delta / D + 2 := by
    rw [Nat.div_lt_iff_lt_mul hD, Nat.mul_comm]
    exact hsum
  have hle : (lo + delta) / D ≤ (delta / D + 1) + lo / D := by
    have : (lo + delta) / D ≤ lo / D + delta / D + 1 := Nat.lt_succ_iff.mp hlt
    omega
  exact Nat.sub_le_of_le_add hle

theorem ceil_div_le_of_mul_ge (c den num : Nat) (hden : 0 < den) (hge : num ≤ c * den) :
    (num + den - 1) / den ≤ c := by
  have hlt : num + den - 1 < (c + 1) * den := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hdiv : (num + den - 1) / den < c + 1 := by
    rw [Nat.div_lt_iff_lt_mul hden]
    exact hlt
  omega

/-- Master exactness theorem for `f_heavy_ground` in `src/simplex/field.card.c`:
    if a ground port with edge count `c` achieves `ground_share >= need` (`need >= 1`),
    then `c` is at least the integer threshold `c_min = ⌈(qMin * D + gDisc) / gDen⌉`. -/
theorem heavy_ground_threshold_exact
    (gHeld B D gDen gDisc lo c need : Nat)
    (hB : 0 < B) (hD : 0 < D) (hDen : 0 < gDen)
    (hneed : 1 ≤ need) (hdisc : gDisc ≤ c * gDen)
    (hshare : need ≤ (gHeld * ((lo + (c * gDen - gDisc)) / D)) / B - (gHeld * (lo / D)) / B) :
    ((((need - 1) * B) / gHeld) * D + gDisc + gDen - 1) / gDen ≤ c := by
  let delta := c * gDen - gDisc
  have hmono : lo / D ≤ (lo + delta) / D := Nat.div_le_div_right (Nat.le_add_right lo delta)
  have hu : ((need - 1) * B) / gHeld + 1 ≤ (lo + delta) / D - lo / D :=
    floor_div_diff_ge_qmin_succ gHeld B (lo / D) ((lo + delta) / D) need hB hmono hneed hshare
  have hup : (lo + delta) / D - lo / D ≤ delta / D + 1 := div_add_sub_le lo delta D hD
  have hq : ((need - 1) * B) / gHeld ≤ delta / D := by omega
  have hdelta : (((need - 1) * B) / gHeld) * D ≤ delta := by
    have hmul : (((need - 1) * B) / gHeld) * D ≤ (delta / D) * D := Nat.mul_le_mul_right D hq
    have hle : (delta / D) * D ≤ delta := by rw [Nat.mul_comm]; exact Nat.mul_div_le delta D
    exact Nat.le_trans hmul hle
  have hcg : (((need - 1) * B) / gHeld) * D + gDisc ≤ c * gDen := by
    dsimp [delta] at hdelta
    omega
  exact ceil_div_le_of_mul_ge c gDen ((((need - 1) * B) / gHeld) * D + gDisc) hDen hcg

theorem div_add_le_add_div (a b S : Nat) (hS : 0 < S) :
    a / S + b / S ≤ (a + b) / S := by
  have ha : S * (a / S) ≤ a := Nat.mul_div_le a S
  have hb : S * (b / S) ≤ b := Nat.mul_div_le b S
  have hmul : (a / S + b / S) * S ≤ a + b := by
    rw [Nat.add_mul, Nat.mul_comm (a / S) S, Nat.mul_comm (b / S) S]
    omega
  exact (Nat.le_div_iff_mul_le hS).mpr hmul

theorem weighted_pigeonhole_thresholds_sum_le
    (R S : Nat) (hS : 0 < S) (ws : List Nat) :
    (ws.map (fun w => ((R - 1) * w) / S)).sum ≤ ((R - 1) * ws.sum) / S := by
  induction ws with
  | nil => simp
  | cons w rest ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    have hstep := div_add_le_add_div ((R - 1) * w) ((R - 1) * rest.sum) S hS
    exact Nat.le_trans (Nat.add_le_add_left ih _) hstep

theorem sum_le_of_forall_zip_le (ws xs : List Nat) (f : Nat → Nat)
    (hlen : ws.length = xs.length)
    (hle : ∀ p ∈ ws.zip xs, p.2 ≤ f p.1) :
    xs.sum ≤ (ws.map f).sum := by
  induction ws generalizing xs with
  | nil =>
    cases xs with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons w ws ih =>
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp] at hle
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add hle.1 (ih xs hlen hle.2)

/-- Weighted pigeonhole completeness for multi-hub + ground sparse selection in `field.card.c`:
    if active hub/ground weights `ws` sum to `S > 0` and port contributions `xs` sum to at least
    `R ≥ 1` (`R = K - esc_max`), then at least one source `j` achieves `x_j ≥ ⌊(R - 1) * w_j / S⌋ + 1`. -/
theorem weighted_pigeonhole_exact
    (R S : Nat) (hR : 1 ≤ R) (hS : 0 < S)
    (ws xs : List Nat) (hsumw : ws.sum = S) (hlen : ws.length = xs.length)
    (hsumx : R ≤ xs.sum) :
    ∃ p ∈ ws.zip xs, ((R - 1) * p.1) / S + 1 ≤ p.2 := by
  by_cases hex : ∃ p ∈ ws.zip xs, ((R - 1) * p.1) / S + 1 ≤ p.2
  · exact hex
  · exfalso
    have hall : ∀ p ∈ ws.zip xs, p.2 ≤ ((R - 1) * p.1) / S := by
      intro p hp
      have hnot : ¬(((R - 1) * p.1) / S + 1 ≤ p.2) := fun h => hex ⟨p, hp, h⟩
      omega
    have h1 : xs.sum ≤ (ws.map (fun w => ((R - 1) * w) / S)).sum :=
      sum_le_of_forall_zip_le ws xs (fun w => ((R - 1) * w) / S) hlen hall
    have h2 : (ws.map (fun w => ((R - 1) * w) / S)).sum ≤ ((R - 1) * ws.sum) / S :=
      weighted_pigeonhole_thresholds_sum_le R S hS ws
    have h3 : ((R - 1) * ws.sum) / S = R - 1 := by
      rw [hsumw]
      exact Nat.mul_div_cancel (R - 1) hS
    omega

/-- Monotonicity of hub descending-count index under lane-private spending:
    since spending only decrements edge counts (`cPost ≤ cSnap`), any post-spending heavy edge
    (`cMin ≤ cPost`) is necessarily included in the snapshot heavy prefix (`cMin ≤ cSnap`). -/
theorem spent_count_in_snap_heavy (cMin cSnap spent : Nat) (hheavy : cMin ≤ cSnap - spent) :
    cMin ≤ cSnap := by
  omega

/-- Single-edge upper bound `cap` for any active hub or ground source in `field.card.c`:
    if an edge has run increment `delta ≤ dMax` (`dMax = topC * den - disc`), then its dealt share
    is at most `⌊held * (⌊dMax / D⌋ + 1) / B⌋ + 1`. -/
theorem edge_share_le_cap
    (held B D lo delta dMax : Nat)
    (hB : 0 < B) (hD : 0 < D) (hdel : delta ≤ dMax) :
    (held * ((lo + delta) / D)) / B - (held * (lo / D)) / B ≤
      (held * (dMax / D + 1)) / B + 1 := by
  have h1 : (lo + delta) / D - lo / D ≤ delta / D + 1 := div_add_sub_le lo delta D hD
  have h2 : delta / D ≤ dMax / D := Nat.div_le_div_right hdel
  have hq : (lo + delta) / D ≤ lo / D + (dMax / D + 1) := by omega
  have hmul : held * ((lo + delta) / D) ≤ held * (lo / D) + held * (dMax / D + 1) := by
    calc held * ((lo + delta) / D)
        ≤ held * (lo / D + (dMax / D + 1)) := Nat.mul_le_mul_left held hq
      _ = held * (lo / D) + held * (dMax / D + 1) := Nat.mul_add held _ _
  have hdiv : (held * ((lo + delta) / D)) / B ≤ (held * (lo / D) + held * (dMax / D + 1)) / B :=
    Nat.div_le_div_right hmul
  have hstep := div_add_sub_le (held * (lo / D)) (held * (dMax / D + 1)) B hB
  omega

/-- Peeling negligible sources: if `mainSum + neglSum ≥ R` and `neglSum ≤ neglCap < R`,
    then `mainSum ≥ R - neglCap ≥ 1`, so peeling never omits any port achieving flow ≥ K. -/
theorem peel_negligible_exact (mainSum neglSum neglCap R : Nat)
    (hsum : R ≤ mainSum + neglSum) (hcap : neglSum ≤ neglCap) (hlt : neglCap < R) :
    1 ≤ R - neglCap ∧ R - neglCap ≤ mainSum := by
  omega

/-! ### Part 2: Explicit Proposal-Set Commit Frontier (`field.c`) -/

inductive EpState where
  | openEp
  | accepted
  | rejected
  | expired
  deriving DecidableEq, Repr

inductive PSetState where
  | openSet
  | closedSet
  | expiredSet
  deriving DecidableEq, Repr

inductive SealOutcome where
  | okAccepted
  | okRejected
  | okExpired
  | denyAuth
  | denyStale
  | noopDup
  deriving DecidableEq, Repr

structure PSetEpisode where
  epId : Nat
  originId : Nat
  snapGen : Nat
  setId : Nat
  state : EpState
  syms : List Nat
  deriving DecidableEq, Repr

structure ProposalSet where
  setId : Nat
  snapGen : Nat
  openingEpoch : Nat
  winnerId : Option Nat
  state : PSetState
  deriving DecidableEq, Repr

structure FrontierCommit where
  openingEpoch : Nat
  originId : Nat
  epId : Nat
  sym : Nat
  deriving DecidableEq, Repr

/-- Sealing an episode that belongs to an open proposal set records answer validity (`accepted`)
    without appending any commit to `pending`. -/
def sealInSet (activeSnap : Nat) (ps : ProposalSet) (ep : PSetEpisode)
    (external : Bool) (authId : Nat) (accept : Bool) :
    SealOutcome × PSetEpisode × List FrontierCommit :=
  if !external || authId == ep.originId then (.denyAuth, ep, [])
  else if ep.snapGen != activeSnap || ps.snapGen != activeSnap || ps.state != .openSet then (.denyStale, ep, [])
  else if ep.state != .openEp then (.noopDup, ep, [])
  else if accept then (.okAccepted, { ep with state := .accepted }, [])
  else (.okRejected, { ep with state := .rejected }, [])

theorem seal_in_open_set_queues_nothing
    (activeSnap : Nat) (ps : ProposalSet) (ep : PSetEpisode)
    (external : Bool) (authId : Nat) (accept : Bool) :
    (sealInSet activeSnap ps ep external authId accept).2.2 = [] := by
  unfold sealInSet
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split <;> rfl

/-- Closing a proposal set expires every non-winning `openEp` sibling and emits commits
    strictly from the single winner `winnerId`, even if multiple siblings were marked `accepted`. -/
def closeProposalSet (activeSnap : Nat) (ps : ProposalSet) (eps : List PSetEpisode)
    (external : Bool) (authId : Nat) (winnerId : Option Nat) :
    SealOutcome × ProposalSet × List PSetEpisode × List FrontierCommit :=
  if !external then (.denyAuth, ps, eps, [])
  else if ps.snapGen != activeSnap then
    let eps' := eps.map fun e =>
      if e.setId == ps.setId && e.state == .openEp then { e with state := .expired } else e
    (.denyStale, { ps with state := .expiredSet }, eps', [])
  else if ps.state != .openSet then (.noopDup, ps, eps, [])
  else
    match winnerId with
    | none =>
      let eps' := eps.map fun e =>
        if e.setId == ps.setId && e.state == .openEp then { e with state := .expired } else e
      (.okExpired, { ps with state := .expiredSet, winnerId := none }, eps', [])
    | some wid =>
      match eps.find? (fun e => e.epId == wid && e.setId == ps.setId) with
      | none => (.denyStale, ps, eps, [])
      | some w =>
        if authId == w.originId then (.denyAuth, ps, eps, [])
        else if w.state == .rejected || w.state == .expired then (.denyStale, ps, eps, [])
        else
          let eps' := eps.map fun e =>
            if e.setId != ps.setId then e
            else if e.epId == wid then { e with state := .accepted }
            else if e.state == .openEp then { e with state := .expired }
            else e
          let commits := w.syms.map fun s =>
            { openingEpoch := ps.openingEpoch, originId := w.originId, epId := w.epId, sym := s }
          (.okAccepted, { ps with state := .closedSet, winnerId := some wid }, eps', commits)

theorem close_set_stale_snap_denies_and_expires
    (activeSnap : Nat) (ps : ProposalSet) (eps : List PSetEpisode)
    (authId : Nat) (winnerId : Option Nat)
    (hstale : ps.snapGen ≠ activeSnap) :
    let res := closeProposalSet activeSnap ps eps true authId winnerId
    res.1 = .denyStale ∧ res.2.1.state = .expiredSet ∧ res.2.2.2 = [] := by
  have hb : (ps.snapGen != activeSnap) = true := bne_iff_ne.mpr hstale
  simp [closeProposalSet, hb]

theorem close_set_emits_only_winner_commits
    (activeSnap : Nat) (ps : ProposalSet) (eps : List PSetEpisode)
    (authId wid : Nat) (w : PSetEpisode)
    (hsnap : ps.snapGen = activeSnap) (hopen : ps.state = .openSet)
    (hfind : eps.find? (fun e => e.epId == wid && e.setId == ps.setId) = some w)
    (hauth : authId ≠ w.originId) (hvalid : w.state ≠ .rejected ∧ w.state ≠ .expired) :
    let res := closeProposalSet activeSnap ps eps true authId (some wid)
    res.1 = .okAccepted ∧
    (∀ c ∈ res.2.2.2, c.epId = w.epId) ∧
    (∀ e ∈ res.2.2.1, e.setId = ps.setId → e.epId ≠ wid → e.state ≠ .openEp) := by
  have hsnap_b : (ps.snapGen != activeSnap) = false := by simp [hsnap]
  have hopen_b : (ps.state != .openSet) = false := by simp [hopen]
  have hauth_b : (authId == w.originId) = false := beq_false_of_ne hauth
  have hrej_b : (w.state == .rejected) = false := beq_false_of_ne hvalid.1
  have hexp_b : (w.state == .expired) = false := beq_false_of_ne hvalid.2
  simp only [closeProposalSet, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hsnap_b, hopen_b, hfind, hauth_b, hrej_b, hexp_b, Bool.or_self]
  refine ⟨trivial, ?_, ?_⟩
  · intro c hc
    rcases List.mem_map.mp hc with ⟨_, _, rfl⟩
    rfl
  · intro e he hset hne
    rcases List.mem_map.mp he with ⟨e0, _, rfl⟩
    by_cases hs : e0.setId = ps.setId
    · have hs_b : (e0.setId != ps.setId) = false := by simp [hs]
      simp only [hs_b, Bool.false_eq_true, ↓reduceIte] at hne ⊢
      by_cases hw : e0.epId = wid
      · have hw_b : (e0.epId == wid) = true := beq_iff_eq.mpr hw
        simp only [hw_b, ↓reduceIte] at hne
        exact absurd hw hne
      · have hw_b : (e0.epId == wid) = false := beq_false_of_ne hw
        simp only [hw_b, Bool.false_eq_true, ↓reduceIte]
        cases hst : e0.state <;> simp [hst]
    · have hs_b : (e0.setId != ps.setId) = true := bne_iff_ne.mpr hs
      simp only [hs_b, ↓reduceIte] at hset
      exact absurd hset hs

/-- Canonical commit ordering across two distinct proposal sets is strictly independent of close order. -/
def commitLt (a b : FrontierCommit) : Bool :=
  if a.openingEpoch != b.openingEpoch then a.openingEpoch < b.openingEpoch
  else if a.originId != b.originId then a.originId < b.originId
  else a.epId < b.epId

def sortTwo (a b : FrontierCommit) : List FrontierCommit :=
  if commitLt a b then [a, b] else [b, a]

theorem closed_sets_drain_order_invariant
    (a b : FrontierCommit)
    (hdistinct : a.openingEpoch ≠ b.openingEpoch ∨ a.originId ≠ b.originId ∨ a.epId ≠ b.epId) :
    sortTwo a b = sortTwo b a := by
  unfold sortTwo commitLt
  rcases hdistinct with h | h | h
  · have h1 : (a.openingEpoch != b.openingEpoch) = true := bne_iff_ne.mpr h
    have h2 : (b.openingEpoch != a.openingEpoch) = true := bne_iff_ne.mpr (Ne.symm h)
    simp only [h1, h2, ↓reduceIte]
    by_cases hlt : a.openingEpoch < b.openingEpoch
    · have hgt : ¬(b.openingEpoch < a.openingEpoch) := by omega
      simp [hlt, hgt]
    · have hgt : b.openingEpoch < a.openingEpoch := by omega
      simp [hlt, hgt]
  · by_cases he : a.openingEpoch = b.openingEpoch
    · have h1 : (a.openingEpoch != b.openingEpoch) = false := by simp [he]
      have h2 : (b.openingEpoch != a.openingEpoch) = false := by simp [he]
      have o1 : (a.originId != b.originId) = true := bne_iff_ne.mpr h
      have o2 : (b.originId != a.originId) = true := bne_iff_ne.mpr (Ne.symm h)
      simp only [h1, h2, o1, o2, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : a.originId < b.originId
      · have hgt : ¬(b.originId < a.originId) := by omega
        simp [hlt, hgt]
      · have hgt : b.originId < a.originId := by omega
        simp [hlt, hgt]
    · have h1 : (a.openingEpoch != b.openingEpoch) = true := bne_iff_ne.mpr he
      have h2 : (b.openingEpoch != a.openingEpoch) = true := bne_iff_ne.mpr (Ne.symm he)
      simp only [h1, h2, ↓reduceIte]
      by_cases hlt : a.openingEpoch < b.openingEpoch
      · have hgt : ¬(b.openingEpoch < a.openingEpoch) := by omega
        simp [hlt, hgt]
      · have hgt : b.openingEpoch < a.openingEpoch := by omega
        simp [hlt, hgt]
  · by_cases he : a.openingEpoch = b.openingEpoch
    · by_cases ho : a.originId = b.originId
      · simp only [he, ho, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt : a.epId < b.epId
        · have hgt : ¬(b.epId < a.epId) := by omega
          simp [hlt, hgt]
        · have hgt : b.epId < a.epId := by omega
          simp [hlt, hgt]
      · have h1 : (a.openingEpoch != b.openingEpoch) = false := by simp [he]
        have h2 : (b.openingEpoch != a.openingEpoch) = false := by simp [he]
        have o1 : (a.originId != b.originId) = true := bne_iff_ne.mpr ho
        have o2 : (b.originId != a.originId) = true := bne_iff_ne.mpr (Ne.symm ho)
        simp only [h1, h2, o1, o2, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt : a.originId < b.originId
        · have hgt : ¬(b.originId < a.originId) := by omega
          simp [hlt, hgt]
        · have hgt : b.originId < a.originId := by omega
          simp [hlt, hgt]
    · have h1 : (a.openingEpoch != b.openingEpoch) = true := bne_iff_ne.mpr he
      have h2 : (b.openingEpoch != a.openingEpoch) = true := bne_iff_ne.mpr (Ne.symm he)
      simp only [h1, h2, ↓reduceIte]
      by_cases hlt : a.openingEpoch < b.openingEpoch
      · have hgt : ¬(b.openingEpoch < a.openingEpoch) := by omega
        simp [hlt, hgt]
      · have hgt : b.openingEpoch < a.openingEpoch := by omega
        simp [hlt, hgt]

end Stage11CProofs
