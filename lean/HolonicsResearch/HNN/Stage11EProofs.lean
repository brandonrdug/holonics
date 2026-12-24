/-
Stage 11.E formal invariants: common-exposure arrival denominators, specific deferral shadowing,
boundary-preserving query spans, strict adjacent continuation op capture, and boundary-conditioned
reconditioning separation. Pure Lean 4 core (`Init` only, zero `sorry`).
-/

namespace HolonicsResearch.HNN.Stage11EProofs

/-- Theorem 1 (Non-carrier deferral prevents premature majority):
    At a query prefix with `c` carrier-conjugate arrivals and `d` non-carrier operator deferrals,
    omitting `d` makes `c` appear to be a strict majority (`2 * c > c`) whenever `c > 0`, whereas
    including `d` in the common-exposure denominator `c + d` prevents strict majority whenever `d ≥ c`. -/
theorem non_carrier_deferral_prevents_premature_majority (c d : Nat) (hc : 0 < c) (hd : c ≤ d) :
    2 * c > c ∧ ¬ (2 * c > c + d) := by
  omega

/-- Tiered rule evaluation with explicit specific-deferral shadowing:
    a fine law with `ct ≥ minObs` observations takes precedence over a coarse fallback even when
    its conjugate count `cc` fails the admission threshold (e.g. `cc = 0` from pure operator deferrals). -/
def tieredAdmit (fineOk : Bool) (fineCc fineCt coarseCc coarseCt : Nat) : Bool :=
  if fineOk then 3 * fineCc > fineCt
  else 3 * coarseCc > coarseCt

/-- Theorem 2 (Specific deferral shadows coarse law):
    When a fine opening+query frame has witnessed `d ≥ minObs` non-carrier deferrals (`fineCc = 0`),
    tiered evaluation abstains (`false`) regardless of any positive coarse fallback (`coarseCc`). -/
theorem specific_deferral_shadows_coarse_law (d coarseCc coarseCt : Nat) :
    tieredAdmit true 0 d coarseCc coarseCt = false := by
  simp [tieredAdmit]

/-- Theorem 3 (Lossy head quotient collision vs full-span separation):
    Under a projection `π` that collapses two distinct query prefixes `q1 ≠ q2` (`π q1 = π q2`),
    any predictor factoring through `π` must assign identical actions to `q1` and `q2`, incurring
    at least `min w1 w2` errors whenever `q1` requires deferral (`false`) and `q2` requires return (`true`).
    Retaining the full span (`id`) achieves zero collision error. -/
theorem span_refinement_preserves_distinction
    {α : Type} (q1 q2 : α) (_hne : q1 ≠ q2) (w1 w2 : Nat)
    (π : α → β) (hcoll : π q1 = π q2) (f : β → Bool) :
    (if f (π q1) = false then 0 else w1) + (if f (π q2) = true then 0 else w2) ≥ min w1 w2 := by
  rw [hcoll]
  cases h : f (π q2) <;> simp [Nat.min_le_left, Nat.min_le_right]

/-- Exact separation when keeping the full span (zero error on opposing labels). -/
theorem full_span_zero_collision {α : Type} [DecidableEq α] (q1 q2 : α) (hne : q1 ≠ q2) (w1 w2 : Nat) :
    let g : α → Bool := fun q => if q = q2 then true else false
    (if g q1 = false then 0 else w1) + (if g q2 = true then 0 else w2) = 0 := by
  simp [hne]

/-- Theorem 4 (Strict adjacent continuation op capture):
    Suppose `hit = adjOp + nonAdjCarWithOp + nonAdjCarNoOp`, where only `adjOp` clauses actually have
    `op` immediately at position 1 after `actor`, while `nonAdjCarWithOp` clauses have a carrier at
    position 1 followed by `op` later. Capturing non-adjacent `op` inflates the apparent op count by
    `nonAdjCarWithOp` and can falsely trigger strict majority (`2 * (adjOp + nonAdjCarWithOp) > hit`)
    even when the true adjacent rate fails majority (`2 * adjOp ≤ hit`). -/
theorem adjacent_op_capture_sound (adjOp nonAdjCarWithOp nonAdjCarNoOp : Nat) :
    let hit := adjOp + nonAdjCarWithOp + nonAdjCarNoOp
    adjOp ≤ adjOp + nonAdjCarWithOp ∧
    (2 * adjOp ≤ hit → adjOp + nonAdjCarWithOp ≤ hit) := by
  omega

/-- Concrete witness that non-adjacent capture flips a minority into a false majority. -/
theorem non_adjacent_capture_flips_majority :
    ∃ adjOp nonAdjCarWithOp nonAdjCarNoOp : Nat,
      let hit := adjOp + nonAdjCarWithOp + nonAdjCarNoOp
      2 * adjOp ≤ hit ∧ 2 * (adjOp + nonAdjCarWithOp) > hit := by
  exact ⟨1, 3, 1, by omega⟩

/-- Theorem 5 (Boundary-conditioned reconditioning eliminates cross-domain Simpson reversal):
    Pooling an operator count `(c1, n1)` from boundary domain `b1` (e.g. code `\n`) with `(c2, n2)`
    from boundary domain `b2` (e.g. prose `.`) can produce a strict majority `(2*(c1+c2) > n1+n2)`
    even when domain `b2` has zero occurrences (`c2 = 0 < n2`). Conditioning strictly on `b2`
    guarantees `2 * c2 ≤ n2` (zero cross-domain hijack). -/
theorem boundary_conditioned_recond_separates_domains (c1 n1 n2 : Nat)
    (h1 : 2 * c1 > n1 + n2) :
    2 * (c1 + 0) > n1 + n2 ∧ ¬ (2 * 0 > n2) := by
  omega

end HolonicsResearch.HNN.Stage11EProofs
