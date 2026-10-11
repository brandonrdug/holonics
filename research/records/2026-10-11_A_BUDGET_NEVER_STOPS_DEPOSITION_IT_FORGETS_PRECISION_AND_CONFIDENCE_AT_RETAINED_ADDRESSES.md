# A budget never stops deposition: it forgets precision, then confidence at retained addresses

Refs #73 #63 #62. October 11. Join L1 of the
[library endgame](2026-10-11_THE_LIBRARY_ENDGAME_ONE_CATEGORY_OF_HOLONS_ONE_MOTION_AND_NOTHING_FROZEN.md)
(§4 F1, F2, F7; §6 L1). Grades follow [the epistemic grades](../../docs/canon/EPISTEMIC_GRADES.md).
Source at `8021fbfbb` plus this branch (`claude/never-frozen-20261011`).

[project-postulate] Brandon, October 11: "we actively want the models to learn from failure and
**never** be frozen"; October 9: learning "can be lost (masked or erased)". His October 11 lens,
relayed while this pass ran ("the compressions are dormant in relevant modes and navigation is also
a matter of between compression configurations. this is like tolerance again"), names the modal,
tolerance-gated re-representation that this pass does **not** build (§7).

## 1. What was frozen, and what this pass does with it

- **F1, the budget stop.** At `8021fbfbb` a deposit whose successor exceeded `B_Θ` set
  `Resident::stop`, after which no deposit was admitted (`HnnError::DepositsStopped`), the remount
  refused the resident, and the exposure drivers discarded every later deposit. **Retired** by
  explicit deletion: `BudgetStop`, `Resident::stop`, `Resident::stopped`,
  `ExposedResident::stopped`, `HnnError::DepositsStopped`, the remount refusal in
  `reference/passage.rs`, the interaction check in `reference/interaction.rs`, the exposure driver's
  stop branch, and the same in the device port (`holonics-cuda`). `Exposure::stop` is replaced by
  `Exposure::refused` (`BudgetRefusal`, one per refused deposit).
- **F2, the Gram only accumulates.** Answered **only under budget pressure**: a deposit past
  `B_Θ` forgets confidence (§3). No continuous leak is built (§7).
- **F7, only channels rebase.** Unchanged: ring loci still refuse `Constitution::rebased`, for the
  reason its owner states (their lattice is read outside the deposit).

## 2. Precision forgetting

[definition; agent-inferred] A locus's carried remainders lose their precision below the fine
lattice `2^(−L−k)ℤ` of the clock the forgetting advances the locus to (`k = k_(m+1)`, the
Elias-gamma precision): `r = P·2^(−L−k) + e`, `P` the nearest point (ties upward) clamped to
`P ≤ 2^(k−1) − 1` so the remainder stays in `[−u/2, u/2)`; `P·2^(−L−k)` is carried and `e` released,
exactly (`Carry::released_below`). Gamma-carried remainders already lie on that lattice and are
left; it is the physical contact carriers' exact coarse remainders (`carried_entry`) that hold
precision below it.

- No entry moves, so no present reading moves.
- The one bound claimed: at a normal-law **map** carry, under the **same** next update `Δ`, the next
  applied coordinate differs by at most one lattice unit (the carry's floor form,
  `HNN/LatticeDeposit.step_coordinate_eq_floor`).
- A released **Gram** carry changes the next `H′`, `X̂`, unit step and certified `η`, and a released
  factor carry its family's next step, so the next update is not bounded by that lemma. Its change is
  read on the deposit that took it (`DepositReading::answer_change`); its receiving propagation is
  uncertified, and the changed-update trajectory bound is open (the `HNN/LatticeDeposit` header's
  counterfactual chain, #62).

## 3. Confidence forgetting at retained addresses

[definition; agent-inferred] A normal law's feature coordinates are the addresses of its port (a
source class, a quadrature of the receiving ring's anchor, a coordinate of the element's state); the
evidence that reached an address is its row of the actual carried Gram.
`NormalLaw::confidence_forgotten(F)` returns the rows and columns of `F` to the prior `2^k I`
exactly, releases what they held (`H_ij − (H₀)_ij + r_H,ij`, exact, by entry), and moves nothing else:

```text
H′ = H_KK ⊕ 2^k I_F        K the kept addresses, F the forgotten (closed under a paired port's pairing)
W′ = W,  r_W′ = r_W        the address keeps its place and its column of W
```

- **Positivity on the actual Gram** [proved-derived; runtime-certified]. `H′` is a principal block
  of `H` beside the prior, so `H ≻ 0 ⇒ H′ ≻ 0`, with no assumption that `H − H₀ ⪰ 0` and no entrywise
  rounding. Codex's falsifier of an entrywise floor: `H₀ = I`, excess `ffᵀ`, `f = (1, −1)` gives
  `H = [[2, −1], [−1, 2]]`, and `H₀ + ⌊(H − H₀)/2⌋ = [[1, −1], [−1, 1]]` is singular (inertia
  `(1, 1, 0)`), while forgetting address 1 gives `[[2, 0], [0, 1]]` (inertia `(2, 0, 0)`). The
  certificate is consumed explicitly: `H′`'s exact inertia must be all positive, or the forgetting
  is refused. The step certificate (`HNN/Normal.certified_normal_step`) needs `H′` positive
  semidefinite and invertible, not `H′ ⪰ H₀`.
- **The chart** is rebuilt and certified on `H′` (`SolvedChart::reduced`) at the rule's lattice for
  the reduced norm, which may be coarser; it is a new executed chart, not a transport of the old one.
- **It is not retention.** Codex's scalar witness (`hnn::tests::forgetting::a_confidence_change_is_reported_by_its_next_step`):
  prior `1`, `W = 0`; `H = 3` and `H = 2` read every present input alike, yet one arrival
  `w = f = g = 1` steps by the chart of `H + 1`: exactly `1/4` at `H = 3`, within the chart's
  certificate of `1/3` at `H = 2`. Lean `Foundation/Standing.one_present_face_two_standings_separated_later`
  bars calling them equal. A forgetting is a declared, adaptive change of future learning.
- **It is not a modal re-representation.** The budget's order (the less evidenced half of a
  support per round, least `H_ii − 2^k` first) is declared, not derived from any receiver. Low
  diagonal evidence is not a mode, a spectral gap or a receiver's silence.
- **A forgotten address is built again from new evidence, not reconstructed**: no decoder or
  residual of the released rows is kept (`a_forgotten_address_is_built_again_from_new_evidence`).

## 4. What a forgetting changes in the next update

Each `Forgetting` reports, per forgotten address, the **diagonal probe** `NormalLaw::probe`: the
unit step's alignment for one unit arrival there, `(X̂′)_ii`. It is a reading, not a bound. Codex's
counterexample (`the_diagonal_probe_does_not_bound_the_move_at_another_address`): `H = [[3, 2], [2, 3]]`
over `H₀ = I`, address 0 forgotten, gives `H′ = diag(1, 3)`. After one arrival `f = e₀`, `g = 1`,
`η = 1`, the map's reads (on its lattice `2^(−4)ℤ`) are `(3/8, −1/4)` held and `(1/2, 0)` forgotten:
the read at `e₀` moves `1/8`, the read at `e₁` moves `1/4`.

The actual change the budget's answer made in the deposit that took it is read entry by entry:
`DepositReading::answer_change`, the published successor's map entries less those the same deposit
reached on the unanswered predecessor (`η′ G X̂′ − η G X̂` with the carry terms), exact. Its read
through a declared receiver is not formed (§7).

**The plasticity floor's hypotheses** (Codex's review): a forgetting raises the next step only on
bounded features and covectors with a nonzero signal; a zero covector has no step and no floor. The
tests read it on unit features and nonzero covectors only.

## 5. The budget's answer

[definition; agent-inferred] `Constitution::deposited_within` (and the held and contact-span
variants, through `Constitution::within_budget`):

1. The deposit is taken as it stands; within `B_Θ` it publishes.
2. Otherwise the loci that grew most are named (`Constitution::grown`), and the **predecessor
   forgets** (`Constitution::forgotten_until`: every retained locus's precision, then confidence
   rounds, the named loci first) until its own bits fall by the overflow. No forgetting moves a
   present reading, so the staged deposit's returns are that predecessor's own, and it is retried
   at the same commit. Repeated while a forgetting remains.
3. Then the **successor forgets** what the deposit itself added.
4. Otherwise `HnnError::ConstitutionBudget` (its message now "after every admitted forgetting"),
   the predecessor kept. The resident discards the staged deposit and takes the next one on its own.

One publication, one commit; `B_Θ` is never raised (lesson 9). The lock's half-turn, a contact's
re-base and the executed source move remain single moves refused past `B_Θ`. The forgetting enters
the constitution only inside a deposit's publication, so THE_MACHINE's guard 11 holds (the
constitution changes only through `deposit` and the collapse); `Constitution::forgotten`, a
forgetting at one locus as its own commit (a deposit staged before it is stale), is a
constitution-level move like `Constitution::rebased`, the tests' reading, and no port method.

## 6. Measured readings

[measured] All on the reference exposure's chain (cut 28 cells, 14 receiving windows), source seed
81, held out `2..4` and `24..28`, `B_Θ = 2749` bits (the unbudgeted run's bits at its second commit).

**At `8021fbfbb`** (reproduced in a scratch worktree at that commit, its exposure test with one
print added): `BudgetStop { bits: 3535, budget: 2749, commit: 2, loci: [Channel(0), SourcePort(0),
ReceivingMap(2), Element(0)] }` at cell 4; deposits 2 of 14 compares; every later window
discarded.

**Now** (`the_exposure_answers_its_budget_by_forgetting_and_never_stops`):

| commit | bits (entries, remainders, solved) | forgetting in the commit |
|---|---|---|
| 0 | 1372 (1193, 0, 179) | |
| 1 | 2274 (2095, 0, 179) | |
| 2 | 2749 (2213, 0, 536) | |
| 3 | 2712 (2397, 70, 245) | predecessor: `SourcePort(0)` confidence at {0} (346 → 216 bits), `Element(0)` at {4} (627 → 512), `Element(0)` at {5} (512 → 437), `SourcePort(0)` at {1} (216 → 139), `Channel(0)` precision (406 → 125); successor: `SourcePort(0)` at {0, 2} (559 → 211) |

The diagonal probes moved, for example, from `3813003/2^23` to `1/2` at the source port's address 0.
Every later window was compared and its deposit taken on its own; each was refused past every
forgetting (cells 6 to 26, eleven refusals, the first at 2960 bits, the rest between 4015 and 4614).

**What grew** (the unbudgeted run, bits by owner): from commit 2 to 3 the source port's chart
`+191` and Gram `+32`, the contact statistics' exact remainders `+304`, the landmark tree `+146`;
from commit 3 to 4 the receiving law's phase statistics `5 → 291`, the tree `331 → 357`. After every
forgetting the unbudgeted commit-4 constitution holds 2950 bits, above `B_Θ`: phase statistics
291, tree 357, population 814 (813 at commit 2), and the declared material (the scratch read of
`Constitution::forgotten_until` with target zero on that constitution, not a test).

**The failed gate, named by its measurement.** Acceptance (a) asked for at least as many further
deposits as passed before the stop (two). One passed. The later deposits are refused because the
receiving locus's **content** (its phase statistics and landmark tree, with the founding
population) grows past `B_Θ` by itself, and no forgetting law reaches content. This is the next
loop's subject (§7), not a reason to raise `B_Θ`.

## 7. Open, by owner and missing term

- **The modal, tolerance-gated re-representation** (Brandon's October 11 lens) is not built. Its
  existing owners for the next pass: `holon::deposition::congruence_diagonalization` (an exact `P`,
  `D` with `PᵀSP = D`: a rational Gram chart, not physical modes, not a gap certificate);
  `holon::restriction::linear::{LinearRestriction, LinearTube}` (an exact section, its residual
  `r = x − σπx`, an exact reopening and the square `(πA − Āπ)x`: the compressed configuration with
  its decoder and residual); Lean `HNN/ModeQuotient`; `receiver::population::dormancy` and the
  species seeds; `receiver::face::{width_over_readings, ReceiverWidth}` and
  `receiver::release::{LawfulOptions, release}` for the receiving-tolerance decision on the actual
  displaced family.
- **The whole-law chart transport** `f′ = Pf`: `W′ = WP⁻¹`, `H′ = PHPᵀ`, `X̂′ = P⁻ᵀX̂P⁻¹`,
  `G′ = GPᵀ`, with the carries, prior, symmetry, phase statistics, moments and decoder and its
  square. Missing term: an arbitrary-`P` `NormalLaw` consumer (a scalar prior and the lattice are
  invariant only under signed permutations). Not built.
- **The receiving read of `answer_change`** through a declared receiver: not formed.
- **Content forgetting** for the receiving locus's phase statistics, landmark tree and population,
  and for the maps: no law. This is §6's blocker.
- **The leak at the locus's clock** (the brief's optional item 4) is not built: a declared rate per
  law is field material, so it enters `Field::describe` (guard 13's one exact code) and the save
  format; it was not clean in this pass.
- **The observer translations** (`word/variation/rebase.rs`, `receiving.rs`'s
  `SourceObserverMaterial::successor`) compare whole laws, so they refuse a successor that forgot
  confidence at the source port (a refusal, not a wrong answer).
- **The device mirror** (`holonics-cuda`, GPU suite only) skips the normal-law parity of a deposit
  that forgot (`NormalMirror::forgotten`); its card-side forgetting is not built (#76).

## 8. Lean obligations (#62)

1. The principal block of an exact Gram `⪰ I` beside the prior is `⪰ I`, so the kept carried block
   stays within one unit of it and `carried_gram_posDef` applies after a confidence forgetting.
2. A precision forgetting releases at most one fine unit per entry at its own clock value, so the
   releases since the founding stay below one unit and the carried Gram within `3/2` units of its
   exact statistic, positive definite under the lattice rule `n·u ≤ 1/(2L_R)`.
3. The changed-update trajectory bound after any forgetting (the counterfactual chain, with a
   Lipschitz bound of the deposit map), owed with `Objects/CommitRebase.commit_chain_residual`.

## 9. Recorded failures checked

- **A refusal answered with a larger limit** (lesson 9): `B_Θ` is never raised; the refusal that
  remains names its content.
- **An uncertified deposition step** (lesson 6): every forgetting's positivity is certified by exact
  inertia and its chart re-certified; the deposit's step is certified on the forgetting
  predecessor.
- **A known-truth fixture became the goal** (lesson 12): the acceptance fixture is the reproduced
  stop, and its failure past the third deposit is reported, not tuned away.
- **A located cause carried unrepaired into a new consumer** (lesson 3): the content growth that
  blocks the fixture is named at its owner (the receiving locus), not worked around.
- **Bits read as progress** (lesson 7): the budget's bits are a resource reading; no claim of
  learning quality is made from them.
- **Programming words for the physics** (lesson 20): the forgetting is stated on the Gram, the map,
  the carries and the addresses of the law's port.

## 10. Tests changed, by name

- Retired with the stop: `hnn::tests::reference::the_exposure_deposits_every_window_until_its_budget_stop_and_runs_to_the_end`
  becomes `the_exposure_answers_its_budget_by_forgetting_and_never_stops`;
  `hnn::tests::constitution::the_budget_refuses_the_successor_and_keeps_the_predecessor` becomes
  `a_deposit_no_forgetting_fits_is_refused_and_the_next_is_taken_on_its_own`;
  `unresolved_contact_material_is_refused_atomically_at_the_existing_budget` becomes
  `unresolved_contact_material_is_released_only_by_a_reported_forgetting_at_the_budget`.
- Amended: `hnn::tests::retention::the_budget_reads_the_residents_retention` (under the carry's
  retention the budget is now answered by precision forgetting at `Channel(0)` and `Channel(1)`,
  775 → 103 and 764 → 50 bits); `guard_fifteen_the_budget_is_refused_never_rounded` (its doc: the
  refusal is past every forgetting); the stop reads removed from `hnn::tests::prior_carry`'s driver,
  `hnn::tests::resonator_deposit` and `holonics-cuda`'s port lockstep.
- New: `hnn::tests::forgetting::{forgetting_confidence_keeps_positivity_where_an_entrywise_floor_fails,
  a_confidence_change_is_reported_by_its_next_step, the_diagonal_probe_does_not_bound_the_move_at_another_address,
  a_forgotten_address_is_built_again_from_new_evidence, a_forgetting_moves_no_present_reading_and_remounts_whole}`
  and `hnn::tests::reference::a_resident_that_forgot_continues_identically_after_a_cold_restore`
  (14 windows, one deposit that forgot, 11 refused, warm and cold identical).
- Pre-existing, unchanged: `hnn::reference::continuation::reached_contact_storage_reacts_together_and_reenters_on_actual_support`
  fails at `continuation.rs:462` at `8021fbfbb` as on this branch (run in a scratch worktree at that
  commit).

## 11. Receipts

[measured] Worktree `.local/wt/never-frozen-20261011`, own target, 5 build jobs, 4 test threads.
- First full test build: 45,006 ms, peak child resident set 2,566,660 KiB (unmeasured before; no
  deadline raised).
- Gate at the base: 60,174 ms, 2,389,348 KiB. Gate on the change: 52,921 ms, 2,397,204 KiB
  (projected from the base, deadline 900,000 ms): check, guard lints and guard doctests all ok.
- First library suite on the change (before the budget tests were rewritten): 479,411 ms wall,
  3,017,008 KiB, 1259 passed and 3 failed (the two budget tests then rewritten, and the pre-existing
  failure above); deadline 900,000 ms.
- Final library suite (after the rewrite): 470,539 ms wall, 2,810,368 KiB, 1266 passed and 1 failed,
  the pre-existing failure above; projected from the first run, deadline 1,500,000 ms.
- Not run, held by the coordinator's exclusive host window: the integration tests
  (`crates/holonics/tests`; cargo stopped after the library's pre-existing failure) and the
  `holonics-cuda` GPU suite. The gate above ran on this committed source.
