# The receiving prior's move is a candidate, certified by the receiving comparison

Refs #73 #62. October 10. Design; acceptance fixed before code. Follows the
[online-learning record](2026-10-10_ONLINE_LEARNING_OF_A_RINGS_SECTION_WORD_ON_ITS_LOCATED_FIELD.md)
§11–§14 and the [prior carry's design](2026-10-04_THE_RECEIVING_PRIOR_IS_CARRIED_BESIDE_ITS_GRAM_AND_MOVES_TO_THE_CODES_CELL.md).

## 1. The defect, measured

[measured] The online-learning record (§11, §13) read one deposit's stages apart on the acoustic
consumer's field.
- The certified descent raises the receiving map's entries to one lattice unit.
- The receiving prior's move then multiplies the map's value by `x = 2^(k − k′)`, with `x = 1/2` at
  every move measured. That carries the entries below the `2^(−7)` lattice, so the forward read,
  which takes `W` alone, reads zero, while the carry retains the value.
- The move's ledger `W_f + r_f + e_f = x (W_s + r_s) + e_s` is exact.

[definition] What the owners say (`NormalLaw::moved_prior`; the prior carry's design §3, §7;
`HNN/PriorMove.lean`, items 3 and 5):
- the move is an **actual amplitude change** of the map the law located, not a re-representation;
- it runs **after** `certify_steps`, so only the moved chart's bound `‖1 − X̂′H′‖∞` is certified;
- the carried quadratic (the located pair `(A₀, A₁, S)`) is a class-only model of the prequential
  code. It is not a certificate for the actual receiving comparison at its grain, with its phase and
  its released tail.

## 2. The change

[definition; agent-inferred] **The move is formed as a private, atomic candidate and committed only
under a receiving-comparison certificate.** In one deposit at the port (`Reference::deposit`):
1. **Two successors** from the same staged deposit, the same certified steps and the same carry.
   - **Held:** the stepped successor whose receiving priors read their window's terms (the pair's
     `A₀`, `S`) but do not move. It is the descent committed, the prior unmoved.
   - **Moved:** the candidate, the held successor with each located prior moved to its member, as
     `moved_prior` moves it today.
2. **The certificate.** The arrived targets, the deposit's own compared window, are re-read at both
   successors by the existing re-read (`Arrived::code_length`), each with its own charts and released
   tails. [agent-inferred] Its two parts:
   - `L`, the class code under the receiver's population (ruling A). It is what the ledger reads
     and what the receiver perceives.
   - `X`, the exact phase excess `Σ_j ½ Δ_j²` of the re-read faces against the arrived target
     phases (`HolonRatio::compare`). The arrived operand therefore keeps its target phases, set at
     the compare that produced them: bounded (one per target), counted in its bits, and written and
     read with it.
   - The move commits iff the admission's own rule admits it (`continuation::decide`, the producing
     side the held successor):
     - `upper(L_moved) < lower(L_held)` and `X_moved ≤ X_held`; or
     - the reading-identity witness on the two ratios (equal faces at every station), with
       `X_moved < X_held`.
   - Otherwise the held successor commits. Its prior reading names the reason, a new
     `PriorHeld::Comparison`, and the deposit's reading carries both re-reads and the refusal.
   - A deposit with no prior move reads once, as today.
3. **Atomicity.** Either successor's reads, charts and tails are kept whole; nothing of the
   unchosen one leaks. A refusal of either re-read refuses the deposit as today, and the resident is
   unchanged.

**Not done:**
- moving only the Gram;
- freezing the prior to pass a fixture;
- raising any precision;
- borrowing the contact-only finite-decrease admission unchanged.

A source or contrast law, which carries no pair, is untouched.

## 3. Acceptance

- **P1, the receiving tests.** Every existing receiving, prior-carry and constitution test passes.
  Where a fixture's prior move is now held, its typed hold is reported, and the fixture's assertion
  is stated anew from its own law: no test is loosened silently.
- **P2, the field's readout survives where the move does not certify.** On the online consumer's
  field (frame `[7, 2]`, cell-only receiver, §11), at every deposit whose located member differs from
  the prior in force:
  - the decision (`moved` or `held: Comparison`), both re-reads, and `R`'s nonzero entries are
    reported;
  - where it holds, `R`'s readout is not zeroed by the prior.
- **P3, the acoustic learning.** §10's online test (both openings, both frames, both letter
  families) is read again. Its C1, C2″ and C3″ either still hold, or each change is reported by
  cell. The cell-only receiver's C2 (the majority, 12 of 14) is read anew: with `R` no longer zeroed
  by an uncertified move, does the map lift the cycle's position at all? Reported as measured.
- **P4, ledger and atomicity.**
  - The committed successor's ledger is exact: the held one's `W + r + e` is the descent's, and the
    moved one's is §11's.
  - A refused re-read leaves the resident unchanged, which a test checks.
- **The Lean counterpart.** The decision is the finite-decrease admission, already proved for any
  enclosed code (`HNN/FiniteDecrease.admission_sound`, `equal_endpoints_need_the_witness`), so no new
  inequality is owed. [agent-inferred] The witness's use for the population code rests on a
  structural fact of the port, not on a new law: the two successors carry the same trees and the same
  population likelihoods (they differ only by the priors' moves), so equal faces at every station give
  equal population codes.

## 4a. The owners, as built

- `Constitution::deposited_within_holding_priors`, the holding pass. It shares every law of
  `deposited_within`, which still forms the moved candidate unchanged, and differs only at the
  located prior: the pair reads its window's terms and locates its member (`LocatedPrior::member`),
  and nothing moves.
- `PriorHeld::Comparison`, `PriorCertificate`, and `DepositReading::{prior_certificate, prior_moved}`.
- `Reference::deposit`: both passes and both re-reads, each with private charts, and the decision.
  Each successor's reads, charts and tails are kept whole, and the unchosen one is dropped.
- **The deposit's own window, bound by identity** (Codex's review of `42a2ec92`). The arrived operand
  keeps the staged handle its compare produced (`Arrived::staged`). A deposit whose handle a later
  compare has replaced is refused typed (`HnnError::ReplacedComparison`) before any candidate is formed,
  so "compare A, compare B, deposit A" can no longer certify A on B's window. The arrived operand is
  still the one bounded operand, kept after the deposit for the collapse; no history is added. After a
  restore the handle is `None`, since a restore admits no open staged handle.
- The arrived operand keeps its target phases (`Arrived::anchors`), read from the compare's ratio.
  The resident passage moves to format version 3, and a version 2 passage is refused, not upgraded.
- Atlas: `hnn.receiving-prior-certificate` (new); `hnn.resident-passage` (version 3).
- **Scope: the host reference port only** (Codex's review of `42a2ec92`). The CUDA port
  (`holonics-cuda`) and every direct consumer of `Constitution::deposited_within` (tests, the
  contact-only cut) still form the move unconditionally: the constitution's moving pass is unchanged.
  The certificate is therefore a property of `Reference::deposit`, not of every HNN realization. The
  device port's parity with it is owed (#76), and a direct constitution consumer that admits a located
  prior must certify at its own comparison or say it does not.
- **P4's re-read refusal is source-reviewed, not measured.** The two re-reads run before anything is
  published, with private charts, and a refusal returns before the ledger, tally, charts, staged handle
  or constitution change. This series has no test that makes a late re-read refuse, so the atomicity
  under such a refusal is a reading of the source (Codex's review), not a measurement.

## 4. Order and scope

- This follows the queued online-learning candidate (`e0d0c499`) and does not enter it.
- It changes the receiving law's deposit, which every field with a receiving map runs. Its source
  goes to review before build, and its measurement is a developer read until the queue validates it.

## 5. Measured (developer reads, not claim-bearing)

[measured] ([receipt](receipts/2026-10-10-prior-certificate/P1_P2_FIRST_READS.v1.json); uncommitted source
after `099b1d22`; the common lease per unit.)
- **Build:** the crate's library and tests compiled on the first read.
- **P1.**
  - `lib receiving` passed 38 of 38, with the map-stages test restated (below).
  - `lib prior_carry` passed 9 of 9. Its port test, the located chain exposed window by window,
    still moves its prior off the founding under the certificate.
  - `lib hnn::tests::constitution` passed 40 of 41 on the first read. `the_budgeted_carry_accounts_for_every_update`
    asserted a committed move on its 4-deposit port run, and the move is now held there. Its ledger
    assertions passed. The final assertion is restated from its own law: the run reads at least one
    certificate, and the ledger reads the committed successor's updates. Read again, 41 of 41
    ([receipt](receipts/2026-10-10-prior-certificate/P1_P3_GATE.v1.json)).
- **P2 and P4 on the online consumer's field** (frame `[7, 2]`, the cell-only receiver; 108 deposits
  at cells 12–119 whose located member differed from the prior in force):
  - **Held: 100.** The refusals were 58 `CodeWorse`, 27 `PhaseWorse` and 15 `Unchanged`. At each,
    the published constitution is exactly the holding pass's, and the held map, carry and tail are
    exactly the descent's (asserted). Where the move is held, no move zeroes the readout.
  - **Admitted: 8.** One `Classical` at cell 12 (`k` 0→1). Seven `Phase`, at cells 91, 92, 94, 98,
    99, 105 and 119 (`k` 1→2→…→8 with one held step). At each, the published constitution is
    exactly the moving pass's, and the move's ledger holds entry by entry (asserted).
  - **What the phase admissions read.** At every phase admission the two population codes are equal
    (the witness holds), and the moved candidate's exact phase excess is lower. Each admitted move
    shrinks the map, and from cell 99 on the moved candidate's `W` has no nonzero entry, with
    excess `X = 0`. At cell 99, for example, `X_held = 1292769/2^35` and `X_moved = 0`.
    [inferred from these readings, not separately measured] On this field the map's phase rows only
    open a gap against the target phases, which the ring's own clock already places. The class code
    at the grain does not depend on the scale the move changes, so the comparison prefers the smaller
    map. The readout zero from cell 99 on is certified by the
    receiving comparison, not left by an uncertified move. It is also the measurement that the
    receiving map on the period-2 ring lifts nothing the comparison reads of the cycle's position
    (O1, O2).
- **P3, the acoustic learning** ([receipt](receipts/2026-10-10-prior-certificate/P1_P3_GATE.v1.json);
  11 of 11). The before-reads are the D2 run's lines, from the same learner source.
  - C1, C2″ and the charged C3″ still hold at both openings and both frames (the test's assertions).
  - The positions are unchanged in all eight arms: cell-only 12 of 14, clocked 14 of 14.
  - Each arm's population code moved by less than one bit. It rose at opening 120 (both frames,
    both receivers) and at opening 123 on `[7, 2]`. It fell at opening 123 on `[9, 2]`, for both
    receivers. The receipt's lines give each enclosure exactly.
  - **The cell-only receiver's C2, read anew.** No uncertified move zeroes its map now, and it still
    continues 12 of 14. The map does not lift the cycle's position, which agrees with P2's reading
    that the comparison prefers the smaller map on this field.
- **Gate 1** passed: check, guard lints, guard doctests.
- **Runs:** warm build 1 of 1, then every unit within its bound. Wall times and peak resident sets
  are in the receipts' BOUNDED lines. No unit was relaunched, and no bound was raised.

## 6. What the certificate does not establish

[project-postulate, from the alignment Codex relayed on October 10: learning belongs to the continuing system]
The certificate is a deposition law for one deposit:
- the move commits only where the re-read of that deposit's own compared window is no worse;
- it is not a measurement of learning capacity;
- a held move, an admitted move or a lower code on the window says nothing by itself about later adaptation.

Later adaptation is read only through the retained constitution's actual effect, under the same declared
comparison and exact accounting, on:
- later perception;
- navigation;
- release;
- subsequent deposition.

Here that reading is P3, and it is unchanged: the cell-only receiver continues 12 of 14 and the clocked
receiver 14 of 14, with each population code within one bit of its earlier value (§5). The certificate removes
an uncertified amplitude change from the deposit law. It does not make the receiving map carry the cycle's
position.

## 8. The binding repair, read

[measured] ([receipt](receipts/2026-10-10-prior-certificate/P5_BINDING_REPAIR.v1.json); developer reads, not
claim-bearing.)
- `lib hnn::tests::port` passed, with the adapted handle test. Compare A, compare B, deposit A is
  refused typed (`ReplacedComparison`), both before and after B publishes, with the constitution and
  the ledger unchanged.
- `lib hnn::tests::constitution` passed, with the prior-moving regression. On the chain, at the first
  staged deposit whose moving pass moves the located prior, a second compare makes that deposit
  refuse typed, with nothing moved, and the second deposits.
- `lib receiving` and `lib prior_carry` passed. Gate 1 passed.
- `lib hnn::reference`: 7 passed and 1 failed. The failure is
  `continuation::reached_contact_storage_reacts_together_and_reenters_on_actual_support`, which asserts
  a nonzero `Factor(0)` movement at `continuation.rs:462`. It does not pass through `Reference::deposit`.
- **Retracted the same day** (Codex's provenance question). The receipt's "e0 baseline" did not run the
  `e0d0c499` source. It compiled nothing (`Finished` in 0.03 s), and it executed the same unit binary
  as the repaired source, `holonics-4ca36bb3d7db439e`, with 1209 tests. A target directory shared by
  several worktrees treated the other worktree's crate as fresh. So "it fails identically at the
  unchanged tested source" is unproven and withdrawn: the failure is measured only on this series'
  source.
  - This was a scratch-isolation error. Every read from here on uses one target directory per worktree,
    with the crate's own `Compiling` line and binary checked in each log.
  - The units after the fresh `Compiling holonics` of this series in the same chain (port, constitution,
    receiving, prior carry, gate) ran this series' binary. They are read again in isolation.

## 9. Native acceptance at `393e6096`

[measured] The sole validation queue ran the repaired source from a whole-tree immutable archive with a
disjoint target ([publication note](receipts/2026-10-10-prior-certificate/native-393-v1/PUBLICATION.md)).
- **Passed:** gate (63 doctests), port 17, constitution 42, receiving 38, prior carry 9.
- The binding refusals and the certificate's readout (108 candidate moves: 100 held, 8 admitted) are
  confirmed.
- **The continuation failure** fails on this source and, in an isolated baseline, on the unchanged
  `e0d0c499`. It is preserved, not waived, and the retraction of §8 stands for the shared-target run alone.
- **Not claimed:**
  - the certificate as a measure of learning capacity (§6);
  - CUDA parity or a measured late re-read refusal;
  - strict all-target Clippy.


## 10. The card's deposit carries the admission (October 11, #76)

[definition; agent-inferred] **One owner for every realization** (`hnn::reference::arrived`, at
`a311b09ab`). §4a scoped the certificate to the host port. The CUDA port now publishes through the
same owners, and no port can commit a moved candidate unadmitted:
- `ArrivedComparison` holds the compared window (the pending ratio, the targets, the target phases and
  the staged handle). It binds a deposit to its own window (`ReplacedComparison`), reads the window at
  a constitution from the faces a realization executed (the population code `L` and the Holon ratio
  with its excess `X`), and counts its bits, anchors included. The host's and the card's `Arrived` both
  hold it, so their state bits count the same anchors.
- `Successors::of` is the checked publication: the issuer and the producer are admitted by
  `Constitution::published`, which is now crate-private, and the held successor is formed only where a
  prior moved. `Successors::admitted` re-reads both through the caller's realization, decides with
  `continuation::decide`, and attaches the certificate whichever branch wins.
- The card re-reads both successors on its own word, chart store and tree mirror:
  - the mirror moves once, and both successors are checked to carry the same tree;
  - each successor's loci are published on the card;
  - the store is restored to the predecessor's charts before the second read, and to the admitted
    successor's charts after it;
  - the normal-law mirror reads the admitted successor;
  - any refusal restores every mirror.
- A deposit whose window a later compare replaced is refused at the card's entry, before any successor
  is formed (`a_replaced_comparison_is_refused_on_the_card_as_the_reference`).

[measured] ([receipts](receipts/2026-10-11-cuda-prior/RECEIPT.md))
- **At the base `39c175222`:** 31 passed and 13 failed, with the first differences in the
  [table](receipts/2026-10-11-cuda-prior/base_first_differences.tsv). Codex's decoding stands:
  - seven deposits published the wrong successor (the card committed the moved candidate where the
    host's certificate held the prior), and their bits differ as a consequence;
  - three omitted the certificate;
  - three `close_aeon` state bits lacked the 7 bits of the anchors.
- **At `a311b09ab`:** the GPU suite passed 45 of 45, run one test per unit under the lock (the 13
  formerly failing tests and the new one included), with every return compared whole. The host library
  suite passed 1342 tests, and gate 1 passed.
- **The whole-suite read was incomplete.** Its 183 s deadline came from runs whose 13 lockstep tests
  stopped at their first difference, so it projected a shorter workload than a passing suite. That
  read was stopped at its deadline with 13 of 45 passed, and its deadline was not raised. The next
  read changed the partition to one invocation per test. Two units dominate: the pump at 392,775 ms
  and the absorbing reception at 244,992 ms, both read beside the host library suite.

**Not claimed:** the certificate as a measure of learning capacity (§6); a measured late re-read
refusal on either port; a timing of the whole suite in one invocation.
