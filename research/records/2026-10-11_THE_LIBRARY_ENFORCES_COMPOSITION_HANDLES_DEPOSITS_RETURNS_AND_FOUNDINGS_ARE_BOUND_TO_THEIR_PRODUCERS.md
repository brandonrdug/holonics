# The library enforces composition: handles, deposits, returns and foundings are bound to their producers

**Date.** October 11. **Issues.** #73, #63, #62. **Grade.** Definition, with agent-inferred design choices
marked; every refusal below is an executed test. **Join.** G14 of
[the library endgame](2026-10-11_THE_LIBRARY_ENDGAME_ONE_CATEGORY_OF_HOLONS_ONE_MOTION_AND_NOTHING_FROZEN.md).

## 1. The question

[project-postulate] Brandon, October 5: "why are library conventions not preventing mistakes like this? how are
you not encapsulating around these problems and methods?" Codex's source audits (at `40ef7ef49`, then
`661cb3e4`, `5b780eff` and `9b76b49e` on this branch) found public interfaces that let a caller compose what
the documentation forbids. G14 repairs each at its owner, so the type system or a typed refusal enforces
the composition, and a guard that is not run does not count.

[definition] **The law every repair applies** (the endgame record §3h, Brandon, October 11: "Never the same,
ever"). A resident, a remount, a fork, a deposit's producing material and a comparison are occurrences. An
equality of represented values is never an identity of occurrences. So each consumer that continues, publishes
or composes admits only what its own producer issued, and every other route is named as what it is: a
declared initial state, a declared new founding, a diagnostic, or a counterfactual for a refusal test.

## 2. Handles are scoped to the occurrence that issued them

**Gap.** `MomentId`, `PendingId` and `StagedId` were public tuples of a per-resident `u64`. A handle of one
live resident with the same local counter aliased a slot of another.

**Repair** (`hnn::port`, the issuance every backend shares):
- `Occurrence`: drawn once per mount, remount and fork from one process-wide atomic count; never reused, read
  by no law or receipt. No public constructor.
- The three handle kinds carry `(resident, number)` in private fields. Their only construction is the sealed
  `Issue::at`, which takes a `Token` only the issuer's module builds (Codex's 9b76b49e: a generic bounded by
  `Issued` inherits the supertrait's constructor, so the seal alone did not hide it).
- `Issuer`: `mounted`, `remounted(count)`, `forked`, `next`/`publish`/`issue`, `admit` (refuses
  `ForeignHandle`), `reissued` (a fork re-issues only what its origin issued before the fork),
  `restored(number)` (a remount re-issues the slot it restored), `stage` (a deposit's cut, §3) and
  `descends_from` (a count compared only along one lineage). The host `Resident` and the card's `Mounted`
  each hold one; neither is `Clone`.
- `Resident::fork` is a new occurrence; it is refused while a deposit is staged (Codex's 661cb3e4: a staged
  deposit is its comparing occurrence's); `Resident::fork_unstaged` names the fork that leaves it behind.
- [agent-inferred, from the source] **A remount re-issues; the saved handle is refused.** The passage keeps
  the local count and the moment slot's number, which are counts, not identity. `with_passage` draws a new
  occurrence (`Issuer::remounted`) and re-issues the restored moment (`Issuer::restored`); the caller reads
  it from `Resident::moments()` or `ExecutionPort::read`.
- The endpoint stage (`EndpointStage::staged_before`) keeps its transcript's occurrence with the count: an
  endpoint is received on that occurrence or on a fork of it taken after the stage.

Guards: three `compile_fail` doctests beside `Handle` (the tuple constructor `E0423`, the field literal `E0451`,
the generic supertrait forge).

## 3. A deposit is bound to its producing material and its comparing cut

**Gap.** `Deposit` is `Clone`, `Constitution::deposited` was public, and `deposited_in` compared only the
numeric commit, so a compare's deposit could be applied to another same-shaped constitution at that commit.

**Repair** (`hnn::port::Deposit`, `hnn::constitution`, `hnn::retention`):
- A deposit carries its producer: the material it was computed on, by value (an `Arc` of the constitution),
  and the cut that staged it (`Issuer::stage`, refused for another cut). The producer is provenance, not a
  represented value: deposit equality reads the steps only.
- Every successor law's entry reads `admit_producer`: another commit is `StaleDeposit`, other material is
  `ForeignDeposit`. The budget's retries on a forgetting predecessor are the law's own and do not re-enter it.
- `Constitution::deposited` and `deposited_within` are crate-private, the candidate arithmetic of the roles
  that compare on their own material. The public route is `Constitution::published(deposit, retained,
  issuer)`, which also requires the issuer's cut. The host and the card publish through it.
- [agent-inferred] **The collapse carries a staged deposit by its own law.** A collapse at `close_aeon`
  changes material at the same commit, so `retention::collapse_carrying` performs the collapse and re-binds
  each staged deposit that was computed on the pre-collapse material and reaches only retained loci (Lean
  `HNN/Retention.deposit_descends`). No caller re-binds across material it did not collapse.

## 4. A return is issued by the comparison that owns its Word and read binding

**Gap.** `Word::pull_back` took a covector, a map, a lift and phases independently; a covector of another
comparison of compatible shape passed. `reference::compose` then minted a deposit from a caller-authored
`WordReturn` and receiving steps (Codex's 661cb3e4).

**Repair:**
- `Word::pull_back` and `pull_back_full` are crate-private (`compile_fail,E0624` guard). The public
  comparison return is `ExecutionPort::compare`, whose resident holds the producing Word, map, lift and
  phases.
- A `Comparison` is one issued occurrence (no public constructor; its clones share it) carrying its
  producer: the compared targets, the receiving steps, the covector, the pending read by value (anchor,
  source moment, address, phases, commit), the material by value (shared with the deposit it mints), the
  opening and the compared faces. `Against` is owner-issued (crate-private fields; built only by the
  pending read's combination law, `against` or a device's `against_trees`).
- `WordReturn` is issued by its producing owner (Codex's d8b963a4): crate-private fields read through
  accessors, bound to the very comparison it returns (`Arc` identity). The host binds its own
  `Word::pull_back`; a device backend issues its return with `WordReturn::issued` only for a comparison a
  loan prepared.
- `compose(back, comparison)` takes nothing else (Codex's e742c9f1): the field, material, pending read,
  opening, targets and steps come from the comparison, which owns its producing `Field` by value, so no
  other field reaches the diamond, the support, the current, the step, the rings or the deposition, and it refuses (`Unadmitted`) a return bound to any other comparison
  occurrence (a second comparison of equal values included), an unbound return, or a source covector other
  than the comparison's.
- **The loan** (`ReturnCapability`; Codex's 3454ad18, 4d880915): the port's provided
  `ExecutionPort::compare` mints exactly one per call, bound to the exact pending handle and the full
  encoded target, and moves it to the backend's required `compare_issued`. It is neither `Copy` nor
  `Clone`, and nothing outside `hnn::port` builds it. Every backend's `compare_issued` first reads
  `ReturnCapability::admits(pending)`, before it admits, reads or changes any slot, so a loan minted for
  one pending handle never consumes another's (Codex's 544127d0). `ReturnCapability::prepare` consumes it
  to prepare the one comparison (refused for another target or chart); the comparison carries the request
  into its deposit, and `Issuer::stage` stages a deposit only for a request of its own occurrence, each handle once.
  A comparison the public `compare_phase` issues carries no request: its returns compose, but no resident
  stages their deposit.
- The read-only differential tools stay public and mint nothing staged: `pull_back_continuing` (an unbound
  return), `compose_return` (no deposit).

[definition] **What is enforced, and what is trusted** (Codex's 9a82d5eb read the pin `56e1986dd`;
this states the scope after the `admits` guard and the admitted stage land).
- *Enforced by the library:*
  - a handle, a staged deposit or a return of one resident reaches no other;
  - a deposit publishes only on its own material and commit, under its comparing resident's issuer, once
    per pending handle, and only for a handle that issuer issued (admitted: never an unpublished preview);
  - a return composes only under the comparison occurrence it was bound to, from its covector;
  - a comparison is prepared under a loan only for the loan's target and chart, and every native
    `compare_issued` (the host's and the card's) reads `admits` on the loan's exact handle before it
    admits, reads or changes any slot. Before that guard (at `56e1986dd`) a forwarding port could pass one
    handle's loan with another handle of the same resident and target, and the host would consume the
    second slot and stage it under the first request; the guard closes that path, and its test shows both
    slots, the Current and the material unchanged;
  - a forwarding port cannot omit an owed part of any port return;
  - the host's own route (`Reference::compare_issued`: the loan's handle, issuer admission, the pending
    slot, the kept or re-read Word, `against`, `prepare`, the owned `Word::pull_back`, `compose`, `stage`)
    uses only its own operands.
- *Partial ownership, named:* the comparison core owns clones of the declared field, pending read,
  material, opening, faces and request; it does not own the actual `Word` or its executed `Operands`.
  `prepare` accepts those declared parts from its caller. The native callers pass their own coherent
  parts; the host's compare checks that its deposit's request names its own admitted handle; a declared
  trusted backend's context is trusted, not checked.
- *Reverse checking, named:* `WordReturn::issued` checks that a loan prepared the comparison and that the
  reads are one per target; `compose`'s `binds` checks the comparison's `Arc` identity and that each read's
  gradient is the covector's. No check compares a return's complete reverse with the same-context reverse
  (each read's feature, the opening covector, every element, transit and resonator tick, the conductance
  and the released remainder), so a backend's reverse arithmetic is trusted. The card's backend
  (`holonics-cuda`) is the supported trusted realization, and its parity test is the GPU suite's exact
  host and card lockstep. That grade fails at the base and at the pin, with the same 13 failures (§9),
  so trust declares the authority to stage and asserts no correctness. A checker that verifies a foreign backend's forward, comparison and complete
  reverse against the prepared context, or re-runs the same-context host `Word::pull_back` and compares
  every part, is not built.
- *The authority boundary* (Codex's e742c9f1): implementing `ExecutionPort` gives a backend candidates
  only. Its resident's `Issuer` stages a deposit only when the application declared the backend trusted,
  by name, at mount (`TrustedBackend::declared`, `Issuer::trusted`; on the card, `Resident::trusted` at the
  port's construction); an `Issuer::mounted` issuer stages nothing (`Unadmitted`). The host reference is
  the library's own trusted backend. Arithmetic inside a declared trusted backend is trusted, not checked.
  `holonics-cuda` is the supported trusted realization; its parity test (the GPU suite's exact host and
  card lockstep) is a failed grade inherited from the base (§9), and a checked device certificate is
  future work.
- *What this reaches:* a foreign backend's loans, comparisons and deposits stage only into residents whose
  trusted issuer issued the handle, and the host's resident admits only the handle its own loan names; so
  a foreign backend reaches the host's resident only through the host's own `compare_issued`, which uses
  its own operands.

## 5. A declaration replaces only founding material; a new founding is named

**Gap.** `Constitution::with_ports` on learned material reset the source and receiving `NormalLaw` (Gram,
chart, prior, carries) with no commit, no material work and no held crossing. `with_pair`, `with_transport`
and `with_tree` had the same gap.

**Repair** (`hnn::constitution`):
- `Constitution::at_founding(locus)`: deposit clock zero, no carried remainder, the laws at their founding
  members (a source port's unit prior; a receiving map's declared prior on its carrier, its landmark tree and
  its population at their founding).
- `with_ports`, `with_pair`, `with_transport` and `with_tree` are founding and control declarations,
  refused with `LearnedMaterial { locus }` elsewhere.
- `Constitution::refounded_ports` is the declared new founding (a partial remount with its narrower scope):
  each named locus founded anew whole (clock, carries, statistics, a source port's transport and pair ports,
  a receiving map's tree and population), the commit advanced, and the consumer equation checked before it
  returns: each named locus is `at_founding`. Its reading (`Refounding`) names the loci and their exact bits
  before and after. A ring off the constitution is refused before any index (Codex's 5b780eff).
- A remount restores a saved transport by its own law (`Constitution::continued` → `transported`).
- The exterior attribution diagnostic `PhysicalReceiver::plan_action_with_receiving`, which reads a later
  prospect with an earlier R on a cloned learned material, keeps its route through the crate-private
  `Constitution::attributed_ports`: read there, never published or deposited on (the integration binary
  `native_action_return` found it refused by `with_ports` at `a48b178e3`).
- Tests that need forged material to show a consumer refuses it build it through `#[cfg(test)]`
  counterfactuals (`counterfactual_ports`, `counterfactual_transport`, `Deposit::counterfactual_on`), named
  as such and absent from the library.

## 6. Raw continuation and remount authority are typed

**Gap.** `Word::continuing` accepted an arbitrary clock index and a same-shaped change with replacement
operands; `Reference::mount_carried` accepted a current, a constitution and a carry independently.

**Repair** (`hnn::word`, `hnn::reference`, the card port):
- `Word::continuing` is crate-private, called by the owners that bind producer, material and clock (the
  reception carry, `ContactCut`, the recording). The public declared route is `Word::open_declared` on a
  `DeclaredChange`.
- `mount_carried` takes a `DeclaredCarry`: a declared initial state, a new occurrence. The reached route is
  a saved state's `mount_continued`.
- `EndChange` and `ReceptionCarry` keep public fields as readings; no reached-continuation consumer accepts
  them without its owner.

## 7. Native returns cannot omit their parts

**Gap.** `InteractionReturn` has independent public `Component` fields, so a backend could return `Ok` with
every required part absent.

**Repair** (`hnn::port`): `ingest`, `compare`, `deposit` and `release` return `IngestReturn`,
`CompareReturn`, `DepositReturn` and `ReleaseReturnOf`, whose required parts are plain fields
(`compile_fail,E0063` guard on an omitted deposit). A release emits `Emission::Released(faces)` or the typed
non-emission `Emission::Held { decision, width, unresolved }`, never a successful empty forward. Each has
`interaction()`, its six-component reading for #73. The port's other operations return a
`ValidatedReturn<Op, InteractionReturn<…>>` (`receiver::reception`; Codex's 02fa2fa2): issued only by
`InteractionReturn::issued::<Op>()` against the operation's fixed `Op::REQUIREMENT`, read through `Deref`,
fields private (`compile_fail,E0451`), so a forwarding port can neither omit an owed part nor weaken the
requirement (`RefineOperation`, `LocateKeysOperation`, `CloseAeonOperation`, `DiscardOperation`, owing
`REFINE_RETURN`, `LOCATE_KEYS_RETURN`, `CLOSE_AEON_RETURN` and `DISCARD_RETURN`). The generic exposure
(`expose_continuing<P: ExecutionPort>`) therefore reads present parts by type. The contact cut's returns are
validated against `CONTACT_COMPARISON` and `CONTACT_RETURN`, and the joint step's against its own (the
passive joint step, its pullback and deposit declared absent, passes).

## 8. The Holon law, the release width and the port roles (the holon worker's commits)

- `holon::conformance::check_declared_advance` is the one non-overridable entry that issues a
  `CheckedAdvance` (private fields, not `Clone`, bound to its request); it validates `h > 0` and the input
  and domain shapes before executing, binds the quadratic schemes' external effort to the requested input,
  and reads the loaded quartic against its own step relation and energy. `check_exact_advance` is a named
  narrow diagnostic. `ReferenceHolon::commit` is `commit_balance`, a balance that adopts nothing.
- `ReceiverWidth` is owner-issued only; a caller's assertion is a `DeclaredWidth`, which reaches no
  `Released`. A `Released` claim must equal the owner's width and tolerance.
- `Holon::with_ports` validates each port's kind against its slot (`PortKindMismatch`).
- Scope notes: `HolonLaw::restrict` (static pushforward), `Holon::with_restriction`, `LinearRestriction`'s
  empty face, `JointLaw::reading` (zero-storage specialization), `Word::release` (a completed word's emitted
  exchange, never a receiver's emission authority).

[measured] The worker's adversarial tests (`holon::conformance`, `receiver::release`, `receiver::reception`,
`holon::tests`):
- A plugin ignoring a nonzero input: input `0` passes; input `3` is refused, `ConformanceFailed("the external
  effort is the requested input")` (the honest law's external effort is `[3]`); the staggered chain alike.
- The domain: steps `0` and `−1/2` are `NonpositiveStep`; a state of length 1 is `Shape { "state
  configuration", 2, 1 }`; an input of length 0 is `Shape { "external input efforts", 1, 0 }`; a bond padded
  to 6 ports is `Shape { "step bond ports", 5, 6 }`; the wrapped law's execution counter stays `0` in each.
- A cached genuine `CheckedAdvance` stated for every request (an external-style impl): equal for its own
  request; refused for input `0`, state `(2, −2)` and commit `1`, each at its own term.
- The loaded quartic read against its own relations at `C = diag(1, 2)`, `K = diag(2, 1)`,
  `D = diag(1/4, 1/2)`, `β = 1`, `Y = 2`, `h = 1/2`, `(u, w) = ((1, 1/2), (0, 1/3))`, `e = (1/5, −1/7)`:
  `ω = (−61/55, 11/840)`, `u⁺ = (49/110, 851/1680)`, port effort `e − ω/Y = (83/110, −251/1680)`, energy
  `937/576 → 18543109137281257/18660696529305600`, defect `−1116399525762839/18660696529305600`, residual
  `0`; five forgeries and an ignored input each refused at its own term.
- Release: `declare(0, Point, 2)` and `declare(0, Point, 0)` are `WitnessOutsideReading`; at width `1` and
  tolerance `1` the claims `(0, 0)`, `(0, 1)` and `(1, 2)` are `ReleasedClaimDiffers`, `(1, 0)` is
  `ReleasedOutsideTolerance`, and the honest `(1, 1)` releases.
- Return requirements: the passive joint step passes `joint_step()` and `none()`, fails `all()` at its
  pullback and `forward_only().and(Deposit)` at its deposit, each with its own declared reason; an all-absent
  return fails `forward_only()` at its forward; `Absent("")` is `UndeclaredAbsence`.
- Port kinds: `PortKindMismatch { 2, External, Resistive }`, `{ 0, Storage, Resistive }`,
  `{ 2, External, Active }`, and `Shape { "named ports", 3, 1 }`.
- Guards: `CheckedAdvance` forged (`E0451`), an external `checked_advance` override (`E0407`, the trait has no
  such method), `ReceiverWidth::issued` outside the crate (`E0624`), a `DeclaredWidth` into
  `LawfulOptions::assemble` (`E0308`).

## 9. Readings

[measured] The adversarial tests (`hnn::tests::enforcement`, each refusal typed, nothing moved):
- **Alias across residents.** Two residents on the chain issue moment `1`, pending `2` and staged `3` alike
  (the numbers the retired tuples shared); A's moment, pending and staged handles on B are `ForeignHandle`
  (B's own occurrence named), and B's own staged deposit then deposits.
- **Fork.** The origin's pending ratio on a fork is `ForeignHandle`; its re-issue keeps the number; a handle
  the origin issues after the fork is refused, while the fork's own next refine takes that same number as a
  different handle; the compares on the fork and the origin return equal forwards.
- **Remount.** After a cold save and `mount_continued`, the saved moment is `ForeignHandle`; the remount
  re-issues one moment with the saved number, which ingests; `reissued` of the saved handle is refused (a
  remount is no fork).
- **Fork after compare.** `fork` is `Unadmitted` while a deposit is staged; `fork_unstaged` re-issues the
  staged number to no slot (`UnknownHandle` at deposit); after the origin deposits, `fork` succeeds.
- **Deposit on another constitution.** A's compare deposit has cut A. On B (the equal founding at commit 0)
  it is produced-on by value, and `published` under B's issuer is `ForeignDeposit { commit: 0 }`; B's issuer
  cannot restage it; on other material at commit 0 (`generic(31)`) it is `ForeignDeposit { commit: 0 }`;
  under A's issuer it publishes a successor at commit 1.
- **Foreign covector.** On one pending read, the comparisons against targets `[2, 1]` and `[1, 0]` have
  different covectors; the return pulled back with the first composes under the first and is `Unadmitted`
  under the second; the first comparison on the successor material (commit 1) is `Unadmitted`.
- **Learned material.** After one deposit the receiving map and its tree have learned: `with_ports` and
  `with_tree` are `LearnedMaterial { ReceivingMap(ring) }`; the same `with_ports` on the founding passes;
  `refounded_ports` advances the commit by one, leaves the locus `at_founding` with the tree at its founding,
  reads its bits falling, and a ring off the constitution is `Shape`.
- **Held release.** A holding rule returns `Emission::Held` with decision `Hold` and the receipt's own
  unresolved fibres.
- **Authored and reused returns** (Codex's d8b963a4, bfc7da55). On one pending read, a raw (unbound)
  return is `Unadmitted` under its own comparison; bound, it composes, and its deposit is produced on the
  comparison's material. Under another comparison of the same read (other targets), and under a second
  comparison of equal values (a separately issued occurrence), it is `Unadmitted`. A second pending read at
  the same commit and anchor (another source moment) refuses it, and refuses it again with its gradients
  rewritten to that read's own covector, while its own bound return composes. A comparison of other
  material at the same commit (`generic(66)`) refuses it.
- **The loan** (Codex's 3454ad18, 4d880915, 9a82d5eb). A loan minted for target `[2, 1]` prepares no
  comparison of `[1, 0]`; a comparison the public `compare_phase` issued issues no device return; parts
  with one read short are `Shape`; the deposit of a loan's comparison is `ForeignDeposit` under a fresh
  issuer; a loan for a fresh issuer's unpublished preview prepares, issues and composes, and that issuer
  refuses to stage it (`ForeignDeposit`: the number is unissued); its own resident stages the genuine
  deposit once, and `ForeignDeposit` on its second staging.
- **The swapped handle** (Codex's 544127d0). A loan minted for pending `A` passed with pending `B` of the
  same resident and the same target is `ForeignHandle { Pending(B) }` before any slot is read: both pending
  slots, the Current and the material read the same after it, and each handle then compares under its own
  loan.
- **Forwarding port** (Codex's 02fa2fa2). A port that forwards to the host and blanks the owed parts of
  `refine` (forward, order, phases) and `locate_keys` (location, published clocks, order) is refused at
  each, `Holon(Return(RequiredAbsent { part: Forward }))`; the genuine route on the same resident returns
  every owed part.
- **Guards** (all run by the gate's doctests): the tuple constructor (`E0423`), the field literal (`E0451`),
  the generic supertrait forge (`E0061`, the token), the raw return (`E0624`), the omitted compare deposit
  (`E0063`), an authored `WordReturn` (`E0451`), a forged loan (`E0451`), one loan prepared twice
  (`E0382`), a forged `ValidatedReturn` (`E0451`).

[measured] Tests rewritten by name, each one that exercised a misuse, to the lawful route: the cold
restores (`tests/reference.rs`, `tests/receiving.rs`, `tests/resident_cold_restore.rs`) read the re-issued
moment and assert the saved one refused (and, at `e834dc8f2`, `acoustic_encoding`'s `restore_run`); the forks (`tests/pending.rs`, `tests/reference.rs`, the
`acoustic_encoding` hypotheses, `bank_kernel`) re-issue what they continue; the endpoint mismatches
(`news_face`) are each staged on their own fork, and a stage on another occurrence is `ForeignHandle`;
synthetic deposits are computed on the constitution they are applied to; forged material for refusal tests
is a `#[cfg(test)]` counterfactual; prospects of two residents compare their represented values, not their
pending handles; the card's lockstep compares each port's own handles by number.

[measured] Runs (worktree `.local/wt/api-enforcement-20261011`, own target, 5 build jobs, 4 test threads;
peak resident set of the largest child):
- Library suite at the base `d79032b88`: 1286 passed, 1 failed (the pre-existing
  `reached_contact_storage_reacts_together_and_reenters_on_actual_support`), 520,654 ms, 1,025,016 KiB.
- After §2–§5: 1283 passed, 7 failed (the pre-existing one and six that exercised a misuse, then rewritten),
  440,343 ms, 1,056,644 KiB; projection 520,654 ms, deadline 900,000 ms.
- After §2–§7: 1293 passed, 2 failed (the pre-existing one and the endpoint's early-fork case, whose fork at
  the staged count does continue it; rewritten as another occurrence), 448,591 ms, 1,022,188 KiB.
- Gate on §2–§7: check ok, guard lints ok (21,188 ms), guard doctests ok, 67 passed (23,458 ms); whole
  45,006 ms, 2,803,940 KiB.
- Merged with the holon worker's commits and the requirement validation (`0ca8c39dc`): gate ok (guard lints
  22,492 ms, 73 doctests in 21,764 ms; whole 44,657 ms, 3,089,936 KiB); library suite 1306 passed, 1 failed
  (the pre-existing one), 452,008 ms, 1,021,672 KiB, projection 520,654 ms, deadline 900,000 ms.
- At `f6e99bda` the gate failed one guard: the loan's constructor guard expected `E0423` where rustc refuses a
  private tuple constructor with `E0603`. The binding repair replaced that guard (the loan has named private
  fields, `E0451`), and every guard's code is now the one rustc reports.
- At the pin `56e1986dd` (the comparison occurrence, the loan and the staged handle): gate ok (check 3,729
  ms, guard lints 16,281 ms, guard doctests 5,604 ms; whole 25,617 ms, 2,174,444 KiB); library suite 1308
  passed, 1 failed (the pre-existing one), 440,336 ms, 1,058,456 KiB, projection 520,654 ms, deadline
  900,000 ms.
- At `a48b178e3` the integration binary `native_action_return` read 2 passed, 2 failed (774 ms): the
  attribution diagnostic replaced R on a learned clone through `with_ports`, which the founding guard refuses
  (`LearnedMaterial`). The pin `db9c7266f` routes it through `attributed_ports` (§5). The `acoustic_encoding`
  run at `a48b178e3` was stopped without a terminal line, and no grade is taken from it.
- **At `db9c7266f`, and at the seal's pin `e834dc8f2`**, each run on its own target in this worktree, the lane
  at 4 test threads and 8 GiB at most. The pin changes only `tests/acoustic_encoding.rs` (below); rebuilt
  there, every test binary but `acoustic_encoding`'s is byte-identical to its `db9c7266f` build (both SHA256
  sets are in the manifest), so those binaries' grades at `db9c7266f` are the pin's:
  - gate at `db9c7266f`: check 290 ms, guard lints 15,653 ms, 77 guard doctests in 30,765 ms; whole 46,713
    ms, 2,844,188 KiB. Gate at `e834dc8f2`: check 3,579 ms, guard lints 12,178 ms, 77 guard doctests in
    31,485 ms; whole 47,248 ms, 2,817,524 KiB;
  - library suite (4 threads): 1309 passed, 1 failed, 499,167 ms, 1,053,320 KiB, projection 520,654 ms
    (measured over projected 499167/520654), deadline 900,000 ms. The one failure is the inherited
    `hnn::reference::continuation::reached_contact_storage_reacts_together_and_reenters_on_actual_support`,
    which fails at the base and is repaired at the integration `9912893ab`, not on this branch;
  - eight integration binaries whole (4 threads, deadline 900,000 ms each): `acoustic_wave_port` 25 passed
    (47,794 ms), `native_action_return` 4 (589 ms), `physical_action` 4 (117 ms), `physical_ask` 11
    (1,157 ms), `ranged_capacity` 12 (409 ms), `resident_cold_restore` 4 (368 ms), `source_entrance` 5
    (2,582 ms), `world_model` 11 (14,045 ms); none failed;
  - `acoustic_encoding` and `material_tangent_world`, unmeasured before, ran together at 2 threads each.
    `acoustic_encoding` reached its 900,000 ms deadline with 24 of 28 passed and none failed;
    `material_tangent_world` was stopped early on its rate, 12 of 35 passed in 439,633 ms, projecting past
    its deadline. No limit was raised; the partition changed: each unfinished test ran as its own unit on
    the same binary, longest first, each under 900,000 ms, the pools under 1,800,000 ms, never more than 4
    units at once in the lane;
  - `material_tangent_world` (`material_tangent_world-60ee2bfbd92f2caa`, the same binary at both pins): its
    grade is the union of the first run's 12 passes and the 23 units:
    the 23 units all passed, from 3,742 ms (`the_world_sensitive_tangent_is_the_actual_worlds_derivative`) to
    377,047 ms (`the_schedule_loop_is_read_on_a_second_fixture`), the pool ending inside its deadline; with the
    first run's 12, **35 of 35 passed**, the union exactly the binary's list;
  - `acoustic_encoding` at `db9c7266f`: the unit
    `the_tones_complete_code_matched_and_its_next_window_from_the_retained_field` failed (121,840 ms) with
    `ForeignHandle { Moment(MomentId { resident: Occurrence(1), number: 1 }), resident: Occurrence(4) }` at
    its first refine after a cold restore. The test's `restore_run` handed the saved moment to the remounted
    resident, a new occurrence: a test that exercised the retired alias, missed in the rewrites above. The
    pin `e834dc8f2` repairs it at the test (the remount's own re-issue at the saved number, refused typed when
    absent, as `tests/resident_cold_restore.rs` reads it); the failing log is kept. Two other units on that
    binary were stopped when it was superseded;
  - `acoustic_encoding` at `e834dc8f2` (its new binary), graded whole, each of the 28 tests its own unit:
    **28 of 28 passed** (`acoustic_encoding-192004a100a889a0`, the pin's SHA256 in the manifest), from 6 ms
    (`an_aperiodic_source_is_refused_not_given_a_period`) to 761,132 ms
    (`the_retained_field_meets_a_shift_in_its_source`, under its 900,000 ms unit deadline; measured over
    deadline 761132/900000), the repaired test in 179,343 ms (run once more with its output shown, 142,284
    ms: its K4 line reads the encoder and the decoder, each restored cold, coding `W2` exactly as the warm
    ones, 8 class bits framed, every sample and the end state equal); peak 224,124 KiB; the pool ran 21:26:20 to
    21:47:51 UTC, inside its 1,800,000 ms deadline;
  - the card's parity suite at `db9c7266f` (`flock .local/gpu.lock`, 1 thread, deadline 1,200,000 ms,
    projection 145,865 ms from the base's run; the same binary at the pin): 31 passed, 13 failed, the tests in
    123.04 s; the measured wall, 244,596 ms, includes the wait on the card's lock behind another worker's run;
    peak 999,588 KiB.
- **The card's parity grade fails, and the failure is inherited.** The same 13 tests fail at the base
  `d79032b88` (31 passed, 13 failed, 145,865 ms, 2,773,240 KiB) and at `a48b178e3` (31 passed, 13 failed,
  113,755 ms, 996,868 KiB) as at the pin. All 44 tests carry the same grade at the three pins, and each
  failure's step and first differing field are the same: seven deposits' `bits` (host/card 17055/17057,
  17176/17137, 12802/12812, 15272/15264, 15200/15160, 248757/248374, 17885/17846), three `close_aeon`
  readings' `state_bits` (41301/41294 twice, 10154/10147), and three deposits' `prior_certificate` (host
  `Some`, card `None`). Read whole, the failures are CUDA device debt (#76): all ten failing deposits omit
  the prior certificate the host carries; seven of them commit a prior move the host holds (`from = to`,
  held by the comparison; the card moves 0→1 five times, 1→2 once, and 6→0 at a floor once); and the card's
  arrived operand (`holonics-cuda` `hnn/port.rs` `Arrived`) lacks the host's target anchors and staged
  identity (`hnn/reference.rs` `Arrived`). The host's `Arrived::bits` counts those anchors and the card's does
  not; the three `close_aeon` readings differ by 7 state bits each, and that count is where they differ
  (agent-inferred from the two `bits` functions; the device repair will show it). This is
  a failed scientific parity grade. It is kept separate from G14's narrow evidence, which is only that the
  pin adds no divergence to the base's set. Nothing is blanked, and no parity pass is claimed; the debt is
  repaired by its own worker, not here.
- The tracked receipts and the source manifest are in
  [`receipts/2026-10-11-api-enforcement/`](receipts/2026-10-11-api-enforcement/): the gates at both pins,
  the runs, the suite at the base and the pin, each integration log and the unit logs at both pins, the three
  card logs whole with their first-divergence extracts, `gpu-parity-inputs.txt` (each card run's pin, binary
  SHA256, wall time and peak), and `manifest.txt` (both binary SHA256 sets and every changed source's).

## 10. Lean obligations for #62

- The occurrence law: a fork's re-issue is a bijection between the origin's slots issued before the fork
  and the fork's copied slots, and no handle of another occurrence is admitted (a definition in Rust; its
  Lean statement is owed).
- The collapse carrying a staged deposit: `collapse_carrying` re-binds exactly the deposits whose reached
  loci the collapse retains; the successor equals the successor taken before the collapse and then
  collapsed (`HNN/Retention.deposit_descends` states the descent; the staged-deposit form is owed).
- `refounded_ports`' consumer equation (`at_founding` after) is checked at runtime; its Lean statement is
  owed.
- From the holon worker: the external-effort binding for the quadratic schemes in the declared-residual
  balance, and the loaded quartic's kick/drift balance under `Nω = Cw + he − h(Ku + ∇Q(u))`.

## 11. Recorded failures checked

- **A located cause carried unrepaired into a new consumer** (September 29 lesson 3). Each gap is repaired at
  the owner Codex located (the port's issuance, the deposit, the composition, the declarations, the
  continuation, the returns), not in a new consumer; every caller was updated.
- **A known-truth fixture became the goal** (October 9 failure 11). The tests that exercised a misuse were not
  weakened to pass: each was rewritten to the lawful route and keeps its named refusal within one occurrence
  (the endpoint mismatches are staged on their own forks; the early-fork case was found to be lawful by the
  lineage law and was replaced by a genuine other occurrence, not by loosening the law).
- **An uncertified deposition step** (lesson 6). A deposit now publishes only on the material it was computed
  on; the forgetting retries stay inside the one certified law.
- **A refusal answered with a larger limit** (lesson 9). No limit changed; every refusal is typed.
- **A design thought in the programming language** (lesson 11). The repairs are stated as occurrences,
  producers, foundings and declared states (the endgame record §3h), and the types realize them.
- **Programming words stood in for the physics** (lesson 20). "Handle", "token" and "cut" name provenance
  only; no law reads them.
- **Limits come from the workload** (lesson 16). Every measured run had its projection from a measured run
  and a fixed deadline. The two integration binaries without a measurement (`acoustic_encoding`,
  `material_tangent_world`) did not finish within 900,000 ms at 2 threads; neither deadline was raised, and
  their unfinished tests ran as their own units on the same binaries (§9).
