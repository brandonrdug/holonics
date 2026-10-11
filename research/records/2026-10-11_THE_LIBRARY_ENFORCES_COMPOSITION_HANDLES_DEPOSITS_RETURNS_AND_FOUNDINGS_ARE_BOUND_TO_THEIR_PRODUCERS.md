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
- `compare_phase` issues a `Comparison` (no public constructor): the targets, the receiving steps, the
  covector, the pending read by value (anchor, source moment, address, phases, commit), and the commit it
  read.
- `WordReturn` is issued by its producing owner (Codex's d8b963a4): its fields are crate-private and read
  through accessors; the host's reverse sweep produces it, and the comparison owner binds it to the
  material its word ran on (by value), the pending read and the opening (`ReturnBinding`). A device backend
  issues its return with `WordReturn::issued` under a `ReturnCapability` (no constructor outside
  `hnn::port`, not `Clone`), which only the port's provided `ExecutionPort::compare` builds and lends to the
  backend's required `compare_issued` for that one call.
- `compose` refuses, `Unadmitted`, an unbound return (a raw differential tool's), a return bound to another
  material, pending read or opening, a return whose source is another covector (each `reads[j]`'s
  gradient must be `logits()[j]`), and a comparison of another pending read or commit. The deposit shares
  the bound material. `compose_raw` is crate-private.
- The read-only differential tools stay public and mint nothing: `pull_back_continuing` (an unbound
  return), `compose_return` (no deposit).
- The remaining trust is named: a device backend is a crate that implements `ExecutionPort`; inside its
  `compare_issued` it issues its own reverse sweep's return under the lent capability, and nothing checks
  that sweep against its word except the GPU suite's lockstep with the host. Any crate may implement the
  port, so the capability confines return issuance to a backend's comparison; it does not certify a
  foreign backend's arithmetic.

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
- **Authored and reused returns** (Codex's d8b963a4). On one pending read, a raw (unbound) return is
  `Unadmitted` under its own comparison; bound, it composes. A second pending read at the same commit and
  anchor (another source moment) refuses the first read's bound return, and refuses it again with its
  gradients rewritten to the second read's own covector; the second read's own bound return composes. The
  first read's bound return on other material at the same commit (`generic(66)`) is `Unadmitted`.
- **Forwarding port** (Codex's 02fa2fa2). A port that forwards to the host and blanks the owed parts of
  `refine` (forward, order, phases) and `locate_keys` (location, published clocks, order) is refused at
  each, `Holon(Return(RequiredAbsent { part: Forward }))`; the genuine route on the same resident returns
  every owed part.
- **Guards** (all run by the gate's doctests): the tuple constructor (`E0423`), the field literal (`E0451`),
  the generic supertrait forge (`E0061`, the token), the raw return (`E0624`), the omitted compare deposit
  (`E0063`), an authored `WordReturn` (`E0451`), the return capability (`E0423`), a forged
  `ValidatedReturn` (`E0451`).

[measured] Tests rewritten by name, each one that exercised a misuse, to the lawful route: the cold
restores (`tests/reference.rs`, `tests/receiving.rs`, `tests/resident_cold_restore.rs`) read the re-issued
moment and assert the saved one refused; the forks (`tests/pending.rs`, `tests/reference.rs`, the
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
- **Limits come from the workload** (lesson 16). Every run had its projection from a measured base run and a
  fixed deadline; none was raised.
