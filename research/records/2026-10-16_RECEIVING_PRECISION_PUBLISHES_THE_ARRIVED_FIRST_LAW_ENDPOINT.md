# Receiving precision publishes the arrived first-law endpoint

Date: October 16, 2026. Refs #73, #76. Grade: host controls and gate checked; device unsupported; inherited cold-restore failure retained.

The initial receipt below is historical. The subsequent
[producing-receiver continuation repair](2026-10-16_PRODUCING_RECEIVER_SURVIVES_FUTURE_FAMILY_RESTRICTION.md)
introduces passage v4 and resolves the inherited post-close restore failure without resetting the
ledger or discarding its Arrived operand. Its separate receipt supersedes that remaining scope.

## Existing law and consuming join

`EnclosedLedger`'s occurrence is `(s, Theta)`. A receiving-only precision rebase changes the
published receiving face at the same arrived source. Its code-length change therefore belongs
to deposition-class accounting: `C(s, Theta') - C(s, Theta)`. It is not a new learned sample or a
new covector. The represented `W + r_W` and `Gram + r_Gram` remain exactly conserved.
The existing Lean `Aeon/Production/FirstLaw` telescope already covers a receiver-coordinate step;
this change introduces no new inequality, tolerance, target or learning rule.

Source review follows the laboratory's
[precision handoff at d2430f1](https://github.com/brandonrdug/laboratory/blob/d2430f1/handoff/2026-10-16-pair-certificate-and-routing/PRECISION_AND_PAIR_BOUND.md)
and independently checks the native owners at c36c40e. `rebased_receiving` changes the receiving
map and Gram, their carries and solved chart, the receiving lattice, and commit. `SourceMoment`,
`Current`, address, declared phases and `ReceptionCarry` read none of that write set; their
transport is identity. Pending ratios and staged deposits remain refused. Event material/commit
identity remains checked.

The old host publication cleared `arrived` but retained the old ledger endpoint. It could thereby
miss the publication's receiver motion at close, or charge that motion to the next source exchange.
The new host path prepares successor constitution, charts, tally and ledger privately, rereads the
bounded arrived operand through its existing owner, and publishes all of them only after success.
It retains `arrived`. Either mismatch between an occurrence and its operand refuses, typed.
A fresh resident with neither takes no accounting step. This creates no event history.

## Series, preservation and saved states

`deposition` remains the inclusive total. `deposited` and `published` are independently accumulated
interval sums, never recovered by interval subtraction. `depositions` counts ordinary deposits;
`publications` counts precision face publications. All three step classes contribute to widening.
Closing resets counts and sums while preserving the reached endpoint for the next aeon.

Arrival sum, arrival count, cell count and previously sealed prequential outputs are unchanged by
publication. The legitimate differences are the moved closing endpoint, publication subtotal/count,
inclusive deposition and widening, plus chart read accounting. A subsequent compare exchanges from
the new endpoint. A subsequent collapse may change its opening and read again, so the fresh
post-publication endpoint must be checked **before** collapse. The collapse law is unchanged.

The resident-passage writer is version 3. Version 2 loads by preserving its recorded totals and
endpoints, treating its recorded deposition as `deposited`, and initializing the newly recorded
publication subtotal/count to zero. Those zeros mean no recorded publication bookkeeping; they do
not prove historical precision publications never occurred and cannot reconstruct any missing
history. The outer ContinuingState format is unchanged. Existing cp4 is immutable; rewriting a
loaded old state to version 3 is not a byte-identity claim.

## Capability boundary and tests

This is a host-only experimental tranche. CUDA precision publication now explicitly refuses even
at a fresh mount, replacing the old path that published material and cleared `arrived`. Its reread
mutates resident chart store and tree: cloned host counters alone would not make it atomic. Device
support must stage those writes or use the existing deposit trial's snapshot/restore discipline,
then pass the device gate. No GPU parity is claimed.

Fixed host controls use legal carried-map/Gram fixtures and an actual native arrived comparison.
They require a nonzero promoted face, conservation, unchanged moment/current/address/carry/family,
sealed score preservation, subsequent compare, carry-out close, warm/cold continuation and refusal
atomicity. Ledger controls cover publication-only and repeated publication telescopes. Saved-state
controls cover version 3 roundtrip, version 2 migration and inconsistent subtotal refusal.
These accounting controls are not learning quality, broad modality, structural resize, or live
training evidence. Existing section-trigger scheduling and precision criteria are untouched.

Recorded failure avoided: dropping a located cause at the next consumer; counting unchanged
material as success; reporting a sum without its series; treating cold byte differences caused by
new bookkeeping as changed learning. No live training, activation or publication is authorized by this tranche.


## Verification receipt

[Structured receipt](receipts/precision-publication-20261016/verification.json).
Base: `c36c40e3eb832ceb6c00a43acc7709e10602f2e2`; this is independently based, not an
integration test with the concurrent pair-norm experiment.

- New host publication controls: 6 passed. Ledger: 9 passed. Passage migration: 3 passed.
- Existing cold parser guards: 5 passed. Old-output compare, prequential and exposure controls:
  one passed each.
- Repository `tools/gate.sh`: workspace/all-targets check, guard clippy and all 64 doctests passed.
  Measured elapsed 131147176569 ns against the fixed 180-second gate; peak 1697348 KiB; one job.
- Actual immutable cp4: native load and mount passed, all non-passage state and parsed passage
  parts agreed after migration, original SHA-256 unchanged before/after. Its separately saved
  migration changed passage version 2 to 3 and therefore changed bytes. No trajectory ran.
- Existing `resident_cold_restore`: 3 passed, 1 failed (`post_close_save_remounts`). The test
  closes with an empty future admitted family and retains its arrived accounting operand, while
  the unchanged parser requires that operand's receiver in the current family. Independent source
  and blame review locates that guard at `b80da90`, before this patch; this test takes no precision
  step. Its predecessor binary was not rerun. The failure remains explicit; a separate producing
  provenance/release-certificate correction is needed. This tranche does not weaken admission.
- CUDA source/test types passed all-targets checking. Its card-dependent refusal test was not run;
  GPU parity remains unverified and precision publication remains explicitly unsupported.

The initial sparse build missed one inherited `include_str!` receipt; materializing its tracked
fixture repaired setup, with the same deadline. The private cp4 probe initially supplied the
contemporary constitution to an API requiring the declared opening; correcting that probe argument
passed native migration. Both setup failures were retained in the private receipts. Neither changed
cp4 or the production implementation.
