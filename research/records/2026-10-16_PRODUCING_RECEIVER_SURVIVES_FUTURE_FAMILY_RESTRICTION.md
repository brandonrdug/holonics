# Producing receiver continuation contract

Accepted for implementation by independent source review on October 16, 2026.

A successful native refine binds the complete ReceivingPhases it executed to its PendingSlot.
The witness transfers unchanged to Arrived on comparison and survives restricting aeon close.
The future admitted family is a separate operand: it may narrow or become empty without
invalidating an already produced accounting operand. The witness is bounded by existing pending
capacity plus the single Arrived, and its exact retained bits are charged.

Passage version 4 serializes the witness. Validation requires the saved-phase structural checks
(ring, field first epoch, nonzero aperture, overflow, grain/tolerance consistency, finite rank
bounds and rank scope), the field observation partition, and exact equality to the ratio phases,
including depth, rank, epoch and tolerance. Existing address, source capacity, mode view,
producing commit and target checks remain. The future family retains its own existing checks.
No new current-family restriction is added to refine.

This changes the old current-family allowlist to native producer consistency. It is not
historical authentication: jointly editing both copies can pass structural validation, and
historical rank is not recomputed from contemporary material. No claim of equivalent protection
against coordinated snapshot forgery is made.

Legacy versions 2 and 3 still require their original exact saved-current-family membership.
Only that already serialized matching receiver becomes a migrated witness. Legacy orphan
Arrived cannot reconstruct lost provenance and is refused. Version 2 publication bookkeeping
continues to migrate as absence of recorded publication fields, not proof no historical events.
The immutable cp4 is read only; new serialization is a separate artifact with different bytes.

No ledger endpoint is reset. Close keeps its existing reread/exchange and continuous endpoint;
no staged or pending handle is discarded beyond the existing locus separator decisions.
All host and CUDA constructors and restores carry the witness; CUDA precision publication
remains explicitly unsupported. No GPU execution claim follows from shared-format typechecking.

Acceptance controls: unchanged inherited post-close cold restore; pending across close before
compare; staged survivor deposit; empty and narrowed future family; shape-valid one-sided phase
mutations; legacy orphan refusal; cp4 immutability; prior publication and prequential controls;
workspace gate. No live activation, training or push is part of this repair.

## Native owners and scope

The host and CUDA PendingSlot bind the witness at successful refine, before target comparison.
Arrived owns it after compare; close releases the opening and material through existing owners
without replacing the witness. ResidentPassage validates and serializes it. No archive of former
families, model cuts, source occurrences or released material is added. The witness contains one
receiving declaration, charged by ReceivingPhases::saved_bits in both backends.

This is a serialization and continuation contract repair, not a new mathematical update law.
The helical pair interaction still reads the same faces and placement, carried opening, tube and
tower-thread operands; the deposition and first-law owners are unchanged. Refs #73, #76.

Verification receipts will identify host execution separately from CUDA source/type checking.

## Executed host controls

The original four cold-restore controls now pass, including the formerly failing post-close save
with an empty future family. Two added controls pass: a pending ratio survives close, compares
under its original receiver, then saves/restores; a staged deposit survives close, deposits using
the retained Arrived, and saves/restores. Both use a strictly smaller receiving depth and execute
that future receiver after restore. Repeated post-close cold mounts preserve material, carry,
current, address, family, handles and the complete ledger balance. The staged control preserves
sealed arrival counters and the continuous opening while adding exactly one deposition.

Three producer tests cover native phases outside the current future family, exact legacy
migration and refusal of legacy orphans, structurally valid one-sided depth/rank/aperture/
tolerance-grain/scope changes, wrong field partition, and invalid ring/epoch. Six publication,
nine first-law, six passage, five existing cold parser, old-output, landmark prequential and
exposure controls also pass. No live listener or diagnostic trajectory ran.

The immutable v2 cp4 loaded and mounted through native ContinuingState and reserialized to a
separate v4 artifact. All non-passage fields and parsed passage semantics match. The original
SHA256 before and after is 60ac5588103a53afeedf0d0c06c3b9e9fb7d8360416719cc6053a11a6744e51d.
The migrated artifact SHA256 is 2714f77cfd4151dfb4c42ff2c66e51c702d63bad58dd93dcfdd4f7728e0b72c3.
New recorded publication bookkeeping is zero; missing historical publications are not inferred.

The first workspace gate caught two temporary-borrow lifetimes in the new integration test
source. They were fixed by retaining the close receipt before borrowing its forward component.
The final integration run passes all six. This setup failure is retained in the receipt; no
production law was changed in response and no timeout was raised.

Final workspace gate passes: all-target check, guard lints and 64 doctests. Wall time is
121152948187 ns, peak resident set 1698148 KiB, one compiler job, within the unchanged
180-second deadline. The measured/projected ratio is 121152948187/180000000000.
The final integration build and six tests take 40649823171 ns, peak 1543464 KiB. The producer
unit build and three controls take 61623622338 ns, peak 2465840 KiB. Incremental compilation is
disabled. Full measurements, the corrected setup failure, hashes, and separate CUDA scope are
in [the verification receipt](receipts/producing-receiver-20261016/verification.json).
Independent final source review found no consequential defect. This is host runtime acceptance
and CUDA all-target typechecking; CUDA precision publication remains explicitly unsupported and
no device execution or GPU parity is claimed.
