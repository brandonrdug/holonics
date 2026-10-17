# Proposed durability before any future full-row attempt

Proposal only. No changes implemented and no repeat/resume authorized.

The recovered run has all 312 question-source receipts but no raw fork line, no answer receipt,
no final native state and no producer termination record. Its last resource sample was healthy.
These observations do not identify an OOM, deadline, native refusal, or infrastructure cause,
and do not prove whether the fork started or how far it reached.

## Minimal private exterior changes to review

1. Immediately after source delivery returns, before `release_fork`, atomically write the native
   `ContinuingState` of the unmodified trunk to a temporary file, flush/sync it, rename it, and
   sync its containing directory. Emit a small separately synced status record identifying
   source-complete, 312 delivered classes, full frame/key/binary hashes, native state hash,
   section index, next phase `fork`, and key-stream start offset. This read-only snapshot must
   not alter native caches/material/moments. Test complete trunk identity around it.
2. Write durable phase markers `fork-start`, `fork-complete`, `answer-start`, `answer-complete`,
   and `run-complete`. At fork-complete, write the already-computed raw classes, lossless pieces,
   stop reason and exact consumed-key count to a small atomic sidecar before answer delivery.
   Keep the existing immediate raw stdout line. No second generation, no target-derived choice.
3. Make compressed receipts independently recoverable in completed members or bounded chunks,
   syncing committed chunks plus a small byte/count/hash manifest. Preserve all stdout bytes;
   never discard the original partial last member. Sync guard/phase metadata periodically and
   preserve the wrapper PID/start identity. This improves evidence retention but cannot force
   an exit receipt when the entire environment disappears.
4. Add bounded synthetic interruption controls for each phase transition and gzip-member tail,
   plus native warm/cold state tests and fixed-output comparisons proving instrumentation has
   no model effect. Review these controls before another full observational row.

## Native continuation is narrower than listener resume

The host native `ContinuingState` v4 loader and `Reference::mount_continued` exist. Current tests
verify warm/cold next-cell equality across actual receiving publication and an aeon close while
preserving source moments, producer witnesses, carried motion and the ledger endpoint.
That supports a native continuation API; it does not make the listener CLI resumable.

The existing listener explicitly rejects checkpoint/resume, and the interrupted run has no
source-boundary state from which to resume. Its initial snapshot plus 312 exterior receipts is
not a substitute for the missing native reached state. Replaying them would be a new attempt,
not recovery of this one.

A future private resume path would need its own reviewed contract: load the exact source-boundary
native snapshot with the correct initial field/material/pairing admission; verify snapshot,
frame and key hashes; restore exterior section/class phase and exact key cursor; execute only
the remaining declared phase without duplicate deposits or generation. A pre-fork snapshot
alone permits starting a newly authorized fork from that boundary, but cannot recover an
interrupted fork's internal clone or claim identical consumed-key progress. Post-fork durable
output/cursor would permit teaching the answer without generating twice, only after dedicated
warm/cold equivalence and malformed-state tests. No such path is implemented or accepted here.
