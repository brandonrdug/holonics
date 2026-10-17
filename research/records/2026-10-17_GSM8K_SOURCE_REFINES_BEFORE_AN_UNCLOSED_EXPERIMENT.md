# Incomplete single-row GSM8K observation, recovered evidence

The one authorized attempt did not yield a completion receipt. Execution access disconnected
around 00:29 UTC and returned at 00:38:23 UTC. A later process scan used a per-command PID view and cannot establish global process status.
The original execution session could not supply an exit code. Cause, exit status and global
process status remain unknown. No restart, second arm, or reconstructed final state was attempted.

The preserved prefix contains all 312 sequential source-class receipts for the unchanged full
155-byte question and its end pair. It contains zero answer receipts and no question-end raw
fork output. Hence there is no raw generated continuation to show from this attempt. No final
native state or producer/compressor closure receipt exists. The declared workload was 566
classes, so this is not a completed row.

Three natural unseeded receiving precision events occurred:
- Source cell 118: post-deposit commit 118→119, exponent 11→12.
- Source cell 245: post-deposit commit 246→247, exponent 12→13.
- Source cell 295: post-deposit commit 297→298, exponent 13→14.

Their exact arrived-ledger interval joins were independently checked: published increment is
new closing minus prior closing, inclusive deposition gains that interval once, and ordinary
deposition/exchange/opening/sealed arrivals stay unchanged across publication. This establishes
executed natural refinement/accounting in this reached source prefix, not beneficial learning,
answer accuracy, useful generation, or a matched causal effect.

Last resource sample: elapsed 687.861 seconds, group plus wrapper RSS 96,239,616 bytes,
7,058,792,448 bytes free disk, 4,725,706,752 bytes available memory. No recorded guard threshold
was crossed. These samples cannot identify the later interruption cause. The independent
40-minute ceiling was configured, but no evidence says it fired.

Original `run/stdout.txt.gz` is preserved byte-for-byte and lacks its gzip trailer. Separate
`run/stdout.recovered-prefix.txt.gz` is a newly closed valid gzip containing exactly the original
stream's recoverable decoded bytes: 611,407,340 bytes, 626 complete lines, no partial tail.
Their decoded-byte SHA-256 is
`6ded59a5052d773d8fc6ef135b1a0d509dcbd165cbc4edf55693b858159c3cde`.
A valid recovery file does not retroactively make original compression or run closure successful.
Exact compressed hashes and all three event receipts are recorded in `run/recovery.json`.

`run/prefix-validation.json` and independent review confirm the complete source prefix, matching
input classes, unchanged pins and raw/answer absence. Original cp4 remained immutable and was
not used as a seed. `FUTURE_OBSERVABILITY_PROPOSAL.md` proposes durable source-boundary native
state and phase/output evidence before any future attempt; it is not implemented. The native
v4 continuation API is tested, but this listener has no supported resume path and the interrupted
run has no reached snapshot to resume.
