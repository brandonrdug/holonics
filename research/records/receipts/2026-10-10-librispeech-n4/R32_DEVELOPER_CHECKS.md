# R3.2 developer checks (the LibriSpeech record §17, R3.2, the driven entrance and the paired fixture)

These are developer checks in the worktree's own target, not the validator's native acceptance. The budget is the one
declared for R3.1 (`R31_DEVELOPER_CHECKS.md`): one Cargo job, a 7 GiB systemd user scope, and outer timeouts of 98 s for
the gate and 180 s for the targeted tests. The targeted tests add the paired fixture
`hnn::tests::news_face::a_driven_transcript_pairs_at_the_endpoint_with_its_producer_frozen`.

| Source | Stage | Exit | Wall (ns) | Peak child RSS (KiB) | Note |
|---|---|---|---|---|---|
| uncommitted, before `3c6c777b` | gate | 0 | 76763186791 | 2090184 | |
| uncommitted, before `3c6c777b` | tests | 101 | 87383891234 | 2770068 | the stream-law test's own ingest loop stopped at the first carry-out (a test defect) |
| `3c6c777b` | gate | 0 | 35886584462 | 1585868 | |
| `3c6c777b` | tests | 0 | 68052061344 | 2350052 | 103 passed |
| the `text_field` refactor | gate | 1 | 20188757754 | 1143296 | a leftover `let` binding failed to compile |
| the refactor, fixed (superseded) | gate | 0 | 26960873818 | 1187932 | its tests were not run: the source was superseded |
| this commit | gate | 0 | 47461846178 | 1890600 | check, guard lints and doctests all ok |
| this commit | tests | 0 | 73425480622 | 2064340 | 103 passed, 0 failed, the entrance and S2 included |

Each run read a changed source. No unchanged retry ran and no deadline was raised.

What this commit's tests establish:
- the entrance admits a passage that no autonomous source of the field's 35 states emits;
- the stream law holds: split and whole ingests agree after every carry-out;
- twelve relabellings with the incidence carried give identical native state;
- equal counts in different orders give different moments;
- refusals: an undeclared label, a non-injective incidence, a class past the alphabet and a `usize::MAX` class;
- on another field: the entrance refuses it, and a passage the field already admitted is refused by the relocked field's
  own moment ingest and selective step, with the lift and the moment unchanged;
- the paired fixture (S2): stage before the target's ingress; `R_T y_T` equals the returned logits; training pairs
  deposit the contact's law once and the held pair leaves the contact equal; after every pair, the transcript's commit,
  its `R_T` and its whole constitution are retention-equal to the frozen ones.

Chronology: the fixture stages before the target's ingress. That is the fixture's order; no refusal of a stage made
after ingress is claimed beyond `receive_endpoint`'s existing pending-handle guard.

Not run: the full test suite, the GPU suite and Lean. No corpus, capability or benefit claim.
