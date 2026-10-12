# L2 receipt: strands with their own source incidence (October 11)

Worktree `.local/wt/speech-field-20261011`, branch `claude/library-architecture-20261011`. The source is the
commit that adds this receipt. Its target is the worktree's own `.local/target`.

## Gate (`tools/gate.sh`, after the CUDA scope refusal)

gate check: ok (4163 ms)
gate guard-lints: ok (9793 ms)
gate guard-doctests: ok (7130 ms)

## The law's test, `hnn::tests::strands` (debug)

L2 strand A alone: steps []; vanished []
L2 joint: steps [ReceivingMap(2)]; vanished []
L2 strands: populations A [4, 0], B [0, 5]; joint cells 9

`two_strands_stay_addressed_and_their_joint_read_is_the_union_of_their_moments ... ok`; it runs in 280 ms.

## Regression, `cargo test -p holonics --release --lib hnn::`

- 539 passed and 1 failed (`hnn::reference::continuation::reached_contact_storage_reacts_together_and_reenters_on_actual_support`,
  `continuation.rs:462`). The whole command took 277,667 ms, including the release build; the tests took 109.17 s.
- The same test fails identically at the unchanged base `62f38ff73`, whose source equals `8021fbfbb`
  (`continuation.rs:462`, the Factor(0) material movement assertion). The failure is pre-existing and not caused by
  this change. Its repair belongs to that owner.
- No projection was set for this first measured release run. It is the first measurement of the suite on this
  host.
