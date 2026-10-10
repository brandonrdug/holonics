# Publication note

This directory publishes the compact receipts of the scoped native validation of the receiving prior's
certified move with its comparison binding (the [prior certificate record](../../../2026-10-10_THE_RECEIVING_PRIORS_MOVE_IS_A_CANDIDATE_CERTIFIED_BY_THE_RECEIVING_COMPARISON.md)
§9; Refs #73 #62).
- **Tested source:** `393e609660a262075aeb0de6c92dbbe1cbb201cc`, tree `b57a73d151c5cb4e028072e37e742cb374da707f`,
  from a whole-tree immutable archive with a disjoint, initially empty target directory.
- **Passed** ([handoff](HANDOFF.md), [validation](VALIDATION.json)): gate (63 guard doctests and the declared
  law lints), `hnn::tests::port` 17, `hnn::tests::constitution` 42, `receiving` 38, `prior_carry` 9.
  - The replaced comparison refuses before any candidate or mutation, both before and after the later
    deposit publishes, with the constitution and the ledger unchanged; the later deposit commits.
  - The certificate's readout: 108 candidate moves, 100 held (58 `CodeWorse`, 27 `PhaseWorse`, 15
    `Unchanged`) and 8 admitted (1 `Classical`, 7 `Phase`).
- **Preserved failure** ([comparison](BASELINE_FAILURE_COMPARISON.json)):
  `hnn::reference::continuation::reached_contact_storage_reacts_together_and_reenters_on_actual_support`
  fails (exit 101) on this source and on the unchanged `e0d0c499e41ebdbbe9b62ae9d0904c4e1daefe8f`. Each was
  compiled fresh from a full export with its own empty target; the inventories list 1209 and 1208 tests. It
  predates this series. It is neither waived nor repaired here, and no all-suite pass is claimed.
- **Scope:** the host `Reference` only. CUDA parity and a measured late re-read refusal are owed. Strict
  all-target Clippy remains unresolved.
- **Projection.** Allowlisted ([ORIGINALS.json](ORIGINALS.json),
  [PROJECTION_EXCEPTIONS.json](PROJECTION_EXCEPTIONS.json)). Agent communications are omitted; their size and
  SHA-256 are in [FILE_HASHES.json](FILE_HASHES.json). The other packet files are listed in
  [OMITTED.md](OMITTED.md).
