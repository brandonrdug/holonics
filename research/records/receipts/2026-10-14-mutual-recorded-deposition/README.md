# Paired recorded deposition receipts

The accepted source base is `f2605d7ed1a4ba14b123745f4bfd707c314dc0ee`, plus the four
exact Rust overlays in [SOURCE_IDENTITY](SOURCE_IDENTITY.json). The complete frozen
extent contains `422 = 2*211` files, including committed co-writing/station dependencies,
the exact affine witness and the CUDA smoke PTX. Uncommitted World/native work is excluded.
There is no worktree, caller-provided optimizer, GPU run or paid runtime.

[Final native](final-native-v4/RESULT.json) passes `55 = 5*11` controls:
`6 = 2*3` new recorded controls, `3` existing recorded-comparison controls and the
`46 = 2*23` ordinary identity, issuance, execution-port and receiving-prior controls.
All counts name distinct test cases on this exact changed source. The earlier identity
acceptance remains its own immutable source/receipt association.

The final native wall reading is `136774069235 = 5*29*943269443 ns`. Its largest child
resident set is `2690740 = 2^2*5*13*79*131 KiB`. Source hashes agree before and after the
run. [Three actual native binaries](NATIVE_BINARY_IDENTITY.json), the raw CONFIG hash,
original logs and final source recipes bind the observed tests to the executed source.

[Final Gate](final-gate-v5/RESULT.json) passes the workspace check, guard lints and
`77 = 7*11` doctests on exactly the same `422` source hashes. Its wall reading is `100491821264 = 2^4*29*216577201 ns` and largest child
`1948292 = 2^2*487073 KiB`. The same exclusively owned
isolated target is reused; no successful native test is rerun just for the Gate label.

CPU budget is `2` threads per own job, workload reservation `8 = 2^3 GiB`, and deadline
`180 = 2^2*3^2*5 s`. Fresh actual host headroom is stored in each result. Memory readings
are the largest child `ru_maxrss`, not an aggregate resident-set measurement. The ceiling
is `RLIMIT_AS` per child; its precise nature is retained in the receipts. Independent native
correctness was coordinated with the separate CPU owner. No GPU/performance grade follows.

Development failures remain:

- `dev-v1`: library compiled, integration test compile refused a private helper call. The
  public test now uses the existing public resonator operands view.
- `dev-v2`: three public controls passed, crate unit compile refused a private fixture import.
  The unit fixture now constructs its actual passive resonator with the exact material law.
- `final-native-v3`: four public controls passed; two units refused a realified-width mismatch
  before reaching the join. The width is now read from the actual Field. The final scope also
  checks every native pump frame, with a legal unmatched pump counterexample.

The early development source root was reused until the final-v3 source was frozen. Thus
v1/v2 retain original manifests/logs and their run-time unchanged-source attestations, not
independent preserved source byte trees. No final acceptance is assigned to them. The
original final-v3 and final-v4 trees and all final binary/source associations are preserved
in ignored worker custody. Deadlines, budgets and limits were not raised.

Public logs replace only absolute machine path prefixes; each carries raw and shareable
hashes in LOG_INTEGRITY. Fixed public fixtures and diagnostics are unchanged. There is no
private passage, mailbox body or private-message publication in these receipts.

The grade is mechanical host correctness for nongenerating recorded peers on one declared
native frame/clock. World/held-contact/nonidentity/generating-peer/cold-save, useful output,
GPU and joint finite-descent/power claims are outside this evidence. Independent review and
canonical integration are separate from these completed controls and were requested.
