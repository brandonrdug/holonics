# Paired learner deposition receipts

Source pin: canonical HEAD `16b96009507ab907ebedc288bfb92feb9e44b37c`, with only the explicitly
listed Rust overlays. The consequence module is the causal worker's coordinated declaration
and owner, retained as a dependency. Ongoing World/station/device edits are excluded.

Every job declares two cargo/Rayon/test threads, a workload reservation of `8 GiB = 2^33 B`,
a per-child address-space ceiling of that extent, a fresh host memory-availability check,
a single nonblocking exclusive validation-lock acquisition, and a fixed `180 s = 2^2*3^2*5 s`
deadline. `children_maxrss_KiB` is the largest child-process resident set, not an aggregate
process-tree or device-memory measurement. No GPU or timed performance job ran.

Each configuration lists all source hashes, the isolated target and commands. Each result
states exact elapsed nanoseconds, child maximum RSS, measured headroom and unchanged-source
verification. The binaries remain under each isolated pin's target; their manifest is preserved
in the successful source receipt. Original unsuccessful development results and logs are kept.

The final source passes `46 = 2*23` native controls: `6 = 2*3` new controls
(the five integration cases and late-reread fault), plus `40 = 2^3*5` existing enforcement,
execution-port and receiving-prior controls. The required Gate passes its workspace check,
guard lints and `77 = 7*11` doctests.

- [Final native result](final-native-v6/RESULT.json): `105198737190 =
  2*3*5*2963*1183471 ns`; largest child `2401360 = 2^4*5*13*2309 KiB`.
- [Prior controls and first gate](final-gate-v7/RESULT.json): the prior controls, lints and
  doctests passed; the workspace check failed because the export omitted the committed
  CUDA smoke-test PTX. This failed receipt is retained. It is a source-packaging failure,
  with no mutual-law failure or full-gate grade.
- [Completed gate](final-gate-v8/RESULT.json): `29837271009 = 3*7*13*149*733517 ns`;
  largest child `1280964 = 2^2*3*106747 KiB`. Its added PTX matches both the committed base
  and current main byte for byte. The verified Rust/native source hashes are unchanged,
  and the same exclusively owned isolated target is reused.

The measured/projected time ratios are kept as undivided integer pairs in each result.
[Source identity](SOURCE_IDENTITY.json) and [native binary identity](NATIVE_BINARY_IDENTITY.json)
bind these results to their exact extents. Original logs remain in ignored worker custody;
shareable logs replace only absolute machine path prefixes and carry both raw and shareable
hashes. No private mailbox traffic or private source data appears in these receipts.

The live canonical HEAD advanced separately to `2eda30267` during this work. That station
publication is outside this native/Gate pin's numerical scope. The owned library overlays
in live canonical still match the tested source hashes. Shared Git staging and subsequent
combined-source/device review belong to the canonical coordinator. No worker Git transaction,
paid runtime, GPU job or push was performed.
