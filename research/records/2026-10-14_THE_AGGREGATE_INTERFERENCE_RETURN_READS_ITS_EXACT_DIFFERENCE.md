# The aggregate interference return reads its exact difference

**Date:** October 14. **Grade:** scoped CPU law and finite cost controls independently accepted; exact source/receipt and timing-boundary qualification bound by canonical integration.

The existing [`interfere`](../../crates/holonics/src/physics/wave/interference.rs) returns the coherent amplitude, coherent intensity, incoherent intensity and one aggregate cross term. It exposes no individual pair reading. The recovered Lean owner, [`cross_is_the_difference`](../../lean/Holonics/Physics/Wave/Interference.lean), already proves the consumed identity:

```text
coherent = Σ_j u_j
intensity = |coherent|²
incoherent = Σ_j |u_j|²
cross = intensity − incoherent = 2 Re Σ_(j<k) conjugate(u_j) u_k
```

[agent-inferred] The existing return can read its cross term by exact subtraction after the two required sums. The Rust owner now does that. Its public signature and `GaussianRat`/`Rat` carriers stay the same. The coherent amplitudes still join before intensity is read; no phase, remainder, grain or adaptive exact arithmetic is discarded. The implementation removes `N(N−1)/2` Gaussian pair products and their rational accumulation. It requires a linear number of exact arithmetic operations; the bit cost of each operation still depends on the input. This is the existing mathematical relation, not a new predictor or a claim of useful intelligence.

The native producer and consumer agreed the exact two-path ownership before edits: `physics/wave/interference.rs` and `physics/wave/tests.rs`. The active native derivatives and consumer consolidation are protected. No worktree, Git transaction, push, paid runtime or GPU run was used. Full-repository recovery found direct callers only in the wave tests, with the public reexport in `physics/wave.rs`. Consequently this read establishes a library component cost ordering, with no Athena/HNN runtime result. The atlas row `wave.interference-identity` already names both the Lean identity and Rust owner; its qualified computational annotation is supplied as a proposal in the receipt for the canonical owner.

The fixed correctness control compares **every returned field** with the original implementation's operation order: separate coherent and incoherent sums, explicit conjugate pair enumeration, then multiplication of the aggregate pair sum by two. Empty and singleton joins, rational complex amplitudes, cancelling prefixes, negative cross terms and amplitudes wider than a machine integer are covered. Existing common/relative phase and wave controls also pass. The final artifact passes `20 = 2²·5` wave laws, with one cost test intentionally ignored in that run. Its separately invoked cost test passes `6 = 2·3` matched cases. The required Gate passes workspace/all-target checks, guard lints and `77 = 7·11` doctests. Lean source was recovered and unchanged; no new Lean check or formal theorem is claimed.

The [receipt packet](receipts/2026-10-14-exact-aggregate-interference/README.md) binds the exact two-file patch to base `48f82ad95a4faa8a33913cd1452e18825d25412c`. Its patch SHA-256 is `625ea60afbbe17a388f1275e6e7274fae92c478f5126efc815c17b41b8c7a1d8`; the final source-inventory SHA-256 is `32c70c022cb8dfbb5fb52372c633e62382a87365b3e4420d40d40c4d89483a9a`. The inventory has `1290 = 2·3·5·43` files and is explicitly **not** a compilation-input count. Cargo's compile-only artifact was copied into private execution custody before the direct test and cost reads. Its SHA-256 is `4f7f4098987a06ad30e1198c215b5c50069a838d9a401bb7cfa158a81eadb12a`; the source remained unchanged throughout. Live owned source equals that frozen source byte for byte.

The bounded cost control constructs two declared complex rational families, dyadic denominators and mixed denominators, at the following path counts. Each complete read includes the measured input setup plus the entire `Interference` return. The immutable input setup is measured once and charged to both hypothetical complete reads; the actual wrapper is charged separately. These are single unoptimized host reads, not a timing distribution. The arbitrary-precision dependency uses the workspace's existing optimization setting.

| Family | Paths | Original pair products | Aggregate setup + return, ns | Pair setup + return, ns |
|---|---:|---:|---:|---:|
| Dyadic | `16 = 2⁴` | `120 = 2³·3·5` | `235561 = 103·2287` | `701784 = 2³·3⁵·19²` |
| Dyadic | `64 = 2⁶` | `2016 = 2⁵·3²·7` | `275596 = 2²·68899` | `10016008 = 2³·173·7237` |
| Dyadic | `256 = 2⁸` | `32640 = 2⁷·3·5·17` | `1171695 = 3·5·7·11159` | `153748425 = 3·5²·17·120587` |
| Mixed | `16 = 2⁴` | `120 = 2³·3·5` | `154159` (prime) | `1172075 = 5²·173·271` |
| Mixed | `64 = 2⁶` | `2016 = 2⁵·3²·7` | `605775 = 3·5²·41·197` | `17983035 = 3²·5·7·57089` |
| Mixed | `256 = 2⁸` | `32640 = 2⁷·3·5·17` | `2398683 = 3·7·17·6719` | `287411928 = 2³·3·17·704441` |

All six exact outputs equal their enumerated references, and each aggregate complete read is shorter in this declared context. The [measurement](receipts/2026-10-14-exact-aggregate-interference/interference-v3/MEASUREMENT.json) keeps separate setup/operation contributions, returned numerator/denominator bit counts, exact ratios and factorizations. No process-memory reduction or universal compression/speed ordering follows.

Compilation and execution are charged separately. Final compile-only wall time is `39573518103 = 3²·7·628151081 ns`; direct wave execution is `1006127751 = 3·335375917 ns`; required Gate wall time is `72396773847 = 3²·2141·3757163 ns`; direct six-case cost execution is `481152157 = 23·2069·10111 ns`. The observed wrapper span before final postflight is `114326793110 = 2·5·8009·1427479 ns`, including its coordination/output remainder within that span; initial preflight and final verification/output are excluded and their elapsed duration is unmeasured. The cumulative measured child peak is `2317076 = 2²·373·1553 KiB`, including compilation, not benchmark-only resident memory.

Every pin used an isolated target, two CPU affinity slots disjoint from the active consumer's, a measured-peak-derived resident reservation of `2³² bytes` and a per-child address-space ceiling of `2³³ bytes`. Headroom was read before launch. The producer's Gate had released before final launch, and the consumer's resident reservation was included conservatively. Final headroom was `12874133504 = 2¹²·3143099 bytes`. The reservation is released; no jobs remain.

The initial development read passed the wave laws but had a mathematically equivalent reference helper with different operation order. That helper was corrected to the original order **before any cost reading**. The next frozen source omitted tracked notebook Rust modules used by an example and guard doctests: its wave laws passed, but its Gate failed, and the cost stage did not execute. The final source closure adds every base-tracked Rust/TOML/lock inventory item, preserves the exact scientific bytes and retains that failed receipt. Fixed final stage deadlines remained `120 = 2³·3·5 s`, `60 = 2²·3·5 s`, `180 = 2²·3²·5 s` and `60 s`; no deadline was raised. Their exact measured/deadline fractions are retained in the packet. The prior development compiler reading and rounded wave reading informed agent-inferred projections; they were not certified per-unit upper bounds. No unchanged-code build or timing repetition is planned. Review, the qualified atlas annotation and serialized canonical integration remain with their owners.

**Timing boundary qualification following independent review:** The reported wrapper readings end before final postflight hashing/verification and final receipt/reservation/output emission; they are not inclusive entire-process elapsed times. The development sum likewise adds only those observed spans. No final-postflight duration was measured. The [explicit timing-boundary note](2026-10-14_THE_INTERFERENCE_WALL_TIMER_EXCLUDES_ITS_FINAL_POSTFLIGHT.md) preserves the accepted readings, source and packet bytes and qualifies the roughly four-minute-thirty-second summary.
