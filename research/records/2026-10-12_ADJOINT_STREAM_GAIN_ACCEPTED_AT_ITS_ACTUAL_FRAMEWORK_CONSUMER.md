# Adjoint stream gain accepted at its actual Framework consumer

**Date:** October 12. **Issues:** #62, #73. **Grade:** [formal-checked], scoped to
`Holonics.HolonCore.adjoint_stream_gain` and its actual `Framework/HolonObject` consumer.

The accepted source is `aec581e9964b8600b13a4e4c633e427a5bd99780`, based on local
`f1fa07fbc49bc6a92517e4bb7c1825480a9c0328`. The local formal integration is `12c3e93ab`.
The two scientific files match the accepted source byte for byte; the four other protected formal
owners and every compiled crate input remain unchanged. No accepted native check was repeated.

The existing `Holon/Deposition` owner states the conditional finite-stream relation once:

```text
Σ_j ‖Σ_τ Φ_jτ δ_τ‖² ≤ κ Σ_τ ‖δ_τ‖² for every δ,
Σ_j ⟨Σ_τ Φ_jτ δ_τ, c_j⟩ = Σ_τ ⟨δ_τ, r_τ⟩ for every δ,
κ ≥ 0
⇒ Σ_τ ‖r_τ‖² ≤ κ Σ_j ‖c_j‖².
```

The sole Lean validator accepted the exact owner and the actual Framework import/module audit.
Each new scoped selector uses only `propext`, `Classical.choice` and `Quot.sound`; no `sorry`
was found. The consumer's existing 180 queries are retained raw, not reported as new acceptance.
The matching source/import seals, terminal cleanup, capacity guard and lease release passed.

| Read | Measured wall ns / fixed projection ns | Peak resident bytes |
|---|---|---|
| Owner stage | 19855963493 / 81853643655 | 4549087232 |
| Framework consumer v2 stage | 9890025953 / 40355082738 | 4534652928 |
| Consumer exact-source compile | 7480519467 / 8092727016 | See whole-stage reading |

The original consumer runtime-v1 read remains **INCOMPLETE**: a newly unadmitted Rust lane
changed shared-capacity custody. It ended at 8345464403 ns against 40355082738 ns, with
peak 3199578112 bytes and terminal cleanup/release. This was not a mathematical or projection
failure. The already accepted owner was not repeated; the consumer v2 used the same source,
projection, one CPU and 8589934592-byte reservation after the capacity relation was declared.

The [durable receipt](receipts/2026-10-12-adjoint-stream-accepted/README.md) preserves the
accepted scientific archive, handoff and export controls, exact hashes and original incomplete
evidence. Private mailbox envelopes and raw private conversations are excluded. The original
F9 archive and failed grades are unchanged.

**Scope.** This proves the conditional finite adjoint-stream gain bound at its actual formal
consumer. It does not validate Rust contact publication, the physical contact return, primal
Passage removal, general future-sufficient retention or a tape-free HNN. Those consumers keep
their separate source and native acceptance.

**Integration choice [agent-inferred].** Preserve the accepted source and evidence without
replaying unchanged native work, applying the mailbox protocol's receipt-reuse rule and the
prototype lesson W1. Keep the incomplete read separate, applying the short-loop requirement that
a failed or incomplete read is never upgraded by a later result.
