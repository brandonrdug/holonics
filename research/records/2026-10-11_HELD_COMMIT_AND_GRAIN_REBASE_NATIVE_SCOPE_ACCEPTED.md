# Held commit and grain rebase: the accepted native scope

[formal-checked] The exact three-source delta from `ed75a4fb35f32651031b1b11e52b2690bf9a3e61`
is integrated on canonical `3679ff7d7`. It changes `Holon/Deposition`, its actual
`Framework/HolonObject` consumer and `HNN/LatticeDeposit/Rebase`. Prior accepted
ComplexFluid, Conductive and Thermal sources and the canonical package controls remain
byte-identical. No mixed branch ancestry or private message is imported.

The held-state theorem uses the actual autonomous passive midpoint step and
`E(Q_(k+1), x_(k+1)) ≤ (1+ε_k) E(Q_k, x_(k+1))`, with `1+ε_k ≥ 0`, to prove
`E(Q_n,x_n) ≤ ∏_(k<n)(1+ε_k) E(Q_0,x_0)`. Both energies at the jump use the same
state and chart. The existing uniform-order theorem retains its statement and is
rechecked as the held theorem’s corollary. The rational witness `Q₀=diag(1,0), Q₁=I`
refutes every uniform bound at `e₂`, while the held `e₁` comparison passes at `ε=0`.

The rebase theorem states that a remainder above the finer half-unit lands a
nonzero coordinate, preserving the existing value-plus-remainder and clock laws.
Its Rust consumer is the scoped grain-following move. The actual material landing
and later receiving comparison belong to that separate consumer’s receipts, and
are not inferred from this formal check.

The [current validation](receipts/2026-10-11-f9-held-commit-native/CURRENT_VALIDATION.json)
keeps distinct grades: three Deposition queries, all 180 actual HolonObject queries,
twelve Rebase queries and the retained 28 LatticeDeposit provider queries report
only `propext`, `Classical.choice` and `Quot.sound`. The provider output was recovered
from its accepted producing partition rather than repeated. Complete accepted-subset
postseal binds 5017 modules and 30747 paths; all native units and the lease are released.

| Accepted unit | Measured wall ns / fixed projection ns | Aggregate CPU ns | Group peak bytes |
|---|---|---|---|
| Deposition owner and audit | 34378738838 / 180000000000 | 33902931000 | 3827793920 |
| Five prerequisite producers | 63356830766 / 204156049912 | 62881262000 | 2899619840 |
| Actual HolonObject consumer | 10239279567 / 180000000000 | 10105266000 | 830636032 |
| Twelve-query Rebase owner | 20787192328 / 180000000000 | 19042329000 | 4992196608 |
| Complete accepted-subset postseal | 12932328302 / 60000000000 | 12801200000 | 469692416 |

**The full HNN aggregate remains incomplete.** Its 54-module prerequisite partition
stopped at the Context.Tree compiler: `34831697329 ns > 34378738838 ns`, before
Tree query reports. Whole observed wall was `89445275696 ns` against the fixed
`1888714252974 ns` partition projection. The outer budget does not turn the failed
per-module projection into acceptance. No theorem counterexample is asserted;
the actual aggregate was not launched. Original failed inputs, outputs, stop
accounting and quiescent release remain in the archive.

[agent-inferred] The homogeneous module forecast was insufficient for this Tree
read. A source-law rewrite is not mathematically required to correct an execution
forecast. A subsequent measured workload forecast may admit an unchanged source,
with the original failure preserved and the new admission declared separately.
The archive retains the earlier coordination interpretation; it is historical
execution evidence, not a requirement to alter the law.

The [technical archive](receipts/2026-10-11-f9-held-commit-native/native-evidence.tar.gz)
contains the exact frozen source, native outputs, selectors, accepted object parts,
ordered import seals, lifecycle receipts and failed HNN grade. Its
[manifest](receipts/2026-10-11-f9-held-commit-native/EXPORT_MANIFEST.json) pins 302 entries;
all archive bytes were independently compared with the export. Twenty explicit
derived copies omit external harness argv, retaining original private hashes.
Raw private envelopes and release bodies are excluded; private originals remain
local. Scientific outputs and source bytes are unchanged.

Rust held-state publication, the held-momentum/chart/work join and full dormant-mode
reconstruction remain open. This acceptance supplies their mathematics and the
actual formal consumer; it does not certify those runtime capabilities. Source
pre-check comments remain byte-identical so the accepted source hashes stay exact.
