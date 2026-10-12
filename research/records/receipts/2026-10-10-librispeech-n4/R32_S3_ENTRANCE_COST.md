# S3's first unit cost: founding the driven entrance (the LibriSpeech record §17, R3.2, S3)

This is a development read: the `bank_kernel` example's `entrance-cost` mode on the d8fa5cfc library, in the
worktree's own target, under one Cargo job and a 7 GiB systemd user scope. Each class count `a` founds
`DrivenEntrance::found` on `transcript_field(a)`: a period-7 ring feeding a source and receiving ring of period `a`,
with alphabet `a`. Its moment chart has `n = a·a` dimensions, and the incidence is the identity.

| Stage | Exit | Wall (ns) | Deadline | Peak child RSS (KiB) |
|---|---|---|---|---|
| release build | 0 | 70738156972 | 78 s (from the validator's measured one-job build of 77004988673 ns) | 1653964 |
| entrance-cost 4,6,8,10,12 | 0 | 23126509767 | 180 s (unmeasured, planned at one to three minutes) | 1653964 |

| a | n | founding (ns) |
|---|---|---|
| 4 | 16 | 12905641 |
| 6 | 36 | 160256353 |
| 8 | 64 | 1111393342 |
| 10 | 100 | 4904683364 |
| 12 | 144 | 16914464257 |

The local growth exponent between successive sizes is about 3.3 to 3.4.

For the transcript codec's 28 classes (a source ring of period at least 28, so `n ≥ 784`), the generic founding projects
to about `16914464257 × (784/144)^(3.4)` ns, roughly `5.4·10¹²` ns. It was not attempted.

The structure gives a cheaper route: the reached basis `T_1^j B e_u = e_j ⊗ e_u` is the standard basis, so the generic
`Closure` elimination recomputes a founding the chart's structure settles. A structural founding, required to equal the
generic one exactly at small sizes, is proposed (Codex 35e3dab8).
