# G13 finite-bath diagnostic and Thermal consumers accepted

[formal-checked] The exact G13 source for `Physics/Thermal/Exchange`, SHA256
`5c44e3728d63edc56c46fb75b0adc52971b019471a7c1695a47731a1957546bb`
(`21278` bytes), passes the whole twelve-query owner audit. Every query reports
only `propext`, `Classical.choice` and `Quot.sound`. The actual maintained
`Holonics.Physics.Thermal` aggregate and its `ViscousPort` consumer were freshly
built against the accepted owner; its source and object parts remained unchanged
through the consumer and complete import postseal.

The candidate is copied byte for byte from Claude's
`a10a45110740a00bd55793a6d865d56ce0687abc`. Its existing producing core is
byte-identical to the accepted base; all old declarations remain. It adds the
`Mathlib.Analysis.SpecialFunctions.Complex.LogBounds` import and five statements
under the existing owner:

- `cell_entropy_lt_reservoir`: for positive capacity and positive initial and
  final energies, with distinct energies,
  `C log(U'/U) < (U' − U) C/U`.
- `drawn_cell_entropy`: for nonzero `C,T`,
  `C log((CT − TQ)/(CT)) = C log(1 − Q/C)`.
- `finite_bath_destroys_entropy`: for `C > 0`, `Q ≠ 0` and `Q < C`,
  `Q + C log(1 − Q/C) < 0`.
- `finite_bath_fixture`: `1/4 + 2 log(7/8) < 0`, with capacity `2`,
  heat `1/4`, energy `6 → 21/4` and temperature `3 → 21/8`.
- `reservoir_entropy_limit`: for fixed real `Q`,
  `C log(1 − Q/C) → −Q` as capacity tends to infinity.

The strict negative reading diagnoses applying an ideal-reservoir,
single-temperature reversible protocol to a temperature-changing finite cell.
It keeps the declared heat/capacity chart and the hypotheses above. It is not a
claim of a physical second-law violation. The HNN thermal/phase,
moving-support and coupled-bath joins remain open. Rust G13 gates and scientific
protocol measurements have their own evidence; these Lean checks do not repeat
or extend them.

[agent-inferred] The source, actual import consumers and replacement provenance
were fixed before admission. A readonly Lake plan found only the changed owner
stale, with its dependencies ready. Validation used a private clone of the
accepted source/cache namespace, preserving the completed Conductive owner,
Framework.Physics consumer, sources and cached parts. Neither completed
Conductive check was repeated. Actual `Thermal` and `ViscousPort` callers and
`TwoCellEntropyTransport` were unchanged source bytes.

The [terminal acceptance](receipts/2026-10-11-g13-thermal-exchange-native/CURRENT_VALIDATION.json)
binds the exact source, selectors, actual consumers, complete import graph and
every cleanup/release grade. Readings retain their exact units and their
measured-to-projected ratios:

| Unit | Measured wall ns / fixed projection ns | Aggregate CPU ns | Group peak bytes |
|---|---|---|---|
| Readonly owner plan | 7944335237 / 60000000000 | 7694502000 | 1374601216 |
| Complete owner import preparation | 10479491013 / 60000000000 | 10389624000 | 461611008 |
| Whole twelve-query owner | 16053817309 / 180000000000 | 15762710000 | 3931201536 |
| Actual Thermal and ViscousPort | 9329569719 / 180000000000 | 9228606000 | 813264896 |
| Complete consumer import postseal | 10536245136 / 60000000000 | 10457030000 | 461467648 |

The owner compiler itself took `12523365926` ns. Preparation, control, cleanup
and release are separate measured work. The private source/cache clone took
`3036503132` ns. One CPU and the existing `8589934592` byte group ceiling were
fixed for every native stage; the unmeasured owner and new consumer read used
the existing `180000000000` ns development allowance. No projection, deadline,
memory or concurrency limit was raised. Child-RSS and memory-controller group
peak readings are distinct and both remain in the raw lifecycle receipts.

The final postseal binds `5139` modules and `31477` paths in the actual ordered
namespace. It reuses source-SHA-matched parsed headers, independently validates
all selected consumed source/part identities and preserves the full graph.
It does not infer the graph from lexical imports alone or accept stale objects.

The [archive manifest](receipts/2026-10-11-g13-thermal-exchange-native/ARCHIVE_SEAL.json)
pins the technical raw outputs, source bytes, selector grades, configurations,
import seals and lifecycle receipts. Large streams and graphs are lossless
gzip with both original and archived hashes. Pre-execution predecessor
configurations remain labelled as unlaunched; the executed readonly plan is v2.
Private mailbox envelopes and release-body messages stay locally retained
outside this export. Terminal release to Opus was delivered after the final
postseal and cleanup; no further native job was launched.

Validation-only package controls are restored to the exact canonical
configuration. The accepted source's pre-check comments are retained verbatim
to preserve its proven hash; this record and the native receipts supply the
completed grade. Canonical integration belongs to the coordinator. This local
change exports only G13's exact source, atlas rows and evidence; completed
Conductive integration and earlier failed receipts remain untouched.
