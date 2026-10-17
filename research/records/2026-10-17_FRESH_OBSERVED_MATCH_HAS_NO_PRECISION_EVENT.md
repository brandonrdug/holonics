# Fresh matched observed-continuation diagnostic

Both predeclared arms completed once, with the same binary, initial material, population 65536,
A→B/C→D fixture, 256 zero key bytes, reception carry and one-octet release cap. Pair-norm was
absent. Integrated elapsed 25.328 seconds; fixed control 24.891 seconds. Each remained below
its own fixed 60-second ceiling, peak RSS 54,828 KiB, exit 0. Private locked build passed in
37.731 seconds under 180 seconds, peak RSS 1,542,056 KiB.

All 16 integrated precision checks returned None. Initial states match byte-for-byte and final
states match byte-for-byte. Every per-cell native receipt matches after changing only the
explicit checked flag. There are no final material/current/carry/ledger differences to partition.
Both question-end releases in both arms are raw classes [0,0], lossless pieces [End], display
⟨end⟩, and stop reason declared_cap. No generated class taught the trunk.

Deposition advanced commits 0 through 16, with nonzero stepped entries after the first class.
This records actual native updates, not useful learning. Natural precision publication did not
occur, so its effect is unmeasured here. Seeded unit controls establish publication correctness
separately and were not used to alter this fresh fixture. No GPU or indefinite-capacity claim.

`summary.json` contains exact state hashes, commands, resource receipts, per-cell times, chosen
stepped-entry counts and commit sequence. The full native receipts retain the exact chosen
steps and balances. `execution-pins.json`, `source_hashes.tsv`, `features.txt`, lockfile and diffs
pin the source, dependency resolution, instrumentation and fixture. `arms/` preserves both
complete stdout/stderr, initial/final states and exit/resource receipts. `raw-generation.txt`
is a standalone raw-output receipt. Original cp4 remained immutable and was not a seed.

Repository receipts: `receipts/observed-matched-20261017/`. Complete private archive:
`.local/observed-precision-receipts/observed-matched-diagnostic.tar.gz`, SHA-256
`a53b6d1ba90b047338aca9b187fc8dd25c49705f34f9469f161c47f71a68191c`.
Integration code checkpoint: tree `ee58aabbeb853c061c97c999603fdfe1a70e8db6`;
delta patch SHA-256 `e87c22b03a4802ff4e4b8c339b5e1561fa5e15928d47f17dbe968a6143fd2b0a`
against tree `60b85f958fb277b7ad1dd30ae3d76e9e64fedb18`.
Independent feature/leakage auditor rechecked both completed receipts and all binary/source pins.
