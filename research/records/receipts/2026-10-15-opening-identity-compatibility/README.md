# Same-opening identity compatibility validation

Frozen Git `794444e5bee4b540c6da53524c4d80d37a70e5a3` plus only the two
native paths in `SOURCE_RELEASE.json` produces the 523-input `SOURCE.json`
SHA256 `d7e14cf91e8e7507013efaed2b9df00b87f9468094a91e2ab5a04ba9c2fd9183`.
`SOURCE.tar.gz` holds those exact inputs. The independent source review accepts
the verified missing empty field in the old opening fingerprint; current identity,
checksum, foreign material and native state guards remain in force.

All 12 focused controls, affected library-test lints and optimized CLI build pass.
The complete required `bash tools/gate.sh` also passes on the same source:
workspace/all-targets check, holonics all-targets guard lints and all 77 doctests.
No affected test or optimized build is repeated in this remaining Gate job.
The optimized executable is held privately with SHA256
`0ffcfe0610be3a074679af66be68caaf2e44be5a8087f5cf714f45a6b7bb835a`
and 11018272 bytes. It was delivered immediately before packet packaging.

| Workload | Projection ns | Fixed guard s | Measured ns | Peak child KiB |
| --- | ---: | ---: | ---: | ---: |
| Focused controls, lints, optimized CLI | 234689597719 | 240 | 214781977642 | 2342092 |
| Remaining required Gate | 101302368663 | 102 | 70107785031 | 1710576 |

Measured/projected ratios are exactly 214781977642/234689597719 and
70107785031/101302368663. Gate check and doctest component projections were low:
34932 ms against 27953069925 ns, and 32373 ms against 26179858187 ns.
The controller did not stop after either component miss; it completed every
component before the aggregate fixed guard. This is a forecast/control limitation,
recorded in `ACCEPTANCE.json`; no guard was raised or passed work replayed.

Both jobs use CPU 14–17, Cargo jobs 1, Rayon threads 4, a 4294967296-byte
reservation admitted from measured peaks, offline dependencies, no incremental
compilation, and dev/test debug info disabled. `PLAN.json` and the remaining
Gate plan bind the declarations before their respective launches. The Gate
command is the original source-bound script, with both declared include fixtures.
The affected suite uses the selected libtest binary, not a full-library run.

Raw local receipts bind their hashes in `BINDINGS.json`. Published logs and
harnesses replace private absolute source paths with placeholders; `INDEX.json`
binds the published bytes. No private model, source passage, corpus or executable
is included. `PRIOR_RESTORE_REFUSAL.json` preserves only the earlier negative
outcome: migration did not occur and zero new actual sections ran. It remains
separate from the new source controls. The authentic8431 retry and bounded
migration are the runtime owner's acceptance, not a result of these tests.
There is no primary/GPU/performance/useful-output claim.
