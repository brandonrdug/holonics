# Signed strain and passive D: exact V5 validator receipt

Frozen full source `9866c2caa790626f22e794b321f04608723922c4ea1d24380eaf5e68e404eecb` has 528 verified inputs. Owner source `18e9ac4174e629a5798b0583cc01b9d3ac26da29bb03b121fe49b01583544026` is exactly seven paths over Git `88e77ffe0cee97256199a7da505f1d393537136e`. Production bytes are identical to V2/V3; V5 changes the two test files. V4 never launched.

Nine focused controls and 42 affected controls passed. Required Gate components passed on the same unchanged source: workspace/all-targets check, all-targets guard lints and all 77 library doctests. The original Gate attempt remains incomplete: guard lints passed but exceeded its component forecast, so the controller stopped. Inspection of that retained log found no doctest execution. Only the unexecuted doctest component then ran at its original measured 33-second guard. No passed component was replayed and no guard was raised.

| Partition | Measured wall ns | Projection ns | Fixed guard s | Peak child KiB | Result |
| --- | ---: | ---: | ---: | ---: | --- |
| Compile and focused 9 | 62661358152 | 195351430667 | 196 | 2664176 | PASS |
| Affected 42 | 7556562943 | 120000000000 | 120 | 112560 | PASS |
| Original Gate attempt | 82341585050 | 116290000000 | 117 | 1874108 | Incomplete; check and lints PASS |
| Remaining doctests 77 | 31540296805 | 32373000000 | 33 | 1778904 | PASS |

`RESULT.json` gives separate compile and focused-control timings; `ACCEPTANCE.json` records each measured/projected ratio as an undivided integer pair. The original check took 32714 ms and guard lints 49527 ms; the latter exceeded its prior 48985 ms projection.

Observed original 16-target window:

```text
standing_partition offered=0 admitted=0 later_faces_changed=0
```

Separate actual one-Holon M=-I, k1 canonical physical field, complete four-target mechanism control:

```text
standing_partition offered=1 admitted=1 later_faces_changed=1
```

The same-issued strict Standing turn, final existing publication, later flow, refusal/cold continuation and lower-owner assertions passed. The original zero-offer window is not graded as successful learning. Some interval/enclosure values were checked by assertions without printing their exact endpoints; that evidence limitation is retained without a rerun. These controls establish the scoped mechanism, not general usefulness or a universal theorem.

`SOURCE_RELEASE.json` gives the exact source allowlist and protected co-owned seams. `SOURCE.tar.gz` reproduces every input in `SOURCE.json`. `BINDINGS.json` associates the published path-redacted logs with raw retained originals. The preserved libtest executable is held privately at the `BINARY_CUSTODY.json` location, with SHA256 `70f0c415a5d547c4cf546f31fc567c3d769fa747ad352a58ac97b9080053fcb4` and 95265464 bytes. No optimized CLI was requested or built.

`FOCUSED_OUTCOME.json` is a retained preliminary receipt produced before Gate; final status is in `ACCEPTANCE.json`. V1-V3 failed receipts and the original incomplete Gate receipt remain preserved. No primary, GPU or performance run was made, and live source was not overwritten. No staging, commit or push was performed by this validator. The source owner holds record/atlas integration; this packet alone does not grade a different merged source.
