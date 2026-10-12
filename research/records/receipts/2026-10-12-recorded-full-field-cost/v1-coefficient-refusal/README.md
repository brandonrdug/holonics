Private full-field profile for the parent's single native lane. Not built or run by the harness author.

`SOURCE.json` pins the accepted v3 library to `8f787165f503ba4c84ce19a64703ef362a65c48b` and records the verbatim bank constructor extraction. Its 278 library source files matched that pin. The standalone package depends on the immutable v3 snapshot, not the active dirty checkout. Public source dependencies are `holonics`, `num-bigint`, `num-traits`, and `rayon`; release optimization/LTO match the repository.

From the producer checkout, after the parent claims its native lane and reserves 8 GiB:

```sh
cargo build --offline --release --manifest-path .local/takeover-01a130a8/full29-profile/Cargo.toml --target-dir .local/takeover-01a130a8/full29-profile/target -j 4
python3 .local/takeover-01a130a8/full29-profile/run.py "$CALIBRATION_S16_PATH" "$CALIBRATION_SAMPLE_OFFSET" 4
```

The parent supplies the raw path and exact offset. The wrapper never records that path, never reads labels, preserves one complete log and receipt, and refuses to overwrite previous evidence. The offset names a cold calibration fragment: no earlier trajectory or clock continuity through omitted input is asserted. Exactly 64 contiguous samples are read, including any zeros present, without searching for a favourable span.

Before pressure movement the harness measures the zero-budget founding census and identical rebuild, actual solved chart coefficients, weights, forms, recording law, native cold opening, and receiver's two-full-tick Word declaration. It checks the finite bound's preconditions. It separately times cold setup, then runs 32 named blind Words with a single J admission and no comparison/publication. Each unit reports native/measurement time, J numerator/denominator maxima, coordinate and total semantic bits, counts, actual clock, and RSS/HWM. It reports coefficient row norms/certificates rather than fabricated arithmetic-operation counts.

The first complete measured development Word fixes the subsequent per-unit upper bound. A later exceedance, a projected finish beyond the fixed 180000 ms deadline, or an RSS reading beyond the declared cold-baseline-plus-128-MiB allocation MODEL stops with exit 2 and explicit incomplete projection evidence. This is deliberately distinct from a typed law/budget refusal (exit 1); the outer timeout is unchanged. The wrapper itself creates no resource lease or cgroup; the parent supplies them. Neither a completed calibration nor the finite carrier policy accepts full-corpus execution or useful learning.
