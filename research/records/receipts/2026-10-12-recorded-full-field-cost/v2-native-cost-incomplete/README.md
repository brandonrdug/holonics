Private full-field profile for the parent's single native lane. Not built or run by the harness author.

`SOURCE.json` pins the accepted v3 library to `8f787165f503ba4c84ce19a64703ef362a65c48b` and records the verbatim bank constructor extraction. Its 278 library source files matched that pin. The standalone package depends on the immutable v3 snapshot, not the active dirty checkout. Public source dependencies are `holonics`, `num-bigint`, `num-traits`, and `rayon`; release optimization/LTO match the repository.

From the producer checkout, after the parent claims its native lane and reserves 8 GiB:

```sh
cargo build --offline --release --manifest-path .local/takeover-01a130a8/full29-profile-v2/Cargo.toml --target-dir .local/takeover-01a130a8/full29-profile-v2/target -j 4
python3 .local/takeover-01a130a8/full29-profile-v2/run.py "$CALIBRATION_S16_PATH" "$CALIBRATION_SAMPLE_OFFSET" 4
```

The parent supplies the raw path and exact offset. The wrapper never records that path, never reads labels, preserves one complete log and receipt, and refuses to overwrite previous evidence. The offset names a cold calibration fragment: no earlier trajectory or clock continuity through omitted input is asserted. Exactly 64 contiguous samples are read, including any zeros present, without searching for a favourable span.

Before pressure movement the harness measures the zero-budget founding census and identical rebuild, actual solved chart coefficients, weights, forms, recording law, native cold opening, and receiver's two-full-tick Word declaration. It checks the finite bound's preconditions. It separately times cold setup, then runs 32 named blind Words with a single J admission and no comparison/publication. Each unit reports native/measurement time, J numerator/denominator maxima, coordinate and total semantic bits, counts, actual clock, and RSS/HWM. It reports coefficient row norms/certificates rather than fabricated arithmetic-operation counts.

The first complete measured development Word fixes the subsequent per-unit upper bound. A later exceedance, a projected finish beyond the fixed 180000 ms deadline, or an RSS reading beyond the declared cold-baseline-plus-307606528-byte allocation MODEL stops with exit 2 and explicit incomplete projection evidence. This is deliberately distinct from a typed law/budget refusal (exit 1); the outer timeout is unchanged. The wrapper itself creates no resource lease or cgroup; the parent supplies them. Neither a completed calibration nor the finite carrier policy accepts full-corpus execution or useful learning.


V2 corrects the failed v1 preflight, without changing the library, input extent, 180000 ms deadline, or 8 GiB reservation. `Operands::build` passes `WordLattice::chart()` to `junction_weights`: executed participation weights are on Lc32, not transient Lw11. The stored weight is `1 − sum(rounded contact weights)`; it and every incident contact are included, so the sum remains exactly one. V2 reconstructs that same native function and checks executed, exact and certificate equality, in addition to positivity and the correct dyadic denominator.

The conservative homogeneous coefficient denominator is now `2^(Lc+Lc)=2^64`; forcing still consumes actual Lw11 contact state/midpoint and the factor direction, hence `2^(Lc+Lw+2)=2^45`. With unchanged finite amplitude bound `|J64| ≤ 2^392`, the carried denominator divides `2^(64*64+45)=2^4141`: numerator ≤4534 bits, denominator ≤4142 bits. The finite semantic allowance is `C_Theta + 15360*8676 + 462 = C_Theta + 133263822` bits. This repairs an incorrect derivation; it does not permit another pressure sample or publication.

Allocation MODEL, using the measured v1 `sizeof(Rat)=64`, separates these byte contributions:

- Eight widest limb-payload equivalents: `8*15360*1088 = 133693440` (71 numerator +65 denominator 64-bit limbs per widest ratio; conservative working-capacity versus tight-clone accounting).
- Five live value-vector bodies: `5*15360*64 = 4915200`.
- Estimated allocator block headers: `5*15360*2*16 = 2457600` (16 bytes per block is a stated host estimate, not an API or theorem).
- Five founding material-body equivalents: `5*20870*64 = 6678400` (conservative cold/snapshot/local constitutive bodies; unchanged one-limb coefficients).
- Four operand-body equivalents: `4*(1122336+16128+6400+1152) = 4584064` (ring matrix/row/chart series, contact series, scalar recorded coefficient series, and participation/reference series).
- One serial material-direction stage, conservatively eight S160 state-body equivalents: `8*160*(64+1088) = 1474560`.

Their sum is153803264 bytes. Exterior forecasting uses twice that body estimate,307606528 bytes above measured cold RSS, to account for currently unmeasured structure/Vec headers, allocator slack, temporary reduction/gcd storage and thread runtime effects. That uncertainty factor is an explicit allocation-model inference, not a constitutive bound or a semantic-bit-to-heap identity. Actual RSS/HWM determines whether the forecast holds; an exceedance remains incomplete projection evidence. This corrects the old128MiB model before launching; it leaves the8GiB resource reservation and180s deadline unchanged.
