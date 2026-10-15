# Single native split at authentic migration widths

Exact diagnostic source `71f851aa0515d9b1095a0090a0e295a6e5df0defceea60a842d66e36ef898be3`
has 524 inputs: accepted Git71cb3bfb plus native arithmetic19d19b03 and a
separately bound instrumentation/authentic-width test overlay. `SOURCE.tar.gz`
contains the exact compiled inputs. `NATIVE_SOURCE.json` and
`PROFILE_AND_WIDTH.patch` distinguish the arithmetic correction from observers.
This is source custody for the tested diagnostic; it does not stage canonical.

All 25 focused controls pass: small exact signed/clamp/old-bound equivalence,
constructive authentic-width migration, native pending/cold/capture/foreign
admissions, and CLI same-cursor migration/atomic capture. The optimized CLI
build passes and was handed off immediately. Its SHA256 is
`c5eaa5c922e9fc04a2ec8008d90f52a69c337037a79c82587ff06eb72d444525`
with 11086456 bytes. Required workspace/alltargets check, alltargets guard lints
and all 77 doctests pass on that identical source.

The width fixture copies structural metadata only. Its 16 Map remainders span
1406784..1551177 numerator bits and 1408032..1552424 denominator bits, with
2-adic denominator valuations 1240..1246. They are constructively canonical:
odd n and d=(n*2^gap+1)*2^v imply gcd(n,d)=1. No full-width GCD constructs them.
Map mesh1246, native clock8431 and next gamma length27 give fine1273. All16
Gram carries already fit fine34. Exact signed parts reconstruct their original
canonical operands through add_canonical; kept Map/Gram points are unchanged.
The result has16 Map parts, zero Gram parts and outward B=1/2^1273.

Actual development-libtest output:

```
migration_profile fixture=authentic_width_synthetic map_entries=16 gram_entries=16 map_denominator_bits_min=1408032 map_denominator_bits_max=1552424 map_mesh=1246 gram_mesh=7 fine_map=1273 fine_gram=34 map_parts=16 gram_parts=0 positive_parts=15 negative_parts=1 setup_ns=4302968 migration_ns=68562663 whole_ns=98794546
```

These timings include the opt-in observers and exact reconstruction checks.
They exclude actual saved-state parsing, full native/Reference admissions,
GramPD/chart reads and durable capture. They are not a measured speedup or
actual8431 migration result. The original180s timeout lacks phase attribution.

| Workload | Projection ns | Fixed guard s | Measured ns | Peak child KiB |
| --- | ---: | ---: | ---: | ---: |
| Focused compile and25 controls | 171694887077 | 172 | 77184588132 | 2296148 |
| Optimized instrumented CLI | 127214882336 | 128 | 119805449635 | 1847424 |
| Gate before forecast stop | 114474440551 | 115 | 83713289646 | 1779404 |
| Only unrun77docs | 32373000000 | 33 | 29592716165 | 1687540 |

Measured/projected ratios are the exact pairs above. Gate check passed in34618ms
and guard lints passed in48985ms. The latter exceeded its47169440551ns component
projection, so the controller stopped before docs. That raw Gate attempt remains
INCOMPLETE; only unrun docs then ran in their separately declared33s partition.
No passed test/check/lint/build was repeated and no guard increased. One optimized
controller SyntaxError prevented any command before correction; its prelaunch
refusal is retained. No source, test or compiler correctness failure occurred.

CPU14–17, Cargo jobs1, Rayon threads4, offline dependencies, no incremental
compilation and disabled dev/test debug info are bound in the harnesses. Every
job admitted a4294967296-byte reservation from measured peaks. Source hashes
were checked before/after each job. Published receipts redact private path
prefixes; raw local hashes remain in `BINDINGS.json`. No private state, source
passage, corpus, executable or mailbox traffic is published.

Enable `HOLONICS_MIGRATION_PROFILE=1` only for the sole runtime-owned diagnostic.
The output has stage/begin/end, integer elapsed_ns, index and operand widths;
no operand values. Inclusive/nested spans cannot be summed; scope_exit alone
is not success. Original checksum, identity, mesh, clock, GramPD, chart and
capacity guards remain. Runtime owns the authentic8431 restore/migration and
next8432 only after complete same-cursor capture. No primary/GPU run by validator.
