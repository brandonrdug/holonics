# Ring columns: receipts (October 12)

Record: [the ring element returns through its live columns](../../2026-10-12_THE_RING_ELEMENT_RETURNS_THROUGH_ITS_LIVE_COLUMNS.md).
Refs #73 #62.

## Pin 1: equality evidence (development reads)

Worktree `ring-columns-20261012` from main `95218fb0a`, built in its own target (a reflink copy of the main
checkout's, so only the changed crate rebuilt). One Rust lane; the test binary's worker threads are the
default pool (not capped). These are development reads, not the seal.

| Read | Projection | Deadline | Measured wall | Peak resident | Result |
|---|---|---|---|---|---|
| type check (`cargo check --lib --tests`, `-j 12`) | 1–3 min, unmeasured | 900 s | 16,536 ms | not read | one ambiguous trait call, fixed |
| first test build and run (`pin1_first_read.txt`) | 1–3 min, unmeasured | 900 s | 37,216 ms (build 35.53 s) | not read | every entry equal; the run failed on its own nonzero assertion under the first-station mask at Rest, where both returns are zero (record §3) |
| corrected build and run (`pin1_dev_read.txt`) | 37,216 ms measured | 600 s | 21,660 ms (test 10.95 s) | not read | `ok`: 9 cases × 136 coordinates equal |
| the test binary alone, in a transient service with an 8 GiB ceiling (`pin1_service_read.txt`) | 11 s measured | 120 s | 11,006 ms (service runtime); CPU 72,306 ms | systemd's rounded summary `11.5M`; the reservation (8 GiB) is not the reading | `ok` |

Ratio of measured to projected: the corrected run 21,660 ms against the first read's 37,216 ms (the build
was incremental). The exact byte peak is not read here (no `/usr/bin/time` on the host; the service summary
rounds); the seal reads it exactly.

Nonzero entries per family (forward and reverse equal at every entry), of 136 coordinates:

| Opening | Stations compared | Passive | Contrast | Slice `u` | Slice `v` | Sheet |
|---|---|---|---|---|---|---|
| Rest | both | 32 | 24 | 32 | 24 | 8 |
| Rest | first | 0 | 0 | 0 | 0 | 0 |
| Rest | second | 32 | 24 | 32 | 24 | 8 |
| Received, no absorption | both | 32 | 32 | 32 | 24 | 8 |
| Received, no absorption | first | 16 | 16 | 16 | 12 | 4 |
| Received, no absorption | second | 32 | 32 | 32 | 24 | 8 |
| Received, complete absorption | both | 32 | 24 | 32 | 24 | 8 |
| Received, complete absorption | first | 0 | 0 | 0 | 0 | 0 |
| Received, complete absorption | second | 32 | 24 | 32 | 24 | 8 |

Gate 1 as a development read (`pin1_gate_tail.txt`): check 14,303 ms, guard lints 21,529 ms, guard doctests
23,026 ms (77 passed); 58,884 ms wall, under an 8 GiB scope ceiling (the reservation, not a reading).
Clippy's notes on the changed lines are the crate-wide `result_large_err` on `HnnError`, as on every other
`Result<_, HnnError>`.

The Lean counterpart `HNN/Word.reaction_stage_material_adjoint` is not checked here; its check is the sole
Lean validator's.

## Pin 2a with the covector ceiling: a failed consumer gate (development reads)

This source is preserved as it failed. Its ring covector scale is the element stream's ceiling
`c′_g = ⌈√(κ²_g‖g‖²)⌉` (`FiniteContactSpans` with an element injection).

The source was first edited past the failure, then reconstructed by inverse edits. The reconstruction
reproduces every printed line of the first read identically (`first_read.txt` against
`reconstructed_read.txt`: all ratios and every stepped and vanished family). This confirms the failure's
printed outcome. It is not a source-identity seal of the original, which was never committed. Reads ran at `-j 5`, with 4 test
threads, under an 8 GiB scope.

| Read | Deadline | Measured wall | Result |
|---|---|---|---|
| ring tests, first full read (`first_read.txt`) | 600 s | 25,531 ms (tests 17.21 s) | pass: oracle parity at all 6 ring compositions; landings below |
| the same, reconstructed (`reconstructed_read.txt`) | 600 s | 23,548 ms (tests 17.16 s) | identical output |
| exact-word Reference modules (`exact_modules_tail.txt`) | 900 s | 300,453 ms | 173 passed, 0 failed: no existing test reads ring landings, so none caught the freeze |
| two earlier reads (`earlier_reads.txt`) | 600 s | 41,202 and 22,106 ms | the oracle's readings were recorded on rayon workers (fixed: recorded on the composing thread); an aeon awaiting its close stopped cycle 1 (fixed: closed between cycles) |

Ring factor-family landings over three cycles, passive and slices on 2 rings (12 family-steps):
- **A (forward, ceiling): 0 of 12.** Every ring step is certified at `η ∈ {1/128, 1/64}` and vanishes.
- **B (reverse control): 5 of 12.**
- The published element material differs from cycle 0 on. The faces and carried change differ from cycle 1
  on.
- Every ceiling over the reverse scale lies in `[2^9, 2^13)`.

## Pin 2a repaired: the element-forcing population (development reads)

The repair replaces the ceiling by the exact per-return covector scale, read from the element-forcing
population. Reads ran at `-j 5`, with 4 test threads, under an 8 GiB scope (the reservation, not a
reading).

| Read | Deadline | Measured wall | Result |
|---|---|---|---|
| ring tests (`exact_read.txt`) | 600 s | 45,804 ms (tests 17.69 s) | pass: A and B equal at every cycle; ring families land 5 of 12 on both sides |
| exact-word Reference modules and every `variation::` test (`exact_modules_tail.txt`) | 900 s | 296,065 ms | 188 passed, 0 failed |
| gate 1 (`gate_tail.txt`) | 900 s | 44,064 ms | check, guard lints, 77 guard doctests: ok |

The population's work at each compare of A:

| Cycle | Parameter columns | Forcing columns | Column-ticks (admitted) | Peak column bits | Station bits |
|---|---|---|---|---|---|
| 0 | 136 | 8 | 276 (432) | 220,921 | 29,186 |
| 1 | 136 | 12 | 280 (444) | 659,906 | 172,394 |
| 2 | 136 | 12 | 280 (444) | 1,362,137 | 392,666 |

The exact byte peak of the process is not read here; the seal reads it.

## The Lean counterpart's check (the sole validator's)

Codex's validator ran `ring-material-adjoint-20261012-v1` at `7ba84db1c` (Word SHA
`9e257be4d9220ed4eb5b0692e3af49b4ae6ea684518f7d76aa0a1cc46c511ac9`). The conditional owner
`HNN/Word.reaction_stage_material_adjoint` passed, together with fresh import audits of its actual HNN and
default Framework consumers. Its axioms are only `propext`, `Classical.choice` and `Quot.sound`, with no
`sorry`.

| Stage | Wall | Peak group |
|---|---|---|
| Word owner | 22,421,248,244 ns | 4,726,579,200 B |
| HNN entry | 19,704,961,883 ns | 4,793,253,888 B |
| Framework entry | 27,333,343,718 ns | 8,589,934,592 B charged at the 8 GiB ceiling (child peak 7,172,337,664 B; 351 reclaim events, no OOM): a constrained charged peak, not an unconstrained measurement |

Every stage ran within its projection. The validator's durable receipts are in its own validation
directory. This grade covers the conditional pairing only, not any Rust consumer.

## Pin 2c: lattice Words (development reads)

Reads ran at `-j 5`, with 4 test threads, under an 8 GiB scope (the reservation, not a reading).

| Read | Deadline | Measured wall | Result |
|---|---|---|---|
| first lattice read (`first_read.txt`) | 600 s | 38,505 ms | refused at A's refine: `Carrier { an operand's coordinate beyond the 64-bit word }` (the chart's carrier against the exact columns), fixed by `Operands::executed_exactly` |
| ring tests with the transport on exact charts (`landings_read.txt`) | 600 s | 50,382 ms | pass: the residual identity on every entry at all 6 lattice ring compositions (379 entries moved by the split residual); published constitutions and carries equal at every cycle; ring landings 5 of 12 on both |
| full lib suite, before the newborn charge (`suite_prefix.txt`) | 2,700 s | 662,080 ms | 1,375 passed, 0 failed, 1 ignored, with every linear Reference read riding |
| ring tests with the newborn charge (`ring_read.txt`) | 600 s | 26,705 ms | pass; column-ticks 284/292/292 (exact) and the same on the lattice |
| gate 1, final source (`gate_tail.txt`) | 900 s | 43,342 ms | ok, 77 guard doctests |
| full lib suite, final source (`suite_final.txt`) | 2,700 s | 663,513 ms | 1,375 passed, 0 failed, 1 ignored |

The full suite's earlier wall was 465,075 to 485,930 ms at the default threads (return-columns receipt). These
reads ran at 4 threads beside the Lean validator's window, so the two walls are not comparable.

Correction to pin 2a's work reading: the column-ticks reported at `92ee88d8b` (276/280/280) omitted the
forcing columns' birth transports (8/12/12). The complete counts are 284/292/292, below the admitted
432/444/444. Pin 2c charges every newborn transport before any column moves.

## Pin 2b: the contrast samples read forward (development reads)

| Read | Deadline | Measured wall | Result |
|---|---|---|---|
| ring tests (`pin2b_contrast/ring_read.txt`) | 600 s | 33,691 ms | pass. Exact chain: A = B at every cycle. Lattice chain: asserted equal landings at equal `η`, equal published ring material, carries and compared faces, nonzero landings and moved entries; ring 0's contrast law separates below the lattice from cycle 1 (printed) |
| gate 1 (`pin2b_contrast/gate_tail.txt`) | 900 s | 26,105 ms | ok |
| full lib suite (`pin2b_contrast/suite.txt`) | 2,700 s | 671,042 ms | 1,375 passed, 0 failed, 1 ignored |

An earlier gate and suite on this pin's working source were stopped once the review asked for the
`unsplit` consolidation and the asserted lattice acceptance. Their readings are not cited.

**Receipt files.** The repository ignores `*.log`, so pins 1 through 2c committed only their gate tails and
this file. Every cited read is now committed under a `.txt` name. Each file is a filtered excerpt of its
local log, not a complete copy: the result and exit lines, the build lines, and the scientific outcome lines
(the cycles, landings, populations and errors). For example, `pin2c_lattice/suite_final.txt` is 276 bytes
of a 131,499-byte local log. These are development outputs. No source or compiler-input seal is claimed
(Brandon, October 12: proportionate receipts).

## M2 read forward: the ring population on a recorded Word (development reads)

| Read | Deadline | Measured wall | Result |
|---|---|---|---|
| finite-difference oracle (`m2_forward/oracle_read.txt`) | 600 s | 15,873 ms | pass: five free-ring coordinates in four families, each error falling by at least `2^9` per `2^10` step; the recorded ring absorbs its element perturbation |
| gate 1 (`m2_forward/gate_tail.txt`) | 900 s | 31,252 ms | ok |
| affected modules (`m2_forward/modules.txt`: variation, recording, prediction, physical, material tangent, word) | 1,200 s | 250,625 ms | 128 passed, 0 failed |

No production read rides a recorded Word yet: recorded compare and deposit still refuse (M2b is next). The full
lib suite was therefore not rerun for this law-only change. Its signed-tick change is covered by the
affected modules.

## M2b: a recorded Word's compare and deposit (development reads; filtered excerpts)

| Read | Deadline | Measured wall | Result |
|---|---|---|---|
| recording module (`m2b_recorded_compare/recording_read.txt`) | 600 s | 62,724 ms | 8 passed: the recorded compare and deposit run through the library's chain; three families withheld, typed; no recorded-ring locus reached; only the receiving map lands in one slot from rest; the recording continues exactly on the standalone port |
| gate 1 (`m2b_recorded_compare/gate_tail.txt`) | 900 s | 47,322 ms | ok |
| full lib suite (`m2b_recorded_compare/suite.txt`) | 2,700 s | 672,214 ms | 1,377 passed, 0 failed, 1 ignored |

After these reads, two documentation-only changes were made, applied before the commit: the declared chart
was carried into the public `Pullback` and `RingPullback` docs, and this receipt's excerpt wording was
corrected. No code changed after the reads.

## The adjoint-only sweep (record §5g; development reads; filtered excerpts)

| Read | Deadline | Measured wall | Result |
|---|---|---|---|
| pairing test (`sweep/pair_read.txt`) | 600 s | 29,601 ms (build included) | pass: `⟨λ, T_tχ⟩ + ⟨v̄₀, v_R(χ)⟩ = ⟨T_tᵀλ, χ⟩` in 8 cases |
| ring and recording modules (`sweep/ring_read.txt`) | 600 s | 49,092 ms (tests 25.76 s) | 13 passed: exact A = B at every cycle; the lattice residual identity on every entry (379 split-moved entries), equal landings, published ring material, carries and faces; recorded finite differences; recorded compare and deposit; pin 1's equality |
| gate 1 (`sweep/gate_tail.txt`) | 900 s | 40,024 ms | ok |
| full lib suite (`sweep/suite.txt`) | 2,700 s | 661,262 ms | 1,378 passed, 0 failed, 1 ignored |

Changed test families: one new test (the pairing), and the population readings' print lines (`swept ticks` in
place of `forcing columns`). No assertion was changed. After these reads, documentation-only changes were made
before the commit (the ring and reference docs, the atlas row, the record). No code changed after the reads.

## M2b repair: the recorded successor re-read (record §5f; development reads at `354924bd5`; filtered excerpts)

| Read | Deadline | Measured wall | Result |
|---|---|---|---|
| recording module (`m2b_successor_read/recording_read.txt`) | 600 s | 54,934 ms | 8 passed, the strengthened regression asserted: nonzero pressure; the receiving map moved; the published successor's re-read faces equal a fresh recorded refine of the same opening, recording and pressure on the successor, and differ from the ordinary undriven read; the later recorded face differs from the no-deposit counterfactual at the same recording point |
| the dropped-kept-read compare (`m2b_successor_read/after_read.txt`) | 600 s | 16,086 ms | pass: a recorded compare after a deposit re-reads its slot's passage and deposits again; the recording point unchanged |
| gate 1 (`m2b_successor_read/gate_tail.txt`) | 900 s | 43,776 ms | ok |
| full lib suite (`m2b_successor_read/suite.txt`) | 2,700 s | 663,621 ms | 1,379 passed, 0 failed, 1 ignored |

Changed test families: the M2b recording test's assertions (strengthened, nothing weakened) and one new test.
At `354924bd5` the `ring_parity` test module had lost its `#[cfg(test)]` to an insertion above it. It compiled
into non-test builds as unused thread-locals, with no effect on any reading. The gain pin restores it.

## The free rings' resonator gains read forward (record §5h; development reads; filtered excerpts)

| Read | Deadline | Measured wall | Result |
|---|---|---|---|
| first module read (`gains/first_read_failed.txt`) | 600 s | 58,082 ms | 11 passed, 3 failed: the element oracle enumerated gain coordinates (repaired: gains are `gain_parity`'s); the M2b test asserted a free loaded ring its fixture does not load (repaired: it asserts none returns) |
| final module read (`gains/module_read.txt`) | 600 s | 26,656 ms | 16 passed: pin 1 with gain entries; exact gain parity; lattice gain residual identity; recorded finite differences on 4 gains; zero gains where the receiver cannot see them; the recorded resident stages 4 free-ring gain steps, none lands |
| gate 1 (`gains/gate_tail.txt`) | 900 s | 44,166 ms | ok |
| full lib suite (`gains/suite.txt`) | 2,700 s | 658,738 ms | 1,381 passed, 0 failed, 1 ignored |

Between the first and final module reads, probes were added and removed and the two new tests took their final
shape; the suite and the final module read ran on the committed source.
| the gain landing (`gains/landing_read.txt`, after `69e01d1ac`; tests only) | 600 s | 27,231 ms | 17 passed: the pumped free ring's 4 gains are asserted held by the pumped reach; the unpumped free ring's stiffness gain lands, `1 → 129/128`, through the recorded successor, and the later recorded face moves against the no-deposit counterfactual at the same recording point |

The landing commit changes tests only (the library source is `69e01d1ac`'s), so its suite is not rerun.

## M7: the recorded resident's cold restore (record §5i; development reads; filtered excerpts)

| Read | Deadline | Measured wall | Result |
|---|---|---|---|
| recording, enforcement, executed and passage modules (`m7_cold_restore/modules_read.txt`) | 600 s | 44,169 ms | 33 passed, with the cold restore asserted (recording point, exact state bits, next faces, deposit, second save) |
| gate 1 (`m7_cold_restore/gate_tail.txt`) | 900 s | 25,616 ms | ok |
| full lib suite (`m7_cold_restore/suite.txt`) | 2,700 s | 671,387 ms | 1,383 passed, 0 failed, 1 ignored |

A first restore rebuilt the carry's operands on the charted solve. The asserted equality refused it, because a
bound recording runs its ring exact. The restore now rebuilds through `exact_resonator`, as binding does.
Changed test families: the held-recording test now asserts that save refuses an open pending slot (save
admits a held recording); one new test.

## The cost of one utterance on the joined bank (record §5j; filtered excerpts, no per-slot class sequence)

| Read | Projection | Deadline | Measured wall | Peak resident | Result |
|---|---|---|---|---|---|
| debug, 16 slots (`cost_read/dev16.txt`) | unmeasured, 1–3 min | 600 s | 18,194 ms | not read | 105–122 ms per slot |
| release, 64 slots (`cost_read/rel64.txt`) | unmeasured, 1–3 min | 1,200 s | 174,205 ms (build 2m51s); run 2,597 ms | 24,108 kB | largest slot 52 ms; save 322 µs, restore 2,704 µs |
| release, 4,096 slots (`cost_read/rel4096.txt`) | 4,096 × 52 ms = 212,992 ms | 300 s | 198,256 ms (ratio about 0.93) | 34,568 kB | largest slot 61 ms; 5,785 landed |
| release, the whole utterance (`cost_read/utterance.txt`, 500-slot checkpoints) | 31,439 × 61 ms = 1,917,779 ms | 1,920 s | stopped early at 655 s, slot 12,415 | 47,376 kB (read from the live process) | **incomplete**: the per-slot time overtook the bound (last 300 slots mean 60 ms, 84 over 61 ms); the successor grew from about 2.5 to 16.5 ms per slot |
| affected modules (`cost_read/modules.txt`) | — | 600 s | 39,720 ms | — | 30 passed, the cost read ignored as declared |

The projection error is the successor's growth, which the 4,096-slot read under-measured.
| gate at `a08b37c1f` (`cost_read/gate_refused_a08b.txt`) | — | 900 s | 25,930 ms | — | **refused**: guard 7, `std::fs::read` inside `hnn::tests`; the read moved to the example |
| the example, 64 slots, rayon default (`cost_read/example64_default_threads.txt`) | — | 1,200 s | 66,771 ms (with build); run 4,581 ms | 14,852 kB | the same 82 landed and state bits as the test; refine about 3× slower at every core |
| the example, 64 slots, 4 rayon threads (`cost_read/example64_r4.txt`) | — | 600 s | 2,691 ms; run 2,543 ms | 13,224 kB | equal to the test's read (2,597 ms) |
| gate after the move (`cost_read/gate_tail.txt`) | — | 900 s | 20,767 ms | — | ok |

## The successor's growth located (record §5j; diagnostic reads with temporary, uncommitted probes)

Each read is the example's `cost` mode at 4 rayon threads, in an 8 GiB scope:
- `successor_growth/deposit_readings_4096.txt`: the deposit's own readings at every 512th slot. Releases, forgettings and backtracks show no growing count; the receiving chart's exponent goes 17 to 23.
- `successor_growth/step_exponents_4096.txt`: step exponents do not shrink; curvature and alignment bits are flat.
- `successor_growth/stages_6144.txt`: `deposited_in`'s stages; only pass 2 grows (0.73 to 7.10 ms).
- `successor_growth/loci_6144.txt`: in pass 2 only `ReceivingMap(0)` grows (0.7 to 7.0 ms).
- `successor_growth/receiving_steps_6144.txt`: in the receiving map's linear step only the located prior's move grows (0.8 to 7.2 ms).
- `successor_growth/prior_bits_6144.txt`: the pair's exact sums grow from 1 to 8,618 bits (`A₀`) and to 17,243 bits (`S`); the member is `j = 0`, `k = 0`, held at the floor throughout.

The probes were removed before any commit. The probed reads ran 301,750 to 307,319 ms over 6,144 slots, and 194,560 and 195,448 ms over 4,096.

## J1: the source-role join (record §5k)

| Read | Deadline | Measured wall | Result |
|---|---|---|---|
| recording, strands and ring modules (`j1/modules.txt`) | 600 s | 48,060 ms | 20 passed, J1's asserted test among them |
| gate 1 (`j1/gate_tail.txt`) | 900 s | 22,683 ms | ok |
| full lib suite (`j1/suite.txt`) | 2,700 s | 670,485 ms | 1,384 passed, 0 failed, 1 ignored |

My first J1 assertion compared the faces, which read alike only because the receiving map starts at zero. The test now compares the receiving ring's carrier at its station.

## The receiving prior's pair carried on its grain (record §5l)

| Read | Deadline | Measured wall | Result |
|---|---|---|---|
| the repaired 6,144-slot diagnostic read (`prior_carry/repaired_6144.txt`) | 1,200 s | 333,498 ms; run 274,003 ms | `deposited` flat at 1.4–1.9 ms per slot (it had grown past 7 ms); slot means 42–45 ms; the same 7,439 landings; save 9,197 bytes |
| prior-carry module (`prior_carry/prior_module.txt`) | 600 s | 108,443 ms | 11 passed, with the carried pair's bounded bits (164 and 169, slacks 93 and 93, against exact sums of 23,476 and 23,551), all 192 decided members exact, and the held case |
| gate 1 (`prior_carry/gate_tail.txt`) | 900 s | 30,617 ms | ok |
| full lib suite (`prior_carry/suite.txt`) | 2,700 s | 671,831 ms | 1,385 passed, 0 failed, 1 ignored (before the held-case test, which is test-only and in the module read) |
| Lean, development (`prior_carry/lean_development_check.txt`) | 900 s | 36,115 ms | `Holonics.HNN.PriorCarry` builds and the new lemmas use the standard axioms. This is a development read; acceptance is the sole validator's. |

Failed drafts, preserved:
- The first slack added each exact rounding residual. Those residuals carry the terms' denominators, so the slack would have regrown the bits (Codex's catch). A diagnostic read on that draft was stopped before reading anything; the slack now adds dyadic bounds.
- My first bounded-bits fixture drew from a fixed set of denominators, and its exact sums stayed at 61 bits.
- My first held-case fixture set `S = 0`, which holds for want of curvature before any sign is read.

A creep of about 3 ms per slot over 6,144 slots remains outside `deposited`. Its owner is not yet located.

## The whole utterance on the repaired source (record §5l; filtered excerpt, 1,000-slot checkpoints)

| Read | Expectation | Measured wall | Peak resident | Result |
|---|---|---|---|---|
| `prior_carry/utterance_31439.txt` | 31,439 × [42, 55] ms = [1,320,438, 1,729,145] ms (adaptive; no abort on peaks) | 1,415,130 ms; run 1,415,022 ms | 14,464 kB | complete: 44–45 ms per slot in every block, `deposited` flat at 1.5–1.9 ms, 24,800 landed, save 314 µs (9,538 bytes), restore 3,133 µs |

## The follow-up: the census charge, the unresolved-curvature hold, J1b (records §5k, §5l)

| Read | Deadline | Measured wall | Result |
|---|---|---|---|
| prior-carry, recording, constitution and strands modules (`follow_up/modules.txt`) | 900 s | 87,497 ms | 68 passed, J1b and the sub-grain hold among them |
| gate 1 (`follow_up/gate_tail.txt`) | 900 s | 24,651 ms | ok |
| full lib suite (`follow_up/suite_failed_pin.txt`) | 2,700 s | 681,020 ms | 1,387 passed, 1 failed, 1 ignored. The failure is the budget test's pinned census, `2749` against `2755`: the census now charges the receiving prior's pair, 6 bits at that point |
| the budget test with the pin updated (`follow_up/budget_pin_read.txt`) | 600 s | 54,004 ms | passes with every behavioural assertion: three deposits, forgetting at the third, refusals past the budget |

The Lean lemmas of `2af27353d` were formal-checked by the sole validator (owner, HNN and Framework imports, standard axioms
only; Codex 48eb19d3). No Lean changes in this follow-up.

## The recorded return's source ports and contacts (record §5m)

| Read | Deadline | Measured | Result |
|---|---|---|---|
| ring population and recording modules (`contacts/modules.txt`) | 1,500 s | test time 28.57 s | 21 passed. The first run of this read failed the exact chain's conductance parity, because the forward reading lacked the transit's own term; one owner now serves both sweeps |
| the chain and finite-difference readings, `--nocapture` (`contacts/readings.txt`) | 600 s | 41,745 ms wall; test time 34.57 s | exact chain: opening, transit and conductance covectors equal at every cycle; lattice: 2 transit ticks moved by the split residual per cycle; finite differences: each contact family's error ratio `⌊e(2^−10)/e(2^−20)⌋ = 1024` |
| gate 1 (`contacts/gate_tail.txt`) | 1,800 s | check 4,182 ms, lints 19,131 ms, doctests 21,504 ms | ok |

These are development reads, and the full suite was not run at this pin. The sole validator owns the seal.

The cost reads on the bank (19-198-0000, 2,048 slots, release build, `bank_kernel cost <in> 2048 [B_Θ]`; every 64th
slot line kept). The projection for each was 2,048 × [42, 55] ms = [86,016, 112,640] ms.

| Read | Measured | Result |
|---|---|---|
| `contacts/unbounded_2048.txt` (`B_Θ = 2^24`) | 94,235 ms; VmHWM 15,520 kB | 4,749 landed; state bits 392,144 at slot 2,047, growing; save 125,507 bytes |
| `contacts/budget_65536_2048.txt` | 92,480 ms; VmHWM 14,028 kB | 13 precision forgettings at `Channel(0)`, 0 confidence; 4,749 landed. The full log's state bits read 3,800–70,162 (largest at slot 806; the kept 64th-slot lines' largest is 66,224 at slot 768) and its slot times 15–54 ms. Save 17,670 bytes |
| `contacts/budget_32768_2048.txt` | 92,976 ms; VmHWM 13,824 kB | 52 precision forgettings, 0 confidence; 4,747 landed. The full log's state bits read 3,800–37,439 and its slot times 15–54 ms. Save 17,664 bytes |

Correction (Epime 661659c9): the first version of this table and of record §5m read state bits from four sampled
slots ("≤ 45,989") and is withdrawn. `B_Θ` bounds the constitution's bits; `Resident::state_bits` counts the whole
resident.

A first pair of budget reads passed the budget to the `Reference` only. Its constitution kept the joined field's
`2^24`, so neither read forgot anything; that pair is superseded and not kept. The receiver edit fibre's module
read: 1 passed (14,641 strand pairs against direct enumeration). Gate 1: ok (check 12,005 ms, lints 18,704 ms,
doctests 14,616 ms).

| Read | Projection | Measured | Result |
|---|---|---|---|
| the whole utterance at `B_Θ = 2^16` (`contacts/utterance_65536.txt`, 1,000-slot checkpoints) | 31,439 × [42, 55] ms = [1,320,438, 1,729,145] ms; outer budget 3,600 s | 1,466,006 ms wall; VmHWM 14,788 kB | complete. 2,000-slot block means are 44–47 ms, and over every slot the times read 16–58 ms. The full log's state bits read 3,800–70,567; the constitution's largest bits at a 512-slot reading are 64,014. 831 precision forgettings at `Channel(0)`, 0 confidence; 21,651 landed; save 17,569 bytes, restore 3,998 µs. The ratio of measured to projected midpoint is 1,466,006 / 1,524,792 |

## The first loop (record §5n)

| Read | Deadline | Measured | Result |
|---|---|---|---|
| the first-loop test, `--nocapture` (`first_loop/first_loop.txt`) | 600 s | 17.05 s | passed. Its first run failed the persistence assertion as written: an untaught face is uniform because the receiving map is founded at zero. Persistence is now read in the receiving carrier |
| recording, news-face, port and correspondence modules (`first_loop/modules.txt`) | 1,200 s | 40.01 s | 44 passed |
| gate 1 (`first_loop/gate_tail.txt`) | 900 s | check 3,485 ms, lints 18,813 ms, doctests 19,085 ms | ok |

## Evidence correction for the budget reads (Epime 661659c9, e3357b13, 6967f676)

The earlier rows above for the 2,048-slot budget reads and the whole utterance quoted sampled slots. Record §5m now
states every range with its sampling. The per-slot tables are extracted unchanged from the full logs:
`contacts/{cost2048,budget_65536,budget_32768}_per_slot.tsv` and `contacts/utterance_65536_per_slot.tsv.gz`, with
columns slot, ms, `deposited` µs, state bits and landed. The checkpoint readings are in
`contacts/*_checkpoints.txt`. The full logs' SHA-256 prefixes are `ce100f6e69ccb517` (`2^24`), `323d1099dfbfc7fa`
(`2^16`) and `b733acecadb4433d` (`2^15`). This correction changes no Rust; it is not a new read.

## M3: the release commit and generation (record §5o)

| Read | Deadline | Measured | Result |
|---|---|---|---|
| the generation test, `--nocapture` (`m3/generation.txt`) | 600 s | 12.34 s | passed. Its first version generated only after the whole transcript, where every region holds, so the arrival and the guard were unexercised; a second run after two characters now exercises them |
| recording, news-face, port, encoding and correspondence modules (`m3/modules.txt`) | 1,200 s | 42.81 s | 54 passed, 1 ignored (the echo measurement) |
| gate 1 (`m3/gate_tail.txt`) | 900 s | check 3,769 ms, lints 19,005 ms, doctests 18,153 ms | ok |

## M3 corrected (Epime a28fa916, 2a04e277, bd1fd601, 987eeb8a, f9c89afb)

| Read | Deadline | Measured | Result |
|---|---|---|---|
| the echo read with the cause split (`first_loop/echo_split.txt`) | 900 s | 64.54 s | the combined face makes 8 next-hits of 8 at every pass from 1 to 15; the wave face alone makes 0 at every pass |
| the first loop and generation on the combined face (`m3/loop_combined.txt`) | 900 s | 28.52 s | 2 passed; the generation run asserts the recorded ring equals the standalone port on its contiguous schedule |
| recording, news-face, port, encoding, enforcement and correspondence modules (`m3/modules_corrected.txt`) | 1,200 s | 49.73 s | 66 passed, 1 ignored |
| gate 1 (`m3/gate_tail_corrected.txt`) | 900 s | check 4,223 ms, lints 11,040 ms, doctests 7,484 ms | ok |

The first M3 generation row above (12.34 s) records the test time; Epime reads 12.56 s as the raw finish. The wave-only
outputs (all holds, then `2, 2`) are corrected history.

## The wave path's separation (record §5p)

| Read | Deadline | Measured | Result |
|---|---|---|---|
| `the_first_loop_wave_path_separation`, `--nocapture`, at the lossless boundary and then at the founded transport (`first_loop/separation.txt`, opening storages elided; exact in the full log) | 900 s | 65.09 s (the first, lossless-only read: 33.83 s) | passed; the ratios, contrasts, next-hits and per-region leaders of record §5p at both transports |

## The returned consequence (record §5o) and the drift's placement (record §5p)

| Read | Deadline | Measured | Result |
|---|---|---|---|
| the guard, failed-action and generation tests, `--nocapture` (`returned/reads.txt`) | 600 s | 18.26 s | 3 passed. The guard test's first run failed: its second return to a slot met the aeon its first return had carried out. The test now closes it, and the slot's own refusals are checked before the aeon |
| recording, news-face, port, encoding, enforcement, reference and correspondence modules (`returned/modules.txt`) | 1,200 s | 430.21 s | 85 passed, 2 ignored (the measurements) |
| gate 1 (`returned/gate_tail.txt`) | 900 s | check 4,685 ms, lints 11,599 ms, doctests 14,304 ms | ok |

The drift's placement in record §5p reads the saved founded-transport log of `383169f2c`; it is not a new run.
