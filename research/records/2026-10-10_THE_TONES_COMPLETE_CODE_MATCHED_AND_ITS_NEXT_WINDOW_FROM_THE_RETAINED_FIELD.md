# The tone's complete code, matched, and its next window from the retained field

Refs #73 #386 #148. October 10, 16:30 UTC checkpoint. Design; acceptance fixed before code. Follows the
[online-learning record](2026-10-10_ONLINE_LEARNING_OF_A_RINGS_SECTION_WORD_ON_ITS_LOCATED_FIELD.md) §9, §12,
§14 (D1 exact, D2 partial) and the [bank record](2026-10-10_A_BANK_OF_RINGS_SOUNDS_ITS_EMISSION_ON_A_BOUNDED_LATTICE.md)
§29 (the section word supplies the cells).

## 1. Why this loop

D2 is partial. The decoder is exact, but its context is supplied uncharged:
- the 28-cell prefix;
- the frame, the chart and the dictionary;
- the letters;
- the window's opening.

Its 703-bit stream and §29's 19350-bit saving are different workloads: a 120-tick synthetic window on ring 1,
and 93680 recorded ticks on ring 20. They cannot be compared as read. This loop does two things:
1. it closes the accounting on one window, matched against §29's codec and the cell codec;
2. it reads what the retained field buys on the next window, under the same comparison. That second part is
   the learning content. Cost bookkeeping alone is not the goal.

## 2. The matched comparison (settled before code)

[definition; agent-inferred] **One workload.**
- The clean F1 tone (period 7, samples `[−9, −9, −2, −2, 5, 5, 12]`), section ring 1, quarter grain.
- The sample range is `[−32, 31]` (6 bits).
- The window `W1` is ticks `120 … 240`, after the declared settle of 120.

**The common ladder.** Every codec receives it, and it is charged to none, since each decoder derives
nothing from it that another must pay for:
- the ring's declaration;
- the grain and the range;
- the window's clocks (settle, length);
- the window's opening state, the ring state after the settle, as D1 and §29's blocks both hold it;
- **the decoder's agreed rules and parameters** (the review of `32a3ef1d`):
  - the prefix's extent, 28 cells (`NearReturn::code` does not carry the window length);
  - the frame family `FrameFamily::pairs(9)` and its order;
  - the field's construction and the letter rule `Phase { ring: 0, grain: periods[0] }`;
  - the reference and release policies.

  These are declared, not sent. From the transmitted prefix the decoder derives the dictionary, `τ`, the
  set of carrying frames, the chart and the labels. The chosen frame's index is sent.

**What each codec charges.** Everything a decoder derives by a declared rule from transmitted bits costs
nothing. Everything chosen, or read from the source, is sent and charged.

| Codec | Series charged |
|---|---|
| raw `R` | `120 × 6` sample bits |
| cell `C` (§18–§20) | per tick: 3 cell bits plus the index in the landing cell's drive interval |
| section word `S` (§29) | one flag, the window's near-return code `L_τ` (`NearReturn::code`), per-tick indices |
| field `D` (this loop) | framing (Elias gamma), the prefix's cells by the near-return code `L_τ(prefix)`, the frame's index among the frames that carry the prefix, the continuation's class code under the released faces, per-tick indices |

- **The same fibre.** The per-tick index widths are identical in `C`, `S` and `D` (the same drive interval
  and landing). The comparison therefore lies in the cell stream's code and the context.
- **Derived in `D`, so not charged.** From the prefix's decoded cells and samples, the decoder recomputes:
  - the section word's symbols, its dictionary and `τ`;
  - the located chart (`FrameFamily::pairs(9).locate`, then `PassageChart::located`, then
    `Encoding::found`);
  - the letters (the declared rule `Phase { ring: 0, grain: periods[0] }`).

  Only the frame's choice among the carrying frames is charged.

## 3. The next window from the retained field (the retention reading)

[definition; agent-inferred] **`W2` is ticks `240 … 360`.** The same encoder and decoder continue online
from the resident they hold at `W1`'s end:
- `D(W2 | Θ_W1)`: no prefix and no frame is sent. The class code runs from the cell after `W1`, under the
  retained constitution, charts and register.
- **The fresh control `D(W2 | rest)`:** a decoder mounted at rest receives `W2` with its own prefix and frame
  charged, exactly as `D(W1)`.
- **Cold equals warm.**
  - Where `Resident::continuing_state` admits the resident, the decoder mounts the saved passage
    (`Reference::mount_continued`), and its decode must equal the warm decoder's bit for bit.
  - Where it refuses, the typed refusal is reported, and the reading is warm only.

## 4. Acceptance

- **K1, exact.** The decoder returns every sample of `W1` exactly from `D`'s complete stream and the common
  ladder alone, with nothing else: no prefix, chart, dictionary or frame in memory. It does the same for
  `W2` under `D(W2 | Θ_W1)` and under `D(W2 | rest)`.
- **K2, the matched series.** For `W1`, report `R`, `C`, `S` and `D`, each as its series, with exact integers.
  - The claim is the measured order, whatever it is.
  - "`D` compresses this window" is claimed only if `D < min(R, C, S)`.
  - Otherwise the record names the term that exceeds: the prefix's `L_τ`, the frame's index, the framing or
    the class code. That term is the next loop's subject.
- **K3, retention.** Report the class code and total of `D(W2 | Θ_W1)` against `D(W2 | rest)`.
  - "The retained field lowers the next window's code" is claimed only if it is strictly lower.
  - Each held face is reported with its typed charge, in both arms.
- **K4, cold.** The cold decoder's stream and samples equal the warm decoder's, or the refusal is typed.

**Failure and hold.** If K1 fails, nothing else is claimed. If K2 or K3 does not show the inequality, the
measured series is the result, the claim is withheld, and the excess term is named.

## 5. What it advances, and what stays conditional

- **It advances persistent learned-state decoding.** `D(W2 | Θ_W1)` is the first decode of a later window
  from a retained constitution, read against its fresh control. This is the relation the alignment of
  October 10 asks for: the retained constitution's effect on later perception, release and deposition,
  under the same comparison.
- **Still conditional:**
  - one synthetic periodic family (period 7, clean);
  - one ring, the quarter grain, and the supplied common ladder;
  - neither the recording nor the departed word (§28a), which are the broader family, named and not
    exercised;
  - no unseen-family discovery and no unrestricted production.

## 6. Recorded failures checked

- **Bits read as progress:** K2 and K3 claim only strict inequalities, against matched controls.
- **Seen graded as unseen:** `W2` is the same periodic family. It is read as retention, not as
  generalization.
- **An authored routine standing in for learning:**
  - the interval code learns nothing, since the field's released face is the model;
  - the near-return code is the owner's own;
  - the frame is located, not chosen. Only its index among the carrying frames is sent.
- **An uncertified deposition step:** the receiving prior's certificate (its own record) is not part of
  this loop. This loop runs on the queued `e0d0c499` source, and the certificate series stays separate
  until reviewed.
- **Runs:** developer reads under the common lease, projected from D2's measured 78939416050 ns for the
  suite, with one outer timeout and no raised limit.

## 7. Measured (first read provisional, confirmed in isolation)

[measured] ([receipt](receipts/2026-10-10-tone-complete/K_ISOLATED.v1.json); developer read, not yet
queue-validated.)
- **The first read was provisional.** It came from a target directory shared with another worktree, so the
  library source it linked was not separately proven.
- **The isolated rerun at `22042885` confirms it.** It ran in this worktree's own target directory, with every
  `holonics` fingerprint removed, compiled this crate, and ran the test from that directory.
  - Every number below reads identically, and K4 now holds in full.
  - Build wall 35800302107 ns, peak 2764672 KiB; test wall 84434821005 ns, against a 600 s deadline.
- **K1:** every sample exact in all three arms (`D(W1)`, `D(W2 | Θ_W1)` and `D(W2 | rest)`), each from its
  stream and the common ladder alone.
- **K2**, on `W1` (ticks 120–240):

  | Codec | Bits | Series |
  |---|---:|---|
  | `S` | 697 | flag 1 + `L_τ` 27 + indices 669 |
  | `R` | 720 | 120 × 6 |
  | `D` | 735 | prefix `L_τ` 27 + frame 5 + framing 9 + class 25 + indices 669 |
  | `C` | 1029 | cells 360 + indices 669 |

  `D` does not compress `W1` (`735 > 697`), and the claim is withheld. The exceeding terms, against `S`:
  - on a clean periodic window, the near-return prices the whole window at the prefix's 27 bits;
  - the field's continuation then adds class 25, framing 9 and the frame's index 5, less `S`'s flag 1,
    so `735 − 697 = 38 = 2·19`.

  The class code over cells the cycle already determines is the next loop's subject.
- **K3**, on `W2` (ticks 240–360):

  | Arm | Bits | Series |
  |---|---:|---|
  | `D(W2 \| Θ_W1)` | 679 | framing 5 + class 5 (120 cells) + indices 669 |
  | `D(W2 \| rest)` | 733 | prefix `L_τ` 27 + frame 5 + framing 9 + class 23 + indices 669 |

  **Claimed, conditionally:** "the retained field lowers the next window's code". It does so by
  `733 − 679 = 54 = 2·3³` bits, and its class code covers 120 cells in 5 bits. The conditions:
  - retention on the same clean periodic family, not generalization;
  - the whole retained field (constitution, moment, current, register and charts) against a fresh run;
  - the decoder's jointly decoded `W1` state, not a transmitted checkpoint;
  - the common ladder supplied.
- **K2, claim withheld as fixed:** `D` does not compress `W1`. On this family, the field's code also stays
  above the near-return across both windows: `735 + 679 = 1414 = 2·7·101` against `1 + 27 + 1338 = 1366`
  for one near-return over the 240 ticks. That gap is the next loop's subject, below.
- **K4, met in the isolated read:** the encoder and the decoder, each saved and restored cold before either
  moved on, encode and decode `W2` exactly as the warm ones. The class stream (10 framed bits), every sample,
  the end state and the stream's end are all equal. (In the provisional first read, only the cold encoder
  was checked.)
  - The source review of `32a3ef1d` found this short of K4's written acceptance: no cold decoder ran, and a
    parse or mount refusal would have panicked instead of being typed.
  - The repair restores both residents through the existing `continuing_state`, `from_text` and
    `mount_continued`, propagating every refusal. When both are admitted, the cold decoder decodes the warm
    `W2` stream, and every sample, the end state and the stream's end are checked.
  - The decoder's own end state is now `W2`'s opening, by interface.
- **K2's scope** (the review of `32a3ef1d`). `R`, `C` and `S` are matched cost readings computed beside the
  test, not codecs emitted and read back in it. The streams implemented and decoded are `D(W1)`, the retained
  `D(W2)` and the fresh `D(W2)`, each with its end of stream and its sample equality asserted.
- **The retained total is conditional** on `W1`'s jointly decoded continuing state, which the decoder holds
  from decoding `W1`, not on a transmitted checkpoint. A standalone cold checkpoint, a decoder that starts at
  `W2` from a saved state it was sent, would need that state's own charge.
- **K3's scope** (the same review). The retained arm carries the whole retained field: constitution,
  moment, current, register and charts, against a fresh run. It does not isolate a constitution-only effect.
  The K2 and K3 inequalities are printed, not asserted: the test certifies the exact decodes, and the cost
  claims are read from the series of the isolated run.
- No hold in any arm.

## 8. The next loop, decided from the measurement

[agent-inferred; corrected before any code] A first draft of this section chose the departed word (bank record
§28a). §28 measured that each of its departures lies outside the cycle's support. So it is the chart's
cokernel: no field class can carry it, and the field and the near-return would pay the same per-departure
residual. That comparison cannot show learning paying for itself, and it is withdrawn.

**What the measurement does point to.** §29's codec is a per-block near-return: each block re-sends its
cycle. The retained field carries its cycle across windows instead.
- From K3's series, the retained window costs `679` bits.
- A per-window near-return on `W2`, under the same ladder, would cost `1 + L_τ(W2) + 669`, which is `697` if
  `L_τ(W2) = 27` as on `W1`.

So the field's retention may undercut the block codec once its first window's learning is paid.

**The next loop:** the same tone, ladder and decoder for `n` consecutive windows `W1 … Wn` (with `n`
declared before the run), the field retained throughout. It reports, per window and cumulatively:
- `D(W_k | Θ_(k−1))`;
- the per-window `S(W_k) = 1 + L_τ(W_k) + indices`, each `L_τ` computed, not assumed;
- the whole-stream near-return `1 + L_τ(W1…Wn) + indices`;
- raw.

**Claims:**
- "the retained field's cumulative code falls below the per-window block code from window `m` on",
  only where measured;
- the whole-stream near-return is reported beside them as measured on this passage. Over `W1` and `W2` it was
  below this implementation of `D`: `1366 = 2·683` against `1414 = 2·7·101`. That is a reading of this
  passage and this `D`, not a bound on every learned code of every clean periodic passage (the source
  review of `85ff84e7`).

**The broader family,** where the field's chart has the classes that recur, is next after it: the
recording's ring 20, against §29's measured block codec. Each step's acceptance is fixed in its own dated
record before code.

## 9. Measured: six consecutive windows

[measured] ([receipt](receipts/2026-10-10-tone-complete/N6_CONSECUTIVE_WINDOWS.v1.json); developer read in this
worktree's isolated target directory, not yet queue-validated.) The test
`the_retained_field_over_consecutive_windows_against_the_per_window_block_code` ran with `n = 6`, ticks
120–840. Every sample of every window decodes exactly, every stream is exhausted, and nothing is held.

| Window | `D` | Framing | Class | Indices | `S(W_k)` (`L_τ`) | Cumulative `D` | Cumulative `S` |
|---|---:|---:|---:|---:|---:|---:|---:|
| `W1` (fresh, prefix 27 + frame 5) | 735 | 9 | 25 | 669 | 697 (27) | 735 | 697 |
| `W2` | 679 | 5 | 5 | 669 | 697 (27) | 1414 | 1394 |
| `W3` | 674 | 3 | 2 | 669 | 697 (27) | 2088 | 2091 |
| `W4` | 673 | 3 | 2 | 668 | 696 (27) | 2761 | 2787 |
| `W5` | 673 | 3 | 1 | 669 | 697 (27) | 3434 | 3484 |
| `W6` | 672 | 3 | 1 | 668 | 696 (27) | 4106 | 4180 |

Over the six windows: `D` 4106, the per-window `S` 4180, the whole-stream near-return
`1 + 27 + 4012 = 4040`, and raw `4320`.

- **Claimed, conditionally:** "the retained field's cumulative code falls below the per-window block code from
  window 3 on". At `W3` it is `2091 − 2088 = 3` bits below, and at `W6` it is `4180 − 4106 = 74 = 2·37` bits below.
  - Per window, the retained code is below the window's own block code from `W2` on, by 18, 23, 23, 24 and 24
    bits.
  - The field's class code falls `25 → 5 → 2 → 2 → 1 → 1` bits as the retained field continues. `W1`'s 25
    bits cover its 92 continuation cells, after the transmitted 28-cell prefix; `W2` to `W6` each cover 120
    cells.
  - The conditions are §7's: the same clean periodic family, the whole retained field, the jointly decoded
    state and the supplied ladder.
- **Not claimed:** below the whole-stream near-return. That code needs the whole stream at once, and on this
  passage it is `4106 − 4040 = 66 = 2·3·11` bits below this `D`. This is a reading of this passage and this `D`,
  not a bound.
- **Time, a projection error.** I projected 12 field passes at the K read's measured upper
  10554352625 ns per pass, 126652231500 ns in total. The run measured 308270929877 ns, inside the fixed 600 s
  deadline, so the passes grew with the retained resident.
  - The early stop I declared could not fire, because the run had no per-pass elapsed line and no monitor on
    one. (The invocation passed `--nocapture`, so output capture is not established as the cause; any
    buffering by the wrapper would need its own evidence.)
  - The next long read prints one line per pass with its elapsed time, as the waiting standard requires.
  - This was a process failure: holding the deadline does not make the projection compliant.
  - These are corroborated developer results, not independent validation. The receipt has no contemporaneous
    seal of the whole tree and binary, and the run selected one test.


## 10. What the retained constitution alone enables (design; acceptance fixed before code)

[definition; agent-inferred] K3 compared the whole retained field (constitution, moment, current, register and
charts) against a fresh run, so it could not attribute its gain (the review of `32a3ef1d`). This reading
separates the constitution from the rest of the resident state on `W2`, with three arms, each decoded exactly
from its stream, the common ladder and what that arm's decoder holds:
- **A, the whole retained field.** As in §7: `D(W2 | Θ_W1)`, no prefix and no frame sent.
- **B, the retained constitution only.** The decoder holds `W1`'s context (dictionary, chart, letters), as in
  A. It mounts a resident at rest on `W1`'s constitution alone: the constitution-only continuing state
  (`Constitution::continuing_state`, then `Reference::mount_continued`, the declared narrower remount). Its
  moment, current, register and charts start fresh.
  - Its stream: `W2`'s prefix by its near-return code (the moment needs a source passage), then the framed
    class code of `W2`'s 92 continuation cells, then the indices.
  - No frame is sent, since the chart is held.
- **C, fresh.** As in §7: `D(W2 | rest)`, with the prefix and the frame charged.

**Acceptance.**
- **E1:** every arm decodes `W2` exactly, its stream exhausted. Where B's constitution-only remount is
  refused, the refusal is reported typed, and B is not read.
- **E2:** report each arm's series. The two claims, each only if strict:
  - "the retained constitution alone lowers the continuation's class code": B's class bits below C's over the
    same 92 cells;
  - "the retained moment, current, register and charts carry more than the constitution": A's total below
    B's.
- The conditions are §7's. A and B share `W1`'s context, which the decoder holds from `W1`; it is not sent.
- **Time:** the test prints one line per arm, with its elapsed time from the test's start. It is projected
  from the six-window read's measured 308270929877 ns over 12 passes, at most 25689244157 ns per pass. Eight
  passes (`W1`'s encode and decode, then each arm's encode and decode) project to 205513953256 ns, and the
  deadline is 600 s. (A first count of five, written before the test, omitted the arms' decodes and was
  corrected before any run.)

## 11. Measured: the whole continuation against a rest remount of the retained material

[measured] ([receipt](receipts/2026-10-10-tone-complete/ATTRIBUTION.v1.json); developer read in this worktree's
isolated target directory at `5c2b8437`, not yet queue-validated.) The test
`the_retained_constitution_alone_against_the_whole_retained_field` ran its three arms on `W2` (ticks 240–360),
after `W1`'s fresh code (735 bits). Every arm decodes `W2` exactly, every stream is exhausted, and nothing is
held. The encoder's and the decoder's `W1` constitutions are equal (asserted).

| Arm | Bits | Series |
|---|---:|---|
| A, the whole retained field | 679 | framing 5 + class 5 (120 cells) + indices 669 |
| B, the retained constitution only | 734 | prefix `L_τ` 27 + framing 9 + class 29 (92 cells) + indices 669 |
| C, fresh | 733 | prefix `L_τ` 27 + frame 5 + framing 9 + class 23 (92 cells) + indices 669 |

- **E1 met** in all three arms. B's constitution-only remount was admitted. Only the encoder side of B's
  remount returns its refusal typed; the decoder side's remount uses `expect`. The fixture passed on an
  admitted remount, so this is not a general test that every refusal is typed.
- **E2, first claim NOT met:** "the retained constitution alone lowers the continuation's class code". B
  codes the same 92 cells in 29 bits, against C's 23, so it is 6 bits worse.
  - B's total is 1 bit above C's: it saves the frame's 5 bits and loses 6 on the class code.
  - Mounted at rest, with a fresh moment, current, register and charts, `W1`'s constitution codes the next
    window no better than a fresh field.
- **E2, second claim met, stated as measured:** the whole continuation is cheaper than this rest remount of
  the retained material. A's total is `734 − 679 = 55 = 5·11` bits below B's.
  - A and B also differ in the prefix charge and in the number of cells coded (A sends no prefix and codes
    120 cells in 5 class bits; B sends a 27-bit prefix and needs 29 class bits for 92 cells).
  - The difference does not isolate the moment, register, current or charts as causes, and B's failure to
    improve does not show that no learning was retained.
- **What B does not establish** (the source review of `5c2b8437`). B is the declared narrower remount: the
  constitution-only state, with no carry and no passage, mounted at rest. Its failure to improve does not show
  that the learned constitution is unnecessary, or that it is ineffective under a matching continuing clock.
  At this point the gain is attributed to the whole continuing field. The class code is still produced by the
  active passage (refine, release, compare, deposit, ingest per cell), not by a lookup of frozen predictions.
- **Reading, inferred and not separately measured.** The learned constitution is read through the
  continuing state's clocks and phases.
  - The receiver letters' register (O3, the online-learning record §7) addresses the cycle's position by
    the located navigator's clock.
  - **Hypothesis, not measured.** A constitution remounted at rest meets `W2` with its passage, navigator
    and receiver clocks restarted (a new moment, receiving address and clock, aeon and solver charts). Its
    deposition clocks, lattices and remainders are kept. On this hypothesis its learned maps are read out of
    phase; no paired reading of the current, the address or the phase was printed to test it.
  - The retained gain is attributed to the whole continuing field, as the relayed alignment of October 10
    states. Isolating which part of the continuing state
    carries it (the register, the moment, the current or the charts) is a further reading, not made here.
- **Time.** The test took 81669775526 ns against a projection of 205513953256 ns (ratio
  81669775526/205513953256). Its per-arm lines printed live: `W1` at 16785983178 ns, B at 41766396563 ns,
  A at 56838643196 ns and C at 81597479086 ns.

## 12. Native acceptance at `22042885`

[measured] The sole validation queue ran the source from a whole-tree immutable archive with a new isolated
target ([publication note](receipts/2026-10-10-tone-complete/native-220-v1/PUBLICATION.md)).
- **Passed:** gate (63 doctests), `acoustic_encoding` 12, the warm/cold advance, cold restore 5, prior
  restore 1.
- K1–K4 read exactly as in §7: K2's compression is withheld; K3's 54-bit retained reduction is strict and
  conditional; K4's cold encoder and decoder match the warm ones.
- **The known continuation failure** is preserved on this source, whose library equals `099b1d22`.
- **Not part of this acceptance:** the consecutive-window and attribution follow-ups (§9–§11 above). They are developer evidence.
