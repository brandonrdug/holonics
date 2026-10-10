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
- the window's opening state, the ring state after the settle, as D1 and §29's blocks both hold it.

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
