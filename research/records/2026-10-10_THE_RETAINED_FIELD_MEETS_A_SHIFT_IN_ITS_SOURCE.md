# The retained field meets a shift in its source

Refs #73 #386 #148. October 10, after the 18:00 UTC checkpoint's focus. Design; acceptance fixed before code.
Follows the [tone record](2026-10-10_THE_TONES_COMPLETE_CODE_MATCHED_AND_ITS_NEXT_WINDOW_FROM_THE_RETAINED_FIELD.md)
§7–§11.

## 1. Why

The tone record measured the retained field on a stationary source:
- the next window costs 54 bits less than a fresh field (§7, queue-validated at `22042885`);
- over six windows its cumulative code falls below the per-window block code from window 3 on (§9);
- its gain belongs to the whole continuing field, not to the constitution remounted at rest (§11).

A learning system's retained state must also meet a source that changes. This reading measures the composed
passage under one declared change: whether the retained state costs more than a fresh field after the change,
and whether its own deposits bring it back.

## 2. The passage

[definition; agent-inferred]
- **The source.** The clean F1 tone (period 7, samples `[−9, −9, −2, −2, 5, 5, 12]`) drives section ring 1
  from rest. At tick 360 it **shifts phase**: from then on, sample `n` is `f1[(n + 3) mod 7]`. The period
  and the sample alphabet are unchanged, and the ring state carries through the shift.
- **The windows.** `W1 = 120 … 240` (fresh) and `W2 = 240 … 360` (retained), both before the shift. Then
  `W3 … W6 = 360 … 840`, after it. The ladder is the tone record's §2, with each window's opening state.
- **The retained arm.** The encoder's and the decoder's runs from `W1` continue through every window, coding
  each window's cells under `W1`'s chart and dictionary. A window whose section word carries an advance
  outside `W1`'s dictionary cannot be coded by that chart (its cokernel, bank record §28). That window is
  reported typed, with its cells, and the arm stops there.
- **The fresh control.** At each `W_k` after the shift, a field mounted at rest codes `W_k` alone, with its own
  prefix (28 cells, by their near-return code) and frame charged, as in the tone record's `D(W | rest)`.
- **The block code.** `S(W_k) = 1 + L_τ(W_k) + indices`, with each `L_τ` computed from its own window (a
  window the near-return does not admit is charged at `1 + 3L + indices`).

## 3. Acceptance

- **H1, exact.** Every arm that codes a window decodes it exactly from its stream (with the common ladder and
  what its decoder holds), its stream exhausted. In the retained arm, the decoder opens each window on its
  own end state.
- **H2, the series.** Per window `W3 … W6`: retained `D`, fresh `D` and `S`, each as its series, together with
  the retained arm's class bits.
  - "The shift costs the retained state" is claimed only if retained `D(W3)` is above fresh `D(W3)`.
  - "The retained field re-adapts within `m` windows" is claimed only if, from some `W_m` on, retained `D` is
    at or below both fresh `D` and `S` in every window read.
  - Otherwise each window's series is the result.
- **H3, the refusal.** Where an advance outside `W1`'s dictionary appears, its window and cells are reported,
  the retained arm stops there, and no class is fabricated for it.
- **Time.** One printed line per window per arm, with elapsed ns since the test's start. Projected from §9's
  measured upper 25689244157 ns per field pass: `W1` and `W2` (4 passes), retained `W3 … W6` (8 passes) and
  fresh `W3 … W6` (8 passes) give 20 passes, 513784883140 ns. The deadline is 900 s. The run stops early if
  the `W2` line passes `4 × 25689244157` ns.

## 4. Recorded failures checked

- **Bits read as progress.** The claims are the transfer and its recovery against matched controls, not a
  bit total.
- **Seen graded as unseen.** The shifted source is the same period and alphabet. It is read as
  non-stationarity within the family, not generalization.
- **A refusal answered with a larger limit.** A dictionary refusal stops the arm and is reported; the
  dictionary is not widened.
- **An authored routine standing in for learning.** The field re-adapts only through its own refine,
  release, compare, deposit and ingest.

## 5. The evaluation's framing (Brandon, 17:30 UTC, relayed: "don't be naive and assert that there is 'general compression superiority'. Wason selection task.")

[project-postulate, as read here] Code lengths are contextual measurements of one passage. A contextual
ordering is valid, but the jump to universal codec dominance or a privileged informant is not. In this context,
the retained field's shorter code on the stationary tone did not discriminate between hypotheses about what it
holds. The observations to choose are those that discriminate the hypothesis actually under test, in its
context. The Wason lesson concerns interpretation and relevant evidence in context.

**The hypothesis.** The retained continuing field carries the cycle's position through its clocked receivers
(O3's register addressed by the located navigator's clock), and that is what lowers its next-window class code.

| Card | What it would show | Status |
|---|---|---|
| "The constitution alone carries it" (tone record §11, arm B) | B no better than fresh | Turned over. B coded worse than fresh, so that alternative fails. It does not falsify the hypothesis, since B also restarts the clocks the hypothesis names. |
| A change in the source's phase with the dictionary kept | The hypothesis predicts a cost right after the change, then recovery through deposits. No cost would falsify it. | This reading. A 3-sample phase jump produced departures outside the dictionary (H3), so the card is not yet turned. |
| The founding constitution against the learned one, at one reached continuing cut, with the current, the source moment, the address, the admitted phases, the opening and a clone of the same charts held fixed (Codex's proposal, from the existing `PendingRatio::produce`, `read_on` and `against`) | If the learned material carries the position, the learned face puts more of its odometer mass on the actual next class than the founding face, at the same grain. Equal faces would falsify "the material carries it, given the clocks". | Next: a diagnostic paired read, not a decoded-code claim, on `W2`'s cuts. The actual next class is read only after both faces are formed. |
| The register's clock offset by one step, everything else retained | The hypothesis predicts the class code rises. No rise would falsify it. | Not available: the owners have no operation that offsets the register alone, and none is built to force the test. |
| A clean source of the same period whose cycle sends different advances | Position knowledge keyed to the old advances should mispredict. | Refused at the chart (new advances are the chart's cokernel), as the shift showed. |

The next design chooses the change that keeps the passage inside the chart. Its prediction is stated before the
run as the falsifying observation, not as a bit total.

## 6. Measured: the shift is confined to W3, and the retained field's frozen key stops there

[measured] ([receipt](receipts/2026-10-10-tone-complete/SHIFT_READS.v1.json); developer reads in this worktree's
isolated target directory, not claim-bearing.)
- **First read** at `cc83226a`. `W1` (fresh, 735) and `W2` (retained, 679) read as before. At `W3` the retained
  arm stopped, typed (H3). The fresh arm's frame `expect` then panicked, because the test had not typed that
  arm's refusal. That was a defect in the test, repaired at `68749f57`.
- **Second read** at `68749f57`:

| Window | Departures from `W1`'s dictionary `[1, −2]` | Prefix dictionary | Retained arm | Fresh arm (`D`, class bits) | `S` |
|---|---:|---|---|---|---:|
| `W3` (360–480, the shift) | 5: `(367, 2)`, `(373, 0)`, `(374, −1)`, `(380, 0)` and one more | `[1, 2, 0, −1]` | stopped, typed | refused, typed: no `[7, 2]` frame carries the prefix | 840 |
| `W4` | 0 | `[1, −2]` | — | 733 (24) | 696 |
| `W5` | 0 | `[1, −2]` | — | 735 (25) | 697 |
| `W6` | 0 | `[1, −2]` | — | 733 (23) | 697 |

Every coded window decodes exactly, and nothing is held.
- **H1** is met wherever an arm coded.
- **H2** is not read: the retained arm stopped at `W3`, so the transfer and recovery claims stay unread, and
  the card of §5 is not turned.
- **H3** fired at `W3`. The shift's disturbance is confined to `W3`; from `W4` on, the source is the same cycle
  at a rotated phase, inside the retained dictionary.
- **Time, a process failure:** the second read took 526397289122 ns over 10 field passes, against 20 passes
  projected at 513784883140 ns. After `W2`, the per-pass rate exceeded the projection's bound, and the declared
  early stop checked only the `W2` line.

## 7. What the obstruction is: a frozen key, not a missing bridge (Brandon's clarification, 17:37 UTC, relayed)

[definition, read against the owners] Brandon: a retained pattern can be dormant relative to an unfamiliar
presentation. A familiar interpretation can supply a route, and coupling that route back makes the unfamiliar
form accessible. Generality is built by learned bridges. Three things are kept apart:
1. **Retaining the pattern.** The continuing field retains `W1`'s cycle (tone record §7, §9, §11).
2. **Locating it through the presented circumstances.** The owners do this per passage: located transport
   founds each passage at its own located key with the fewest patches (`PassageChart::located`;
   `compression::keys::transport`). Its consumer, the bank record §28a, admits a departed window as its runs
   inside the cycle's support, each at its own key, with the departures as residual. But it ingests them into
   a fresh resident.
3. **The medium-specific action that realizes it.** Here, the ring's step and its inverse tick (exact
   throughout).

**This consumer freezes (2).** It founds one chart and key from `W1`'s prefix and stops at the first cokernel
cell. So the shifted presentation, which from `W4` on is the familiar cycle at a new phase, stays dormant to
the retained field. The fresh refusal at `W3` refuses to found a new chart from a disturbed prefix (a widened
dictionary). It is not an absent bridge: `W3`'s in-support runs, and all of `W4` to `W6`, are passages of the
retained chart at their own keys.

**The unjoined relation, and its correction** (Codex's source read). In §28a, "each run at its own key" is an
opening of `PassageChart::located`, codec regeneration for the passage, not a rekey of a live resident. The live
lift advances only by ingested cells, which `Field::step_occurrence` checks before and after. Two reads follow:
- **The retained resident at its live lift** (§8): its in-support cells through `W1`'s chart, the cokernel as
  residual. Whether `Encoded::through`, `check_step` and capacity admit them is the first, narrower question.
- **The bridge, if phase alignment is needed.** The existing admitted operation is `Reference::locate_keys`.
  At an aeon boundary, on a closing crib already seen, it atomically re-keys the shared `Current` and
  synchronizes the open moments and the `ActiveAddress`, keeping the winding. It is never an externally
  assigned least key. It is the next outcome's question, and turning it turns §5's
shift card: does the familiar interpretation, re-located on the presented passage, make the shifted form
accessible to the retained field, and at what cost against a fresh field? (Codex's bridge audit is tracing
the owners read-only.)

## 8. The frozen key carried through its cokernel (design; acceptance fixed before code)

[definition; agent-inferred] This turns §5's card (b) with the frozen key, before any re-keying, which is the
bridge of §7 and waits for the owners' audit. The retained arm no longer stops at `W3`. It continues through
`W3 … W6` under `W1`'s chart and key:
- **Cells inside the support** pass through the field as before: refine, release, compare, deposit, ingest.
- **Cokernel cells** (advances outside `W1`'s dictionary) do not enter the field. As in the bank record §28a,
  the field's clock does not advance across them. They are sent as a residual: `γ(|D| + 1)`, then each one's
  `γ(gap)` and its advance in 3 bits (the near-return's defect code). The decoder interleaves them by position.
- **The ring** (samples, indices, landings) runs through every tick exactly, as before.

From `W4` on, the frozen chart presents the familiar cycle at a rotated phase.

**Acceptance.**
- **F1, exact:** every sample of `W3 … W6` decodes in the retained arm, and every stream is exhausted.
- **F2, the falsifying card.** The hypothesis (the retained field carries the cycle's position through its
  clocked receivers) predicts that the retained class bits on `W4` exceed the retained field's stationary class
  bits on `W2` (5 bits per 120 cells), and then fall again through the field's own deposits.
  - "The shift costs the retained field" is claimed only if `W4`'s class bits exceed 5.
  - "It recovers" is claimed only if a later window's class bits return to at most 5.
  - If `W4`'s class bits do not exceed 5, the hypothesis is falsified for this passage. That is reported as
    the result, with the competing reading: the field's gain does not depend on the cycle's phase relation to
    its clock.
- **F3, context:** the fresh arm (§6) and `S` per window, beside each window's series.
- **Time:** a monitor on every per-window line. The projection takes the second shift read's measured
  upper rate. The deadline is fixed before the run, and the run stops on the first window past its bound.

## 9. Measured: the frozen key pays at the shift and is falling back

[measured] ([receipt](receipts/2026-10-10-tone-complete/FROZEN_KEY.v1.json); developer read at `d03db7dd`, in this
worktree's isolated target, not yet queue-validated.) The test `the_frozen_key_carried_through_its_cokernel`
carried the retained field through every window under `W1`'s chart and key: in-support cells through the field,
cokernel cells as residual. Every sample decodes exactly, every stream is exhausted, and nothing is held (F1 met).

| Window | Retained `D` | Residual (departures) | Framing | Class (cells) | Fresh `D` (§6) | `S` |
|---|---:|---:|---:|---:|---:|---:|
| `W2` | 680 | 1 (0) | 5 | 5 (120) | — | 697 |
| `W3`, the shift | 778 | 39 (5) | 11 | 61 (115) | refused (no `[7, 2]` frame) | 840 |
| `W4` | 700 | 1 (0) | 9 | 22 (120) | 733 | 696 |
| `W5` | 696 | 1 (0) | 9 | 17 (120) | 735 | 697 |
| `W6` | 689 | 1 (0) | 7 | 12 (120) | 733 | 697 |

- **F2, "the shift costs the retained field": claimed.** On `W4`, the clean cycle at its rotated phase, the
  class code is 22 bits against the stationary `W2`'s 5. The card that could have falsified the hypothesis
  (the retained field carries the cycle's position through its clocked receivers) is turned, and does not
  falsify it on this passage.
- **F2, "it recovers": not claimed.** No window after the shift returns to at most 5 class bits by `W6`. The
  class code falls `22 → 17 → 12` through the field's own deposits, reported as measured.
- **Context (F3):**
  - after the shift, the frozen retained field still codes each clean window below a fresh field, by 33, 39 and
    44 bits;
  - from `W5` on it is at or below the per-window block code (696 against 697, then 689 against 697);
  - these are contextual readings of this passage.
- **What this does not establish.** The field's falling cost after the shift is deposition under a frozen key.
  It is not a located route: no rekey ran. Whether `ExecutionPort::locate_keys` at the aeon boundary after the
  shift returns the class code to the stationary 5 faster than deposition alone is the bridge read (§7), and
  it is now justified by this measured phase cost.
- **Time.** The test took 228051021254 ns against a projection of 631676746944 ns. The watcher checked every
  window increment against 105279457824 ns and did not fire.

