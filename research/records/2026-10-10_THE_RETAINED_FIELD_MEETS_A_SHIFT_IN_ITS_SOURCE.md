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
