# G-R3: the marked slice derived again from the line as R2 leaves it (fixed 2026-12-03T06:49Z, before any write or training on it)

G-R2 (`GUESSES_R2.md`, scored in `SCORE_R2.md`) took the unmarked slice by its own rule, and its M1 missed on a term misread: a bound
on `under` fixed at G-R1's ink of 0.20, where the marked writes fell to the reference's ink (0.143) and drew the strongest copy on the
panel by the margin the same guess fixed (+0.38 against R2U's +0.18). Its M2 missed by the seam row (her first row after the prompt, 24
samples long in 31 of 32 writes; outside it 354 of 372 ended rows are 28 long). G-R3 states the marked form again in the margin's units
alone and counts the seam row apart.

The arm and its control start from the line as R2 leaves it, R2U's end (`facets/r2/step_U_3/STATE.100`), on T1's build and terrain:

- **R3U**, the control: the state on its own store (`store-2026-12-02-wide-wave-raster`), no join.
- **R3M**: the same state joined to the marked store (`store-2026-12-03-wide-wave-raster-marked`) by `join-store`.

Three steps of 100 sections each, read at step 3's mean (`MEAN.100`, sections 201 to 300). At step 3 each writes the whole panel (prose,
lined and plain moves, code, worked chains, the wave panel) and its raster panels (R3U the unmarked: finish 395, name 2, draw 785; R3M
the marked: finish 408, name 2, draw 812). R2U's step 3 is the start's reading. Scored as G-R2, with the margin
`under − (1 − (1 − ink)³)` from the finish panel's `MEAN her write` line.

| | Guess, at step 3's mean | Why |
|---|---|---|
| M1 | R3M's margin at least +0.30, and at least 0.10 above R3U's | From one start in 300 sections the marked writes took +0.38 and the unmarked +0.18. Marked, the stroke above stands one line back at the same offset (29 places, inside her reach), and the copy is the move the line holds on text by its lines; 300 sections of the unmarked slice in the line do not take that move away |
| M2 | Of the rows she ends with a line end, outside the seam row, at least 90% are 28 samples long; the seam row is read apart, with no guess | R2M: 354 of 372 (95%) outside the seam row. The seam row's cause is not yet read |
| M3 | R3M's finish ink within 0.04 of the reference's (0.152), `born` under 2.5 a row; R3U's ink above 0.20 | R2M: ink 0.143, `born` 1.9, a background left clear where the digit ends; R2U: 0.256, the lower half filled with bands of noise |
| U1 | R3U's margin between +0.12 and +0.28 | R2U +0.18; its 300 sections moved the margin about +0.06 above the control's |
| T | Text: R3M within 12 rows of R3U on lined and on plain moves (of 672 each), within 8 on code (of 256), within 3 on whole worked chains (of 56) | G-R1 and G-R2 cost the text nothing; the marks add one octet the text holds in every line |
| N | Naming at chance in both: the image's own digit at most 20 of 128, a drawing like the asked digit at most 4 of 20 | The frame (784 places, 812 marked) stands beyond her reach; neither form shortens it |

Sound, in both: no voiced frame (`voice.py`).

The line takes the marked slice if M1 and T hold, and keeps the unmarked one otherwise. A miss names the term misread (the copy owed to
something the unmarked line already carries, the line end not copied, or the marks costing the text) and is derived again.
