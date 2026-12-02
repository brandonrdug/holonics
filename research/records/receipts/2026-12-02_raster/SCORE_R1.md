# G-R1 scored (December 2, 21:25 UTC)

The lead's run `raster`: the start state (G62_C's end), R1A (the store grown by `raster`) and R1C (the store as it stands), each
1,800 sections from the start (R1A 1,842 s, R1C 1,952 s), read at its lap's mean. Ruler: `raster_panel.py read CHART_raster.tsv FORMS
--means MEANS_raster.tsv --png`, host, one thread. The text counts are whole rows, arm against control on the same rows.

| | start | R1A | R1C | reference |
|---|---|---|---|---|
| finish: samples written of 395 (mean) | 327 | 313 | 366 | 392 |
| finish: `ink` | 0.525 | 0.190 | 0.346 | 0.152 |
| finish: `under` | 0.728 | 0.798 | 0.576 | 0.932 |
| finish: `under` by chance at that ink, `1 − (1 − ink)³` | 0.893 | 0.469 | 0.720 | 0.391 |
| finish: `grey` | 0.610 | 0.171 | 0.344 | 0.127 |
| finish: `born` a row | 7.5 | 2.7 | 11.2 | 0.6 |
| finish: looks like its digit, of 32 | 14 | 17 | 13 | 25 |
| name: wrote a digit, of 128 | 1 | 116 | 0 | |
| name: the image's own digit, of 128 | 0 | 12 | 0 | |
| draw: rows that wrote an image, of 20 | 0 | 19 | 0 | |
| draw: at least 700 samples, of 20 | 0 | 10 | 0 | |
| draw: looks like the asked digit, of 20 | 2 | 4 | 2 | 15 |

Her names on R1A: 5 (35 rows), 3 (22), 1 (17), 4 (12), 6 (10), 9 (7), 8 (6), 7 (4), 2 (2), 0 (2), none (3 and 2 not a digit).

Text, arm against control (whole rows; rows whole in one and not the other beside them):
lined moves 501 against 507 of 672 (39 only in the arm, 45 only in the control); plain moves 515 against 525 (40, 50);
code 228 against 231 of 256 (10, 13); long and theory 0 against 0 of 20 on whole rows.

| Guess | Score |
|---|---|
| R1 | Her part holds: `under` 0.798 (at least 0.75), at an ink whose chance is 0.469. The control's and the start state's part misses as written: they drew ink and read 0.576 and 0.728, over 0.55. Both stand under their chance at their ink (0.720, 0.893): neither copies. The term misread is the ruler's: `under` rises with ink alone, and the bound was fixed without it. |
| R2 | Holds: `ink` 0.190, 1.25 times the reference's 0.152; `grey` 0.171 against 0.127. |
| R3 | Holds: 2.7 born a row. |
| R4 | Misses: a digit in 116 of 128 (under 120), the image's own in 12 (under 40, chance 13). She names by her prior over digits (5 and 3 in 57 rows), not by the image. |
| R5 | Holds: 17 of 32 look like their digit (at most 19; the top half alone 15); the 0s and 6s stay open at the bottom, and the strokes scatter there. |
| R6 | Half: an image of 700 samples or more in 10 of 20 (under 15); 4 of 20 look like the asked digit (at least 4, chance 2). Two draws are a lattice of dashes at a short period, one is horizontal bands. |
| R7 | Misses as written on the moves: 6 and 10 rows under the control (more than 2); code 3 under. The gap stands inside the rows that differ between the two states either way (84 and 90 on the moves), so one lap does not tell it from the scatter (rule 1: read over laps whose gain stands over the scatter). Sound: below. |

One term stands under R4, R5 and R6: her reach. What lies more than about thirty places back adds nothing to her code
(`store.cut-read-horizon-thirty-places`). A line is 28 places, so the copy of the line above is in reach and it took in one lap; a
frame is 784, so the image's shape, its loops and its name are out of reach. The same reach stops her long copies of text early.

**Sound** (`VOICE_R1.txt`, `voice.py` of November 30, the sound panel at 800 samples a voice on both means; 3,200 refused at place
885 on both, a limit of the writer's realization on long writes): no voiced frame in either. On the clear voice (wave:32, voiced in
71% of its real frames at 88 Hz) both read aperiodicity 0.50 and 0.53 against a voiced bound of 0.25; their envelopes stand within
a decibel of each other. R1A left the sound for text earlier on two of four voices (705 and 268 samples, against 800 and 718). R7's
sound clause holds: the slice carries no pitch into the voice, and takes none from it.
