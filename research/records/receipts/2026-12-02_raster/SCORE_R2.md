# G-R2 scored (December 3, 06:47 UTC)

The lead's run `r2arm` (`.local/senses/see/r2/r2arm.sh` on the PC, ended 06:42:24 UTC, exit 0): R2C, R2U and R2M joined from T1's
control end (`facets/t1/step_C_3/STATE.100`) to the line's store, the store grown by the unmarked slice and the store grown by the
marked slice, three steps of 100 sections each, read at step 3's mean (`MEAN.100`, sections 201 to 300). Step 0 is the start state,
read once (`join-store` changes the pass line alone). Ruler: `raster_panel.py read CHART_raster.tsv FORMS --means MEANS_raster.tsv
--png` on the host, one thread; the text counts are whole rows (a write that begins with its reference); sound by `voice.py`. The copy's
margin is `under − (1 − (1 − ink)³)`, as G-R2 fixed it.

## Her images

| | start (U panel) | start (M panel) | R2C | R2U | R2M | reference |
|---|---|---|---|---|---|---|
| finish: `under` | 0.775 | 0.519 | 0.759 | 0.770 | 0.750 | 0.932 |
| finish: `ink` | 0.309 | 0.024 | 0.287 | 0.256 | 0.143 | 0.152 |
| finish: margin | +0.105 | (87 samples) | +0.12 | +0.18 | **+0.38** | +0.54 |
| finish: `same` | 0.580 | 0.844 | 0.562 | 0.613 | 0.762 | 0.790 |
| finish: `grey` | 0.216 | 0.028 | 0.239 | 0.227 | 0.126 | 0.127 |
| finish: `born` a row | 4.5 | 0.3 | 3.6 | 4.2 | 1.9 | 0.6 |
| finish: samples written (mean) | 329 | 87 | 281 | 324 | 368 | 392 |
| finish: looks like its digit, of 32 | 14 | 18 | 11 | 10 | 14 | 25 |
| name: wrote a digit, of 128 | 0 | 0 | 0 | 59 | 0 | |
| name: the image's own digit, of 128 | 0 | 0 | 0 | 1 | 0 | |
| draw: rows with an image, of 20 | 0 | 0 | 0 | 9 | 6 | 20 |
| draw: at least 700 samples, of 20 | 0 | 0 | 0 | 4 | 0 | 20 |
| draw: looks like the asked digit, of 20 | 2 | 2 | 2 | 4 | 2 | 15 |

The start state on the marked panel writes almost nothing (87 samples a row, ink 0.024), so its margin is not read.

The pictures: R2C and R2U carry a stroke on along its slant for a few lines below the cut and then fill the lower half with bands of
noise (the high `ink`, `grey` and `born`); R2M carries the stroke on and leaves the background clear where the digit ends, most writes
running to 588 to 777 of the 812 octets. R2U's drawings are textures (four of 700 samples or more); R2M's are short.

Her marked rows (R2M's finish panel, `ROWS` reads 354 of 434 at 28 samples): 403 rows she ended with a line end, 354 of them 28 samples
long. Her first row after the prompt is 24 samples long in 31 of the 32 writes, though every prompt ends at a line end (406 octets, 14
rows); outside that seam row 354 of 372 ended rows are 28 long (95%). The other 18 are short rows inside a stroke (4 to 20) or one long
run (32 to 176). The cause of the seam row's four is not read here.

## The text (whole rows; step 0 is the start)

| | start | R2C | R2U | R2M |
|---|---|---|---|---|
| lined moves, of 672 | 416 | 424 | 431 | 434 |
| plain moves, of 672 | 420 | 426 | 423 | 429 |
| code, of 256 | 215 | 221 | 223 | 222 |
| worked chains, of 56 | 2 | 2 | 0 | 2 |

## Sound

No voiced frame in any of the three (four wave rows, 800 samples written a row, two 40 ms frames each); as G-R1 read on two laps.

## The guesses

| | Guess | Read | |
|---|---|---|---|
| U1 | R2U margin +0.05 to +0.33, `under` under 0.80 | +0.18, 0.770 | holds; the control already copies (+0.12, the start +0.105), so the slice's own gain over 300 sections is about +0.06 |
| U2 | text within 12, 12, 8, 3 of R2C | +7, −3, +2, −2 | holds |
| U3 | own digit at most 20 of 128, drawings at most 4 of 20 | 1, 4 | holds |
| M1 | R2M `under` at least 0.86 and margin at least +0.30 | 0.750, +0.38 | misses on `under` |
| M2 | at least 90% of her rows 28 long | 354 of 403 ended rows (88%) | misses, by the seam row |
| M3 | text within U2's bounds of R2C | +10, +3, +1, 0 | holds |
| M4 | naming at chance | no digit written | holds |
| sound | no voiced frame | none | holds |

By G-R2's own rule the line takes the unmarked slice (U1 and U2 hold and M1 misses), and W0 runs on R2U's end.

The term misread in M1 is its bound on `under`: 0.86 was G-R1's `under` at an ink of 0.20, and the marked writes fell to the
reference's ink (0.143 against 0.152), where `under` from chance alone is 0.37 instead of 0.49. The margin, which the same guess fixed
for that reason, reads the marked writes' copy as the strongest on the panel: +0.38, what R1A reached after 2,400 sections of the
unmarked slice, in 300. The term misread in M2 is the seam row. G-R3 (`GUESSES_R3.md`) derives the marked form again from the line as
R2 leaves it.
