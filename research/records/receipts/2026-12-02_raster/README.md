# Receipts: a still image read as a wave whose period is its line (December 2)

The record: [2026-12-02, a still image is a wave whose period is its line](../../2026-12-02_A_STILL_IMAGE_IS_A_WAVE_WHOSE_PERIOD_IS_ITS_LINE_A_LINE_IS_THE_LINE_ABOVE_COPIED_AND_MOVED_BY_ITS_STROKE_SO_AN_IMAGE_SHARES_THE_MOVES_COPY_A_VOICES_PERIOD_AND_AN_UNFOLDINGS_CHAIN_AND_ENTERS_BESIDE_ITS_NAME.md).
The tool: `tools/raster_panel.py` (the slice, its panels and their ruler) on `tools/wave_passage.py` (the one chart every sampled wave
takes, with its atom law of this day).

| File | What it holds |
|---|---|
| `look.py` | The first read of MNIST's training stream (60,000 images, 47,040,000 samples in raster order): the share of each value, the correlation of a sample with the one `n` places back, and how much ink stands under ink in the line above. Run in a cloud container over the public `idx` files. |
| `LOOK.txt` | Its output. Its line `atoms [0, 253, 254] … levels for the rest 10` is a first draft of the chart (water-filling the atoms) and is not the chart the slice took; the chart is `CHART_raster.tsv`, cut by the greatest entropy over contiguous levels (`wave_passage.atom_cuts`). |
| `CHART_raster.tsv` | The chart `raster_panel.py write` located on the training samples: thirteen levels on the octets C0, C1, F5 … FF, each level's lower and upper bound on the value 0 … 255 and its count of training samples (over the first pass). The background (value 0, 81% of samples) is a level alone, as are 252 and 253; nine levels of about 1.34% each hold the shades. |
| `BOUNDARY_raster.tsv` | The slice's boundary: its periods (a line 28 samples, a frame 784), the chart's width and entropy (0.953 nats a sample, of ln 13 = 2.565), its passes (12), its documents and octets, and the SHA-256 of its training and held passages. The slice itself is on the PC under `.local/corpus/` and is not in the tree (MNIST is public, but the slice is 567 MB). |
| `PLANT.txt` | The ruler held to planted writes on the 128 held images (rule 11): the reference's bottom halves, each line copied from the line above moved by one place, and the reference's own levels in no order; and the nearest-mean reading (which digit a write looks like) on the whole held images and on their top halves alone. |
| `GUESSES.md` | G-R1, fixed at 19:33 UTC before any write or training on the slice: the arm, its control, the three raster panels, and seven guesses with their reasons. |
| `SCORE_R1.md`, `VOICE_R1.txt` | G-R1's first lap scored (1,800 sections, arm and control at their lap means) and its sound panel read by `voice.py`. |
| `SCORE_R1_lap2.md`, `VOICE_R1_lap2.txt` | Its second lap, three steps of 600 sections: the copy's curve and the text over both laps. |
| `GUESSES_R2.md` | G-R2, fixed on December 3 at 03:16 UTC before any write or training on either: the raster joins the main line from T1's control end as two arms, the unmarked slice and the marked one (a line end after every 28 samples), beside a control, with seven guesses. |
| `SCORE_R2.md` | G-R2 scored at step 3's mean: the three arms' raster panels, text and sound; the line takes the unmarked slice by the guess's rule, and the marked writes hold the strongest copy by the margin (+0.38 against +0.18). |
| `GUESSES_R3.md` | G-R3, fixed on December 3 at 06:49 UTC before any write or training on it: the marked slice derived again from R2U's end beside a control on the unmarked store, in the margin's units, with the seam row read apart. |
| `SCORE_R3.md` | G-R3 scored at step 3's mean: the marked arm copies at +0.38 against its control's +0.24 at the reference's ink, text holds (its code bound missed by one row in her favour), naming at chance; the line takes the marked slice. |

What the measures mean, in a line each (`raster_panel.py read`): `ink` the share of samples whose level's middle stands at half the
range or more; `under` the share of that ink standing under ink in the line above within one place; `same` the share of samples at
the level one line back; `grey` the share at the shade levels (not the background, not the three heaviest); `born` ink with no ink in
the line above within two places and none just before it, counted a row. The nearest-mean ruler correlates a write with each digit's
mean image over the training documents' first pass; it is a ruler and trains nothing.
