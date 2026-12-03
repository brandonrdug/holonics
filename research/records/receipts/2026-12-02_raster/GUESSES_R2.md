# G-R2: the raster joins the main line, unmarked and marked (fixed 2026-12-03T03:16Z, before any write or training on either)

The arms start from T1's control end (the lead's `facets/t1/step_C_3/STATE.100`, the line as it stands) and differ from a control by
one change each, the three joined by `join-store` (six words: the codec already holds every octet both slices use, the line end among
them), on T1's build and terrain:

- **R2C**, the control: the state joined to the line's store as it stands (`store-2026-11-25-wide-wave`).
- **R2U**: joined to that store grown by the unmarked slice (`.local/corpus/raster-2026-12-02`, G-R1's: 566,640,000 octets, sha
  `c04a19b0…6223`; store `store-2026-12-02-wide-wave-raster`).
- **R2M**: joined to that store grown by the marked slice (`.local/corpus/raster-marked-2026-12-03`: the same 720,000 documents in the
  same order under the same chart, with a line end after every 28 samples; 586,080,000 octets, sha
  `8cc671d14f1eac37348cb43675ef5a84ee68dccfe28644e17edcff20bc545aad`; held 104,192 octets, sha `1a1e4246…6e55`; store
  `store-2026-12-03-wide-wave-raster-marked`, `STORE.tsv` sha `3cab35e6…a846`). Written by `tools/raster_panel.py write … --marked`;
  `tools/test_raster_panel.py` holds that a marked document is the unmarked one with a line end after every row.

Three steps of 100 sections each, read at step 3's mean (`MEAN.100`, sections 201 to 300). At step 3 each writes the whole panel (prose,
lined and plain moves, code, worked chains, the wave panel) and its raster panels: R2C and R2U the unmarked ones (finish 395, name 2,
draw 785, `.local/senses/see/panels-raster`), R2M the marked ones (finish 408, name 2, draw 812, `.local/senses/see/panels-raster-marked`;
the same 32, 128 and 20 held images, the same nearest-mean ruler). Step 0's whole panel is written once, from R2C's start: `join-store`
changes the pass line alone, so the three fields are one there. Scored with `raster_panel.py read CHART_raster.tsv FORMS --means
MEANS_raster.tsv --png`, which reads a marked write's rows back onto the raster (a short row filled with the background, a long one cut
at 28) so both forms stand on one ruler, and prints `ROWS` for a marked write.

The copy's margin is `under − (1 − (1 − ink)³)`, read from the `MEAN her write` line: what `under` stands above the chance its own ink
gives it (G-R1's first score: `under` rises with ink alone). On G-R1's rows: the start state −0.17, R1C after 1,800 sections −0.14,
R1A after 1,800 sections +0.33 (`under` 0.798 at ink 0.190), after 2,400 +0.38 (0.867 at 0.200); the reference +0.54.

| | Guess, at step 3's mean | Why |
|---|---|---|
| U1 | R2U copies and stays under G-R1's first lap: margin between +0.05 and +0.33, `under` under 0.80 | Unmarked, a row's start is told only by counting 28 places through samples. G-R1 took the copy over a lap of 1,800 sections, about 5.9 raster regions a section; here 300 sections give a sixth of the images |
| U2 | Text: R2U within 12 rows of R2C on lined and on plain moves (of 672 each), within 8 on code (of 256), within 3 on whole worked chains (of 56) | G-R1 cost the text nothing over two laps; a line changes 73 to 98 rows from one lap to the next on its own, and 300 sections stand inside that |
| U3 | Naming at chance: the image's own digit in at most 20 of 128 (chance 13), a drawing like the asked digit in at most 4 of 20 (chance 2) | The frame (784 places) stands beyond her reach of about thirty; nothing here shortens it |
| M1 | R2M reaches in 300 sections the copy the unmarked slice needed two laps for: `under` at least 0.86 and margin at least +0.30 | Marked, a row is a line, and the line already reads text by its lines (lined moves 59 of 64 whole, Z6) and locates a move's first place at a unit's edge (E1's kinds). The stroke above is one line back at the same offset, 29 places, inside her reach: the copy is the move she holds on text, carried to a new stream, not a law learned anew |
| M2 | Her rows end where a row ends: `ROWS` 28 samples long in at least 90% of the rows she ends | A line end is copied from the line above like any sample, 29 places back |
| M3 | Text: R2M within the bounds of U2 against R2C | As U2; the marks add one octet the text already holds in every line |
| M4 | Naming at chance, as U3 | The marks cut the frame into 28 rows but do not shorten it: 812 places from the name |

Sound, in all three: no voiced frame (`voice.py`), as G-R1 read on two laps.

The line takes the marked slice if M1 and M3 hold, the unmarked one if U1 and U2 hold and M1 misses, and neither if its text clause
misses. A miss names the term misread (the edge not read inside an image, the line end not copied, or the copy owed to more than the
line's moves) and is derived again.
