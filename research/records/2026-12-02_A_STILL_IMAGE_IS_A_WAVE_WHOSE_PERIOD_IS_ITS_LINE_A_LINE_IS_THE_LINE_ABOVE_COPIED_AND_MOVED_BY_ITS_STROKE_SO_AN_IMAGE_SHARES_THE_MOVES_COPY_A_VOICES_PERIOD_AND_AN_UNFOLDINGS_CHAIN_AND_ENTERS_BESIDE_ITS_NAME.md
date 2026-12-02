# A still image is a wave whose period is its line: a line is the line above copied and moved by its stroke, so an image shares the moves' copy, a voice's period and an unfolding's chain, and it enters beside its name

December 2, 2026, 19:40 UTC. The senses' thread, on Brandon's message of 19:15 UTC that day. It follows
[the record of November 12 on a region's helix](2026-11-12_THE_PASSAGE_WIDENS_TO_FIVE_REGISTERS_OF_OPEN_TEXT_THE_CONSTITUTIONS_SIZE_AND_THE_ENGINES_RATE_BIND_BEFORE_THE_DATA_A_WIDTH_BELONGS_TO_ITS_PART_AND_A_REGION_DECLARES_THE_PERIODS_OF_ITS_OWN_HELIX.md)
(where MNIST was first read, and the mate one winding back was found worth the mate beside),
[the record of November 25 on the wave slice](2026-11-25_A_NIGHT_OF_ARMS_LEFT_HER_WRITES_WHERE_THEY_WERE_HER_DEPOSIT_ON_TEXT_TRIMS_LONG_RINGS_A_TEXT_ONE_TURN_BACK_TELLS_NOTHING_PAST_SIXTEEN_PLACES_A_SAMPLED_WAVE_TELLS_AT_EVERY_RING_A_SECOND_STREAMS_PAIRING_WAITS_ON_REACH.md)
(the chart every sampled wave takes), [the record of November 26 on her writer as a limb](2026-11-26_HER_WRITER_IS_A_LIMB_HER_ACT_RETURNS_THROUGH_HER_OWN_SENSES_AND_A_VOICE_IS_A_TUBE_SHE_PLAYS_AT_THE_RATE_OF_ARTICULATION.md)
(the speech pairs) and [the record of this day on unfolding](2026-12-02_AN_EVALUATION_UNFOLDS_AS_A_HEAD_WALKING_A_STRAND_EVERY_STEP_IS_ONE_DIVISION_WITH_REMAINDER_A_QUOTIENT_IS_THE_PRODUCTS_CHAIN_READ_UPWARD_AND_A_WRITTEN_SYMBOL_IS_THE_LOCK_HER_STORES_LACK.md).
Receipts: [`receipts/2026-12-02_raster`](receipts/2026-12-02_raster/README.md). Tools: `tools/raster_panel.py`,
`tools/wave_passage.py`. Atlas: `code.raster-line-is-a-copied-period`, `code.wave-rank-chart-on-free-octets`.

## 1. The lens

In the thread's words: vision has been left out while the text moved, though it is the easiest of the senses to bring in; the senses
carry general laws, they likely join the same centres her text uses, and they act as pivots between them, so bringing them in late is
unwise. Sound had stood out of the line's panel since December 1.

The lens is right, and the reason is the line's own: one law reads every stream (Method, "one law reads every stream"), so a sense
brought in late is a law of hers trained on one specimen. What follows states what an image shares with what she already does, and
builds it through the codec sound already takes.

## 2. The law

A raster scan reads an image a line at a time, as a television's signal does. The image is then one stream whose line is its period
(28 samples on MNIST) and whose frame is a period of periods (784). Nothing differs from a voice but the clock and the periods.

On that stream a line is the line above it, copied by the screw of one line `S^28`, and moved by the stroke's slant `S^(±1)`: a stroke
leaning right is the line above moved one place right. Where the copy fails a stroke is born (its top) or spent (its end), and those
are the remainders the copy leaves. The square of the line's screw and the slant's closes up to the screw by twice the lag
(`helical.square-closes-up-to-the-screw`), so a stroke that bends is a chain of such squares, one a line.

That is three things she already does, read as one:
- **The moves' copy.** Her moves copy a string at a distance and move it by a place. An image's line is that copy at a lag of 28, moved
  by its slant.
- **A voice's period.** A voiced sound repeats at its pitch period; an image repeats at its line. Both are a comb at a lag, and both
  hold a slower period above it (a syllable, a frame).
- **An unfolding's chain.** In long multiplication each line is the line above stepped by one digit with its carry
  (`radix.unfolding-class-kept`). In an image each line is the line above stepped by the stroke's slant. Both are a chain of states;
  each step is local and its law is the same at every line.

What none of the three gives is the end of the frame: closing a loop (the bottom of a 0, 6, 8 or 9) asks for a count of lines over the
frame, the period of periods, which her long copies and line breaks already miss (the period panel's carry). And naming an image (its
digit) is read through the far field, the coarse shape over the frame, where finishing an image is near and local.

## 3. What MNIST shows

Read on MNIST's 60,000 training images, 47,040,000 samples in raster order (`look.py`, `LOOK.txt`):
- the background (value 0) is 81% of the samples, and the three heaviest inks (252, 253, 254) another 6%;
- a sample correlates with the one a line back (lag 28) at 0.811, with the one before it at 0.809, with the line back moved by one at
  0.741 (27) and 0.629 (29), and at 0.539 two lines back; a frame back (784, the image before) at 0.283;
- of the ink (value 128 or more, 13% of samples), 89% stands under ink in the line above within one place, and 76% in the same place.

So the line back is the stream's strongest tie, as strong as the place before. That agrees with the count ruler of November 12 (the
mate one winding back worth the mate beside: 0.5604 against 0.5642 nats a sample at sixteen levels, `tower.raster-mate-across-a-winding`).

What differs from November 12: that record's design had a region declare its helix's periods (`tower.region-helix-periods`, not built).
This slice declares none. The image's octets stand with no line break inside them, and the period of 28 is left for her rings to locate
as they locate a voice's pitch. Whether she does is the first guess (R1).

## 4. One chart for every wave, and its atom

The image takes the chart every sampled wave takes (`wave_passage.cuts_of`): thirteen levels of equal mass on the octets no UTF-8 text
holds (C0, C1, F5 … FF), so no level shares a class with a letter, and the codec the line already has holds all thirteen. No part, chart
or encoding is the image's own. (A stroke chart and a speech-cell chart drafted on November 30 were set aside for this one chart and
are not in the tree.)

One term was missing. Equal masses cannot cut a distribution whose atom (a value with more mass than a level) outweighs a level: the
closed form puts several cuts at the atom and leaves levels empty. The background is such an atom (0.81 against a level's 1/13). The
chart now takes, where the closed form leaves a level empty, the contiguous levels of the greatest entropy (`atom_cuts`, a layered
dynamic programme over the values present). The atom then stands alone in its level, and the rest share the others as evenly as the
values allow. Where no atom stands, the closed form's cuts are kept bit for bit, so sound's chart is unchanged (gate 1's controls hold
all three: the atom alone, the greatest entropy over every contiguous partition on sixty small cases, and the closed form kept).

On MNIST the chart is: 0 alone (81%); nine levels of about 1.34% each over 1 … 251; 252 alone; 253 alone; 254 and 255 together
(`CHART_raster.tsv`). Its entropy is 0.953 nats a sample.

## 5. Beside its name

The image enters as the speech pairs did (`tools/speech_pairs.py`): a document is the image and its digit, so its places stand in one
region with the symbol her arithmetic and her moves already hold. One passage asks both ways: the image then its name, or the name
then the image, by the parity of `key(ID:r)`. That makes the pivot the lens names: naming is recognition, drawing is generation from
a symbol, finishing is continuation, and all three are read on one arm.

The slice (`raster`, in the store's list of slices): MNIST's training images twelve passes, 720,000 documents, 566,640,000 octets,
the wave slice's share within 2%. The held documents are 128 of MNIST's test images, whose writers wrote no training image.

## 6. The panels and their ruler

Three panels are written from the held documents (`raster_panel.py panel`):
- **finish** (32 rows): the top fourteen lines of an image; she writes the rest, its line's end and its name (395 places);
- **name** (128 rows): a whole image; she writes its digit (2 places);
- **draw** (20 rows, two a digit): a digit; she writes an image (785 places).

The ruler reads her written images beside the reference's: how much ink, how much of it stands under ink in the line above, how much
is grey shade, how many strokes are born from nothing, and which digit's mean image the write correlates with most. It shows the
images as pictures. It was held to planted writes (rule 11, `PLANT.txt`): the reference's bottom halves read `under` 0.94; each line
copied from the line above moved by one reads 1.00; the reference's own levels in no order read 0.37 with 22 strokes born a row; the
nearest-mean reading names 110 of 128 whole images and 67 top halves.

## 7. The guesses, and the failures they name

The guesses are fixed in [`GUESSES.md`](receipts/2026-12-02_raster/GUESSES.md) (19:33 UTC, before any training on the slice). The
failures they predict are the text's and the voice's ([the record of November 30 on a blend read ring by ring](2026-11-30_EVERY_WRITE_IS_A_DECODE_OF_A_CARRIED_ITEM_AND_THE_ITEM_DOES_NOT_SURVIVE_THE_CARRY_BOUND_A_BLEND_READ_RING_BY_RING_IS_A_CENTROID_OR_AN_ALIAS_AND_THE_ITEM_IS_READ_BY_ITS_POINTING_AND_ITS_RESIDUES_AGREEMENT.md)): she takes the line's copy first (R1);
she smears a stroke over its neighbours, the centroid, wider and greyer than the reference (R2); she begins strokes where none stood,
the alias (R3); she names an image's digit well above chance through its coarse shape (R4); she carries a stroke straight on and leaves
a loop open at the bottom (R5); a digit opens a drawing whose strokes run on while the name's pull fades (R6); and the rest of the
panel stands where the control's does, with no pitch in the voice yet (R7). The line takes the slice if R1 and R7 hold; a miss names
the term that was misread, and it is derived again.

## 8. The arm

G-R1: the line's standing state joined to the store grown by `raster` (the six-word `join-store`, since the codec already holds the
thirteen octets), against the same state joined to the store as it stands, so the two differ by the slice alone. Both train the line's
own lap and are read at their lap's mean, on the whole panel with the sound panel and the three raster panels; the raster panels are
also written from the start state before either trains. Its card time is the lead's.
