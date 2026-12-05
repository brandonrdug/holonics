# An observatory of her whole activity: she keeps images and sound where they recur, her read has no inertia in text, and her heads form a near organ and a far organ that images turn into a line-above organ

Refs #404. Status: [measured, December 5 (UTC), the lead (PC thread); line L's step-74 mean; reads on the card and the CPU reader, no
training, no part added]. Owners it reads: `write-next`, `read-strand-states` (reads, gates, and the `rows` mode's contact rows),
`crates/engine/src/contact.rs` (`strand_open_rows`). Receipts: [`receipts/2026-12-05_observatory/`](receipts/2026-12-05_observatory/),
with `observatory.sh`, the standing instrument that runs all three reads on any saved state; its first standing run, on line L
continued to step 84, shows the same picture (`persist_C84.out`, `geometry_C84.out`, `organs_tables_C84.out`).

## 0. Why an observatory

Every report since November has opened with scores of her writes against references, read place by place, and each miss has called for
a part. A free writer's drift belongs to her dynamics, not to any one place, and a per-place score cannot see it; the three premises
read on December 4 night were all per-place predictions and could not. The observatory reads her as one activity: every kind she reads
together (nine text slices, images, sound), and her own writing read by the same reader as her reading.

## 1. Persistence: what she keeps when she continues

Her writer continues 160 held prompts of ten kinds 256 places (`persist_L74.out`). Each 32-octet window, hers and the reference's, is
named by the kind whose second-order octet chain (counted on 2 MB of that kind's training documents) gives it the highest likelihood.

| kind | her windows named the prompt's kind, by distance 0 to 255 | the reference's | where hers go late (192 to 255) |
|---|---|---|---|
| raster (images) | 1.00 at every distance | 1.00 | raster 32 of 32 |
| wave (sound) | 0.69, 0.44, 0.31, 0.19, 0.19, 0.06, 0.12, 0.06 | 0.56 to 0.81 | raster 29, wave 3 |
| books | 0.19 to 0.38 | 0.62 to 0.88 | web 11, books 10, science 7 |
| theory | 0.19 to 0.50 | 0.38 to 0.75 | theory 9, web 7, books 5 |
| code | 0.50 to 0.69 | 0.69 to 0.88 | code 16, web 11 |
| acts | 0.00 to 0.25 | 0.00 to 0.31 | theory 10, code 8, web 6 |

Given an image's first seven lines she draws the rest stroke by stroke, each line carrying the stroke of the line above. Given a stretch
of sound she writes oscillations at a steady period (about 12 octets a cycle), which pass into the image's form past about 100 places;
sound and image share the same thirteen level octets in her encoding. Given text she leaves the prompt's register within a few words.

## 2. Geometry and motion

Her read after the last tick at 95,077 places (`geometry_L74.out`), standardized over the text and media places from 16 on:

- **Where kinds sit.** The nine text kinds' centres lie 0.08 to 0.48 of the mean within-kind spread (11.2) apart: one cloud. Images and
  sound lie 0.67 to 0.92 of it from every text kind and 0.85 from each other: islands. A held place named by its nearest centre:
  images 0.96, sound 0.98, wikidata 0.84, theory 0.61, books 0.33, web 0.16.
- **Her read has no inertia.** Along her own written places her read moves 14.2 to 14.8 a place, along the reference's 14.6 to 15.2:
  more than a kind's whole spread, the same writing and reading. From the first written place it stands 15.5 to 15.7 from where the
  prompt left it, and neither nears nor leaves.
- **Her circles hold alike on every kind.** A gated circle's hold `|γ|` across kinds ranges a median 0.10 (90th 0.17); grouped by the
  shape of that range, her circles differ mostly on sound, images and wikidata; none is specific to a register of text.

## 3. Organs

Every head's contact row at every tick and place of a smaller panel (6 rows of each kind, 8 of her writes and their references; 14,209
places; `organs_tables_L74.out`):

- **A near organ.** Heads 2 and 3 at ticks 0 and 1 put 0.45 to 0.69 of their rows on the 5 places behind, on every text kind.
- **A far organ.** Head 0 from tick 1 on puts 0.53 to 0.74 of its row 32 or more places back, on every text kind: the hearing that pays
  where a span recurs (the record of November 25, §5).
  *Corrected the same day:* in text, much of that far share is a sink on the passage's first site (head 0 parks 0.50 of its row there
  at tick 2 on books, 0.59 on her own writes), read in [the record of the drain](2026-12-05_HER_LEARNING_DRAINS_INTO_A_PASSAGES_FIRST_SITE_IN_TEXT_HER_FAR_HEAD_PARKS_HALF_ITS_ROW_THERE_AND_WHAT_SHE_ROUTES_FORWARD_IS_NOT_WHAT_SHE_LEARNS_FROM.md) §3.
- **A line-above organ in images.** On images head 0's share on the place 28 to 30 back (a line is 29) grows tick by tick: 0.03, 0.17,
  0.26, 0.29; heads 2 and 3 go from 0.89 and 1.00 near at tick 0 to 0.53 and 0.56 far at tick 1. Images reorganize the whole field.
- **One layout for all text.** Books, theory, logic and code differ by a median 0.04 of a row across ticks and heads (at most 0.13).
- **Her writing runs the same organs as her reading.** Her written places and the reference's differ by a median 0.004 to 0.008 of a
  row across ticks and heads (at most 0.054).

## 4. What it says

She keeps a form where the form recurs in the medium (an image's line, a sound's period) and her far organ re-hears it. A text's
register, topic and sentence so far never recur exactly, her read carries nothing slower than a place, and so her writing relaxes to
the mix of what she reads (her line's last step read code 94k pieces, acts 90k, science and web 44k each, logic 41k, theory 30k,
books 21k): she drifts into what she has read most (`agent-inferred` as the cause; the persistence and the inertia are measured). The
theory's object for what text lacks is mass, the held part of a current, a store held by upkeep: a quantity that persists while
everything around it moves. Where it is founded, the organ map says: charged by what her far organ hears, read by her near organ at
each place. Its premise is read on this panel, as the persistence of her writes' kind, before any build.

## 5. What this could repeat

- **Scores standing in for her.** What differs: no reference score opens this record; persistence, motion and organs are read on her
  whole activity, every kind together.
- **A modality left out.** Images and sound are read beside text here, and the observatory keeps them in every run.
