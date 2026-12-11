# Holonics

Holonics is Brandon's research programme: a mathematical, physical and computational framework for how situated things exist, interact,
change and become observable. It starts from the reality of difference: nothing is observed except as a difference that some receiver
can read. Its ambition is one account of those dynamics that holds from number theory and physics through to living tissue, and a
machine built from it that is useful on ordinary hardware. The **HNN** is that machine and **Athena** is its learner.

Brandon works on it with AI agents (Claude, and earlier Codex) that write most of the code, proofs and records under his direction. The
work is public so that anyone who finds it can see what we think, how far it has come and where it has failed. Nothing here is for
sale.

## State (December 10, 2026)

This section is the one place the state is kept; it is rewritten in place.

- **The machine is one medium**, [`src/simplex`](src/simplex/simplex.h), with its equations on [the concept page](docs/THE_LAW.md).
  Contexts are vertices of a complex that grows by one face a symbol heard; each vertex counts what followed it, and shallower
  vertices count the distinct deeper contexts a symbol came through (counts of counts); a pulse of 2^32 runs from the deepest
  context to the ground, each junction holding what its tube has learned, and the ports hold all that entered. Twin: interpolated
  Kneser-Ney over unbounded contexts, in integers. A pure-integer reference derives its test lines first and the C prints them.
- **On web prose** (mixed case: answers, articles, papers), one core, bits a letter beside PPMd of order 32, xz and zstd: 32 MB
  1.917 (1.934, 2.142, 2.188) in 2 minutes, two levels 1.895 in 8 minutes and 2.6 GB; 256 MB 1.765 (1.783, 2.024, 2.041) in 22
  minutes and 7 GB.
- **Tubes.** When the world's symbol comes, its flow returns along the junctions it came through and credits each class of junction
  with what it gave against what reached it: the first part of the theory in the medium that its twin lacks. Classes split also by
  depth and by the top successor's count take 0.8% off the bits at 32 MB; a tube of each junction's own costs bits, as a junction is
  crossed too seldom to learn alone.
- **Her writes** are words in runs of a clause. One carried remainder serves every mouth, and which mouth fires is a division of it
  keeping quotient and remainder: hearing pushes the world's places into it, writing draws them back, one map crossed two ways,
  exactly (a held line pushes 4,096 symbols in and draws them back). After 256 MB of web prose, given "It was a ": "good time to get
  a good understanding of the real thing. So when I start my script to verify that the path is correct and try again./At line:1
  char:1/+ Now the new Azure AD was classified as biomarker". Her longest run copied from the world is 32 to 47 letters in 200.
  Twin: a Kneser-Ney letter model sampled at temperature 1/2 by an asymmetric numeral system's decoder.
- **What her words know of each other** ([`tools/reads.py`](tools/reads.py), on a free write of 400,000 letters after 2 MB of
  transcripts, in millibits above an orderless floor): a word tells the next 666 (the world's 400), the fourth 11 (13), and from the
  sixth on nothing, where the world's still tell 6 at sixteen words and 3 at sixty-four. Written from the level above she binds
  neighbours harder still (941) and knows nothing past six either. Nothing in her holds what a stretch is about.
- **Holds** ([`src/hold`](src/hold/hold.h)). A class kept across a stretch of the units level 1 hears: one class holds every stretch
  and splits where a split pays in binary places, and the stretch is the length whose splits pay most. On 2 MB of transcripts it
  keeps stretches of 8,192 units and 32 classes, nearly each a book: "MATTHEW, MARILLA, MISSUS RACHEL", "WENDY", "D'ARTAGNAN,
  MUSKETEERS, GUARDSMEN". Writing 400,000 letters with the class held (twin: a unigram mixture over blocks with a Markov chain over
  their classes), beside the same writer without it: how much a hundred words' count of SHE goes with the next hundred's rises from
  67 to 268 thousandths (the world's 586), HE from 22 to 108 (537); I and YOU stay near nought, and what her words know past six
  words stays nought. Her rarer words come back within a hundred words 15 times in a thousand, as often as in her words reordered
  (12); the world's 172 (7). A class that also counts what she wrote in its stretch brings them back (337, reordered 165) by
  repeating her phrases, and is not kept. A book is the scale that pays most here; a voice and a paragraph lie below it, in classes
  not yet held.
- **Levels** ([`src/holarchy`](src/holarchy/holarchy.h)). A unit ends where its level's certainty halves, and a medium above hears
  units as symbols. On text she has not heard the units are words and morphemes: "|re|ason|ing |is |re|lation|al". Writing from the
  level above (twin: word-level Kneser-Ney over Harris's units) is no better than the letters alone and copies longer runs (91
  letters at 32 MB). **Stretches** of the units each level above the bottom last heard (4, 16, 64, ...) are junctions whose tubes
  learn their weight: level 1 spends 4.0% fewer bits on units it knew at 32 MB. They hold what she heard, not her unlearned writes,
  so her rarer words still come back no more than chance. Level 1 **lends down** what it last heard, each stretch a junction of the
  letters, its units that begin the run she is hearing lent as the letters that would come next: two levels take 1.2% fewer bits
  than one at 32 MB (1.895 against 1.917 a letter). Not built: writing there costing what is active.
- **Fusion** (a description-length test that glues contexts with one future) glues "th" and "wh" on a small world; run on the
  stream it lowers her by 9 to 17 points, as gluing breaks the nesting the pulse runs down.
- **The card** holds only the face sweep, slower at this size than the core it mirrors; its own part, dense sweeps over many
  passages or candidates (the level above's deal among them), is not built.
- **Sound and sight** ([`programs/waves.c`](programs/waves.c)). One passive line of two-port scattering junctions hears sound and
  pixels by the same code (twin: the gradient adaptive lattice, its reflections the PARCOR coefficients of MPEG-4 ALS), closed
  past its 32 junctions into rings to 320 (twin: CELP's pitch predictor); one medium hears the place, one the coarse residual,
  mixed by fading tubes. On eight LibriSpeech speakers she spends 8.95 bits a sample (FLAC 9.33); on 2,000 MNIST digits 1.37 bits
  a pixel (context tree 1.39, xz 1.42), finding the row above with no width given.
- **Her writing in the senses** is not yet speech or digits. Her sound keeps speech's loudness and clicks less with the new writer,
  but it is a steady band of noise with no syllables or silences: nothing in her holds time past a few hundred samples. Her digits
  are strokes along the rows with no shape: nothing in her knows where in the square she is.
- **No nearness between contexts.** After "the alpha sat", "the beta sat" (20 times each) and "the alpha jumps" (5) she gives
  "jumps" none in 1,000 after "the beta ". Interior modes (each context joins the mode whose futures agree with its own, and the
  mode's junction follows its own) gave it 31, and nothing on real text at either level, so they are not in the medium. Next:
  rings as the medium's own state, so a phase knows the period and the frame.
- **Retired:** the ring step and the Witten-Bell machine on December 9 (`afa50c33`); the Rust machines on December 7 (`8d019d50`).
- **The formal library** (2,022 Lean files, 766,917 lines, no `sorry`) proves no open problem; of 177 of its strongest theorems
  on the machine's mechanisms, 25 carry an argument of their own.
- **The tree was cut on December 6** from 16,328 files to 2,269; what left is whole at `fd10fe83` and listed in
  [research/README](research/README.md).

## Where everything is

| Path | What it is |
|---|---|
| [`src/`](src/) | the library, a directory a module ([the network](docs/NETWORK.md)) |
| [`programs/`](programs/) | experiments and readings run on the library; [`reference/`](reference/) derives their lines first |
| [`lean/`](lean/README.md) | the Lean package `holonics` |
| [`docs/`](docs/) | three guides ([THE_LAW](docs/THE_LAW.md), [NETWORK](docs/NETWORK.md), [ELEMENTARY_OBJECTS](docs/ELEMENTARY_OBJECTS.md)) and the [atlas](docs/atlas/README.md) |
| [`research/`](research/README.md) | what the records established, by era; the rest is at `fd10fe83` |
| `tools/` | the gate, checks, run dispatch, world and panel builders |

The page this one replaced on December 6 is at [`fd10fe83`](https://github.com/brandonrdug/holonics/blob/fd10fe83/README.md).

## Building and checking

You need clang (C23, with its NVPTX target) and `make`; for the card, an NVIDIA driver; for the formal library, Lean
`v4.33.0` through `elan`, with Mathlib, CSLib and PhysLib fetched by Lake.

```bash
make check                                     # the library and its programs; the outcomes held three ways
bash tools/gate.sh                             # the gate: the library, its bounds, the tools' controls, links, censuses, sizes
bash tools/lean_check.sh                       # the Lean foundation, Holonics
bash tools/lean_check.sh HolonicsResearch      # the research library
```

## License

Holonics is dual-licensed under [MIT](LICENSE-MIT) or [Apache-2.0](LICENSE-APACHE), at your option. Third-party material keeps its own
notices.
