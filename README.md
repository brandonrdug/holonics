# Holonics

Holonics is Brandon's research programme: a mathematical, physical and computational framework for how situated things exist, interact,
change and become observable. It starts from the reality of difference: nothing is observed except as a difference that some receiver
can read. Its ambition is one account of those dynamics that holds from number theory and physics through to living tissue, and a
machine built from it that is useful on ordinary hardware. The **HNN** is that machine and **Athena** is its learner.

Brandon works on it with AI agents (Claude, and earlier Codex) that write most of the code, proofs and records under his direction. The
work is public so that anyone who finds it can see what we think, how far it has come and where it has failed. Nothing here is for
sale.

## State (December 11, 2026)

This section is the one place the state is kept; it is rewritten in place.

- **The machine is one medium**, [`src/simplex`](src/simplex/simplex.h), with its equations on [the concept page](docs/THE_LAW.md).
  Contexts are vertices of a complex that grows by one face a symbol heard; each vertex counts what followed it, and shallower
  vertices count the distinct deeper contexts a symbol came through (counts of counts); a pulse of 2^32 runs from the deepest
  context to the ground, each junction holding what its tube has learned, and the ports hold all that entered. Twin: interpolated
  Kneser-Ney over unbounded contexts, in integers. A pure-integer reference derives its test lines first and the C prints them.
- **On web prose** (mixed case: answers, articles, papers), one core, bits a letter beside PPMd of order 32, xz and zstd: 32 MB
  1.917 (1.934, 2.142, 2.188) in 2 minutes, two levels 1.895 in 8 minutes and 2.6 GB; 128 MB 1.802 (1.822, 2.044, 2.076), two
  levels 1.784 in 54 minutes and 8 GB; 256 MB 1.750 (1.783, 2.024, 2.041) in 21 minutes and 7 GB.
- **Tubes.** When the world's symbol comes, its flow returns along the junctions it came through and credits each class of junction
  with what it gave against what reached it: the first part of the theory in the medium that its twin lacks. Classes split also by
  depth and by the top successor's count take 0.8% off the bits at 32 MB; a tube of each junction's own costs bits, as a junction is
  crossed too seldom to learn alone.
- **Her writes** are words in runs of a clause. One carried remainder serves every mouth, and which mouth fires is a division of it
  keeping quotient and remainder: hearing pushes the world's places into it, writing draws them back, one map crossed two ways,
  exactly. After 256 MB of web prose, given " said ": "that he would
  suggest that many of these solutions worked for me and I didn't think about looking at the machine in the new company security
  context with SDL2 for the memorial considerations in the sa". Her longest run copied from the world is 30 to 36 letters in 200.
  Twin: a Kneser-Ney letter model sampled at temperature 1/2 by an asymmetric numeral system's decoder.
- **Holds** ([`src/hold`](src/hold/hold.h)). A class kept across a stretch of the units level 1 hears: one class holds every stretch
  and splits where a split pays in binary places, its first sides cut by the symbol whose count varies most from stretch to stretch,
  and the stretch is the length whose splits pay most. On 32 MB of web prose it keeps 288 classes of 128 units, about a paragraph
  each. Writing, the held class is a bag its stretch draws down, and each unit written spends a count from every context it came
  through, given back when she hears. Of 100,000 letters written at 32 MB (twin: a unigram mixture over blocks with a Markov chain
  over their classes), 96% of the 30-letter windows are distinct, the longest run of spaces is 96 letters (the world's 148), her
  rarer words come back within a hundred words 231 times in a thousand against 42 in her words reordered (the world's 585 to 54),
  and ([`tools/reads.py`](tools/reads.py), millibits above an orderless floor) a word tells the next 252, the eighth 20 and the
  sixteenth 17 (the world's 149, 25 and 18). The class moves on as a junction deals (Witten and Bell): at 256 MB "I" holds from a
  hundred words to the next 0.37 and "you" 0.30 (the world 0.46, 0.41; one count more each class, 0.31, 0.22).
- **Levels** ([`src/holarchy`](src/holarchy/holarchy.h)). A unit ends where its level's certainty halves, and a medium above hears
  units as symbols. On text she has not heard the units are words and morphemes: "|re|ason|ing |is |re|lation|al". Writing from the
  level above (twin: word-level Kneser-Ney over Harris's units) is no better than the letters alone; weighing each unit by what
  the letters expect of its first letter, a space doubled between words falls from 167 to 3 in 100,000 letters (the world 4). **Stretches** of the units each level above the bottom last heard (4, 16, 64, ...) are junctions whose tubes
  learn their weight: level 1 spends 4.0% fewer bits on units it knew at 32 MB. They hold what she heard, not her unlearned writes;
  over places each place keeps its own, grown while some place has heard two.
  Level 1 **lends down** what it last heard, each stretch a junction of the letters, its units that begin the run she is hearing
  lent as the letters that would come next: two levels take 1.2% fewer bits than one at 32 MB (1.895 against 1.917 a letter).
- **Fusion** (gluing contexts with one future) glues "th" and "wh" on a small world; on the stream it costs 9 to 17 points.
- **The card** holds the face sweep, the hold's growth, her writing and her hearing at every level. Growing, every count, square,
  test and score of every stretch at every length is a lane. Writing, every port's share is a lane: at 32 MB 100,000 letters take
  36 seconds, where one core took 9 minutes. Hearing, many places of the world are heard at once, each its own wave through the
  one medium at every level; each place, each chunk of a junction's edges and each asked edge is a lane, and the cores work each
  place's lendings at once. Over 4,096 places one level hears 32 MB in 15 seconds (one core 230), two levels in 114 (one place on
  one core, 8 minutes), 128 MB in 4 (one core, 54) and 256 MB in 11, in 8 and 13 GB of the card.
- **Sound and sight** ([`programs/waves.c`](programs/waves.c)). One passive line of two-port scattering junctions hears sound and
  pixels by the same code (twin: the gradient adaptive lattice, its reflections the PARCOR coefficients of MPEG-4 ALS), closed
  past its 32 junctions into rings to 320 (twin: CELP's pitch predictor); one medium hears the place, one the coarse residual,
  mixed by fading tubes. On eight LibriSpeech speakers she spends 8.95 bits a sample (FLAC 9.33); on 2,000 MNIST digits 1.37 bits
  a pixel (context tree 1.39, xz 1.42), finding the row above with no width given.
- **Rings and figures** ([`src/ring`](src/ring/ring.h)). State that turns, and a class held across a whole turn. Given 2,000 MNIST
  digits as a bare stream of lit-or-not pixels, with no width, she keeps a ring of 28 after 2,048 pixels and a second ring of
  28, turned by the first one's carry, after 65,536: every period is tried at once and one is kept when its table of counts says
  what it counted in fewer places than without its phase. A figure is a class of whole turns, founded when no figure scores a
  turn better than the ground and held while a turn is written. Her 256 squares written free are digits: 13.8% lit (the world
  13.1%), each differing from the nearest square she heard in a median of 44 pixels (25 to 61 from the tenth to the ninetieth
  in a hundred; the world's own squares 47, 24 to 70). She spends 0.194 bits a pixel against 0.204 without figures (PPMd of
  order 16 on the second half, pixels packed: 0.194). She also kept a ring of 2 above the squares: the file alternates two kinds of digit. Twin: a mixture of
  Bernoulli templates. A whole turn is scored on the card at its carry, a lane a figure, and the card writes the same squares
  as the processor standing in for it (2,000 digits heard and 256 written in 11 seconds; 32 standing in). On all 60,000 digits, in 12 minutes on
  the card: the same rings, 2,139 figures (342 holding one square), 0.159 bits a pixel against 0.196 without figures, and her
  squares a median of 47 pixels from the nearest heard (the world's own 34). The card waits on one square at a time; many
  squares heard at once, as text's places are, is not built. It is lit-or-not, beside the medium and not yet in its wave.
- **Counters** ([`src/ring`](src/ring/ring.h)). A pair of kinds, one raising a count and the other lowering it, kept when its
  level stays within the places of what she has heard and its table saves places. Given 2 MB of code, every octet a kind and
  nothing told, she keeps ( ), [ ] and { } and no other of 32,640 pairs. They share one word of what is open, the innermost
  last: a closer with nothing of its own to close leaves it alone, and an opener is let go when the odds pass even that it
  never closes. The word tilts her mouth; it is not in her wave.
- **Fixed conventions** ([`tools/logic_panel.py`](tools/logic_panel.py)). A panel asks what prose cannot: 86 prompts with one
  right continuation, and 240 lines of unheard code cut where brackets are open, the world's own continuation beside hers.
  After 2 MB of code, her letters alone: no sum of 24 or product of 8 right (`5 * 8 = 400`), counting right 2 times in 10. Of
  the 240 she closes within the world's length 92 times and closes a wrong bracket 11 times (the world 156 and 0); with the
  counters' word, 144 and 0. 256 MB of web prose gives her no sum either. She does not return to a name: asked at a word's
  edge after 32 MB of prose, two levels, 0 of 8 in sentences (`Bob thanked in the first pl`) and 1 of 4 in code. A stretch
  gives every unit it holds a share; a name wants the units of its kind, and she has no kinds of units.
- **Steps** ([`src/ring`](src/ring/ring.h)). In a school of the one-digit sums with 16 of the 100 pairs never said, her
  letters write 76 of the 84 sums she heard and none of the 16 she did not: a context recalls and does not add. Adding is a
  state on a line that every kind steps by an amount of its own (a counter is two kinds stepping one each way), and the
  steps are solved: kinds are tried as the one that rests the state, the one after which the world says where it is, and
  a mark that says which line; a kind's step is by its place, so a numeral is the sum of its digits' steps; each stretch
  between rests is an equation, and a try is kept by what it foretold. Every octet a kind and nothing told: of the sums of
  numbers below 100 she hears 335 of the 10,000 and writes 199 of 200 unsaid ones, 108 of them with an answer she never
  heard; with differences in the same world 144 of 200 of those, below nought too; of one-digit products the 4 unsaid of
  12 whose answer she has heard. Her letters alone write none. Only in a school: in prose a reveal is rare, and a product
  of longer numbers is not a step along a line.
- **Her sound** is judged by ear, and has failed it twice on December 11: first as loudness shaped like speech over a steady
  noise, then, with bores, as whispers with bare tones through them; the form below is with Brandon. The parts, in
  [`programs/waves.c`](programs/waves.c): the hold of text in a tower over what the line did not foresee; a bore, a class of
  stretches by the line's own reflections, the mean of its stretches, what it leaves of a stretch read off its form over
  how the stretch met itself; a ring for each stretch, found on the low end of what its reflections left; and the stretch's
  level, dealt with its bore. The bare tones had four causes, each measured: the mouth's first resonance taken for a pitch
  a stretch in nine, and written near 480 Hz; the directions her medium dealt for the even part repeating a tenth of the
  time; a bore that was its last stretch and not its class; and a tilt that gave any choice heard once half a share. Two
  thirds of her wave also lay below 60 Hz, since a line of junctions has no nought at rest; every part of her source is now
  brought back over a turn. After thirty minutes of speech (349 seconds to hear it and write a minute; 1,700 bores), beside
  the world ([`tools/loudness.py`](tools/loudness.py)): loudness within 2 dB of the whole world's at the quiet tenth, the
  middle and the loud tenth, 24% of frames silent (25%), 0.3% of her energy slow (0.2%), roughness 32 (36), 68% of live
  frames pitched (70%), a frame's shape knowing the next's by 536 millibits (570). Short: her loudness knows the frame
  100 ms on by 334 millibits (534), and runs of a tone between 400 and 1,000 Hz remain, the longest 80 ms. These reads are
  needed and are not enough: three times they passed what the ear did not. The third: voices, and a new speaker every
  stretch, "a radio turned rapidly". Counted from her bores (four speakers in the thirty minutes, 1,479 of 1,700 bores one
  speaker's) she changed speaker at 397 stretches in 1,000, since a bore dealt from the one before falls back on every bore
  she knows half the time. A hold over the bores, the hold of text again, holds a voice across 256 of them and tilts which
  are dealt: 113 in 1,000 (the world's stretches read the same way, 81). That form is with Brandon. Twin: a
  mixed-excitation linear-predictive vocoder with a speaker state.
- **No nearness between contexts.** After "the alpha sat", "the beta sat" (20 times each) and "the alpha jumps" (5) she gives
  "jumps" none in 1,000 after "the beta ". Interior modes (each context joins the mode whose futures agree with its own, and the
  mode's junction follows its own) gave it 31, and nothing on real text at either level, so they are not in the medium. Her own
  table law answers it: what followed "the beta" takes 13.4 places to say in a row of its own and 7.7 in the row of its kind,
  so it should share its kind's row, which gives "jumps" 0.12. She has no kinds of units. In scratch, moving each word to the
  kind that most shortens the description finds names, places, verbs and numbers as kinds on 16 MB of prose. Not built.
- **The formal library** (2,022 Lean files, 766,917 lines, no `sorry`) proves no open problem; of 177 of its strongest theorems
  on the machine's mechanisms, 25 carry an argument of their own.
- **The tree was cut on December 6**; what left is listed in [research/README](research/README.md).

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
