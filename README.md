# Holonics

Holonics is Brandon's research programme: a mathematical, physical and computational framework for how situated things exist, interact,
change and become observable. It starts from the reality of difference: nothing is observed except as a difference that some receiver
can read. Its ambition is one account of those dynamics that holds from number theory and physics through to living tissue, and a
machine built from it that is useful on ordinary hardware. The **HNN** is that machine and **Athena** is its learner.

Brandon works on it with AI agents (Claude, and earlier Codex) that write most of the code, proofs and records under his direction. The
work is public so that anyone who finds it can see what we think, how far it has come and where it has failed. Nothing here is for
sale.

## State (December 9, 2026)

This section is the one place the state is kept; it is rewritten in place.

- **The machine is one medium**, [`src/simplex`](src/simplex/simplex.h), with its equations on [the concept page](docs/THE_LAW.md).
  Contexts are vertices of a complex that grows by one face a symbol heard; each vertex counts what followed it, and shallower
  vertices count the distinct deeper contexts a symbol came through (counts of counts); a pulse of 2^32 runs from the deepest
  context to the ground, each junction keeping a discount set by its depth's frequencies of frequencies, and the ports hold
  all that entered. She writes by dealing the squared flow, with no draw. Its plain twin is interpolated Kneser-Ney over unbounded
  contexts (the sequence memoizer's minimal-path form), in integers. A pure-integer reference
  ([`reference/simplex.py`](reference/simplex.py)) derives its four test lines first and the C prints them, under the sanitizers
  and with the face sweep on the card.
- **On prose** (the first megabyte of the OCR'd books) she names the next symbol 54.9 times in a hundred over the ten tenths and
  spends 2.37 bits a symbol, with 574,205 faces, in 4.8 seconds on one core; on ten megabytes 57.0 and 2.23 bits, in 197 seconds
  and 1.0 GB. Before the tubes (below) the medium stood at 54.2 and 2.58 bits, and 55.9 and 2.48. Beside her on the same symbols:
  a table of the most frequent successor after six symbols names 54.0 (655,555 contexts), and 55.6 on ten megabytes (3.4 million);
  after four 51.8; the Witten-Bell prototype this medium grew from 52.7; the ring step it replaced 46.
- **Tubes.** A junction's hold is learned: when the world's symbol comes, its flow returns along the junctions it came through and
  credits each class of junction with what it gave against what reached it (the concept page). This is the first part of the theory
  in the medium that its twin, Kneser-Ney's fixed interpolation, lacks, and it is what moved the numbers above.
- **Her writes** are mostly words, in runs of a clause, with bursts of junk, some of it the books' own OCR. On ten megabytes, after
  "I was " she wrote "a native of unslaetk of us enxdtiV, upon the whole a, first of all , cAcross the mind of the lae. of the
  original grantdse, but even as a mere conception". The longest run copied from all she heard is 20 to 36 symbols a write.
- **Fusion** (two contexts with one future become one state, a description-length test, recursively) is built and checked on a
  small world, where it glues "th" and "wh", which are followed alike, and keeps "st" apart. Run on the stream it lowers her by
  9 to 17 points: gluing breaks the nesting the pulse runs down. Pruning a context into its suffix parent would keep it, and is
  next.
- **The card** holds only the face sweep, and at this size it is slower than the core it mirrors. Its own part (a dense sweep
  over many passages or many candidates at once) is not built.
- **Sound and sight** ([`programs/senses.c`](programs/senses.c)). A tower of shears: each level guesses the next place by a
  shear (differences for sound; the left, upper, plane and median neighbours for pixels; and a learned shear whose weights are pairs
  of counts moved by the returning residual), its medium hears the residual's coarse place (binary places and direction), and the
  levels are mixed by fading tubes. On eight LibriSpeech speakers (1.63 million samples) she spends 8.77 bits a sample where FLAC
  spends 9.33; on 2,000 MNIST digits, each level also hearing what it heard one row up, 1.26 bits a pixel where the context tree
  spends 1.39 and xz 1.42. On the LibriSpeech transcripts (5.3 MB of clean text) the text medium spends 1.85 bits a letter (xz
  2.27) and names 59.4 in a hundred (order-6 table 58.5).
- **Her writing in the senses fails.** Her sound is speech-like for a fraction of a second, then walks to the rail: nothing pulls
  a written signal back. Her digits are nearly blank (86 lit pixels of 6,272): nothing tells her where in the square she is.
  Next: tension in the medium and place in the frame, then one stream of sound with its transcript.
- **Retired on December 9:** the ring step and the Witten-Bell machine (whole at `afa50c33`); the Rust machines on December 7
  (`8d019d50`), the older of which wrote 93 of 96 two-digit sums and no prose.
- **The formal library** (2,022 Lean files, 766,917 lines, no `sorry`) proves no open problem. Of 177 of its strongest theorems on
  the machine's mechanisms, 25 carry an argument of their own.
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
