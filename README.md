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
- **On prose** (the first megabyte of the books) she names the next symbol 54.2 times in a hundred over the ten tenths
  (53 58 47 52 54 55 57 56 57 53) and puts 470 thousandths of the pulse on the symbol that comes, with 574,205 faces, in 4.2 seconds
  on one core. Beside her on the same symbols: a table of the most frequent successor after six symbols names 54.0 with 655,555
  contexts, after four 51.8; the Witten-Bell prototype this medium grew from 52.7; the ring step it replaced 46.
- **Her writes** are mostly words now, in runs of a clause, with bursts of junk where the flow is flat. After "I was " she wrote
  "a characteristic of the Montreal Herald sayrus ez remarkings , and the other proieoc^^^ appear as good as the restoration
  continued hearings on H.R. 1 1798". The longest run copied from all she heard is 20 to 34 symbols a write.
- **Fusion** (two contexts with one future become one state, a description-length test, recursively) is built and checked on a
  small world, where it glues "th" and "wh", which are followed alike, and keeps "st" apart. Run on the stream it lowers her by
  9 to 17 points: gluing breaks the nesting the pulse runs down. Pruning a context into its suffix parent would keep it, and is
  next.
- **The card** holds only the face sweep, and at this size it is slower than the core it mirrors. Its own part (a dense sweep
  over many passages or many candidates at once) is not built.
- **Retired on December 9:** the ring step, its store and its ten experiments, and the Witten-Bell machine beside it, whole at
  `afa50c33`. The Rust machines left on December 7 and are whole at `8d019d50`; on December 4 the older one wrote 93 of 96
  two-digit sums and no prose.
- **The formal library** (2,022 Lean files, 766,917 lines, no `sorry`) proves no open problem. Of 177 of its strongest theorems on
  the machine's mechanisms, 25 carry an argument of their own.
- **The tree was cut on December 6** from 16,328 files to 2,269. What left (records, papers, 60 guides, 130 rulers) is whole at
  `fd10fe83` and listed in [research/README](research/README.md). The atlas indexes the Lean library.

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
