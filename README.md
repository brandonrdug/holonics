# Holonics

Holonics is Brandon's research programme: a mathematical, physical and computational framework for how situated things exist, interact,
change and become observable. It starts from the reality of difference: nothing is observed except as a difference that some receiver
can read. Its ambition is one account of those dynamics that holds from number theory and physics through to living tissue, and a
machine built from it that is useful on ordinary hardware. The **HNN** is that machine and **Athena** is its learner.

Brandon works on it with AI agents (Claude, and earlier Codex) that write most of the code, proofs and records under his direction. The
work is public so that anyone who finds it can see what we think, how far it has come and where it has failed. Nothing here is for
sale.

## State (December 7, 2026)

Training is paused. This section is the one place the state is kept; it is rewritten in place.

- **The machine is one C library with a half on the card** ([the network](docs/NETWORK.md)). Its one step is stated on
  [the law page](docs/THE_LAW.md) and built in [`src/step`](src/step/step.h). It prints the 42 lines its experiments derived first
  ([`reference/OUTCOMES.txt`](reference/OUTCOMES.txt)), under the sanitizers too, at about 30 ns a step from a thousand
  contacts to a million.
- **The Rust machines left `main` on December 7** and are whole at `8d019d50`. The older engine (87,763 lines) was a masked
  attention network trained by backpropagation and an integer Adam, with a keyed pseudo-random stream; on December 4 it wrote 93 of
  96 two-digit sums, 25 of 32 copies, 30 of 32 reverses and no prose. The recomposition (9,106 lines) was a count-and-mix byte
  compressor of the PAQ family that wrote 0 of 96 terrain rows. Seven maps of their mechanics set the library's modules.
- **Her first run** (the step alone, on the older engine's 1,560,341 symbols): 0 of 1,249 panel rows whole, where the
  older engine's best state wrote 518 of 672 plain rows; with navigators and a number's places, the world letting go where `=`
  stood, 1,163 of 1,185, among them close of lowercase letters, a class that world never moves, every sum, difference and
  product (432 of 432, every prompt unheard), all 256 code rows (sums, lengths, sorted lists, maxima, counts and indices),
  on a ring of ten she located from what she heard, and all 64 sentence rows (agreement, tense, nesting, plural) by a line's
  pieces. She writes what came two
  back (experiment 9). Navigators (experiment 11) copy and reverse unheard items where the world lets go: ten of ten each way,
  apart or mixed, every count kept; of the older engine's 64 lowercase moves, 32 copies and 32 reversals whole.
- **The formal library** (2,022 Lean files, 766,917 lines, no `sorry`) proves no open problem. Of 177 of its strongest theorems on
  the machine's mechanisms, 25 carry an argument of their own.
- **The tree was cut on December 6** from 16,328 files to 2,269. What left (records, papers, 60 guides, 130 rulers) is whole at
  `fd10fe83` and listed in [research/README](research/README.md). The atlas indexes the Lean library.

Since built: `number`, `planes`, the step on every core and its wiring on the card, `store`, `navigator`, `places`. Next: `graph`
and `group`.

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
