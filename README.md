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

- **The machine to build is on one page:** [the law](docs/THE_LAW.md), one step that listens, writes and learns. It is built once,
  in C ([law/](law/README.md)), prints the outcomes its experiments derived first, and takes about 30 ns a step from a
  thousand contacts to a million. Its open choices were settled by experiment.
- **Two machines stand in `crates/`, share no code, and neither holds the law.** Each is read part by part beside its classical
  method in [crates/README](crates/README.md). They were never read on the same prompts.
- **The older engine** (`engine`, `engine-cuda`, `athena`; 87,763 lines) is a masked attention network trained by backpropagation and
  an integer Adam, with a keyed pseudo-random stream in its founding, masks, taught rows and writes. On December 4 it wrote 93 of 96
  two-digit sums, products at 30, 28 and 17 of 32 by length, 25 of 32 copies and 30 of 32 reverses, and no prose. Nothing in it
  composes a digit with its carry, and its hold does not establish sums she had never met.
- **The recomposition** (`hnn`, `hnn-card`; 9,106 lines) is a count-and-mix byte compressor of the PAQ family. It wrote 0 of 96
  terrain rows, 4 of 71 copies and 13 of 84 reverses.
- **The formal library** (2,022 Lean files, 766,917 lines, no `sorry`) proves no open problem. Of 177 of its strongest theorems on the
  machine's mechanisms, 25 carry an argument of their own. The [network page](docs/NETWORK.md) gives each mechanism once.
- **The tree was cut on December 6** from 16,328 files to 2,269. What left (records, papers, 60 guides, 130 rulers) is whole at
  `fd10fe83` and listed in [research/README](research/README.md). The atlas indexes the Lean library.

Eight of the older engine's states were read on six fixed panels on December 7 (best: 518 of 672 plain rows, 70 of 96
terrain). Next, in order ([law/README](law/README.md)): listening and writing as the law states them; time as place,
clock rings moved by what she hears; her first run, on the world records the older engine heard, read beside its states; the
card's sweep at arrivals.

## Where everything is

| Path | What it is |
|---|---|
| [`crates/`](crates/README.md) | the two machines above; [THE_ENGINE](docs/THE_ENGINE.md) and [THE_LEVEL](docs/THE_LEVEL.md) are their guides |
| [`lean/`](lean/README.md) | the Lean package `holonics` |
| [`docs/`](docs/) | three guides ([THE_LAW](docs/THE_LAW.md), [NETWORK](docs/NETWORK.md), [ELEMENTARY_OBJECTS](docs/ELEMENTARY_OBJECTS.md)), the crates' two, and the [atlas](docs/atlas/README.md) |
| [`law/`](law/README.md) | the build of the one step: reference arithmetic and derived outcomes |
| [`research/`](research/README.md) | what the records established, by era; the rest is at `fd10fe83` |
| `tools/` | checks, run dispatch, world and panel builders |

The page this one
replaced on December 6 is at [`fd10fe83`](https://github.com/brandonrdug/holonics/blob/fd10fe83/README.md), with the position file and
the agents' guides of that date ([CONSTRUCTION_STATE](https://github.com/brandonrdug/holonics/blob/fd10fe83/CONSTRUCTION_STATE.md),
[CLAUDE](https://github.com/brandonrdug/holonics/blob/fd10fe83/CLAUDE.md),
[AGENTS](https://github.com/brandonrdug/holonics/blob/fd10fe83/AGENTS.md)).

## Building and checking

You need a Rust toolchain for edition 2024 (1.88 or newer) and, for the formal library, Lean `v4.33.0` through `elan`, with Mathlib,
CSLib and PhysLib fetched by Lake. The older engine's CUDA crate builds without a CUDA toolkit: it reports that its kernels are absent and
refuses to open a card.

```bash
bash tools/gate.sh                             # the workspace check, lints, tests, the tools' controls, links, censuses, sizes
mkdir -p .local                                # the GPU lock lives here
flock .local/gpu.lock cargo test -p holonics-engine-cuda -- --include-ignored --test-threads=1  # alone, on an idle NVIDIA card
bash tools/lean_check.sh                       # the Lean foundation, Holonics
bash tools/lean_check.sh HolonicsResearch      # the research library
```

## License

Holonics is dual-licensed under [MIT](LICENSE-MIT) or [Apache-2.0](LICENSE-APACHE), at your option. Third-party material keeps its own
notices.
