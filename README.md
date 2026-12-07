# Holonics

Holonics is Brandon's research programme: a mathematical, physical and computational framework for how situated things exist, interact,
change and become observable. It starts from the reality of difference: nothing is observed except as a difference that some receiver
can read. Its ambition is one account of those dynamics that holds from number theory and physics through to living tissue, and a
machine built from it that is useful on ordinary hardware. The **HNN** is that machine and **Athena** is its learner.

Brandon works on it with AI agents (Claude, and earlier Codex) that write most of the code, proofs and records under his direction. The
work is public so that anyone who finds it can see what we think, how far it has come and where it has failed. Nothing here is for
sale.

## State (December 6, 2026)

Training is paused. This section is the one place the state is kept; it is rewritten in place.

- **The machine to build is on one page:** [the law](docs/THE_LAW.md), one step that listens, writes and learns. Nothing is built from
  it yet. Its five experiments had their outcomes derived first ([law/](law/README.md)).
- **Two machines stand in `crates/`, share no code, and neither holds the law.** Each is read part by part beside its classical
  method in [crates/README](crates/README.md). They were never read on the same prompts.
- **The older engine** (`engine`, `engine-cuda`, `athena`; 87,763 lines) is a masked attention network trained by backpropagation and
  an integer Adam, with a keyed pseudo-random stream in its founding, masks, taught rows and writes. On December 4 it wrote 93 of 96
  two-digit sums, products at 30, 28 and 17 of 32 by length, 25 of 32 copies and 30 of 32 reverses, and no prose. Nothing in it
  composes a digit with its carry, and its hold does not establish sums she had never met.
- **The recomposition** (`hnn`, `hnn-card`; 9,106 lines) is a count-and-mix byte compressor of the PAQ family. It wrote 0 of 96
  terrain rows, 4 of 71 copies and 13 of 84 reverses.
- **The formal library** (2,022 Lean files, 766,917 lines, no `sorry`) proves no open problem. Of 177 of its strongest theorems on the
  machine's mechanisms, 25 carry an argument of their own. None states one step that listens, writes and learns. The
  [network page](docs/NETWORK.md) gives each mechanism once, with what is checked.
- **The tree was cut on December 6** from 16,328 files to 2,269. The records, papers, 60 guides and 130 rulers that left are whole at
  `fd10fe83` and listed in [research/README](research/README.md). The atlas stays as the index into the Lean library.

Next, in order, with no training run before the first four ([law/README](law/README.md) has the detail):

1. the step in C on the processor, printing the derived outcomes exactly;
2. the deposit measured from a thousand contacts to a million;
3. the law's open choices, each as an experiment with its outcome derived first;
4. one table of her writes from the older engine's saved states, on fixed prompts;
5. the plan for the card and the first text she hears, with those in hand.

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
