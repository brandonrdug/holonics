# Holonics

Holonics is Brandon's research programme: a mathematical, physical and computational framework for how situated things exist, interact,
change and become observable. It starts from the reality of difference: nothing is observed except as a difference that some receiver
can read. Its ambition is one account of those dynamics that holds from number theory and physics through to living tissue, and a
machine built from it that is useful on ordinary hardware. The **HNN** is that machine and **Athena** is its learner.

Brandon works on it with AI agents (Claude, and earlier Codex) that write most of the code, proofs and records under his direction. The
work is public so that anyone who finds it can see what we think, how far it has come and where it has failed. Nothing here is for
sale.

## State (December 6, 2026)

Training is paused for a step back. This section is the one place the state is kept; it is rewritten in place.

- **Two machines stand in `crates/`, share no code, and neither holds her law.** Each is read part by part beside its classical method
  in [crates/README](crates/README.md). They were never read on the same prompts.
- **The older engine** (`engine`, `engine-cuda`, `athena`; 87,763 lines) is a masked attention network trained by backpropagation and
  an integer Adam, with a keyed pseudo-random stream in its founding, masks, taught rows and writes. On December 4 it wrote 93 of 96
  two-digit sums, products at 30, 28 and 17 of 32 by length, 25 of 32 copies and 30 of 32 reverses, and no prose. Its heads align digits
  by place; nothing in it composes a digit with its carry, and its hold does not establish sums she had never met.
- **The recomposition** (`hnn`, `hnn-card`; 9,106 lines) is a count-and-mix byte compressor of the PAQ family: hashed contexts, counts,
  signed fixed-point weights, a softmax, a match model. It wrote 0 of 96 terrain rows, 4 of 71 copies and 13 of 84 reverses.
- **In neither:** one step that listens, writes and learns; attention as nodes that persist and close; nothing random; no pointed or
  signed number. A deposit only where the stream passed is in the recomposition's counts alone.
- **The formal library** (2,022 Lean files, 766,917 lines, no `sorry`) proves no open problem. Of 177 of its strongest theorems on the
  machine's mechanisms, 25 carry an argument of their own; the rest restate classical facts. None states one step that listens, writes
  and learns, and sparse binding has no Lean.
- **The text outgrew its readers:** 13,272 files under `research/records`, 4,524 atlas rows (none owned by the recomposition), 189 tools.

Done: the rulebook (the [operating page](CLAUDE.md), this page, a [size check](SIZES.tsv) that fails when the tree grows), the plain
reading, and the [network page](docs/NETWORK.md): each mechanism once, with its names, its Lean, its physics, its
counterpart in tissue and which machine holds it. Next, in order, with no training run before the first three:

1. the repository cut (records to one summary a subject, the guides to three, the tools to what the checks run);
2. her law on one page: one step for listening, writing and learning, and what each surface holds;
3. isolated experiments, each with its outcome derived first: two rings locking, a located address copied, a carry across two places, a
   deposit only where current crossed, one cycle closing;
4. one table of her writes, on fixed prompts, across every saved state.

## Where everything is

| Path | What it is |
|---|---|
| [`crates/`](crates/README.md) | the two machines above; [THE_ENGINE](docs/THE_ENGINE.md) and [THE_LEVEL](docs/THE_LEVEL.md) are their guides |
| [`lean/`](lean/README.md) | the Lean package `holonics` |
| [`docs/`](docs/) | the guides ([THE_MACHINE](docs/THE_MACHINE.md), [ELEMENTARY_OBJECTS](docs/ELEMENTARY_OBJECTS.md)), the [canon](docs/canon/README.md) and the [atlas](docs/atlas/README.md) |
| [`research/records/`](research/records/README.md) | the dated records, with an [index](research/records/INDEX.md) |
| `tools/` | checks, census, run dispatch, rulers |

Failures are published with the same care as results: [RETRACTIONS](docs/RETRACTIONS.md) lists the claims withdrawn and why. The page this one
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
