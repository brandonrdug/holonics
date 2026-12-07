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

- **Two machines stand in `crates/` and share no code.** The older engine (`engine`, `engine-cuda`, `athena`; 87,763 lines) wrote, on
  December 4 and by its own writer, 93 of 96 held sums whole, products at 30, 28 and 17 of 32 by length, 59 of 64 lowercase copy and
  reverse moves and 222 of 256 code lines, and no prose. The December recomposition (`hnn`, `hnn-card`; 9,106 lines) wrote, on its own
  panels, 0 of 96 terrain rows, 4 of 71 copies and 13 of 84 reverses. The two were never read on the same prompts, and no thread set the
  two generations side by side while the work went on.
- **The recomposition, read plainly, is a count-and-mix byte compressor** of the PAQ family described in the theory's words: hashed
  contexts over the last eight bytes, a four-slot table of counts, signed fixed-point weights, a softmax, a match model, and a greedy
  selection of contexts. A write deposits nothing. Of the theory's 27 elementary objects it realizes one, the face. The theory's central
  demands (one mechanism for listening, writing and learning; a step that touches only what it reaches; attention; closure; nothing
  random; no floats) are not in it.
- **What carried the older engine's arithmetic has not yet been read plainly.** No crate is cut before that reading.
- **The formal library** (2,022 Lean files, 766,917 lines, no `sorry`) proves no open problem. It holds identities and bounded cases
  around RH, Hodge, Navier–Stokes and BSD, and the machine uses almost none of it.
- **The text outgrew its readers:** 13,272 files under `research/records`, 4,524 atlas rows (none owned by the recomposition), 191 tools.

What happens next, in order, with no training run before the first six are done:

1. this rulebook (the [operating page](CLAUDE.md), this page, and a [size check](SIZES.tsv) that fails when the tree grows);
2. a plain reading of both machines: what state exists, what one step does, what carried each thing she could write;
3. one network page: each mechanism with its names, the Lean that proves it, its physics, its counterpart in tissue, and which machine
   holds it;
4. the repository cut (records to one summary a subject, the guides to three, the tools to what the checks run);
5. her law on one page: one step for listening, writing and learning, and what each surface holds;
6. isolated experiments, each with its outcome derived first: two rings locking, a located address copied, a carry across two places, a
   deposit only where current crossed, one cycle closing;
7. one table of her writes, on fixed prompts, across every saved state.

## Where everything is

| Path | What it is |
|---|---|
| [`crates/`](crates/README.md) | the two machines above; [THE_ENGINE](docs/THE_ENGINE.md) and [THE_LEVEL](docs/THE_LEVEL.md) are their guides |
| [`lean/`](lean/README.md) | the Lean package `holonics` |
| [`docs/`](docs/) | the guides ([THE_MACHINE](docs/THE_MACHINE.md), [ELEMENTARY_OBJECTS](docs/ELEMENTARY_OBJECTS.md)), the [canon](docs/canon/README.md) and the [atlas](docs/atlas/README.md) |
| [`research/records/`](research/records/README.md) | the dated records, with an [index](research/records/INDEX.md) |
| `tools/` | checks, census, run dispatch, rulers |

Failures are published with the same care as results: [RETRACTIONS](docs/RETRACTIONS.md) lists the claims withdrawn and why. The longer
statement of the theory, the reading routes and the list of what has not worked, which this page carried until December 6, are at
[`fd10fe83`](https://github.com/brandonrdug/holonics/blob/fd10fe83/README.md), with the position file and the agents' guides of that
date beside it ([CONSTRUCTION_STATE](https://github.com/brandonrdug/holonics/blob/fd10fe83/CONSTRUCTION_STATE.md),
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
