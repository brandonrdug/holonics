# Holonics

Holonics is Brandon's mathematical and physical theory. The HNN is the machine built from it and Athena is its learner: she takes text,
sound and images as one stream, learns while she acts, and is judged by what she writes. The aim is the whole theory running on one
consumer computer, cores and card, with a formalism that reaches biology.

The concepts and the machine built from them: [CONCEPTS](docs/CONCEPTS.md). The library's modules, and its nouns read against the
elementary objects: [NETWORK](docs/NETWORK.md). The objects, the vocabulary of the Lean library: [ELEMENTARY_OBJECTS](docs/ELEMENTARY_OBJECTS.md).
The state of the work: the State section of the [README](README.md), and nowhere else.

## Who decides

Brandon sets the theory and the bounds. The thread leading a line owns its engineering, its experiments and its merges to `main`. A
step outside the repository that cannot be undone waits for him. His messages are read whole with `python3 tools/human_messages.py`
(its output is never committed). He is at UTC-8.

## The machine's bounds

- Dynamic bit-fields with carried remainders (no IEEE float, no static exactness): no value is exact and none is stored as a float; an integer register (`|·|_2`) and a float (`|·|_∞`) are rational cuts at two Ostrowski places, and neither is the value. Width is a dynamic tolerance (`unit × count + rest`, widened on demand by Ziv receiver-cut enclosures via [`src/number`](src/number/number.h) — never a frozen silent-truncating `Q16` wall or fixed `W`). Mathematical `exp`/`log` are canonical charts navigated by certified arbitrary-precision `Count` enclosures (`DynamicPrecision`, `LogChartEnclosure`). No random draw, no seed, no hash that scatters addresses.
- No privileged sign: a quantity is a count ([`src/number`](src/number/number.h)); a direction is which half of a `Pair` holds it,
  or which way a path is crossed.
- No fixed sizes: widths, depths and the complex grow from what she hears.
- One mechanism: listening, writing and learning are one step, with the boundary clamped by the world or left free.
- Two surfaces: the cores and the card each hold the part of the machine that suits them.
- No task routine (calculator, parser, tokenizer, copier, classical compressor) and no inference of, or baseline from, a transformer
  or language model. Foreign weights are data.
- The repository is public: `.local/` (data, states, runs) is never committed, no private message or path is published, and commits
  are by `brandonrdug@users.noreply.github.com`.

A result is reported beside its classical twin and the best baseline on the same symbols, with her writes shown whole.

## Layout, build and git

| Path | What it is |
|---|---|
| `src/` | the C23 library, one directory a module, its card kernels (`<module>.card.c`, NVPTX) beside its C |
| `programs/` | programs run on the library, each printing lines a file holds |
| `reference/` | pure-integer Python that derives those lines first, and the lines |
| `lean/` | the Lean package `holonics` (`Holonics`, `HolonicsResearch`) |
| `docs/` | the three guides and the atlas |
| `tools/` | the gate, censuses, run dispatch, world and panel builders |

- `bash tools/gate.sh`: the library with every warning an error, the lines held by the reference, the programs and the programs under
  the sanitizers, the bounds read off the code, links, censuses and [SIZES.tsv](SIZES.tsv). The card: `flock .local/gpu.lock make
  check-card`. Lean: `bash tools/lean_check.sh <modules>`.
- `main` is the one line. The main checkout (`/home/b/Workspaces/holonics`) stays on `main` and clean; work happens in
  `.local/wt/<task>`, staged by explicit paths, merged plainly. Protected: `main`, `archive/*`, `codex/apple-silicon`.
- A run of minutes starts with `python3 tools/runs.py start NAME SCRIPT`; the card's lock is `.local/gpu.lock` and a memory-heavy
  host job's is `.local/host.lock`.
- Earlier trees: `13f8c734` (before the September 24 reset), `8d019d50` (the last with the Rust machines), `fd10fe83` (before the
  December 6 cut), `afa50c33` (the last with the ring step), `d44798f71` (the last with the kinds).
