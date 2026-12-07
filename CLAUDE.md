# Holonics: operating page

Holonics is Brandon's mathematical and physical theory. The HNN is the machine built from it and Athena is its learner: she takes text,
sound and images as one stream, learns while she acts, and is judged by what she writes. The aim is the whole theory running on one
consumer computer, and a theory that reaches biology.

This page holds facts, bounds and checks. It holds no theory and no rule about tone. The machine to build is stated on one page,
[THE_LAW](docs/THE_LAW.md); [ELEMENTARY_OBJECTS](docs/ELEMENTARY_OBJECTS.md) is the vocabulary of the Lean library and the C library. The state of the work is the State section of
the [README](README.md), and nowhere else. The 15 KB guide this page replaced on December 6 is at commit
[`fd10fe83`](https://github.com/brandonrdug/holonics/blob/fd10fe83/CLAUDE.md).

## Who decides

Brandon sets the theory and the bounds. The thread that leads a line decides its engineering and merges its own work. A step outside the
repository that cannot be undone waits for him. His messages are read in his own words (`python3 tools/human_messages.py`, whose output
is never committed); a summary of them does not govern. He is at UTC-8.

## Bounds

- **Nothing random** anywhere in the machine: no random draw, no seed, and no hash that scatters addresses, which is a random draw by
  another name.
- **No float and no privileged sign** in the machine's arithmetic. A quantity is a count on a finite interval, a ratio keeps both of its
  counts, and a direction is which way a path is crossed. A fixed-point integer with an implied point is still a pointed number.
- **One mechanism.** Listening, writing and learning are one step of one network, run for a longer or shorter time. A design that gives
  them separate machinery is wrong before it is built.
- **Two surfaces.** The CPU and the card are different physical media. Each holds the part of the machine that suits it, with a port
  between them. Neither is a copy of the other to be kept in step, and both should be busy during a run.
- **No task routine** is handed to her: no calculator, parser, copier or classical compressor stands in for learning.
- **No inference of a transformer or a language model**, and no baseline from one. Foreign weights are data.
- **The repository is public.** `.local/` holds private data, states and runs and is never committed. No private conversation or private
  path is published. Commit as `brandonrdug@users.noreply.github.com`.

## Five checks on every change

1. **Sizes only fall.** `python3 tools/size_check.py` reads the ceilings in [SIZES.tsv](SIZES.tsv) and fails on growth. A ceiling rises
   only in a diff that says why.
2. **The plain twin.** A design is written beside the nearest classical method, line for line, with the difference the theory forces and
   what that difference should make her do. A part that differs from its twin only in its name is not built.
3. **Her writes, side by side.** A change to what trains is reported with the same fixed prompts as the row before it, her output shown
   whole, beside the best any machine here has written. A change that lowers a row says so first.
4. **Outcomes first.** An experiment isolates one mechanism, and its outcome is derived and written down before it runs. No training run
   starts on a guess.
5. **A new idea changes a line, or nothing.** It edits the page that states the law, or it is left alone. It does not become a record, a
   Lean identity and an atlas row.

## Where things are

| Path | What it is |
|---|---|
| `src/` | the library: one directory a module, its card kernels beside its C ([NETWORK](docs/NETWORK.md)) |
| `programs/` | experiments and readings run on the library, each printing lines a file holds |
| `reference/` | the slow, obvious arithmetic that derives those lines first, and the lines (`OUTCOMES.txt`) |
| `lean/` | the Lean package `holonics`: `Holonics` and `HolonicsResearch` |
| `docs/` | three guides (THE_LAW, NETWORK, ELEMENTARY_OBJECTS) and the atlas |
| `research/` | one summary of the records; the rest is at `fd10fe83` |
| `tools/` | checks, census, run dispatch, world and panel builders |

The last tree before the September 24 reset is `13f8c734`; the tree before the December 6 step back is `fd10fe83`; the last tree
with the Rust machines (`crates/`) is `8d019d50`.

## Building and checking

Bash, with CUDA at `PATH=/opt/cuda/bin:$PATH`.

- Any change: `bash tools/gate.sh`, on any machine. It builds the library with every warning an error, holds the outcomes three ways
  (`make check`: the reference, the programs, the programs under the sanitizers), reads the bounds off the code, and checks links,
  censuses and sizes.
- A change to the card's code: its programs alone on an idle card, under `flock .local/gpu.lock`, on the PC.
- Lean: `bash tools/lean_check.sh <modules>` on the changed modules and their library.

## Git and runs

- `main` is the one line. Verified work merges the same day by its author, with a plain merge. Stage explicit paths; never a broad reset,
  stash or clean over unaccounted work. Protected names: `main`, `archive/*`, `codex/apple-silicon`.
- On the PC the main checkout (`/home/b/Workspaces/holonics`) stays on `main`, clean, and work happens in one worktree per task under
  `.local/wt/<task>`. `python3 tools/repo_census.py` reads the state at the start and end of a task.
- A run of minutes starts with `python3 tools/runs.py start NAME SCRIPT`, so it outlives the session. Its time and memory are projected
  from a measured opening and it has one deadline. The card's lock is `.local/gpu.lock`; one memory-heavy CPU job at a time runs under
  `.local/host.lock`. Never edit a running script.
