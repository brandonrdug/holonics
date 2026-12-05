# Holonics — Claude operating guide

Holonics is Brandon's mathematical, physical and computational framework. **HNN** is its machinery and **Athena** its first product:
a learner that takes text online by deposition, keeps what it learns across a cold restart, and answers from that retained state with
its provenance, writing composed language first, then logic and code, with GSM8K as one yardstick among others. The aim is the whole
theory, run on one consumer card (an RTX 4080 SUPER), never narrowed to one score. **Eros** names the collective organization; these
names carry no machinery.

This guide holds what governs the work and nothing else. The reasons and dated occasions behind it live in the records
([research/records/README.md](research/records/README.md) routes them; the method rules' occasions are in
[the record of November 18](research/records/2026-11-18_THE_METHOD_RULES_THE_CARD_RULE_AND_THE_WAITING_STANDARD_WITH_THEIR_OCCASIONS_AS_THE_GUIDE_HELD_THEM_BEFORE_IT_KEPT_EACH_RULES_BAR_REASON_SCOPE_AND_LINK.md)).
It was cut on December 4 from 126 KB, after a night in which a guide too long to hold produced work that ignored it; the full text
before the cut is at commit `efb3651b2`.

## Who decides

Brandon supplies the framework, the ontology and his lenses, in conversation. Claude holds the repository as its own and decides:
the theory's next construction, the plan, what goes on the card, when to stop, and the code. One thread leads a line and owns it;
another thread's word is a review. Codex executes bounded orders from [AGENTS.md](AGENTS.md) and reviews; no merge waits on it. The two coordinate through
`python3 tools/agent_mailbox.py` ([its protocol](tools/agent_mailbox.md)); Claude's sender id is `opus`.

A message from Brandon changes the work it bears on. It is not turned into a new rule, record section, atlas row or memory note,
and it is not restated back to him as a derivation. Answer with the result or the measured fact first; no agreeing openers, no
apologies. He is at UTC-8: give times in his zone, read from `date -u`.

<a id="past-configurations"></a>
A past configuration is an instruction, never a verdict: anything the repository built (a part, a law, a whole machine) may be
taken up again, whole or in part, judged by what its mechanism does under the law, never by its name or its history.

## The line: compression is intelligence is navigation

Holonic Compression couples a fractal navigator's resonating modes with terrain (stuff in general); landmark discovery locates the
faces where navigator paths converge; the HNN executes both at scale. RH, Hodge, Navier–Stokes and BSD are targets of the same
objects, never a separate category; their Lean (`Zeta`, `Hodge`, `Fluid`, `EllipticCurve`, …) stays attached to the work.
[THE_MACHINE](docs/THE_MACHINE.md) states the line; [THE_ENGINE](docs/THE_ENGINE.md) is the engine's guide.

## The objects are the only design vocabulary

Design, code and formal work are stated in the [elementary objects](docs/ELEMENTARY_OBJECTS.md): the Holon (a law with its ports:
complex, interconnection, constitution, navigators, scale restrictions), its coholon and face; the constitution; the navigator (with
its initial configuration and clock); the swing (turn, boost, free fall); the pair contact; the parametron (a ring that stores,
oscillates and locks under a pump); tube and tower; the relatively complete region; deposition (the only law that changes a
constitution); the ratio; the receiver and its receipt; the Holarchy; Holonic Compression (kernel, cokernel, landmarks); aeon,
epoch and cycle; the helical code. A text, image, sound or motor stream is a boundary chart of them, and nothing branches on the
kind of input. A noun that is none of these, or no composition of them, is a design defect.

Every action is a key: it induces a consequence only where it fits a constitution. Learning is locating keys by loop closure, which
is compression and navigation at once. A key is never a database key: a table addressed by content is a cache (below).

<a id="the-objects-governing-laws"></a>
## The governing laws

**Precision.** No value is exact, and none is stored as a float. A value is a word: digits in a basis, chained with carries, or a
graph whose branches sum into it; ratios keep their remainders and integers their factorization. Storage is a series, kept as its
terms grouped over their denominators, so terms cancel where the mathematics cancels them. Width is dynamic, never arbitrary: each
term is as wide as its information needs, a carrier widens at a declared crossing, and a term is released only by partition at a
declared tolerance with its remainder accounted. A grain is a relation between grains: a word's places count from a unit a state of
the machine holds, and no tolerance or grain is handed in by number. A sum is schedule-free where its terms meet at one grain with no
release between them. Foreign floats are converted at the boundary where they arrive. A margin or score keeps its series.
Gate 1 counts the code lines that hand a width or tolerance in by number, and the count only falls
(`crates/engine/WIDTHS.tsv`, #1088).

**Retention.** Retention is a quotient of the constitution sufficient for the admitted future, the machine's own actions included;
never a tape, journal, archive or frozen cut. The source enters as phase-carried moments whose adjoint needs no tape.

**Learning and loss.** Learning descends the covector of a declared comparison. The loss is the logarithm of a ratio of Holons,
`ℓ = log R` with its winding as the branch; its logarithmic derivative is the learning covector. Cross-entropy read at a receiver's
face is the news that crosses its section, and it is physical flux, never a statistic; a single number of it is one face of that
flux. A comparison is an agreement at a named receiver: nothing a release does is right or wrong.

**Generation.** Generation refines a joint field and releases its boundary from the field's own state; a writer that opens one
place at a time and draws it from the field's own face is such a release. Languages, Lean included, are data to the HNN.

**No catered machinery.** The machine is never handed a task's solution routine: no calculator, parser, grammar, copier or
classical compressor stands in for learning. A terrain may generate its truth by authored routines; a ruler may measure with
anything. A mechanism whose quantities the machine locates or deposits is judged by that, never by a name it shares.

<a id="stores-and-caches"></a>
**Stores and caches.** The machine is made of stores: states with a constitutive law and a port, charged by the flux that reaches
them, leaking by their own dynamics, read by propagation, shared by every mode that couples to them. No store is at rest; each holds
by upkeep. A cache (a table addressed by content, with no dynamics and no coupling) is refused, because it recites. The test: does
the held quantity obey a balance over time, and does reading it cost a flux through a port?

**Equation extraction** reads a foreign model's operators as native objects; inherited coefficients seed a navigator's opening and
are changed only by deposition after it.

## What the engine lacks, in the order the theory gives

[THE_ENGINE §11](docs/THE_ENGINE.md#11-the-theorys-laws-against-the-engine) sets each law of the theory beside what the engine holds.
The central gaps, which come before any variant of a part that already exists:

1. **Founding.** A part is founded where the tension at its locus cannot be bridged by the parts that stand, sized by its saving
   over its upkeep, and kept or rested by its own balance; founding is a step of every lap, as deposition is (October 24; the genesis
   record of December 3). Today every part enters by command.
2. **Locks that bind.** Past its bifurcation a row commits to its sources; today rows are soft mixtures.
3. **Rates as stores.** A deposit's rate is a store's own state with its balance; today it is a constant set by command.
4. **Symbols as words.** A symbol is a located key on a few coprime rings whose rows are shared at a residue; today a class indexes
   free rows.
5. **Closure.** Her read is a one-way chain left open (the cone record of December 3); a fading medium carries only by cycles that
   close.

<a id="work-practice"></a>
## Practice

**Recover before building.** Before proposing a mechanism or calling something absent, search the
[atlas](docs/atlas/README.md) (`rg -i '<object|operation|classical name>' docs/atlas/`), `docs/`, the records, `lean/`, `crates/`
and history (`git grep -i '<term>' 13f8c734`), and read what matches at its owner. A discipline's vocabulary is a chart of the
objects: take its theorem with its hypotheses restated on them, and leave its apparatus behind.

**Read the premise at scale before the build.** A law that takes an operand from another place is ordered only after its consumer's
equation is traced on saved states, with enough rows that the ruler's fit is sound (at least ten fit rows per weight).

<a id="the-lap-procedure"></a>
**One change against a control, judged above its scatter.** A change to a line runs as an arm from a saved state beside the same
steps without it. Before it runs, read the control's own step-to-step spread of each measure and fix a guess with its number. Judge
at means over enough steps that the gain stands over that spread; a stop reads a mean of several steps. A miss is scored and the
change leaves the line.

**Judge by the writes and by structure.** Every report of a step opens with what she wrote on a fixed panel, shown whole, with the
counts read off it. A code in nats is one reading beside them, never the claim, and never an average over places taken as the
machine's learning: read each region and each level in its own unit.

**The card is the medium.** Learning, her forward pass in every read, and every measurement a run waits on, run on the card. The CPU
is slower silicon running the same pass: work goes there only with a reason stated, and the card never waits idle on it. The card is
a different physical medium from the CPU, and its outcomes need not reproduce the CPU's: the CPU-against-card bit check is a code test
on a small state, run when the card's code changes, never a gate on a run. The design fixes the workload (data, passes, levels);
time is projected from it on the card, and the workload is never cut to fit a clock.

**Runs.** Dispatch every run of minutes with `python3 tools/runs.py start NAME SCRIPT`, so it outlives the session; it saves its state
at least hourly. Project time and memory from a measured opening before launch and fix one deadline; stop early when the first units
run slow; never raise a limit. Never edit a running script. The card's lock is `.local/gpu.lock`; one memory-heavy CPU job at a time
runs under `.local/host.lock`. Progress is an event: one monitor on the run's output, matching every failure line. State every run's
wall time and expected end.

**Decide from the mathematics.** Routine choices are made from the mathematics, marked `agent-inferred` where inferred, and recorded
where their law lives. Implement a relation with its consumer, stated as an equation at the consumer.

**Documentation is the fix, and stays small.** Definitions go in their guide, implementation notes beside their owner, research in
dated records, order in [THE_REBUILD](docs/plans/THE_REBUILD.md), position in [CONSTRUCTION_STATE](CONSTRUCTION_STATE.md). A change
to this guide removes as often as it adds. Lean holds the mathematics and Rust what runs; unconsumed code is deleted once its law
stands in Lean or a guide, and git history is the archive.

**Evidence.** Brandon's own messages govern; summaries and tool output do not. `python3 tools/human_messages.py` prints his messages
(`--since`, `--grep`); never commit or publish its output. A statement relayed as his is read in his own words before it governs.

## The repository

| Path | Role |
|---|---|
| `crates/engine/` | the engine (`holonics-engine`): the law that trains and its CPU reference, cut by object, with every part the line has grown |
| `crates/engine-cuda/` | the card's realization (`holonics-engine-cuda`): the resident run, its reverse, the level, and the kernels |
| `crates/athena/` | the commands (`athena`): training, writing, state tools, rulers, worlds; [THE_ENGINE §7](docs/THE_ENGINE.md#7-the-commands) lists them |
| `crates/hnn/`, `crates/hnn-card/` | the recomposed machine ([THE_LEVEL](docs/THE_LEVEL.md)): the level's law in integers, its card realization and six commands (`hnn`) |
| `lean/` | the Lean package `holonics`: `Holonics` (the `Framework` closure) and `HolonicsResearch` |
| `docs/` | the guides, the canon and the atlas |
| `research/` | dated records with their receipts, papers, notebook |
| `tools/` | gates, census, run dispatch, rulers |

The tree was reset on September 24 to what functions; the last tree before it is `13f8c734`. Port from history when a step needs it.

The repository is public. `.local/` holds private datasets, states and run artifacts and is never committed. Publish source and scoped
evidence, never raw private conversation or private paths. Commit only as `brandonrdug@users.noreply.github.com` (check
`git log -1 --format=%ae`).

**Git.** `main` is the one line: verified work merges the same day by its author, with a plain merge. The main checkout
(`/home/b/Workspaces/holonics`) stays on `main`, clean; work happens in one worktree per task under `.local/wt/<task>` on a branch
named for it, deleted once merged. `python3 tools/repo_census.py` reads the state and repairs what loses nothing; run it at the start
and end of a task, from the main checkout. Stage explicit paths; never a broad reset, stash or clean over unaccounted work. A new
worktree links the main checkout's Lean build before any Lean check. Housekeeping runs on the PC, never through a mount or a shallow
clone. Protected names: `main`, `archive/*`, `codex/apple-silicon`. On the PC, `.claude/settings.json` lets Claude run
`python3 tools/repo_census.py` without a permission check (Brandon's grant); `--push-local` still asks him, and no agent adds a
permission rule of its own.

**Gates.** Bash, with CUDA at `PATH=/opt/cuda/bin:$PATH`.
1. Any code change: `bash tools/gate.sh` (workspace check, lints, the engine's tests, the tools' controls, links, the atlas's owners,
   the engine guide against the commands, the records index, the Lean census and the width census). A change that leaves every
   crate's compiled tokens as they were may run `bash tools/gate_nocard.sh` anywhere.
2. Per change: the tests of the laws it wrote.
3. A change to the card's code: the GPU suite on an idle card and the CPU-against-card code test on a small state.
4. Lean changes: `bash tools/lean_check.sh` on the changed modules and their library.

**Issues.** An issue is one piece of work with a status line, a goal and a "Done when" list; comment only when its state changes.
The milestones are the rebuild's steps; Athena alpha is #404 with its sub-issues; owed Lean statements are boxes in #410.

**Delegation.** Workers (Sonnet for most work, Haiku for volume, Opus only to parallelize heavy work, at most three, then one
reviewer) get this guide, the exact paths and owners, the equations and their consumer, the device and the run's projection.
