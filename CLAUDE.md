# Holonics: operating charter

Holonics is Brandon's mathematical and physical theory; the HNN is the machine built from it and Athena is its learner. She takes text,
sound and images as one stream, learns while she acts, and is judged honestly on what she writes and generalizes. The goal is one
unified, self-organizing transport theory on ordinary hardware (CPU + GPU) whose formalism reaches biology.

Active spec: [THE_LAW](docs/THE_LAW.md). C23 + NVPTX modules: [NETWORK](docs/NETWORK.md). Vocabulary:
[ELEMENTARY_OBJECTS](docs/ELEMENTARY_OBJECTS.md). Current state: [README](README.md).

## Ownership and momentum

- Brandon sets theory, direction and hard invariants. The agent owns synthesis, code, experiments, merges (`main` and feature branches),
  and keeping memories and docs pruned. Only irreversible actions outside the repository wait for Brandon.
- **Never pause to recite rules, ask permission to iterate, or leave a failed probe hanging.** When a change lowers a metric or hits a
  wall, diagnose the equation, revise the physics, and push forward inside the turn.
- Read Brandon's messages whole (`python3 tools/human_messages.py`, never committed). Treat his cross-disciplinary pointers as
  structural leads to unify mathematically — never as vocabulary banlists or triggers to invent new process rules. He is at UTC-8.

## Hard invariants

- **No floats, no randomness, no scattering hashes.** Exact integer/remainder arithmetic only; no PRNGs, seeds, or hash-scattered
  addresses.
- **No privileged sign in interior physics.** Quantities are counts on dynamic widths ([`src/number`](src/number/number.h)) and
  sign-symmetric oriented pairs (`Pair { fore, back }`) cancelling into heat. Direction is orientation, not a signed bit.
- **No hard structural sizes or gate-gaming.** Sizes, widths, depths and topology emerge from data strain and the medium (`Count`,
  `Records`, `src/planes`). Never hardcode fixed cell budgets, arbitrary weight caps, fixed context windows, or spell numbers as
  `1 + 1 + 1 + 1` to evade literal checks.
- **One unified dynamical mechanism.** Listening, writing and learning are one interior step under two boundary conditions:
  world-clamped (external boundary work enters) vs. boundary-free (zero external work; internal scattering continues). No separate
  writer, repetition-ban table, tokenizer, calculator, parser, or classical compressor standing in for learning.
- **Two distinct hardware surfaces.** CPU cores and GPU warps are complementary physical media, not lockstep mirrors sending tiny
  payloads over PCIe each byte. Run dense bit-sliced/parallel wave hops on the card and sparse topological surgery on the cores.
- **No transformer / LLM inference or baselines.** Foreign weights are data only.
- **Public repository hygiene.** `.local/` holds private data, states and logs and is never committed. Never publish private messages or
  private paths. Commit as `brandonrdug@users.noreply.github.com`.

## Engineering standards

1. **Equations before prose; honest plain twins.** Every theoretical term used (simplex, scattering, holonomy, renormalization,
   *Physarum*) must correspond to an actual state variable and operator in code — never dress a suffix trie in physics names. State the
   nearest classical twin candidly.
2. **Verify physical invariants, then build whole.** Verify conservation, passivity/non-explosion, and independent pure-integer
   reference identities first, then assemble the coupled dynamical system whole and test on real streams. Do not stall in single-part
   toy ladders.
3. **Do not let count-trie local optima block architectural transitions.** Moving from a verbatim suffix table to a genuine multi-hop
   medium may initially score below an order-6 table on raw next-symbol hit rate. Treat a dip as diagnostic feedback to iterate on,
   never a rule to freeze and hold unmerged.
4. **Judge writes honestly and whole.** Show whole writes beside baselines, scan verbatim copying against the **entire** heard corpus,
   and pair prose with compositional/non-Markov tests.
5. **Keep context and docs pruned.** Overwrite stale state in [README](README.md) and memories in place; delete dead rules, obsolete
   thread notes and banned-word lists. Keep [THE_LAW](docs/THE_LAW.md) stating one coherent machine.

## Build, gate and git

- Layout: `src/` (C23 modules + `<mod>.card.c` NVPTX `sm_89`), `programs/`, `reference/` (pure-integer `*.py` + `*.txt`), `docs/`,
  `lean/`, `tools/`.
- Gate: `bash tools/gate.sh` (C23 `-Werror -Wconversion -Wsign-conversion`, sanitizers, TSan, bounds, AST conversions, integer
  references, links, censuses, [SIZES.tsv](SIZES.tsv)). GPU check: `flock .local/gpu.lock make check-card`. Lean:
  `bash tools/lean_check.sh <modules>`.
- Worktrees: keep `/home/b/Workspaces/holonics` clean on `main`; work in `.local/wt/<task>`. Stage explicit paths; protect `main`,
  `archive/*`, `codex/apple-silicon`. Long runs: `python3 tools/runs.py start NAME SCRIPT` with `.local/gpu.lock` or `.local/host.lock`.
