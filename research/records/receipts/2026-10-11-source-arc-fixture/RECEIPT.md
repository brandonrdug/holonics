# The tangent's context refusals, isolated on one shared source: receipt (October 11)

Refs #73. Codex's coverage qualification (API review of `8c94394cd`): the context test opened a new
`Arc<SourceMoment>` for every Word, so its commit and opening refusals were also source refusals, and did not
isolate the commit, opening or current guards of `Rides::binds`.

## Source scope

- Pin `f97403e31`, parent `bbed9e60c` (the integration merge of the streaming variation).
- Changed: `crates/holonics/src/hnn/tests/material_tangent.rs` (test-only) and the streaming-variation record
  (documentation). No library code changed (`diff_from_bbed9e60c.txt`, `source_f97403e31.sha256`). The joined
  native evidence at `bbed9e60c` therefore covers the library code of this pin. This receipt covers the one changed
  test module.

## The fixture

- New helpers: `source` (one declared source moment) and `unrun_on` (the unrun Word on a given source). `unrun`
  is `unrun_on` on a fresh source, as before.
- `a_tangent_refuses_equal_operands_of_another_commit_opening_or_current` (renamed from
  `…_another_commit_or_opening`) opens every Word on one shared source. It covers three varied contexts, each with
  equal operands:
  - another commit;
  - another opening (equal tick);
  - **new:** another current, with ring 0 one whole winding on (period 4, the same phase). It is refused at
    `crossed_at_held_momentum` and at `step`.
- The positive controls share the same source. For the commit and opening cases, a separately opened twin of equal
  context carries the tangent. For the current case, the positive control is the original Word `c`, which carries
  it at the crossing and at `step`. Each refusal is therefore its varied context's alone.

## Run

Fresh isolated target (`.local/target` of the fixture worktree), 5 build jobs, 4 test threads, under a 6 GiB scope,
beside the joined run at `bbed9e60c` (Codex's capacity read: 6 GiB + 8 GiB fits).

The deadline was set once at 1,200 s for the whole run, with one deadline per unit. These were unmeasured units,
planned from the nearest earlier reads:
- gate ≤ 58,767 ms;
- the material_tangent module ≤ 12,382 ms, from Codex's mt11 read;
- the fresh build unmeasured.

| Unit | Deadline | Wall | Peak RSS | Outcome |
|---|---|---|---|---|
| build (`--lib --no-run`) | 600 s | 48,505 ms | — | exit 0 |
| gate | 300 s | 69,229 ms | — | exit 0; guard doctests 77 passed (`gate_f97403e31_tail.txt`) |
| `hnn::tests::material_tangent` | 300 s | 14,073 ms | 1,780,340 KiB | 6 passed, 0 failed (`material_tangent_f97403e31.log`) |

Measured over planned:
- The gate ran 69,229 / 58,767 of its earlier upper read. It ran beside the joined run, inside its own deadline.
- The module ran 14,073 / 12,382, also inside its deadline.

## Earlier grades kept

- The first version's six-test pass at `8c94394cd` stands only for what it isolated: the source refusal and the
  material refusal. It is not evidence for isolated commit, opening or current guards.
- The draft failure `mt9` (5 passed, 1 failed, exit 101) is kept in the raw logs (private `.local/receipts-raw`).
- So is the whole-binary `material_tangent_world` read `keep_mt4` (exit 124 at 300,014 ms, INCOMPLETE). It is
  committed as `material_tangent_world_incomplete_dae851e7e.log` in the streaming-variation receipts.
