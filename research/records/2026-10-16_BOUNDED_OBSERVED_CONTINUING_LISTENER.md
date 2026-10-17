# Bounded observed continuation at the host listener boundary

Issues: #73, #148, #62. Grade: initial fixed-precision consumer verified; receiving-precision integration host gates verified; diagnostic unrun.

The fixed-precision listener described in the baseline sections below was the initial bounded
consumer. The integration at the end of this record now makes receiving-precision
publication the default and keeps that earlier path only as an explicit matched control. The
baseline verification does not verify the new integrated consumer.

## Initial fixed-precision consumer baseline

### One native path

`listener --observed-continuing` routes every delivered source and answer class through
`Reference::observe_cell_continuing`, on the same resident and moment across sections.
The composition retains the helical pair interaction's helix, pair, faces and uniform
occurrence placement; its cell holonomy, tube and tower laws are unchanged. Section index
and source/answer role are exterior provenance printed beside each native per-cell receipt.
The receipt includes the cumulative delivered count. No task-specific learner is added.

Current invocation reproducing the historical baseline:

```
listener --observed-continuing --learn STREAM.hlsn --population 65536 \
  --max-release-octets 1 --keys KEYS.bin --fixed-precision-control [--learn-count N]
```

Population and release cap must be explicit, positive and fixed before frame parsing.
Population is never inferred from any future answer length or enlarged to fit a dataset.
The native field admission still refuses an inadmissible declaration. The reader uses the
existing HLSN1/octets boundary; a source passage and a nonempty answer each include their
existing chart's end cells, which are delivered and counted like every other class.

At question end, before the answer's classes are obtained, the consumer clones the existing
resident and refines/releases on its existing moment through native `CellLaw::Draw`. Only
that clone ingests generated classes. No generated target is compared or deposited; no
trunk handles, caches, constitution, carried motion or clocks are changed. Output retains
raw classes and their lossless chart display. There is no numeric answer scoring, delimiter
validation, delimiter stopping or repair: the route stops at its explicit cap, native hold,
or declared population. Even the fork may not consume a class past the same population.

The old generic section route, its argument defaults and its release helper are unchanged.
Only the host entry recognizes the new flag. This is opt-in bounded fixed-precision mode.
Precision publication, arrival-context configuration, checkpoint/resume and separate
section-read/release options refuse explicitly. The moment is never discarded/reopened to
circumvent an incompatibility.

### Acceptance and limits

The synthetic 32-class listener checks cover:

- Two one-byte-question/one-byte-answer sections: eight source classes and eight answer
  classes. All per-cell receipts and all resident fields except exterior wall timings
  equal independent, direct raw native API deliveries in the same order.
- Actual native two-cell generation reaches its cap. The learned trunk's complete Debug
  representation, including wall timing and caches, remains byte-exact before/after the fork.
- The same question with two different answer suffixes and lengths has identical source
  receipts and question-end release, under the same declared population and release keys.
- Horizon refusal at the production field's identity capacity (23,799). The bulk-ingest
  fixture tests the boundary, not learning at every horizon cell. Near the horizon a fork
  emits only the one remaining cell; at the horizon both observation and fork refuse
  further cells with no trunk change.
- Missing explicit bounds and incompatible options refuse before file IO. Existing
  boundary, diagnostic and octet-chart tests remain compatible.
- One CLI section with synthetic question `A` and answer `B` reports eight delivered
  classes and raw release `[0, 0]`. This is a plumbing receipt, not useful text generation.

The first cross-run test compared all derived Debug text, including exterior WallTimes,
so it failed even though native receipts matched. Its only state-text differences were
measured timings. The corrected test excludes only that named timing field between
independent runs; same-trunk fork/refusal identity excludes nothing. No native machinery
or fixture content was changed to address that assertion defect.

This is not full multimodal learning, spatial occurrence placement, GPU execution,
serialized observed resume, indefinite capacity or product-level generation acceptance.
Native landmark/key-location scheduling (`locate_keys`) is also not wired into this route;
the exterior draw-key stream used for generation is distinct from that missing integration.
Raster intensities use the inherited flattened octet chart; PCM still refuses. The
native per-cell atomic clone and printed receipts are correctness costs, not a performance
strategy. Independent static review found no remaining scoped blocker.

### Baseline verification

See `receipts/2026-10-16-observed-listener/` for source pins, build/test logs and compressed
synthetic CLI native receipts. Build uses Rust 1.99.1, Cargo locked, one job, debug info zero,
incremental off, and the existing target. The fixed build ceiling is 180 seconds; each
predeclared tiny test workload has a fixed 60-second ceiling and one Rayon thread. The
main build took 35,062 ms, peak RSS 1,541,952 KiB. No ceiling was raised. Subsequent
example-only builds took roughly one second. The two-section check took 43,264 ms
(43,264/60,000 of its ceiling), suffix independence 24,243 ms, and CLI smoke 12,461 ms.
Detailed final horizon and compatibility measurements are in their receipts.

The initial disk check found 836 MiB free; after builds and retained receipts, approximately
587 MiB remained. The repository-required full workspace/guard/doctest gate was not run
under this measured disk constraint. It remains a release/merge blocker, not a waived
requirement. GPU gates were not run. No publication or long training was performed.

## Receiving-precision consumer integration (host gates verified)

The bounded host consumer now selects one path once during argument parsing and keeps it for every
source class, answer class and chart-end class, across the same open resident moment and section
sequence:

- With no new switch, `listener --observed-continuing` calls
  `Reference::observe_cell_continuing_with_receiving_precision` for every delivered class. The
  native operation compares and deposits the actual reached observation, checks the declared
  receiver's receiving-precision event, publishes it when present, and ingests the same raw class
  into the same moment. The output includes the returned structured precision evidence: whether it
  was checked, captured receiving features, any event, before/after commits and exponents, and the
  before/after enclosed-ledger balances.
- `--fixed-precision-control` instead selects the historical
  `Reference::observe_cell_continuing` primitive. It has no level or rate value, and no user
  precision knob was added. Both paths still require an explicit positive population and release
  cap before frames are read.

Current invocation uses the same required bounded inputs, with an optional fixed control switch:

```
listener --observed-continuing --learn STREAM.hlsn --population 65536 \
  --max-release-octets 1 --keys KEYS.bin [--learn-count N] [--fixed-precision-control]
```

`--checkpoint-in`, checkpoint/resume variants, `--precision`, and separate section read/release
options remain unsupported. The same mode is applied before, and after, the question-end release;
release still runs only on a clone. Section index and source/answer labels remain exterior
provenance. The legacy listener route and GPU implementation are unchanged. The helical pair
interaction remains attached to its helix, pair, faces and placement, with cell holonomy, tube and
tower laws still in scope.

The listener tests now replay the same two-section `A→B, C→D` class sequence through the matching
direct primitive in each mode and compare complete native receipts plus all resident fields except
independent-run wall timings. The release-fork assertion compares the entire trunk representation
without excluding timing fields. The answer-variant test runs the integrated default with one- and
two-byte answer suffixes and requires identical source receipts and question-end release before
the section delivers those answers. These revised tests now pass on the integrated candidate: integrated two-section replay
43.361 seconds, fixed control 43.159 seconds, suffix independence 23.665 seconds, horizon
10.162 seconds, and argument guards 1.511 seconds. Each has its own unchanged 60-second ceiling.
The nine other listener tests also pass. The full workspace check, guard lints and 64 doctests
pass in 125.614 seconds under the 180-second ceiling. Detailed receipts and seeded native
publication controls are recorded in
`2026-10-17_OBSERVED_RECEIVING_PRECISION_CONTINUES_THE_SAME_MOMENT.md` and
`receipts/observed-precision-20261017/verification.json`.

The original baseline timing and disk observations above remain historical. No fresh diagnostic
run, live activation or GPU acceptance is claimed by this integration gate.
