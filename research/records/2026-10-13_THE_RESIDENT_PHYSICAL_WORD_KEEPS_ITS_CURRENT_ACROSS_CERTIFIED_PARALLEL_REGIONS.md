# The resident physical Word keeps its current across certified parallel regions

**Date:** October 13. **Status:** source-inspected architecture recovery and proposed physical
consuming contract; independent lattice-Word region component native/Gate checked and independently accepted, physical
section implementation and acceptance open. Committed source inspected at
`14e582b2770cba924b8d362665cc49eda8d1b670`. The producer's active pressure/World work is excluded.

Brandon's correction is that parallelization and the existing GPU construction govern the next
step. The accepted conditional-column timings measure one partial path. They neither decide the
CUDA architecture nor establish the absence of a useful GPU crossover.

## Existing owners and the omitted join

`holonics_cuda::hnn::execute::ResidentWord` already retains its plan, operands, publication and
current buffers on one `Card`. `hnn_word_forward` executes the ordered ticks in one launch;
`hnn_word_reverse` returns through the same producing operands. `ResidentWord::end_words` copies
the next reception's carry on the device. `ChartStore` retains keyed charts and private refinement
workspace; `CardBuffer` binds allocations to their context. `card::{read_layout,certificate_layout}`
already realizes cooperative exact reductions. `cuda::{Stream,Event,PinnedHost,Graph,GraphExec}`
already supplies device ordering, transfer staging and captured execution.

This is not yet the actual recorded physical continuation's resident realization. The current
`HeldContactVariation::run_live_with_column_realization_work` executes a host `Word` and exports one
`ExecutedTick` at a time. `ContactColumns::transport_realized_panel` forms fresh forcing from that
tick's actual contact transit. The CUDA adapter advances J/E, reads the entire image and imports it
on every tick. Its input interface explains this partial implementation, not a mathematical need
for that round trip.

The existing whole-Word kernel uses `card::word_layout`, one block for the complete Word, with
threads striding stage rows. The conditional kernel instead has one thread per parameter/state
output and a serial sparse inner product. Neither arrangement establishes achieved occupancy;
register, shared/local storage, active work extent and actual overlap need their own measurements.

## Recovery before another implementation

The September 28 retirement documented in `hnn/word.rs` replaced separate tick/adjoint launches
and captured graphs with whole-Word forward/reverse execution. The earlier implementation is at
`2d34b819:crates/holonics-cuda/src/hnn/word.rs` (`ResidentCarry::run_window`, `capture_word`,
`capture_window`): ordered region evolution, alternating current buffers, one wait per Word.

At `13f8c734`, `section_partition.rs` composes complete coordinate coverage with interchange
footprints and reports missing or overlapping regions. `resident_section/surface_tiled.rs` and
`kernels/exact_resident_section.cu` realize cooperative/split-inner-axis contractions: partial
integer sums remain exact, with one final outward rounding after the complete signed sum. Their
admission and refusal differences are explicit. These are laws and geometry to port deliberately;
their retired applications, carriers, archives and process budgets are not current authority.

The [single-card lesson](2026-08-26_L5_RESIDENT_REUSE_RECEIPT_THE_AFFINE_FIELD_AND_COUPLED_CURRENT_REQUIRE_ONE_CARD_LEASE_NOT_THREE_HOST_SEQUENCED_CONTEXTS.md)
already identifies host sequencing among otherwise resident leaves as an incomplete composition.
The [hardware audit](2026-08-19_THE_WARP_SCHEDULER_DOES_NOT_SCHEDULE_THE_HOLON_THE_REDUCTION_IS_A_TYPED_JUNCTION_AND_THE_CARD_OWES_ITS_PRESSURE_FIELD.md),
the [partition lesson](2026-08-25_THE_EXISTING_CAUSAL_PARTITION_WAS_BYPASSED_AND_P2_RESTED_EVERY_HISTORY_AT_EVERY_LAYER.md)
and the [systolic record](2026-09-29_SYSTOLIC_FLOW_THE_WORD_IS_A_SYSTOLIC_PULSE_AND_A_TABLE_IS_A_NAVIGATORS_RESIDENT_FACE.md)
govern this recovery. Repeating a serial host foreman, asserting independence from a collection,
or claiming graph permission as measured overlap would repeat their failures.

## Proposed native section contract

[agent-inferred] The next realization consumes one actually admitted physical section. Its present
primal storage, arrivals, contact/resonator state, source/recording continuation, phases, clock,
resolved operands, finite J/E and own meshes remain co-resident. Fresh `b_t` is formed from the
same device primal transit. The consuming squares are

`decode(x_device(t)) = x_native(t)` and `decode(J_device(t)) = Jhat_native(t)`,

with the same outward radius law, positive raw units, independent center/radius meshes and declared
split-identity conditional differential. Existing dyadic Word support does not imply arbitrary
rational physical support: a missing source, chart or carrier relation must be named and refused,
not silently requantized or sent through an implicit host oracle.

The producer confirms these semantic boundaries: supplied-pressure admission; actual co-clock
native/World port exchange; compared station faces; final source/primal/recording/World
acknowledgement; and actual material publication. A selected observer whose answer changes later
controls creates a section boundary. An arbitrary tick does not.

Stage and tick predecessors remain ordered on-device. Numerical carrier/envelope status gates
later device work and the final commit. One acknowledged predecessor and one private candidate
may coexist; there is no retained chain of past states. A middle-stage failure publishes no
partial successor. Runtime uncertainty or a late native refusal leaves the provisional realization
unavailable until an explicit restore establishes its state. Final native receipt and publication
authority remain with the existing owner.

## Parallel regions and first acceptance

Ring, element and contact stages read their declared immutable predecessor regions and write
disjoint staged successors; junction reconvergence uses its actual exact reduction law. Parameter
columns share the admitted operator/primal operands and write their own J/E. Cooperative inner
products round only after the full sum. Independent complete fields/work items may share one
context and occupy different blocks or event-joined streams only when their complete mutable,
lineage, obstruction and resource effects commute. Shared material deposition requires its actual
reduction or order; independent membership does not supply one.

First acceptance is a supported actual recorded-pressure span and free continuation across
multiple ticks: full primal/J/E, source/carry/recording/station/current-carried-total/publication
equality, heterogeneous raw units and independent meshes, changing pump phase, immutable recorded
zero directions, source-ingress change, middle-stage numerical refusal, late native refusal and
runtime unavailability. The receipt must show one context and no complete per-tick J/E bus return;
fresh forcing comes from the resident primal. Whole-Word or useful-output grades remain open.

The CUDA owner takes device realization, Card/execute and kernel work. The producer retains actual
native recording/continuation/World and publication authority. The exact native section seam and
source custody are being coordinated with that producer and the independent architecture auditor
before dependent implementation. The earlier direct-count proposal is only an opening/final
interchange within this architecture; it is not its substitute.

## First independent device implementation

`execute::{PreparedWord,PreparedWords,EnqueuedWords}` now separates immutable admission/staging,
device enqueue and host acknowledgement. The existing `ResidentWord::forward` consumes this same
path with one member. A prepared member owns its mutable plan/operand/current/status buffers and
borrows the immutable source and chart owner until acknowledgement. Publication, source and chart
buffers must belong to the same Card. Consuming the enqueued owner prevents retrying an uncertain
launch as its predecessor; no partial vector of host results escapes a failed acknowledgement.

`hnn_word_forward` reads seven declared pointer ports for `blockIdx.x`: one complete independent
Word per block. Its existing arithmetic, tick/stage barriers and per-Word refusal lineage are
unchanged. The common block extent is derived from the widest member and the entry/device census;
the complete member count must fit the grid. `Realization::IndependentWords` reports this geometry.
The region table's transfer bytes are charged. This implements independent complete work, not
multi-block evolution within one coupled field or measured concurrent issue.

The prepared control `gpu_distinct_complete_word_regions_equal_their_own_serial_words` uses two
different admitted source passages. It compares every forward-record field to each member's own
singleton execution and its receiving anchors/end change to the native charted Word. It uses the
existing lattice port's supported `h=G=1` domain, explicitly separate from the recorded physical
fixture. The frozen component executes this control and the existing heterogeneous native panel
publication/free-continuation control successfully. Workspace/all-targets checks, guard lints and
all 77 doctests also pass. Middle-region failure controls and physical section acceptance remain
open; no achieved overlap or performance benefit is claimed.

The independent auditor locates the actual physical consumer immediately after source-bound Word
open/continue and `HeldContactVariation::opened`, before recorded tick-only or station-response
execution in `physical/contact.rs`. Its section interface does not yet exist. Station response
reads incoming `J_t/E_t/O_t` before J advances; an end panel cannot replace those readings. The
current participating World consumer refuses active held J, so that scope cannot be inferred from
receiving-only World work.

The old lattice `WordPlan` requires power-of-two hop and, for live contacts, `h=G=1`. The current
recorded fixture instead has `G=2`, source scale `2/3`, pressure denominator `7`, an independent
recording lattice and exact recording solve. Those inputs must retain their native codecs and
remainders. Current conditional arithmetic has a 256-bit magnitude carrier; this component changes
no carrier. The source and numerical support gap is concrete and does not justify changing the
fixture or claiming the new region entry already implements recorded physical evolution.

The producer owns the callable core `word/realization.rs` and its actual recorded contact
dispatch/import. The CUDA owner owns Card/execute/kernel lowering and its consumer. Native
`Kept<T>::Folded { count, fold }` already supplies bounded-memory section count/aggregate import;
recording completion and the whole-slice reader require an explicitly scoped aggregate receipt,
not a fabricated per-hop host vector. The native source/canonical/current/recording minter/importer
retains full witness authority. Device pointer tables express allocation incidence only.

`resident-regions-validation-v1` binds 412 unchanged inputs to committed `14e582b` plus five CUDA
inputs. Wall time is `99507159499 ns` against frozen projection `192162796938 ns` and fixed
`192163 ms` guard; measured/projected is exactly `99507159499/192162796938`. Four build/Rayon
threads, an 8 GiB no-swap reservation and the sole native lease were declared. Mixed
compiler/native/Gate cgroup peak is `3332288512 bytes`, with every memory event zero; execution-only
RSS and whole-card/context VRAM were not measured. The forward numerical body matches the base
byte for byte, with SHA-256 `af278a6e2e2af4c0071018cf1dcbe50933add0832fb50cfc926f02ca6cbc7085`.
The [indexed receipts](receipts/2026-10-13-independent-resident-word-regions/README.md) preserve full
source, run and body associations. The frozen component independently passed source-only review and is eligible for separate canonical sealing.

The subsequent `resident-regions-ack-v2` changes only the cfg-test harness. It adds a fault at the
second member's actual device-status boundary after genuine complete execution; the injected
refusal prevents every cohort host result. Both cohort controls and the existing actual native
panel control execute successfully, then workspace/all-targets/lints and all 77 docs pass.
This verifies acknowledgement atomicity, not an arithmetic or middle-stage physical failure.
Production numerical source/body is unchanged. Frozen 412 inputs remain unchanged, wall
`98846971190 ns` over projection `102632998890 ns`, fixed `102633 ms` guard, four threads and
8 GiB no-swap reservation, mixed cgroup peak `3268788224 bytes`, every memory event zero.
Measured/projected is exactly `98846971190/102632998890`. Its
[final receipt packet](receipts/2026-10-13-independent-resident-word-regions-ack/README.md) is
separate from the frozen first read. Physical section acceptance remains open; the independent lattice-Word component is the scope of this seal. The final independent lattice-Word component was independently accepted after all indexed source, numerical-body, runtime and acknowledgement associations were checked; the [original acceptance](receipts/2026-10-13-independent-resident-word-regions-review/ACCEPTANCE.json) retains the exact narrower scope. The newer physical-section lowering is excluded from this component acceptance.

## Canonical source boundary

This seal stages only the five frozen ACK-v2 CUDA overrides. The two 412-entry
source manifests retain their declared `14e582b` validation base and all original
commands/receipts. Canonical already includes the separately accepted receiving-only
recorded-World source at `764b62a`; that newer host join was not a subject of these
ACK controls. No combined native/Gate or whole live-tree acceptance is inferred.
Later physical-section, recorded rational, coupled World/J and source drafts remain
outside this component. Synchronous acknowledgement and a two-block layout are
measured here; performance, achieved overlap and occupancy are not.
