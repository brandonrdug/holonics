# The contact variation streams in the live tick, through one column owner

**Date.** October 11. **Issues.** #73, #63, #62. **Branch.** `claude/streaming-variation-20261011` from
`2a427d819`. **Join.** The streaming-variation join of the
[library endgame](2026-10-11_THE_LIBRARY_ENDGAME_ONE_CATEGORY_OF_HOLONS_ONE_MOTION_AND_NOTHING_FROZEN.md)
(G10, G14 and the cross-medium passage's join 3). **Grades** follow
[the epistemic grades](../../docs/canon/EPISTEMIC_GRADES.md); each claim below is marked.

## 0. Codex's finding, and what it asked for

[source-checked] At `2a427d819` the HNN's contact material variation advanced its columns from the
Word's record after the Word had run: `HeldContactVariation::advance_contact_columns` looped
`for t in 0..word.ticks()` and, for every coordinate, called `Word::contact_first_variation(t, …)`,
which read the recorded tick `word.passage[t]` (the contacts' states at the tick's start and the
transit midpoints). CLAUDE.md forbids a per-occurrence state chain and its adjoint tape, not only a
state kept past a call. The acoustic passage's `Stream` already advanced its columns with the primal
and read no record.

[definition] The obligation is one owner of the live columns, `J_(t+1) = T_t J_t + b_t(d)`, with
each medium keeping its own physical adapter law, the HNN's columns advancing inside the Word's tick
and the acoustic passage's `Stream` consuming the same owner, with no parallel learner and no
inverse restriction.

## 1. The owner

[definition; agent-inferred] `holon::variation` ([`TickColumns`](../../crates/holonics/src/holon/variation.rs),
[`ColumnLaw`](../../crates/holonics/src/holon/variation.rs)) holds the directions `d_k` and the
current column `J_k` of each, nothing else. It was placed in `holon` because the column is the first
variation of the Holon's executed tick and both consumers (`hnn`, `physics`) already depend on
`holon`; `receiver::reception` owns the joint step, not its variation.
- `ColumnLaw<T>::transport(tick, d, J)` is the executed tick's affine map on one column,
  `T_t J + b_t(d)`, in the column's own chart. A medium supplies it over the tick it just
  executed. The owner states no operator itself: the HNN's `T_t` is the full signed tick and `b_t` the
  contact's transit variation; the acoustic passage's is the executed midpoint solve
  `S J⁺ = R J + (h/2) G′_d (W + W⁺)` with `S`, never `R⁻¹` (`T = S⁻¹R` can be singular).
- `TickColumns::advance` and `advance_read` are all or none: the complete next population is staged and
  published only when every column and every reading of the tick succeeded, so a refused tick leaves
  the columns and the count as they were and a retry never transports a column twice. The tick count
  is checked before anything is transported and refused with a typed error on overflow (no clamp). The
  count is bookkeeping, never a receiver's clock.
- [open] The staged population is the current columns' successor, not a history: the old population
  is dropped at the publication.

## 2. The HNN consumer

[definition; agent-inferred] The Word's tick takes an optional live hook (`Word::tick_with`,
`Word::run_live`). After a full tick's balance is closed and recorded, the hook is handed an
`ExecutedTick`: the tick's index and its place on the refinement's clock (the pump reads it), the
Word's field and operands, and, as the execute site holds them locally, each contact's state at the
tick's start and the midpoint the transit executed. The type offers the hook no route to the Word's
passage record.
- `HeldContactVariation::run_live` runs the Word and its columns together. For each tick the
  observer sees the columns entering it, and then `TickColumns::advance` carries them through it with
  `ContactColumns`, the HNN's adapter law (the existing full signed tick,
  `prediction::physical_signed_tick`, then `propagation::transit_variation` at the tick's own state
  and midpoint with zero state variation). The per-tick exact-bit budget and the column-tick budget are
  the ones the recorded loop applied; the budget is admitted before the Word runs.
- The station response (`gain.rs`) reads the columns entering each compared tick inside the same
  pass (`run_with_station_response`), from the tick's own operands. `communicate_contact` calls it in
  place of `word.run` followed by the recorded advance. The unused `HeldContactVariation::advanced`
  is deleted, as are `advance_contact_columns` and `Word::contact_first_variation`.
- `MaterialTangent::step` shares the same tick law (`ExecutedTick::contact_variation`). It is called
  by its owners beside the Word, after each tick, and so reads the record of the tick just executed
  (`Word::last_executed`); it refuses any tick but the last. It is not inside the hook and is named
  here as the one reader of the record by a variation consumer.
- **Three public-seam defects of `MaterialTangent`, repaired** (Codex's review of `34e807d3d`):
  - *Word binding.* `held_opening` and `rebind` bind the tangent to the producing context of the Word it rides:
    its field and fixed operands by value (so the contact material `C, K, D` is the Word's), the producing material's
    commit, the current it was opened at and the opening it was entered on (all by value), and the weak identity of
    its source moment. `step`, `anchor` (and so `observe_station`), `crossed_at_held_momentum` and
    `step_through_port` refuse any other Word. A Word with **no declared producer** (a raw chart opener:
    `Word::open`, `open_charted` and `open_exact_received` leave `native_source` unset) has no such context and is
    refused at `held_opening` and `rebind`; two raw Words of one field and material on different source moments have
    equal operands, and "no producer" is never taken as equal to "no producer"
    (`a_raw_word_with_no_declared_producer_is_refused_never_identified_with_another`). A re-run of the same unrun
    Word (the coupled prospective passage's) copies the opening, the operands, the producer and the opening it was
    entered on, so it binds; the world-flow tests that run it (the cycle, prospect, teaching and continuing-encounter
    tests of `material_tangent_world`) are the evidence. A Word of the same shape with changed material
    (`a_tangent_refuses_a_same_shape_word_of_changed_material_or_source`), the same contact material at another
    commit, the same carry under another absorption (equal operands and tick, another opening), or a current one whole
    winding away (equal operands and phase) is another one
    (`a_tangent_refuses_equal_operands_of_another_commit_opening_or_current`). Every Word of that test is opened on
    one shared source moment, and a twin of equal context on it carries the tangent, so each refusal isolates its
    varied context (Codex's coverage qualification: the first version opened a new source moment per Word, so its
    commit and opening refusals were also source refusals). The caller's `commit` must be the commit of the Word's
    own producing material.
  - *Supported laws.* `held_opening` and `rebind` consume the held variation's support guard
    (`variation::admit`): a lattice, charted, split or saturating law owes its own differential and is
    refused, as it is for the held columns. The tick law is a homogeneous linear transport only there.
  - *Atomic port step.* `step_through_port` checks the exchange's full shapes before anything advances, then stages
    the tick, the reflected storage and the World's successor and publishes them together or not at all. With `n`
    the World's extent and `r` the port ring's width, `F` must be `n × n`, `G` `n × r`, `P` `r × n` and `Q` `r × r`,
    rows and columns each; a sum of vectors truncates by zip, so a matrix that fits its input but has the wrong
    number of output rows (Codex's case: `F` is `1 × 2` where the World has extent `2`) would silently shorten the
    World's tangent. A tangent with no port, or a misshapen exchange, is refused (the shape refusal is typed and
    names the matrix) and leaves the tangent, the World's tangent and the tick count as they were
    (`a_port_step_publishes_the_tick_and_the_exchange_together_or_not_at_all`).

## 3. The acoustic consumer

[definition; agent-inferred] `physics::fluid::medium::passage::Stream` holds its columns in the same
`TickColumns` (`Stream::columns`, directions in the stiffness weights) and advances them through
`PassageColumns`, the passage's adapter law: `transport` is `ReturnChart::forward` on the column with no
arrival and `ReturnChart::directed` as the extra right side, `S J⁺ = R J + (h/2) G′_d (W + W⁺)`, with `S`
and never `R⁻¹`. The face of each column is read beside its advance (`advance_read`), so the
stream's arithmetic is the one it had; the passage tests print the readings of the pin `2a427d819`
(`join3_tests.log`) line for line, apart from times and the new tests' lines. Against `passage_final.log`
(the earlier pin of the cross-medium join) the only reading that differs is the continuation text's
length, 19917 bytes against 19644: the join-2 founding lines, which `join3_tests.log` already prints.

[definition] The rest of the acoustic stage is recorded where its law lives, in the
[cross-medium record](2026-10-11_THE_CROSS_MEDIUM_PASSAGE_A_FLUID_TORUS_DRIVES_A_GLOBE_THAT_LEARNS_THROUGH_THEIR_JOINT_RETURN.md):
the comparison binds its source's weak identity (not its waveform), the source is admitted by identity and
placement before any probe, `finite_return` checks both perceptions' full `g`, and `receive` is one
streaming pass: its current-state workspace is constant, and the receipt outputs (the executed ticks'
balances and the modes' series) grow with the span and are kept apart from the learning operands.

## 4. Live equals recorded

[source-checked; measured] The consumer equation is that the columns advanced in the live tick equal the
columns advanced from the recorded ticks, exactly, at every tick and at the end.
- **Before the recorded loop was deleted** (commit `def966c7e`), `run_live` carried the recorded loop and
  refused unless the two agreed at every entering tick and at the end. It held on all ten Word runs the
  existing fixtures make: the gain fixture's two Words (12 parameters, 3 ticks; nonzero entries at the
  end 432 and 432, summed over the entering columns 432 and 1224) and eight Words of the physical
  communication tests (seven with 12 parameters, one with 108; nonzero at the end 144, 144, 192, 144, 144,
  192, 192 and 4320, entering 216, 414, 486, 216, 414, 552, 552 and 6696). Receipt `live_equals_recorded_before_deletion_def966c7e.log` in
  [the receipts](receipts/2026-10-11-streaming-variation/RECEIPT.md).
- **After**, the recorded loop is gone from the runtime. The control survives as a test: the gain
  test `the_live_columns_equal_the_columns_advanced_from_the_recorded_ticks` advances the same opening
  through the Word's recorded ticks by the same law (`Word::executed_at`, `cfg(test)`) and requires
  the entering columns at every tick, the end, and the hook's states and midpoints to equal the
  record's, with the readings `(432, 432)` and `(432, 1224)` asserted.
- [counterexample, scope] The equation is for the exact, unsplit Words `HeldContactVariation` admits
  (`admit`): a lattice Word, a charted contact or a saturating resonator is refused, as before.

## 5. What stays recorded, and why

[source-checked] The Word still records its passage (`Word::passage`, `Word::fields`) and the HNN is
not tape-free.
- The Word's own **reverse sweep of the comparison return** (`pull_back`, `pull_back_full`,
  `pull_back_continuing`, and `reference::compose_contact` over them) reads `word.passage[t]` in reverse.
  Its owner is `hnn::port`. That sweep is not this join, and the variation did not need it: the
  columns stream without it. It remains the span-local tape, whose replacement by a forward
  mode is the next step of the same law (the acoustic passage did it for its own return in join 3).
- `MaterialTangent::step` reads the last tick's record (§2).
- The reception carry crosses between Words as the field's present motion, not a record.

## 6. Lean obligations for #62

- The shared column law `J_(t+1) = T_t J_t + b_t(d)` as one statement over a clocked Holon law: the
  columns are the first jet of the executed passage along the directions, and `S J⁺ = R J + f` is the
  same statement for a midpoint tick; the tape-free reverse telescope is
  `HNN/Propagation.word_variation_exact`, and `φ`, `g` as contractions of `Σ_t z_t z_tᵀ`,
  `z = (n, J)` are `Holon/QuadraticMoment.contract_quadraticMoment_eq_enumerateQuadraticReceiver`.
- The live-equals-recorded equation: columns advanced in the tick equal columns advanced from the
  recorded ticks (a statement about one tick map applied to the same state, equal by construction in
  exact arithmetic; the work is to state the hook's data as the tick's own).

## 7. Recorded failures checked

- Lesson 1/5 (an authored routine standing in for learning): the owner states no operator, only the
  recursion; both adapters are the media's own executed tick maps.
- Lesson 3 (a located cause carried unrepaired into a new consumer): the Word's recorded passage and
  its reverse sweep are named as the surviving tape, not hidden.
- Lesson 9 (a refusal answered with a larger limit): no limit was raised; the budgets are the
  declared ones, admitted before the run.
- Lesson 11 (a design thought in the programming language): the columns are stated as the first
  jet of the executed tick along parameters, not as arrays and offsets.
- Lesson 19 (a sum replaced its series): the equality readings are kept as counts per Word, not one
  number.

## 8. What remains open, by its measurement

- The Word's reverse sweep of the comparison return still reads `word.passage[t]` in reverse (§5): the HNN is not
  tape-free, and the span-local tape's owner is `hnn::port`.
- The live columns exist for the exact, unsplit Words `HeldContactVariation::admit` admits. A lattice, charted or
  saturating Word owes its own differential and is refused, so the columns do not yet follow a Word on its lattices.
- Nine long `material_tangent_world` tests (the 40-encounter passages and the per-encounter, prospect, schedule and
  world loops, 165 to 377 s each in the validation queue's earlier units) were not run here; the receipt names them.
  Of that binary's 35 tests, 26 ran at the final source pin, and the one run that tried the whole binary under the
  300 s deadline is graded incomplete.
