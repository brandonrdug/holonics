# The figures on the card: founding, parity and gates

The lead, December 3. The law is F2 of the formal thread (the geometry's guesses, `receipts/2026-12-03_geometry/GUESSES.md`),
ordered at 12:16 UTC as guess F2b of the unfolding guesses. Inside an act under the units, a figure is a maximal run of places off
the boundary chart's ground. The first and last places of the last six figures of each of the last four units, counted from the
unit's end, are 48 addresses. Each address is weighed by three grades (its unit, its figure, its edge), and the run begun at a
figure's edge is a kind of its own (`FoveaRows::figured`, `fig_addresses`, `fig_grades` in `crates/engine/src/field/fovea.rs`).
The card's twin is in `field_fovea_weights`, `field_switch_kinds_back` and `field_switch_own` in
`crates/engine-cuda/kernels/field.cu`. The paths below are under the worktree's `.local/run/` and are not tracked.

## The founding

`athena host complete-language found-figures UNITS … CODEC … STATE … OUT` on G1A's sixth end (`facets/g1/step_A_6/STATE.100`, the
base L1 trains from), 12:32 UTC:

    FOUND_FIGURES class=4 kinds=32 biases=26 grades_from=17

The twelve grades' rows and the figure run's row are at zero, with their biases, and every other entry stands where it stood with
its moments. The arm's state `F2A_0` is that founding with the lead's fitted weighing line in place of the fovea's weighing. That
line changes rows 17 to 28 and 31 and biases 11 to 22 and 25, and nothing else.

## The parity

`athena parity complete-language parity-store` on 3 of the line's sections (the marked store `g1/STORE`, the held passage, the
wave chart) from the figured state at zero. Build e5wj, which holds the tree of 0954eca75 with `Learner::with_fovea_figured`
(committed as dbd79abbc). Run 12:48 to 12:55 UTC under the card's lock and the host's lock:

    STORE_PARITY method=read_and_return_opening calls=3 unequal=0 card_ms=2814 host_ms=387147
    STORE_PARITY method=switch_rows calls=3 unequal=0 card_ms=0 host_ms=4157
    STORE_PARITY_DONE calls=6 unequal=0 unequal_sites=0 unequal_entries=0 first=- EQUAL

The host's side ran on 12 threads. The card's time is about 1/138 of the host's on the same three sections.

The first build's prepass refused the weighing at read time: "a fovea's weighing that is not a slope a kind and two biases".
`FoveaRows::read`'s check of the weighing's length admitted the slip's extra kinds and not the figures'. It now admits from none to
`FIG_KINDS`.

## Gate 1

Gate 1 on dbd79abbc, 12:57 to 13:01 UTC under the host's lock: `GATE1_EXIT 0`, all 43 sections ok. The engine's host tests ran
241 passed and 14 ignored. The width census reads 51 declared widths and literal shifts of 127 (engine), 243 (engine-cuda) and 42
(athena), so the table holds. The engine guide reads 120 words listed and 40 modules tabled.

## Gate 3

`bash tools/gate_engine.sh` against the line `LINE_W109R_SHARES` with build e5wj, with every new part off. It ran 13:18 to 13:30 UTC
under the card's lock and the host's lock, between F2's step 0 and its step 1:

    STORE_PARITY method=read_and_return_opening calls=3 unequal=0 card_ms=3078 host_ms=550895
    STORE_PARITY_DONE calls=3 unequal=0 unequal_sites=0 unequal_entries=0 first=- EQUAL
    GATE_REPRO sections=24 line_lines=24 equal=24 EQUAL
    GATE_READ_AT places=2000 against=reference
    GATE_READ cavity.tsv EQUAL
    GATE_WRITER forms.written EQUAL
    GATE_ENGINE EQUAL

The state's parts are the same for the parity and the line: carry, fade, fade_rate, friction, friction_gate, level, mark, opening,
pump and units.
