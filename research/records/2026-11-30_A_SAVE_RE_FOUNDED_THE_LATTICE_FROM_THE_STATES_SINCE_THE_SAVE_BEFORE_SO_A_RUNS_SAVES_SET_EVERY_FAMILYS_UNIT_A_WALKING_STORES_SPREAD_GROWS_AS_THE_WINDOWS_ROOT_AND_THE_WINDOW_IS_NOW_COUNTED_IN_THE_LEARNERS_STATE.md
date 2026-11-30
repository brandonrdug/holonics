# A save re-founded the lattice from the states since the save before, so a run's saves set every family's unit; a walking store's spread grows as the window's root; and the window is now counted in the learner's state

November 30, 2026. The run-time thread, on the lead's read of 03:23 UTC: two runs of one state over the same sections, one saved
every 100 sections and one every 200, ended at unlike states, and the lead asked which state a save touches. Derived from the code
and read from the lead's logs before anything was run; the lead's check of 8 sections then held the guess, and its card runs
of 04:07 to 04:40 UTC the window's three (§4). Receipts:
[the guesses and the tables](receipts/2026-11-30_lattice_window/README.md).

## 1. What a save touched

`train-store` writes a state at every `SAVE` sections. Under a lattice it also called `save_whole(&mut learner, …)` there, and that
re-founded the lattice (`Learner::refound_lattice`, the second precision pass of November 22): each family's spread read as the root
mean square of the end's whole words less their mean over the states since the save before, and every family whose spread had moved
a place settled on the new unit. Nothing else at a save takes the learner mutably. The mean of states opens a new sum, which is a
reading; the moments, the remainders and the pass's draws are as they were.

The logs hold it. The two runs print equal section lines for sections 0 to 99 and first differ at section 100, the first after the
run saved every 100 re-founded 39 families.

So each run was a function of its state and its `SAVE`, and the saves' cadence was an argument of the law. The guide's criterion
(no run switches for core behaviour) names saves as plumbing: a thing that changes the bits a state trains to is law, and law is
carried in the learner's state.

## 2. The unit the cadence set

A lattice's unit is one place under its family's spread. For a store that takes a step `x_j` a section, standing at
`w_k = Σ_(j<k) x_j` after `k`, a window's end less the window's mean is the steps weighed by their age in the window,

`w_N − (1/N) Σ_(k=1..N) w_k = (1/N) Σ_(j<N) j · x_j`,

and for steps of one variance that do not lean on each other its variance is `(N − 1)(2N − 1)/(6N)` steps' variances
([`LatticeWindow`](../../lean/HolonicsResearch/HNN/LatticeWindow.lean): `end_sub_mean`, `sum_sq_weights`). A window twice as long
reads more than twice the variance (`two_mul_factor_lt`), and a longer one always more (`factor_strictMono`): a root of two a
doubling, half a place.

The lead's logs, mean places below the point over the 60 families every save reads on a lattice:

| the saves' window | saves read | mean places | from 100, read | from 100, the walk's |
|---|---|---|---|---|
| 100 sections | 4 | 11.19 | | |
| 200 | 2 | 10.71 | 0.48 | 0.51 |
| 1,000 (a lap of the line) | 3 | 9.59 | 1.60 | 1.67 |

The families walk as a root through a third of a lap. Read this way the spread is the window's travel and holds no standing part
within 1,000 sections, so no window's reading is the store's own unit, and the count of sections between two saves had been every
family's unit since November 22: the line's laps at 9 to 10 places, the arms from its states at 11.

Inside the first moment's memory the spread grows as the window itself. The deposit's step follows the first moment, a mean of
rate `2^(−3)`, so a section's step and the step `k` sections on are alike as `(7/8)^k`, and the variance is
`Σ_(i,j<N) (i/N)(j/N)(7/8)^|i−j|` (computed; the Lean holds the steps that do not lean). The lead's check of §4 read one state at
windows of 4 and 8 sections: 14.64 and 13.49 places over its 67 families, 1.15 places a doubling where the leaning steps give 1.12
and steps that do not lean 0.66. From 4 sections to 100 the logs read 3.5 places (two runs, 67 and 60 families) against 3.87 and
2.61. Past the memory the two laws part by under a tenth of a place (0.55 and 1.75 against 0.51 and 1.67).

Consequences for readings already made. Two arms that shared a cadence differ by their one change, and their comparison stands
(the tension-a-world arm and its control both saved every 100). An arm against the line's own lap did not: every arm saved every
100 or 200 sections read its material about two places finer than the line that it was an arm of.

## 3. The change

The window is the lattice's own and is counted in the state.

- `LatticeWindow { every, mean }` (the engine's learner): the count of sections a spread is read over and the whole words' sum
  over the states met since the lattice was last re-founded. One trailing line of the learner's text after the lattice's two,
  `lattice_window EVERY STATES` and then one sum an entry where a state has joined.
- `Learner::lattice_tick`, once after each section's deposit: the whole words join the sum, and where the window holds its
  `EVERY` states the lattice is re-founded from their mean and the window opens again.
- `train-store` takes the tick each section; where a window is set, a save writes `STATE.k`, `MEAN.k` and `WHOLE.k` and re-founds
  nothing. A state with no window trains as it did, re-founded at its saves, so every state of the line and the gate's
  reproduction of the line's lap stand as they are.
- `athena host complete-language set-lattice-window STATE STATE_SHA EVERY OUT` sets it (`off` takes it off). With `EVERY` 1,000
  on a state the line saved at a lap's save, the line's laps keep their bits, and a 400-section arm from it never re-founds: the
  arm is the line's own next 400 sections with its one change.
- A growth opens the window again over the grown material (`Lattice::grown`), and the founding that folds the lattice back and
  founds it again keeps the window's count.

A law carried in the state runs to the same state wherever the run is cut (`cut_run`).

Host tests (`the_lattices_window_is_the_learners_and_a_save_is_a_write`): a window of `K` sections from a state open at zero gives
the read parts, spreads and rests that saves every `K` sections gave, and re-founds the families they did; a run cut at every
section and taken up from its text ends at the text of the run never cut, with a state saved inside a window carrying its count
and its sums; the planted law, the saves' own cadence under the law before, moves the lattice; a growth opens the window again;
and a window with no lattice, of no section, or whose line does not fit its material is refused, as is a window's line that stands
anywhere but after its lattice.

## 4. The guesses

`GUESS_L1`, fixed 03:28 UTC before the lead's run of 8 sections saved every 4 against saved at the end: equal lines through
section 3, a first difference at section 4, and one family or more re-founded at the save (0.9). Held (the lead's run of 03:48
UTC): the lines are equal for sections 0 to 3 and first differ at section 4, the run saved every 4 re-founded 67 families at its
first save, and the two end states differ.

`GUESS_L2`, fixed 03:36 UTC before any run of the card with the window: (a) with the window at 1,000, saved every 4 and saved at
the end give equal lines and equal states (0.9); (b) the window at 4 saved at the end gives the lines of no window saved every 4
(0.85); (c) the gate's reproduction of the line's lap reads EQUAL on this build (0.95).

Scored 04:48 UTC from the lead's card runs, all three held: with the window at 1,000 the two runs' lines are equal and their end
states are one file; the window at 4 saved at the end gives the lines and the re-foundings (67 families, then 10) of no window saved
every 4, and its end state less its window's line is the other's byte for byte; the gate's parity, its 24 reproduced sections and its
read are EQUAL on the line's own state.

## 5. Not checked

- What a line's level is worth at each window. The unit moved two places between the arms and the line and no arm held the
  window as its one change.
- The window's own law. `EVERY` is a count of sections the state holds and a command sets, as the deposit's rate is; a window read
  from the store's own relaxation is the precision pass's (#1088). The logs say that a relaxation shorter than 1,000 sections does
  not exist in these families.
- The leaning steps' factor in Lean. It is computed (§2) and read at two short windows of one state; the proved factor is the
  free walk's.

## 6. Owners

`holonics_engine::learner::{LatticeWindow, Lattice::grown, Learner::lattice_tick, Learner::with_lattice_window}`;
`athena::store::{train_store, save_whole, set_lattice_window}`; `lean/HolonicsResearch/HNN/LatticeWindow.lean`; atlas
`deposition.window-mean-spread-root`.
