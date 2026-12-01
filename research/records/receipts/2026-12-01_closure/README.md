# Receipts: closure, frustration and grokking (December 1)

For the record
[`2026-12-01_A_PROPAGATION_CLOSES_WHERE_ITS_LOOPS_CLOSE_…`](../../2026-12-01_A_PROPAGATION_CLOSES_WHERE_ITS_LOOPS_CLOSE_CONFUSION_IS_A_HEAT_TWO_RECEIVERS_KEEP_FRICTION_CHARGED_BY_THE_TURN_ENDS_IT_IN_A_CHOICE_AND_GROKKING_IS_THE_DEPOSIT_THAT_CLOSES_THE_SQUARES.md).

Everything here is synthetic, and no state of the machine is read.

- Device: the cloud container's host, one thread, numpy.
- Time: about 8.5 s wall for the whole file.
- Run: `python3 checks.py > checks.out`.
- Seeds: 20261201 for A to C, 20261202 for A′ and B′, 7 for the table.
- Guesses: [`GUESSES.md`](GUESSES.md). The first five were fixed at 20:58:52Z, before `checks.py` existed. The re-derived arms
  were fixed at 21:01:13Z, after the first read and before those arms were written.

## Scores

| Guess | Result | What was read |
|---|---|---|
| A, undamped | hit | The halt fired at 0 of 200 places, and the amplitude ratio after 10,000 rounds was 1.0000. |
| A, damped | miss | The halt fired at all 200 places within 258 rounds, but none stood within 0.01 nats of the fixed point and 44.5% stood more than 1 nat from it (largest 16.3). See below. |
| B | miss | The largest distance from the meet at the halt was 0.086 nats, and none were within 0.001. The heat was up to 4.2% off the formula, and 1,000 more rounds moved it up to 4.1%. Contractions were 0.60 to 0.90. See below. |
| C | hit | The heat fell by 0.8100 a pass, the same at every place to rounding, and fell under a hundredth of its start in 22 passes. |
| D, friction | miss | The shown loss never fell under a thousandth of its start (its least was 0.173 against 26.46), so the phase never opened. Read anyway: the unshown error was 0.387 and the square defect `2·10⁻³²`. See below. |
| D, no friction | hit | The unshown error at the end was 1.0006 times its value at step 300, where the shown loss first fell under a thousandth. |
| A′ | hit | The halt fired at all 200 places within 2 rounds. The largest distance from the fixed point was `1.8·10⁻¹⁵`. |
| B′ | hit | All 200 places stood within the spread of the meet, the largest at 0.0099. The heat was within 0.17% of the formula. The places took 30 rounds at the median and 67 at most. |
| D′ | hit | The phase opened at step 300. After it, the unshown error fell 633 times while the shown loss stayed within 0.68 decades. The logs of the square defect and the unshown error correlated at 0.9986. |
| G | not read here | The guess on the lead's arm, read on the card by the lead. |

## The misses and their causes

**A, damped.** The heat was charged by the size of each move, and the halt read the damped step. A place far from its fixed point
charged a large heat, so its step shrank under the spread and the halt fired wherever it stood. The damping has to be charged by the
turn, which is the reversal between consecutive moves and is what circulates. The halt has to read the round's own move. A′
carries both changes.

**B.** A halt on the round's change alone stops short by `1/(1 − ρ)`, which is `remaining_after_change` in the Lean. B′ scales
the change by the place's own contraction, read from its last two changes.

**D, friction.** A leak of 0.003 a step also pulls the additive part toward zero. That sets a floor on the shown loss above the
thousandth that the guess used to open its phase. The arm still closed its squares. The leak was sized against a rate it outweighed
by more than ten times, which is a miss of the parameter and not of the law. D′ sized the leak a tenth as loud.
