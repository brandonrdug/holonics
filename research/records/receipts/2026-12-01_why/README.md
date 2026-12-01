# Receipts: the child's why, needless terms and moves on places (December 1)

For the record
[`2026-12-01_THE_CHILDS_WHY_CLOSES_ON_SUFFICIENCY_…`](../../2026-12-01_THE_CHILDS_WHY_CLOSES_ON_SUFFICIENCY_A_NEEDLESS_TERM_IS_CUT_FROM_THE_ACTS_LOOP_AND_A_MOVE_THAT_SERVES_EVERY_SET_OF_SYMBOLS_ONLY_CHOOSES_THE_PLACE.md).

Everything here is synthetic, and no state of the machine is read.

- Device: the cloud container's host, one thread, numpy.
- Time: about 16 s wall.
- Run: `python3 checks.py > checks.out`.
- Seeds: 20261203 for E; 0 to 2 for F and its sources.
- Guesses: [`GUESSES.md`](GUESSES.md), fixed at 21:41:29Z before `checks.py` existed.

## Scores

| Guess | Result | What was read |
|---|---|---|
| E (a) | hit | The standing deviation against `σ/√(1 − ρ²)` was 1.0005 at the median, 0.979 to 1.018 over 200 places. |
| E (b) | hit | With the term kept, 199 of 200 places halted outside the spread of the meet. With it cut, none did. |
| E (c) | miss | The median rounds to the halt were 37.5 with the term kept and 29.5 with it cut, a ratio of 1.27 against the guessed 3. See below. |
| F, lags alone on reversed places | miss | 2.47 nats a place, against the guessed at least 2.5. See below. |
| F, lags and a rate on reversed places | hit | 0.162 nats a place. |
| F, copied places | hit | 0.090 over lags alone and 0.132 over lags and a rate. |
| F, fresh places | hit | 2.862 over lags and a rate against 2.877 over lags alone, so no more than 0.02 over. |
| G | not read here | The guess on the lead's arm, read on the card by the lead. |

## The misses and their causes

**E (c).** A needless term does not delay the halt that reads the place's own contraction from its last two changes. The term's
fluctuations make the changes look like a contraction, so the halt fires by chance. With the term kept, 199 of 200 places halted one
to three spreads from the meet. A loop that keeps a needless term never halts at a true place, and the count of rounds could not show
that.

**F, lags alone.** Of the 12,160 reversed places past their fourth, 1,894 (15.6%) had a source place that a reversal wrote. A reversal
of a reversal is a copy at a held lag, because two half-turns make a translation (`two_reversals_copy` in the Lean). The fovea over lags
alone read those places, which brought its cost under 2.5. The guess had not counted the stream's own compositions. `part_f_sources`
in `checks.py` reads the share.
