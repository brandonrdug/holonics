# Guesses fixed before the checks ran

Fixed 2026-12-01T20:58:52Z by `date -u`, before `checks.py` existed. Each is scored in `README.md` as a hit or a miss in one line.
The law was sent to the lead at 20:57Z with the guess on its arm (G below), which this receipt does not read.

- **A (a place that hears itself).** One place over 8 symbols, two receivers (habit and evidence, log faces drawn
  with a disagreement of 1 to 4 bits on the written symbol) and a round that adds the place's own news (its surprise,
  `−log p`) back with weight one, as the November 13 record found the field doing. Undamped, over 200 drawn places:
  the round's halt ("the face's change in a round under its spread", spread 0.01 nats) fires within 10,000 rounds at
  no more than 5 places, and the oscillation's amplitude after 10,000 rounds is at least half its first. Damped by a
  heat store its own change charges (the step taken is `1/(1 + heat)` of the round's move), the halt fires within
  500 rounds at every place, at the round's fixed point to 0.01 nats.
- **B (the meet and its heat).** At the halt of a round that does not hear itself, the place stands at the
  precision-weighted meet to 0.001 nats, and the heat read there equals `w_F w_V/(w_F + w_V)·ΔL²` to 1%; no number of
  further rounds moves the heat by more than 1%.
- **C (closing for good is a deposit).** Moving each store toward the meet by its share of the heat's covector, a
  fraction 0.1 a pass: the heat falls by `(1 − 0.1)^2` a pass to 1%, so under a hundredth of its start in 22 passes.
- **D (grokking is squares closing).** A table of 23 by 23 cells whose law is additive, 35% of the cells shown, a
  learner with an additive part and a full bilinear part started loud (entries of spread 1), full-batch descent at
  rate 0.05 for 30,000 steps. With friction (a leak of 0.003 a step on every store): after the shown cells' loss
  first falls under a thousandth of its start, the unshown cells' error falls by at least 10 times while the shown
  cells' loss stays within one decade; and the square defect read on her own outputs over every cell (the
  double-centred table's mean square, which needs no answer) tracks the unshown error with a correlation of logs of
  at least 0.95 over that phase. Without friction: the unshown error at the end stands above 30% of its value where
  the shown loss first fell under a thousandth.
- **G (the lead's arm; read by the lead, not here).** The dwell in the writer alone leaves the free copies' stop at
  item 8; with its heat deposited to the habit in training the stop moves past item 13.

## Re-derived after the first read (fixed 2026-12-01T21:01:13Z by `date -u`, before the second arms were written)

The first read missed A's damped clause, all of B and D's friction clause; README.md gives each miss's cause. The
arms below carry the re-derived term and are scored apart.

- **A′ (the heat is charged by the turn).** The same places and rounds, the heat charged by the reversal of
  consecutive moves (`max(0, −cos)` of the angle between this round's move and the last, leaking a tenth a round)
  and the halt reading the round's own move, never the damped step: every place halts within 500 rounds within the
  spread (0.01 nats) of its round's fixed point.
- **B′ (the halt reads the place's own contraction).** The same places; the halt fires when the round's change times
  `ρ̂/(1 − ρ̂)` falls under the spread, `ρ̂` the ratio of the last two changes: every place halts within the spread
  of the meet, and the heat read there is within 1% of `w_F w_V/(w_F + w_V)·ΔL²`.
- **D′ (a leak sized to the descent).** The same table and learner with a leak of 0.0003 a step: the shown loss falls
  under a thousandth of its start; after it does, the unshown error falls by at least 10 times while the shown loss
  stays within one decade, and the logs of the square defect and the unshown error correlate at least 0.95.
