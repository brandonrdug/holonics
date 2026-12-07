# law/: the build of the one step

[The law](../docs/THE_LAW.md) is six lines. This directory is where it is built, in C, once. It shares no code with `crates/`.

| File | What it is |
|---|---|
| [`derive.py`](derive.py) | the reference arithmetic: the six lines written the slow, obvious way, and the experiments |
| [`OUTCOMES.txt`](OUTCOMES.txt) | its output: the outcomes derived before anything was built |
| [`law.h`](law.h), [`law.c`](law.c) | the state and the one step, in C |
| [`experiments.c`](experiments.c) | the experiments, set up as `derive.py` sets them up; `law time` times experiment 3 |
| [`check.sh`](check.sh) | holds the reference and the C to `OUTCOMES.txt` (gate step `law-outcomes`) |

## The order of the work

Nothing below starts a training run. Each step ends with its printed lines shown whole.

1. **The step in C on the processor** (built December 7). Whole numbers only. It prints the lines of `OUTCOMES.txt` exactly; a
   difference is a fault in the C or in the law, and which one is said before either is changed. `derive.py` scans every
   contact at each meeting, which is why it is the reference and not the machine: the C keeps what waits on a place at that
   place (one count waiting, one count lying on a rest), so that a step touches the places it lands on and comes to, and one
   contact. Since step 9 a waiting count is kept by the road it came by, in lists linked through two pools and searched in
   order.
2. **Experiment 3 measured.** The time for one step with a thousand, ten thousand, a hundred thousand and a million contacts
   (`law time`), a million steps each, three holds. Derived before it ran (December 7), two ways of sending the piles:
   - *through one* contact, as derived: the same contact, ring and places every step, so the time stays flat; one contact
     changes, with 1,999,999 depth changes.
   - *through each* contact in turn (pile s through contact s mod K): the same work a step, every contact changes, with
     2,000,000 − K depth changes. The state is about 190 octets a contact and leaves the processor's 2 MB second cache near ten
     thousand contacts; past that a step fetches its few lines from farther out. The time may rise by that fetch, a bounded
     factor, and not with K: a million within twice a hundred thousand.

   Measured the same day on a four-core 2.1 GHz Xeon, three runs of three holds: through one, 26 to 38 ns a step at every
   size (50 and 52 in the first holds of one run); through each, 25 to 41 ns to ten thousand contacts, 28 to 47 at a hundred
   thousand and 36 to 46 at a million. The counts are as derived. The reference, which scans every contact at a meeting,
   takes 6, 36 and 339 µs a step at a hundred, a thousand and ten thousand. Measured again once line 1 dealt in passes (step
   5), three runs: through one, 21 to 33 ns (40 in one hold); through each, 22 to 33 to a hundred thousand, 33 to 49 at a million.
3. **The open choices, each as an experiment with its outcome derived first** in `derive.py`, then run in C: the distance at the
   boundary counted in symbols; one continuation or several at a junction. Both were settled on December 7 by experiment 6, one
   contact and the boundary alone, and the six lines stand: the boundary is judged at nought, and line 6 holds one
   continuation. The readings set aside are rules `places`, `heard` and `several` in `derive.py rules`; the law page says why.
4. **One table of her writes** from the older engine's saved states: the same fixed prompts for every state, her output shown
   whole, read on the PC. It reads states and trains nothing. It is the row every later machine is set beside.
5. **Line 1 dealt in passes** (December 7). Experiment 7, one contact reaching every place of a ring in the order the brush
   comes, showed that a place taking its counts of a round one after another undoes its own agreement; the law page says how.
   In passes it keeps every place, and no line of experiments 1 to 6 changed. The reading set aside is rule `runs`.
6. **Listening and writing as the page states them** (built December 7, experiment 8): one count enters per heard symbol, the
   counts waiting on that symbol go on with it, a symbol whose place holds no road reaches the next symbol heard, and writing
   lets the brush go, follows her first count to land and stops at a symbol whose pile stays. On the boundary alone she
   writes each symbol's latest successor and goes round a cycle (until step 9).
7. **What she can hold** (December 7, experiment 9). A place keeps one road and a ring's phase counts arrivals whatever sent
   them, so a frame of clocks holds as many symbols as it has places, not its joint period. After "abcdbe" four times she
   writes e after "ab" and after "db". The variant, counts that keep their road, entered the law in step 9.
8. **She heard the world records the older engine heard** (December 7, 1,560,341 symbols) and was read on the six panels of
   step 4: 0 of 1,249 rows whole, as derived, where the best older state wrote 518 of 672 plain rows. She writes the latest
   successor of a space for every row ending in `= `; the variant wrote 0 too. Counts are kept, so the pile at a heard symbol
   grows with all she has heard: dealt one count at a time, the world took 3 minutes in C, and whole, 0.5 s.
9. **Counts keep their road** (December 7, chosen over the merge; experiments 8 and 9). A place keeps one road for each road
   that comes in, plus a plain road; the counts of each road go on by their own, the deepest first; a road with no way on from a
   symbol is born there while listening, and a count that lands where the world did not come loses its road. Derived first in
   `derive.py`, where rule `merged` prints every earlier outcome unchanged, then built in C. Only experiments 8 and 9 change:
   after "abcdbe" four times she writes "cdbeab..." after "ab" and "eabcdb..." after "db"; "abcb" heard three times is written
   "bcbabcba..."; "copy this string whole, please." heard eight times is written whole from "c" (heard once, "olease.c...";
   twice, "oplease.c..."). Timed beside step 5's C on a shared cloud machine, interleaved, two runs: through one, 27 to 51 ns a
   step against 22 to 37; through each, 29 to 73 to a hundred thousand and 35 to 50 at a million, against 22 to 42 and 33 to 40.
   The panels of step 8 were read with this reading before it was chosen: 0 of 1,249 rows whole.
10. **The card's sweep at arrivals** (the gathering of what waits on many places at once), once step 8 shows the processor's
   share of a step.

## Bounds on this directory

- No float, no random draw, no hash that scatters addresses, no minus sign in the state. A distance is counted forward round a
  ring. A share is a depth out of a round.
- No routine is handed to her: nothing here copies, reverses, adds or parses on her behalf. Experiments set up rings and
  contacts and then run the six lines.
- No seventh line. A new mechanism changes a line of the law page, with its nearest classical method beside it, or it is not
  built. The tick in experiments 1 and 5 is the experimenter's and is not part of her.
- `law_lines` in [SIZES.tsv](../SIZES.tsv) is this directory's ceiling. It rises only in a diff that says why.

## Checks

```bash
bash law/check.sh                                   # the reference and the C each print the derived outcomes
python3 law/derive.py rules                         # the law beside the two rules that were set aside
target/law/law time                                 # experiment 3 measured, after check.sh has built it
```
