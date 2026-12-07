# law/: the build of the one step

[The law](../docs/THE_LAW.md) is six lines. This directory is where it is built, in C, once. It shares no code with `crates/`.

| File | What it is |
|---|---|
| [`derive.py`](derive.py) | the reference arithmetic: the six lines written the slow, obvious way, and the five experiments |
| [`OUTCOMES.txt`](OUTCOMES.txt) | its output: the outcomes derived before anything was built |

## The order of the work

Nothing below starts a training run. Each step ends with its printed lines shown whole.

1. **The step in C on the processor.** One file for the state and the step, one for the experiments. Whole numbers only. The
   program prints the lines of `OUTCOMES.txt` exactly; a difference is a fault in the C or in the law, and which one is said
   before either is changed. `derive.py` scans every contact at each meeting, which is why it is the reference and not the
   machine: the C keeps what waits on a place at that place, so that a step touches one place and one contact.
2. **Experiment 3 measured.** The time for one step with a thousand, ten thousand, a hundred thousand and a million contacts.
   The derived outcome is that it stays flat. This is the one experiment the reference cannot show.
3. **The open choices, each as an experiment with its outcome derived first** in `derive.py`, then run in C: the distance at the
   boundary counted in symbols; one continuation or several at a junction. Each changes a line of the law page or changes
   nothing.
4. **One table of her writes** from the older engine's saved states: the same fixed prompts for every state, her output shown
   whole, read on the PC. It reads states and trains nothing. It is the row every later machine is set beside.
5. **Stop and report.** What the card holds, the first text she hears, and the first run are planned after these four, with
   the outcomes in hand.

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
python3 law/derive.py | diff - law/OUTCOMES.txt     # the reference still gives the derived outcomes
python3 law/derive.py rules                         # the law beside the two rules that were set aside
```
