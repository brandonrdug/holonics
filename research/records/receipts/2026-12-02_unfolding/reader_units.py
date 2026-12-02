"""The reader on a worked chain's own lines: which places a run begun at a unit's first place supplies (a host ruler on the
reference; no state of hers is read).

A unit is what stands between two line ends (the boundary chart's opening unit). Three readers are asked, at each place of a
worked chain after the question's line, whether they read the reference's symbol:

  held   the built reader's held lags with no span (`FoveaRows::lags_of`): a lag stands where at least one place behind agrees
         with the place that lag before it; the one of most evidence is read (a digit's code log2 10 bits, another symbol's a
         quarter of a bit, as `reader_on_chains.py`).
  run    a held lag whose agreement reaches back to a place whose partner is the first place of one of the four units behind:
         a run begun at a unit's first place. Where one stands it is read in place of the held lag of most evidence (the one
         begun longest ago where several stand).
  begin  where no run stands: is the reference's symbol the first place of one of the four units behind, and of how many of
         them is it the first place's symbol (the offer a begun run needs, and its ambiguity).

Places are classed by the form: a state's first digit, its run `D X'` (first place, later places), the place after the run (the
seam: the space where the source holds the consumed digit), its template ` * m + `, its carry; a record's operands and its
answer; the answer line's leading digits and its settled digits.
"""
import collections
import math
import random
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[4] / "tools"))
import unfold_world as u  # noqa: E402

DIG, CHEAP = math.log2(10), 0.25


def lags(text, i):
    """Every held lag standing at place i: (lag, evidence, the count of places agreeing behind)."""
    out = []
    for d in range(1, i):
        e, k = 0.0, 1
        while k + d <= i and text[i - k] == text[i - k - d]:
            e += DIG if text[i - k].isdigit() else CHEAP
            k += 1
        if k > 1:
            out.append((d, e, k - 1))
    return out


def classes(a, m):
    """Each place after the question's line with its class by the form."""
    question, rest = u.worked_record(a, m)
    lines, answer = u.worked_chain(a, m)
    width = len(str(a))
    out, at = [], len(question) + 1
    for k, line in enumerate(lines):
        for j, ch in enumerate(line):
            if k % 3 == 0 and k == 0:
                cls = "first state: the question's run" + (", first place" if j == 0 else ", later places") if j < len(line) - 4 else "first state: ` + 0`"
            elif k % 3 == 0:
                run_end = len(line) - 8
                if j == 0:
                    cls = "state: the new digit"
                elif j < run_end:
                    cls = "state: the run D X'" + (", first place" if j == 1 or (k == 3 and j == 2) else ", later places")
                    if k == 3 and j == 1:
                        cls = "state: the space that opens (second state)"
                elif j == run_end:
                    cls = "state: the seam (the space after the run)"
                elif j < len(line) - 1:
                    cls = "state: the template"
                else:
                    cls = "state: the carry"
            else:
                cut = line.index(" = ")
                cls = ("product" if k % 3 == 1 else "sum") + " record: " + ("operands" if j < cut else "` = `" if j < cut + 3 else "answer")
            out.append((at + j, ch, cls))
        at += len(line) + 1
    if lines:
        t = lines[-1].rsplit(" ", 1)[1]
        for j, ch in enumerate(answer):
            lead = answer == t + u.read_worked(lines[-3])[0] and j < len(t)
            out.append((at + j, ch, "answer line: " + ("the last sum" if lead else "the settled digits" + (", first place" if j == len(t) else ", later places"))))
    return question + rest, out, width


def table(width, n=300, seed=5):
    r = random.Random(seed)
    rows = collections.defaultdict(collections.Counter)
    for _ in range(n):
        a, m = r.randrange(10 ** (width - 1), 10 ** width), r.randrange(2, 10)
        text, places, _ = classes(a, m)
        starts = [0] + [j + 1 for j, ch in enumerate(text) if ch == "\n"]
        for i, sym, cls in places:
            unit0 = max(s for s in starts if s <= i)
            behind = [s for s in starts if s < unit0][::-1][:4]
            c = rows[cls]
            c["places"] += 1
            every = lags(text, i)
            if every:
                d, _, _ = max(every, key=lambda h: h[1])
                c["held reads it"] += text[i - d] == sym
            # a run begun at a unit's first place: the lag's agreement reaches back to the place whose partner is a unit's start
            begun = [(d, k) for d, _, k in every if (i - k - d) in behind]
            if begun:
                d, _ = max(begun, key=lambda h: h[1])
                c["a run stands"] += 1
                c["the run reads it"] += text[i - d] == sym
            else:
                offers = sum(text[s] == sym for s in behind)
                c["begin: some unit's first place reads it"] += offers > 0
                c["begin: units offered that read another"] += len(behind) - offers
    print(f"width {width}, {n} chains, multiplier 2 to 9")
    order = ["first state", "state: the new digit", "state: the space", "state: the run D X', first", "state: the run D X', later", "state: the seam",
             "state: the template", "state: the carry", "product record", "sum record", "answer line"]
    for cls in sorted(rows, key=lambda c_: (next(k for k, o in enumerate(order) if c_.startswith(o)), c_)):
        c = rows[cls]
        p = c["places"]
        no_run = p - c["a run stands"]
        print(f"  {cls:46s} places {p:6d}  held reads it {c['held reads it'] / p:4.2f}  a run stands {c['a run stands'] / p:4.2f}"
              + (f" and reads it {c['the run reads it'] / c['a run stands']:4.2f}" if c["a run stands"] else "                  ")
              + (f"  no run: a unit's first place reads it {c['begin: some unit' + chr(39) + 's first place reads it'] / no_run:4.2f}, units offered that read another {c['begin: units offered that read another'] / no_run:3.1f}" if no_run else ""))


for w in (3, 5, 7):
    table(w)
