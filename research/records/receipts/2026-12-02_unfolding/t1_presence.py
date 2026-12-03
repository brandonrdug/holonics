#!/usr/bin/env python3
"""The table world's chains by field, and which of the reader's addresses names each place's source (the record of December 3).

usage: t1_presence.py TOOLS [KEYS]

TOOLS is the tree's `tools` directory (`unfold_world.py`). The ruler draws the table world's section records at keys 0 to
KEYS - 1 (4,000 where none is given) and reads, on the world's own law and no code of hers, every place after the last
question's `= `: the field it belongs to (`table_sources`), the place its symbol comes from, and whether a hypothesis of each
of the reader's kinds, as the lead's `lags_of` forms them on the text, reads that place:

  run       a lag whose place before agreed (the engine's `k > 1`), whatever began it
  edge run  such a run whose first agreeing place read an edge of one of the four units behind it (`EdgeRun`)
  key       such a run that has agreed from her unit's first place, whose source there is an earlier unit's first place (`Key`)
  edge      the first or the last place of one of the four units behind the place (`Begin(u)`, `End(u)`)
  slip      the run of the next lag up that agreed to the place before and would read a figure's last place (`Slip`)
  unit      any of edge run, key, edge and slip: the kinds that read her own lines past the operand

The second read is of the slid run alone, by its place in the run: with no address, a run is found by its agreement, so the
ruler takes the lags whose agreement back from the place is the longest (every lag of the passage, and then only the lags
that read the question above, the unit two behind) and prints how often the run that the world moves is among them, how
many they are, and the share of them that hold the written symbol.

A unit is a line (its mark the line feed) and the ground is the space. A record's answer has a source in every line above
with its left side; every other place has the one source `table_sources` names. A form place (a record's ` = ` and a line
feed before a line) has none and is counted, not read. The planted law: a place inside a run the world moves whole (a
meeting's second place on, a held place after the first) must read `run` at every place, and the ruler prints that share
first; a ruler that misses it reads nothing. The world's chains show no edge run and no slip of one place, so an instance of
each is planted on a text of its own and must be read before any record is.
"""
import collections
import sys

sys.path.insert(0, sys.argv[1])
import unfold_world as uw  # noqa: E402

KEYS = int(sys.argv[2]) if len(sys.argv) > 2 else 4000
MARK, GROUND, DEPTH = "\n", " ", 4


def unit_edges(marks, p):
    n = sum(1 for m in marks if m < p)
    out = []
    for u in range(1, min(DEPTH, n) + 1):
        close = marks[n - u]
        opened = marks[n - u - 1] + 1 if n > u else 0
        if opened < close:
            out += [opened, close - 1]
    return out


def reads(text, i):
    """The places each kind's hypotheses read at place `i`, as `lags_of` forms them (no operand, no weights)."""
    marks = [t for t in range(i) if text[t] == MARK]
    own_open = marks[-1] + 1 if marks else 0
    keys_on = own_open < i
    out = collections.defaultdict(set)
    out["edge"] = set(unit_edges(marks, i))
    for d in range(1, i):
        k = 1
        while k + d <= i and text[i - k] == text[i - k - d]:
            k += 1
        p = i + 1 - k
        slip = p >= d + 2 and text[p - d] == GROUND and text[p - d - 1] != GROUND and text[p - 1] == text[p - d - 2]
        keyed = k > 1 and keys_on and p <= own_open and d <= own_open and (own_open == d or text[own_open - d - 1] == MARK)
        if slip and not keyed:
            out["slip"].add(i - d)
        elif k > 1:
            out["run"].add(i - d)
            if keyed:
                out["key"].add(i - d)
            elif p - d in unit_edges(marks, p):
                out["edge run"].add(i - d)
    out["unit"] = out["edge"] | out["edge run"] | out["key"] | out["slip"]
    return out


def longest(text, i, lo, hi):
    """The source places in `[lo, hi)` of the lags whose agreement back from place `i` is the longest, and that length."""
    best, at = 0, []
    for s in range(max(lo, 1), min(hi, i)):
        d, k = i - s, 1
        while k + d <= i and text[i - k] == text[i - k - d]:
            k += 1
        if k - 1 > best:
            best, at = k - 1, [s]
        elif k - 1 == best:
            at.append(s)
    return at, best


COLS = ("run", "edge run", "key", "edge", "slip", "unit")
# planted instances of the two kinds the world's chains never show: a run begun at a unit's first place from inside her unit
# (`abc`, then `zzab` and the place after it), and a run that slips past a figure's last place (`12 +`, then `1` and the place after it)
assert reads("abc\nzzabc", 8)["edge run"] == {2} and reads("12 +\n1 ", 6)["slip"] == {2}
count = collections.Counter()
found = collections.defaultdict(lambda: [0, 0, 0.0, 0.0])
hit = collections.defaultdict(collections.Counter)
census = collections.Counter()
lengths, table_share, slips, steps = [], [], collections.Counter(), collections.Counter()
for key in range(KEYS):
    table, expressions = uw.table_draw(key)
    question, rest = uw.table_passage(table, expressions, key)
    text = question + rest
    lengths.append(len(text))
    table_share.append(sum(len(line) + 1 for line in uw.table_menu(table, key)) / len(text))
    src = uw.table_sources(question, expressions[-1], table)
    assert "".join(ch for ch, _, _ in src) == rest, key
    a = len(question)
    before = None
    run_at = 0
    for j, (ch, kind, lag) in enumerate(src):
        i = a + j
        census[kind] += 1
        run_at = run_at + 1 if kind == before else 1
        before = kind
        if kind == "form":
            field = "form"
            sources = None
        elif kind == "table":
            left = text[text.rfind(MARK, 0, i) + 1:i]
            sources = set()
            at = 0
            for line in text[:i - len(left)].split(MARK):
                if line.startswith(left) and len(line) > len(left):
                    sources.add(at + len(left))
                at += len(line) + 1
            field = "a record's answer" if j + 1 < len(src) else "the last question's answer"
            assert sources and all(text[s] == ch for s in sources), (key, i)
        else:
            s = i - lag
            assert text[s] == ch, (key, i, kind)
            sources = {s}
            if kind == "meeting":
                first = s == 0 or text[s - 1] == MARK or s == a - len(uw.table_show(expressions[-1])) - 3
                field = ("a meeting's first place, at its line's first place" if first else "a meeting's first place, after an open") if run_at == 1 else "a meeting's second place on"
            elif kind == "held":
                field = "a held place, the question's first" if run_at == 1 else "a held place after the first"
            elif kind == "value":
                field = "the value, at the question's first place" if text[i - 1] == MARK else "the value, after held places"
            else:
                field = {1: "the slid run's first place (a space)", 2: "the slid run's second place"}.get(run_at, "the slid run's third place on")
        if kind == "slid":
            line = text.rfind(MARK, 0, i - lag) + 1
            for scope, (lo, hi) in (("the passage", (0, i)), ("the question above", (line, text.index(MARK, line) + 1))):
                at, best = longest(text, i, lo, hi)
                f = found[(min(run_at, 6), scope)]
                f[0] += 1
                f[1] += (i - lag) in at
                f[2] += len(at)
                f[3] += sum(text[t] == ch for t in at) / len(at)
        count[field] += 1
        if sources is not None:
            got = reads(text, i)
            for c in COLS:
                hit[field][c] += bool(got[c] & sources)

    # the steps: where the meeting stands, and how far the question's run slips past it (the places its value saved)
    e = expressions[-1]
    while uw.table_leaves(e) > 2:
        x, s, y, m, alone = uw.table_meeting(e)
        slips[8 if alone else 4] += 1
        steps["first" if m == 0 else "open"] += 1
        e = uw.table_put(e, table[(x, s, y)])

planted = ("a meeting's second place on", "a held place after the first")
print(f"keys 0 to {KEYS - 1}: {sum(count.values())} places after the last question's `= `; a passage holds {sum(lengths) / len(lengths):.0f} places in the mean and {max(lengths)} at most, the table {sum(table_share) / len(table_share):.3f} of them")
print("the planted law (a place inside a run the world moves whole reads `run`): " + ", ".join(f"{f} {hit[f]['run']} of {count[f]}" for f in planted) + "; a planted edge run and a planted slip are read")
total = sum(census[k] for k in ("slid", "meeting", "form", "held", "table", "value"))
print("places by kind: " + ", ".join(f"{k} {census[k]} ({census[k] / total:.3f})" for k in ("slid", "meeting", "form", "held", "table", "value")))
print(f"steps: a meeting at its line's first place {steps['first']}, after an open {steps['open']}; a slip of four places {slips[4]}, of eight {slips[8]}")
print(f"\n{'field':52} {'places':>7} | the share whose source a kind reads: " + " ".join(f"{c:>8}" for c in COLS))
for field in sorted(count, key=lambda f: -count[f]):
    if field == "form":
        print(f"{field:52} {count[field]:7d} |")
        continue
    print(f"{field:52} {count[field]:7d} |                                     " + " ".join(f"{hit[field][c] / count[field]:8.3f}" for c in COLS))

print("\nthe slid run by its place in the run: the lags whose agreement back from the place is the longest")
print(f"{'place in the run':18} {'scope':20} {'places':>7} {'the world\'s run among them':>27} {'how many':>9} {'hold the written symbol':>24}")
for (j, scope), (n, among, many, share) in sorted(found.items()):
    print(f"{(str(j) if j < 6 else '6 on'):18} {scope:20} {n:7d} {among / n:27.3f} {many / n:9.1f} {share / n:24.3f}")
