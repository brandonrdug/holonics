#!/usr/bin/env python3
"""Where the written symbol of each field of a worked chain already stands above it: its presence at an address (the record §11.13).

usage: g1_presence.py TOOLS [N] [SEED]

TOOLS is the tree's `tools` directory (for `unfold_world.py`'s worked chain). Draws N products a radix (3 to 10; 60 where none is
given), operands of two to five places and a multiplier of one place, writes each worked chain, and names each place by the field
`u3_fields.py` (beside this file) gives it. A run is the places of one field of a line that one label's family names (a state's
newest settled digit apart from its older ones, the answer's leading digits apart from its settled ones). An address is a word
with a digit a grade: the line `j` lines above (1 to 4), a field of that line counted from the line's first field (0, 1, ...) or
from its last (−1, −2, ...), and the edge, the field's first place or its last, with a shift of 0 or 1 inward. The line grade
alone is the same word with the whole line as its one field. A run's first place reads the address, and each later place of the
run reads the next place after it (the run continued, as the reader's run kind continues one). For each field of the chain the
read prints the best address of the line grade and the best with a field's digit, each with the share of the field's places
whose written symbol stands there ("moved") and the share the symbol there decides under the best map from it ("told": a space
where a digit would stand tells a 0). Its controls are in the table: a state's newest settled digit is the last place of the
line above by the world's law and reads 1 at the line grade, and a record's answer is the table's and no move, so no address
moves it. Prints counts and shares; it reads nothing of hers.
"""
import collections
import os
import random
import sys

sys.path.insert(0, sys.argv[1])
import unfold_world as uw  # noqa: E402

here = os.path.dirname(os.path.abspath(__file__))
ns = {"collections": collections}
exec("def fields" + open(os.path.join(here, "u3_fields.py")).read().split("def fields")[1].split("tabs = []")[0], ns)
fields = ns["fields"]
n = int(sys.argv[2]) if len(sys.argv) > 2 else 60
rng = random.Random(int(sys.argv[3]) if len(sys.argv) > 3 else 20261202)


def tokens(line):
    """The fields of a line as (start, end) spans, end past the last place."""
    out, at = [], 0
    for w in line.split(" "):
        out.append((at, at + len(w)))
        at += len(w) + 1
    return out


def place(lines, at_line, word):
    """(line, index) of the address `word` = (j, grade, k, edge, shift), or None where the chain holds none."""
    j, grade, k, edge, shift = word
    if at_line - j < 1:
        return None
    line = lines[at_line - j]
    if grade == "line":
        lo, hi = 0, len(line)
    else:
        spans = tokens(line)
        if not -len(spans) <= k < len(spans):
            return None
        lo, hi = spans[k]
    return at_line - j, (lo + shift if edge == "first" else hi - 1 - shift)


def family(lab):
    return lab.split(",")[0].replace("newest settled digit", "newest").replace("older settled digits", "older").replace("leading digits", "leading").replace("settled digits", "settled").replace(" (the far run's first)", "")


words = [(j, "line", 0, e, s) for j in range(1, 5) for e in ("first", "last") for s in (0, 1)]
words += [(j, "field", k, e, s) for j in range(1, 5) for k in list(range(0, 6)) + list(range(-6, 0)) for e in ("first", "last") for s in (0, 1)]
seen = collections.defaultdict(lambda: collections.defaultdict(collections.Counter))
count = collections.Counter()
chains = 0
for b in range(3, 11):
    for _ in range(n):
        width = rng.randint(2, 5)
        a, m = rng.randrange(b ** (width - 1), b ** width), rng.randrange(2, b)
        _, text = uw.record(f"{uw.numeral(a, b)} * {m} = ", *uw.worked_chain(a, m, b))
        lines = text.split("\n")
        starts, at = [], 0
        for line in lines:
            starts.append(at)
            at += len(line) + 1
        chains += 1
        last = None
        for k, lab in fields(text):
            if lab in ("form", "line feed"):
                last = None
                continue
            li = max(i for i, s in enumerate(starts) if s <= k)
            run = (li, family(lab))
            if run != last:
                last, first = run, k
            count[lab] += 1
            for w in words:
                at = place(lines, li, w)
                sym = None
                if at is not None:
                    col = at[1] + (k - first)
                    sym = lines[at[0]][col] if 0 <= col < len(lines[at[0]]) else None
                seen[lab][w][(sym, text[k])] += 1


def name(w):
    j, grade, k, edge, shift = w
    unit = "the line" if grade == "line" else f"field {k}"
    return f"{j} above, {unit}, its {edge} place" + (f" {'+' if edge == 'first' else '−'} {shift}" if shift else "")


def read(lab, w):
    c = seen[lab][w]
    moved = sum(v for (s, x), v in c.items() if s == x)
    by = collections.defaultdict(collections.Counter)
    for (s, x), v in c.items():
        by[s][x] += v
    return moved / count[lab], sum(max(t.values()) for t in by.values()) / count[lab]


print(f"chains {chains} (radix 3 to 10, {n} a radix); for each field, the best address at the line grade and the best with a field's digit")
print(f"{'field':66s} places  {'line grade':38s} moved  told   {'with a field':38s} moved  told")
for lab in sorted(count):
    best = {}
    for grade in ("line", "field"):
        ws = [w for w in words if w[1] == grade]
        best[grade] = max(ws, key=lambda w: (read(lab, w)[0], read(lab, w)[1], -w[0], -abs(w[2]), -w[4]))
    told = {g: max((w for w in words if w[1] == g), key=lambda w: (read(lab, w)[1], -w[0], -w[4])) for g in ("line", "field")}
    row = f"{lab:66s} {count[lab]:5d}  "
    for g in ("line", "field"):
        w = best[g] if read(lab, best[g])[0] >= read(lab, told[g])[1] - 0.02 else told[g]
        mv, tl = read(lab, w)
        row += f"{name(w):38s} {mv:5.3f} {tl:5.3f}   "
    print(row)
