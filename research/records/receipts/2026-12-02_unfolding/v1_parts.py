#!/usr/bin/env python3
"""The rules panel's asks by part: which asks her answer is the table's on (the record §13; guess V1's reading).

usage: v1_parts.py ASKS_WRITTEN [ASKS_WRITTEN ...]

ASKS_WRITTEN is the lead's `write-next` output on the rules panel's asks: name, prompt, her places, the reference answer, tab
separated, a line feed written as backslash n. None of it is in the tree. Over the asks whose table answer differs from base
ten's, counts only: by kind of record (a product `x * m`, a sum `p + c`), by the count of the answer's places, by how many lines
above the ask its table line stands, by how many table lines open with the ask's first symbol, and, where her answer is neither
the table's nor base ten's, whether it is the answer of another line of the table and what that line shares with the ask.
"""
import collections
import sys

NL = "\\n"


def ten_says(expression):
    x, op, y = expression.split(" ")
    return str(int(x) * int(y) if op == "*" else int(x) + int(y))


for path in sys.argv[1:]:
    rows = [line.rstrip("\n").split("\t") for line in open(path)]
    by = collections.defaultdict(collections.Counter)
    other = collections.Counter()
    for name, prompt, hers, ref in rows:
        radix = int(name.split(":")[1].split("-")[0][1:])
        lines = prompt.split(NL)
        expression = lines[-1][:-3]
        if ten_says(expression) == ref:
            continue
        answer = hers.split(NL)[0]
        what = "table" if answer == ref else "ten" if answer == ten_says(expression) else "neither"
        table = [l for l in lines[:-1] if " = " in l and not l.endswith(" = ")]
        match = [k for k, l in enumerate(lines[:-1]) if l.split(" = ")[0] == expression and " = " in l and not l.endswith(" = ")]
        held = "radix seven" if radix == 7 else "trained radices"
        x, op, y = expression.split(" ")
        by[held, "kind", "product" if op == "*" else f"sum, {len(x)}-place first term"][what] += 1
        by[held, "answer places", len(ref)][what] += 1
        back = len(lines) - 1 - match[-1] if match else -1
        by[held, "lines back to the nearest line with this left side", "1-4" if back <= 4 else "5-8" if back <= 8 else "9-16" if back <= 16 else "17+"][what] += 1
        by[held, "lines above with this left side", min(len(match), 3)][what] += 1
        same_first = sum(1 for l in table if l[0] == expression[0])
        by[held, "lines above opening with its first symbol", "1-2" if same_first <= 2 else "3-4" if same_first <= 4 else "5-8" if same_first <= 8 else "9+"][what] += 1
        by[held, "all", ""][what] += 1
        if what == "neither":
            shares = [l for l in table if l.split(" = ")[1] == answer]
            if not shares:
                other[held, "no line of the table has her answer"] += 1
            else:
                best = max(shares, key=lambda l: (l.split(" = ")[0].split(" ")[1] == op) + (l.split(" = ")[0].split(" ")[0] == x) + (l.split(" = ")[0].split(" ")[2] == y))
                bx, bop, by_ = best.split(" = ")[0].split(" ")
                other[held, f"a line's answer: same sign {int(bop == op)}, same first term {int(bx == x)}, same second term {int(by_ == y)}"] += 1
    print(path)
    for key in sorted(by, key=lambda k: (k[0], k[1], str(k[2]))):
        c = by[key]
        n = sum(c.values())
        print(f"  {key[0]:16} {key[1]:52} {str(key[2]):26} asks {n:4d}  table {c['table']:4d} ({c['table'] / n:.2f})  ten {c['ten']:4d}  neither {c['neither']:4d}")
    for key in sorted(other):
        print(f"  {key[0]:16} neither: {key[1]:70} {other[key]:4d}")
