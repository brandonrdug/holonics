#!/usr/bin/env python3
"""Her product asks by how much stands behind them in the region (the record §11.8).

usage: depth.py FORMS_WRITTEN...

Each FORMS_WRITTEN is the lead's `write-next` output on one of the panels of asks (A1's chains, A2's parts, A3's openings, A4's
plain regions): name, the lines up to an ask, her three places, the reference answer. None is in the tree. Pools the product
asks and counts those that agree by the lines behind the ask and by the places behind its line.
"""
import collections
import sys

NL = "\\n"
tally = lambda: collections.defaultdict(lambda: [0, 0])
by_lines, by_places, cross = tally(), tally(), tally()
for path in sys.argv[1:]:
    for line in open(path):
        name, prompt, written, ref = line.rstrip("\n").split("\t")
        ask = prompt.split(NL)[-1]
        if " * " not in ask:
            continue
        ok = written.startswith(ref + NL)
        lines = prompt.count(NL)
        places = len(prompt.replace(NL, "\n")) - len(ask)
        for t, key in ((by_lines, min(lines, 9)), (by_places, min(places // 10, 12)), (cross, (min(lines, 7), min(places // 15, 6)))):
            t[key][0] += ok
            t[key][1] += 1
print("product asks by the lines behind the ask (9 = nine or more): agree of rows")
for k in sorted(by_lines):
    a, n = by_lines[k]
    print(f"  {k}: {a} of {n}  {a / n:.2f}")
print("by the places behind the ask's line, in tens (120 = 120 or more)")
for k in sorted(by_places):
    a, n = by_places[k]
    print(f"  {k * 10:3d}: {a} of {n}  {a / n:.2f}")
print("lines behind (rows, 7 = seven or more) against places behind in fifteens (columns, 90 = 90 or more)")
cols = sorted({c for _, c in cross})
print("      " + "  ".join(f"{c * 15:>9d}" for c in cols))
for r in sorted({r for r, _ in cross}):
    print(f"  {r}:  " + "  ".join(f"{cross[(r, c)][0]:>4d}/{cross[(r, c)][1]:<4d}" if (r, c) in cross else "         " for c in cols))
