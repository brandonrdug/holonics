#!/usr/bin/env python3
"""The lead's place read at the records' answers of the worked chains (the record §11.8).

usage: places_asks.py PANEL_WORKED PLACES

PANEL_WORKED is the lead's panel of worked chains (name, question, the chain) and PLACES its `read-place-shares` output on a
state: a line a place, `PLACE name k class joined her rho top`, the share of the written symbol in the joined face and in her
own face, the reader's switch, and whether the joined face's largest share is the written symbol's. Neither is in the tree.
Prints means and counts by kind of record, step and place of the answer.
"""
import collections
import sys

NL = "\\n"
chains = {}
for line in open(sys.argv[1]):
    name, prompt, ref = line.rstrip("\n").split("\t")
    chains[name] = ref.replace(NL, "\n")
places = collections.defaultdict(dict)
for line in open(sys.argv[2]):
    f = line.rstrip("\n").split("\t")
    if f[0] == "PLACE":
        places[f[1]][int(f[2])] = (int(f[3]), float(f[4]), float(f[5]), float(f[6]), int(f[7]))
acc = collections.defaultdict(lambda: [0, 0.0, 0.0, 0.0, 0])


def take(key, row):
    a = acc[key]
    a[0] += 1
    a[1] += row[1]
    a[2] += row[2]
    a[3] += row[3]
    a[4] += row[4]


for name, text in chains.items():
    if "\n" not in text:
        continue
    at, step = 0, {"product": 0, "sum": 0}
    for line in text.split("\n"):
        if " = " in line and line.split(" = ", 1)[1]:
            head, ans = line.split(" = ", 1)
            kind = "product" if " * " in head else "sum"
            when = "first step" if step[kind] == 0 else "later step"
            step[kind] += 1
            start = at + len(head) + 3
            for j in range(len(ans)):
                where = "one digit" if len(ans) == 1 else ("first digit" if j == 0 else "last digit")
                take((kind, when, where), places[name][start + j])
            take((kind, when, "line feed"), places[name][start + len(ans)])
        at += len(line) + 1
print("kind, step, place: places; mean share of the written symbol in the joined face and in her own; mean switch; joined top")
for key in sorted(acc):
    n, j, o, r, t = acc[key]
    print(f"  {key[0]:8s} {key[1]:11s} {key[2]:12s} {n:4d}  joined {j / n:.3f}  own {o / n:.3f}  switch {r / n:.3f}  top {t} of {n}")
