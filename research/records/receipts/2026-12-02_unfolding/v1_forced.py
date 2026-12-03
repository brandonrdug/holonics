#!/usr/bin/env python3
"""The rules panel's asks, her free write beside the same place read with the reference chain given (the record §13; guess V1).

usage: v1_forced.py PANEL_ROWS PLACES ASKS_WRITTEN

PANEL_ROWS is the rules panel's rows (`tools/unfold_world.py --rules-panel OUT ASKS`, OUT), PLACES the lead's `read-place-shares`
output on them (PLACE rows: name, offset in the reference, written class, the joined face's share of the written symbol, her own
face's, the switch, whether the joined face's top is the written symbol) and ASKS_WRITTEN the lead's `write-next` output on the
panel's asks at the same state. None is in the tree. Over the asks whose table answer has two places and differs from base
ten's, counts and means only: at the answer's first and second place, the joined face's top with the chain given, beside the
symbol she wrote from the bare prompt; and her second place split by whether her first was the table's.
"""
import collections
import sys

NL = "\\n"


def ten_says(e):
    x, op, y = e.split(" ")
    return str(int(x) * int(y) if op == "*" else int(x) + int(y))


prompts = {}
for line in open(sys.argv[1]):
    name, prompt, ref = line.rstrip("\n").split("\t")
    prompts[name] = len(prompt.replace(NL, "\n"))
places = collections.defaultdict(dict)
for line in open(sys.argv[2]):
    f = line.rstrip("\n").split("\t")
    if f[0] == "PLACE":
        places[f[1]][int(f[2])] = (float(f[4]), float(f[5]), float(f[6]), int(f[7]))
acc = collections.defaultdict(collections.Counter)
mean = collections.defaultdict(lambda: [0, 0.0, 0.0, 0.0])
for line in open(sys.argv[3]):
    name, prompt, hers, ref = line.rstrip("\n").split("\t")
    row = name.rsplit(":a", 1)[0]
    radix = int(name.split(":")[1].split("-")[0][1:])
    e = prompt.split(NL)[-1][:-3]
    if len(ref) != 2 or ten_says(e) == ref:
        continue
    at = len(prompt.replace(NL, "\n")) - prompts[row]
    if at < 0 or at + 1 not in places[row]:
        acc["skipped"]["rows"] += 1
        continue
    held = "radix seven" if radix == 7 else "trained radices"
    ans = hers.split(NL)[0]
    for j in (0, 1):
        joined, own, rho, top = places[row][at + j]
        wrote = ans[j:j + 1] == ref[j]
        acc[held, f"place {j + 1}"]["chain given: top is the table's" if top else "chain given: top is another"] += 1
        acc[held, f"place {j + 1}"]["bare prompt: she wrote the table's" if wrote else "bare prompt: she wrote another"] += 1
        acc[held, f"place {j + 1}"][f"given top {top}, wrote {int(wrote)}"] += 1
        m = mean[held, f"place {j + 1}"]
        m[0] += 1; m[1] += joined; m[2] += own; m[3] += rho
    acc[held, "place 2 by her place 1"][f"her first the table's {int(ans[:1] == ref[0])}: second the table's {int(ans[1:2] == ref[1])}"] += 1
for key in sorted(acc):
    print(key, dict(sorted(acc[key].items())))
for key in sorted(mean):
    n, j, o, r = mean[key]
    print(key, f"places {n}: with the chain given, the written symbol's share in the joined face {j / n:.3f}, in her own face {o / n:.3f}; the switch {r / n:.3f}")
