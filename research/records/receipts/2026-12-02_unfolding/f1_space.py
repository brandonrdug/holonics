#!/usr/bin/env python3
"""The first form place after a state's strand or its settled digits, on the worked panel (guess F1's first clause).

usage: f1_space.py PANEL PLACES [PLACES ...]

PANEL is the worked panel and each PLACES the lead's `read-place-shares` rows on it at one state (`PLACE name k class joined
her rho top ...`). A chain's places are named by `u3_fields.py`, which stands beside this file; the first form place after a
field of a state line (the space the slip passes to) is gathered by the field before it. Prints, a file, the places and the
mean code in bits a place of the joined write and of her own face. Neither input is in the tree.
"""
import collections
import math
import os
import sys

argv = sys.argv
sys.argv = [argv[0], argv[1]]
ns = {}
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "u3_fields.py")).read().split("tabs = []")[0], ns)
sys.argv = argv
chains, fields = ns["chains"], ns["fields"]
for path in argv[2:]:
    pl = collections.defaultdict(dict)
    for line in open(path):
        w = line.split()
        if w and w[0] == "PLACE":
            pl[w[1]][int(w[2])] = (float(w[4]), float(w[5]))
    agg = collections.defaultdict(lambda: [0, 0.0, 0.0])
    for nm, text in chains.items():
        if "\n" not in text:
            continue
        prev, n = None, 0
        for k, lab in fields(text):
            if lab != "form":
                prev, n = lab, 0
                continue
            n += 1
            if n == 1 and prev and ("strand" in prev or "settled" in prev) and k in pl[nm]:
                g = agg[prev]
                g[0] += 1
                g[1] -= math.log2(max(pl[nm][k][0], 1e-6))
                g[2] -= math.log2(max(pl[nm][k][1], 1e-6))
    print("==", os.path.basename(path))
    for key in sorted(agg):
        g = agg[key]
        print(f"   the form place after {key:62s} places {g[0]:4d}  joined {g[1] / g[0]:6.3f}  her face {g[2] / g[0]:6.3f}")
