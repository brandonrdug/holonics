#!/usr/bin/env python3
"""Her code by slice at the last tick (a ruler; the lead, December 4): on `read-strand-tension` directories, the mean code in nats a
place at the open places of each slice (the label's second field), without the covectors. usage: slices.py DIR..."""
import sys
from collections import defaultdict
for d in sys.argv[1:]:
    ticks = int(dict(l.split("\t") for l in open(f"{d}/dims.tsv").read().splitlines())["ticks"])
    s, n = defaultdict(float), defaultdict(int)
    for l in open(f"{d}/rows.tsv"):
        r = l.rstrip("\n").split("\t")
        if int(r[2]) != ticks - 1: continue
        k = r[0].split(":")[1]; c = int(r[5]) / 2.0**20 * 0.6931471805599453
        s[k] += c; n[k] += 1; s["all"] += c; n["all"] += 1
    print(f"SLICES {d.rstrip('/').split('/')[-1]} " + " ".join(f"{k}={s[k]/n[k]:.4f}" for k in sorted(s)) + f" places={n['all']}")
