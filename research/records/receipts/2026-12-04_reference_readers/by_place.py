#!/usr/bin/env python3
"""Her code against a reader's by place along a held row (a ruler; the lead, December 4): her read-strand-tension rows (last tick) and a
ruler_lm.py dump on the same table, both in nats; mean by octave of the place's index in its row (the context a place has). usage:
by_place.py TABLE HER_DIR READER_DUMP"""
import sys, math
from collections import defaultdict
table, her, dump = sys.argv[1:4]
idx = {l.split("\t")[0]: i for i, l in enumerate(open(table))}
ticks = int(dict(l.split("\t") for l in open(f"{her}/dims.tsv").read().splitlines())["ticks"])
h = {}
for l in open(f"{her}/rows.tsv"):
    r = l.rstrip("\n").split("\t")
    if int(r[2]) == ticks - 1: h[(idx[r[0]], int(r[1]))] = int(r[5]) / 2.0**20 * math.log(2)
g = {}
for l in open(dump):
    i, sl, v = l.rstrip("\n").split("\t"); 
    for k, x in enumerate(v.split()): g[(int(i), k + 1)] = float(x)
s = defaultdict(lambda: [0.0, 0.0, 0])
for key, c in h.items():
    if key not in g: continue
    p = key[1]; b = 1 << int(math.log2(p)) if p > 0 else 0
    s[b][0] += c; s[b][1] += g[key]; s[b][2] += 1
print("places\ther\treader\ther-reader\tn")
for b in sorted(s):
    a, r, n = s[b]; print(f"{b}-{2*b-1}\t{a/n:.4f}\t{r/n:.4f}\t{(a-r)/n:+.4f}\t{n}")
A = sum(v[0] for v in s.values()); R = sum(v[1] for v in s.values()); N = sum(v[2] for v in s.values())
print(f"all\t{A/N:.4f}\t{R/N:.4f}\t{(A-R)/N:+.4f}\t{N}")
