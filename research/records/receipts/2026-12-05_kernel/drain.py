#!/usr/bin/env python3
"""Where the covector a written place returns lands (a ruler on her own integers; the lead, December 5): at written place 29 of each
media target row, the share of the covector's summed magnitude at the encoding on the passage's first site, on the 3 places just
behind, and 64 or more back, by kind (median of 16 rows), and her code there. usage: drain.py DIR..."""
import sys, collections, numpy as np
print("dir                kind     first site  3 behind  64+ back  her code (bits)")
for d in sys.argv[1:]:
    rows = [l.rstrip("\n").split("\t") for l in open(f"{d}/known_rows.tsv")]
    mag = np.abs(np.fromfile(f"{d}/known_lambda.i64", dtype="<i8").reshape(len(rows), 224)).sum(1)
    rec = {r.split("\t")[0]: r.rstrip("\n").split("\t") for r in open(f"{d}/records.tsv")}
    code = {l.split("\t")[0]: int(l.rstrip("\n").split("\t")[5]) / 2**20 for l in open(f"{d}/rows.tsv") if l.split("\t")[2] == "3"}
    by = collections.defaultdict(dict)
    for (lab, place, tick, cls), m in zip(rows, mag):
        if tick == "0": by[lab][int(place)] = int(m)
    agg = collections.defaultdict(list)
    for lab, sites in by.items():
        kind = lab.split(":")[0]; k = int(lab.rsplit(":", 1)[1]); P = int(rec[lab][1]) + k
        if k != 29: continue
        tot = sum(m for p, m in sites.items() if p < P)
        if not tot: continue
        agg[kind].append((sites.get(0, 0) / tot, sum(sites.get(P - x, 0) for x in (1, 2, 3)) / tot, sum(m for p, m in sites.items() if P - p >= 64) / tot, code.get(lab, np.nan)))
    for kind, v in sorted(agg.items()):
        a = np.median(np.array(v), 0); print(f"{d:18s} {kind:7s}  {a[0]:.3f}       {a[1]:.3f}     {a[2]:.3f}     {a[3]:.2f}")
