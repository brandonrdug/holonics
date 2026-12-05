#!/usr/bin/env python3
"""Focus of the covector a written place returns (a ruler on her own integers; the lead, December 5): for each target row (one written
place P), the share of the covector's summed magnitude at the encoding (tick 0) landing on the 3 places just behind P, on the places a
line back (28 to 30), and the distance within which half lands; beside it the share the 3 places would get if it were even, and her
code at P (bits). usage: focus.py DIR..."""
import sys, collections, numpy as np
for d in sys.argv[1:]:
    rows = [l.rstrip("\n").split("\t") for l in open(f"{d}/known_rows.tsv")]
    mag = np.abs(np.fromfile(f"{d}/known_lambda.i64", dtype="<i8").reshape(len(rows), 224)).sum(1)
    rec = {r.split("\t")[0]: r.rstrip("\n").split("\t") for r in open(f"{d}/records.tsv")}
    code = {}
    for l in open(f"{d}/rows.tsv"):
        lab, p, t, c, f, b = l.rstrip("\n").split("\t")
        if t == "3": code[lab] = int(b) / 2**20
    by = collections.defaultdict(dict)
    for (lab, place, tick, cls), m in zip(rows, mag):
        if tick == "0": by[lab][int(place)] = int(m)
    res = collections.defaultdict(list)
    for lab, sites in by.items():
        k = int(lab.rsplit(":", 1)[1]); kind = lab.split(":")[0] if not lab.startswith(("write", "ref")) else lab.split(":")[0]
        P = int(rec[lab][1]) + k
        back = {P - p: m for p, m in sites.items() if p < P}; tot = sum(back.values())
        if not tot: continue
        near = sum(back.get(x, 0) for x in (1, 2, 3)) / tot; line = sum(back.get(x, 0) for x in (28, 29, 30)) / tot
        c = 0; half = None
        for dd in sorted(back):
            c += back[dd]
            if c >= tot / 2: half = dd; break
        res[(kind, k)].append((near, line, half, 3 / len(back), code.get(lab, np.nan)))
    print(d)
    for (kind, k), v in sorted(res.items()):
        a = np.array(v, dtype=float)
        print(f"  {kind:6s} place {k:3d}: 3 just behind, median {np.median(a[:,0]):.3f} (even {np.median(a[:,3]):.3f}); a line back {np.median(a[:,1]):.3f}; half within {int(np.median(a[:,2]))}; her code {np.nanmedian(a[:,4]):.2f} bits")
