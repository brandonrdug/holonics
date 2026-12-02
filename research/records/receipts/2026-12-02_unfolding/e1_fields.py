#!/usr/bin/env python3
"""The joined write's share of the written symbol by the field of a chain's line, beside her own face's and the reader's (the record §11.12).

usage: e1_fields.py PANEL PLACES [PLACES ...]

As `u3_fields.py` (which stands beside this file and whose reading of a chain this runs), on the lead's `read-place-shares` rows
`PLACE name k class joined her rho top reader`: for each field and each PLACES file, the mean share of the written symbol in the
joined write, in her own face and, where the row holds it, in the reader, and the count of places whose joined top is the written
symbol. Neither input is in the tree. Prints means and counts only.
"""
import collections
import os
import sys

src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "u3_fields.py")).read().split("tabs = []")[0]
ns = {"sys": type("S", (), {"argv": sys.argv})}
exec(src, ns)
chains, fields = ns["chains"], ns["fields"]
cols = []
for path in sys.argv[2:]:
    places = collections.defaultdict(dict)
    for line in open(path):
        f = line.rstrip("\n").split("\t")
        if f[0] == "PLACE":
            places[f[1]][int(f[2])] = (float(f[4]), float(f[5]), int(f[7]), float(f[8]) if len(f) > 8 else None)
    t = collections.defaultdict(lambda: [0, 0.0, 0.0, 0, 0.0, 0])
    for name, text in chains.items():
        if "\n" not in text:
            continue
        for k, lab in fields(text):
            if k in places[name]:
                joined, her, top, reader = places[name][k]
                c = t[lab]
                c[0] += 1; c[1] += joined; c[2] += her; c[3] += top
                if reader is not None:
                    c[4] += reader; c[5] += 1
    cols.append(t)
print(f"{'field (joined; her own face; the reader; joined top of places)':66s}" + "".join(f"  {p.split('/')[-2] + '/' + p.split('/')[-1] if '/' in p else p:>34s}" for p in sys.argv[2:]))
for lab in sorted(cols[0]):
    row = f"{lab:66s}"
    for t in cols:
        n, j, h, top, r, rn = t[lab]
        row += f"  {j/n:5.3f} {h/n:5.3f} {(f'{r/rn:5.3f}' if rn else '    -')} {top:4d}/{n:<4d}".rjust(36)
    print(row)
