#!/usr/bin/env python3
"""The composed kernel, read (a ruler on her own quantities; the lead, December 5): for each written place P (one comparison a row), the
covector her reverse returns to every known site s at each tick (read-strand-tension known: integers on 2^-24, 224 a site). A site's
reach from P is the sum of its covector's magnitudes, an integer. For each target: the distance back within which half and nine tenths
of the returned magnitude lands, the share landing in the prompt, and its profile over distance whole. usage: kernel.py DIR"""
import sys, collections, numpy as np
d = sys.argv[1]
rows = [l.rstrip("\n").split("\t") for l in open(f"{d}/known_rows.tsv")]
lam = np.fromfile(f"{d}/known_lambda.i64", dtype="<i8").reshape(len(rows), 224)
mag = np.abs(lam).sum(1)                                   # her integers, summed
recs = {r.split("\t")[0]: r.rstrip("\n").split("\t") for r in open(f"{d}/records.tsv")}
by = collections.defaultdict(dict)
for (lab, place, tick, cls), m in zip(rows, mag):
    by[(lab, int(tick))][int(place)] = int(m)
out = collections.defaultdict(list)
for (lab, tick), sites in sorted(by.items()):
    who, _, kind, doc, s, k = lab.split(":"); P = int(recs[lab][1]) + int(k) if lab in recs else None
    P = max(sites) + 1 if P is None else P
    prompt_end = int(recs[lab][1]) if lab in recs else None
    back = sorted(((P - p, m) for p, m in sites.items() if p < P))
    tot = sum(m for _, m in back)
    if tot == 0: continue
    c = 0; half = nine = None
    for dist, m in back:
        c += m
        if half is None and c >= tot / 2: half = dist
        if nine is None and c >= tot * 0.9: nine = dist
    inprompt = sum(m for p, m in sites.items() if p < (prompt_end or 0)) / tot
    out[(who, tick)].append((lab, int(k), half, nine, inprompt, back))
for tick in sorted({t for _, t in out}):
    print(f"tick {tick} (the covector {'returned through all four ticks, at her encoding' if tick == 0 else 'at the last tick'})")
    for who in ("write", "ref"):
        v = out[(who, tick)]
        for k in (4, 16, 32, 56):
            w = [x for x in v if x[1] == k]
            halves = sorted(x[2] for x in w); nines = sorted(x[3] for x in w)
            if not w: continue
            print(f"  {who:5s} written place {k:2d}: half within {halves}   nine tenths within {nines[len(nines)//2]} (median of {len(w)})   in the prompt {np.median([x[4] for x in w]):.2f}")
print("\nwhole profiles at tick 0, one row (her write, place 32): magnitude by distance back 1..40, as a share of the total, in thousandths")
for who in ("write", "ref"):
    x = [x for x in out[(who, 0)] if x[1] == 32][0]; tot = sum(m for _, m in x[5]); prof = dict(x[5])
    print(f"  {who:5s} {x[0][:40]:40s} " + " ".join(f"{1000 * prof.get(dd, 0) // tot:3d}" for dd in range(1, 41)))
