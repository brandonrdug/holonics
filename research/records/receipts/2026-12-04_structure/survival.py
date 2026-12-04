#!/usr/bin/env python3
"""How long a value written into her carry circles survives along a worked chain (a ruler; the lead, December 4): from the gates dump of
read-strand-states (each site's gate γ on every circle at each tick, on 2^-30), the modulus |γ| by site, and the survival of a value
written at a site after L places, Π|γ| over the L sites after it, for the best circle and the median circle at each site. Last tick.
usage: survival.py DIR"""
import sys, numpy as np
d = sys.argv[1]
dims = dict(l.split("\t") for l in open(f"{d}/dims.tsv").read().splitlines()); C = int(dims["circles"]); ticks = int(dims["ticks"])
rows = [l.rstrip("\n").split("\t") for l in open(f"{d}/rows.tsv")]
g = np.fromfile(f"{d}/gates_{ticks-1}.i64", dtype="<i8").reshape(len(rows), 2 * C).astype(np.float64) / 2.0**30
mod = np.hypot(g[:, :C], g[:, C:])                 # [sites, circles]
r_of = np.array([int(r[0]) for r in rows])
print(f"|γ| over every site and circle: median {np.median(mod):.3f}, 90th {np.percentile(mod,90):.3f}, 99th {np.percentile(mod,99):.3f}, max {mod.max():.3f}")
best_circle = np.median(mod, axis=0)               # each circle's typical modulus over sites
print(f"circles by their median |γ|: {[round(x,3) for x in np.percentile(best_circle,[0,25,50,75,90,99,100])]} (min q25 q50 q75 q90 q99 max)")
lg = np.log(np.maximum(mod, 1e-12))
for L in (1, 2, 4, 8, 12, 16, 24):
    best, med = [], []
    for r in np.unique(r_of):
        idx = np.where(r_of == r)[0]
        if len(idx) <= L: continue
        cs = np.cumsum(lg[idx], axis=0)
        s = cs[L:] - cs[:-L]                       # log survival from site t to t+L on each circle
        best.append(s.max(axis=1)); med.append(np.median(s, axis=1))
    best = np.exp(np.concatenate(best)); med = np.exp(np.concatenate(med))
    print(f"after {L:2d} places: best circle median {np.median(best):.4f} (10th {np.percentile(best,10):.4f}); median circle {np.median(med):.2e}")
