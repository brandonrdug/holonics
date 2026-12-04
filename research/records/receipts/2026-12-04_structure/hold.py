#!/usr/bin/env python3
"""How long her pumped carry circles can hold a value (a ruler; the lead, December 4): from read-strand-states' gates and pump dumps, each
site's move on a circle, Q -> γQ + η conj(Q), a real-linear map of the plane whose largest singular value is |γ| + |η| (the hold along
the locked axis) and smallest ||γ| − |η|| (across it). For the content-gated circles (all but the bank's 30 clocks), the best hold at each
site, and the best survival along L places, Π(|γ| + |η|) on one circle. Last tick. usage: hold.py DIR"""
import sys, numpy as np
d = sys.argv[1]; C = 544; ticks = 4
rows = [l.split("\t") for l in open(f"{d}/rows.tsv").read().splitlines()]
g = np.fromfile(f"{d}/gates_{ticks-1}.i64", dtype="<i8").reshape(len(rows), 2*C).astype(float)/2**30
e = np.fromfile(f"{d}/pumps_{ticks-1}.i64", dtype="<i8").reshape(len(rows), 2*C).astype(float)/2**30
mg = np.hypot(g[:, :C], g[:, C:]); me = np.hypot(e[:, :C], e[:, C:]); hold = mg + me
clocks = np.median(mg, 0) > 0.99
print(f"{d}: clocks {clocks.sum()}, their |η| max {me[:, clocks].max():.4f}")
gh = hold[:, ~clocks]; ge = me[:, ~clocks]; gm = mg[:, ~clocks]
print(f"gated circles: |γ| median {np.median(gm):.3f}; |η| median {np.median(ge):.3f}, 90th {np.percentile(ge,90):.3f}, max {ge.max():.3f}; hold |γ|+|η| median {np.median(gh):.3f}, 99th {np.percentile(gh,99):.3f}, max {gh.max():.3f}")
print(f"best hold at a site (over gated circles): median {np.median(gh.max(1)):.3f}, 10th {np.percentile(gh.max(1),10):.3f}, 90th {np.percentile(gh.max(1),90):.3f}")
r_of = np.array([int(r[0]) for r in rows]); lg = np.log(np.maximum(gh, 1e-12))
out = []
for L in (2, 4, 8, 12):
    best = []
    for r in np.unique(r_of):
        idx = np.where(r_of == r)[0]
        if len(idx) <= L: continue
        cs = np.cumsum(lg[idx], 0); best.append((cs[L:] - cs[:-L]).max(1))
    b = np.exp(np.concatenate(best)); out.append(f"L={L}: {np.median(b):.3f}")
print("best one-circle survival along L places, median over sites: " + ", ".join(out))
