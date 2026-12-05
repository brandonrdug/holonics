#!/usr/bin/env python3
"""The observatory's first reading (a ruler, floats; the lead, December 5). Her read after the last tick and her 544 circles' gates at
every place of the panel (every kind she reads; her prose writes and their references), line L's step 74.
1. Where each kind sits: each kind's centre of her read (places 16 on, where a passage has begun), its spread, and the distances between
   centres, in units of the mean within-kind spread; a kind's places named by the nearest centre (fitted on even rows, read on odd).
2. Organs: each circle's hold |γ| averaged by kind; circles grouped by the shape of that profile across kinds (k-means on the z-scored
   profiles), each group's kinds of strongest and weakest hold.
3. Her writing as motion: along her own written places and along the reference's, which kind's centre her read is nearest at each
   place, her read's step between places (speed), and its distance from where the prompt's own places sat.
usage: geometry.py DIR"""
import sys, collections, numpy as np
d = sys.argv[1]
rows = [l.rstrip("\n").split("\t") for l in open(f"{d}/rows.tsv")]
R = np.fromfile(f"{d}/open_3.i32", dtype="<i4").reshape(len(rows), 224).astype(np.float32) / 2**16
lab = [r[1] for r in rows]; place = np.array([int(r[2]) for r in rows]); ri = np.array([int(r[0]) for r in rows])
kind = np.array([("write" if l.startswith("write:") else "ref" if l.startswith("ref:") else l.split(":")[1]) for l in lab])
panel = [l.rstrip("\n").split("\t") for l in open("panel.tsv")]
kinds = ["books", "web", "science", "theory", "logic", "code", "wikidata", "dialogue", "acts", "harness", "raster", "wave"]
odd = ri % 2 == 1
base = np.isin(kind, kinds) & (place >= 16)
mu = R[base].mean(0); sd = R[base].std(0) + 1e-6; Z = (R - mu) / sd
cent = {k: Z[base & (kind == k) & ~odd].mean(0) for k in kinds}
spread = np.mean([np.sqrt(((Z[base & (kind == k)] - cent[k]) ** 2).sum(1)).mean() for k in kinds])
print(f"1. where each kind sits (her read, last tick, places 16 on; distances in units of the mean within-kind spread {spread:.2f})")
C = np.array([cent[k] for k in kinds])
D = np.sqrt(((C[:, None] - C[None]) ** 2).sum(-1)) / spread
print("          " + " ".join(f"{k[:7]:>7s}" for k in kinds))
for i, k in enumerate(kinds): print(f"{k:9s} " + " ".join(f"{D[i, j]:7.2f}" for j in range(len(kinds))))
def nearest(X): return np.argmin(((X[:, None, :] - C[None]) ** 2).sum(-1), 1)
m = base & odd; got = nearest(Z[m]); truth = np.array([kinds.index(k) for k in kind[m]])
print("a held place named by its nearest centre: " + ", ".join(f"{k} {np.mean(got[truth == i] == i):.2f}" for i, k in enumerate(kinds) if (truth == i).any()))
# 2. organs
G = np.fromfile(f"{d}/gates_3.i64", dtype="<i8").reshape(len(rows), 2 * 544).astype(np.float32) / 2**30
hold = np.hypot(G[:, :544], G[:, 544:])
prof = np.array([hold[base & (kind == k)].mean(0) for k in kinds]).T            # circles x kinds
clocks = np.median(hold, 0) > 0.99; P = prof[~clocks]
Zp = (P - P.mean(1, keepdims=True)) / (P.std(1, keepdims=True) + 1e-9)
rng = np.random.default_rng(3); K = 8; cen = Zp[rng.choice(len(Zp), K, replace=False)]
for _ in range(50):
    a = np.argmin(((Zp[:, None] - cen[None]) ** 2).sum(-1), 1); cen = np.array([Zp[a == j].mean(0) if (a == j).any() else cen[j] for j in range(K)])
print(f"\n2. organs: the 530 gated circles grouped by how their hold |γ| varies across kinds (k-means, {K} groups; {clocks.sum()} clocks apart)")
spread_by = P.max(1) - P.min(1)
print(f"   a circle's hold across kinds: largest minus smallest, median {np.median(spread_by):.3f}, 90th {np.percentile(spread_by, 90):.3f}, max {spread_by.max():.3f}")
for j in range(K):
    mem = a == j
    if not mem.any(): continue
    mp = P[mem].mean(0); order = np.argsort(-mp)
    print(f"   group {j}: {mem.sum():3d} circles, hold {mp.mean():.3f}; strongest on {kinds[order[0]]} {mp[order[0]]:.3f}, {kinds[order[1]]} {mp[order[1]]:.3f}; weakest on {kinds[order[-1]]} {mp[order[-1]]:.3f}")
# 3. writing as motion
print("\n3. her writing as motion: at each written place, the kind whose centre her read is nearest (share of the 200 rows), her speed (step between places, z units), and distance from the prompt's own last place")
for who in ("write", "ref"):
    sel = kind == who; out = collections.defaultdict(list)
    for r in np.unique(ri[sel]):
        idx = np.where(ri == r)[0]; p0 = len(panel[r][1][4:]) // 2 + 1 - 64     # prompt length in octets (the row is the prompt and 64 written)
        idx = idx[np.argsort(place[idx])]
        L = len(idx); pl = L - 64                                                # the prompt's places
        if pl < 2: continue
        zr = Z[idx]; nk = nearest(zr); home = zr[pl - 1]
        for t in range(pl, L):
            out[(t - pl) // 8].append((nk[t], np.sqrt(((zr[t] - zr[t - 1]) ** 2).sum()), np.sqrt(((zr[t] - home) ** 2).sum())))
        out["prompt"].extend((nk[t], 0, 0) for t in range(pl))
    print(f" {who} (her own written places)" if who == "write" else " ref (the reference's places after the same prompt)")
    for b in ["prompt"] + list(range(8)):
        v = out[b]; ks = collections.Counter(x[0] for x in v); n = len(v)
        top = ", ".join(f"{kinds[k]} {c / n:.2f}" for k, c in ks.most_common(4))
        extra = "" if b == "prompt" else f"   speed {np.mean([x[1] for x in v]):5.2f}  from the prompt's end {np.mean([x[2] for x in v]):5.2f}"
        print(f"   {'the prompt' if b == 'prompt' else f'places {b*8:2d}-{b*8+7:2d}'}: nearest {top}{extra}")
