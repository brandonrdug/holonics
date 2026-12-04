#!/usr/bin/env python3
"""Does settling name the middle digits (a ruler; the lead, December 4): her read after each of 8 applications of line L's step-74
constitution (no training) at every answer place of 1,500 products (one row a place, the answer before it given) `a * b` (a of 3 to 5 digits, b of 2 to 9), the reference answer read
whole. A ridge readout of the digit that stands at the place (ten outputs), fitted on even rows and read on odd rows, from the read at
each tick, by the place's distance from the units: is a digit that waits on a carry chain two or more places deep named better at the
settled state than at the fourth tick she writes from? usage: settle_digits.py DIR [DIM]: DIM leading directions of the read (default all 224)"""
import sys, numpy as np
d = sys.argv[1]
rows = [l.rstrip("\n").split("\t") for l in open(f"{d}/rows.tsv")]
T = int(dict(l.split("\t") for l in open(f"{d}/dims.tsv").read().splitlines())["ticks"])
X = [np.fromfile(f"{d}/open_{t}.i32", dtype="<i4").reshape(len(rows), 224).astype(float) / 2**16 for t in range(T)]
table = [l.rstrip("\n").split("\t") for l in open("prod_places.tsv")]
pick, dig, dep, odd = [], [], [], []
for i, r in enumerate(rows):
    ri, place = int(r[0]), int(r[2]); lab, known, nxt = table[ri]
    if place != len(known): continue                                  # the open place: the one that writes the answer's next digit
    q, pre = known.split(" = "); a, b = q.split(" * "); ans = str(int(a) * int(b)); k = len(pre)
    pick.append(i); dig.append(int(nxt)); dep.append(len(ans) - 1 - k); odd.append(int(lab.split(":")[2]) % 2)
pick, dig, dep, odd = map(np.array, (pick, dig, dep, odd))
Y = (dig[:, None] == np.arange(10)[None, :]).astype(float)
DIM = int(sys.argv[2]) if len(sys.argv) > 2 else 224
def acc(F, m):
    tr, te = m & (odd == 0), m & (odd == 1)
    mu, sd = F[tr].mean(0), F[tr].std(0) + 1e-9; Z = (F - mu) / sd
    if DIM < Z.shape[1]:                                               # the leading directions of the fit rows, so a weight has ten rows
        _, _, Vt = np.linalg.svd(Z[tr], full_matrices=False); Z = Z @ Vt[:DIM].T
    Z = np.hstack([Z, np.ones((len(F), 1))])
    W = np.linalg.solve(Z[tr].T @ Z[tr] + 10 * np.eye(Z.shape[1]), Z[tr].T @ Y[tr]); return ((Z[te] @ W).argmax(1) == dig[te]).mean(), tr.sum()
print(f"answer places {len(pick)}; readout of the digit at the place, held half, by the tick read")
print("place from units  fit rows  " + "  ".join(f"tick {t+1}" for t in range(T)))
for p in range(0, 6):
    m = dep == p
    if m.sum() < 400: continue
    res = [acc(X[t][pick], m) for t in range(T)]
    print(f"{p:16d}  {res[0][1]:8d}  " + "  ".join(f"{a:6.3f}" for a, _ in res))
