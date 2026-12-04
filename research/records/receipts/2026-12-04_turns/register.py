#!/usr/bin/env python3
"""How long her state holds the register a row is written in (a ruler; the lead, December 4): her read after the last tick at every
place of the store's held rows (seven slices), a ridge readout of the row's slice fitted on rows of even index and read on odd rows,
by the place's distance from the row's start; beside it the same readout from the place's own symbol and the three before it (what a
read of the last letters alone could tell), so the excess is what her state holds beyond the letters at hand. usage: register.py DIR"""
import sys, numpy as np
d = sys.argv[1]
rows = [l.split("\t") for l in open(f"{d}/rows.tsv").read().splitlines()]
X = np.fromfile(f"{d}/open_3.i32", dtype="<i4").reshape(len(rows), 224).astype(float) / 2**16
r_of = np.array([int(r[0]) for r in rows]); t_of = np.array([int(r[2]) for r in rows]); g = [r[1] for r in rows]
cls = np.array([int(r[3]) for r in rows])
slices = sorted(set(x.split(":")[1] for x in g)); y = np.array([slices.index(x.split(":")[1]) for x in g])
odd = r_of % 2 == 1
def acc(F, mask):
    tr, te = mask & ~odd, mask & odd
    mu, sd = F[tr].mean(0), F[tr].std(0) + 1e-9; Z = np.hstack([(F - mu) / sd, np.ones((len(F), 1))])
    Y = (y[:, None] == np.arange(len(slices))[None, :]).astype(float)
    W = np.linalg.solve(Z[tr].T @ Z[tr] + 10 * np.eye(Z.shape[1]), Z[tr].T @ Y[tr])
    return ((Z[te] @ W).argmax(1) == y[te]).mean()
# letters at hand: one-hot of the place's symbol and the three before it (classes under 128)
H = np.zeros((len(rows), 4 * 128))
for i in range(len(rows)):
    for k in range(4):
        j = i - k
        if j >= 0 and r_of[j] == r_of[i] and cls[j] < 128: H[i, k * 128 + cls[j]] = 1
print(f"{d}: {len(set(r_of))} rows, slices {slices}, chance {np.bincount(y).max() / len(y):.3f}")
for lo, hi in ((1, 4), (4, 8), (8, 16), (16, 32), (32, 64), (64, 128), (128, 200)):
    m = (t_of >= lo) & (t_of < hi)
    print(f"  places {lo:3d}-{hi - 1:3d}: her read {acc(X, m):.3f}   the four letters at hand {acc(H, m):.3f}   (places {m.sum()})")
