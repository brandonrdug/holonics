#!/usr/bin/env python3
"""What her state holds of the answer's length at the answer's first place (a ruler; the lead, December 4): her read after each tick at
the first answer place of each fitted sum `a + b = v` (read-strand-states' open_{tick}.i32, on 2^-16), a ridge readout of the answer's
length (one, two or three places) fitted on even rows and read on odd, as accuracy against the majority class and against shuffled labels;
beside it the same for the answer's first digit. usage: length_presence.py DIR TABLE"""
import sys, numpy as np
d, tab = sys.argv[1], sys.argv[2]
rows = [l.split("\t") for l in open(f"{d}/rows.tsv").read().splitlines()]
dims = dict(l.split("\t") for l in open(f"{d}/dims.tsv").read().splitlines()); D = int(dims["read"]); ticks = int(dims["ticks"])
table = [l.rstrip("\n").split("\t") for l in open(tab)]
r_of = np.array([int(r[0]) for r in rows]); t_of = np.array([int(r[2]) for r in rows])
first = {}
for i, (r, t) in enumerate(zip(r_of, t_of)):
    k, n = table[r][1], table[r][2]; v0 = (k + n).index(" = ") + 3
    if t == v0: first[r] = i
R = sorted(first); idx = np.array([first[r] for r in R])
length = np.array([len((table[r][1] + table[r][2]).split(" = ")[1]) for r in R]); lead = np.array([int((table[r][1] + table[r][2]).split(" = ")[1][0]) for r in R])
def fit_read(X, y, classes, lam=10.0, shuffle=False):
    rng = np.random.default_rng(0); y = rng.permutation(y) if shuffle else y
    tr, te = np.arange(len(y)) % 2 == 0, np.arange(len(y)) % 2 == 1
    mu, sd = X[tr].mean(0), X[tr].std(0) + 1e-9; Z = (X - mu) / sd; Z = np.hstack([Z, np.ones((len(Z), 1))])
    Y = (y[:, None] == np.array(classes)[None, :]).astype(float)
    W = np.linalg.solve(Z[tr].T @ Z[tr] + lam * np.eye(Z.shape[1]), Z[tr].T @ Y[tr])
    pred = np.array(classes)[(Z[te] @ W).argmax(1)]
    return (pred == y[te]).mean()
print(f"{d}: {len(R)} sums; answer lengths {dict(zip(*np.unique(length, return_counts=True)))}; majority {np.bincount(length).max() / len(length):.3f}")
for tick in range(ticks):
    X = np.fromfile(f"{d}/open_{tick}.i32", dtype="<i4").reshape(len(rows), D)[idx].astype(float) / 2**16
    print(f"tick {tick}: length read {fit_read(X, length, [1, 2, 3]):.3f} (shuffled {fit_read(X, length, [1, 2, 3], shuffle=True):.3f}); first digit read {fit_read(X, lead, list(range(10))):.3f} (shuffled {fit_read(X, lead, list(range(10)), shuffle=True):.3f})")
