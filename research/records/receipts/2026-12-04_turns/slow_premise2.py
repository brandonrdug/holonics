#!/usr/bin/env python3
"""Premise of a slow store, nonlinear charge (a ruler; the lead, December 4): the register as accumulated evidence. A per-place readout of
the slice (ridge on her read, fitted on even rows at every place) gives each place a score per slice; the store holds the running sum,
along the row, of a nonlinear charge of those scores (their log-softmax: each place's log-evidence per register, as a sequential test
accumulates it), leaking λ a place; the slice named is the largest held sum. Read on odd rows by distance from the row's start. Beside it,
the bag of symbols (each symbol's running count, ridge readout) and the same accumulation of the four letters at hand. usage: DIR"""
import sys, numpy as np
d = sys.argv[1]
rows = [l.split("\t") for l in open(f"{d}/rows.tsv").read().splitlines()]
X = np.fromfile(f"{d}/open_3.i32", dtype="<i4").reshape(len(rows), 224).astype(float) / 2**16
r_of = np.array([int(r[0]) for r in rows]); t_of = np.array([int(r[2]) for r in rows]); g = [r[1] for r in rows]
cls = np.array([int(r[3]) for r in rows])
slices = sorted(set(x.split(":")[1] for x in g)); y = np.array([slices.index(x.split(":")[1]) for x in g]); S = len(slices)
odd = r_of % 2 == 1; Y = (y[:, None] == np.arange(S)[None, :]).astype(float)
def ridge_scores(F, lam=10):
    tr = ~odd; mu, sd = F[tr].mean(0), F[tr].std(0) + 1e-9; Z = np.hstack([(F - mu) / sd, np.ones((len(F), 1))])
    W = np.linalg.solve(Z[tr].T @ Z[tr] + lam * np.eye(Z.shape[1]), Z[tr].T @ Y[tr]); return Z @ W
def logsoftmax(s, beta):
    z = beta * s; z = z - z.max(1, keepdims=True); return z - np.log(np.exp(z).sum(1, keepdims=True))
def accumulate(E, lam):
    Q = np.zeros_like(E)
    for i in range(len(E)):
        Q[i] = E[i] if (i == 0 or r_of[i] != r_of[i - 1]) else lam * Q[i - 1] + E[i]
    return Q
bands = ((1, 4), (8, 16), (16, 32), (32, 64), (64, 128), (128, 200))
def show(name, Q):
    print(f"{name:34s} " + " ".join(f"{(Q[odd & (t_of >= a) & (t_of < b)].argmax(1) == y[odd & (t_of >= a) & (t_of < b)]).mean():.3f}" for a, b in bands), flush=True)
print(f"{len(set(r_of))} rows, chance {np.bincount(y).max() / len(y):.3f}; places " + " ".join(f"{a}-{b-1}" for a, b in bands))
s = ridge_scores(X); show("per-place readout alone", s)
for beta in (2, 8):
    for lam in (0.97, 0.99, 1.0):
        show(f"her read, log-evidence β={beta} λ={lam}", accumulate(logsoftmax(s, beta), lam))
show("her read, linear scores summed λ=1", accumulate(s, 1.0))
H = np.zeros((len(rows), 4 * 128))
for i in range(len(rows)):
    for k in range(4):
        j = i - k
        if j >= 0 and r_of[j] == r_of[i] and cls[j] < 128: H[i, k * 128 + cls[j]] = 1
sh = ridge_scores(H)
show("four letters, log-evidence β=8 λ=1", accumulate(logsoftmax(sh, 8), 1.0))
B = np.zeros((len(rows), 128))
for i in range(len(rows)):
    if i > 0 and r_of[i] == r_of[i - 1]: B[i] = B[i - 1]
    if cls[i] < 128: B[i, cls[i]] += 1
B = B / np.maximum(B.sum(1, keepdims=True), 1)
show("bag of symbols (frequencies), ridge", ridge_scores(B))
