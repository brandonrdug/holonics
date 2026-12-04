#!/usr/bin/env python3
"""Premise of a slow store (a ruler; the lead, December 4): what a circle that holds |γ| a place, driven linearly by her read, would
hold of the row's register. Her read after the last tick at every place of the store's 604 held rows (sread_L74), run through
Q_t = λ Q_{t-1} + (1 - λ) r_t along each row (a leaky integrator with unit gain, as κ = N₀d/(1+d) gives), then the same ridge readout
of the row's slice as register.py, fitted on even rows and read on odd rows, by the place's distance from the row's start. λ = 0 is her
read itself. Also λ with only 64 complex circles' worth: a random 128-row chart of her read before the integrator. usage: slow_premise.py DIR"""
import sys, numpy as np
d = sys.argv[1]
rows = [l.split("\t") for l in open(f"{d}/rows.tsv").read().splitlines()]
X = np.fromfile(f"{d}/open_3.i32", dtype="<i4").reshape(len(rows), 224).astype(float) / 2**16
r_of = np.array([int(r[0]) for r in rows]); t_of = np.array([int(r[2]) for r in rows]); g = [r[1] for r in rows]
slices = sorted(set(x.split(":")[1] for x in g)); y = np.array([slices.index(x.split(":")[1]) for x in g])
odd = r_of % 2 == 1
def acc(F, mask):
    tr, te = mask & ~odd, mask & odd
    mu, sd = F[tr].mean(0), F[tr].std(0) + 1e-9; Z = np.hstack([(F - mu) / sd, np.ones((len(F), 1))])
    Y = (y[:, None] == np.arange(len(slices))[None, :]).astype(float)
    W = np.linalg.solve(Z[tr].T @ Z[tr] + 10 * np.eye(Z.shape[1]), Z[tr].T @ Y[tr])
    return ((Z[te] @ W).argmax(1) == y[te]).mean()
def leak(F, lam):
    Q = np.zeros_like(F); prev = None
    for i in range(len(F)):
        if i == 0 or r_of[i] != r_of[i - 1]: q = (1 - lam) * F[i] if lam < 1 else F[i]
        else: q = lam * Q[i - 1] + (1 - lam) * F[i]
        Q[i] = q
    return Q
def mean(F):
    Q = np.zeros_like(F); s = np.zeros(F.shape[1]); n = 0
    for i in range(len(F)):
        if i == 0 or r_of[i] != r_of[i - 1]: s[:] = 0; n = 0
        s += F[i]; n += 1; Q[i] = s / n
    return Q
rng = np.random.default_rng(7); P = rng.standard_normal((224, 128)) / np.sqrt(224)
bands = ((1, 4), (8, 16), (16, 32), (32, 64), (64, 128), (128, 200))
print(f"{len(set(r_of))} rows, chance {np.bincount(y).max() / len(y):.3f}; columns: places " + " ".join(f"{a}-{b-1}" for a, b in bands))
for name, F in [("read itself", X)] + [(f"leak λ={lam}", leak(X, lam)) for lam in (0.7, 0.9, 0.97, 0.99)] + [("running mean", mean(X))] \
        + [(f"128-row chart, λ={lam}", leak(X @ P, lam)) for lam in (0.97, 0.99)] + [("read + chart λ=0.99", np.hstack([X, leak(X @ P, 0.99)]))]:
    print(f"{name:24s} " + " ".join(f"{acc(F, (t_of >= a) & (t_of < b)):.3f}" for a, b in bands), flush=True)
