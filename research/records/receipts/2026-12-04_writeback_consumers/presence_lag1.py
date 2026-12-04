#!/usr/bin/env python3
"""presence.py's lag-one read without torch (a ruler, floats; arm B′'s step-3 stop on the PC, which holds numpy and no torch): for each
figure of digits that closes (value v), her read r̂ at the first place of the figure one later in the same record; a softmax read of
v mod q (q = 7, 9, 11, 13) fitted on records of even index and read on odd, the objective presence.py's (mean cross-entropy plus
1e-2 Σ W², the bias free), minimized to its optimum by L-BFGS here where presence.py runs torch's for 200 iterations. Prints each ring's
share of the value's spread, unrounded, and their mean. usage: presence_lag1.py RING_PARTS..."""
import collections, math, sys
import numpy as np
RINGS = [7, 9, 11, 13]
recs = collections.defaultdict(list)
for path in sys.argv[1:]:
    for line in open(path):
        w = line.rstrip("\n").split("\t")
        cls = [int(c) for c in w[5].split()]
        recs[w[0]].append((int(w[2]), cls, np.array(w[7].split(), dtype=np.float64) / 65536.0))
labs = sorted(recs)
L = 1
X, Y, H = [], [], []
for li, lab in enumerate(labs):
    figs = sorted(recs[lab], key=lambda f: f[0])
    for k, (first, cls, r) in enumerate(figs):
        if not cls or not all(20 <= c <= 29 for c in cls) or k + L >= len(figs):
            continue
        v = int("".join(str(c - 20) for c in cls))
        X.append(figs[k + L][2]); Y.append([v % q for q in RINGS]); H.append(li % 2)
X = np.array(X); Y = np.array(Y); H = np.array(H)
fit, held = H == 0, H == 1

def objective(theta, Xf, yf, q, d):
    W = theta[: d * q].reshape(d, q); b = theta[d * q:]
    z = Xf @ W + b
    z -= z.max(1, keepdims=True)
    lse = np.log(np.exp(z).sum(1))
    n = len(yf)
    loss = (lse - z[np.arange(n), yf]).mean() + 1e-2 * (W ** 2).sum()
    p = np.exp(z - lse[:, None]); p[np.arange(n), yf] -= 1; p /= n
    return loss, np.concatenate([(Xf.T @ p + 2e-2 * W).ravel(), p.sum(0)])

def lbfgs(f, x, m=20, iters=1000, tol=1e-7):
    fx, g = f(x); S, Yv = [], []
    for _ in range(iters):
        if np.abs(g).max() < tol:
            break
        qv = g.copy(); al = []
        for s, y in reversed(list(zip(S, Yv))):
            a = s @ qv / (y @ s); al.append(a); qv -= a * y
        if S:
            qv *= (S[-1] @ Yv[-1]) / (Yv[-1] @ Yv[-1])
        for (s, y), a in zip(zip(S, Yv), reversed(al)):
            qv += (a - y @ qv / (y @ s)) * s
        dirn = -qv; t = 1.0
        while True:
            fn, gn = f(x + t * dirn)
            if fn <= fx + 1e-4 * t * (g @ dirn) or t < 1e-10:
                break
            t *= 0.5
        if t < 1e-10:
            break  # no step decreases the objective at the floats' grain: the optimum, to that grain
        s = t * dirn; y = gn - g
        if y @ s > 1e-18:
            S.append(s); Yv.append(y)
            if len(S) > m:
                S.pop(0); Yv.pop(0)
        x, fx, g = x + s, fn, gn
    return x

shares = []
d = X.shape[1]
for ri, q in enumerate(RINGS):
    y = Y[:, ri]
    prior = np.bincount(y[fit], minlength=q).astype(np.float64) + 1
    prior /= prior.sum()
    h0 = -np.log2(prior[y[held]]).mean()
    theta = np.concatenate([np.zeros(d * q), np.log(prior)])
    theta = lbfgs(lambda t: objective(t, X[fit], y[fit], q, d), theta)
    W = theta[: d * q].reshape(d, q); b = theta[d * q:]
    z = X[held] @ W + b
    z -= z.max(1, keepdims=True)
    lp = z - np.log(np.exp(z).sum(1))[:, None]
    read = -(lp[np.arange(held.sum()), y[held]] / math.log(2)).mean()
    shares.append(1 - read / h0)
print(f"LAG1 figures={len(Y)} shares=" + ",".join(f"{v:.4f}" for v in shares) + f" mean={sum(shares) / len(shares):.4f}", flush=True)
