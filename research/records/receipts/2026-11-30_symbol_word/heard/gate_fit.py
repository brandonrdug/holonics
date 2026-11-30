#!/usr/bin/env python3
"""gate_fit.py NAME=ROWS:HEARD_TSV...: is the heard rows' gate's operand present at its consumer (a host ruler; a least-squares read
fitted on the rows of even index and read on the rows of odd index).

Each HEARD_TSV is read-reach's `heard:TICK:HEAD` output with the place's own read (a list of D words on 2^-16) and the scores, read
on a state whose gate is zero (a gate the state holds is taken off first). At every place read (a passage's places past the first
32 of a row; a kind's answer places and the place after the answer) the place's best gate g* is found on a grid of zero to one
(the gate at which her code on the place's own symbol is least). A gate g = <a, r> + b is fitted to g* by least squares over the
even rows of every set together, ridge 1e-3 of the mean square, and clipped to zero and one. For each set, over its odd rows:
her code in nats a place with no term, with the fitted gate, with g* (the best a gate could do), with a gate of one; the fitted
gate's mean; and where the set is a kind, the mean share on the place's own symbol with no term, the fitted gate, and g*."""
import sys, math, collections
import numpy as np
GRID = [0.0, 0.125, 0.25, 0.5, 0.75, 1.0]
X, Y, meta = [], [], []
for arg in sys.argv[1:]:
    name, paths = arg.split('=')
    rows_path, heard_path = paths.split(':')
    rows = [l.rstrip('\n').split('\t') for l in open(rows_path)]
    for line in open(heard_path):
        f = line.rstrip('\n').split('\t'); r, place, own = int(f[0]), int(f[1]), int(f[2])
        w = rows[r][0].split(':')
        if w[0] == 'passage':
            if place < 32: continue
            sname = name + ' passage'
        else:
            ans0 = int(w[2]); text = rows[r][1].replace('\\n', '\n')
            if place < ans0 or (place < len(text) and text[place] == ' '): continue
            sname = name + ' ' + w[0] + ('' if place < len(text) else ' (the end)')
        tail = f[9:]
        g0 = next((int(x) for x in tail if ' ' not in x), 0) / 65536.0
        read = next((x for x in tail if ' ' in x), None)
        z = np.array([int(x) for x in f[5].split(' ')], dtype=np.float64) / 65536.0
        K = np.array([int(x) for x in f[6].split(' ')], dtype=np.float64) / 2.0**32
        z0 = z - g0 * K
        X.append(np.array([int(x) for x in read.split(' ')], dtype=np.float64) / 65536.0)
        meta.append((sname, r, own, z0, K))
def code(z0, K, g, own):
    s = z0 + g * K; top = s.max()
    return (top - s[own] + math.log2(np.exp2(s - top).sum())) * math.log(2)
best = []
for sname, r, own, z0, K in meta:
    c = [code(z0, K, g, own) for g in GRID]; best.append(GRID[int(np.argmin(c))])
X = np.array(X); y = np.array(best)
even = np.array([m[1] % 2 == 0 for m in meta])
A = np.hstack([X, np.ones((len(X), 1))])
At = A[even]; lam = 1e-3 * (At * At).mean() * At.shape[0]
w = np.linalg.solve(At.T @ At + lam * np.eye(A.shape[1]), At.T @ y[even])
fit = np.clip(A @ w, 0.0, 1.0)
print(f"places={len(X)} fitted on {int(even.sum())}, read on {int((~even).sum())}; the fitted gate's slopes: rms {np.sqrt((w[:-1]**2).mean()):.4f}, largest {np.abs(w[:-1]).max():.4f}, bias {w[-1]:+.4f}; fit's share of g*'s variance on the read half {1 - ((fit - y)[~even]**2).sum() / ((y - y[even].mean())[~even]**2).sum():.3f}")
acc = collections.OrderedDict()
for i, (sname, r, own, z0, K) in enumerate(meta):
    if even[i]: continue
    a = acc.setdefault(sname, [0, np.zeros(4), 0.0, 0.0, np.zeros(3)])
    a[0] += 1; a[1] += [code(z0, K, 0.0, own), code(z0, K, fit[i], own), code(z0, K, y[i], own), code(z0, K, 1.0, own)]
    a[2] += fit[i]; a[3] += y[i]
    a[4] += [math.exp(-code(z0, K, 0.0, own)), math.exp(-code(z0, K, fit[i], own)), math.exp(-code(z0, K, y[i], own))]
print("# set, places read | nats a place: no term / fitted gate / best gate / gate of one | the fitted gate's mean, the best gate's mean | own symbol's share: no term / fitted / best")
for sname, (n, c, gm, ym, p) in acc.items():
    print(f"{sname:34s} {n:6d} | " + ' / '.join(f"{x / n:.3f}" for x in c) + f" | {gm / n:.3f} {ym / n:.3f} | " + ' / '.join(f"{x / n:.3f}" for x in p))
