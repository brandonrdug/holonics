#!/usr/bin/env python3
"""mix_gate.py NAME=ROWS:HEARD_TSV...: the heard head's shares joined to her face as a second face under one budget of mass
(a host ruler; no state is changed, and the state's own term is taken off first).

The term as built adds the heard symbols' rows to the place's lift, so a heard symbol reaches every symbol its row pairs with
(a letter's row gives its capital 13.7 of its own 24 bits). Here the head's shares are read as a face of their own,
`pi[u] = sum of the head's shares on the sites that hold u`, and the place's unit of mass is split between the two faces:

    p(a) = (1 - g) p_her(a) + g pi[a],        code = -ln p(written)

so a heard symbol reaches itself alone, the cost of a gate at a place where the head hears another symbol is bounded by
-ln(1 - g), and the gate's covector is -(pi[own] - p_her[own]) / p(own). For each set of places the ruler prints her code and
the written symbol's mean share at fixed gates, with the place's best gate of the grid, and the head's mass the list holds. With
the place's own read in the table (a column of D words) it also fits `g = 1 / (1 + exp(-(a.r + b)))` on her code on the rows of
even index, on the passage's places and the shown practice rows' answer places at an equal total weight, and reads the rows of odd
index; the kinds held from her (lowercase under every move, the reversal on capitals) are in no fit, and all their rows are read."""
import sys, math, collections
import numpy as np
GRID = [0.0, 0.05, 0.1, 0.25, 0.5, 0.75, 0.9, 1.0]
P, Q, RD, meta, mass = [], [], [], [], []
for arg in sys.argv[1:]:
    name, paths = arg.split('='); rows_path, heard_path = paths.split(':')
    rows = [l.rstrip('\n').split('\t') for l in open(rows_path)]
    for line in open(heard_path):
        f = line.rstrip('\n').split('\t'); r, place, own = int(f[0]), int(f[1]), int(f[2])
        w = rows[r][0].split(':')
        if w[0] == 'passage':
            if place < 32: continue
            sname = 'passage'
        else:
            ans0 = int(w[2]); text = rows[r][1].replace('\\n', '\n')
            if place < ans0 or (place < len(text) and text[place] == ' '): continue
            sname = w[0] + ('' if place < len(text) else ' (the end)')
        g0 = next((int(x) for x in f[9:] if ' ' not in x), 0) / 65536.0
        z = np.array([int(x) for x in f[5].split(' ')], dtype=np.float64) / 65536.0
        K = np.array([int(x) for x in f[6].split(' ')], dtype=np.float64) / 2.0**32
        z0 = z - g0 * K; e = np.exp2(z0 - z0.max())
        tot = 0.0; q = 0.0
        for s in f[4].split(' '):
            if s:
                j, c, p = s.split(':'); tot += int(p) / 2.0**63
                if int(c) == own: q += int(p) / 2.0**63
        P.append(e[own] / e.sum()); Q.append(q); mass.append(tot); meta.append((sname, r))
        read = next((x for x in f[9:] if ' ' in x), None)
        if read is not None:
            RD.append(np.array([int(x) for x in read.split(' ')], dtype=np.float64) / 65536.0)
P = np.array(P); Q = np.array(Q); N = len(P); even = np.array([m[1] % 2 == 0 for m in meta]); names = [m[0] for m in meta]
tiny = 2.0**-40
code = lambda g: -np.log(np.maximum((1 - g) * P + g * Q, tiny))
grid = np.stack([code(g) for g in GRID]); best = grid.min(axis=0)
print(f"places={N}; the head's mass in the list: mean {np.mean(mass):.4f}, least {np.min(mass):.4f}")
print("# set, places | her code in nats (the written symbol's mean share) at a gate of " + ', '.join(f"{g:g}" for g in GRID) + " | the place's best gate | the head's share on the written symbol")
order = list(collections.OrderedDict.fromkeys(names))
for k in order:
    sel = np.array([n == k for n in names])
    cells = ' '.join(f"{grid[i][sel].mean():.3f} ({((1 - g) * P[sel] + g * Q[sel]).mean():.3f})" for i, g in enumerate(GRID))
    print(f"{k:30s} {int(sel.sum()):5d} | {cells} | {best[sel].mean():.3f} | {Q[sel].mean():.3f}")
if len(RD) == N:
    A = np.array(RD); mu = A[even].mean(axis=0); sd = A[even].std(axis=0) + 1e-9; A = np.hstack([(A - mu) / sd, np.ones((N, 1))])
    pas = np.array([n == 'passage' for n in names])
    held = np.array([('lowercase' in n) or n.startswith('reverse-capitals') for n in names])       # kinds held from her: no fit meets them
    for mix, weight in (('the passage alone', pas.astype(float)), ('the passage and the shown practice rows, equal weight', np.where(pas, 1.0, pas.sum() / max(1, (~pas & ~held).sum())) * ~held)):
        if weight[even].sum() == 0: continue
        w = np.zeros(A.shape[1]); w[-1] = -2.0; m = np.zeros_like(w); v = np.zeros_like(w); wt = weight * even; wt = wt / wt.sum()
        for step in range(1, 3001):
            g = 1.0 / (1.0 + np.exp(-(A @ w))); pm = np.maximum((1 - g) * P + g * Q, tiny)
            grad = A.T @ (wt * (-(Q - P) / pm) * g * (1 - g))
            m = 0.9 * m + 0.1 * grad; v = 0.999 * v + 0.001 * grad * grad
            w -= 0.02 * (m / (1 - 0.9**step)) / (np.sqrt(v / (1 - 0.999**step)) + 1e-12)
        g = 1.0 / (1.0 + np.exp(-(A @ w))); c = code(g)
        print(f"== the gate fitted from the place's own read on {mix}; the rows of odd index read, and every row of the held kinds")
        for k in order:
            sel = np.array([n == k for n in names]) & (held | ~even)
            if sel.sum():
                print(f"{k:30s} {int(sel.sum()):5d} | her code {grid[0][sel].mean():.3f} with no term, {c[sel].mean():.3f} fitted, {best[sel].mean():.3f} at the place's best gate | the written symbol's share {P[sel].mean():.3f} to {((1 - g) * P + g * Q)[sel].mean():.3f} | gate {g[sel].mean():.2f}")
