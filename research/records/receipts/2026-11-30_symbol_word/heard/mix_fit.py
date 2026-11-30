#!/usr/bin/env python3
"""mix_fit.py NAME=ROWS:HEARD_TSV...: does a gate that reads only the shapes of the two faces carry to a symbol she was not shown?
(a host ruler; no state is changed, and the state's own term is taken off first).

The form is mix_gate.py's: `p(a) = (1 - g) p_her(a) + g pi[a]`. The gate reads no symbol and no kind of row, only five figures
of the two faces at the place (gate_fit3.py's operands):
  conc    the heard face's concentration, sum_u pi[u]^2
  top     the heard face's largest share on one symbol
  agree   her face's share on what the head hears, sum_u pi[u] p_her(u)
  news    her face's expected news, sum_a p_her(a) code(a), in nats
  cross   her face's code of what the head hears, -sum_u pi[u] ln p_her(u), in nats
`g = 1 / (1 + exp(-(w.x + b)))` over the five and their pairwise products descends her code on the rows of even index of what she
is SHOWN: the passage's places and the answer places of the shown practice kinds, at an equal total weight. Read: the rows of odd
index of the same, and every row of the kinds held from her (lowercase under every move, the reversal on capitals), which the
fit never met. For each set: her code and the written symbol's mean share with no term, under the fitted gate and at the place's
best gate of a grid, and the gate's mean."""
import sys, math, collections, itertools
import numpy as np
GRID = [0.0, 0.05, 0.1, 0.25, 0.5, 0.75, 0.9, 1.0]
P, Q, X, meta = [], [], [], []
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
        z0 = (z - g0 * K) * math.log(2); lp = z0 - z0.max(); lp = lp - math.log(np.exp(lp).sum()); p0 = np.exp(lp)
        pi = collections.defaultdict(float)
        for s in f[4].split(' '):
            if s:
                j, c, p = s.split(':'); pi[int(c)] += int(p) / 2.0**63
        X.append([sum(v * v for v in pi.values()), max(pi.values()), sum(v * p0[c] for c, v in pi.items()),
                  float(-(p0 * lp).sum()), min(30.0, -sum(v * lp[c] for c, v in pi.items()))])
        P.append(p0[own]); Q.append(pi.get(own, 0.0)); meta.append((sname, r))
P = np.array(P); Q = np.array(Q); X = np.array(X); N = len(P); names = [m[0] for m in meta]
even = np.array([m[1] % 2 == 0 for m in meta]); pas = np.array([n == 'passage' for n in names])
held = np.array([('lowercase' in n) or n.startswith('reverse-capitals') for n in names])
tiny = 2.0**-40
code = lambda g: -np.log(np.maximum((1 - g) * P + g * Q, tiny))
best = np.stack([code(g) for g in GRID]).min(axis=0); c0 = code(0.0)
A = np.hstack([X] + [(X[:, i] * X[:, j])[:, None] for i, j in itertools.combinations_with_replacement(range(5), 2)])
fitrows = even & ~held
mu = A[fitrows].mean(axis=0); sd = A[fitrows].std(axis=0) + 1e-9; A = np.hstack([(A - mu) / sd, np.ones((N, 1))])
weight = np.where(pas, 1.0, pas[fitrows].sum() / max(1, (~pas & fitrows).sum())) * fitrows; weight = weight / weight.sum()
w = np.zeros(A.shape[1]); w[-1] = -2.0; m = np.zeros_like(w); v = np.zeros_like(w)
for step in range(1, 6001):
    g = 1.0 / (1.0 + np.exp(-(A @ w))); pm = np.maximum((1 - g) * P + g * Q, tiny)
    grad = A.T @ (weight * (-(Q - P) / pm) * g * (1 - g))
    m = 0.9 * m + 0.1 * grad; v = 0.999 * v + 0.001 * grad * grad
    w -= 0.02 * (m / (1 - 0.9**step)) / (np.sqrt(v / (1 - 0.999**step)) + 1e-12)
g = 1.0 / (1.0 + np.exp(-(A @ w))); c = code(g)
print(f"places={N}: fitted on {int(fitrows.sum())} (the passage {int((pas & fitrows).sum())}, shown practice answers {int((~pas & fitrows).sum())}); held from the fit {int(held.sum())}")
print("# set, places read | her code in nats: no term / fitted gate / the place's best gate | the written symbol's mean share: no term / fitted | the gate's mean | the head's share on the written symbol")
for k in collections.OrderedDict.fromkeys(names):
    sel = np.array([n == k for n in names]) & (held | ~even)
    if sel.sum():
        tag = 'held ' if held[sel].all() else 'shown'
        print(f"{tag} {k:30s} {int(sel.sum()):5d} | {c0[sel].mean():.3f} / {c[sel].mean():.3f} / {best[sel].mean():.3f} | {P[sel].mean():.3f} / {((1 - g) * P + g * Q)[sel].mean():.3f} | {g[sel].mean():.2f} | {Q[sel].mean():.3f}")
