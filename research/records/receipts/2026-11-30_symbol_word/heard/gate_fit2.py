#!/usr/bin/env python3
"""gate_fit2.py NAME=ROWS:HEARD_TSV...: which operand tells the heard rows' gate where the heard symbol is the next one (a host ruler;
least squares fitted on the rows of even index, read on the rows of odd index, as gate_fit.py).

Operand sets, each with a bias: `read`, the place's own read (D words); `row`, the heard row's own concentration, sum_u pi[u]^2
over the symbols it hears (one figure: one where one symbol holds the row, 1/n where n share it); `agree`, her face's own share on
what the row hears, sum_u pi[u] p(u); and their unions. For each operand set: the fit's share of the best gate's variance on the
read half, and her code on the read half's passage places (no term / fitted / best) and the own symbol's share at copy answers."""
import sys, math, collections
import numpy as np
GRID = [0.0, 0.125, 0.25, 0.5, 0.75, 1.0]
R, F, meta = [], [], []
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
        tail = f[9:]
        g0 = next((int(x) for x in tail if ' ' not in x), 0) / 65536.0
        read = next((x for x in tail if ' ' in x), None)
        z = np.array([int(x) for x in f[5].split(' ')], dtype=np.float64) / 65536.0
        K = np.array([int(x) for x in f[6].split(' ')], dtype=np.float64) / 2.0**32
        z0 = z - g0 * K
        pi = collections.defaultdict(float)
        for s in f[4].split(' '):
            if s:
                j, c, p = s.split(':'); pi[int(c)] += int(p) / 2.0**63
        top = z0.max(); p0 = np.exp2(z0 - top); p0 /= p0.sum()
        R.append(np.array([int(x) for x in read.split(' ')], dtype=np.float64) / 65536.0)
        F.append([sum(v * v for v in pi.values()), sum(v * p0[c] for c, v in pi.items())])
        meta.append((sname, r, own, z0, K))
def code(z0, K, g, own):
    s = z0 + g * K; top = s.max()
    return (top - s[own] + math.log2(np.exp2(s - top).sum())) * math.log(2)
y = np.array([GRID[int(np.argmin([code(z0, K, g, own) for g in GRID]))] for _, _, own, z0, K in meta])
R = np.array(R); F = np.array(F); even = np.array([m[1] % 2 == 0 for m in meta]); one = np.ones((len(R), 1))
sets = collections.OrderedDict([('read', R), ('row', F[:, :1]), ('agree', F[:, 1:]), ('row, agree', F), ('row, row x agree, agree', np.hstack([F, F[:, :1] * F[:, 1:]])), ('read, row, agree', np.hstack([R, F]))])
pas = np.array([m[0] == 'passage' for m in meta]) & ~even
print(f"places={len(R)}, passage places read {int(pas.sum())}; her code there with no term {np.mean([code(m[3], m[4], 0.0, m[2]) for i, m in enumerate(meta) if pas[i]]):.3f}, with the best gate {np.mean([code(m[3], m[4], y[i], m[2]) for i, m in enumerate(meta) if pas[i]]):.3f}")
for name, Xs in sets.items():
    A = np.hstack([Xs, one]); At = A[even]; lam = 1e-3 * (At * At).mean() * At.shape[0]
    w = np.linalg.solve(At.T @ At + lam * np.eye(A.shape[1]), At.T @ y[even]); fit = np.clip(A @ w, 0.0, 1.0)
    share = 1 - ((fit - y)[~even]**2).sum() / ((y - y[even].mean())[~even]**2).sum()
    cp = np.mean([code(m[3], m[4], fit[i], m[2]) for i, m in enumerate(meta) if pas[i]])
    out = []
    for k in ('copy-lowercase', 'copy-capitals', 'close-brackets', 'sum'):
        idx = [i for i, m in enumerate(meta) if m[0] == k and not even[i]]
        out.append(f"{k} {np.mean([math.exp(-code(meta[i][3], meta[i][4], fit[i], meta[i][2])) for i in idx]):.3f} (gate {np.mean(fit[idx]):.2f})")
    small = '' if A.shape[1] > 6 else ' w=' + ' '.join(f"{v:+.3f}" for v in w)
    print(f"{name:26s} share of the best gate's variance {share:+.3f} | passage {cp:.3f} (gate {fit[pas].mean():.2f}) | " + ' | '.join(out) + small)
