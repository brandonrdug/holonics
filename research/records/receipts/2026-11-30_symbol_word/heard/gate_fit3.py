#!/usr/bin/env python3
"""gate_fit3.py NAME=ROWS:HEARD_TSV...: a gate of the heard rows fitted on her code itself, from what a place holds at its release
(a host ruler; no state is changed, and the state's own term is taken off first).

gate_fit.py and gate_fit2.py fitted an operand set to the place's best gate by least squares. Here the gate is
`g = 1 / (1 + exp(-(w.x + b)))` and `w, b` descend the mean of her code, `code(z0 + g K)` at the place's written symbol, on the
rows of even index; the rows of odd index are read. Operands, each a figure the place holds before its symbol is written:
  conc    the heard row's concentration, sum_u pi[u]^2
  top     the heard row's largest share on one symbol
  agree   her face's share on what the row hears, sum_u pi[u] p(u)
  news    the place's expected news, the mean code of her face without the term, sum_a p(a) code(a), in nats
            (what `level_news` reads at an open place, here on the last face and not on the opening's)
  cross   her face's code of what the row hears, -sum_u pi[u] ln p(u), in nats
Sets: each alone, all five, and all five with their pairwise products; with a first argument `read`, the place's own read alone
(its D words, the operand the gate as built reads), once under the same form and once as built, `g = a.r + b` with no bound. Two mixes are fitted: the passage's places alone, and the
passage's places with the answer places of the shown practice rows at an equal total weight. For each: her code on the read half's
passage places (no term / fitted / the place's best gate) with the gate's mean there, and the own symbol's share with the gate's
mean at the copy answers on unseen letters and on shown capitals, at the closes and at the sums. The kinds held from her
(lowercase under every move, the reversal on capitals) are in no fit, and all their rows are read."""
import sys, math, collections, itertools
import numpy as np
LN2 = math.log(2)
Z0, KK, OWN, X, RD, meta = [], [], [], [], [], []
READ = len(sys.argv) > 1 and sys.argv[1] == 'read'
for arg in sys.argv[2 if READ else 1:]:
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
        z0 = (z - g0 * K) * LN2; K = K * LN2                       # nats
        pi = collections.defaultdict(float)
        for s in f[4].split(' '):
            if s:
                j, c, p = s.split(':'); pi[int(c)] += int(p) / 2.0**63
        lp = z0 - z0.max(); lp = lp - math.log(np.exp(lp).sum()); p0 = np.exp(lp)
        X.append([sum(v * v for v in pi.values()), max(pi.values()) if pi else 0.0, sum(v * p0[c] for c, v in pi.items()),
                  float(-(p0 * lp).sum()), min(30.0, -sum(v * lp[c] for c, v in pi.items()))])
        if READ:
            RD.append(np.array([int(x) for x in next(x for x in f[9:] if ' ' in x).split(' ')], dtype=np.float64) / 65536.0)
        Z0.append(z0); KK.append(K); OWN.append(own); meta.append((sname, r))
Z0 = np.array(Z0); KK = np.array(KK); OWN = np.array(OWN); X = np.array(X); N = len(OWN); idx = np.arange(N)
even = np.array([m[1] % 2 == 0 for m in meta]); pas = np.array([m[0] == 'passage' for m in meta])
def codes(g):
    s = Z0 + g[:, None] * KK; top = s.max(axis=1, keepdims=True); e = np.exp(s - top); tot = e.sum(axis=1)
    c = top[:, 0] - s[idx, OWN] + np.log(tot)
    dg = (e * KK).sum(axis=1) / tot - KK[idx, OWN]             # d code / d gate
    return c, dg
GRID = [0.0, 0.125, 0.25, 0.5, 0.75, 1.0]
grid = np.stack([codes(np.full(N, g))[0] for g in GRID]); best = grid.min(axis=0)
c0 = grid[0]; c1 = grid[-1]
read_p = pas & ~even
print(f"places={N}; passage places read {int(read_p.sum())}: her code with no term {c0[read_p].mean():.3f}, gate one {c1[read_p].mean():.3f}, the place's best gate {best[read_p].mean():.3f}")
names = ['conc', 'top', 'agree', 'news', 'cross']
def design(cols, products):
    A = X[:, cols]
    if products:
        A = np.hstack([A] + [(A[:, i] * A[:, j])[:, None] for i, j in itertools.combinations_with_replacement(range(len(cols)), 2)])
    mu = A[even].mean(axis=0); sd = A[even].std(axis=0) + 1e-9
    return np.hstack([(A - mu) / sd, np.ones((N, 1))])
def fit(A, weight, built=False):
    w = np.zeros(A.shape[1]); w[-1] = 0.0 if built else -2.0; m = np.zeros_like(w); v = np.zeros_like(w); wt = weight * even; wt = wt / wt.sum()
    gate = (lambda u: u) if built else (lambda u: 1.0 / (1.0 + np.exp(-u)))
    for step in range(1, 1501):
        g = gate(A @ w); c, dg = codes(g)
        grad = A.T @ (wt * dg * (1.0 if built else g * (1 - g)))
        m = 0.9 * m + 0.1 * grad; v = 0.999 * v + 0.001 * grad * grad
        w -= (0.01 if built else 0.05) * (m / (1 - 0.9**step)) / (np.sqrt(v / (1 - 0.999**step)) + 1e-12)
    return gate(A @ w), w
held = np.array([('lowercase' in m[0]) or m[0].startswith('reverse-capitals') for m in meta])    # kinds held from her: no fit meets them
kinds_w = np.where(pas, 1.0, pas.sum() / max(1, (~pas & ~held).sum())) * ~held
for mix, weight in (('the passage alone', pas.astype(float)), ('the passage and the shown practice rows, equal weight', kinds_w)):
    print(f"== fitted on {mix}")
    sets = [([i], False) for i in range(5)] + [(list(range(5)), False), (list(range(5)), True)]
    if READ:
        sets = [(None, False), (None, True)]
    for cols, products in sets:
        if READ:
            A = np.array(RD); mu = A[even].mean(axis=0); sd = A[even].std(axis=0) + 1e-9
            g, w = fit(np.hstack([(A - mu) / sd, np.ones((N, 1))]), weight, built=products); c, _ = codes(g)
            label = "the place's own read" + (', as built' if products else '')
        else:
            g, w = fit(design(cols, products), weight); c, _ = codes(g)
            label = ', '.join(names[i] for i in cols) + (' with products' if products else '')
        out = []
        for k in ('copy-lowercase', 'copy-capitals', 'close-brackets', 'sum'):
            sel = np.array([m[0] == k for m in meta]) & (held | ~even)
            out.append(f"{k} {np.exp(-c[sel]).mean():.3f} from {np.exp(-c0[sel]).mean():.3f} (gate {g[sel].mean():.2f})")
        small = (' w=' + ' '.join(f"{x:+.2f}" for x in w)) if len(w) <= 6 else ''
        print(f"{label:34s} passage {c[read_p].mean():.3f} (gate {g[read_p].mean():.2f}) | " + ' | '.join(out) + small)
