#!/usr/bin/env python3
"""The write-back's premise, read as a presence at the consumer (a ruler, floats): does her read at a later figure's first place
already carry an earlier figure's closed value on the rings?

For each figure of digits that closes (value v, decimal), and the figure L figures later in the same record, a softmax read of
v mod q from her read r̂ at that later figure's first place is fitted on half the records and read on the other half. The read is
reported in bits saved over the value's own spread, and as the share of that spread.
usage: presence.py RING_PARTS...
"""
import collections, math, sys
import numpy as np, torch
RINGS = [7, 9, 11, 13]
recs = collections.defaultdict(list)
for path in sys.argv[1:]:
    for line in open(path):
        w = line.rstrip("\n").split("\t")
        cls = [int(c) for c in w[5].split()]
        recs[w[0]].append((int(w[2]), cls, np.array(w[7].split(), dtype=np.float64) / 65536.0))
labs = sorted(recs)
torch.manual_seed(0)
for L in (0, 1, 2, 3, 5):
    X, Y, H = [], [], []
    for li, lab in enumerate(labs):
        figs = sorted(recs[lab], key=lambda f: f[0])
        for k, (first, cls, r) in enumerate(figs):
            if not cls or not all(20 <= c <= 29 for c in cls) or k + L >= len(figs):
                continue
            v = int("".join(str(c - 20) for c in cls))
            X.append(figs[k + L][2]); Y.append([v % q for q in RINGS]); H.append(li % 2)
    X = torch.tensor(np.array(X)); Y = torch.tensor(Y); H = torch.tensor(H)
    out = []
    for ri, q in enumerate(RINGS):
        y = Y[:, ri]
        fit, held = H == 0, H == 1
        prior = torch.bincount(y[fit], minlength=q).double() + 1
        prior = prior / prior.sum()
        h0 = -(torch.log2(prior[y[held]])).mean().item()
        res = {}
        for name, yy in (("read", y), ("shuffled", y[torch.randperm(len(y))])):
            Wt = torch.zeros(X.shape[1], q, dtype=torch.float64, requires_grad=True)
            b = torch.log(prior).clone().requires_grad_(True)
            opt = torch.optim.LBFGS([Wt, b], max_iter=200)
            def closure():
                opt.zero_grad()
                l = torch.nn.functional.cross_entropy(X[fit] @ Wt + b, yy[fit]) + 1e-2 * (Wt ** 2).sum()
                l.backward(); return l
            opt.step(closure)
            with torch.no_grad():
                lp = torch.log_softmax(X[held] @ Wt + b, 1)
                res[name] = -(lp.gather(1, yy[held][:, None]).squeeze(1) / math.log(2)).mean().item()
        out.append(f"q={q}: spread {h0:.2f} bits, read {res['read']:.2f} (share {1 - res['read'] / h0:+.2f}), shuffled {res['shuffled']:.2f}")
    print(f"lag {L} ({len(Y)} figures): " + "; ".join(out), flush=True)
