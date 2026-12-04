#!/usr/bin/env python3
"""Where a one-digit product's fact is lost (a ruler, floats). For each line `a * b = c` of a worked table (one-digit a and b,
c = a*b, five consecutive figures a, *, b, =, c in one row), from a vector at the answer's first place (her read r-hat, or x0 at the
place before), fit on even rows and read on odd rows: a, b, the answer's leading digit, the product's value, and a + b as a control.
Linear softmax (what a linear face can read) and a one-hidden-layer readout (what is in the state but not combined linearly).
usage: factread.py PARTS.tsv"""
import collections, math, sys
import numpy as np, torch
torch.manual_seed(0)
rows = collections.defaultdict(list)
for line in open(sys.argv[1]):
    w = line.rstrip("\n").split("\t")
    rows[w[0]].append((int(w[1]), int(w[2]), [int(c) for c in w[5].split()], np.array(w[7].split(), dtype=np.float64) / 65536.0))
labs = sorted(rows)
isd = lambda cls: cls and all(20 <= c <= 29 for c in cls)
val = lambda cls: int("".join(str(c - 20) for c in cls))
ops = collections.Counter()
T = []
for li, lab in enumerate(labs):
    f = sorted(rows[lab], key=lambda r: r[0])
    for k in range(len(f) - 4):
        A, o1, B, o2, C = (f[k + j][2] for j in range(5))
        if isd(A) and isd(B) and isd(C) and len(A) == 1 and len(B) == 1 and len(o1) == 1 and len(o2) == 1 and not isd(o1) and not isd(o2):
            a, b, c = val(A), val(B), val(C)
            ops[(o1[0], o2[0], c == a * b, c == a + b)] += 1
            T.append((li % 2, a, b, c, o1[0], o2[0], f[k + 4][3]))
print("operator pairs (op1, op2, c==a*b, c==a+b):", ops.most_common(6))
mul = collections.Counter((t[4], t[5]) for t in T if t[3] == t[1] * t[2]).most_common(1)[0][0]
T = [t for t in T if (t[4], t[5]) == mul]
print(f"lines `a * b = c` by operator classes {mul}: {len(T)}, answers equal to a*b: {sum(t[3] == t[1]*t[2] for t in T)}")
X = torch.tensor(np.array([t[6] for t in T])); H = torch.tensor([t[0] for t in T])
def fit(y, q, hidden):
    y = torch.tensor(y); fitm, held = H == 0, H == 1
    prior = torch.bincount(y[fitm], minlength=q).double() + 1; prior /= prior.sum()
    h0 = -(torch.log2(prior[y[held]])).mean().item()
    if hidden == -32:
        class Bi(torch.nn.Module):
            def __init__(s):
                super().__init__(); s.u = torch.nn.Linear(X.shape[1], 32); s.v = torch.nn.Linear(X.shape[1], 32); s.o = torch.nn.Linear(32, q); s.l = torch.nn.Linear(X.shape[1], q)
            def forward(s, x): return s.o(s.u(x) * s.v(x)) + s.l(x)
        net = Bi().double()
        opt = torch.optim.Adam(net.parameters(), lr=3e-3, weight_decay=1e-3)
        for _ in range(1500):
            opt.zero_grad(); l = torch.nn.functional.cross_entropy(net(X[fitm]), y[fitm]); l.backward(); opt.step()
        f = net
    elif hidden:
        net = torch.nn.Sequential(torch.nn.Linear(X.shape[1], hidden), torch.nn.Tanh(), torch.nn.Linear(hidden, q)).double()
        opt = torch.optim.Adam(net.parameters(), lr=3e-3, weight_decay=1e-3)
        for _ in range(1500):
            opt.zero_grad(); l = torch.nn.functional.cross_entropy(net(X[fitm]), y[fitm]); l.backward(); opt.step()
        f = net
    else:
        Wt = torch.zeros(X.shape[1], q, dtype=torch.float64, requires_grad=True); bb = torch.log(prior).clone().requires_grad_(True)
        opt = torch.optim.LBFGS([Wt, bb], max_iter=300)
        def closure():
            opt.zero_grad(); l = torch.nn.functional.cross_entropy(X[fitm] @ Wt + bb, y[fitm]) + 1e-2 * (Wt ** 2).sum(); l.backward(); return l
        opt.step(closure); f = lambda x: x @ Wt + bb
    with torch.no_grad():
        lp = torch.log_softmax(f(X[held]), 1)
        bits = -(lp.gather(1, y[held][:, None]).squeeze(1) / math.log(2)).mean().item()
        acc = (lp.argmax(1) == y[held]).double().mean().item()
    return h0, bits, acc
def vcls(vals):
    u = sorted(set(vals)); m = {v: i for i, v in enumerate(u)}; return [m[v] for v in vals], len(u)
targets = [("a", [t[1] for t in T], 10), ("b", [t[2] for t in T], 10), ("answer's leading digit", [int(str(t[3])[0]) for t in T], 10)]
pv, pq = vcls([t[1] * t[2] for t in T]); sv, sq = vcls([t[1] + t[2] for t in T])
targets += [("a*b value", pv, pq), ("a+b value (control)", sv, sq)]
for name, y, q in targets:
    for hidden in (0, -32, 256):
        h0, bits, acc = fit(y, q, hidden)
        print(f"{name:24s} { {0: 'linear', -32: 'two-factor 32', 256: 'hidden 256'}[hidden] }: spread {h0:.2f} bits, held {bits:.2f} (share {1 - bits / h0:+.2f}), top agrees {acc:.2f}", flush=True)
