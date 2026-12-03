#!/usr/bin/env python3
"""Whether her read at the first place of the line after a sum line tells the answer line from a state line (the close's premise).

usage: close_read.py CODEC TRAIN_PARTS PANEL_PARTS
Fits a logistic read on the training rows' line starts (her unit read at the place, and separately the question's read), reads
the panel's. Prints counts, the held accuracy, and the share of answer lines read as answers and of state lines read as states.
"""
import sys
import numpy as np

perm = [int(t) for t in open(sys.argv[1]).read().split("\n")[1].split()]


def starts(path):
    rows = {}
    for line in open(path):
        w = line.rstrip("\n").split("\t")
        if ":product" not in w[0]:
            continue
        rows.setdefault(w[0], []).append((int(w[1]), int(w[2]), w[3], w[4]))
    X, Q, y, info = [], [], [], []
    for lab, pl in rows.items():
        pl.sort()
        text = bytes(perm[x] for _, x, _, _ in pl).decode("latin1")
        if not text.startswith("\n") or text.count("\n") < 4:
            continue
        lines = text.split("\n")
        off = 0
        for i, ln in enumerate(lines):
            if i >= 2 and " + " in lines[i - 1] and " = " in lines[i - 1] and ln:
                kind = 0 if " * " in ln else 1
                p = pl[off]
                r = np.array(p[2].split(), dtype=float)
                q = np.array(p[3].split(), dtype=float)
                X.append(r / max(np.linalg.norm(r), 1e-12)); Q.append(q / max(np.linalg.norm(q), 1e-12)); y.append(kind)
                strand = lines[i - 3].split(" ")[-5] if lines[i - 3].count(" ") >= 4 else ""
                info.append((lab, i, len(strand)))
            off += len(ln) + 1
    return np.array(X), np.array(Q), np.array(y), info


def fit(X, y, l2):
    mu, sd = X.mean(0), X.std(0) + 1e-9
    Z = (X - mu) / sd
    w, b = np.zeros(Z.shape[1]), 0.0
    for _ in range(3000):
        p = 1 / (1 + np.exp(-(Z @ w + b)))
        g = p - y
        w -= 0.05 * (Z.T @ g / len(y) + l2 * w)
        b -= 0.05 * g.mean()
    return lambda X2: 1 / (1 + np.exp(-(((X2 - mu) / sd) @ w + b)))


Xt, Qt, yt, it = starts(sys.argv[2])
Xp, Qp, yp, ip = starts(sys.argv[3])
print(f"line starts after a sum line: training {len(yt)} ({int(yt.sum())} answer lines), panel {len(yp)} ({int(yp.sum())} answer lines)")
print(f"the page's landmark (the strand two lines up has one place) tells them on the panel: "
      f"{np.mean([(s == 1) == bool(k) for (_, _, s), k in zip(ip, yp)]):.3f}")
for name, A, B in (("her read at the place", Xt, Xp), ("the question's read", Qt, Qp), ("both", np.hstack([Xt, Qt]), np.hstack([Xp, Qp]))):
    for l2 in (0.01, 0.1, 1.0):
        f = fit(A, yt, l2)
        pr = f(B)
        ok = (pr > 0.5) == (yp == 1)
        print(f"{name:24s} l2 {l2:5.2f}: held accuracy {ok.mean():.3f}; answers read as answers {np.mean(pr[yp == 1] > 0.5):.3f}, "
              f"states as states {np.mean(pr[yp == 0] <= 0.5):.3f}; train {np.mean((f(A) > 0.5) == (yt == 1)):.3f}")
