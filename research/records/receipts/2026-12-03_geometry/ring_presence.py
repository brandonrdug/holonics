#!/usr/bin/env python3
"""Whether her read holds a product's value on rings coprime to ten before and after she writes it (the lens's premise).

usage: ring_presence.py CODEC PARTS [PARTS ...]
On every worked chain's product record `x * m = p` (one-digit x and m): her unit read at the answer's first place (before
the write: it must hold x·m to check a write) and at the line feed that ends the record (after it). A ridge read, fitted on
half the rows and read on the other half and back, of the value modulo 10, 9, 11, 7 and 3, and the value itself; beside each,
the share a read gets with the labels shuffled among the records (its chance).
"""
import sys
import numpy as np

perm = [int(t) for t in open(sys.argv[1]).read().split("\n")[1].split()]
RNG = np.random.default_rng(7)
recs = []  # (row label, read before, read after, x, m)
for path in sys.argv[2:]:
    rows = {}
    for line in open(path):
        w = line.rstrip("\n").split("\t")
        if ":product" not in w[0]:
            continue
        rows.setdefault(w[0], []).append((int(w[1]), int(w[2]), w[3]))
    for lab, pl in rows.items():
        pl.sort()
        text = bytes(perm[x] for _, x, _ in pl).decode("latin1")
        if not text.startswith("\n"):
            continue
        off = 0
        for ln in text.split("\n"):
            parts = ln.split(" ")
            if len(parts) == 5 and parts[1] == "*" and parts[3] == "=" and parts[0].isdigit() and parts[2].isdigit() and len(parts[0]) == 1:
                a = off + len(parts[0]) + len(parts[2]) + 6  # the answer's first place
                e = off + len(ln)  # the line feed that ends the record
                if e < len(pl):
                    rb = np.array(pl[a][2].split(), dtype=float)
                    ra = np.array(pl[e][2].split(), dtype=float)
                    recs.append((path + lab, rb / np.linalg.norm(rb), ra / np.linalg.norm(ra), int(parts[0]), int(parts[2])))
            off += len(ln) + 1
labs = sorted(set(r[0] for r in recs))
half = {l: i % 2 for i, l in enumerate(labs)}
fold = np.array([half[r[0]] for r in recs])
print(f"{len(recs)} product records in {len(labs)} rows")


def read(X, y, k):
    Y = np.eye(k)[y]
    acc = []
    for f in (0, 1):
        tr, te = fold != f, fold == f
        mu = X[tr].mean(0)
        A = X[tr] - mu
        W = np.linalg.solve(A.T @ A + 1.0 * np.eye(A.shape[1]), A.T @ (Y[tr] - Y[tr].mean(0)))
        pr = (X[te] - mu) @ W + Y[tr].mean(0)
        acc.append((pr.argmax(1) == y[te]).mean())
    return float(np.mean(acc))


for when, col in (("before the write (the answer's first place)", 1), ("after it (the record's line feed)", 2)):
    X = np.array([r[col] for r in recs])
    v = np.array([r[3] * r[4] for r in recs])
    print(when)
    for name, y, k in (("x*m mod 10", v % 10, 10), ("x*m mod 9", v % 9, 9), ("x*m mod 11", v % 11, 11), ("x*m mod 7", v % 7, 7),
                       ("x*m mod 3", v % 3, 3), ("tens (the winding)", v // 10, 9), ("x", np.array([r[3] for r in recs]), 10),
                       ("m", np.array([r[4] for r in recs]), 10)):
        real = read(X, y, k)
        null = [read(X, RNG.permutation(y), k) for _ in range(20)]
        print(f"  {name:20s} held {real:.3f}  shuffled {np.mean(null):.3f} (95th {np.percentile(null, 95):.3f}); commonest class {np.bincount(y).max() / len(y):.3f}")

# a foil: a state made of two separate wheels (the units and the tens of x*m, one-hot), read by the same ridge for each ring
v = np.array([r[3] * r[4] for r in recs])
W2 = np.hstack([np.eye(10)[v % 10], np.eye(9)[v // 10]])
print("foil: two separate wheels holding the units and the tens whole")
for name, y, k in (("x*m mod 9", v % 9, 9), ("x*m mod 11", v % 11, 11), ("x*m mod 7", v % 7, 7), ("x*m mod 3", v % 3, 3)):
    print(f"  {name:20s} held {read(W2, y, k):.3f}")
