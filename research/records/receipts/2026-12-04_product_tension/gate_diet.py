#!/usr/bin/env python3
"""The lock at the diet's own composition (a ruler; the lead, December 4): on MIX and STREAMS (every place, so the answers stand at their
natural share), with the legs and the key of found_lock.py's OUT, the covector on W_T summed over the answers and over every other place,
for the key shifted by each threshold (Re γ = c (y − θ)): their norms, cosine, and the open shares. usage: gate_diet.py MIX MIX_T STREAMS STREAMS_T OUT"""
import os
import re, sys
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../../../tools"))
from tension_ruler import products_of, MATERIAL, FACE
md, mt, sd, st, out = sys.argv[1:6]
def load(d):
    dims = dict(l.split("\t") for l in open(f"{d}/dims.tsv").read().splitlines()); dw = int(dims["lambda"])
    rows = [l.rstrip("\n").split("\t") for l in open(f"{d}/rows.tsv")]; n = len(rows)
    lam = np.fromfile(f"{d}/lambda.i64", dtype="<i8").reshape(n, dw).astype(np.float64) / 2.0**MATERIAL
    read = np.fromfile(f"{d}/read.i32", dtype="<i4").reshape(n, dw).astype(np.float64) / 2.0**FACE
    return rows, lam, read
def answer_places(table):
    o = set()
    for line in open(table):
        w = line.rstrip("\n").split("\t"); text = (w[1] + w[2]).replace("\\n", "\n")
        for m in re.finditer(r"(?<![0-9])([0-9]+) \* ([0-9]+) = ([0-9]+)", text):
            o.update((w[0], p) for p in range(m.start(3), m.end(3)))
    return o
L, R, A = [], [], []
for d, t in ((md, mt), (sd, st)):
    rows, lam, read = load(d); ap = answer_places(t)
    A += [r[0].startswith("train:") and (r[0], int(r[1])) in ap for r in rows]; L.append(lam); R.append(read)
lam, read, ans = np.vstack(L), np.vstack(R), np.array(A)
a, b = np.load(out + ".npy"); key = np.load(out + ".key.npy")
p = products_of(read, a, b)
gam0 = np.hstack([read, np.ones((len(read), 1))]) @ key  # c (y − ½)
c = None
print(f"DIET rows={len(ans)} answers={ans.sum()} share={ans.mean():.4f}")
for shift in (0.0, 0.1, 0.2, 0.3, 0.4):
    # Re γ = c (y − ½ − shift): the key's bias moved by c·shift
    cfac = np.sqrt(2.0) / max(gam0[ans].mean(), 1e-9)
    gam = gam0 - shift * (gam0[ans].mean() / max((gam0[ans].mean()), 1e-9)) * 0 - shift * 3.497
    g = np.clip(gam, 0, None)[:, None]
    pg = p * g
    ga, go = lam[ans].T @ pg[ans], lam[~ans].T @ pg[~ans]
    na, no = np.sqrt((ga**2).sum()), np.sqrt((go**2).sum())
    print(f"DIET_KEY theta={0.5 + shift:.1f} open ans={(gam[ans] > 0).mean():.3f} other={(gam[~ans] > 0).mean():.4f} | |G_ans|={na:.3e} |G_other|={no:.3e} ratio={na / max(no, 1e-30):.3f} cos={(ga * go).sum() / max(na * no, 1e-30):+.3f}", flush=True)
# Coherence across records: the covector of each half of the records (a hash of the label), answers' and others' apart, at each threshold
import hashlib
labels = []
for d in (md, sd):
    labels += [l.split("\t")[0] for l in open(f"{d}/rows.tsv")]
half = np.array([hashlib.sha256(f"half:{l}".encode()).digest()[0] % 2 for l in labels]) == 0
for shift in (0.0, 0.2, 0.4):
    g = np.clip(gam0 - shift * 3.497, 0, None)[:, None]
    pg = p * g
    cs = lambda m: (lam[m & half].T @ pg[m & half], lam[m & ~half].T @ pg[m & ~half])
    (a1, a2), (o1, o2) = cs(ans), cs(~ans)
    cos = lambda x, y: (x * y).sum() / max(np.sqrt((x**2).sum() * (y**2).sum()), 1e-30)
    print(f"DIET_COHERENCE theta={0.5 + shift:.1f} answers' halves cos={cos(a1, a2):+.3f} others' halves cos={cos(o1, o2):+.3f}", flush=True)
