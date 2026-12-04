#!/usr/bin/env python3
"""The dilution read (a ruler, floats; the lead, December 4): on a `read-strand-tension` directory over every place of worked records of
every kind, with legs located at the product answers (found_strand.py's OUT.npy), by tick:
  power       the products' mean power |p|² a row at the product answers and at every other place;
  covector    the covector on the triads' return W_T (G = Σ λ ⊗ p, D × 2J) from the answer rows and from the other rows: their norms and cosine;
  records     along the top singular pair of the answers' G, each record's projection: the mean over records against its spread (the
              signal a section's deposit carries against its noise, sparse binding's g against √V);
  locus       how well a linear read of r̂′ (with a one) tells an answer place from the others, fitted on half the records and read on
              the other half (the share of the indicator's variance and the mean read at answers and elsewhere).
usage: dilution.py DIR TABLE LEGS.npy"""
import os
import hashlib, re, sys
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../../../tools"))
from tension_ruler import products_of, MATERIAL, FACE

d, table, legs = sys.argv[1:4]
dims = dict(l.split("\t") for l in open(f"{d}/dims.tsv").read().splitlines())
dw, ticks = int(dims["lambda"]), int(dims["ticks"])
rows = [l.rstrip("\n").split("\t") for l in open(f"{d}/rows.tsv")]
n = len(rows)
lam = np.fromfile(f"{d}/lambda.i64", dtype="<i8").reshape(n, dw).astype(np.float64) / 2.0**MATERIAL
read = np.fromfile(f"{d}/read.i32", dtype="<i4").reshape(n, dw).astype(np.float64) / 2.0**FACE
answers = set()
for line in open(table):
    w = line.rstrip("\n").split("\t")
    if ":product:" not in w[0]:
        continue
    text = (w[1] + w[2]).replace("\\n", "\n")
    for m in re.finditer(r"(?<![0-9])([0-9]+) \* ([0-9]+) = ([0-9]+)", text):
        answers.update((w[0], p) for p in range(m.start(3), m.end(3)))
ans = np.array([(r[0], int(r[1])) in answers for r in rows])
tick = np.array([int(r[2]) for r in rows])
rec = np.unique([r[0] for r in rows], return_inverse=True)[1]
half = np.array([hashlib.sha256(f"half:{r[0]}".encode()).digest()[0] % 2 for r in rows])
a, b = np.load(legs)
p = products_of(read, a, b)
print(f"DILUTION rows={n} answer_rows={ans.sum()} triads={len(a)} answer_share={ans.mean():.4f}")
rb = np.hstack([read, np.ones((n, 1))])
for t in range(ticks):
    s = tick == t
    sa, so = s & ans, s & ~ans
    pa, po = (p[sa] ** 2).sum(1).mean(), (p[so] ** 2).sum(1).mean()
    ga, go = lam[sa].T @ p[sa], lam[so].T @ p[so]
    cos = (ga * go).sum() / np.sqrt((ga ** 2).sum() * (go ** 2).sum())
    u, sv, vt = np.linalg.svd(ga, full_matrices=False)
    uu, vv = u[:, 0], vt[0]
    proj = np.array([uu @ (lam[s & (rec == r)].T @ p[s & (rec == r)]) @ vv for r in range(rec.max() + 1)])
    gt = ga + go
    proj_all = proj.sum()
    print(f"DILUTION_TICK {t} power ans={pa:.3e} other={po:.3e} | covector |G_ans|={np.sqrt((ga**2).sum()):.3e} |G_other|={np.sqrt((go**2).sum()):.3e} cos={cos:+.3f} top_pair_share_of_G_ans={sv[0]**2 / (sv**2).sum():.3f} | records along it mean={proj.mean():+.3e} sd={proj.std():.3e} mean/sd={proj.mean() / proj.std():+.3f} other_rows_along_it={uu @ go @ vv:+.3e}", flush=True)
    f, h = s & (half == 0), s & (half == 1)
    w = np.linalg.lstsq(rb[f], ans[f].astype(float), rcond=None)[0]
    y = rb @ w
    r2 = 1 - ((ans[h] - y[h]) ** 2).sum() / ((ans[h] - ans[h].mean()) ** 2).sum()
    gate = np.clip(y, 0, None)
    pg = p * gate[:, None]
    print(f"DILUTION_LOCUS {t} r2_held={r2:.3f} read_at_answers={y[h & ans].mean():.3f} read_elsewhere={y[h & ~ans].mean():.3f} sd_elsewhere={y[h & ~ans].std():.3f} gated_power ans={(pg[h & ans]**2).sum(1).mean():.3e} other={(pg[h & ~ans]**2).sum(1).mean():.3e}", flush=True)
