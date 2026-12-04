#!/usr/bin/env python3
"""Triads that keep to their locus (a ruler, floats; the lead, December 4): legs located at the product answers (P1cs30's rows) with every
other place of the worked world (mix30's non-answer rows) entered as rows whose covector is taken as it is ('all') or as zero ('quiet',
the triad asked to leave those places as they stand), weight MU on the other rows. Records split in halves by a hash of the label; legs
and return fitted on one, read on the other: the share of the answers' covector the products remove, the share of the other places' own
covector they remove, and the products' power at the answers and elsewhere.
usage: bounded.py ANSWERS_DIR MIX_DIR TABLE MODE MU J"""
import os
import hashlib, re, sys
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../../../tools"))
from tension_ruler import locate, products_of, MATERIAL, FACE

ad, md, table, mode, mu, J = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4], float(sys.argv[5]), int(sys.argv[6])
def load(d):
    dims = dict(l.split("\t") for l in open(f"{d}/dims.tsv").read().splitlines())
    dw = int(dims["lambda"])
    rows = [l.rstrip("\n").split("\t") for l in open(f"{d}/rows.tsv")]
    n = len(rows)
    lam = np.fromfile(f"{d}/lambda.i64", dtype="<i8").reshape(n, dw).astype(np.float64) / 2.0**MATERIAL
    read = np.fromfile(f"{d}/read.i32", dtype="<i4").reshape(n, dw).astype(np.float64) / 2.0**FACE
    half = np.array([hashlib.sha256(f"half:{r[0]}".encode()).digest()[0] % 2 for r in rows])
    return rows, lam, read, half
ar, al, aread, ah = load(ad)
mr, ml, mread, mh = load(md)
answers = set()
for line in open(table):
    w = line.rstrip("\n").split("\t")
    if ":product:" in w[0]:
        text = (w[1] + w[2]).replace("\\n", "\n")
        for m in re.finditer(r"(?<![0-9])([0-9]+) \* ([0-9]+) = ([0-9]+)", text):
            answers.update((w[0], p) for p in range(m.start(3), m.end(3)))
other = np.array([(r[0], int(r[1])) not in answers for r in mr])
ml, mread, mh = ml[other], mread[other], mh[other]
lam = np.vstack([al, ml if mode == "all" else np.zeros_like(ml)])
read = np.vstack([aread, mread])
fit = np.concatenate([ah == 0, mh == 0])
isans = np.concatenate([np.ones(len(al), bool), np.zeros(len(ml), bool)])
weight = np.where(isans, 1.0, mu)
print(f"BOUNDED mode={mode} mu={mu} J={J} answer_rows={len(al)} other_rows={len(ml)}", flush=True)
a, b = locate(read[fit], lam[fit], J, weight=weight[fit])
p = products_of(read, a, b)
f = np.hstack([p, np.ones((len(p), 1))])
true = np.vstack([al, ml])
def share(fitm, testm):
    ff = f[fitm]
    h = ff.T @ ff; h += 1e-6 * np.trace(h) / len(h) * np.eye(len(h))
    w = np.linalg.solve(h, ff.T @ true[fitm])
    res = true[testm] - f[testm] @ w
    return 1 - (res ** 2).sum() / (true[testm] ** 2).sum()
held = ~fit
for j in sorted({1, 5, 10, J}):
    p = products_of(read, a[:j], b[:j]); f = np.hstack([p, np.ones((len(p), 1))])
    print(f"BOUNDED_J {j} answers_held={share(fit & isans, held & isans):.4f} other_held={share(fit & ~isans, held & ~isans):.4f} power ans={(p[isans] ** 2).sum(1).mean():.3e} other={(p[~isans] ** 2).sum(1).mean():.3e} ratio={(p[~isans] ** 2).sum(1).mean() / (p[isans] ** 2).sum(1).mean():.2f}", flush=True)
