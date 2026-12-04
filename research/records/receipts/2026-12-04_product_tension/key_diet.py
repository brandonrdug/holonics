#!/usr/bin/env python3
"""A key located against the diet's own text (a ruler; the lead, December 4): the product answers (ANSWERS) against every other place of
the worked world and five streams (MIX, STREAMS, open places) and every site of the store's held text and of those tables on the known
stream (KNOWN dirs, whose open places are text too when their label starts with `store:`). Linear, and linear plus one product of two
real reads; at the threshold that opens 92% of the held answers, the held open shares by group. usage: key_diet.py ANSWERS MIX MIX_T STREAMS STREAMS_T DIR..."""
import os
import hashlib, re, sys
import numpy as np
D = 224
ad, md, mt, sd, st = sys.argv[1:6]
extra = sys.argv[6:]
def load(d, rf="rows.tsv", tf="read.i32"):
    rows = [l.rstrip("\n").split("\t") for l in open(f"{d}/{rf}")]
    return rows, np.fromfile(f"{d}/{tf}", dtype="<i4").reshape(len(rows), D).astype(np.float32) / 2.0**16
def answer_places(table):
    o = set()
    for line in open(table):
        w = line.rstrip("\n").split("\t"); text = (w[1] + w[2]).replace("\\n", "\n")
        for m in re.finditer(r"(?<![0-9])([0-9]+) \* ([0-9]+) = ([0-9]+)", text):
            o.update((w[0], p) for p in range(m.start(3), m.end(3)))
    return o
reads, groups, labels = [], [], []
ar, aread = load(ad); reads.append(aread); groups += ["answer"] * len(ar); labels += [r[0] for r in ar]
for d, t in ((md, mt), (sd, st)):
    rows, read = load(d); ap = answer_places(t)
    for r in rows:
        kind = "worked" if r[0].startswith("train:") else r[0].split(":")[0]
        hit = (r[0], int(r[1])) in ap
        groups.append("drop" if kind == "worked" and hit else kind + ("-product-answer" if hit else "")); labels.append(r[0])
    reads.append(read)
for d in extra:
    rows, read = load(d, "known_rows.tsv", "known_read.i32")
    for r in rows:
        groups.append("known-" + ("worked" if r[0].startswith("train:") else r[0].split(":")[0] if not r[0].startswith("store:") else "store-" + r[0].split(":")[1])); labels.append(r[0])
    reads.append(read)
    rows, read = load(d)
    if rows and rows[0][0].startswith("store:"):
        for r in rows:
            groups.append("store-" + r[0].split(":")[1]); labels.append(r[0])
        reads.append(read)
read, g = np.vstack(reads), np.array(groups)
keep = g != "drop"; read, g, labels = read[keep], g[keep], np.array(labels)[keep]
half = np.array([hashlib.sha256(f"half:{l}".encode()).digest()[0] % 2 for l in labels])
fit, held = half == 0, half == 1
target = (g == "answer").astype(np.float64)
wgt = np.where(target == 1, 0.5 / target[fit].mean(), 0.5 / (1 - target[fit].mean()))
print(f"KEY_DIET rows={len(g)} answers={int(target.sum())} groups={len(set(g))}", flush=True)
rb = np.hstack([read, np.ones((len(read), 1), np.float32)])
def solve(F, m):
    sw = np.sqrt(wgt[m]).astype(np.float32)
    A = F[m] * sw[:, None]
    return np.linalg.solve((A.T @ A).astype(np.float64) + 1e-6 * np.eye(F.shape[1]), (A.T @ (target[m] * sw)).astype(np.float64))
def report(name, y):
    theta = np.quantile(y[held & (g == "answer")], 0.08)
    groups_ = sorted(set(g) - {"answer"})
    print(f"KEY_DIET {name} theta={theta:.3f} " + " ".join(f"{k}={(y[held & (g == k)] > theta).mean():.5f}" for k in groups_), flush=True)
w1 = solve(rb, fit); y1 = rb @ w1
report("linear", y1)
rem = target - y1
rng = np.random.default_rng(1)
m = fit & (rng.random(len(read)) < 0.25)
X, rr, ww = rb[m], rem[m], np.sqrt(wgt[m])
ra, rv = rng.standard_normal(D + 1) / np.sqrt(D), rng.standard_normal(D + 1) / np.sqrt(D)
for _ in range(15):
    fa = X * (X @ rv)[:, None]; ra = np.linalg.lstsq(fa * ww[:, None], rr * ww, rcond=None)[0]
    fb = X * (X @ ra)[:, None]; rv = np.linalg.lstsq(fb * ww[:, None], rr * ww, rcond=None)[0]
    na, nb = np.linalg.norm(ra), np.linalg.norm(rv); ra, rv = ra * np.sqrt(nb / na), rv * np.sqrt(na / nb)
q = ((rb @ ra) * (rb @ rv))[:, None].astype(np.float32)
F = np.hstack([rb, q]); w2 = solve(F, fit)
report("linear+1product", F @ w2)
