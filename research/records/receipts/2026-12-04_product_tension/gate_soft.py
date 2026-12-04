#!/usr/bin/env python3
"""A triad's locus as a lock (a ruler, floats; the lead, December 4): whether a linear read of her pair chart r̂′, past a threshold, opens
the founded triads at the decimal product answers and keeps them shut everywhere else (the worked world's other places, prose, rules in
other bases, binary, code, tables), and what the triads' return would then take. Rows: ANSWERS (read-strand-tension at the answers), MIX
and STREAMS (every place). The read is fitted on half the records (a hash of the label), pooled over ticks, and read on the other half.
usage: gate.py ANSWERS MIX MIX_TABLE STREAMS STREAMS_TABLE LEGS.npy"""
import os
import hashlib, re, sys
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../../../tools"))
from tension_ruler import products_of, MATERIAL, FACE

ad, md, mt, sd, st, legs = sys.argv[1:7]
def load(d):
    dims = dict(l.split("\t") for l in open(f"{d}/dims.tsv").read().splitlines())
    dw = int(dims["lambda"])
    rows = [l.rstrip("\n").split("\t") for l in open(f"{d}/rows.tsv")]
    n = len(rows)
    lam = np.fromfile(f"{d}/lambda.i64", dtype="<i8").reshape(n, dw).astype(np.float64) / 2.0**MATERIAL
    read = np.fromfile(f"{d}/read.i32", dtype="<i4").reshape(n, dw).astype(np.float64) / 2.0**FACE
    return rows, lam, read
def answer_places(table):
    out = set()
    for line in open(table):
        w = line.rstrip("\n").split("\t")
        text = (w[1] + w[2]).replace("\\n", "\n")
        for m in re.finditer(r"(?<![0-9])([0-9]+) \* ([0-9]+) = ([0-9]+)", text):
            out.update((w[0], p) for p in range(m.start(3), m.end(3)))
    return out
groups, lams, reads, labels, ticks_ = [], [], [], [], []
ar, al, aread = load(ad)
groups += ["answer"] * len(ar); lams.append(al); reads.append(aread); labels += [r[0] for r in ar]; ticks_ += [int(r[2]) for r in ar]
for d, t in ((md, mt), (sd, st)):
    rows, lam, read = load(d)
    ap = answer_places(t)
    for r in rows:
        kind = r[0].split(":")[0] if not r[0].startswith("train:") else "worked"
        hit = (r[0], int(r[1])) in ap
        if kind == "worked" and hit:
            groups.append("drop")  # a decimal product answer already counted among ANSWERS' rows
        else:
            groups.append(kind + ("-product-answer" if hit else ""))
    lams.append(lam); reads.append(read); labels += [r[0] for r in rows]; ticks_ += [int(r[2]) for r in rows]
lam, read, g = np.vstack(lams), np.vstack(reads), np.array(groups)
keep = g != "drop"
lam, read, g, labels, tick = lam[keep], read[keep], g[keep], np.array(labels)[keep], np.array(ticks_)[keep]
half = np.array([hashlib.sha256(f"half:{l}".encode()).digest()[0] % 2 for l in labels])
fit, held = half == 0, half == 1
target = (g == "answer").astype(float)
rb = np.hstack([read, np.ones((len(read), 1))])
# balanced: the answers and the rest weigh alike in the fit
wgt = np.where(target == 1, 0.5 / target[fit].mean(), 0.5 / (1 - target[fit].mean()))
sw = np.sqrt(wgt[fit])[:, None]
w = np.linalg.lstsq(rb[fit] * sw, target[fit] * sw[:, 0], rcond=None)[0]
y = rb @ w
print(f"GATE rows={len(g)} " + " ".join(f"{k}={(g == k).sum()}" for k in sorted(set(g))))
a, b = np.load(legs)
p = products_of(read, a, b)
for theta in (0.5, 0.7):
    open_ = np.clip(y - theta, 0, None) / max((y[fit & (g == "answer")] - theta).mean(), 1e-9)  # the lock's soft form (Re γ)_+, one at the answers' mean
    print(f"GATE_SOFT theta={theta} " + " ".join(f"{k}={(open_[held & (g == k)] ** 2).mean():.4f}" for k in sorted(set(g))))
    open_ = open_[:, None][:, 0]
    pg = p * open_[:, None]
    ans, oth = held & (g == "answer"), held & (g != "answer")
    ga, go = lam[ans].T @ pg[ans], lam[oth].T @ pg[oth]
    gaf, gof = lam[ans].T @ p[ans], lam[oth].T @ p[oth]
    # the other rows are this sample's; per answer row the diet holds many more other places: the ratio is read a row each
    print(f"GATE_COVECTOR theta={theta} a_row |G_ans|={np.sqrt((ga**2).sum()) / ans.sum():.3e} |G_other|={np.sqrt((go**2).sum()) / oth.sum():.3e} cos={(ga * go).sum() / np.sqrt((ga**2).sum() * (go**2).sum() + 1e-300):+.3f} | ungated |G_ans|={np.sqrt((gaf**2).sum()) / ans.sum():.3e} |G_other|={np.sqrt((gof**2).sum()) / oth.sum():.3e} | power open ans={(pg[ans]**2).sum(1).mean():.3e} other={(pg[oth]**2).sum(1).mean():.3e}", flush=True)
