#!/usr/bin/env python3
"""Triads founded with their key (a ruler, floats; the lead, December 4): legs α, β located where the tension at a locus leads (every
tick's rows of ANSWERS together, one half of the records by a hash of the label; every count to JMAX kept whose last triad still removes
held power), and the third leg γ the key: Re γ = c (y − ½), y the least-squares read of her pair chart r̂′ (with a one) that tells the
locus's rows (1) from every other place's (0) of MIX and STREAMS, the two classes weighed alike, so the key fits on the locus's side of
the midpoint of the two targets; c sets γ's mean at the locus to √2 (the founding's constant leg); Im γ = 0. Prints the key's open share by
stream on the held half and the gated products' power at the locus and elsewhere. Written as OUT.legs for `found-crossing`.
usage: found_lock.py ANSWERS MIX MIX_TABLE STREAMS STREAMS_TABLE OUT [JMAX]"""
import os
import hashlib, re, sys
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../../../tools"))
from tension_ruler import locate, products_of, removed, MATERIAL, FACE

ad, md, mt, sd, st, out = sys.argv[1:7]
jmax = int(sys.argv[7]) if len(sys.argv) > 7 else 40
def load(d):
    dims = dict(l.split("\t") for l in open(f"{d}/dims.tsv").read().splitlines())
    dw = int(dims["lambda"])
    rows = [l.rstrip("\n").split("\t") for l in open(f"{d}/rows.tsv")]
    n = len(rows)
    lam = np.fromfile(f"{d}/lambda.i64", dtype="<i8").reshape(n, dw).astype(np.float64) / 2.0**MATERIAL
    read = np.fromfile(f"{d}/read.i32", dtype="<i4").reshape(n, dw).astype(np.float64) / 2.0**FACE
    return rows, lam, read
def answer_places(table):
    o = set()
    for line in open(table):
        w = line.rstrip("\n").split("\t")
        text = (w[1] + w[2]).replace("\\n", "\n")
        for m in re.finditer(r"(?<![0-9])([0-9]+) \* ([0-9]+) = ([0-9]+)", text):
            o.update((w[0], p) for p in range(m.start(3), m.end(3)))
    return o
halfof = lambda labels: np.array([hashlib.sha256(f"half:{l}".encode()).digest()[0] % 2 for l in labels])
# the legs, where the tension leads
ar, al, aread = load(ad)
dw = aread.shape[1]
afit = halfof([r[0] for r in ar]) == 0
print(f"FOUND_LOCK answers={len(ar)} fit={afit.sum()}", flush=True)
a, b = locate(aread[afit], al[afit], jmax)
prev, keep = 0.0, 0
for j in range(1, jmax + 1):
    sh = removed(products_of(aread, a[:j], b[:j]), al, afit, ~afit)
    if sh - prev > 0 and keep == j - 1:
        keep = j
    if j in (1, 5, 10, 20, 30, 40) or j == jmax:
        print(f"FOUND_LOCK_J {j} held={sh:.4f} gain={sh - prev:+.4f}", flush=True)
    prev = sh
a, b = a[:keep], b[:keep]
# the key, where the locus is
reads, groups, labels = [aread], ["answer"] * len(ar), [r[0] for r in ar]
for d, t in ((md, mt), (sd, st)):
    rows, _, read = load(d)
    ap = answer_places(t)
    for r in rows:
        kind = "worked" if r[0].startswith("train:") else r[0].split(":")[0]
        hit = (r[0], int(r[1])) in ap
        groups.append("drop" if kind == "worked" and hit else kind + ("-product-answer" if hit else ""))
        labels.append(r[0])
    reads.append(read)
read, g = np.vstack(reads), np.array(groups)
keepm = g != "drop"
read, g, labels = read[keepm], g[keepm], np.array(labels)[keepm]
half = halfof(labels)
fit, held = half == 0, half == 1
target = (g == "answer").astype(float)
rb = np.hstack([read, np.ones((len(read), 1))])
wgt = np.where(target == 1, 0.5 / target[fit].mean(), 0.5 / (1 - target[fit].mean()))
sw = np.sqrt(wgt[fit])
wl = np.linalg.lstsq(rb[fit] * sw[:, None], target[fit] * sw, rcond=None)[0]
y = rb @ wl
c = np.sqrt(2.0) / (y[fit & (g == "answer")] - 0.5).mean()
gamma = c * (y - 0.5)
print("FOUND_LOCK_KEY open " + " ".join(f"{k}={(gamma[held & (g == k)] > 0).mean():.4f}" for k in sorted(set(g))) + f" | c={c:.3f}", flush=True)
p = products_of(read, a, b) * np.clip(gamma, 0, None)[:, None]
pw = (p ** 2).sum(1)
print("FOUND_LOCK_POWER " + " ".join(f"{k}={pw[held & (g == k)].mean():.3e}" for k in sorted(set(g))), flush=True)
# scaled as the founding scales the legs (power 2 at the locus's fit rows), the key at its own scale
rba = np.hstack([aread, np.ones((len(aread), 1))])
for legs in (a, b):
    power = (np.abs(rba[afit] @ legs.T) ** 2).sum(axis=0) / afit.sum()
    legs *= np.sqrt(2.0 / power)[:, None]
j = keep
chart = np.zeros((6 * j, dw)); bias = np.zeros(6 * j)
chart[0:j], chart[j:2 * j], chart[2 * j:3 * j], chart[3 * j:4 * j] = a.real[:, :dw], a.imag[:, :dw], b.real[:, :dw], b.imag[:, :dw]
bias[0:j], bias[j:2 * j], bias[2 * j:3 * j], bias[3 * j:4 * j] = a.real[:, dw], a.imag[:, dw], b.real[:, dw], b.imag[:, dw]
chart[4 * j:5 * j] = c * wl[:dw]
bias[4 * j:5 * j] = c * (wl[dw] - 0.5)
words = np.concatenate([np.rint(chart * 2.0**MATERIAL).ravel(), np.rint(bias * 2.0**FACE)])
assert np.abs(words).max() < 2**31, "a located leg past its 32-bit word"
words.astype("<i4").tofile(out + ".legs")
np.save(out + ".npy", np.stack([a, b]))
np.save(out + ".key.npy", np.concatenate([c * wl[:dw], [c * (wl[dw] - 0.5)]]))
print(f"FOUND_LOCK_WRITTEN triads={j} legs={out}.legs entries={len(words)} largest_chart={np.abs(chart).max():.3f} largest_bias={np.abs(bias).max():.3f}")
