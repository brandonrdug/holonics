#!/usr/bin/env python3
"""Legs that stay quiet off the locus, beside a located key (a ruler; the lead, December 4): α, β located on the answers' tension
(ANSWERS, every tick, the fit half of the records) with every other place of MIX and STREAMS entered as rows whose covector is taken as
zero (weight one), so the products are small where they do not serve; J of them; the key's rows (γ, δ, ε) and biases copied from KEYLEGS
(found_key2r.py's OUT.legs). Prints the held share at the answers and the products' power at the answers and elsewhere; writes OUT.legs.
usage: quiet_legs.py ANSWERS MIX MIX_T STREAMS STREAMS_T KEYLEGS J OUT"""
import os
import hashlib, re, sys
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../../../tools"))
from tension_ruler import locate, products_of, removed, MATERIAL, FACE
ad, md, mt, sd, st, keylegs, J, out = sys.argv[1:9]
J = int(J)
def load(d):
    dims = dict(l.split("\t") for l in open(f"{d}/dims.tsv").read().splitlines()); dw = int(dims["lambda"])
    rows = [l.rstrip("\n").split("\t") for l in open(f"{d}/rows.tsv")]; n = len(rows)
    lam = np.fromfile(f"{d}/lambda.i64", dtype="<i8").reshape(n, dw).astype(np.float64) / 2.0**MATERIAL
    return rows, lam, np.fromfile(f"{d}/read.i32", dtype="<i4").reshape(n, dw).astype(np.float64) / 2.0**FACE
def answer_places(table):
    o = set()
    for line in open(table):
        w = line.rstrip("\n").split("\t"); text = (w[1] + w[2]).replace("\\n", "\n")
        for m in re.finditer(r"(?<![0-9])([0-9]+) \* ([0-9]+) = ([0-9]+)", text):
            o.update((w[0], p) for p in range(m.start(3), m.end(3)))
    return o
halfof = lambda labels: np.array([hashlib.sha256(f"half:{l}".encode()).digest()[0] % 2 for l in labels]) == 0
ar, al, aread = load(ad)
dw = aread.shape[1]
oreads, olabels = [], []
for d, t in ((md, mt), (sd, st)):
    rows, _, read = load(d); ap = answer_places(t)
    keepm = np.array([not (r[0].startswith("train:") and (r[0], int(r[1])) in ap) for r in rows])
    oreads.append(read[keepm]); olabels += [r[0] for r, k in zip(rows, keepm) if k]
oread = np.vstack(oreads)
read = np.vstack([aread, oread])
lam = np.vstack([al, np.zeros((len(oread), dw))])
isans = np.concatenate([np.ones(len(al), bool), np.zeros(len(oread), bool)])
fit = np.concatenate([halfof([r[0] for r in ar]), halfof(olabels)])
print(f"QUIET answers={len(al)} others={len(oread)} J={J}", flush=True)
a, b = locate(read[fit], lam[fit], J)
p = products_of(read, a, b)
sh = removed(p[isans], al, fit[isans], ~fit[isans])
print(f"QUIET held_share_at_answers={sh:.4f} power answers={(p[isans] ** 2).sum(1).mean():.3e} elsewhere={(p[~isans] ** 2).sum(1).mean():.3e}", flush=True)
rba = np.hstack([aread, np.ones((len(aread), 1))])
afit = fit[isans]
for legs in (a, b):
    power = (np.abs(rba[afit] @ legs.T) ** 2).sum(axis=0) / afit.sum()
    legs *= np.sqrt(2.0 / power)[:, None]
kw = np.fromfile(keylegs, dtype="<i4").astype(np.int64)
J0 = len(kw) // (10 * (dw + 1))
kchart, kbias = kw[:10 * J0 * dw].reshape(10 * J0, dw), kw[10 * J0 * dw:]
chart = np.zeros((10 * J, dw), dtype=np.int64); bias = np.zeros(10 * J, dtype=np.int64)
for base, v in ((0, a), (2 * J, b)):
    chart[base:base + J] = np.rint(v.real[:, :dw] * 2.0**MATERIAL); chart[base + J:base + 2 * J] = np.rint(v.imag[:, :dw] * 2.0**MATERIAL)
    bias[base:base + J] = np.rint(v.real[:, dw] * 2.0**FACE); bias[base + J:base + 2 * J] = np.rint(v.imag[:, dw] * 2.0**FACE)
for q in range(4, 10):  # the key's rows (γ, δ, ε, real and imaginary), the same for every triad
    chart[q * J:(q + 1) * J] = kchart[q * J0]
    bias[q * J:(q + 1) * J] = kbias[q * J0]
words = np.concatenate([chart.ravel(), bias])
assert np.abs(words).max() < 2**31
words.astype("<i4").tofile(out + ".legs")
print(f"QUIET_WRITTEN triads={J} entries={len(words)}")
