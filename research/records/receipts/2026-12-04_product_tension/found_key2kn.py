#!/usr/bin/env python3
"""Keyed triads' legs with a key of two products (a ruler; the lead, December 4): α, β the located legs of LEGS.npy (scaled to power 2 at
the answers, as the founding scales them); the key κ = γ + δ ε, Re κ = c (y − θ), y the balanced least-squares read of [r̄, Re q, Im q]
(r̄ the pair chart with a one, q = (a·r̄)(b·r̄) one product located on the locus indicator's remainder after the linear read) over the
answers of ANSWERS and every place of MIX and STREAMS; θ the answers' 8th percentile on the fit half (92% open), c setting κ's mean at the
answers to √2. Prints the open shares by stream on the held half; writes OUT.legs (10J × D, then 10J biases) for `found-crossing`.
usage: found_key2kn.py ANSWERS MIX MIX_T STREAMS STREAMS_T LEGS.npy OUT [KNOWN_DIR...] (the known streams' sites as places to leave shut)"""
import os
import hashlib, re, sys
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../../../tools"))
from tension_ruler import locate, products_of, MATERIAL, FACE
ad, md, mt, sd, st, legsf, out = sys.argv[1:8]
def load(d):
    dims = dict(l.split("\t") for l in open(f"{d}/dims.tsv").read().splitlines()); dw = int(dims["lambda"])
    rows = [l.rstrip("\n").split("\t") for l in open(f"{d}/rows.tsv")]; n = len(rows)
    return rows, np.fromfile(f"{d}/read.i32", dtype="<i4").reshape(n, dw).astype(np.float64) / 2.0**FACE
def answer_places(table):
    o = set()
    for line in open(table):
        w = line.rstrip("\n").split("\t"); text = (w[1] + w[2]).replace("\\n", "\n")
        for m in re.finditer(r"(?<![0-9])([0-9]+) \* ([0-9]+) = ([0-9]+)", text):
            o.update((w[0], p) for p in range(m.start(3), m.end(3)))
    return o
ar, aread = load(ad)
dw = aread.shape[1]
reads, groups, labels = [aread], ["answer"] * len(ar), [r[0] for r in ar]
for d, t in ((md, mt), (sd, st)):
    rows, read = load(d); ap = answer_places(t)
    for r in rows:
        kind = "worked" if r[0].startswith("train:") else r[0].split(":")[0]
        hit = (r[0], int(r[1])) in ap
        groups.append("drop" if kind == "worked" and hit else kind + ("-product-answer" if hit else ""))
        labels.append(r[0])
    reads.append(read)
# every known stream's site (which every open place reads) is a place the key must leave shut
for d in sys.argv[8:]:
    rows = [l.rstrip("\n").split("\t") for l in open(f"{d}/known_rows.tsv")]
    kread = np.fromfile(f"{d}/known_read.i32", dtype="<i4").reshape(len(rows), dw).astype(np.float64) / 2.0**FACE
    for r in rows:
        groups.append("known-" + ("worked" if r[0].startswith("train:") else r[0].split(":")[0]))
        labels.append(r[0])
    reads.append(kread)
read, g = np.vstack(reads), np.array(groups)
keep = g != "drop"; read, g, labels = read[keep], g[keep], np.array(labels)[keep]
half = np.array([hashlib.sha256(f"half:{l}".encode()).digest()[0] % 2 for l in labels])
fit, held = half == 0, half == 1
target = (g == "answer").astype(float)
wgt = np.where(target == 1, 0.5 / target[fit].mean(), 0.5 / (1 - target[fit].mean()))
sw = np.sqrt(wgt[fit])
rb = np.hstack([read, np.ones((len(read), 1))])
w1 = np.linalg.lstsq(rb[fit] * sw[:, None], target[fit] * sw, rcond=None)[0]
rem = (target - rb @ w1)[:, None]
sub = np.random.default_rng(0).random(len(read)) < 0.35
# one product of two REAL reads, q = (a·r̄)(b·r̄), by alternating least squares on the remainder (each half-step the exact solve), so the
# key stays real and its product carries no imaginary part into c^T
m = fit & sub
X, rr, ww = rb[m], rem[m, 0], np.sqrt(wgt[m])
rng = np.random.default_rng(1)
ra, rbv = rng.standard_normal(dw + 1) / np.sqrt(dw), rng.standard_normal(dw + 1) / np.sqrt(dw)
for _ in range(20):
    fa = X * (X @ rbv)[:, None]
    ra = np.linalg.lstsq(fa * ww[:, None], rr * ww, rcond=None)[0]
    fb = X * (X @ ra)[:, None]
    rbv = np.linalg.lstsq(fb * ww[:, None], rr * ww, rcond=None)[0]
    na, nb = np.linalg.norm(ra), np.linalg.norm(rbv)
    ra, rbv = ra * np.sqrt(nb / na), rbv * np.sqrt(na / nb)
q = ((rb @ ra) * (rb @ rbv))[:, None]
f = np.hstack([rb, q])
w = np.linalg.lstsq(f[fit] * sw[:, None], target[fit] * sw, rcond=None)[0]
y = f @ w
theta = np.quantile(y[fit & (g == "answer")], 0.08)
c = np.sqrt(2.0) / (y[fit & (g == "answer")] - theta).mean()
print("FOUND_KEY2K open " + " ".join(f"{k}={(y[held & (g == k)] > theta).mean():.4f}" for k in sorted(set(g))) + f" | theta={theta:.3f} c={c:.3f}", flush=True)
# κ = γ + δ ε: Re γ = c (r̄·w_lin − θ); δ ε = c (w_re − i w_im) (a·r̄)(b·r̄), so Re(δ ε) = c (w_re Re q + w_im Im q)
gam = c * w[:dw + 1].copy(); gam[dw] -= c * theta
delta = (c * w[dw + 1] * ra).astype(complex)
eps = rbv.astype(complex)
# the key's two legs at one power, as the founding scales a product's legs
s_ = np.sqrt(np.abs(delta[:dw]).max() / max(np.abs(eps[:dw]).max(), 1e-30))
delta, eps = delta / s_, eps * s_
a, b = np.load(legsf)
J = len(a)
rba = np.hstack([aread, np.ones((len(aread), 1))])
afit = np.array([hashlib.sha256(f"half:{r[0]}".encode()).digest()[0] % 2 for r in ar]) == 0
for legs in (a, b):
    power = (np.abs(rba[afit] @ legs.T) ** 2).sum(axis=0) / afit.sum()
    legs *= np.sqrt(2.0 / power)[:, None]
chart = np.zeros((10 * J, dw)); bias = np.zeros(10 * J)
for base, v in ((0, a), (2 * J, b)):
    chart[base:base + J], chart[base + J:base + 2 * J] = v.real[:, :dw], v.imag[:, :dw]
    bias[base:base + J], bias[base + J:base + 2 * J] = v.real[:, dw], v.imag[:, dw]
chart[4 * J:5 * J] = gam[:dw]; bias[4 * J:5 * J] = gam[dw]
for base, v in ((6 * J, delta), (8 * J, eps)):
    chart[base:base + J], chart[base + J:base + 2 * J] = v.real[:dw], v.imag[:dw]
    bias[base:base + J], bias[base + J:base + 2 * J] = v.real[dw], v.imag[dw]
words = np.concatenate([np.rint(chart * 2.0**MATERIAL).ravel(), np.rint(bias * 2.0**FACE)])
assert np.abs(words).max() < 2**31, "a located leg past its 32-bit word"
words.astype("<i4").tofile(out + ".legs")
print(f"FOUND_KEY2K_WRITTEN triads={J} entries={len(words)} largest_chart={np.abs(chart).max():.3f} largest_bias={np.abs(bias).max():.3f}")
