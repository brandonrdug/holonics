#!/usr/bin/env python3
"""Legs founded where her tension leads (a ruler, floats; the lead, December 4): on a `read-strand-tension` directory, triads' legs
located on every tick's rows together (the legs are every tick's, as a triad reads r̂′ at each tick) of the fit half of the records (a hash
of the label), one after another on the remainder, up to JMAX; each count's products read on the held half (the return fitted on the fit
half). The count founded is the largest J whose last triad still removes held power (its saving holds where it was not located): the
founding's size by its saving, not a number handed in. Written as OUT.legs for `found-crossing` (charts A, B, G and their biases on the
material's and the faces' grains), scaled as `tension_ruler.py found` scales them.
usage: found_strand.py DIR OUT [JMAX]"""
import os
import hashlib, sys
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../../../tools"))
from tension_ruler import locate, products_of, removed, MATERIAL, FACE

d, out = sys.argv[1], sys.argv[2]
jmax = int(sys.argv[3]) if len(sys.argv) > 3 else 40
dims = dict(l.split("\t") for l in open(f"{d}/dims.tsv").read().splitlines())
dw, ticks = int(dims["lambda"]), int(dims["ticks"])
rows = [l.rstrip("\n").split("\t") for l in open(f"{d}/rows.tsv")]
n = len(rows)
lam = np.fromfile(f"{d}/lambda.i64", dtype="<i8").reshape(n, dw).astype(np.float64) / 2.0**MATERIAL
read = np.fromfile(f"{d}/read.i32", dtype="<i4").reshape(n, dw).astype(np.float64) / 2.0**FACE
tick = np.array([int(r[2]) for r in rows])
half = np.array([hashlib.sha256(f"half:{r[0]}".encode()).digest()[0] % 2 for r in rows])
fit, held = half == 0, half == 1
print(f"FOUND_STRAND rows={n} fit={fit.sum()} held={held.sum()} ticks={ticks} width={dw} power_by_tick=" + ",".join(f"{(lam[tick == t] ** 2).sum() / (tick == t).sum():.3e}" for t in range(ticks)))
print(f"FOUND_STRAND_BASE chart_linear_held={removed(read, lam, fit, held):.4f}", flush=True)
a, b = locate(read[fit], lam[fit], jmax)
prev, keep = 0.0, 0
for j in range(1, jmax + 1):
    feats = products_of(read, a[:j], b[:j])
    sh = removed(feats, lam, fit, held)
    by = " ".join(f"t{t}={removed(feats, lam, fit & (tick == t), held & (tick == t)):.4f}" for t in range(ticks))
    print(f"FOUND_STRAND_J {j} held={sh:.4f} gain={sh - prev:+.4f} {by}", flush=True)
    if sh - prev > 0 and keep == j - 1:
        keep = j
    prev = sh
a, b = a[:keep], b[:keep]
rb = np.hstack([read, np.ones((n, 1))])
for legs in (a, b):
    power = (np.abs(rb[fit] @ legs.T) ** 2).sum(axis=0) / fit.sum()
    legs *= np.sqrt(2.0 / power)[:, None]
j = keep
chart = np.zeros((6 * j, dw)); bias = np.zeros(6 * j)
chart[0:j], chart[j:2 * j], chart[2 * j:3 * j], chart[3 * j:4 * j] = a.real[:, :dw], a.imag[:, :dw], b.real[:, :dw], b.imag[:, :dw]
bias[0:j], bias[j:2 * j], bias[2 * j:3 * j], bias[3 * j:4 * j] = a.real[:, dw], a.imag[:, dw], b.real[:, dw], b.imag[:, dw]
bias[4 * j:5 * j] = np.sqrt(2.0)
words = np.concatenate([np.rint(chart * 2.0**MATERIAL).ravel(), np.rint(bias * 2.0**FACE)])
assert np.abs(words).max() < 2**31, "a located leg past its 32-bit word"
words.astype("<i4").tofile(out + ".legs")
np.save(out + ".npy", np.stack([a, b]))
print(f"FOUND_STRAND_WRITTEN triads={j} legs={out}.legs entries={len(words)} largest_chart={np.abs(chart).max():.3f} largest_bias={np.abs(bias).max():.3f}")
