#!/usr/bin/env python3
"""Keyed triads founded against the diet (a ruler; the lead, December 4): quiet legs α, β (located on the answers' tension with every
other place of the worked world, five streams and the store's held text, on both streams, entered as rows to leave as they stand), and the
key (linear plus one product of two real reads of r̂′, located to open at the answers and stay shut at those places), then the premise at
the diet's composition: the covector on W_T from the answers and from every other place, each group weighed by its share of the diet's
places (TERRAIN the arithmetic terrain's share, the store's text the rest; groups within each by their sample counts).
usage: found_diet.py ANSWERS MIX MIX_T STREAMS STREAMS_T KMIX KSTR KSTORE J OUT TERRAIN..."""
import os
import hashlib, re, sys
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../../../tools"))
from tension_ruler import locate, products_of, MATERIAL, FACE
D = 224
ad, md, mt, sd, st, kmix, kstr, kstore, J, out = sys.argv[1:11]
J = int(J); terrains = [float(x) for x in sys.argv[11:]] or [0.04]
def load(d, rf="rows.tsv", tf="read.i32", lf="lambda.i64"):
    rows = [l.rstrip("\n").split("\t") for l in open(f"{d}/{rf}")]; n = len(rows)
    read = np.fromfile(f"{d}/{tf}", dtype="<i4").reshape(n, D).astype(np.float32) / 2.0**FACE
    lam = np.fromfile(f"{d}/{lf}", dtype="<i8").reshape(n, D).astype(np.float32) / 2.0**MATERIAL
    return rows, read, lam
def answer_places(table):
    o = set()
    for line in open(table):
        w = line.rstrip("\n").split("\t"); text = (w[1] + w[2]).replace("\\n", "\n")
        for m in re.finditer(r"(?<![0-9])([0-9]+) \* ([0-9]+) = ([0-9]+)", text):
            o.update((w[0], p) for p in range(m.start(3), m.end(3)))
    return o
R, L, G, LB, TER = [], [], [], [], []
ar, aread, alam = load(ad); R.append(aread); L.append(alam); G += ["answer"] * len(ar); LB += [r[0] for r in ar]; TER += [True] * len(ar)
ap = answer_places(mt) | answer_places(st)
for d, kd in ((md, kmix), (sd, kstr), (None, kstore)):
    for dd, rf, tf, lf, pre in ((d, "rows.tsv", "read.i32", "lambda.i64", ""), (kd, "known_rows.tsv", "known_read.i32", "known_lambda.i64", "known-")):
        if dd is None:
            dd = kd
        rows, read, lam = load(dd, rf, tf, lf)
        for r in rows:
            store = r[0].startswith("store:")
            kind = ("store-" + r[0].split(":")[1]) if store else ("worked" if r[0].startswith("train:") else r[0].split(":")[0])
            hit = pre == "" and (r[0], int(r[1])) in ap
            G.append("drop" if (kind == "worked" and hit) else pre + kind + ("-product-answer" if hit else "")); LB.append(r[0]); TER.append(not store)
        R.append(read); L.append(lam)
    if d is None:
        break
read, lam, g, lb, ter = np.vstack(R), np.vstack(L), np.array(G), np.array(LB), np.array(TER)
keep = g != "drop"; read, lam, g, lb, ter = read[keep], lam[keep], g[keep], lb[keep], ter[keep]
half = np.array([hashlib.sha256(f"half:{l}".encode()).digest()[0] % 2 for l in lb]); fit, held = half == 0, half == 1
isans = g == "answer"
print(f"FOUND_DIET rows={len(g)} answers={isans.sum()} terrain_rows={(ter & ~isans).sum()} store_rows={(~ter).sum()}", flush=True)
rng = np.random.default_rng(0)
# quiet legs: the answers' covector, every other place asked to stand (a thinned sample of the others for the locator)
sub = fit & (isans | (rng.random(len(g)) < 0.15))
lt = np.where(isans[:, None], lam, 0).astype(np.float64)
a, b = locate(read[sub].astype(np.float64), lt[sub], J)
# the key: linear plus one product of two real reads, the two classes weighed alike
rb = np.hstack([read, np.ones((len(read), 1), np.float32)])
target = isans.astype(np.float64)
wgt = np.where(isans, 0.5 / target[fit].mean(), 0.5 / (1 - target[fit].mean()))
def solve(F, m):
    sw = np.sqrt(wgt[m]).astype(np.float32); A = F[m] * sw[:, None]
    return np.linalg.solve((A.T @ A).astype(np.float64) + 1e-6 * np.eye(F.shape[1]), (A.T @ (target[m] * sw)).astype(np.float64))
w1 = solve(rb, fit); rem = target - rb @ w1
m = fit & (rng.random(len(g)) < 0.25); X, rr, ww = rb[m].astype(np.float64), rem[m], np.sqrt(wgt[m])
ra, rv = rng.standard_normal(D + 1) / np.sqrt(D), rng.standard_normal(D + 1) / np.sqrt(D)
for _ in range(15):
    fa = X * (X @ rv)[:, None]; ra = np.linalg.lstsq(fa * ww[:, None], rr * ww, rcond=None)[0]
    fb = X * (X @ ra)[:, None]; rv = np.linalg.lstsq(fb * ww[:, None], rr * ww, rcond=None)[0]
    na, nb = np.linalg.norm(ra), np.linalg.norm(rv); ra, rv = ra * np.sqrt(nb / na), rv * np.sqrt(na / nb)
q = ((rb @ ra) * (rb @ rv)).astype(np.float64)
F = np.hstack([rb, q[:, None].astype(np.float32)]); w = solve(F, fit); y = F @ w
theta = np.quantile(y[fit & isans], 0.08)
c = np.sqrt(2.0) / (y[fit & isans] - theta).mean()
kappa = c * (y - theta)
op = kappa > 0
groups = sorted(set(g) - {"answer"})
print("FOUND_DIET_KEY open answers=%.3f " % op[held & isans].mean() + " ".join(f"{k}={op[held & (g == k)].mean():.5f}" for k in groups), flush=True)
# scale the legs as the founding scales them, then the gated products and the covector on W_T by group
rba = rb[isans].astype(np.float64)
for legs in (a, b):
    power = (np.abs(rba[fit[isans]] @ legs.T) ** 2).sum(axis=0) / fit[isans].sum()
    legs *= np.sqrt(2.0 / power)[:, None]
p = products_of(read.astype(np.float64), a, b)  # [n][2J] re, im
ct = p * np.clip(kappa, 0, None)[:, None]
pa = (ct[isans] ** 2).sum(1).mean()
print("FOUND_DIET_POWER answers=%.3e " % pa + " ".join(f"{k}={(ct[g == k] ** 2).sum(1).mean():.3e}" for k in groups), flush=True)
Ga = lam[isans & held].astype(np.float64).T @ ct[isans & held] / (isans & held).sum()  # a row's mean
for terr in terrains:
    # each other row weighed by its group's diet share a row: the terrain's share split over its groups by count, the store's likewise
    tw = np.zeros(len(g))
    for side, share in ((ter & ~isans, terr), (~ter, 1 - terr)):
        tw[side & held] = share / max((side & held).sum(), 1)
    Go = lam[held & ~isans].astype(np.float64).T @ (ct[held & ~isans] * tw[held & ~isans][:, None])
    # the answers' share of the diet's places: the terrain's share times the answers' share of the worked world's places (2.3%) times
    # the worked world's share of the terrain's rows here
    wshare = ((g == "worked") & ter & held).sum() / max((ter & ~isans & held).sum(), 1)
    ans_share = terr * wshare * 0.023
    GA = Ga * ans_share
    cos = (GA * Go).sum() / (np.linalg.norm(GA) * np.linalg.norm(Go) + 1e-300)
    print(f"FOUND_DIET_COVECTOR terrain={terr} answers' share of places={ans_share:.5f} |G_ans|={np.linalg.norm(GA):.3e} |G_other|={np.linalg.norm(Go):.3e} ratio={np.linalg.norm(GA) / max(np.linalg.norm(Go), 1e-300):.3f} cos={cos:+.3f}", flush=True)
# the legs file: α, β and the key's rows (γ linear, δ ε the product)
chart = np.zeros((10 * J, D)); bias = np.zeros(10 * J)
for base, v in ((0, a), (2 * J, b)):
    chart[base:base + J], chart[base + J:base + 2 * J] = v.real[:, :D], v.imag[:, :D]
    bias[base:base + J], bias[base + J:base + 2 * J] = v.real[:, D], v.imag[:, D]
gam = c * w[:D + 1].copy(); gam[D] -= c * theta
delta, eps = c * w[D + 1] * ra, rv
s_ = np.sqrt(np.abs(delta[:D]).max() / max(np.abs(eps[:D]).max(), 1e-30)); delta, eps = delta / s_, eps * s_
chart[4 * J:5 * J] = gam[:D]; bias[4 * J:5 * J] = gam[D]
chart[6 * J:7 * J] = delta[:D]; bias[6 * J:7 * J] = delta[D]
chart[8 * J:9 * J] = eps[:D]; bias[8 * J:9 * J] = eps[D]
words = np.concatenate([np.rint(chart * 2.0**MATERIAL).ravel(), np.rint(bias * 2.0**FACE)])
assert np.abs(words).max() < 2**31
words.astype("<i4").tofile(out + ".legs")
print(f"FOUND_DIET_WRITTEN triads={J} entries={len(words)}")
