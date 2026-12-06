#!/usr/bin/env python3
"""What the face pays for a young count site (record of December 6, section 4b, corrected). No inputs; under a minute.

A site counts the arrivals at its context; the face reads it as theta * log((8c + 1)/(8W + K)) beside the other contacts, which
hold the rest of the place, so that a site of infinite counts leaves the face at the place's own law f. Each place's law f is drawn
from one of the site's place kinds; the site's own law p is their mean. Before each deposit the face's excess over its mature
self, KL(f || face), is read exactly at that place, against the second-order law

    (theta^2 / 2) * v * sum_x f(x)(1 - f(x)) / p(x)     nats,   v = the count's inverse reach.

In the first fill v = 1/(W + K/8). Once the store halves at 256 (W stays in [128, 255]) v is sum w^2 / (sum w)^2 over the
arrivals' halved weights, about 1/360, not 1/W. The excess is set beside the Laplace increment ((K - 1)/2) log2((W + 1 + K)/(W + K))
a deposit, the add-back that section 4b first proposed. Floats are the ruler's."""
import numpy as np

K, S, T, CAP = 16, 2000, 1024, 256
LN2 = np.log(2.0)


def run(theta, kinds, conc, integer, seed):
    rng = np.random.default_rng(seed)
    f = rng.dirichlet(np.ones(K) * conc, size=(S, kinds))           # each place kind's law
    p = f.mean(axis=1)                                                # the site's own law
    c = np.zeros((S, K)); W = np.zeros(S); S2 = np.zeros(S); halved = np.zeros(S, bool)
    rows = []
    for t in range(T):
        j = rng.integers(kinds, size=S)
        fj = f[np.arange(S), j]
        lhat = np.log((8 * c + 1) / (8 * W[:, None] + K))
        z = np.log(fj) - theta * np.log(p) + theta * lhat
        z -= z.max(axis=1, keepdims=True)
        face = np.exp(z); face /= face.sum(axis=1, keepdims=True)
        kl = (fj * (np.log(fj) - np.log(face))).sum(axis=1)
        shape = (fj * (1 - fj) / p).sum(axis=1)
        v_young = 1 / (W + K / 8)
        v_naive = 1 / np.maximum(W, 1)
        v_eff = np.where(W > 0, S2 / np.maximum(W, 1) ** 2, 1.0)
        laplace = (K - 1) / 2 * np.log2((W + 1 + K) / (W + K))
        rows.append((W.copy(), halved.copy(), kl, theta ** 2 / 2 * shape, v_young, v_naive, v_eff, laplace))
        u = rng.random(S)
        x = (fj.cumsum(axis=1) < u[:, None]).sum(axis=1)
        c[np.arange(S), x] += 1; W += 1; S2 += 1
        full = W >= CAP
        if full.any():
            if integer:
                c[full] = np.floor(c[full] / 2)
            else:
                c[full] /= 2
            W[full] = c[full].sum(axis=1); S2[full] /= 4; halved |= full
    return rows


def bins(rows, theta):
    W = np.concatenate([r[0] for r in rows]); H = np.concatenate([r[1] for r in rows])
    kl = np.concatenate([r[2] for r in rows]); a = np.concatenate([r[3] for r in rows])
    vy, vn, ve, lap = (np.concatenate([r[i] for r in rows]) for i in (4, 5, 6, 7))
    out = []
    for lo, hi in ((1, 8), (8, 32), (32, 128)):
        m = (~H) & (W >= lo) & (W < hi)
        out.append(f"    first fill W {lo:3d}-{hi - 1:3d}: face {kl[m].mean():.5f}  law {np.mean(a[m] * vy[m]):.5f}  nats a place")
    m = H
    out.append(f"    halved, W 128-255 : face {kl[m].mean():.5f}  law at 1/W {np.mean(a[m] * vn[m]):.5f}  at the reach "
               f"{np.mean(a[m] * ve[m]):.5f}  (mean reach 1/{1 / ve[m].mean():.0f})")
    first = (~H) & (W < 128)
    per_site_face = kl[first].sum() / S / LN2
    per_site_lap = lap[first].sum() / S
    per_site_floor = kl[H].sum() / S / LN2
    per_site_floor_lap = lap[H].sum() / S
    out.append(f"    a site's first fill: face pays {per_site_face:6.2f} bits; Laplace add-back {per_site_lap:6.2f} "
               f"(ratio {per_site_face / per_site_lap:.3f})")
    out.append(f"    after it, {int(H.sum() / S)} deposits: face pays {per_site_floor:6.2f} bits (the floor, standing parts pay "
               f"it too); add-back {per_site_floor_lap:6.2f}")
    return out


out = [f"Count site, K {K}, {S} sites, {T} deposits each, store halves at {CAP}; face excess over its mature self against the law"]
seed = 1
for name, kinds, conc in (("diffuse place (one kind, Dirichlet 1)", 1, 1.0),
                          ("confident place (four kinds, Dirichlet 0.1; the site sees their mean)", 4, 0.1)):
    for integer in (False, True):
        for theta in (0.2, 0.5, 0.8):
            out.append(f"  {name}, {'integer' if integer else 'float'} halving, theta {theta}")
            out += bins(run(theta, kinds, conc, integer, seed), theta)
            seed += 1
print("\n".join(out))
open(__file__.replace("face.py", "face_output.txt"), "w").write("\n".join(out) + "\n")
