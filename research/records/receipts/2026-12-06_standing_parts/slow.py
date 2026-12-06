#!/usr/bin/env python3
"""How wide a slow crystal's mantissas must be (record of December 6, section 4g). No inputs; about a minute.

A site over K = 9 residues reads 100,000 arrivals from a fixed law: peaked (Dirichlet 0.2) or flat (Dirichlet 2), 300 sites each.
The fast crystal is today's store: integer counts halved (floor) when their total reaches 256. What each halving drops,
c - (c >> 1) a residue, goes to a slow crystal of b-bit mantissas with one shared scale e: added as d / 2^e with stochastic
rounding, and when a mantissa would pass 2^b - 1 the scale rises by one and every mantissa halves with stochastic rounding.
Each crystal is read as (m + 1/2)/(M + K/2), and its error as KL(p || estimate) in nats, turned into the reach it is worth,
(K - 1)/(2 KL). Floats are the ruler's."""
import numpy as np

K, S, N = 9, 300, 100_000
BITS = (5, 6, 8, 10, 12)
rng = np.random.default_rng(3)


def read(m, p):
    q = (m + 0.5) / (m.sum(axis=1, keepdims=True) + K / 2)
    return (p * np.log(p / q)).sum(axis=1).mean()


def run(conc):
    p = rng.dirichlet(np.ones(K) * conc, size=S); p = np.maximum(p, 1e-9); p /= p.sum(axis=1, keepdims=True)
    x = (p.cumsum(axis=1)[:, None, :] < rng.random((S, N))[:, :, None]).sum(axis=2).clip(max=K - 1)
    c = np.zeros((S, K), dtype=np.int64)
    slow = {b: (np.zeros((S, K)), np.zeros(S, dtype=np.int64)) for b in BITS}
    r = np.arange(S)
    for t in range(N):
        c[r, x[:, t]] += 1
        full = c.sum(axis=1) >= 256
        if full.any():
            drop = c[full] - (c[full] >> 1)
            c[full] >>= 1
            for b, (m, e) in slow.items():
                top = 2 ** b - 1
                add = drop / (2.0 ** e[full])[:, None]
                add = np.floor(add) + (rng.random(add.shape) < add - np.floor(add))
                mm = m[full] + add
                while True:
                    over = (mm > top).any(axis=1)
                    if not over.any():
                        break
                    h = mm[over] / 2
                    mm[over] = np.floor(h) + (rng.random(h.shape) < h - np.floor(h))
                    idx = np.flatnonzero(full)[over]
                    e[idx] += 1
                m[full] = mm
    out = {"fast (today's halved counts)": read(c.astype(float), p)}
    for b, (m, e) in slow.items():
        out[f"slow, {b}-bit mantissas (mean total {m.sum(axis=1).mean():.0f})"] = read(m, p)
    return out


lines = [f"Slow crystal width: K {K}, {S} sites, {N} arrivals each; error KL in nats and the reach it is worth"]
for name, conc in (("peaked law (Dirichlet 0.2)", 0.2), ("flat law (Dirichlet 2)", 2.0)):
    lines.append(f"  {name}")
    for k, v in run(conc).items():
        lines.append(f"    {k:42s} KL {v:.5f}  reach {(K - 1) / (2 * v):7.0f}")
print("\n".join(lines))
open(__file__.replace("slow.py", "slow_output.txt"), "w").write("\n".join(lines) + "\n")
