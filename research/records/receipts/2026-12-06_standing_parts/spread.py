#!/usr/bin/env python3
"""The family's spread read from its counts, and the exponent and the mass stepped together (record of December 6, section 4e).
No inputs; about a minute.

rare.py's world. (1) After 40 laps of deposits (halving at 256, the second count sum w^2 kept: +1 a deposit, /4 at a halving),
the pooled moment read over the sites with W at or above a floor:

    X_s = sum_x (p_s(x) - q(x))^2 / q(x),  v_s = sum w^2 / (sum w)^2,  A = sum_s X_s/(K - 1),  V = sum_s v_s,  G = (n - A)/(A - V)

from E[X_s]/(K - 1) = (1 + v_s G)/(1 + G) under a family spread G (the true spread is 20).
(2) The face ln q_P + theta (l - ln q_P) with theta stepped by its covector -(d_y - sum face d), d = l - ln q_P, by the collision
step, and G three ways: fixed at 5; stepped with it (rare.py's covector, its own mass); read from the counts at each lap's end.
Saving in bits a lap. Floats are the ruler's."""
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import rare  # noqa: E402

LAM = 1 - 2.0 ** -12
LAPS = 40


def moment_read(c, W, S2, qP, par, floor):
    m = W >= floor
    p = c[m] / W[m, None]; q = qP[par[m]]
    A = ((p - q) ** 2 / q).sum() / (rare.K - 1); V = (S2[m] / W[m] ** 2).sum(); n = m.sum()
    return (n - A) / (A - V), int(n)


def run(w, mode):
    qP, par, qC, ctx, u_ = w
    c = np.zeros((rare.NC, rare.K)); W = np.zeros(rare.NC); S2 = np.zeros(rare.NC)
    th, Mth, u, Mu = 0.6, 1.0, np.log(5.0), 1.0
    S = np.zeros(LAPS); tr = []
    for k in range(LAPS):
        for b in range(0, rare.PLACES, rare.BATCH):
            i = ctx[k, b:b + rare.BATCH]; pp = qP[par[i]]; r = np.arange(len(i))
            x = (qC[i].cumsum(axis=1) < u_[k, b:b + rare.BATCH, None]).sum(axis=1).clip(max=rare.K - 1)
            G = np.exp(u); num = c[i] + G * pp
            d = np.log(num / (W[i, None] + G)) - np.log(pp)
            z = np.log(pp) + th * d; z -= z.max(axis=1, keepdims=True)
            f = np.exp(z); f /= f.sum(axis=1, keepdims=True)
            S[k] += ((np.log(f[r, x]) - np.log(pp[r, x])) / np.log(2)).sum()
            gth = -(d[r, x] - (f * d).sum(axis=1))
            pi = G * pp / num; gu = -th * (pi[r, x] - (f * pi).sum(axis=1))
            for a, bb in zip(gth, gu):
                Mth = LAM * Mth + a * a; th -= a / Mth
                if mode == "stepped with the exponent":
                    Mu = LAM * Mu + bb * bb; u -= bb / Mu
            np.add.at(c, (i, x), 1); np.add.at(W, i, 1); np.add.at(S2, i, 1)
            full = W >= rare.CAP
            if full.any():
                c[full] /= 2; W[full] /= 2; S2[full] /= 4
        if mode == "read from the counts":
            g, n = moment_read(c, W, S2, qP, par, 16)
            if n > 50:
                u = np.log(max(g, 0.1))
        tr.append((th, np.exp(u)))
    return S, tr, (c, W, S2)


out = ["The family's spread from its counts (true 20), and the exponent and the mass together; rare.py's world, 40 laps"]
for seed in (1, 2):
    w = rare.world(seed)
    out.append(f"  seed {seed}")
    for mode in ("fixed at 5", "stepped with the exponent", "read from the counts"):
        S, tr, state = run(w, mode)
        path = ", ".join(f"lap {k + 1} exponent {tr[k][0]:.2f} G {tr[k][1]:.1f}" for k in (0, 4, 19, 39))
        out.append(f"    G {mode:26s} {path};  lap 1 {S[0]:.0f}, laps 31-40 {S[30:].mean():.0f}")
    c, W, S2 = state
    for floor in (2, 16, 128):
        g, n = moment_read(c, W, S2, w[0], w[1], floor)
        out.append(f"    moment read over {n:5d} sites with W >= {floor:3d}: G = {g:.2f}")
print("\n".join(out))
open(__file__.replace("spread.py", "spread_output.txt"), "w").write("\n".join(out) + "\n")
