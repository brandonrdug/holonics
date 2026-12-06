#!/usr/bin/env python3
"""The opening mass G read by descent on the face's code (record of December 6, section 4d). No inputs; a few minutes.

The world is rare.py's (seed 1). A deep site reads l(x) = ln((n_x + G q_x)/(W + G)); the face is theta_P ln q_P + theta_c l.
With u = ln G, the face's code at the drawn y has the covector

    g = -theta_c (pi_y - sum_x face(x) pi_x),    pi_x = G q_x/(n_x + G q_x), the parent's share of residue x's estimate

(the 1/(W + G) term is common to every residue and cancels in the face's normalizer). u takes the collision step of the face's
own exponent: M <- lam M + g^2, u <- u - g/M, read at each place before its deposit, lam = 1 - 2^-12, M opened at 1. The
read is against the fixed masses of rare.py's sweep. Floats are the ruler's."""
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import rare  # noqa: E402

LAPS = 60
LAM = 1 - 2.0 ** -12


def run(w, thp, thc, G0):
    qP, par, qC, ctx, u_ = w
    c = np.zeros((rare.NC, rare.K)); W = np.zeros(rare.NC)
    u, M = np.log(G0), 1.0
    S = np.zeros(LAPS); Gs = np.zeros(LAPS)
    for k in range(LAPS):
        for b in range(0, rare.PLACES, rare.BATCH):
            i = ctx[k, b:b + rare.BATCH]; pp = qP[par[i]]
            x = (qC[i].cumsum(axis=1) < u_[k, b:b + rare.BATCH, None]).sum(axis=1).clip(max=rare.K - 1)
            G = np.exp(u)
            num = c[i] + G * pp
            l = np.log(num / (W[i, None] + G))
            z = thp * np.log(pp) + thc * l
            z -= z.max(axis=1, keepdims=True)
            face = np.exp(z); face /= face.sum(axis=1, keepdims=True)
            r = np.arange(len(i))
            S[k] += ((np.log(face[r, x]) - np.log(pp[r, x])) / np.log(2)).sum()
            pi = G * pp / num
            g = -thc * (pi[r, x] - (face * pi).sum(axis=1))
            for gi in g:
                M = LAM * M + gi * gi
                u -= gi / M
            np.add.at(c, (i, x), 1); np.add.at(W, i, 1)
            full = W >= rare.CAP
            if full.any():
                c[full] /= 2; W[full] /= 2
        Gs[k] = np.exp(u)
    return S, Gs


w = rare.world(1)
out = [f"Opening mass by descent on the face (rare.py's world, seed 1, {LAPS} laps); saving in bits a lap"]
for thp, thc in ((0.4, 0.6), (0.0, 1.0)):
    fixed = {}
    for G in (2.0, 5.0, 10.0, 20.0, 40.0):
        S, _, _ = rare.run(w, "parent", G, thp, thc)
        fixed[G] = S[:LAPS]
    line = ", ".join(f"G {G:g}: lap 1 {s[0]:.0f}, laps 41-60 {s[40:].mean():.0f}" for G, s in fixed.items())
    out.append(f"  exponent {thc:g}: fixed masses  {line}")
    for G0 in (1.0, 5.0, 40.0):
        S, Gs = run(w, thp, thc, G0)
        out.append(f"    descent from G {G0:4g}: G at laps 1, 5, 20, 60 = {Gs[0]:.1f}, {Gs[4]:.1f}, {Gs[19]:.1f}, {Gs[59]:.1f};"
                   f"  lap 1 {S[0]:.0f}, laps 41-60 {S[40:].mean():.0f}")
print("\n".join(out))
open(__file__.replace("opening_mass.py", "opening_mass_output.txt"), "w").write("\n".join(out) + "\n")
