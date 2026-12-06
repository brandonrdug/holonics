#!/usr/bin/env python3
"""Lap noise common to every block, against drift (record of December 6, section 3d). No inputs; seconds.

A target that walks (q a tick), read by S streams a tick in 8 groups (the blocks), n ticks a lap. Each lap adds to every
reading one common offset of spread c (a shared state that moves all blocks' readings at once and is not the target: the heat
among the blocks inside a lap cannot see it). The lag-one excess heat r1 takes that offset for drift and names too short a
memory. The excess at two lags separates them (one and eight laps, eight being the span of the long memory): the slope
s = (V8 - V1)/7 is the drift, the intercept J = V1 - 2s/3 the common noise;
in the lap's whole noise unit, mbar*q = 2s/((1 + J) n^2).
A target that itself jitters from lap to lap is the other case: then the jitter is where the face must be, and a short memory
that follows it is right; the two-lag reading tells the cases apart only with the face's own code beside it (last block).
Floats are the ruler's."""
import numpy as np

rng = np.random.default_rng(7)
S, n, laps = 64, 64, 1200

def make(q, c, target_jitter=0.0):
    T = n * laps
    th = np.cumsum(rng.normal(0, np.sqrt(q), T)) + np.repeat(rng.normal(0, target_jitter, laps), n)
    y = th[:, None] + np.repeat(rng.normal(0, c, laps), n)[:, None] + rng.normal(0, 1, (T, S))
    return th, y

def track(th, y, lam):
    M, P, err = 1e-9, 0.0, []
    for t in range(len(th)):
        M = lam * M + S; P = lam * P + y[t].sum()
        if t > len(th) // 4: err.append((P / M - th[t]) ** 2)
    return np.mean(err)

def law(x):  # (1 - lam)^2/lam = x
    u = (-x + np.sqrt(x * x + 4 * x)) / 2
    return 1 - u

out = []
def p(*a):
    s = " ".join(str(v) for v in a); out.append(s); print(s, flush=True)

for q, c, tj in ((1e-6, 0.0, 0.0), (1e-6, 0.02, 0.0), (0.0, 0.02, 0.0), (1e-6, 0.0, 0.02)):
    th, y = make(q, c, tj)
    Y = y.reshape(laps, n, S); a = n * S
    b = Y.mean(axis=(1, 2)); bj = Y.reshape(laps, n, 8, S // 8).mean(axis=(1, 3))
    Hw = ((a / 8) * ((bj - b[:, None]) ** 2).sum(axis=1) / 7).mean()
    V1 = ((a / 2) * (b[1:] - b[:-1]) ** 2).mean() / Hw - 1
    V8 = ((a / 2) * (b[8:] - b[:-8]) ** 2).mean() / Hw - 1
    s = (V8 - V1) / 7; J = V1 - 2 * s / 3
    V2 = V8
    lam1 = law(3 * max(V1, 1e-12) / n ** 2); lam2 = law(2 * max(s, 1e-12) / ((1 + max(J, 0)) * n ** 2))
    p(f"walk q {q:g}, common lap noise {c:g}, target's own lap jitter {tj:g}: lag-one excess {V1:.3f}, lag-eight {V8:.3f}; slope {s:.3f}, intercept {J:.3f}")
    p(f"   memory from lag one {1/(1-lam1):9.1f} ticks: error {track(th, y, lam1):.3e};"
      f"   from the slope {1/(1-lam2):9.1f} ticks: error {track(th, y, lam2):.3e}")
    for L in (2 ** 6, 2 ** 9, 2 ** 12):
        p(f"   memory {L:5d}: error {track(th, y, 1 - 1 / L):.3e}")
open(__file__.replace("lags.py", "lags_output.txt"), "w").write("\n".join(out) + "\n")
