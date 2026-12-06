#!/usr/bin/env python3
"""Receipt: the per-block step that makes fusing blocks by mass the same as one walker (record of December 6, §3a).

(a) Receipts linear in the exponent (a quadratic code): blocks stepping theta <- theta - g/(lam M + m), M <- lam M + m from
    the shared start, fused by mass and charge with the start once at its leaked weight, equal one walker: exact rationals.
(b) Her kind of code (a logistic face in nats, receipts not linear): the same law, 80 blocks, against one walker reading
    every place in order; and the old per-block step (receipt over a leaky root square, rate set for the mean) fused by mass.
Run: python3 onewalker.py  (under a second)."""
from fractions import Fraction as F
import math, random

out = []
def say(*a):
    s = " ".join(str(x) for x in a); out.append(s); print(s)

rng = random.Random(1206)

# (a) exact
B, T, lam, G0, th0 = 8, 12, F(15, 16), F(3), F(1, 2)
reads = [[(F(rng.randint(1, 9), 4), F(rng.randint(-20, 20), 7)) for _ in range(T)] for _ in range(B)]
states = []
for b in range(B):
    M, th = G0, th0
    for m, y in reads[b]:
        g = m * (th - y)                      # the receipt read at the block's own place
        th = th - g / (lam * M + m); M = lam * M + m
    states.append((M, th))
lamT = lam ** T
Gf = sum(M for M, _ in states) - (B - 1) * lamT * G0
thf = (sum(M * th for M, th in states) - (B - 1) * lamT * G0 * th0) / Gf
M, P = G0, G0 * th0                           # one walker: each tick, every block's arrival
for t in range(T):
    M = lam * M + sum(reads[b][t][0] for b in range(B))
    P = lam * P + sum(reads[b][t][0] * reads[b][t][1] for b in range(B))
say("(a) quadratic code, 8 blocks, 12 ticks, leak 15/16: fused mass == one walker:", Gf == M, "| fused place == one walker:", thf == P / M)

# (b) a logistic face in nats; receipts g = (p - y) x, reading mass m = g^2 (the information identity holds in nats)
sig = lambda z: 1 / (1 + math.exp(-z))
wstar, B, per, sections, Gopen = 1.5, 80, 50, 12, 1.0
data = []
for _ in range(sections * B * per):
    x = rng.gauss(0, 1); data.append((x, 1.0 if rng.random() < sig(wstar * x) else 0.0))
def one_walker():
    M, w = Gopen, 0.0; trace = []
    for i, (x, y) in enumerate(data):
        g = (sig(w * x) - y) * x; m = g * g
        w -= g / (M + m); M += m
        if (i + 1) % (B * per) == 0: trace.append(w)
    return trace
def blocks(step):
    G, w = Gopen, 0.0; trace = []; v = [1e-4] * B
    for s in range(sections):
        sec = data[s * B * per:(s + 1) * B * per]
        Ms, ws = [], []
        for b in range(B):
            M, wb = G, w
            for x, y in sec[b * per:(b + 1) * per]:
                g = (sig(wb * x) - y) * x; m = g * g
                if step == "collision":
                    wb -= g / (M + m)
                else:                                  # the old law: receipt over a leaky root square, rate set for the mean
                    v[b] = 0.999 * v[b] + 0.001 * g * g
                    wb -= 0.02 * g / (math.sqrt(v[b]) + 1e-3)
                M += m
            Ms.append(M); ws.append(wb)
        Gn = sum(Ms) - (B - 1) * G
        w = (sum(M * wb for M, wb in zip(Ms, ws)) - (B - 1) * G * w) / Gn
        G = Gn; trace.append(w)
    return trace
ow, fc, fo = one_walker(), blocks("collision"), blocks("old")
say("(b) logistic face, w* = 1.5, 80 blocks x 50 places a section, opening mass one nat per unit squared:")
say("    section:            ", " ".join(f"{s+1:>6d}" for s in range(sections)))
say("    one walker:         ", " ".join(f"{t:6.3f}" for t in ow))
say("    blocks, collision:  ", " ".join(f"{t:6.3f}" for t in fc))
say("    blocks, old step:   ", " ".join(f"{t:6.2f}" if abs(t) < 1e4 else "  diverged" for t in fo))
say(f"    largest gap between fused collision blocks and one walker: {max(abs(a - b) for a, b in zip(ow, fc)):.4f}")

open(__file__.replace("onewalker.py", "onewalker_output.txt"), "w").write("\n".join(out) + "\n")
