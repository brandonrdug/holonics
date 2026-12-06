#!/usr/bin/env python3
"""A trial's exponent in its one lap: the opening mass and the learning cost founding must add back (record of December 6,
section 3e). No inputs; seconds.

Each trial is a part with one exponent, stepped beside the machine for one lap of N readings (mass one each) and founded on what
it saved. Its saving a place is c0 (its true worth) less the face's cost of its exponent being off, (theta_t - theta*)^2/2, plus
the place's own scatter. theta* lies around the family's barycentre with spread sigma_f; the exponent opens there with mass G
and takes the collision step. Found when the saving a place passes the upkeep u. The truth: found when c0 > u.
  measured        the lap's saving as read (it carries the learning cost, which falls on a trial and not on a standing part);
  added back      the lap's saving plus the expected learning cost
                  R(G) = (1/2)ln(1 + N/G) - N/(2(G + N)) + sigma_f^2 G N/(2(G + N)),
                  least at G = 1/sigma_f^2, where it is (1/2)ln(1 + N sigma_f^2).
Floats are the ruler's."""
import numpy as np

rng = np.random.default_rng(11)
N, sf, u, trials, scatter = 512, 0.3, 0.001, 20000, 0.05
c0 = rng.uniform(-0.002, 0.004, trials)
th_star = rng.normal(0, sf, trials)
y = th_star[:, None] + rng.normal(0, 1, (trials, N))

def lap_saving(G):
    csum = np.cumsum(y, axis=1)
    k = np.arange(N)[None, :]
    theta = np.concatenate([np.zeros((trials, 1)), csum[:, :-1]], axis=1) / (G + k)   # before each reading
    cost = ((theta - th_star[:, None]) ** 2 / 2).sum(axis=1)
    return c0 * N - cost + rng.normal(0, scatter * np.sqrt(N), trials), cost.mean()

def R(G): return 0.5 * np.log(1 + N / G) - N / (2 * (G + N)) + sf ** 2 * G * N / (2 * (G + N))

out = []
def p(*a):
    s = " ".join(str(v) for v in a); out.append(s); print(s, flush=True)
truth = c0 > u
p(f"{trials} trials, lap of {N} readings, family spread {sf}, upkeep {u} nats a place; {truth.mean():.3f} worth founding")
for G in (1.0, 4.0, 1 / sf ** 2, 64.0):
    S, cost = lap_saving(G)
    for name, est in (("measured", S / N), ("added back", (S + R(G)) / N)):
        f = est > u
        p(f"  G {G:5.1f} (learning cost read {cost:.2f}, expected {R(G):.2f} nats)  {name:10s}: founded {f.mean():.3f},"
          f" right {np.mean(f == truth):.3f}, worth of the founded {np.sum((c0 - u) * f) * N:8.1f} nats a lap")
open(__file__.replace("opening.py", "opening_output.txt"), "w").write("\n".join(out) + "\n")
