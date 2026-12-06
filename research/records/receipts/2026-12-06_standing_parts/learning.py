#!/usr/bin/env python3
"""A count site's learning a lap (record of December 6, section 4b). No inputs; about a minute.

A Laplace site (one count a residue at the start) reads laps of n arrivals from a law p over K residues. Its sequential code
less the code at p, summed over each lap and averaged over sites, against ((K - 1)/2) log2((N + n + K)/(N + K)), N the arrivals
before the lap. Floats are the ruler's."""
import numpy as np

rng = np.random.default_rng(1)
K, laps, n, reps = 16, 6, 4000, 400
inc = np.zeros(laps)
for r in range(reps):
    p = rng.dirichlet(np.ones(K) * 0.5)
    x = rng.choice(K, size=laps * n, p=p)
    c = np.ones(K)
    reg = np.zeros(laps * n)
    for i, s in enumerate(x):
        reg[i] = -np.log2(c[s] / c.sum()) + np.log2(p[s]); c[s] += 1
    inc += reg.reshape(laps, n).sum(axis=1)
inc /= reps
out = [f"Laplace site, K {K}, laps of {n} arrivals, {reps} sites (law drawn from Dirichlet 1/2): learning a lap in bits, read against predicted"]
for k in range(laps):
    pred = (K - 1) / 2 * np.log2(((k + 1) * n + K) / (k * n + K))
    out.append(f"  lap {k + 1}: {inc[k]:6.1f}  {pred:6.1f}")
print("\n".join(out))
open(__file__.replace("learning.py", "learning_output.txt"), "w").write("\n".join(out) + "\n")
