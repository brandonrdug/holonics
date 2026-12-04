#!/usr/bin/env python3
"""What periods her circles' turns hold (a ruler; the lead, December 4): from read-strand-states' gates (γ at every site, last tick),
each circle's turn angle θ = arg γ. A circle's turn is the Cayley point γ̂(q) = ((4 − q²) + 4iq)/(4 + q²) of a rational q, a rational point
of the unit circle, which returns to 1 after n turns only for n = 1 and 4 (q = 0, ±2). For the clocks (|γ| ≥ 0.99, the same at every
site): θ in turns of the circle, its period P = round(1/θ) in places, the miss after one lap (P θ − 1, in turns), the laps until the
misses add to half a step (1/(2P) of a turn), and the circle's amplitude by then (|γ| to that many places). For the gated circles: their
turns by band. usage: turns.py DIR"""
import sys, numpy as np
d = sys.argv[1]; C = 544; ticks = 4
rows = [l.split("\t") for l in open(f"{d}/rows.tsv").read().splitlines()]
g = np.fromfile(f"{d}/gates_{ticks-1}.i64", dtype="<i8").reshape(len(rows), 2*C).astype(float)/2**30
z = g[:, :C] + 1j * g[:, C:]; mg = np.abs(z); th = np.angle(z) / (2 * np.pi)        # turns
clocks = np.median(mg, 0) > 0.99
print(f"{d}: {len(rows)} sites; clocks {clocks.sum()}")
print("clocks: |γ|, turn θ (turns), its spread over sites, period P (places), miss a lap (turns), laps to half a step, amplitude by then")
for c in np.where(clocks)[0]:
    t = abs(np.median(th[:, c])); P = round(1 / t); miss = P * t - 1; laps = 0.5 / (P * abs(miss)); amp = np.median(mg[:, c]) ** (laps * P)
    print(f"  circle {c:3d}: |γ| {np.median(mg[:, c]):.4f}  θ {t:.5f}  spread {th[:, c].std():.1e}  P {P:3d}  miss {miss:+.2e}  laps {laps:6.1f}  amplitude {amp:.1e}")
gt = th[:, ~clocks]; gm = mg[:, ~clocks]
print(f"gated circles: |turn| median {np.median(np.abs(gt)):.4f} turns, 90th {np.percentile(np.abs(gt), 90):.4f}; "
      f"per circle the spread of its turn over sites: median {np.median(gt.std(0)):.4f} turns")
hist, edges = np.histogram(np.abs(gt), bins=[0, 0.01, 0.02, 0.05, 0.1, 0.15, 0.2, 0.25, 0.3, 0.4, 0.5])
print("gated turns |θ| by band (share of circle-sites): " + ", ".join(f"{edges[i]:.2f}-{edges[i+1]:.2f} {hist[i]/hist.sum():.3f}" for i in range(len(hist))))
