#!/usr/bin/env python3
"""Where crossings factorize (Yang-Baxter), the masses are the leading mode of the graph of fusions.

usage: mass_modes.py

For the simply-laced affine Toda theories the mass vector is the Perron-Frobenius eigenvector of the Dynkin diagram's
incidence (Freeman 1991; Braden, Corrigan, Dorey and Sasaki 1990). This ruler reads that eigenvector for A_n, where the
masses are 2 m sin(pi a / (n + 1)), and for E8, whose two lightest masses stand in the ratio 2 cos(pi / 5) (Zamolodchikov 1989,
the Ising chain in a field; Coldea and colleagues read about 1.6 in CoNb2O6 in 2010). It then checks the fusion triangle
m_c^2 = m_a^2 + m_b^2 + 2 m_a m_b cos U on A_n, where particles a and b fuse to c = a + b at the fusing angle
U = pi (a + b) / (n + 1) (the Lorentz law of cosines at the imaginary rapidity i U).
"""
import numpy as np


def pf(adj):
    w, v = np.linalg.eigh(adj)
    x = np.abs(v[:, -1])
    return w[-1], x / x.min()


n = 7
A = np.zeros((n, n))
for i in range(n - 1):
    A[i, i + 1] = A[i + 1, i] = 1
lam, x = pf(A)
m = np.sin(np.pi * np.arange(1, n + 1) / (n + 1))
print(f"A_{n}: leading eigenvalue {lam:.6f} (2 cos(pi/{n + 1}) = {2 * np.cos(np.pi / (n + 1)):.6f});"
      f" largest gap to sin(pi a/(n+1)) {np.abs(x - m / m.min()).max():.1e}")
worst = 0.0
for a in range(1, n + 1):
    for b in range(1, n + 1 - a):
        c = a + b
        ma, mb, mc = m[a - 1], m[b - 1], m[c - 1]
        U = np.pi * (a + b) / (n + 1)  # the fusing angle
        worst = max(worst, abs(mc ** 2 - (ma ** 2 + mb ** 2 + 2 * ma * mb * np.cos(U))))
print(f"A_{n}: fusion triangles a + b -> a + b, largest defect {worst:.1e}")
# E8: a chain 1-2-3-4-5-6-7 with node 8 on node 5 (from the long end), the Dynkin diagram with arms 1, 2 and 4.
E = np.zeros((8, 8))
for i, j in [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (4, 7)]:
    E[i, j] = E[j, i] = 1
lam, x = pf(E)
s = np.sort(x)
print(f"E8: leading eigenvalue {lam:.6f} (2 cos(pi/30) = {2 * np.cos(np.pi / 30):.6f}); masses over the lightest:",
      " ".join(f"{v:.4f}" for v in s))
print(f"E8: second over first {s[1]:.6f} against 2 cos(pi/5) = {2 * np.cos(np.pi / 5):.6f}")
