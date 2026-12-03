#!/usr/bin/env python3
"""How far a ring's density carries a figure, read from its symbols' located kernels (the record's section 4.2).

usage: ring_reach.py KERNELS [--bits G]      one line a ring and symbol: q <TAB> symbol <TAB> K(0) ... K(q-1)
       ring_reach.py --self-test

A ring's step on a density over Z/q is the stride's permutation and then a mix by the written symbol's kernel K_c.  In
harmonics that step is out^(k) = K_c^(k) p^(b k), so a symbol fades harmonic k by |K_c^(k)| and by nothing else: a kernel at
one point fades nothing (a turn), a flat kernel leaves nothing, and a figure of L symbols is held to a half where the mean
fade stands at 2^(-1/L) or over (0.84 for four symbols, 0.89 for six).  Beside it, the bound a positive mix puts on Hilbert's
projective metric, (Kmax - Kmin)/(Kmax + Kmin).  Entries are masses, or with --bits G codes on 2^(-G) bits (mass 2^(-code)).
A ruler: floats are the ruler's, and nothing here is machinery.
"""
import collections
import sys

import numpy as np


def fades(K):
    """|K^(k)| for k = 1 .. q-1 of a kernel of masses over Z/q"""
    K = np.asarray(K, dtype=float)
    K = K / K.sum()
    return np.abs(np.fft.fft(K))[1:]


def report(rings):
    print("ring: symbols | mean fade a symbol over the harmonics k != 0 | least symbol's | symbols held to a half, ln(1/2)/ln(fade) |"
          " least peak over floor k and (k - 1)/(k + 1)")
    for q in sorted(rings):
        fs = np.array([fades(K).mean() for _, K in rings[q]])
        ks = [max(K) / max(min(K), 1e-300) for _, K in rings[q]]
        kmin = min(ks)
        mean = fs.mean()
        reach = "none" if mean <= 1e-9 else ("every length" if mean >= 1 - 1e-12 else f"{np.log(0.5) / np.log(mean):.1f}")
        print(f"  {q:3d}: {len(fs):3d} | {mean:.3f} | {fs.min():.3f} | {reach} | {kmin:.3g}, {(kmin - 1) / (kmin + 1):.3f}")


if len(sys.argv) > 1 and sys.argv[1] == "--self-test":
    q = 11
    point = [[1.0 if x == c else 0.0 for x in range(q)] for c in range(10)]
    flat = [[1.0 / q] * q for _ in range(10)]
    geo = [[0.5 ** min((x - c) % q, (c - x) % q) for x in range(q)] for c in range(10)]
    assert np.allclose([fades(K).mean() for K in point], 1.0)
    assert np.allclose([fades(K).mean() for K in flat], 0.0)
    report({11: list(enumerate(point))}); report({11: list(enumerate(flat))}); report({11: list(enumerate(geo))})
    print("self-test holds: a point kernel fades nothing, a flat one leaves nothing")
    sys.exit(0)

bits = None
args = sys.argv[1:]
if "--bits" in args:
    i = args.index("--bits"); bits = int(args[i + 1]); del args[i:i + 2]
rings = collections.defaultdict(list)
for line in open(args[0]):
    w = line.rstrip("\n").split("\t")
    if len(w) < 3 or line.startswith("#"):
        continue
    v = np.array(w[2].split(), dtype=float)
    if bits is not None:
        v = 2.0 ** (-v / 2.0 ** bits)
    assert len(v) == int(w[0]), f"ring {w[0]} symbol {w[1]}: {len(v)} entries"
    rings[int(w[0])].append((w[1], v))
report(rings)
