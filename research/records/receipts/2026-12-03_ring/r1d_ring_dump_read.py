#!/usr/bin/env python3
"""A ring dump read against its founding (a ruler): the digit kernels' pivots and peaks, the other symbols' kernels' peaks, and each
table slot's argmax against the ring's moves. usage: ring_dump_read.py FOUNDING.txt LATER.txt"""
import sys
import numpy as np
RINGS, SLOTS, A = [7, 9, 11, 13], 4, 257
DIG = list(range(20, 30))


def load(p):
    L = open(p).read().split("\n")
    kern = np.array(L[1].split(), dtype=np.float64).reshape(A, sum(RINGS)) / 65536
    tabs = np.array(L[3].split(), dtype=np.float64) / 65536
    out, at = [], 0
    for q in RINGS:
        out.append(tabs[at:at + SLOTS * q ** 3].reshape(SLOTS, q, q, q)); at += SLOTS * q ** 3
    return kern, out


def soft2(x):
    e = np.exp2(x - x.max(-1, keepdims=True)); return e / e.sum(-1, keepdims=True)


for p in sys.argv[1:]:
    kern, tabs = load(p)
    print(f"== {p}")
    at = 0
    for ri, q in enumerate(RINGS):
        K = soft2(kern[:, at:at + q]); at += q
        piv = K[DIG].argmax(1); u = int(piv[1])
        pk = K[DIG].max(1)
        others = [c for c in range(A) if c not in DIG]
        ko = K[others].max(1)
        T = soft2(tabs[ri])
        ui = pow(u, -1, q) if u else 0
        ag = []
        for o, mv in ((0, lambda x, y: (x + y) % q), (1, lambda x, y: (y - x) % q), (2, lambda x, y: (x * y * ui) % q)):
            am = T[o].argmax(-1)
            ag.append(sum(int(am[x, y]) == mv(x, y) for x in range(q) for y in range(q)))
            ag.append(float(np.mean([T[o][x, y, mv(x, y)] for x in range(q) for y in range(q)])))
        print(f"ring {q}: pivots {piv.tolist()} (u·d: {all(int(piv[d]) == (u * d) % q for d in range(10))}); digit peak mean {pk.mean():.3f} min {pk.min():.3f};"
              f" other symbols' peak mean {ko.mean():.3f} (flat {1/q:.3f}), over 2/q at {(ko > 2/q).sum()} of {len(others)}")
        print(f"   tables, argmax on the move / mass at the move, of {q*q} cells: + {ag[0]} {ag[1]:.3f}, - (y-x) {ag[2]} {ag[3]:.3f}, * {ag[4]} {ag[5]:.3f}")
