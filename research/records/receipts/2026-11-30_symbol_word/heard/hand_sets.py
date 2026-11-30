#!/usr/bin/env python3
"""hand_sets.py ROWS HEARD_TSV [GATE]: by kind of plant_sets.py's lines, at answer items 2 and later: where her forced face puts its
mass by set (the reference / its other case / other lowercase letters / other capitals / digits / every other symbol), as the state
gives it and with the heard rows of this read's tick and head added into her lift at GATE (default 1), the term a state already
holds taken off first (a host ruler: a saved state's faces joined by hand, nothing trained)."""
import sys, collections
import numpy as np
rows = [l.rstrip('\n').split('\t') for l in open(sys.argv[1])]
G = float(sys.argv[3]) if len(sys.argv) > 3 else 1.0
info = {}; order = []
for r, (label, known, nxt) in enumerate(rows):
    kind, w, ans0 = label.split(':'); move = known.split(' ')[0]; ans0 = int(ans0)
    head = known.partition(' = ')[0]; n = len(head.split(' ')) - 1
    info[r] = (kind, ans0, n, known)
    if kind not in order: order.append(kind)
lines = [l.rstrip('\n').split('\t') for l in open(sys.argv[2])]
cls_of = {}
for f in lines:
    known = info[int(f[0])][3]
    for s in f[4].split(' '):
        if s and int(s.split(':')[0]) < len(known): cls_of[known[int(s.split(':')[0])]] = int(s.split(':')[1])
lower = {c for ch, c in cls_of.items() if ch.islower()}; upper = {c for ch, c in cls_of.items() if ch.isupper()}; digit = {c for ch, c in cls_of.items() if ch.isdigit()}
ch_of = {c: ch for ch, c in cls_of.items()}
acc = collections.defaultdict(lambda: [0] + [0.0] * 12)
for f in lines:
    r, place, own = int(f[0]), int(f[1]), int(f[2])
    kind, ans0, n, known = info[r]
    if not (place >= ans0 and (place - ans0) % 2 == 0 and 1 <= (place - ans0) // 2 < n): continue
    g0 = next((int(x) for x in f[9:] if ' ' not in x), 0) / 65536.0
    z = np.array([int(x) for x in f[5].split(' ')], dtype=np.float64) / 65536.0
    K = np.array([int(x) for x in f[6].split(' ')], dtype=np.float64) / 2.0**32
    z0 = z - g0 * K
    ch = ch_of.get(own); twin = {cls_of[ch.swapcase()]} if ch and ch.swapcase() != ch and ch.swapcase() in cls_of else set()
    used = {own} | twin
    c = acc[kind]; c[0] += 1
    for j, v in enumerate((z0, z0 + G * K)):
        e = np.exp2(v - v.max()); e /= e.sum()
        parts = [e[own], sum(e[k] for k in twin), sum(e[k] for k in lower - used), sum(e[k] for k in upper - used), sum(e[k] for k in digit - used)]
        for i, x in enumerate(parts): c[1 + 6 * j + i] += x
        c[1 + 6 * j + 5] += 1.0 - sum(parts)
print(f"# gate {G}. items 2 and later. kind, places | her face by set: the reference / its other case / other lowercase letters / other capitals / digits / every other symbol | the same with the rows in her lift")
for kind in order:
    c = acc[kind]; k = c[0]
    if k: print(f"{kind:18s} {k:3d} | " + ' / '.join(f"{x / k:.3f}" for x in c[1:7]) + " | " + ' / '.join(f"{x / k:.3f}" for x in c[7:13]))
