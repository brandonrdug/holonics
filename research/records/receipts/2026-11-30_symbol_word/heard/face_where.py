#!/usr/bin/env python3
"""face_where.py ROWS HEARD_TSV [FLOOR]: by kind of plant_sets.py's lines, at answer items 2 and later where the head's share on the
right site stands at FLOOR or more (default 0: every place): where her forced face puts its mass: the reference / its other case /
the line's other symbols / other lowercase letters / other capitals / digits / every other symbol (a host ruler on a saved read)."""
import sys, collections
import numpy as np
rows = [l.rstrip('\n').split('\t') for l in open(sys.argv[1])]
floor = float(sys.argv[3]) if len(sys.argv) > 3 else 0.0
info = {}; order = []
for r, (label, known, nxt) in enumerate(rows):
    kind, w, ans0 = label.split(':'); move = known.split(' ')[0]; ans0 = int(ans0)
    head = known.partition(' = ')[0]; first = len(move) + 1; n = len(head.split(' ')) - 1
    src = [first + 2 * i for i in range(n)]
    info[r] = (kind, ans0, src if move == 'copy' else src[::-1], src, known)
    if kind not in order: order.append(kind)
lines = [l.rstrip('\n').split('\t') for l in open(sys.argv[2])]
cls_of = {}
for f in lines:
    known = info[int(f[0])][4]
    for s in f[4].split(' '):
        if s and int(s.split(':')[0]) < len(known): cls_of[known[int(s.split(':')[0])]] = int(s.split(':')[1])
lower = {c for ch, c in cls_of.items() if ch.islower()}; upper = {c for ch, c in cls_of.items() if ch.isupper()}; digit = {c for ch, c in cls_of.items() if ch.isdigit()}
acc = collections.defaultdict(lambda: [0] + [0.0] * 7)
for f in lines:
    r, place, own = int(f[0]), int(f[1]), int(f[2])
    kind, ans0, src, plain, known = info[r]
    if place < ans0 or (place - ans0) % 2 or (place - ans0) // 2 >= len(src): continue
    n = (place - ans0) // 2
    if n < 1: continue
    right = sum(int(s.split(':')[2]) / 2.0**63 for s in f[4].split(' ') if s and int(s.split(':')[0]) == src[n])
    if right < floor: continue
    z = np.array([int(x) for x in f[5].split(' ')], dtype=np.float64) / 65536.0; e = np.exp2(z - z.max()); e /= e.sum()
    ch = known[src[n]]; twin = {cls_of[ch.swapcase()]} if ch.swapcase() != ch and ch.swapcase() in cls_of else set()
    line = {cls_of[known[s]] for s in plain} - {own}
    used = {own} | twin | line
    c = acc[kind]; c[0] += 1
    parts = [e[own], sum(e[k] for k in twin), sum(e[k] for k in line), sum(e[k] for k in lower - used), sum(e[k] for k in upper - used), sum(e[k] for k in digit - used)]
    for i, x in enumerate(parts): c[1 + i] += x
    c[7] += 1.0 - sum(parts)
print(f"# items 2 and later where the right site holds {floor} or more. kind, places | her face: the reference / its other case / the line's other symbols / other lowercase letters / other capitals / digits / every other symbol")
for kind in order:
    c = acc[kind]; k = c[0]
    if k: print(f"{kind:18s} {k:3d} | " + ' / '.join(f"{x / k:.3f}" for x in c[1:]))
