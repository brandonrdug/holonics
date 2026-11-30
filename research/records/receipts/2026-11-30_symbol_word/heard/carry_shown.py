#!/usr/bin/env python3
"""carry_shown.py ROWS HEARD_TSV [FLOOR]: by kind of plant_sets.py's lines, at answer items 2 and later where the head's share on the
right site stands at FLOOR or more (default 3/4): how far the reference symbol stands above the other symbols of its own set, in that
set's own spread, in three pairings of the read (the heard rows, the head's value through its value chart, the head's value through
the tick's return) and in the place's own logits; and her face on the reference there (a host ruler on a saved read)."""
import sys, collections
import numpy as np
rows = [l.rstrip('\n').split('\t') for l in open(sys.argv[1])]
floor = float(sys.argv[3]) if len(sys.argv) > 3 else 0.75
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
sets = {'lower': [c for ch, c in cls_of.items() if ch.islower()], 'upper': [c for ch, c in cls_of.items() if ch.isupper()], 'digit': [c for ch, c in cls_of.items() if ch.isdigit()]}
def stand(v, own, members):
    o = np.array([v[c] for c in members if c != own], dtype=np.float64); sd = o.std()
    return (v[own] - o.mean()) / sd if sd > 0 else 0.0, float(v[own] > o.max())
acc = collections.defaultdict(lambda: [0] + [0.0] * 9)
for f in lines:
    r, place, own = int(f[0]), int(f[1]), int(f[2])
    kind, ans0, src, plain, known = info[r]
    if place < ans0 or (place - ans0) % 2 or (place - ans0) // 2 >= len(src): continue
    n = (place - ans0) // 2
    if n < 1: continue
    right = sum(int(s.split(':')[2]) / 2.0**63 for s in f[4].split(' ') if s and int(s.split(':')[0]) == src[n])
    if right < floor: continue
    ch = known[src[n]]; members = sets['lower' if ch.islower() else 'upper' if ch.isupper() else 'digit']
    c = acc[kind]; c[0] += 1
    for i, col in enumerate((6, 7, 8, 5)):
        v = [int(x) for x in f[col].split(' ')]
        a, b = stand(v, own, members); c[1 + 2 * i] += a; c[2 + 2 * i] += b
    z = np.array([int(x) for x in f[5].split(' ')], dtype=np.float64) / 65536.0; e = np.exp2(z - z.max()); c[9] += e[own] / e.sum()
print(f"# items 2 and later where the right site holds {floor} or more. kind, places | the reference above its set's other symbols, in their spread (and the share of places it stands above them all, a ruler): the heard rows | the head's value by its value chart | by the tick's return | the place's logits | her face on the reference")
for kind in order:
    c = acc[kind]; k = c[0]
    if k: print(f"{kind:18s} {k:3d} | " + ' | '.join(f"{c[1 + 2 * i] / k:6.2f} ({c[2 + 2 * i] / k:.2f})" for i in range(4)) + f" | {c[9] / k:.3f}")
