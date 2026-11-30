#!/usr/bin/env python3
"""heard_by_hand.py ROWS HEARD_TSV [GATE]: by kind of planted lines, at answer items 2 and later and at the line's end: her forced
face on the reference as the state gives it, with the heard rows of this read's tick and head added into her lift at GATE (default 1;
her logits plus GATE times the rows' pairing, the term a state already holds taken off first), and as a second face under one budget
of mass, (1 - GATE) hers + GATE the head's shares summed by symbol (a host ruler: a saved state's faces joined by hand, nothing
trained)."""
import sys, collections
import numpy as np
rows = [l.rstrip('\n').split('\t') for l in open(sys.argv[1])]
G = float(sys.argv[3]) if len(sys.argv) > 3 else 1.0
info = {}; order = []
for r, (label, known, nxt) in enumerate(rows):
    kind, w, ans0 = label.split(':'); move = known.split(' ')[0]; ans0 = int(ans0)
    head = known.partition(' = ')[0]; n = len(head.split(' ')) - 1
    info[r] = (kind, ans0, n, len(known))
    if kind not in order: order.append(kind)
acc = collections.defaultdict(lambda: [0, 0.0, 0.0, 0.0])
for line in open(sys.argv[2]):
    f = line.rstrip('\n').split('\t'); r, place, own = int(f[0]), int(f[1]), int(f[2])
    kind, ans0, n, end = info[r]
    if place == end: key = (kind, 'end')
    elif place >= ans0 and (place - ans0) % 2 == 0 and 1 <= (place - ans0) // 2 < n: key = (kind, 'items')
    else: continue
    g0 = next((int(x) for x in f[9:] if ' ' not in x), 0) / 65536.0
    z = np.array([int(x) for x in f[5].split(' ')], dtype=np.float64) / 65536.0
    K = np.array([int(x) for x in f[6].split(' ')], dtype=np.float64) / 2.0**32
    z0 = z - g0 * K
    def face(v): e = np.exp2(v - v.max()); return e[own] / e.sum()
    pi = sum(int(s.split(':')[2]) for s in f[4].split(' ') if s and int(s.split(':')[1]) == own) / 2.0**63
    c = acc[key]; c[0] += 1; p = face(z0); c[1] += p; c[2] += face(z0 + G * K); c[3] += (1 - G) * p + G * pi
print(f"# gate {G}. kind | items 2 and later: places, her face on the reference / with the rows in her lift / as a second face | the line's end: places, the same three")
for kind in order:
    a, b = acc[(kind, 'items')], acc[(kind, 'end')]
    three = lambda c: f"{c[0]:3d} {c[1] / c[0]:.3f} / {c[2] / c[0]:.3f} / {c[3] / c[0]:.3f}" if c[0] else "  0 -"
    print(f"{kind:18s} | {three(a)} | {three(b)}")
