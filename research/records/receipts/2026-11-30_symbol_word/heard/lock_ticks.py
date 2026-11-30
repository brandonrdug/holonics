#!/usr/bin/env python3
"""lock_ticks.py ROWS OUT_PREFIX HEAD: by kind of plant_sets.py's lines, at answer items 2 and later: one head's share on the right
site at ticks 1, 2 and 3, the count of those ticks at which it holds half or more, and her forced face on the reference (and on her
set's symbols together) parted by that count (a host ruler on saved reads of the three ticks)."""
import sys, collections
import numpy as np
rows = [l.rstrip('\n').split('\t') for l in open(sys.argv[1])]
info = {}; order = []
for r, (label, known, nxt) in enumerate(rows):
    kind, w, ans0 = label.split(':'); move = known.split(' ')[0]; ans0 = int(ans0)
    head = known.partition(' = ')[0]; first = len(move) + 1; n = len(head.split(' ')) - 1
    src = [first + 2 * i for i in range(n)]
    info[r] = (kind, ans0, src if move == 'copy' else src[::-1], src, known)
    if kind not in order: order.append(kind)
right = collections.defaultdict(lambda: [0.0] * 3); face = {}; cls_of = {}
for t in (1, 2, 3):
    for line in open(f"{sys.argv[2]}_{t}_{sys.argv[3]}/heard.tsv"):
        f = line.rstrip('\n').split('\t'); r, place, own = int(f[0]), int(f[1]), int(f[2])
        kind, ans0, src, plain, known = info[r]
        for s in f[4].split(' '):
            if s and int(s.split(':')[0]) < len(known): cls_of[known[int(s.split(':')[0])]] = int(s.split(':')[1])
        if place < ans0 or (place - ans0) % 2 or (place - ans0) // 2 >= len(src): continue
        n = (place - ans0) // 2
        if n < 1: continue
        right[(r, place)][t - 1] = sum(int(s.split(':')[2]) / 2.0**63 for s in f[4].split(' ') if s and int(s.split(':')[0]) == src[n])
        if t == 3:
            z = np.array([int(x) for x in f[5].split(' ')], dtype=np.float64) / 65536.0; e = np.exp2(z - z.max()); face[(r, place)] = (e / e.sum(), own, known[src[n]])
sets = [{c for ch, c in cls_of.items() if ch.islower()}, {c for ch, c in cls_of.items() if ch.isupper()}, {c for ch, c in cls_of.items() if ch.isdigit()}]
acc = collections.defaultdict(lambda: dict(n=0, t=np.zeros(3), by=[[0, 0.0, 0.0] for _ in range(4)]))
for (r, place), sh in right.items():
    e, own, ch = face[(r, place)]; members = sets[0 if ch.islower() else 1 if ch.isupper() else 2]
    c = acc[info[r][0]]; c['n'] += 1; c['t'] += sh; k = sum(x >= 0.5 for x in sh)
    c['by'][k][0] += 1; c['by'][k][1] += e[own]; c['by'][k][2] += sum(e[m] for m in members)
print(f"# head {sys.argv[3]}, items 2 and later. kind, places | the right site at ticks 1 / 2 / 3 | by the count of those ticks holding half or more (0, 1, 2, 3): places, her face on the reference, on her set's symbols together")
for kind in order:
    c = acc[kind]; k = c['n']
    print(f"{kind:18s} {k:3d} | " + ' / '.join(f"{x / k:.3f}" for x in c['t']) + " | " + '   '.join((f"{m:3d} {a / m:.3f} {b / m:.3f}" if m else "  0 -     -    ") for m, a, b in c['by']))
