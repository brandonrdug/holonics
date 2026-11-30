#!/usr/bin/env python3
"""lock_sets.py ROWS HEARD_TSV: by kind, the head's share on the right site at answer item 1 and at items 2 and later, with the
record's first place's and another item's at items 2 and later (a host ruler on a saved read of plant_sets.py's lines)."""
import sys, collections
rows = [l.rstrip('\n').split('\t') for l in open(sys.argv[1])]
info = {}; order = []
for r, (label, known, nxt) in enumerate(rows):
    kind, w, ans0 = label.split(':'); move = known.split(' ')[0]; ans0 = int(ans0)
    head = known.partition(' = ')[0]; first = len(move) + 1; n = len(head.split(' ')) - 1
    src = [first + 2 * i for i in range(n)]
    info[r] = (kind, ans0, src if move == 'copy' else src[::-1], set(src))
    if kind not in order: order.append(kind)
acc = collections.defaultdict(lambda: [0, 0.0, 0.0, 0.0])
for line in open(sys.argv[2]):
    f = line.rstrip('\n').split('\t'); r, place = int(f[0]), int(f[1])
    kind, ans0, src, items = info[r]
    if place < ans0 or (place - ans0) % 2 or (place - ans0) // 2 >= len(src): continue
    n = (place - ans0) // 2; c = acc[(kind, min(n, 1))]; c[0] += 1
    for s in f[4].split(' '):
        if not s: continue
        site, cls, share = s.split(':'); site = int(site); p = int(share) / 2.0**63
        if site == src[n]: c[1] += p
        elif site in items: c[2] += p
        elif site == 0: c[3] += p
print("# kind | item 1: places, the right site | items 2 and later: places, the right site / another item of the line / the record's first place")
for kind in order:
    a, b = acc[(kind, 0)], acc[(kind, 1)]
    print(f"{kind:18s} | {a[0]:3d} {a[1] / a[0]:.3f} | {b[0]:3d} {b[1] / b[0]:.3f} / {b[2] / b[0]:.3f} / {b[3] / b[0]:.3f}")
