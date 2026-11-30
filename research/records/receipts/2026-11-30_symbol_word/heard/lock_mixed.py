#!/usr/bin/env python3
"""lock_mixed.py ROWS HEARD_TSV: the head's share on the right SITE at each answer item of the planted mixed lines (plant_mixed.py; a
host ruler on a saved read), by kind and by the item's index, then the record's first place's share the same way."""
import sys, collections
rows = [l.rstrip('\n').split('\t') for l in open(sys.argv[1])]
info = {}; order = []
for r, (label, known, nxt) in enumerate(rows):
    kind, w, ans0 = label.split(':'); move = known.split(' ')[0]; ans0 = int(ans0)
    head = known.partition(' = ')[0]; first = len(move) + 1; n = len(head.split(' ')) - 1
    src = [first + 2 * i for i in range(n)]
    info[r] = (kind, ans0, src if move == 'copy' else src[::-1])
    if kind not in order: order.append(kind)
acc = collections.defaultdict(lambda: [0, 0.0, 0.0])
for line in open(sys.argv[2]):
    f = line.rstrip('\n').split('\t'); r, place = int(f[0]), int(f[1])
    kind, ans0, src = info[r]
    if place < ans0 or (place - ans0) % 2 or (place - ans0) // 2 >= len(src): continue
    n = (place - ans0) // 2; c = acc[(kind, n)]; c[0] += 1
    for s in f[4].split(' '):
        if not s: continue
        site, cls, share = s.split(':'); p = int(share) / 2.0**63
        if int(site) == src[n]: c[1] += p
        if int(site) == 0: c[2] += p
print("# kind (lines) | the right site's share at answer items 1 to 5 | the record's first place's share at items 1 to 5")
for kind in order:
    k = acc[(kind, 0)][0]
    print(f"{kind:18s} ({k}) | " + ' '.join(f"{acc[(kind, n)][1] / acc[(kind, n)][0]:.3f}" for n in range(5)) + " | " + ' '.join(f"{acc[(kind, n)][2] / acc[(kind, n)][0]:.3f}" for n in range(5)))
