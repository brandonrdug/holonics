#!/usr/bin/env python3
"""lock_mixed_parts.py ROWS HEARD_TSV KIND: for one kind of the planted mixed lines, by the item's index, the head's share on the
right site / another item of the line / the record's first place / her answer's earlier places / elsewhere (a host ruler)."""
import sys, collections
rows = [l.rstrip('\n').split('\t') for l in open(sys.argv[1])]
info = {}
for r, (label, known, nxt) in enumerate(rows):
    kind, w, ans0 = label.split(':'); move = known.split(' ')[0]; ans0 = int(ans0)
    if kind != sys.argv[3]: continue
    head = known.partition(' = ')[0]; first = len(move) + 1; n = len(head.split(' ')) - 1
    src = [first + 2 * i for i in range(n)]
    info[r] = (ans0, src if move == 'copy' else src[::-1], set(src))
acc = collections.defaultdict(lambda: [0] + [0.0] * 5)
for line in open(sys.argv[2]):
    f = line.rstrip('\n').split('\t'); r, place = int(f[0]), int(f[1])
    if r not in info: continue
    ans0, src, items = info[r]
    if place < ans0 or (place - ans0) % 2 or (place - ans0) // 2 >= len(src): continue
    n = (place - ans0) // 2; c = acc[n]; c[0] += 1
    for s in f[4].split(' '):
        if not s: continue
        site, cls, share = s.split(':'); site = int(site); p = int(share) / 2.0**63
        c[1 + (0 if site == src[n] else 1 if site in items else 2 if site == 0 else 3 if site >= ans0 else 4)] += p
for n in sorted(acc):
    c = acc[n]; print(f"  {sys.argv[3]:18s} item {n + 1} | " + ' / '.join(f"{x / c[0]:.3f}" for x in c[1:]))
