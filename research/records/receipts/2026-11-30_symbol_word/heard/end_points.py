#!/usr/bin/env python3
"""end_points.py ROWS HEARD_TSV: by kind of plant_sets.py's lines, where the head's share stands at the line's end place (the place
that writes the line's end): the record's first place / a source item / the sign / an answer item / the move's word / a space (a
host ruler on a saved read)."""
import sys, collections
rows = [l.rstrip('\n').split('\t') for l in open(sys.argv[1])]
info = {}; order = []
for r, (label, known, nxt) in enumerate(rows):
    kind, w, ans0 = label.split(':'); ans0 = int(ans0); move = known.split(' ')[0]
    head = known.partition(' = ')[0]; first = len(move) + 1; n = len(head.split(' ')) - 1
    info[r] = (kind, ans0, [first + 2 * i for i in range(n)], len(known))
    if kind not in order: order.append(kind)
acc = collections.defaultdict(lambda: [0] + [0.0] * 6)
for line in open(sys.argv[2]):
    f = line.rstrip('\n').split('\t'); r, place = int(f[0]), int(f[1]); kind, ans0, src, end = info[r]
    if place != end: continue
    c = acc[kind]; c[0] += 1
    for s in f[4].split(' '):
        if not s: continue
        site, cls, sh = s.split(':'); site = int(site); p = int(sh) / 2.0**63
        c[1 + (0 if site == 0 else 1 if site in src else 2 if site == ans0 - 2 else 3 if site >= ans0 and (site - ans0) % 2 == 0 else 4 if site < src[0] else 5)] += p
print("# the line's end place. kind, places | the head: the first place / a source item / the sign / an answer item / the move's word / a space")
for kind in order:
    c = acc[kind]; print(f"{kind:18s} {c[0]:3d} | " + ' / '.join(f"{x / c[0]:.3f}" for x in c[1:]))
