#!/usr/bin/env python3
"""lock_rest.py ROWS HEARD_TSV: at the answer items of a copy and of a reversal, on each symbol set, where head 0's last-tick
share stands (a host ruler on a saved read; nothing is trained and no state is changed).

A row is `word a b c = ...`: a copy's item n reads the line's item n and a reversal's item n the line's item (count - 1 - n). The
head's shares (the fifth column, `site:class:share` on 2^63) are parted into: the item's source; another item of the line; the
record's first place (where the head's share stands at a place that addresses nothing: on these rows it holds 0.9 or more of the
head at the places of the line itself); the line's other places; her answer's own earlier places. Printed for each kind: the
means, the count of items where the first place holds half the head or more, and the count where another item does."""
import sys, collections
rows = [l.rstrip('\n').split('\t') for l in open(sys.argv[1])]
info = {}; order = []
for r, (label, known, nxt) in enumerate(rows):
    w = label.split(':'); move = w[0].split('-')[0]
    if move not in ('copy', 'reverse'): continue
    ans0 = int(w[2]); head = known.partition(' = ')[0]; first = len(head.split(' ')[0]) + 1; n = len(head.split(' ')) - 1
    src = [first + 2 * i for i in range(n)]
    info[r] = (w[0], ans0, src if move == 'copy' else src[::-1], set(src))
    if w[0] not in order: order.append(w[0])
acc = collections.defaultdict(lambda: [0] + [0.0] * 5 + [0, 0]); rest_line = [0, 0.0]
for line in open(sys.argv[2]):
    f = line.rstrip('\n').split('\t'); r, place = int(f[0]), int(f[1])
    if r not in info: continue
    kind, ans0, src, items = info[r]
    sh = {}
    for s in f[4].split(' '):
        if s: site, cls, share = s.split(':'); sh[int(site)] = int(share) / 2.0**63
    if 0 < place < ans0: rest_line[0] += 1; rest_line[1] += sh.get(0, 0.0)
    if place < ans0 or (place - ans0) % 2 or (place - ans0) // 2 >= len(src): continue
    t = src[(place - ans0) // 2]; c = acc[kind]; c[0] += 1
    part = [0.0] * 5
    for site, p in sh.items():
        k = 0 if site == t else 1 if site in items else 2 if site == 0 else 3 if site < ans0 else 4
        part[k] += p
    for k in range(5): c[1 + k] += part[k]
    c[6] += part[2] >= 0.5; c[7] += part[1] >= 0.5
print(f"# at the line's own places (before the answer) the record's first place holds {rest_line[1] / max(1, rest_line[0]):.3f} of the head ({rest_line[0]} places)")
print("# kind, items | its source / another item of the line / the record's first place / the line's other places / her answer's earlier places | items where the first place holds half or more, where another item does")
for kind in order:
    c = acc[kind]; k = c[0]
    print(f"{kind:18s} {k:3d} | " + ' / '.join(f"{x / k:.3f}" for x in c[1:6]) + f" | {c[6]:2d}, {c[7]:2d}")
