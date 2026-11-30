#!/usr/bin/env python3
"""lock_plant.py ROWS HEARD_TSV: the head's share on the right SITE at the planted lines' answer items (plant_lines.py; a host ruler
on a saved read). For `plain` and `same` lines: items 2 and later. For a `wrong` line: the one item after the replaced one, with the
same item of its plain line beside it. Parted: the right site / another item of the line / the record's first place / elsewhere."""
import sys, collections
rows = [l.rstrip('\n').split('\t') for l in open(sys.argv[1])]
info = {}
for r, (label, known, nxt) in enumerate(rows):
    kind, w, ans0 = label.split(':'); move = kind.split('-')[0]; ans0 = int(ans0); w = int(w[1:])
    head = known.partition(' = ')[0]; first = len(move) + 1; n = len(head.split(' ')) - 1
    src = [first + 2 * i for i in range(n)]
    info[r] = (kind, ans0, src if move == 'copy' else src[::-1], set(src), w)
shares = {}
for line in open(sys.argv[2]):
    f = line.rstrip('\n').split('\t'); r, place = int(f[0]), int(f[1])
    kind, ans0, src, items, w = info[r]
    if place < ans0 or (place - ans0) % 2 or (place - ans0) // 2 >= len(src): continue
    n = (place - ans0) // 2; t = src[n]; part = [0.0] * 4
    for s in f[4].split(' '):
        if not s: continue
        site, cls, share = s.split(':'); site = int(site); p = int(share) / 2.0**63
        part[0 if site == t else 1 if site in items else 2 if site == 0 else 3] += p
    shares[(r, n)] = part
acc = collections.defaultdict(lambda: [0] + [0.0] * 4); order = []
def add(key, part):
    if key not in order: order.append(key)
    c = acc[key]; c[0] += 1
    for k in range(4): c[1 + k] += part[k]
for (r, n), part in sorted(shares.items()):
    kind, ans0, src, items, w = info[r]
    if kind.endswith('-wrong'):
        if n == w + 1:
            add(kind + ', the item after the replaced one', part)
            add(kind.replace('-wrong', '-plain') + ', the same item of the plain line', shares[(r - 2, n)])
    else:
        add(kind + (', item 1' if n == 0 else ', items 2 and later'), part)
print("# kind, places | the right site / another item of the line / the record's first place / elsewhere")
for key in order:
    c = acc[key]; k = c[0]
    print(f"{key:58s} {k:3d} | " + ' / '.join(f"{x / k:.3f}" for x in c[1:]))
