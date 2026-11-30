#!/usr/bin/env python3
"""lock_where.py ROWS HEARD_TSV [KIND]: at a copy's answer items (KIND, default copy-lowercase), where head 0's last-tick share
stands by SITE (a host ruler on a saved read; nothing is trained and no state is changed).

A row is `word a b c = a b c`: item n of the answer stands 2n places after the answer's first place and its source 2n places after
the line's first item. For each answer item the head's shares (the fifth column, `site:class:share` on 2^63) are parted by the
site's place against the item's own source: the source itself; the source item one before it (already copied) and one after it;
source items farther off; the line's other places (its word, its spaces, its mark); the answer's own earlier places, parted into
the item written just before, the space between and the rest. Printed by the item's index along the line, with the share on every
site that holds the item's symbol (the figure held_where.py prints) beside it."""
import sys, collections
rows = [l.rstrip('\n').split('\t') for l in open(sys.argv[1])]
want = sys.argv[3] if len(sys.argv) > 3 else 'copy-lowercase'
info = {}
for r, (label, known, nxt) in enumerate(rows):
    w = label.split(':')
    if w[0] != want: continue
    ans0 = int(w[2]); head = known.partition(' = ')[0]; first = len(head.split(' ')[0]) + 1
    n = len(head.split(' ')) - 1
    info[r] = (ans0, [first + 2 * i for i in range(n)], known)
names = ['its source', 'the source item before', 'the source item after', 'a farther source item', "the line's other places",
         'her item just before', 'the space before', "her answer's earlier places"]
by = collections.defaultdict(lambda: [0] + [0.0] * (len(names) + 1))
for line in open(sys.argv[2]):
    f = line.rstrip('\n').split('\t'); r, place, own = int(f[0]), int(f[1]), int(f[2])
    if r not in info: continue
    ans0, src, known = info[r]
    if place < ans0 or (place - ans0) % 2 or (place - ans0) // 2 >= len(src): continue
    n = (place - ans0) // 2; t = src[n]; c = by[min(n, 4)]; c[0] += 1
    for s in f[4].split(' '):
        if not s: continue
        site, cls, share = s.split(':'); site = int(site); p = int(share) / 2.0**63
        if int(cls) == own: c[len(names) + 1] += p
        if site == t: k = 0
        elif site == t - 2 and site in src: k = 1
        elif site == t + 2 and site in src: k = 2
        elif site in src: k = 3
        elif site < ans0: k = 4
        elif site == place - 2 and site >= ans0: k = 5
        elif site == place - 1: k = 6
        else: k = 7
        c[1 + k] += p
print(f"# {want}: head 0's share at the last tick by site, by the item's index | " + ' / '.join(names) + ' | on every site of its symbol')
tot = [0] + [0.0] * (len(names) + 1)
for n in sorted(by):
    c = by[n]; tot = [a + b for a, b in zip(tot, c)]
    print(f"  item {n + 1}{'+' if n == 4 else ' '} places={c[0]:3d} | " + ' / '.join(f"{x / c[0]:.3f}" for x in c[1:1 + len(names)]) + f" | {c[-1] / c[0]:.3f}")
late = [0] + [0.0] * (len(names) + 1)
for n in sorted(by):
    if n >= 1: late = [a + b for a, b in zip(late, by[n])]
for lab, c in (('all items', tot), ('items 2 and later', late)):
    if c[0]: print(f"  {lab:18s} places={c[0]:3d} | " + ' / '.join(f"{x / c[0]:.3f}" for x in c[1:1 + len(names)]) + f" | {c[-1] / c[0]:.3f}")
