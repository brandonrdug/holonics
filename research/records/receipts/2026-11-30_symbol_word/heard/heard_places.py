#!/usr/bin/env python3
"""heard_places.py ROWS HEARD_TSV: her face and the heard rows' gate at every open place of a move's answer, by the place's kind.

ROWS is read-reach's table of whole lines (`copy g k h = g k h`), HEARD_TSV the `heard:TICK:HEAD` word's output. For each set it
prints, over the answer's items and over the spaces between them: the mean share her face gives the place's own symbol, the share of
places where that share is under a half, the gate's mean, and the largest share the heard row holds on one symbol with the share of
places where that symbol is the place's own.
"""
import sys, collections

rows = [l.rstrip('\n').split('\t') for l in open(sys.argv[1])]
kind_of = {}
for r, (label, known, nxt) in enumerate(rows):
    ks = label.split(':')[0]
    head, _, tail = known.partition(' = ')
    ans0 = len(head) + 3
    for p in range(ans0, len(known)):
        kind_of[(r, p)] = (ks, 'item' if (p - ans0) % 2 == 0 else 'space')
    kind_of[(r, ans0 - 1)] = (ks, 'the space before the answer')
    kind_of[(r, len(known))] = (ks, 'the end after the last item')

acc = collections.defaultdict(lambda: [0, 0.0, 0, 0.0, 0.0, 0])
for line in open(sys.argv[2]):
    h = line[:24].split('\t')
    key = (int(h[0]), int(h[1]))
    if key not in kind_of:
        continue
    f = line.rstrip('\n').split('\t')
    ref = int(f[2])
    z = [int(x) / 65536.0 for x in f[5].split(' ')]
    top = max(z)
    w = [2.0 ** (x - top) for x in z]
    p = w[ref] / sum(w)
    by = collections.Counter()
    for s in f[4].split(' '):
        j, c, q = s.split(':')
        by[int(c)] += int(q) / 2.0**63
    sym, share = by.most_common(1)[0]
    a = acc[kind_of[key]]
    a[0] += 1
    a[1] += p
    a[2] += p < 0.5
    a[3] += (next((int(x) for x in f[9:] if ' ' not in x), 0) / 65536.0)
    a[4] += share
    a[5] += sym == ref

for (ks, kind), a in sorted(acc.items()):
    n = a[0]
    print(f"{ks:18s} {kind:28s} places={n:4d} own_symbol={a[1] / n:.3f} under_half={a[2] / n:.3f} gate_mean={a[3] / n:+.4f} heard_most={a[4] / n:.3f} heard_most_is_own={a[5] / n:.3f}")
