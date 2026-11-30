#!/usr/bin/env python3
"""heard_where.py ROWS HEARD_TSV: where one head's row stands at the copy and reverse answer places (a host ruler).

ROWS is read-reach's table of whole lines (`copy g k h = g k h`), HEARD_TSV the `heard:TICK:HEAD` word's output. For each set it
prints the source's share of the row by the answer's index and by the line's count of items, and the row's shares summed by where
they stand: on the source, on an item a count of items after or before it (`item+1`, `item-2`), on a space between items, on the
kind's word, or after the items.
"""
import sys, collections

rows = [l.rstrip('\n').split('\t') for l in open(sys.argv[1])]
want = {}
for r, (label, known, nxt) in enumerate(rows):
    ks = label.split(':')[0]
    kind = ks.split('-')[0]
    head, _, tail = known.partition(' = ')
    items = head.split(' ')[1:]
    first = len(kind) + 1
    ans0 = len(head) + 3
    for k, ch in enumerate(tail.split(' ')):
        src = k if kind == 'copy' else len(items) - 1 - k
        want[(r, ans0 + 2 * k)] = (ks, k, first + 2 * src, first, len(items))

by_item = collections.defaultdict(list)
by_count = collections.defaultdict(list)
where = collections.defaultdict(collections.Counter)
places = collections.Counter()
for line in open(sys.argv[2]):
    h = line[:24].split('\t')
    key = (int(h[0]), int(h[1]))
    if key not in want:
        continue
    f = line.split('\t', 5)
    ks, k, src, first, n = want[key]
    share = 0.0
    for s in f[4].split(' '):
        j, c, p = s.split(':')
        j = int(j)
        p = int(p) / 2.0**63
        if j == src:
            share = p
            lab = 'source'
        elif j < first:
            lab = 'word'
        elif j >= first + 2 * n - 1:
            lab = 'after'
        elif (j - src) % 2 == 0:
            lab = 'item%+d' % ((j - src) // 2)
        else:
            lab = 'space'
        where[ks][lab] += p
    by_item[(ks, k)].append(share)
    by_count[(ks, n)].append(share)
    places[ks] += 1

for ks in sorted(places):
    n = places[ks]
    print(f"SET {ks} places={n}")
    print("  by the answer's index: " + ' '.join('%d:%.2f(%d)' % (k, sum(v) / len(v), len(v)) for (s, k), v in sorted(by_item.items()) if s == ks))
    print("  by the count of items: " + ' '.join('%d:%.2f(%d)' % (c, sum(v) / len(v), len(v)) for (s, c), v in sorted(by_count.items()) if s == ks))
    print("  the row stands on: " + ' '.join('%s=%.3f' % (a, b / n) for a, b in sorted(where[ks].items(), key=lambda x: -x[1]) if b / n >= 0.005))
