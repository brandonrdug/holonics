#!/usr/bin/env python3
"""held_where.py ROWS HEARD_TSV [KIND]: at a held copy's answer items (KIND, default copy-lowercase), where her face's share goes
(a host ruler). For the face as the state gives it, and for the face with the term taken off by hand (the printed gate times the
printed rows subtracted), the mean share on: the item itself, its other case, another item of the source in its own case, another
item of the source in the other case, any other letter, anything else; then the same by the item's index along the line, with the
head's share on the item's own symbol and the gate."""
import sys, collections
rows = [l.rstrip('\n').split('\t') for l in open(sys.argv[1])]
want = sys.argv[3] if len(sys.argv) > 3 else 'copy-lowercase'
CLS = lambda ch: ord(ch) - 28
def swap(c): return c - 32 if 69 <= c <= 94 else c + 32 if 37 <= c <= 62 else None   # a-z are 69..94, A-Z 37..62
info = {}
for r, (label, known, nxt) in enumerate(rows):
    w = label.split(':')
    if w[0] != want: continue
    ans0 = int(w[2]); head, _, tail = known.partition(' = ')
    items = [CLS(x) for x in head.split(' ')[1:]]
    info[r] = (ans0, items, known)
def face(z):
    top = max(z); w = [2.0 ** (x - top) for x in z]; t = sum(w); return [x / t for x in w]
def split(p, own, items):
    o = swap(own); src = set(items) - {own}; srco = {swap(c) for c in src} - {None, own, o}
    letters = set(range(37, 63)) | set(range(69, 95))
    a = [p[own], p[o] if o is not None else 0.0, sum(p[c] for c in src), sum(p[c] for c in srco)]
    rest_letters = sum(p[c] for c in letters - {own, o} - src - srco)
    return a + [rest_letters, 1.0 - sum(a) - rest_letters]
tot = {m: [0.0] * 6 for m in ('on', 'off')}; n = 0
by = collections.defaultdict(lambda: [0, 0.0, 0.0, 0.0, 0.0])
for line in open(sys.argv[2]):
    f = line.rstrip('\n').split('\t'); r, place = int(f[0]), int(f[1])
    if r not in info: continue
    ans0, items, known = info[r]
    k, odd = divmod(place - ans0, 2)
    if place < ans0 or odd or k >= len(items): continue
    own = int(f[2])
    z = [int(x) / 65536.0 for x in f[5].split(' ')]; K = [int(x) / 2.0**32 for x in f[6].split(' ')]
    g = next((int(x) for x in f[9:] if ' ' not in x), 0) / 65536.0
    pi = sum(int(s.split(':')[2]) for s in f[4].split(' ') if s and int(s.split(':')[1]) == own) / 2.0**63
    on = split(face(z), own, items); off = split(face([x - g * y for x, y in zip(z, K)]), own, items)
    n += 1
    for i in range(6): tot['on'][i] += on[i]; tot['off'][i] += off[i]
    b = by[min(k, 4)]; b[0] += 1; b[1] += on[0]; b[2] += off[0]; b[3] += pi; b[4] += g
names = "the item / its other case / another source item, own case / another source item, other case / another letter / anything else"
print(f"{want} items={n} | {names}")
for m in ('on', 'off'):
    print(f"  term {m:3s}: " + ' / '.join(f"{x / n:.3f}" for x in tot[m]))
for k in sorted(by):
    c, a, b, p, g = by[k]
    print(f"  item {k + 1}{'+' if k == 4 else ' '} places={c} the item with the term {a / c:.3f}, without {b / c:.3f}; the head's share on its symbol {p / c:.3f}; gate {g / c:.3f}")
