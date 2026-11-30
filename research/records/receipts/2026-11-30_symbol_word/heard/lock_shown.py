#!/usr/bin/env python3
"""lock_shown.py ROWS HEARD_TSV [FIRST]: by kind of plant_sets.py's lines, at answer items FIRST and later (default 2), the head's
share on the right site / another item of the line / the record's first place, her forced face on the reference symbol / its other
case / the other symbols of the line / the symbol at the copy's place, and her face on the reference parted by the head's share on
the right site (a host ruler on a saved read; the face is the read's logits with the heard rows' term, where a state holds one,
taken off)."""
import sys, collections
import numpy as np
rows = [l.rstrip('\n').split('\t') for l in open(sys.argv[1])]
first_item = int(sys.argv[3]) if len(sys.argv) > 3 else 2
info = {}; order = []
for r, (label, known, nxt) in enumerate(rows):
    kind, w, ans0 = label.split(':'); move = known.split(' ')[0]; ans0 = int(ans0)
    head = known.partition(' = ')[0]; first = len(move) + 1; n = len(head.split(' ')) - 1
    src = [first + 2 * i for i in range(n)]
    info[r] = (kind, ans0, src if move == 'copy' else src[::-1], src, known)
    if kind not in order: order.append(kind)
lines = [l.rstrip('\n').split('\t') for l in open(sys.argv[2])]
cls_of = {}
for f in lines:
    r = int(f[0]); known = info[r][4]
    for s in f[4].split(' '):
        if not s: continue
        site, cls, share = s.split(':'); site = int(site)
        if site < len(known): cls_of[known[site]] = int(cls)
BINS = [0.25, 0.5, 0.75]
acc = collections.defaultdict(lambda: dict(n=0, a=np.zeros(3), f=np.zeros(4), split=[[0, 0.0] for _ in range(4)]))
for f in lines:
    r, place, own = int(f[0]), int(f[1]), int(f[2])
    kind, ans0, src, plain, known = info[r]
    if place < ans0 or (place - ans0) % 2 or (place - ans0) // 2 >= len(src): continue
    n = (place - ans0) // 2
    if n + 1 < first_item: continue
    c = acc[kind]; c['n'] += 1; right = 0.0
    for s in f[4].split(' '):
        if not s: continue
        site, cls, share = s.split(':'); site = int(site); p = int(share) / 2.0**63
        if site == src[n]: c['a'][0] += p; right = p
        elif site in plain: c['a'][1] += p
        elif site == 0: c['a'][2] += p
    g0 = next((int(x) for x in f[9:] if ' ' not in x), 0) / 65536.0
    z = np.array([int(x) for x in f[5].split(' ')], dtype=np.float64) / 65536.0
    K = np.array([int(x) for x in f[6].split(' ')], dtype=np.float64) / 2.0**32
    z0 = z - g0 * K; e = np.exp2(z0 - z0.max()); e /= e.sum()
    ch = known[src[n]]; twin = cls_of.get(ch.swapcase()) if ch.swapcase() != ch else None
    others = {cls_of[known[s]] for s in plain} - {own}
    at_copy = cls_of[known[plain[n]]]
    c['f'] += [e[own], e[twin] if twin is not None else 0.0, sum(e[k] for k in others), e[at_copy] if at_copy != own else 0.0]
    b = sum(right >= x for x in BINS); c['split'][b][0] += 1; c['split'][b][1] += e[own]
print(f"# items {first_item} and later. kind, places | the head: the right site / another item / the first place | her face: the reference / its other case / the line's other symbols / the symbol at the copy's place | her face on the reference where the right site holds under 1/4, 1/4 to 1/2, 1/2 to 3/4, 3/4 or more (places)")
for kind in order:
    c = acc[kind]; k = c['n']
    if not k: continue
    print(f"{kind:18s} {k:3d} | " + ' / '.join(f"{x / k:.3f}" for x in c['a']) + " | " + ' / '.join(f"{x / k:.3f}" for x in c['f']) + " | " + '  '.join((f"{t / m:.3f} ({m})" if m else "- (0)") for m, t in c['split']))
