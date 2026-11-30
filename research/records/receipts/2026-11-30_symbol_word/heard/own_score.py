#!/usr/bin/env python3
"""own_score.py ROWS HEARD_TSV [SKIP]: the head's shares added to each heard symbol's OWN score, beside the heard rows added to the
lift (a host ruler, both set by hand at a gate of one on the face with the state's own term taken off).

rows:  z(a) += sum_u pi[u] <enc(a), enc(u)>     the term as built: a heard symbol's row reaches every symbol its row pairs with
own:   z(a) += B pi[a]                           the share a symbol is heard with, on its own score alone; B the mean bits the built
                                                 term gives a symbol heard whole on its own row (read from this output: the mean of
                                                 K[own] / pi[own] over the places where pi[own] is 0.9 or more)
For each kind's answer items (a passage's places past SKIP, default 32): the mean share on the place's own symbol and her code in
nats a place under no term, rows, own."""
import sys, math, collections
rows = [l.rstrip('\n').split('\t') for l in open(sys.argv[1])]
skip = int(sys.argv[3]) if len(sys.argv) > 3 else 32
recs = []; unit = []
for line in open(sys.argv[2]):
    f = line.rstrip('\n').split('\t'); r, place, own = int(f[0]), int(f[1]), int(f[2])
    w = rows[r][0].split(':')
    if w[0] == 'passage':
        if place < skip: continue
        name = 'passage'
    else:
        ans0 = int(w[2]); text = rows[r][1].replace('\\n', '\n')
        if place < ans0 or (place < len(text) and text[place] == ' '): continue
        name = w[0] if place < len(text) else w[0] + ' (the end)'
    z = [int(x) / 65536.0 for x in f[5].split(' ')]; K = [int(x) / 2.0**32 for x in f[6].split(' ')]
    g0 = next((int(x) for x in f[9:] if ' ' not in x), 0) / 65536.0
    pi = collections.defaultdict(float)
    for s in f[4].split(' '):
        if s:
            j, c, p = s.split(':'); pi[int(c)] += int(p) / 2.0**63
    if pi.get(own, 0.0) >= 0.9: unit.append(K[own] / pi[own])
    recs.append((name, own, [x - g0 * y for x, y in zip(z, K)], K, dict(pi)))
B = sum(unit) / len(unit)
def p_own(s, own):
    top = max(s); return 2.0 ** (s[own] - top) / sum(2.0 ** (x - top) for x in s)
acc = collections.OrderedDict()
for name, own, z0, K, pi in recs:
    a = acc.setdefault(name, [0, [0.0] * 3, [0.0] * 3])
    zo = list(z0)
    for c, v in pi.items(): zo[c] += B * v
    ps = [p_own(z0, own), p_own([x + y for x, y in zip(z0, K)], own), p_own(zo, own)]
    a[0] += 1
    for i, p in enumerate(ps): a[1][i] += p; a[2][i] += -math.log(max(p, 1e-300))
print(f"# B = {B:.2f} bits (places {len(unit)}) | set, places | own symbol's share: no term / rows / own | nats a place, the same three")
for name, (n, ps, ns) in acc.items():
    print(f"{name:28s} {n:6d} | " + ' / '.join(f"{x / n:.3f}" for x in ps) + ' | ' + ' / '.join(f"{x / n:.3f}" for x in ns))
