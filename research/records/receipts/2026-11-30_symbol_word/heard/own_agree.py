#!/usr/bin/env python3
"""own_agree.py ROWS HEARD_TSV [SKIP]: the head's shares added to each heard symbol's own score under a gate set by her face's own
agreement with what the head hears, with no slopes and no bias (a host ruler; a term set by hand on the face with the state's own
term taken off).

  A      = sum_u pi[u] p(u)          her face's share on what the head hears (p the face under the term, settled from zero)
  z(a)  += B A pi[a]                 B the bits the built term gives a symbol heard whole on its own row (read from this output)
Columns for each set: no term; the form read once (A on the face with no term); the form settled (A and p read together, 40
rounds from zero); and the settled A's mean. Her code in nats a place and the mean share on the place's own symbol."""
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
    recs.append((name, own, [x - g0 * y for x, y in zip(z, K)], dict(pi)))
B = sum(unit) / len(unit)
def face(s):
    top = max(s); w = [2.0 ** (x - top) for x in s]; t = sum(w); return [x / t for x in w]
acc = collections.OrderedDict()
for name, own, z0, pi in recs:
    p0 = face(z0)
    def under(A):
        s = list(z0)
        for c, v in pi.items(): s[c] += B * A * v
        return face(s)
    A1 = sum(v * p0[c] for c, v in pi.items())
    A = 0.0
    for _ in range(40):
        p = under(A); A = sum(v * p[c] for c, v in pi.items())
    ps = [p0[own], under(A1)[own], under(A)[own]]
    a = acc.setdefault(name, [0, [0.0] * 3, [0.0] * 3, 0.0]); a[0] += 1; a[3] += A
    for i, q in enumerate(ps): a[1][i] += q; a[2][i] += -math.log(max(q, 1e-300))
print(f"# B = {B:.2f} bits | set, places | own symbol's share: no term / read once / settled | nats a place, the same three | the settled agreement's mean")
for name, (n, ps, ns, A) in acc.items():
    print(f"{name:28s} {n:6d} | " + ' / '.join(f"{x / n:.3f}" for x in ps) + ' | ' + ' / '.join(f"{x / n:.3f}" for x in ns) + f" | {A / n:.3f}")
