#!/usr/bin/env python3
"""agree_gate.py ROWS HEARD_TSV [SKIP]: the heard rows under a gate set by the place's own face (a host ruler, a term set by hand).

HEARD_TSV is read-reach's `heard:TICK:HEAD` output read on a state whose gate is zero: the printed scores are her face without the
term, the printed rows the term at a gate of one, the sources the head's shares by symbol. Four gates are set by hand at each place:
zero; one; her face's own share on what the head hears, g = sum_u pi[u] p(u) (read once, on the face without the term); and that
share settled, g = sum_u pi[u] p_g(u) with p_g the face under g, reached from zero by repeated reading. ROWS gives the set of each
row (`KIND:NAME:ANS0`, the answer's first place; a label `passage:...` takes every place past SKIP, default 32). For each set it
prints her code on the place's own symbol in nats a place and its mean share, under each gate, and the settled gate's mean."""
import sys, math, collections
rows = [l.rstrip('\n').split('\t') for l in open(sys.argv[1])]
skip = int(sys.argv[3]) if len(sys.argv) > 3 else 32
kind = {}
for r, (label, known, nxt) in enumerate(rows):
    w = label.split(':')
    kind[r] = (w[0], None if w[0] == 'passage' else int(w[2]), known)
def face(z, K, g):
    s = [x + g * y for x, y in zip(z, K)]
    top = max(s); w = [2.0 ** (x - top) for x in s]; tot = sum(w)
    return [x / tot for x in w]
acc = collections.OrderedDict()
for line in open(sys.argv[2]):
    f = line.rstrip('\n').split('\t')
    r, place, cls = int(f[0]), int(f[1]), int(f[2])
    k, ans0, known = kind[r]
    if ans0 is None:
        if place < skip: continue
        sets = ['passage']
    else:
        if place < ans0: continue
        text = known.replace('\\n', '\n')
        if place < len(text) and text[place] == ' ': continue
        sets = [k if place < len(text) else k + ' (the end)']
    pi = collections.defaultdict(float)
    for s in f[4].split(' '):
        if s:
            j, c, p = s.split(':'); pi[int(c)] += int(p) / 2.0**63
    z = [int(x) / 65536.0 for x in f[5].split(' ')]
    K = [int(x) / 2.0**32 for x in f[6].split(' ')]
    p0 = face(z, K, 0.0)
    g1 = sum(w * p0[c] for c, w in pi.items())
    g = 0.0
    for _ in range(40):
        pg = face(z, K, g); g = sum(w * pg[c] for c, w in pi.items())
    out = [p0[cls], face(z, K, 1.0)[cls], face(z, K, g1)[cls], face(z, K, g)[cls]]
    for sname in sets:
        a = acc.setdefault(sname, [0, [0.0] * 4, [0.0] * 4, 0.0, 0.0])
        a[0] += 1; a[3] += g; a[4] += g1
        for i, p in enumerate(out):
            a[1][i] += p; a[2][i] += -math.log(max(p, 1e-300))
print('# set, places | own symbol\'s share: no term / gate one / her share on the heard, read once / settled | nats a place, the same four | the gate read once, settled (means)')
for sname, (n, ps, ns, gs, g1s) in acc.items():
    print(f"{sname:28s} {n:6d} | " + ' / '.join(f"{x / n:.3f}" for x in ps) + ' | ' + ' / '.join(f"{x / n:.3f}" for x in ns) + f" | {g1s / n:.3f} {gs / n:.3f}")
