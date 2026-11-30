#!/usr/bin/env python3
"""budget_gate.py ROWS HEARD_TSV: the heard rows under a gate that takes from the place's own lift what it gives the heard row
(a host ruler, a term set by hand). Her face is read as 2^(z); the state's own term is taken off first (the printed gate times the
printed rows), leaving z0, the place's own lift on every symbol's row. The added form is z0 + g K; the budgeted form is
(1 - g) z0 + g K, K the heard rows' pairing with every symbol's row at a gate of one. For each kind's answer items it prints the
mean share on the place's own symbol under: no term; added at one; budgeted at 0.25, 0.5, 0.75 and one (the heard row alone)."""
import sys, collections
rows = [l.rstrip('\n').split('\t') for l in open(sys.argv[1])]
kind = {r: (l[0].split(':')[0], int(l[0].split(':')[2]), l[1].replace('\\n', '\n')) for r, l in enumerate(rows)}
def face(z):
    top = max(z); w = [2.0 ** (x - top) for x in z]; t = sum(w); return [x / t for x in w]
G = [0.25, 0.5, 0.75, 1.0]
acc = collections.OrderedDict()
for line in open(sys.argv[2]):
    f = line.rstrip('\n').split('\t'); r, place, own = int(f[0]), int(f[1]), int(f[2])
    k, ans0, text = kind[r]
    if place < ans0: continue
    if place < len(text) and text[place] == ' ': continue
    name = k if place < len(text) else k + ' (the end)'
    z = [int(x) / 65536.0 for x in f[5].split(' ')]; K = [int(x) / 2.0**32 for x in f[6].split(' ')]
    g0 = next((int(x) for x in f[9:] if ' ' not in x), 0) / 65536.0
    z0 = [x - g0 * y for x, y in zip(z, K)]
    out = [face(z0)[own], face([x + y for x, y in zip(z0, K)])[own]] + [face([(1 - g) * x + g * y for x, y in zip(z0, K)])[own] for g in G]
    a = acc.setdefault(name, [0, [0.0] * len(out)]); a[0] += 1
    for i, p in enumerate(out): a[1][i] += p
print("# kind, places | own symbol's share: no term / added at one / budgeted at 0.25 / 0.5 / 0.75 / one (the heard row alone)")
for name, (n, t) in acc.items():
    print(f"{name:28s} {n:4d} | " + ' / '.join(f"{x / n:.3f}" for x in t))
