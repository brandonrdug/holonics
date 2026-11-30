#!/usr/bin/env python3
"""faces_joined.py ROWS A NAME=HEARD_TSV [NAME=HEARD_TSV ...] [heard=NAME]: the faces of separately trained states joined at one
place under one budget of mass, weighed by their own record (a host ruler; nothing is trained and no state is changed).

Each state was trained by its own comparison on the same founding and the same world. At every place of the same rows each state's
own face `p_i` (its heard rows' term, where it holds one, taken off) is one receiver; with `heard=NAME` the heard head's shares of
that state, summed by symbol, are one more. The place's unit of mass is split by weights that each face's record charges and that
leak at the rate A (preq_gate.py's law over n faces):

    q_t(a) = sum_i w_i p_i(a),     post_i = w_i p_i(x_t) / q_t(x_t),     w_i <- (1 - A) post_i + A (1 - post_i) / (n - 1)

from equal weights over the states' faces (and A on the heard face). Printed for each kind's answer places and line ends: the
written symbol's mean share under each face alone and under the joined face, and the weights' means."""
import sys, math, collections
import numpy as np
rows = [l.rstrip('\n').split('\t') for l in open(sys.argv[1])]
A = float(sys.argv[2]); heard_of = None; names = []; tabs = {}
for arg in sys.argv[3:]:
    name, path = arg.split('=')
    if name == 'heard': heard_of = path; continue
    names.append(name); t = {}
    for line in open(path):
        f = line.rstrip('\n').split('\t'); r, place, own = int(f[0]), int(f[1]), int(f[2])
        g0 = next((int(x) for x in f[9:] if ' ' not in x), 0) / 65536.0
        z = np.array([int(x) for x in f[5].split(' ')], dtype=np.float64) / 65536.0
        K = np.array([int(x) for x in f[6].split(' ')], dtype=np.float64) / 2.0**32
        z0 = z - g0 * K; e = np.exp2(z0 - z0.max())
        q = sum(int(s.split(':')[2]) for s in f[4].split(' ') if s and int(s.split(':')[1]) == own) / 2.0**63
        t[(r, place)] = (e[own] / e.sum(), q)
    tabs[name] = t
faces = names + (['heard(' + heard_of + ')'] if heard_of else []); n = len(faces)
keys = sorted(set.intersection(*(set(tabs[m]) for m in names)))
acc = collections.defaultdict(lambda: [0] + [0.0] * (2 * n + 1)); order = []
w = None; last = None
for r, place in keys:
    if r != last:
        w = np.array([(1 - (A if heard_of else 0)) / len(names)] * len(names) + ([A] if heard_of else [])); last = r
    p = np.array([tabs[m][(r, place)][0] for m in names] + ([tabs[heard_of][(r, place)][1]] if heard_of else []))
    q = float(w @ p)
    kind = rows[r][0].split(':'); ans0 = int(kind[2]); text = rows[r][1].replace('\\n', '\n')
    if place >= ans0 and not (place < len(text) and text[place] == ' '):
        s = kind[0] + ('' if place < len(text) else ' (the end)')
        if s not in order: order.append(s)
        c = acc[s]; c[0] += 1
        for i in range(n): c[1 + i] += p[i]; c[1 + n + i] += w[i]
        c[2 * n + 1] += q
    post = w * p / max(q, 2.0**-40); w = (1 - A) * post + A * (1 - post) / max(1, n - 1)
print(f"# faces: {', '.join(faces)}; leak A = 1/{round(1 / A)}")
print("# kind, places | the written symbol's mean share under each face alone | joined | the weights' means")
for s in order:
    c = acc[s]; k = c[0]
    print(f"{s:30s} {k:4d} | " + ' '.join(f"{c[1 + i] / k:.3f}" for i in range(n)) + f" | {c[2 * n + 1] / k:.3f} | " + ' '.join(f"{c[1 + n + i] / k:.2f}" for i in range(n)))
