#!/usr/bin/env python3
"""second_face_read.py ROWS HEARD_TSV FACES_ZERO FACES_HALF G: the engine's second face read beside the same law joined by hand
(a host ruler on one saved state; nothing is trained).

HEARD_TSV is `read-reach ... heard:2:0` on the state as saved (each place's own scores and the head's shares at tick 2, head 0).
FACES_ZERO and FACES_HALF are `read-reach ... faces:all` on the same state with a `heard 2 0 shares` block founded at zero and with
its gate's bias planted at G (on 2^-16; no slope, so the gate is G at every place). By hand, with p her face from the scores,
s[u] the shares summed by symbol at 2^-24 and sigma their sum:

    q(a) = (1 - g sigma) p(a) + g s[a]

Printed: (1) the engine's face at a gate of zero against p, and at G against q, over every place and class (the largest and the
mean difference of two codes in bits, over the classes whose share stands above 2^-20); (2) by kind, the reference's mean share
and code at the answer's first item, its later items, the spaces between and the line's end, the engine's beside the hand's."""
import sys, collections
import numpy as np
rows = [l.rstrip('\n').split('\t') for l in open(sys.argv[1])]
g = int(sys.argv[5]) / 65536.0
def faces(d):
    keys = [tuple(map(int, l.split('\t')[:3])) for l in open(d + '/faces.tsv')]
    return keys, np.fromfile(d + '/faces.i32', dtype='<i4').reshape(len(keys), -1) / 2.0**20
k0, F0 = faces(sys.argv[3]); k1, F1 = faces(sys.argv[4]); assert k0 == k1
A = F0.shape[1]; P = np.zeros((len(k0), A)); Q = np.zeros((len(k0), A)); SIG = np.zeros(len(k0))
for i, line in enumerate(open(sys.argv[2])):
    f = line.rstrip('\n').split('\t'); assert (int(f[0]), int(f[1]), int(f[2])) == k0[i]
    z = np.array(f[5].split(' '), dtype=np.float64) / 65536.0; e = np.exp2(z - z.max()); p = e / e.sum()
    pi = np.zeros(A, dtype=object)
    for s in f[4].split(' '):
        if s: j, c, sh = s.split(':'); pi[int(c)] += int(sh)
    s24 = np.array([(int(v) + (1 << 38)) >> 39 for v in pi], dtype=np.float64) / 2.0**24
    P[i] = p; SIG[i] = s24.sum(); Q[i] = (1.0 - g * SIG[i]) * p + g * s24
def gap(F, T):
    m = T > 2.0**-20; d = np.abs(F[m] + np.log2(T[m])); return d.max(), d.mean(), int(m.sum())
print(f"(1) every place and class, {len(k0)} places of {A} classes; shares' sum by place: least {SIG.min():.6f}, mean {SIG.mean():.6f}")
for name, F, T in (("gate zero against her face", F0, P), (f"gate {g:g} against the hand's join", F1, Q), (f"gate {g:g} against her face (what the join moves)", F1, P)):
    mx, mean, n = gap(F, T); print(f"    {name}: {n} shares above 2^-20; codes differ by at most {mx * 2**20:.2f} of the code's grain (2^-20 bits), {mean * 2**20:.3f} in the mean")
acc = collections.defaultdict(lambda: np.zeros(7)); order = []
for i, (r, place, own) in enumerate(k0):
    kind, w, ans0 = rows[r][0].split(':'); ans0 = int(ans0); known = rows[r][1]; k = place - ans0
    if k < 0: continue
    where = 'the end' if place == len(known) else ('first' if k == 0 else ('later' if k % 2 == 0 else 'spaces'))
    key = (kind, where)
    if key not in order: order.append(key)
    acc[key] += np.array([1, P[i, own], 2.0**-F1[i, own], Q[i, own], -np.log(P[i, own]), F1[i, own] * np.log(2.0), -np.log(Q[i, own])])
print(f"(2) by kind and place, at a gate of {g:g}: places | the reference's mean share: her face, the engine's join, the hand's | code in nats a place: the same three")
for key in order:
    c = acc[key]; n = c[0]
    print(f"    {key[0]:18s} {key[1]:7s} {int(n):4d} | {c[1]/n:.3f} {c[2]/n:.3f} {c[3]/n:.3f} | {c[4]/n:.3f} {c[5]/n:.3f} {c[6]/n:.3f}")
