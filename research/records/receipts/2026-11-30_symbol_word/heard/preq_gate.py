#!/usr/bin/env python3
"""preq_gate.py NAME=ROWS:HEARD_TSV...: the heard rows' gate as the two faces' own record on the places already written
(a host ruler; no state is changed, and the state's own term is taken off first).

The gate reads no symbol, no kind of row and no entry of the state. Her face `p_t` and the heard head's face `pi_t` (its shares
summed by symbol) are two receivers of one place, weighed as the atlas's `hnn.receiver-mixture` weighs two faces, by what each gave
the symbols already written, with a leak so that the weight follows a change of which face is right (a store charged by the
difference of the two faces' news, which relaxes at a rate A):

    q_t(a)  = (1 - w_t) p_t(a) + w_t pi_t[a]                      the place's face, one unit of mass under one budget
    post_t  = w_t pi_t[x_t] / q_t(x_t)                             once x_t is written
    w_(t+1) = (1 - A) post_t + A (1 - post_t),      w_0 = A

It runs along each row from its first place. Printed for each A: her code on the passage's places past the first 32 (no term /
under the weighed faces), and at each practice kind's answer places and line ends the written symbol's mean share (no term /
weighed) with the weight's mean. A row here holds one record; a weight that earlier records of the kind have charged is not read."""
import sys, math, collections
import numpy as np
RATES = [0.5, 0.25, 0.125, 1 / 16, 1 / 32, 1 / 64, 1 / 128]
seqs = collections.defaultdict(list)
for n, arg in enumerate(sys.argv[1:]):
    name, paths = arg.split('='); rows_path, heard_path = paths.split(':')
    rows = [l.rstrip('\n').split('\t') for l in open(rows_path)]
    for line in open(heard_path):
        f = line.rstrip('\n').split('\t'); r, place, own = int(f[0]), int(f[1]), int(f[2])
        w = rows[r][0].split(':')
        if w[0] == 'passage':
            sname = 'passage' if place >= 32 else None
        else:
            ans0 = int(w[2]); text = rows[r][1].replace('\\n', '\n')
            sname = None if place < ans0 or (place < len(text) and text[place] == ' ') else w[0] + ('' if place < len(text) else ' (the end)')
        g0 = next((int(x) for x in f[9:] if ' ' not in x), 0) / 65536.0
        z = np.array([int(x) for x in f[5].split(' ')], dtype=np.float64) / 65536.0
        K = np.array([int(x) for x in f[6].split(' ')], dtype=np.float64) / 2.0**32
        z0 = z - g0 * K; e = np.exp2(z0 - z0.max())
        q = sum(int(s.split(':')[2]) for s in f[4].split(' ') if s and int(s.split(':')[1]) == own) / 2.0**63
        seqs[(n, r)].append((place, e[own] / e.sum(), q, sname))
tiny = 2.0**-40
order = []
for key in sorted(seqs):
    for _, _, _, s in sorted(seqs[key]):
        if s and s not in order: order.append(s)
print("# set, places | no term: her code in nats (the written symbol's mean share) | then at each rate A: code (share) weight")
print("# rates A: " + ', '.join(f"1/{round(1 / a)}" for a in RATES))
acc = {a: collections.defaultdict(lambda: [0, 0.0, 0.0, 0.0, 0.0, 0.0]) for a in RATES}
for a in RATES:
    for key in sorted(seqs):
        w = a
        for place, p, q, sname in sorted(seqs[key]):
            m = (1 - w) * p + w * q
            if sname:
                c = acc[a][sname]; c[0] += 1; c[1] += -math.log(max(p, tiny)); c[2] += p; c[3] += -math.log(max(m, tiny)); c[4] += m; c[5] += w
            post = w * q / max(m, tiny); w = (1 - a) * post + a * (1 - post)
for s in order:
    c0 = acc[RATES[0]][s]; n = c0[0]
    cells = ' | '.join(f"{acc[a][s][3] / n:.3f} ({acc[a][s][4] / n:.3f}) {acc[a][s][5] / n:.2f}" for a in RATES)
    print(f"{s:30s} {n:5d} | {c0[1] / n:.3f} ({c0[2] / n:.3f}) | {cells}")
