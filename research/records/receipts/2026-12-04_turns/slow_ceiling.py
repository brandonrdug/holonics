#!/usr/bin/env python3
"""What the prefix itself names of the register (a ruler; the lead, December 4): per slice, a Markov chain on the symbols of order k
(counts on even rows, add-half smoothing), and on odd rows the running sum of each slice's log-likelihood along the row: a sequential test
of the seven hypotheses. Its accuracy by place is what any reader of the letters could reach. Also the confusion at places 32-63."""
import sys, numpy as np, collections
d = sys.argv[1]
rows = [l.split("\t") for l in open(f"{d}/rows.tsv").read().splitlines()]
r_of = np.array([int(r[0]) for r in rows]); t_of = np.array([int(r[2]) for r in rows]); g = [r[1] for r in rows]
cls = np.array([min(int(r[3]), 127) for r in rows])
slices = sorted(set(x.split(":")[1] for x in g)); y = np.array([slices.index(x.split(":")[1]) for x in g]); S = len(slices)
odd = r_of % 2 == 1
bands = ((1, 4), (8, 16), (16, 32), (32, 64), (64, 128), (128, 200))
for k in (0, 1, 2):
    cnt = [collections.Counter() for _ in range(S)]; ctx = [collections.Counter() for _ in range(S)]
    def key(i):
        h = tuple(cls[j] if j >= 0 and r_of[j] == r_of[i] else -1 for j in range(i - k, i)); return h
    for i in np.where(~odd)[0]:
        h = key(i); cnt[y[i]][h + (cls[i],)] += 1; ctx[y[i]][h] += 1
    E = np.zeros((len(rows), S))
    for i in range(len(rows)):
        h = key(i)
        for c in range(S): E[i, c] = np.log((cnt[c][h + (cls[i],)] + 0.5) / (ctx[c][h] + 0.5 * 128))
    Q = np.zeros_like(E)
    for i in range(len(rows)): Q[i] = E[i] if (i == 0 or r_of[i] != r_of[i - 1]) else Q[i - 1] + E[i]
    print(f"order {k}: " + " ".join(f"{(Q[odd & (t_of >= a) & (t_of < b)].argmax(1) == y[odd & (t_of >= a) & (t_of < b)]).mean():.3f}" for a, b in bands), flush=True)
    if k == 2:
        m = odd & (t_of >= 32) & (t_of < 64); C = np.zeros((S, S), int)
        for t, p in zip(y[m], Q[m].argmax(1)): C[t, p] += 1
        print("confusion at places 32-63 (rows: true, columns: named):", slices)
        for c in range(S): print(f"  {slices[c]:9s}", " ".join(f"{v:5d}" for v in C[c]))
