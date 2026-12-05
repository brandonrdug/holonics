#!/usr/bin/env python3
"""Where the level's code stands against line L's on her held rows, by how far back the row itself holds the place's context
(a ruler; the lead, December 5). For each place j of a row: k = the longest run ending at j-1 that also ends at an earlier place i-1 of
the same row (the latest such i), and whether the octet after that earlier run equals the octet at j (a copy from within the row
would have named it). Mean code in nats a place by k's octave and by whether the copy holds, for each reading given.
usage: copy_gap.py STORE600.tsv LINEL_ROWS.tsv NAME=PLACES.tsv ..."""
import sys, collections, math
LN2 = math.log(2)
def unesc(t):
    out = bytearray(); i = 0; b = t.encode('utf-8', 'surrogateescape')
    while i < len(b):
        if b[i] == 92 and i + 1 < len(b):
            out.append({110: 10, 116: 9, 114: 13, 92: 92}.get(b[i + 1], b[i + 1])); i += 2
        else:
            out.append(b[i]); i += 1
    return bytes(out)
rows = {}
for l in open(sys.argv[1], encoding='utf-8', errors='surrogateescape'):
    f = l.rstrip('\n').split('\t')
    if len(f) >= 3: rows[f[0]] = unesc(f[1]) + unesc(f[2])
def bins(b):
    n = len(b); prev = [0] * (n + 1); out = {}
    best = [(0, -1)] * (n + 1)
    # L[i][j]: common run ending at i-1 and j-1 (i < j)
    for j in range(1, n + 1):
        cur = [0] * (n + 1)
        bk, bi = 0, -1
        for i in range(1, j):
            if b[i - 1] == b[j - 1]:
                cur[i] = prev[i - 1] + 1
                if cur[i] >= bk: bk, bi = cur[i], i
        best[j] = (bk, bi)
        prev = cur
    for j in range(1, n):
        k, i = best[j]
        octave = 0 if k < 4 else 1 if k < 8 else 2 if k < 16 else 3
        hold = i >= 0 and i < n and b[i] == b[j]
        out[j] = (octave, hold and k >= 1)
    return out
B = {lab: bins(b) for lab, b in rows.items()}
read = {}
lin = {}
for l in open(sys.argv[2]):
    f = l.split('\t')
    if f[2] == '3': lin[(f[0], int(f[1]))] = int(f[5]) / 2**20 * LN2
read['lineL'] = lin
for a in sys.argv[3:]:
    name, path = a.split('=')
    d = {}
    for l in open(path):
        lab, j, c = l.rstrip('\n').split('\t')
        d[(lab, int(j))] = int(c) / 2**16 * LN2
    read[name] = d
names = list(read)
agg = collections.defaultdict(lambda: collections.defaultdict(float)); cnt = collections.Counter()
for lab, bb in B.items():
    for j, key in bb.items():
        if all((lab, j) in read[nm] for nm in names):
            cnt[key] += 1
            for nm in names: agg[key][nm] += read[nm][(lab, j)]
tot = sum(cnt.values())
print(f"places {tot}; octaves of the run the row already holds: 0-3, 4-7, 8-15, 16+; copy = the octet after the earlier run is this one")
print(f"{'octave':>8} {'copy':>5} {'places':>7} {'share':>6} " + " ".join(f"{nm:>10}" for nm in names) + "   gap(first-lineL) share of the whole gap")
whole = {nm: sum(agg[k][nm] for k in cnt) for nm in names}
for key in sorted(cnt):
    o, h = key; n = cnt[key]
    means = [agg[key][nm] / n for nm in names]
    gaps = " ".join(f"{(agg[key][nm] - agg[key]['lineL']) / max(1e-9, whole[nm] - whole['lineL']):6.2f}" for nm in names[1:])
    print(f"{['0-3','4-7','8-15','16+'][o]:>8} {('yes' if h else 'no'):>5} {n:7d} {n/tot:6.3f} " + " ".join(f"{m:10.4f}" for m in means) + f"   {gaps}")
print(f"{'all':>8} {'':>5} {tot:7d} {1:6.3f} " + " ".join(f"{whole[nm]/tot:10.4f}" for nm in names))
