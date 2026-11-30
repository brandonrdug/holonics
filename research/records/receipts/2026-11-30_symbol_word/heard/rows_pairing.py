#!/usr/bin/env python3
"""rows_pairing.py ROWS HEARD_TSV: by kind of planted lines, at answer items 2 and later: the head's share on the reference symbol,
the heard rows' pairing with the reference, with the largest other symbol, the fifth largest and the median (bits), the count of
other symbols within 4 bits of the reference's pairing, and her own logits' gaps (the reference less the largest other, less the
median other; the largest other less the median). With a third argument `gram`, from places where the head holds the reference at
0.97 or more (lines of one repeated symbol): the rows' own powers by set and their cosines (a host ruler on a saved read)."""
import sys, collections
import numpy as np
rows = [l.rstrip('\n').split('\t') for l in open(sys.argv[1])]
info = {}; order = []
for r, (lab, known, _) in enumerate(rows):
    kind, w, ans0 = lab.split(':'); head = known.partition(' = ')[0]; info[r] = (kind, int(ans0), len(head.split(' ')) - 1, known)
    if kind not in order: order.append(kind)
acc = collections.defaultdict(list); cls_of = {}; whole = collections.defaultdict(list)
for line in open(sys.argv[2]):
    f = line.rstrip('\n').split('\t'); r, place, own = int(f[0]), int(f[1]), int(f[2]); kind, ans0, n, known = info[r]
    for s in f[4].split(' '):
        if s and int(s.split(':')[0]) < len(known): cls_of[int(s.split(':')[1])] = known[int(s.split(':')[0])]
    if place < ans0 or (place - ans0) % 2 or not (1 <= (place - ans0) // 2 < n): continue
    z = np.array([int(x) for x in f[5].split(' ')], dtype=np.float64) / 65536.0; K = np.array([int(x) for x in f[6].split(' ')], dtype=np.float64) / 2.0**32
    pi = sum(int(s.split(':')[2]) for s in f[4].split(' ') if s and int(s.split(':')[1]) == own) / 2.0**63
    o = np.delete(np.arange(len(z)), own); Ko = np.sort(K[o])[::-1]; zo = np.sort(z[o])[::-1]
    acc[kind].append((pi, K[own], Ko[0], Ko[4], np.median(Ko), (Ko > K[own] - 4).sum(), z[own] - zo[0], z[own] - np.median(zo), zo[0] - np.median(zo)))
    if pi >= 0.97: whole[own].append(K / pi)
if len(sys.argv) > 3 and sys.argv[3] == 'gram':
    G = {u: np.mean(v, axis=0) for u, v in whole.items()}; power = {u: G[u][u] for u in G}
    setof = lambda ch: 'lowercase' if ch.islower() else 'capitals' if ch.isupper() else 'digits' if ch.isdigit() else 'other'
    print(f"# from {len(G)} symbols the head holds at 0.97 or more. set, symbols | the rows' own power (bits) | cosine with the other read symbols' rows: the median / the fifth largest / the largest / its other case | read symbols whose pairing stands above its own")
    for s in ('lowercase', 'capitals', 'digits'):
        st = []
        for u in G:
            if setof(cls_of[u]) != s: continue
            cos = {a: G[u][a] / np.sqrt(power[a] * power[u]) for a in power if a != u}; v = np.sort(list(cos.values()))
            twin = [a for a in power if cls_of[a] == cls_of[u].swapcase() and a != u]
            st.append((power[u], np.median(v), v[-5], v[-1], cos[twin[0]] if twin else np.nan, sum(G[u][a] > G[u][u] for a in power if a != u)))
        a = np.array(st); m = np.nanmean(a, axis=0) if not np.all(np.isnan(a[:, 4])) else np.append(np.mean(a[:, :4], axis=0), [np.nan, np.mean(a[:, 5])])
        print(f"{s:10s} {len(st):2d} | {m[0]:5.2f} | {m[1]:.2f} / {m[2]:.2f} / {m[3]:.2f} / " + ("-" if np.isnan(m[4]) else f"{m[4]:.2f}") + f" | {m[5]:.1f}")
else:
    print("# items 2 and later. kind, places | the head on the reference symbol | the rows' pairing (bits): the reference / the largest other / the fifth other / the median other | others within 4 bits | her logits (bits): the reference less the largest other / less the median / the largest other less the median")
    for kind in order:
        if not acc[kind]: continue
        a = np.array(acc[kind]).mean(0); print(f"{kind:18s} {len(acc[kind]):3d} | {a[0]:.3f} | {a[1]:6.2f} / {a[2]:6.2f} / {a[3]:6.2f} / {a[4]:6.2f} | {a[5]:5.1f} | {a[6]:6.2f} / {a[7]:6.2f} / {a[8]:6.2f}")
