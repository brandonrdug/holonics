#!/usr/bin/env -S python3 -I
"""gate_spread.py TOOLS ROWS CIRCLE DIR...: the spread of a circle's take at the head's epochs and between, by word. A ruler; floats."""
import sys, math
from collections import defaultdict
import numpy as np
sys.path.insert(0, sys.argv[1])
import sentence_score as ss
import unit_bank_premise as ub
ONE = float(1 << 30)
rows_path, circle = sys.argv[2], int(sys.argv[3])
recs, texts = ub.records(rows_path)
def lg(p):
    p = min(max(p, 1e-6), 1 - 1e-6); return math.log2(p / (1 - p))
for d in sys.argv[4:]:
    epochs = defaultdict(list)
    for line in open(f'{d}/bank.tsv'):
        w = line.rstrip('\n').split('\t')
        epochs[int(w[0])].append((int(w[2]), int(w[3]), w[4] == '1', [int(x) / ONE for x in w[5:]]))
    head, between = defaultdict(list), defaultdict(list)
    unsp_h = unsp_b = 0
    for r, t, _ in recs:
        ep = epochs.get(r, []); text = texts[r]
        ls = text.rfind('\n', 0, t) + 1; expr = text[ls:t - 3]; words = expr.split(' ')
        off = len(words[0]) + 1 if words and words[0] in ss.TIMES else 0
        pos = ls + off; spans = []
        for wd in words[1:] if off else words:
            spans.append((pos, pos + len(wd), wd)); pos += len(wd) + 1
        hi = next((i for i, (_, _, wd) in enumerate(spans) if ss.number(wd)), None)
        if hi is None: continue
        hs, he, hw = spans[hi]
        e_star = next((i for i, (a, b, _, _) in enumerate(ep) if a <= t < b), None)
        if e_star is None or e_star == 0: continue
        read = e_star - 1
        head_e = [i for i, (a, b, _, _) in enumerate(ep) if a < he and b > hs and i <= read]
        if not head_e: continue
        for i in head_e:
            a, b, sp, g = ep[i]
            if not sp: unsp_h += 1
            head[text[a:b]].append(1 - g[circle])
        for i in range(head_e[-1] + 1, read + 1):
            a, b, sp, g = ep[i]
            if not sp: unsp_b += 1
            between[text[a:b]].append(1 - g[circle])
    name = d.rstrip('/').rsplit('/', 1)[-1]
    H = np.array([x for v in head.values() for x in v]); B = np.array([x for v in between.values() for x in v])
    q = lambda v: ','.join(f'{x:.3f}' for x in np.quantile(v, [0.1, 0.25, 0.5, 0.75, 0.9]))
    print(f'GATE_SPREAD {name} circle={circle} head n={len(H)} unspelled={unsp_h} mean={H.mean():.3f} logit_of_mean={lg(H.mean()):+.2f} mean_of_logit={np.mean([lg(x) for x in H]):+.2f} q10..90={q(H)} over_half={np.mean(H > 0.5):.3f}')
    print(f'GATE_SPREAD {name} circle={circle} between n={len(B)} unspelled={unsp_b} mean={B.mean():.3f} logit_of_mean={lg(B.mean()):+.2f} mean_of_logit={np.mean([lg(x) for x in B]):+.2f} q10..90={q(B)} under_tenth={np.mean(B < 0.1):.3f}')
    hw = sorted(((np.mean(v), len(v), k) for k, v in head.items()), reverse=True)
    print('  head words by take: ' + ' '.join(f'{k!r}:{m:.2f}/{n}' for m, n, k in hw[:10]) + ' ... ' + ' '.join(f'{k!r}:{m:.2f}/{n}' for m, n, k in hw[-8:]) + f' (kinds={len(hw)})')
    bw = sorted(((np.mean(v), len(v), k) for k, v in between.items() if len(v) >= 20), reverse=True)
    print('  between words by take: ' + ' '.join(f'{k!r}:{m:.2f}/{n}' for m, n, k in bw[:8]) + ' ... ' + ' '.join(f'{k!r}:{m:.2f}/{n}' for m, n, k in bw[-8:]) + f' (kinds>=20: {len(bw)})')
