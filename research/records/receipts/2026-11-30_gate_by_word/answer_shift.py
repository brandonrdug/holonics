#!/usr/bin/env -S python3 -I
"""answer_shift.py ROWS DIR...: at each sentence record's first answer place, her code h and the joined code c (read-face join.tsv),
her miss mass 1 - 2^-h, the bank's shift of the log odds of the written symbol, and the gain parted by her miss mass. A ruler; floats."""
import sys, math
from collections import defaultdict
sys.path.insert(0, sys.argv[1])
import unit_bank_premise as ub
import sentence_score as ss
rows_path = sys.argv[2]
recs, texts = ub.records(rows_path)
def logit(p):
    p = min(max(p, 1e-9), 1 - 1e-9)
    return math.log2(p / (1 - p))
for d in sys.argv[3:]:
    code = {}
    for l in open(f'{d}/join.tsv'):
        r, t, h, c = l.rstrip('\n').split('\t')
        code[(int(r), int(t))] = (int(h) / 2**20, None if c == '-' else int(c) / 2**20)
    by = defaultdict(list)
    for r, t, v in recs:
        if (r, t) not in code:
            continue
        h, c = code[(r, t)]
        if c is None:
            c = h
        text = texts[r]; ls = text.rfind('\n', 0, t) + 1; expr = text[ls:t - 3]
        span = ss.cell(expr)[0] if any(ss.number(w) for w in expr.split()) else -1
        for key in ('all', 'span0' if span == 0 else 'span1plus'):
            by[key].append((h, c))
    name = d.rstrip('/').rsplit('/', 1)[-1]
    for k in sorted(by):
        v = by[k]; n = len(v)
        H = sum(h for h, _ in v) / n; C = sum(c for _, c in v) / n
        miss = sum(1 - 2**-h for h, _ in v) / n
        shift = [logit(2**-c) - logit(2**-h) for h, c in v]
        S = sum(shift) / n
        # the shift weighed by her miss mass: the first-order gain is (1-P) * shift * (ln 2 ... in bits: gain ~ (1-P) * shift)
        first = sum((1 - 2**-h) * s for (h, _), s in zip(v, shift)) / n
        bands = [(0, 0.1), (0.1, 0.5), (0.5, 1.5), (1.5, 99)]
        parts = []
        for lo, hi in bands:
            w = [(h, c, s) for (h, c), s in zip(v, shift) if lo <= h < hi]
            if w:
                parts.append(f'{lo}-{hi}:n={len(w)},gain={sum(h - c for h, c, _ in w) / n:.4f},shift={sum(s for *_, s in w) / len(w):+.3f}')
            else:
                parts.append(f'{lo}-{hi}:n=0')
        up = sum(1 for s in shift if s > 0) / n
        print(f'ANSWER_SHIFT {name} {k} n={n} her={H:.3f} joined={C:.3f} gain={H - C:.4f} miss={miss:.3f} shift_mean={S:+.3f} toward={up:.2f} first_order={first:.4f} | ' + ' '.join(parts))
