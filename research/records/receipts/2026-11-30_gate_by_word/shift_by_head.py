#!/usr/bin/env -S python3 -I
"""shift_by_head.py TOOLS ROWS DIR...: the bank's shift of the written symbol's log odds at the first answer place, by whether the
head noun is one the gate takes (OPEN) and whether an open noun stands between it and the sign. A ruler; floats."""
import sys, math
from collections import defaultdict
sys.path.insert(0, sys.argv[1])
import sentence_score as ss
import unit_bank_premise as ub
OPEN = {'mice', 'child', 'horse', 'mouse', 'dogs', 'dog', 'horses'}
recs, texts = ub.records(sys.argv[2])
def logit(p):
    p = min(max(p, 1e-9), 1 - 1e-9); return math.log2(p / (1 - p))
for d in sys.argv[3:]:
    code = {}
    for l in open(f'{d}/join.tsv'):
        r, t, h, c = l.rstrip('\n').split('\t')
        code[(int(r), int(t))] = (int(h) / 2**20, None if c == '-' else int(c) / 2**20)
    by = defaultdict(list)
    for r, t, v in recs:
        if (r, t) not in code: continue
        h, c = code[(r, t)]
        if c is None: c = h
        text = texts[r]; ls = text.rfind('\n', 0, t) + 1; expr = text[ls:t - 3]
        words = expr.split()
        if words and words[0] in ss.TIMES: words = words[1:]
        nouns = [w for w in words if ss.number(w)]
        if not nouns: continue
        head, rest = nouns[0], nouns[1:]
        last_open = next((w for w in reversed(nouns) if w in OPEN), None)
        if head in OPEN and (last_open == head and not any(w in OPEN for w in rest)):
            k = 'head_open_last'
        elif head in OPEN:
            k = 'head_open_then_open_between'
        elif any(w in OPEN for w in rest):
            k = 'head_shut_open_between'
        else:
            k = 'no_open_noun'
        by[k].append((h, c)); by['all'].append((h, c))
    name = d.rstrip('/').rsplit('/', 1)[-1]
    n_all = len(by['all'])
    for k in ('all', 'head_open_last', 'head_open_then_open_between', 'head_shut_open_between', 'no_open_noun'):
        v = by[k]; n = len(v)
        if not n: continue
        sh = [logit(2**-c) - logit(2**-h) for h, c in v]
        se = (sum((s - sum(sh) / n) ** 2 for s in sh) / n) ** 0.5 / n ** 0.5
        miss = [(h, c, s) for (h, c), s in zip(v, sh) if h >= 1.5]
        ms = sum(s for *_, s in miss) / max(len(miss), 1)
        mse = (sum((s - ms) ** 2 for *_, s in miss) / max(len(miss), 1)) ** 0.5 / max(len(miss), 1) ** 0.5
        print(f'SHIFT_BY_HEAD {name} {k} n={n} her={sum(h for h, _ in v) / n:.3f} gain_of_all={sum(h - c for h, c in v) / n_all:.4f} shift={sum(sh) / n:+.3f}±{se:.3f} | her>=1.5: n={len(miss)} shift={ms:+.3f}±{mse:.3f} gain_of_all={sum(h - c for h, c, _ in miss) / n_all:.4f}')
