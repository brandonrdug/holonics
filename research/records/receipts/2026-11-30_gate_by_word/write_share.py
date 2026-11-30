#!/usr/bin/env -S python3 -I
"""write_share.py TOOLS ROWS DIR...: what a keyed draw at the face's own temperature writes at the sentence records' answers, from a
read-face's join.tsv: the mean share on the written letter at the first answer place (the expected part of records whose first letter
is written), the mean of the whole answer's share (its letters and the line feed after: the expected part written whole), beside the
mean code, under her face and the joined face. A ruler; floats."""
import sys, math
from collections import defaultdict
sys.path.insert(0, sys.argv[1])
import sentence_score as ss
import unit_bank_premise as ub
recs, texts = ub.records(sys.argv[2])
for d in sys.argv[3:]:
    code = {}
    for l in open(f'{d}/join.tsv'):
        r, t, h, c = l.rstrip('\n').split('\t')
        h = int(h) / 2**20
        code[(int(r), int(t))] = (h, h if c == '-' else int(c) / 2**20)
    name = d.rstrip('/').rsplit('/', 1)[-1]
    by = defaultdict(list)
    for r, t, v in recs:
        if (r, t) not in code: continue
        text = texts[r]; ls = text.rfind('\n', 0, t) + 1; expr = text[ls:t - 3]
        span = ss.cell(expr)[0] if any(ss.number(w) for w in expr.split()) else -1
        h1, c1 = code[(r, t)]
        places = [(r, t + k) for k in range(len(v) + 1)]
        whole = all(p in code for p in places) and text[t:t + len(v) + 1] == v + '\n'
        hw = sum(code[p][0] for p in places) if whole else None
        cw = sum(code[p][1] for p in places) if whole else None
        for key in ('all', 'span0' if span == 0 else 'span1plus'):
            by[key].append((h1, c1, hw, cw))
    for key, v in sorted(by.items()):
        n = len(v)
        m = lambda f: sum(f(x) for x in v) / n
        ph, pc = m(lambda x: 2 ** -x[0]), m(lambda x: 2 ** -x[1])
        w = [x for x in v if x[2] is not None]
        wh = sum(2 ** -x[2] for x in w) / len(w); wc = sum(2 ** -x[3] for x in w) / len(w)
        over = lambda i: sum(2 ** -x[i] > 0.5 for x in v) / n
        tail = lambda i: sum(x[i] for x in v if x[i] >= 1.5) / n
        ntail = lambda i: sum(x[i] >= 1.5 for x in v)
        print(f'WRITE_SHARE {name} {key} n={n} first: her_bits={m(lambda x: x[0]):.3f} joined_bits={m(lambda x: x[1]):.3f} | her_share={ph:.4f} joined_share={pc:.4f} | over_half her={over(0):.4f} joined={over(1):.4f} | bits_in_records_over_1.5: her={tail(0):.3f} (n={ntail(0)}) joined={tail(1):.3f} (n={ntail(1)}) | whole n={len(w)} her_share={wh:.4f} joined_share={wc:.4f} her_bits={sum(x[2] for x in w)/len(w):.3f} joined_bits={sum(x[3] for x in w)/len(w):.3f}')
