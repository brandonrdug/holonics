#!/usr/bin/env -S python3 -I
"""joined_at_answer.py ROWS DIR: her own code and the joined code (read-face join.tsv) at each sentence record's first answer place,
by span (the words between the head noun and the verb). A ruler outside the machine; floats at the exterior."""
import sys
from collections import defaultdict
sys.path.insert(0, __file__.rsplit('/', 1)[0])
import unit_bank_premise as ub
import sentence_score as ss
rows_path, d = sys.argv[1], sys.argv[2]
recs, texts = ub.records(rows_path)
code = {}
for l in open(f'{d}/join.tsv'):
    r, t, h, c = l.rstrip('\n').split('\t')
    code[(int(r), int(t))] = (int(h) / 2**20, None if c == '-' else int(c) / 2**20)
by = defaultdict(lambda: [0, 0.0, 0.0, 0])
for r, t, v in recs:
    if (r, t) not in code:
        continue
    h, c = code[(r, t)]
    text = texts[r]; ls = text.rfind('\n', 0, t) + 1; expr = text[ls:t - 3]
    span = ss.cell(expr)[0] if any(ss.number(w) for w in expr.split()) else -1
    for key in ('all', 'span0' if span == 0 else 'span1plus'):
        b = by[key]; b[0] += 1; b[1] += h; b[2] += (c if c is not None else h); b[3] += c is not None
for k, (n, h, c, reached) in sorted(by.items()):
    print(f'JOINED_AT_ANSWER {d} {k} records={n} her_bits={h / n:.3f} joined_bits={c / n:.3f} reached={reached}')
