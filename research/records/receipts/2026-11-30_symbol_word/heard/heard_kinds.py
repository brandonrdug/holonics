#!/usr/bin/env python3
"""heard_kinds.py ROWS HEARD_TSV...: her face at every answer place of every kind's rows, one column a state (a host ruler).

ROWS holds `KIND:NAME:ANS0 <tab> the prompt and its answer <tab> next`, ANS0 the answer's first place. For each kind and each
HEARD_TSV (read-reach's `heard:TICK:HEAD` output on those rows) it prints the mean share her face gives the place's own symbol over
the answer's places that are not spaces, the share of those places under a half, and the gate's mean there; then the same at the
place after the answer (the line's end).
"""
import sys, collections

rows = [l.rstrip('\n').split('\t') for l in open(sys.argv[1])]
where = {}
for r, (label, known, nxt) in enumerate(rows):
    kind, _, ans0 = label.split(':')
    for p in range(int(ans0), len(known)):
        if known[p] != ' ':
            where[(r, p)] = (kind, 'answer')
    where[(r, len(known))] = (kind, 'end')
tabs = []
for path in sys.argv[2:]:
    acc = collections.defaultdict(lambda: [0, 0.0, 0, 0.0, 0.0])
    for line in open(path):
        h = line[:24].split('\t')
        key = (int(h[0]), int(h[1]))
        if key not in where:
            continue
        f = line.rstrip('\n').split('\t')
        ref = int(f[2])
        z = [int(x) / 65536.0 for x in f[5].split(' ')]
        top = max(z)
        w = [2.0 ** (x - top) for x in z]
        p = w[ref] / sum(w)
        own = sum(int(s.split(':')[2]) for s in f[4].split(' ') if int(s.split(':')[1]) == ref) / 2.0**63
        a = acc[where[key]]
        a[0] += 1; a[1] += p; a[2] += p < 0.5; a[3] += (next((int(x) for x in f[9:] if ' ' not in x), 0) / 65536.0); a[4] += own
    tabs.append(acc)
kinds = []
for r, (label, known, nxt) in enumerate(rows):
    k = label.split(':')[0]
    if k not in kinds:
        kinds.append(k)
for part in ('answer', 'end'):
    print(f"# {part}: places, then a state a column: own symbol's share / share of places under a half / the gate's mean / the row's share on the place's own symbol")
    for k in kinds:
        cells = []
        for acc in tabs:
            a = acc[(k, part)]
            n = max(a[0], 1)
            cells.append(f"{a[1] / n:.3f} / {a[2] / n:.2f} / {a[3] / n:+.3f} / {a[4] / n:.2f}")
        print(f"{k:18s} {tabs[0][(k, part)][0]:4d}   " + '   |   '.join(cells))
