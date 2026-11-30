#!/usr/bin/env python3
"""mx_table.py DIR TAG...: one table from run_mx_read.sh's outputs (DIR/mx_TAG.txt), a place kind a block and a state a row: the heard
face's share of the budget, the head's mean share on the reference, her own face's, the joined share (1 - g) p + g s and her face's
part of it rho = (1 - g) p / ((1 - g) p + g s), both from the place kind's means, and the mean covector of the budget's logit.
In a state with no block the split is one half at every place (what a founding would meet) and her own face is the state's."""
import sys, re
def load(path):
    d = {}; order = []
    for l in open(path):
        if '|' not in l or l.startswith('lines'): continue
        f = [x.strip() for x in l.split('|')]
        m = re.match(r'(copy|reverse) (never shown|shown|mixed)\s+(.*?)\s+([\d.]+)$', f[0])
        if not m: continue
        k = (m.group(1), m.group(2), m.group(3)); order.append(k)
        d[k] = tuple(float(x) for x in f[1:5])
    return d, order
tags = sys.argv[2:]; D = {}; keys = []
for t in tags:
    D[t], order = load(f"{sys.argv[1]}/mx_{t}.txt")
    for k in order:
        if k not in keys: keys.append(k)
want = [k for k in keys if k[2].startswith('answer: item') or k[2] == 'answer: end' or k[2].startswith('prompt: item')]
print("state     | heard share | head on the reference | hers | joined | her part rho | mean covector")
for k in want:
    print(f"{k[0]} {k[1]}, {k[2]}")
    for t in tags:
        if k in D[t]:
            g, s, p, c = D[t][k]; q = (1 - g) * p + g * s
            print(f"  {t:8s}| {g:.3f} | {s:.3f} | {p:.3f} | {q:.3f} | {(1 - g) * p / q if q else float('nan'):.3f} | {c:+.4f}")
