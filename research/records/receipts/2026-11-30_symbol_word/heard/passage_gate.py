#!/usr/bin/env python3
"""passage_gate.py HEARD_TSV [SKIP]: her code on a passage's places with the heard rows' gate set by hand (a host ruler).

HEARD_TSV is read-reach's `heard:TICK:HEAD` output on rows of passage text, read on a state whose gate is zero, so the printed
scores are her face without the term and the printed rows are the term at a gate of one. For each gate it prints her code on the
written symbol, in nats a place, over the places past the first SKIP of each row (default 32), and the same over the places where
the head's row holds half or more of itself on the written symbol (a repeat it hears) and over the rest."""
import sys, math
skip = int(sys.argv[2]) if len(sys.argv) > 2 else 32
G = [0.0, 0.05, 0.1, 0.25, 0.5, 1.0]
acc = {k: [0, [0.0] * len(G), 0.0] for k in ('all', 'heard', 'rest')}
for line in open(sys.argv[1]):
    f = line.rstrip('\n').split('\t')
    place, cls = int(f[1]), int(f[2])
    if place < skip:
        continue
    pi = sum(int(s.split(':')[2]) for s in f[4].split(' ') if s and int(s.split(':')[1]) == cls) / 2.0**63
    z = [int(x) / 65536.0 for x in f[5].split(' ')]
    K = [int(x) / 2.0**32 for x in f[6].split(' ')]
    for key in ('all', 'heard' if pi >= 0.5 else 'rest'):
        a = acc[key]; a[0] += 1; a[2] += pi
        for i, g in enumerate(G):
            s = [x + g * y for x, y in zip(z, K)]
            top = max(s)
            a[1][i] += (top - s[cls] + math.log2(sum(2.0 ** (x - top) for x in s))) * math.log(2)
for key, (n, tot, pis) in acc.items():
    if n:
        print(f"{key:6s} places={n} row's share on the written symbol={pis / n:.3f} | nats a place at a gate of " + ' '.join(f"{g:g}: {t / n:.3f}" for g, t in zip(G, tot)))
