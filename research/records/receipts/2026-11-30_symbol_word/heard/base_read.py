#!/usr/bin/env python3
"""base_read.py ROWS HEARD_TSV: a state's own face and its heard head's shares at the answering places of planted lines, by kind and
place (a host ruler; HEARD_TSV is `read-reach ... heard:2:0` on the state). Printed: places, the head's mean share on the reference,
the reference's mean share under her own face, and the shares' sum."""
import sys, collections
import numpy as np
rows = [l.rstrip('\n').split('\t') for l in open(sys.argv[1])]
acc = collections.defaultdict(lambda: np.zeros(4)); order = []
for line in open(sys.argv[2]):
    f = line.rstrip('\n').split('\t'); r, place, own = int(f[0]), int(f[1]), int(f[2])
    kind, w, ans0 = rows[r][0].split(':'); ans0 = int(ans0); known = rows[r][1]
    if place < ans0: continue
    k = place - ans0; where = 'end' if place == len(known) else ('item' if k % 2 == 0 else 'space')
    z = np.array(f[5].split(' '), dtype=np.float64) / 65536.0; e = np.exp2(z - z.max()); p = e / e.sum()
    s = 0.0; sg = 0.0
    for t in f[4].split(' '):
        if t:
            j, c, sh = t.split(':'); sg += int(sh) / 2.0**63
            if int(c) == own: s += int(sh) / 2.0**63
    key = (kind, where)
    if key not in order: order.append(key)
    acc[key] += np.array([1, s, p[own], sg])
print("kind               place  places | head on the reference | the reference's share under her face | shares' sum")
for key in order:
    c = acc[key]; n = c[0]; print(f"{key[0]:18s} {key[1]:5s} {int(n):6d} | {c[1]/n:.3f} | {c[2]/n:.3f} | {c[3]/n:.3f}")
