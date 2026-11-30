#!/usr/bin/env python3
"""push_by_set.py ROWS HEARD_TSV [STATE] [G]: push_by_place.py with a line's items parted by their symbol's set (a mark no move had used, a digit, a capital, a lowercase letter), over EVERY compared place of planted lines
(a host ruler on one saved state). A section compares every place past a line's first at its own frontier, the prompt's among them;
the budget's logit takes dl = g (1 - g)(sigma p(x) - s[x]) / q at each (positive shuts the heard face's share, negative opens it).
g is the block's own in STATE (its entries on the place's read), or G at every place when STATE is '-' (default one half, the founding).
Printed by kind of line (shown: capitals and digits; never shown: lowercase) and place: places a line, the heard share, the head's
mean share on the reference, hers, the mean covector, and each place kind's part of the lines' summed covector."""
import sys, collections
import numpy as np
rows = [l.rstrip('\n').split('\t') for l in open(sys.argv[1])]
gate = None
if len(sys.argv) > 3 and sys.argv[3] != '-':
    take = False
    for line in open(sys.argv[3]):
        if take: gate = np.array(line.split(), dtype=np.float64); break
        if line.startswith('heard '): take = True
G = float(sys.argv[4]) if len(sys.argv) > 4 else 0.5
acc = collections.defaultdict(lambda: np.zeros(6)); order = []; lines = collections.Counter()
for line in open(sys.argv[2]):
    f = line.rstrip('\n').split('\t'); r, place, own = int(f[0]), int(f[1]), int(f[2])
    kind, w, ans0 = rows[r][0].split(':'); ans0 = int(ans0); known = rows[r][1]; word = len(known.split(' ')[0])
    def sset(c): return 'digit' if c.isdigit() else ('capital' if c.isupper() else ('lowercase' if c.islower() else 'mark'))
    if place == len(known): where = 'answer: end'
    elif place >= ans0: where = ('answer: item, ' + sset(known[place])) if (place - ans0) % 2 == 0 else 'answer: space'
    elif place < word: where = 'prompt: word'
    elif known[place] == '=' and known[place - 1] == ' ' and place + 2 == ans0: where = 'prompt: ='
    elif known[place] == ' ': where = 'prompt: space'
    else: where = 'prompt: item, ' + sset(known[place])
    z = np.array(f[5].split(' '), dtype=np.float64) / 65536.0; e = np.exp2(z - z.max()); p = (e / e.sum())[own]
    s = 0.0; sg = 0.0
    for t in f[4].split(' '):
        if t:
            j, c, sh = t.split(':'); sg += int(sh) / 2.0**63
            if int(c) == own: s += int(sh) / 2.0**63
    if gate is not None:
        x = np.array(next(c for c in f[9:] if ' ' in c).split(' '), dtype=np.float64)
        g = min(1.0 / (1.0 + 2.0 ** (-(x @ gate[:-1] / 2.0**24 + gate[-1]) / 65536.0)), 1 - 2.0**-16)
    else: g = G
    q = (1 - g * sg) * p + g * s; dl = float(np.clip(g * (1 - g) * (sg * p - s) / max(q, 2.0**-24), -1, 1))
    grp = kind.split('-')[0] + ' ' + ('mixed' if 'mixed' in kind else ('never shown' if 'lowercase' in kind else 'shown'))
    key = (grp, where)
    if key not in order: order.append(key)
    acc[key] += np.array([1, g, s, p, dl, abs(dl)]); lines[(grp, r)] += 0
nl = collections.Counter(g for g, _ in lines)
print("lines        place           places a line | heard share | head on the reference | hers | mean covector | part of the lines' summed covector")
for grp in dict.fromkeys(k[0] for k in order):
    tot = sum(acc[k][4] for k in order if k[0] == grp)
    for key in sorted((k for k in order if k[0] == grp), key=lambda k: k[1]):
        c = acc[key]; n = c[0]
        print(f"{key[0]:19s} {key[1]:24s} {n / nl[grp]:6.2f} | {c[1]/n:.3f} | {c[2]/n:.3f} | {c[3]/n:.3f} | {c[4]/n:+.4f} | {c[4]/tot:+.3f}")
    print(f"{grp:19s} the summed covector a line: {tot / nl[grp]:+.3f} (positive shuts)")
