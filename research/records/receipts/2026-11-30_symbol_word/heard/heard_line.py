#!/usr/bin/env python3
"""heard_line.py ROWS OUT_PREFIX ROW: for one planted line, what each answer place hears at every tick and head (the three largest
shares, sites named s1.. for the line's items in written order, a1.. for the answer's places, = for the sign; a host ruler)."""
import sys
rows = [l.rstrip('\n').split('\t') for l in open(sys.argv[1])]
R = int(sys.argv[3]); label, known, _ = rows[R]; kind, w, ans0 = label.split(':'); ans0 = int(ans0)
move = known.split(' ')[0]; head = known.partition(' = ')[0]; first = len(move) + 1; n = len(head.split(' ')) - 1
name = {first + 2 * i: f"s{i + 1}" for i in range(n)}; name.update({ans0 + 2 * i: f"a{i + 1}" for i in range(n)}); name[ans0 - 2] = '='; name[0] = 'first'
print(label, repr(known))
for t in range(4):
    for h in range(4):
        out = []
        for line in open(f"{sys.argv[2]}_{t}_{h}/heard.tsv"):
            f = line.rstrip('\n').split('\t')
            if int(f[0]) != R: continue
            place = int(f[1])
            if place < ans0 or (place - ans0) % 2 or (place - ans0) // 2 >= n: continue
            src = sorted(((int(s.split(':')[2]) / 2**63, int(s.split(':')[0])) for s in f[4].split(' ') if s), reverse=True)[:3]
            out.append(name[place] + '<' + ' '.join(f"{name.get(s, '@' + str(s))}:{p:.2f}" for p, s in src if p >= 0.05))
        print(f"tick {t} head {h} | " + ' | '.join(out))
