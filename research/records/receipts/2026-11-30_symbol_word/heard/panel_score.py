#!/usr/bin/env python3
"""panel_score.py NAME=FILE[,FILE...]...: counts from write-next's forms.written over a set of panels (a host ruler; counts only).
Shown copies' items at the reference (copy and reverse on the sets shown: copy-digits, copy-capitals, copy-brackets), reverse-digits,
reverse-capitals, sums and differences whole, and the held copy on lowercase by kind: the letter, its capital, another symbol, unwritten."""
import sys
for arg in sys.argv[1:]:
    name, files = arg.split('=')
    it = {}; whole = {}; held = {'letter': 0, 'capital': 0, 'other': 0, 'unwritten': 0}; n = 0
    for f in files.split(','):
        for l in open(f, newline='\n'):
            label, _, w, r = l.rstrip('\n').split('\t')
            k = label.split(':')[1]; first = w.split('\\n')[0]
            ws, rs = first.split(' '), r.split(' ')
            m, t = it.get(k, (0, 0)); it[k] = (m + sum(x == y for x, y in zip(ws, rs)), t + len(rs))
            a, c = whole.get(k, (0, 0)); whole[k] = (a + (first == r), c + 1)
            if k == 'copy-lowercase':
                for i, y in enumerate(rs):
                    x = ws[i] if i < len(ws) else ''
                    held['letter' if x == y else 'capital' if x == y.upper() else 'unwritten' if x == '' else 'other'] += 1
    shown = [it[k] for k in ('copy-digits', 'copy-capitals', 'copy-brackets')]
    arith = [whole[k] for k in whole if k in ('sum', 'difference')]
    prod = [whole[k] for k in whole if k.startswith('product')]
    cl = ' '.join(f"{k}={it[k][0]}/{it[k][1]}" for k in it if k.startswith('close'))
    print(f"{name} shown copies {sum(a for a, _ in shown)}/{sum(b for _, b in shown)} | reverse-digits {it['reverse-digits'][0]}/{it['reverse-digits'][1]} | reverse-brackets {it['reverse-brackets'][0]}/{it['reverse-brackets'][1]} | reverse-capitals {it['reverse-capitals'][0]}/{it['reverse-capitals'][1]} | reverse-lowercase {it['reverse-lowercase'][0]}/{it['reverse-lowercase'][1]} | held copy {held} | sums and differences whole {sum(a for a, _ in arith)}/{sum(b for _, b in arith)} | products whole {sum(a for a, _ in prod)}/{sum(b for _, b in prod)} | {cl}")
