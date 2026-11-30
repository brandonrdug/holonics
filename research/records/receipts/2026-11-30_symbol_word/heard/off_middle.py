#!/usr/bin/env python3
"""off_middle.py NAME=FILE[,FILE...]...: under "reverse" on the held sets, at the answer's places off the middle item (where the
copy's source and the reversal's differ), how many written items are the reversal's item, the copy's item, or neither (counts only)."""
import sys
for arg in sys.argv[1:]:
    name, files = arg.split('=')
    out = {}
    for f in files.split(','):
        for l in open(f, newline='\n'):
            label, _, w, r = l.rstrip('\n').split('\t')
            k = label.split(':')[1]
            if k not in ('reverse-capitals', 'reverse-lowercase', 'reverse-digits'):
                continue
            rs = r.split(' '); src = rs[::-1]; ws = w.split('\\n')[0].split(' ')
            c = out.setdefault(k, [0, 0, 0, 0])
            for i, y in enumerate(rs):
                if src[i] == y:
                    continue
                x = ws[i] if i < len(ws) else ''
                c[0] += 1; c[1 if x == y else 2 if x == src[i] else 3] += 1
    print(name + ' ' + ' | '.join(f"{k}: places {c[0]}, the reversal's item {c[1]}, the copy's item {c[2]}, neither {c[3]}" for k, c in out.items()))
