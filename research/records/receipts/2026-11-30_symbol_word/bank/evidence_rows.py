# Rows for the evidence read: a copy prompt whose first source item is one symbol, asked at the first answer place for each of a
# set of symbols (the source itself, the shown symbols nearest it by word, its other case, the same for every other source).
#   evidence_rows.py KEY OUT   (KEY: lines "class r1 r2 ..." under a "periods" line; a state's own key)
import sys
lines = open(sys.argv[1]).read().splitlines()
key = {int(l.split()[0]): tuple(map(int, l.split()[1:])) for l in lines[1:]}
addr = lambda ch: key[ord(ch) - 28]
sh = lambda a, b: sum(x == y for x, y in zip(addr(a), addr(b)))
digits = '0123456789'; caps = 'ABCDEFGHIJKLMNOPQRSTUVWXYZ'; lows = caps.lower(); opens = '([{'
shown = digits + caps + opens
fill = 'mkw'
out = open(sys.argv[2], 'w'); n = 0
for name, sources in (('held', [c for c in 'abcdefghijlnopqrstuv' if c not in fill][:14]), ('shown', list('ABCDEFGHIJLNOP'))):
    asked = []
    for h in sources:
        top = max(sh(s, h) for s in shown if s != h)
        near = [s for s in shown if s != h and sh(s, h) == top][:2]
        other = h.upper() if h.islower() else h.lower()
        heldnear = [s for s in lows if s != h and s not in fill and sh(s, h) == max(sh(t, h) for t in lows if t != h)][:1]
        for a, role in [(h, 'self')] + [(s, f'near{top}') for s in near] + [(other, 'case')] + [(s, 'heldnear') for s in heldnear]:
            asked.append((a, role, h))
    for h in sources:
        for a, role, owner in asked:
            out.write(f'terrain:{name}|{h}|{a}|{role if owner == h else "x"}|{owner}|{sh(a, h)}:r{n}\tcopy {h} {fill[0]} {fill[1]} {fill[2]} = \t{a}\n'); n += 1
print('rows', n)
