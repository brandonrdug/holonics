# Scores the cross panels on a state whose moment rows were rotated (plant_rows.py rot-moments): for each kind, the items written
# as the reference's symbol, as the symbol one step on in its set (whose moment rows the source's symbol holds), one step back, or
# another. Answer places only.   score_rot.py PANEL/forms.written ...
import sys, collections
caps, digs = 'ABCDEFGHIJKLMNOPQRSTUVWXYZ', '0123456789'
def step(ch, k):
    for g in (caps, digs):
        if ch in g: return g[(g.index(ch) + k) % len(g)]
    return None
tot = collections.defaultdict(lambda: [0, 0, 0, 0])
for path in sys.argv[1:]:
    for line in open(path, newline='\n'):
        p = line.rstrip('\n').split('\t')
        if len(p) < 4 or '-' not in p[0].split(':')[1]: continue
        kind = p[0].split(':')[1]
        ws, rs = p[2].split('\\n')[0].split(' '), p[3].split(' ')
        for k, r in enumerate(rs):
            x = ws[k] if k < len(ws) else ''
            t = tot[kind]; t[0] += 1; t[1] += (x == r); t[2] += (x == step(r, 1)); t[3] += (x == step(r, -1))
for kind in sorted(tot):
    n, same, nxt, prev = tot[kind]
    print(f'{kind:18s} items={n:4d} the reference\'s={same:4d} one step on={nxt:4d} one step back={prev:4d} another={n - same - nxt - prev:4d}')
