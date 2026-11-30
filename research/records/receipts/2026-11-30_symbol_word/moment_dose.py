# A ruler: a held lowercase item under copy against how near its rows lie to its capital's, in the three D-wide tables and in the two
# moment tables (32 a class); and the moment rows' own geometry by set. Run in the cross runs' directory.
import numpy as np, sys
A, D, TM2 = 257, 224, 32
def material(path):
    with open(path, 'rb') as f:
        f.readline(); f.readline(); line = f.readline()
    return np.array(line.split(), dtype=np.int64)
cls = lambda ch: ord(ch) - 28
RB = 1000448; MB = RB + A; MA = MB + (A + 1) * TM2
blocks = [('enc', 0, D), ('before', (A + 1) * D, D), ('after', 2 * (A + 1) * D, D), ('moment_before', MB, TM2), ('moment_after', MA, TM2)]
def row(m, base, w, c): return m[base + c * w: base + (c + 1) * w].astype(float)
def cos(x, y): return float(x @ y / (np.linalg.norm(x) * np.linalg.norm(y) + 1e-9))
out = []
for state, tag in [('XB/STATE.200', 'XB600'), ('XB/STATE.400', 'XB800'), ('XB/STATE.600', 'XB1000')]:
    m = material(state)
    if tag == 'XB1000':
        caps = [cls(c) for c in 'ABCDEFGHIJKLMNOPQRSTUVWXYZ']; lows = [cls(c) for c in 'abcdefghijklmnopqrstuvwxyz']; digs = [cls(c) for c in '0123456789']
        for name, base, w in blocks:
            tw = np.mean([cos(row(m, base, w, c), row(m, base, w, l)) for c, l in zip(caps, lows)])
            nt = np.mean([cos(row(m, base, w, c), row(m, base, w, l)) for i, c in enumerate(caps) for j, l in enumerate(lows) if i != j])
            cc = np.mean([cos(row(m, base, w, c), row(m, base, w, d)) for i, c in enumerate(caps) for j, d in enumerate(caps) if i != j])
            dd = np.mean([cos(row(m, base, w, c), row(m, base, w, d)) for i, c in enumerate(digs) for j, d in enumerate(digs) if i != j])
            nc = np.mean([np.linalg.norm(row(m, base, w, c)) for c in caps]) / 65536
            print(f'{name:14s} cos a letter\'s two cases {tw:+.3f}  a capital and another lowercase {nt:+.3f}  two capitals {cc:+.3f}  two digits {dd:+.3f}  capital row norm {nc:.2f}')
    for b in ('b0', 'b1', 'b3'):
        for line in open(f'cross_{tag}_{b}/forms.written', encoding='utf-8', errors='replace'):
            p = line.rstrip('\n').split('\t')
            if len(p) < 4 or ':copy-lowercase:' not in p[0]: continue
            wi, ri = p[2].split('\\n')[0].split(' '), p[3].split(' ')
            for k, r in enumerate(ri):
                x = wi[k] if k < len(wi) else ''
                got = 2 if x == r else 1 if (len(x) == 1 and x.swapcase() == r) else 0
                out.append((got, *[cos(row(m, base, w, cls(r)), row(m, base, w, cls(r.upper()))) for _, base, w in blocks]))
a = np.array(out, dtype=float); car = a[:, 0] > 0
print(f'held lowercase items under copy over three states: {len(a)}, carried in either case {int(car.sum())}')
for i, (name, _, _) in enumerate(blocks):
    v = a[:, i + 1]; q = np.quantile(v, [1 / 3, 2 / 3])
    th = [car[v <= q[0]].mean(), car[(v > q[0]) & (v <= q[1])].mean(), car[v > q[1]].mean()]
    print(f'{name:14s} corr(carried, twin cosine) = {np.corrcoef(v, car)[0, 1]:+.3f}   carried by thirds of the cosine: {th[0]:.2f} {th[1]:.2f} {th[2]:.2f}')
X = a[:, 1:]; X = (X - X.mean(0)) / X.std(0); y = car - car.mean()
beta = np.linalg.lstsq(X, y, rcond=None)[0]
print('joint least squares on the five cosines (standardized): ' + ' '.join(f'{n}={b:+.3f}' for (n, _, _), b in zip(blocks, beta)))
