import numpy as np, sys
sys.path.insert(0, sys.argv[0].rsplit('/', 1)[0])
from ruler_word import tables, codec, share
by = codec('XB/CODEC')
low = 'abcdefghijklmnopqrstuvwxyz'
out = []
for state, tag in [('XB/STATE.200', 'XB600'), ('XB/STATE.400', 'XB800'), ('XB/STATE.600', 'XB1000')]:
    t = tables(state)
    shown = [by[ord(c)] for c in '0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ([{<)]}>']
    for b in ('b0', 'b1', 'b3'):
        for line in open(f'cross_{tag}_{b}/forms.written', encoding='utf-8', errors='replace'):
            p = line.rstrip('\n').split('\t')
            if len(p) < 4 or ':copy-lowercase:' not in p[0]: continue
            wi, ri = p[2].split('\\n')[0].split(' '), p[3].split(' ')
            for k, r in enumerate(ri):
                x = wi[k] if k < len(wi) else ''
                got = 2 if x == r else 1 if (len(x) == 1 and x.swapcase() == r) else 0
                cl, cu = by[ord(r)], by[ord(r.upper())]
                cs = []
                for ti in range(3):
                    E = t[ti]
                    cs.append(float(E[cl] @ E[cu] / np.linalg.norm(E[cl]) / np.linalg.norm(E[cu])))
                    cs.append(share(E[cl], E[shown]))
                out.append((tag, k, got, *cs))
a = np.array([o[2:] for o in out], dtype=float)
names = ['cos enc', 'inside enc', 'cos before', 'inside before', 'cos after', 'inside after']
for g, nm in [(2, 'written as itself'), (1, 'written as its capital'), (0, 'neither')]:
    m = a[a[:, 0] == g]
    print(f'{nm:24s} items={len(m):3d} ' + ' '.join(f'{n}={m[:, i + 1].mean():.3f}' for i, n in enumerate(names)))
car = a[:, 0] > 0
for i, n in enumerate(names):
    r = np.corrcoef(a[:, i + 1], car)[0, 1]
    print(f'corr(carried, {n}) = {r:+.3f}')
# by place in the answer
for k in range(4):
    m = np.array([o[2] for o in out if o[1] == k])
    print(f'place {k}: items={len(m)} itself={int((m==2).sum())} capital={int((m==1).sum())}')
# by thirds of the letter's alignment
q = np.quantile(a[:, 1], [1/3, 2/3])
for lo, hi, nm in [(-1, q[0], 'lowest third'), (q[0], q[1], 'middle third'), (q[1], 2, 'highest third')]:
    m = a[(a[:, 1] > lo) & (a[:, 1] <= hi)]
    print(f'cos enc {nm}: items={len(m)} carried={int((m[:,0]>0).sum())} ({(m[:,0]>0).mean():.2f})')
