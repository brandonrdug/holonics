# A ruler: does a held symbol's copy follow how well its two rows agree with the pairing the shown symbols fix?
# A copied symbol is carried by its moment row (32 entries) and written by its enc row (224). The 39 symbols a copy was shown on
# span the moment rows' space, so the map A from a moment row to the row it is written by is fixed on every moment row by a least
# squares fit on the shown symbols; a held symbol x is then written where enc(x) pairs best with A mb(x).
#   align_rows.py STATE FORCED_ROWS FORCED_CODES
import sys, collections, string
import numpy as np
A_, D, TM2 = 257, 224, 32
RB = 3 * (A_ + 1) * D + 3 * 64 * D + 2 * 64 + 2 * D + 3 * 1088 * D + 2 * 1088 + D * D
MB = RB + A_
lines = open(sys.argv[1], 'rb').read().split(b'\n')
tok = lines[2].split(b' ')
def rows(base, w): return np.array([[int(t) for t in tok[base + c * w: base + (c + 1) * w]] for c in range(A_)], dtype=np.float64)
enc, mb = rows(0, D), rows(MB, TM2)
cls = lambda ch: ord(ch) - 28
shown = [cls(c) for c in string.digits + string.ascii_uppercase + '([{']
held = string.ascii_lowercase
live = [c for c in range(A_) if np.abs(enc[c]).sum() > 0 and 32 <= c + 28 < 127]
mean_e, mean_m = enc[live].mean(0), mb[live].mean(0)
E, M = enc - mean_e, mb - mean_m
Amap, *_ = np.linalg.lstsq(M[shown], E[shown], rcond=None)       # mb -> enc on the shown symbols
def stat(c, pool):
    y = M[c] @ Amap
    s = E[pool] @ y
    own = E[c] @ y
    cos = own / (np.linalg.norm(E[c]) * np.linalg.norm(y) + 1e-30)
    return cos, int((s > own).sum())
pool = live
# her own face's probability of each held letter as a copy's item (the forced read)
frows = [l.split('\t') for l in open(sys.argv[2]).read().splitlines()]
code = collections.defaultdict(dict)
for line in open(sys.argv[3]):
    w = line.rstrip('\n').split('\t')
    try: r, place, cd = int(w[0]), int(w[2]), int(w[3])
    except ValueError: continue
    code[r][place] = cd
per = collections.defaultdict(list)
for r, (label, known, _) in enumerate(frows):
    if not label.startswith('copy-lowercase'): continue
    start = known.index('= ') + 2
    for i in range(start, len(known)):
        if known[i] != ' ': per[known[i]].append(2 ** (-code[r][i] / 2 ** 20))
xs, ys, rk = [], [], []
print('letter  cos(enc, A mb)  symbols ahead of it  copy p (n)')
for ch in held:
    cos, ahead = stat(cls(ch), pool)
    p = sum(per[ch]) / len(per[ch]) if per[ch] else float('nan')
    print(f'  {ch}      {cos:6.3f}          {ahead:3d}              {p:.3f} ({len(per[ch])})')
    if per[ch]: xs.append(cos); ys.append(p); rk.append(ahead)
xs, ys, rk = np.array(xs), np.array(ys), np.array(rk)
print('shown symbols: mean cos %.3f, ahead %.2f' % (np.mean([stat(c, pool)[0] for c in shown]), np.mean([stat(c, pool)[1] for c in shown])))
print('held lowercase: mean cos %.3f, none ahead in %d of %d' % (xs.mean(), int((rk == 0).sum()), len(rk)))
print('correlation of copy p with cos: %.3f; mean p where none is ahead %.3f (n=%d), where some is %.3f (n=%d)' % (np.corrcoef(xs, ys)[0, 1], ys[rk == 0].mean() if (rk == 0).any() else float('nan'), int((rk == 0).sum()), ys[rk > 0].mean() if (rk > 0).any() else float('nan'), int((rk > 0).sum())))
# the planted control: a held row made of its fitted image reads cos 1
c = cls('a'); E2 = E.copy(); E2[c] = M[c] @ Amap
y = M[c] @ Amap; print('planted control cos %.3f' % (E2[c] @ y / (np.linalg.norm(E2[c]) * np.linalg.norm(y))))
