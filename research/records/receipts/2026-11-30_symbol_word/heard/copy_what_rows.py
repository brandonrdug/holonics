# Beside copy_what_table: which other capitals stand in a held letter's place, against two shadows read from the state's rows:
# the held letters' common row (their mean, less the live symbols' mean) carried through the pairing the shown symbols fix,
# for the moment row (32) and for the enc row (224).   copy_what_rows.py STATE OUT_PREFIX PARTS
import sys, collections, string
import numpy as np
A_, D, TM2 = 257, 224, 32
RB = 3 * (A_ + 1) * D + 3 * 64 * D + 2 * 64 + 2 * D + 3 * 1088 * D + 2 * 1088 + D * D
MB = RB + A_
tok = open(sys.argv[1], 'rb').read().split(b'\n')[2].split(b' ')
def rows(base, w): return np.array([[int(t) for t in tok[base + c * w: base + (c + 1) * w]] for c in range(A_)], dtype=np.float64)
enc, mb = rows(0, D), rows(MB, TM2)
cls = lambda ch: ord(ch) - 28
low, cap, dig = [cls(c) for c in string.ascii_lowercase], [cls(c) for c in string.ascii_uppercase], [cls(c) for c in string.digits]
shown = dig + cap + [cls(c) for c in '([{']
live = [c for c in range(A_) if np.abs(enc[c]).sum() > 0 and 32 <= c + 28 < 127]
n = np.linalg.norm
cosm = lambda a, b: float(a @ b / (n(a) * n(b) + 1e-30))
print('enc rows: rms norm lowercase %.0f capitals %.0f digits %.0f' % (np.sqrt((enc[low] ** 2).sum(1).mean()), np.sqrt((enc[cap] ** 2).sum(1).mean()), np.sqrt((enc[dig] ** 2).sum(1).mean())))
tw = [cosm(enc[l], enc[c]) for l, c in zip(low, cap)]
ot = [cosm(enc[l], enc[c]) for i, l in enumerate(low) for j, c in enumerate(cap) if i != j]
ll = [cosm(enc[low[i]], enc[low[j]]) for i in range(26) for j in range(26) if i != j]
cc = [cosm(enc[cap[i]], enc[cap[j]]) for i in range(26) for j in range(26) if i != j]
print('enc cosines: a letter with its capital %.3f (min %.3f max %.3f); with another capital %.3f; two lowercase letters %.3f; two capitals %.3f' % (np.mean(tw), min(tw), max(tw), np.mean(ot), np.mean(ll), np.mean(cc)))
twm = [cosm(mb[l], mb[c]) for l, c in zip(low, cap)]
otm = [cosm(mb[l], mb[c]) for i, l in enumerate(low) for j, c in enumerate(cap) if i != j]
llm = [cosm(mb[low[i]], mb[low[j]]) for i in range(26) for j in range(26) if i != j]
ccm = [cosm(mb[cap[i]], mb[cap[j]]) for i in range(26) for j in range(26) if i != j]
print('moment-row cosines: a letter with its capital %.3f; with another capital %.3f; two lowercase letters %.3f; two capitals %.3f' % (np.mean(twm), np.mean(otm), np.mean(llm), np.mean(ccm)))
# a held letter's enc row inside the span of the rows a copy was shown on
Q, _ = np.linalg.qr(enc[shown].T)
inside = [float(((Q.T @ enc[l]) ** 2).sum() / (enc[l] ** 2).sum()) for l in low]
Qc, _ = np.linalg.qr(enc[cap].T)
proj = [Q @ (Q.T @ enc[l]) for l in low]
print('a held letter\'s enc row: share of its power inside the span of the %d shown symbols\' rows %.3f; its shadow there pairs with its own row at %.3f of its power and with its capital\'s row at %.3f (cosine of shadow and capital %.3f)' % (len(shown), np.mean(inside), np.mean([float(p @ enc[l] / (enc[l] @ enc[l])) for p, l in zip(proj, low)]), np.mean([float(p @ enc[c] / (enc[l] @ enc[l])) for p, l, c in zip(proj, low, cap)]), np.mean([cosm(p, enc[c]) for p, c in zip(proj, cap)])))
# the faces
pre, parts = sys.argv[2], int(sys.argv[3])
face = collections.defaultdict(dict)
for i in range(parts):
    rws = [l.split('\t') for l in open(f'copy_what.{i}.tsv').read().splitlines()]
    for line in open(f'{pre}_copy_what.{i}/codes.tsv'):
        w = line.rstrip('\n').split('\t')
        try: r, place, code = int(w[0]), int(w[2]), int(w[3])
        except ValueError: continue
        if place == len(rws[r][1]):
            kind, rep, k, src, a = rws[r][0].split(':', 4)
            face[(kind, int(rep), int(k), src)][a] = 2 ** (-code / 2 ** 20)
other = collections.Counter(); cnt = 0
for (kind, rep, k, src), f in face.items():
    if kind != 'lowercase': continue
    cnt += 1
    for X in string.ascii_uppercase:
        if X.lower() != src[k]: other[X] += f.get(X, 0)
tot = sum(other.values())
print('other capitals in a held letter\'s place, share of that mass: ' + ' '.join(f'{X}:{v / tot:.2f}' for X, v in other.most_common(8)))
me, mm = enc[live].mean(0), mb[live].mean(0)
E, M = enc - me, mb - mm
Amap, *_ = np.linalg.lstsq(M[shown], E[shown], rcond=None)
common_m = M[low].mean(0); common_e = E[low].mean(0)
s_m = E[cap] @ (common_m @ Amap); s_e = E[cap] @ common_e
rank = lambda s: ' '.join(string.ascii_uppercase[i] for i in np.argsort(-s)[:8])
print('capitals the held letters\' common moment row pairs best with, through the shown symbols\' pairing:', rank(s_m))
print('capitals the held letters\' common enc row pairs best with:', rank(s_e))
obs = np.array([other[X] for X in string.ascii_uppercase])
print('correlation of the observed other-capital mass with the moment shadow %.2f, with the enc shadow %.2f' % (np.corrcoef(obs, s_m)[0, 1], np.corrcoef(obs, s_e)[0, 1]))
