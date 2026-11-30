# Two reads on her face at each copied item's place (copy_what's rows), with her enc rows from the same state.
# (1) The shadow: a held letter's enc row inside the span of the rows a copy was shown on; does its pairing with the capital against
#     its pairing with the letter (in the letter's power) follow her face's log2 p(capital)/p(letter), place by place?
# (2) A planted term, a ruler: z(a) += g <enc(a), enc(source's item)> / (the mean power of an enc row), the source's place heard whole
#     (the lock at weight one, which no read here shows); g in bits on the heard symbol's own row.
#   copy_what_plant.py STATE OUT_PREFIX PARTS
import sys, collections, string
import numpy as np
A_, D = 257, 224
tok = open(sys.argv[1], 'rb').read().split(b'\n')[2].split(b' ')
enc = np.array([[int(t) for t in tok[c * D: (c + 1) * D]] for c in range(A_)], dtype=np.float64)
cls = lambda ch: 10 - 28 if ch == '\\n' else ord(ch) - 28
shown = [cls(c) for c in string.digits + string.ascii_uppercase + '([{']
Q, _ = np.linalg.qr(enc[shown].T)
power = float((enc[[cls(c) for c in string.ascii_letters + string.digits]] ** 2).sum(1).mean())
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
xs, ys = [], []
for (kind, rep, k, src), f in face.items():
    if kind != 'lowercase': continue
    l = src[k]; sh = Q @ (Q.T @ enc[cls(l)])
    xs.append(float((enc[cls(l.upper())] - enc[cls(l)]) @ sh / (enc[cls(l)] @ enc[cls(l)]))); ys.append(np.log2(f[l.upper()] / f[l]))
print('(1) the shadow, %d places: pairing with the capital less pairing with the letter, in the letter\'s power: mean %.3f (min %.3f, max %.3f); correlation with her log2 p(capital)/p(letter): %.2f' % (len(xs), np.mean(xs), min(xs), max(xs), np.corrcoef(xs, ys)[0, 1]))
per = collections.defaultdict(lambda: ([], []))
for (kind, rep, k, src), f in face.items():
    if kind == 'lowercase': per[src[k]][0].append(f[src[k]]); per[src[k]][1].append(f[src[k].upper()])
lx = []; ly = []
for l, (a, b) in per.items():
    sh = Q @ (Q.T @ enc[cls(l)])
    lx.append(float((enc[cls(l.upper())] - enc[cls(l)]) @ sh / (enc[cls(l)] @ enc[cls(l)]))); ly.append(np.log2(np.mean(b) / np.mean(a)))
print('    by letter (%d letters, mean faces): correlation %.2f' % (len(lx), np.corrcoef(lx, ly)[0, 1]))
print('(2) the planted term, the source\'s place heard whole; mean probability at an item\'s place')
print('    gain in bits | held lowercase: itself  its capital  another capital  another lowercase | by item 1, 2, 3, 4, 5+ (itself) | shown capitals: itself')
asked = None
for g in (0, 2, 4, 6, 8, 12, 16, 24):
    tot = collections.defaultdict(list); by = collections.defaultdict(list); capi = []
    for (kind, rep, k, src), f in face.items():
        s = src[k]; names = list(f); p = np.array([f[a] for a in names])
        gram = np.array([enc[cls(a)] @ enc[cls(s)] for a in names]) / power
        q = p * 2.0 ** (g * (gram - gram.max())); q /= q.sum()
        d = dict(zip(names, q))
        if kind == 'capitals': capi.append(d[s]); continue
        tot['itself'].append(d[s]); tot['twin'].append(d[s.upper()]); by[min(k, 4)].append(d[s])
        tot['cap'].append(sum(v for a, v in d.items() if a.isupper() and a != s.upper())); tot['low'].append(sum(v for a, v in d.items() if a.islower() and a != s))
    m = lambda v: sum(v) / len(v)
    print(f'    {g:4d}         | {m(tot["itself"]):.3f}  {m(tot["twin"]):.3f}  {m(tot["cap"]):.3f}  {m(tot["low"]):.3f} | ' + ' '.join(f'{m(by[j]):.3f}' for j in range(5)) + f' | {m(capi):.3f}')
