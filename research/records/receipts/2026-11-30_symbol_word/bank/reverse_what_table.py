# What stands in a capital's place under a reversal after three digits (first answer place), at one state.
#   reverse_what_table.py ROWS OUT/codes.tsv KEY
import sys, collections, string
rows = [l.split('\t') for l in open(sys.argv[1]).read().splitlines()]
key = {int(l.split()[0]): tuple(map(int, l.split()[1:])) for l in open(sys.argv[3]).read().splitlines()[1:] if len(l.split()) == 4}
addr = lambda ch: key[ord(ch) - 28]
p = {}
for line in open(sys.argv[2]):
    w = line.rstrip('\n').split('\t')
    try: r, place, code = int(w[0]), int(w[2]), int(w[3])
    except ValueError: continue
    if place == len(rows[r][1]): p[r] = 2 ** (-code / 2 ** 20)
face = collections.defaultdict(lambda: collections.defaultdict(list))   # X -> asked -> [p]
src = {}
for r, pr in p.items():
    X, asked, rep, d = rows[r][0].split(':')
    face[X][asked].append(pr); src[(X, rep)] = d
dig = {d: addr(d) for d in string.digits}
print('digits:', ' '.join(f'{d}{dig[d]}' for d in string.digits), ' T', addr('T'))
tot = collections.Counter(); share = collections.defaultdict(list)
print('capital addr | p itself | digits sum | T | the digit on its rings 3 and 5 | on 3,7 | on 5,7 | best digit')
for X in string.ascii_uppercase:
    a = addr(X); f = {k: sum(v) / len(v) for k, v in face[X].items()}
    ds = sum(f[d] for d in string.digits)
    m35 = [d for d in string.digits if dig[d][0] == a[0] and dig[d][1] == a[1]]
    m37 = [d for d in string.digits if dig[d][0] == a[0] and dig[d][2] == a[2]]
    m57 = [d for d in string.digits if dig[d][1] == a[1] and dig[d][2] == a[2]]
    best = max(string.digits, key=lambda d: f[d])
    n = lambda d: sum(1 for i in range(3) if dig[d][i] == a[i])
    print(f'{X} {a} | {f[X]:.3f} | {ds:.3f} | {f["T"] if X != "T" else float("nan"):.3f} | {",".join(m35) or "-"}:{sum(f[d] for d in m35):.3f} | {",".join(m37) or "-"}:{sum(f[d] for d in m37):.3f} | {",".join(m57) or "-"}:{sum(f[d] for d in m57):.3f} | {best}:{f[best]:.3f} shares {n(best)} rings')
    for d in string.digits: share[n(d)].append(f[d])
    tot['itself'] += f[X]; tot['digits'] += ds
print('mean over 26 capitals: itself %.3f, the ten digits together %.3f' % (tot['itself'] / 26, tot['digits'] / 26))
for k in sorted(share): print(f'a digit sharing {k} of the capital\'s three ring rows: mean p {sum(share[k]) / len(share[k]):.4f} (n={len(share[k])})')
# was a digit written one of the three in the source?
