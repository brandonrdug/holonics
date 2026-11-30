# The reversal's read scored (GUESS_R1): the probability of the asked symbol at the first answer place, by group and by whether the
# symbol's word lies in the span a reversal was shown moving (its ring-7 residue 0, 4 or 6 under DC's key).
#   reverse_table.py ROWS OUT/codes.tsv KEY
import sys, collections
rows = [l.split('\t') for l in open(sys.argv[1]).read().splitlines()]
key = {int(l.split()[0]): tuple(map(int, l.split()[1:])) for l in open(sys.argv[3]).read().splitlines()[1:] if len(l.split()) == 4}
addr = lambda ch: key[ord(ch) - 28]
last = {}
for line in open(sys.argv[2]):
    w = line.rstrip('\n').split('\t')
    try: r, place, code = int(w[0]), int(w[2]), int(w[3])
    except ValueError: continue
    if place == len(rows[r][1]): last[r] = 2 ** (-code / 2 ** 20)
acc = collections.defaultdict(list); per = collections.defaultdict(list)
for r, p in last.items():
    g, X, _ = rows[r][0].split(':')
    inside = addr(X)[2] in (0, 4, 6)
    acc[(g, inside)].append(p); per[(g, X)].append(p)
names = {'B': 'reverse d d d X =   (a capital after three digits)', 'A': 'reverse C C C X =   (capitals throughout)', 'C': 'reverse d d d d =   (shown)', 'E': 'copy x l l l =      (lowercase, asked for the first)'}
for g in 'BACE':
    a, b = acc[(g, True)], acc[(g, False)]
    ma = sum(a) / len(a) if a else float('nan'); mb = sum(b) / len(b) if b else float('nan')
    print(f'{names[g]:55s} ring-7 residue 0, 4 or 6: mean p {ma:.3f} (n={len(a)})   other residues: mean p {mb:.3f} (n={len(b)})   ratio {ma / mb if b and mb > 0 else float("nan"):.2f}')
for g in 'BA':
    print(g, ' '.join(f'{X}{"*" if addr(X)[2] in (0, 4, 6) else ""}:{sum(v) / len(v):.2f}' for (gg, X), v in sorted(per.items()) if gg == g))
