"""Does the tension two standing contacts carry together locate the saving of their join? On the held rows at a checkpoint: each
pair's tension (the places where they are the two most tense contacts, the lesser share summed), against the adaptive code its join
saves over the better of the two (counts kept as she keeps them, keyed by the sources' ring digits)."""
import sys, os, collections, math, random
sys.path.insert(0, 'research/records/receipts/2026-12-05_level0_card')
from plate import load, octets  # noqa: E402
run, lap = sys.argv[1], sys.argv[2]
d = '%s/field_%s' % (run, lap)
cons = {}
for l in open(d + '/contacts.tsv').readlines()[1:]:
    a = l.rstrip('\n').split('\t')
    cons[int(a[0])] = (int(a[2], 16), a[4] == '1')
lagonly = {c: m for c, (m, st) in cons.items() if st and m and m < (1 << 24)}
pair = collections.Counter()
for l in open(d + '/held.tsv'):
    a = l.rstrip('\n').split('\t')
    if a[0] == 'label':
        continue
    t1, h1, t2, h2 = int(a[22]), int(a[23]), int(a[24]), int(a[25])
    if t1 in lagonly and t2 in lagonly:
        pair[tuple(sorted((t1, t2)))] += min(h1, h2)
rows = [octets(r) for r in load(d + '/held.tsv').values()]
R = (5, 7, 9)


def bits_of(mask):
    return [(b // 3 + 1, R[b % 3]) for b in range(24) if mask >> b & 1]


def code(mask):
    src = bits_of(mask)
    cnt = collections.defaultdict(collections.Counter)
    tot = collections.Counter()
    b = 0.0
    for o in rows:
        for j in range(9, len(o)):
            k = tuple(o[j - lag] % r for lag, r in src)
            c = cnt[k]
            b -= math.log2((c[o[j]] + 0.5) / (tot[k] + 128))
            c[o[j]] += 1
            tot[k] += 1
    return b


one = {c: code(m) for c, m in lagonly.items()}
cs = sorted(lagonly)
allp = [(cs[i], cs[k]) for i in range(len(cs)) for k in range(i + 1, len(cs)) if lagonly[cs[i]] | lagonly[cs[k]] not in (lagonly[cs[i]], lagonly[cs[k]])]
hot = [p for p in allp if pair[p] > 0]
cold = [p for p in allp if pair[p] == 0]
random.seed(1)
pick = hot + random.sample(cold, min(len(cold), 60))
res = []
for p in pick:
    m = lagonly[p[0]] | lagonly[p[1]]
    if bin(m).count('1') > 18:
        continue
    s = min(one[p[0]], one[p[1]]) - code(m)
    res.append((pair[p], s, p))
res.sort(key=lambda x: -x[0])
n = len(res)
rt = {id(x): i for i, x in enumerate(sorted(res, key=lambda x: -x[0]))}
rs = {id(x): i for i, x in enumerate(sorted(res, key=lambda x: -x[1]))}
dd = sum((rt[id(x)] - rs[id(x)]) ** 2 for x in res)
rho = 1 - 6 * dd / (n * (n * n - 1))
print('pairs read: %d (%d with tension, %d without); Spearman rank agreement of tension with the join\'s saving: %.3f' % (n, sum(1 for x in res if x[0]), sum(1 for x in res if not x[0]), rho))
q = max(1, n // 5)
for name, part in (('top fifth by tension', res[:q]), ('bottom fifth (no tension)', res[-q:])):
    print('%-28s mean saving %.0f bits, saving > 0 in %d of %d' % (name, sum(x[1] for x in part) / len(part), sum(1 for x in part if x[1] > 0), len(part)))
for x in res[:8]:
    print('  tension %8d  saving %8.0f bits  pair %s' % x)
