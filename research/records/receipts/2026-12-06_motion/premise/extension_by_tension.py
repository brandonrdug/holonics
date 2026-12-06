"""Does a standing contact's tension locate where an extension saves? On the held rows at a checkpoint: each lag-only contact's
tension (summed over the places where it is among the two most tense), against the best saving of adding one ring source to it."""
import sys, collections, math
sys.path.insert(0, 'research/records/receipts/2026-12-05_level0_card')
from plate import load, octets  # noqa: E402
run, lap = sys.argv[1], sys.argv[2]
d = '%s/field_%s' % (run, lap)
cons = {}
for l in open(d + '/contacts.tsv').readlines()[1:]:
    a = l.rstrip('\n').split('\t')
    cons[int(a[0])] = (int(a[2], 16), a[4] == '1')
lagonly = {c: m for c, (m, st) in cons.items() if st and m and m < (1 << 24)}
ten = collections.Counter()
for l in open(d + '/held.tsv'):
    a = l.rstrip('\n').split('\t')
    if a[0] == 'label':
        continue
    for i in (22, 24):
        ten[int(a[i])] += int(a[i + 1])
rows = [octets(r) for r in load(d + '/held.tsv').values()]
R = (5, 7, 9)


def code(mask):
    src = [(b // 3 + 1, R[b % 3]) for b in range(24) if mask >> b & 1]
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


res = []
for c, m in lagonly.items():
    base = code(m)
    best = max(((base - code(m | 1 << b)), b) for b in range(24) if not m >> b & 1)
    res.append((ten[c], best[0], c, best[1], bin(m).count('1')))
res.sort(key=lambda x: -x[0])
n = len(res)
rt = {x[2]: i for i, x in enumerate(res)}
rs = {x[2]: i for i, x in enumerate(sorted(res, key=lambda x: -x[1]))}
rho = 1 - 6 * sum((rt[k] - rs[k]) ** 2 for k in rt) / (n * (n * n - 1))
print('contacts read: %d; Spearman rank agreement of tension with the best extension\'s saving: %.3f' % (n, rho))
q = max(1, n // 4)
for name, part in (('top quarter by tension', res[:q]), ('bottom quarter', res[-q:])):
    print('%-24s mean best saving %.0f bits, > 0 in %d of %d' % (name, sum(x[1] for x in part) / len(part), sum(1 for x in part if x[1] > 0), len(part)))
for x in res:
    print('  tension %11d  best saving %9.0f bits  contact %d  add bit %d (lag %d digit %d)  sources %d' % (x[0], x[1], x[2], x[3], x[3] // 3 + 1, R[x[3] % 3], x[4]))
