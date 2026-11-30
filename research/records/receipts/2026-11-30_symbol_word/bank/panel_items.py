# The panel's own rows read by the host ruler: at each answer item, the probability of the reference's symbol (the earlier items
# given as the reference's), by kind and item position.   panel_items.py ROWS OUT/codes.tsv [per-row kind]
import sys, collections
rows = [l.split('\t') for l in open(sys.argv[1]).read().splitlines()]
acc = collections.defaultdict(lambda: collections.defaultdict(list)); per = collections.defaultdict(dict)
for line in open(sys.argv[2]):
    w = line.rstrip('\n').split('\t')
    try: r, place = int(w[0]), int(w[2])
    except ValueError: continue
    label, known, ref = rows[r][0], rows[r][1], rows[r][2]
    first = len(known)
    if place < first or (place - first) % 2: continue
    kind = label.split(':')[1]; i = (place - first) // 2
    p = 2 ** (-int(w[3]) / 2 ** 20); acc[kind][min(i, 4)].append(p); per[(kind, known)][i] = p
print('probability of the reference symbol by item position 1, 2, 3, 4, 5+ (mean over rows; earlier items given)')
for kind in sorted(acc):
    print(f'{kind:18s} ' + '  '.join(f'{sum(v) / len(v):.2f} (n={len(v)})' for _, v in sorted(acc[kind].items())))
if len(sys.argv) > 3:
    for (kind, known), d in per.items():
        if kind == sys.argv[3]: print('  ', known, ' '.join(f'{d[i]:.2f}' for i in sorted(d)))
