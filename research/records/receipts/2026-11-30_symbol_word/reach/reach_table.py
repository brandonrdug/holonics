# Reads read-reach's codes.tsv: by kind (the row's label) and setting, the mean code in bits at the answer's item places.
#   reach_table.py ROWS OUT/codes.tsv FIRST SETTING...   FIRST the answer's first place; items stand at FIRST, FIRST+2, ...
import sys, collections
rows = [l.split('\t') for l in open(sys.argv[1]).read().splitlines()]
kinds = [r[0].split(':')[1] for r in rows]
first = int(sys.argv[3]); names = sys.argv[4:]
acc = collections.defaultdict(lambda: [0.0] * len(names)); n = collections.Counter()
for line in open(sys.argv[2]):
    w = line.rstrip('\n').split('\t')
    try: r, place = int(w[0]), int(w[2])
    except ValueError: continue
    if place < first or (place - first) % 2: continue
    k = kinds[r]; n[k] += 1
    for i in range(len(names)): acc[k][i] += int(w[3 + i]) / 2 ** 20
print('bits a place at the answer\'s items; ' + '  '.join(names))
for k in sorted(acc):
    print(f'{k:18s} items={n[k]:3d}  ' + '  '.join(f'{v / n[k]:6.2f}' for v in acc[k]))
