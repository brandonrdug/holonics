# Her own face item by item (the earlier items at the reference): the mean probability of the reference item by its position,
# and the mean count of items a row would hold at the reference.   forced_table.py ROWS OUT/codes.tsv [more OUT/codes.tsv]
import sys, collections
rows = [l.split('\t') for l in open(sys.argv[1]).read().splitlines()]
for path in sys.argv[2:]:
    code = collections.defaultdict(dict)
    for line in open(path):
        w = line.rstrip('\n').split('\t')
        try: r, place, c = int(w[0]), int(w[2]), int(w[3])
        except ValueError: continue
        code[r][place] = c
    by = collections.defaultdict(lambda: collections.defaultdict(list)); allp = collections.defaultdict(list)
    for r, (label, known, _) in enumerate(rows):
        kind = label.split(':')[0]
        start = known.index('= ') + 2
        items = [i for i in range(start, len(known)) if known[i] != ' ']
        for j, i in enumerate(items):
            p = 2 ** (-code[r][i] / 2 ** 20)
            by[kind][min(j, 4)].append(p); allp[kind].append(p)
    print('==', path.split('/')[-2])
    print('kind               item 1   2      3      4      5+     | all items (mean probability, n)')
    for kind in by:
        print(f'{kind:18s} ' + ' '.join(f'{sum(by[kind][j]) / len(by[kind][j]):.3f} ' if by[kind][j] else '  -   ' for j in range(5)) + f'| {sum(allp[kind]) / len(allp[kind]):.3f} (n={len(allp[kind])})')
