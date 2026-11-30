# Her own face at the place after an answer's item (the earlier items at the reference): the probability of the space that goes on,
# by the count of items written, and of the line's end after the last item (the row's asked next symbol).
#   goon_table.py ROWS OUT/codes.tsv [more]
import sys, collections
rows = [l.split('\t') for l in open(sys.argv[1]).read().splitlines()]
for path in sys.argv[2:]:
    code = collections.defaultdict(dict)
    for line in open(path):
        w = line.rstrip('\n').split('\t')
        try: r, place, c = int(w[0]), int(w[2]), int(w[3])
        except ValueError: continue
        code[r][place] = c
    by = collections.defaultdict(lambda: collections.defaultdict(list)); end = collections.defaultdict(list)
    for r, (label, known, _) in enumerate(rows):
        kind = label.split(':')[0]; start = known.index('= ') + 2
        gaps = [i for i in range(start, len(known)) if known[i] == ' ']
        for j, i in enumerate(gaps): by[kind][min(j, 4)].append(2 ** (-code[r][i] / 2 ** 20))
        end[kind].append(2 ** (-code[r][len(known)] / 2 ** 20))
    print('==', path.split('/')[-2])
    print('kind               the space after item 1   2      3      4      5+   | the line\'s end after the last item')
    for kind in by:
        print(f'{kind:18s}                 ' + ' '.join(f'{sum(by[kind][j]) / len(by[kind][j]):.3f} ' if by[kind][j] else '  -   ' for j in range(5)) + f'| {sum(end[kind]) / len(end[kind]):.3f}')
