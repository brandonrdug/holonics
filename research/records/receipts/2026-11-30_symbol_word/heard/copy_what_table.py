# What stands in an item's place under a copy at one state: her own face summed by the asked symbol's relation to the source's item.
#   copy_what_table.py OUT_PREFIX PARTS  -> reads copy_what.I.tsv and OUT_PREFIX_copy_what.I/codes.tsv
import sys, collections, string
pre, parts = sys.argv[1], int(sys.argv[2])
face = collections.defaultdict(dict)   # (kind, rep, k, src) -> asked -> p
for i in range(parts):
    rows = [l.split('\t') for l in open(f'copy_what.{i}.tsv').read().splitlines()]
    for line in open(f'{pre}_copy_what.{i}/codes.tsv'):
        w = line.rstrip('\n').split('\t')
        try: r, place, code = int(w[0]), int(w[2]), int(w[3])
        except ValueError: continue
        if place == len(rows[r][1]):
            kind, rep, k, src, a = rows[r][0].split(':', 4)
            face[(kind, int(rep), int(k), src)][a] = 2 ** (-code / 2 ** 20)
def rel(kind, s, a):
    if a == s: return 'itself'
    if a.swapcase() == s and a.isalpha(): return 'its twin in the other case'
    if a == '\\n': return "the line's end"
    if a.islower(): return 'another lowercase letter'
    if a.isupper(): return 'another capital'
    if a.isdigit(): return 'a digit'
    return 'a bracket'
order = ['itself', 'its twin in the other case', 'another lowercase letter', 'another capital', 'a digit', 'a bracket', "the line's end", 'not asked']
for kind in ('lowercase', 'capitals'):
    by = collections.defaultdict(lambda: collections.defaultdict(list)); src_other = collections.defaultdict(list)
    for (kd, rep, k, src), f in face.items():
        if kd != kind: continue
        s = src[k]; tot = collections.Counter()
        for a, p in f.items(): tot[rel(kind, s, a)] += p
        tot['not asked'] = 1 - sum(f.values())
        for name in order: by[min(k, 4)][name].append(tot[name]); by['all'][name].append(tot[name])
        # of the other symbols of its own set and of the twin set: those that stand elsewhere in the source
        others = set(src) - {s}
        by['all']['another item of the source, as written'].append(sum(f.get(o, 0) for o in others))
        by['all']['another item of the source, in the other case'].append(sum(f.get(o.swapcase(), 0) for o in others if o.swapcase() != s))
    print(f'== copy on {kind}: mean probability at an item\'s place, by item (n items: ' + ', '.join(f'{j if j != 4 else "5+"}: {len(by[j]["itself"])}' for j in range(5) if by[j]) + ')')
    print(f'{"":46s} item 1    2      3      4      5+    | all')
    for name in order + ['another item of the source, as written', 'another item of the source, in the other case']:
        cells = ' '.join(f'{sum(by[j][name]) / len(by[j][name]):.3f} ' if by[j].get(name) else '  -    ' for j in range(5))
        print(f'{name:46s} {cells}| {sum(by["all"][name]) / len(by["all"][name]):.3f}')
