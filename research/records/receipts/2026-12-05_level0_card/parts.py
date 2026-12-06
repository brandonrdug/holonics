"""Held code by part at lap 750 for several runs side by side (a ruler; the lead, December 6): usage parts.py RUN/DIR,... [RUNROOT]."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from field import load, tables
RUN = sys.argv[2] if len(sys.argv) > 2 else '.local/run/'
PICK = [('raster', 'edge across, the row above not'), ('raster', 'edge across, the row above the same'), ('raster', 'edge down'), ('raster', 'background'),
        ('wave', 'turning'), ('wave', 'held'), ('wave', 'rising'),
        ('terrain:copy', None), ('terrain:reverse', None), ('world:worked-product', None)]
TXT = ['books', 'theory', 'logic', 'code', 'science', 'web', 'wikidata']
TP = ['word 1st', 'word 4th-6th', 'symbol']
def sums(d):
    out = {}
    r = tables(load(d + '/reference.tsv'), {})
    for kind, part in PICK:
        k = r.get(kind)
        if not k: continue
        out[(kind, part or 'all')] = sum(v[1] for v in k['part'].values()) if part is None else k['part'][part][1]
    h = tables(load(d + '/held.tsv'), {}, part_from=False)
    for kind in TXT:
        k = h.get(kind)
        if not k: continue
        for p in TP:
            out[(kind, p)] = k['part'][p][1]
        out[(kind, 'all')] = sum(v[1] for v in k['part'].values())
    return out
names = sys.argv[1].split(',')
S = {n: sums(RUN + n + '/field_750') for n in names}
keys = list(S[names[0]].keys())
print('%-38s' % 'kind part' + ''.join('%9s' % n.split('/')[-2][-3:] + n[-1] for n in names))
for k in keys:
    print('%-38s' % ('%s | %s' % k)[:38] + ''.join('%10d' % round(S[n].get(k, 0) / 65536) for n in names))
