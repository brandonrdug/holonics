# A written panel scored by item against the reference, by kind: items at the reference's symbol in place (the write cut at its
# first line's end and split at spaces), rows written whole, and what stands where the reference's symbol does not (its set).
# score_items.py forms.written [more…]
import sys, collections
def kind_set(c):
    return 'lower' if c.islower() else 'capital' if c.isupper() else 'digit' if c.isdigit() else 'bracket' if c in '()[]{}<>' else 'other'
for path in sys.argv[1:]:
    hit = collections.Counter(); tot = collections.Counter(); whole = collections.Counter(); rows = collections.Counter(); first = collections.Counter(); sets = collections.defaultdict(collections.Counter)
    for line in open(path).read().splitlines():
        label, prompt, written, ref = line.split('\t')
        kind = label.split(':')[1]
        w = written.replace('\\n', '\n').split('\n')[0].split(' ')
        r = ref.split(' ')
        w = [x for x in w]
        while w and w[0] == '': w.pop(0)
        rows[kind] += 1
        ok = 0
        for i, s in enumerate(r):
            tot[kind] += 1
            got = w[i] if i < len(w) else ''
            if got == s: hit[kind] += 1; ok += 1
            else: sets[kind][kind_set(got[:1]) if got else 'none'] += 1
            if i == 0 and got == s: first[kind] += 1
        whole[kind] += ok == len(r)
    print(path)
    for k in sorted(tot):
        print(f'  {k:20s} items {hit[k]:3d} of {tot[k]:3d}   first item {first[k]:2d} of {rows[k]:2d}   rows whole {whole[k]:2d} of {rows[k]:2d}   misses stand as {dict(sets[k])}')
