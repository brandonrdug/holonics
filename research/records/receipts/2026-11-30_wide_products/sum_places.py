"""sum_places.py DIR TAG...: the wide sums' panel (`cross_TAG_b0/forms.written`) read against the reference by width: lines whole, at the
reference's length, and each place from the right written at the reference."""
import sys
d = sys.argv[1]
for tag in sys.argv[2:]:
    agg = {}
    for line in open(f'{d}/cross_{tag}_b0/forms.written', newline='\n'):
        label, e, w, r = line.rstrip('\n').split('\t')
        k = label.split(':')[1]
        first = w.split('\\n')[0].strip()
        s = agg.setdefault(k, {'n': 0, 'whole': 0, 'len': 0, 'places': {}})
        s['n'] += 1; s['whole'] += first == r; s['len'] += len(first) == len(r)
        if len(first) == len(r):
            for p in range(len(r)):
                v = s['places'].setdefault(p, [0, 0]); v[0] += 1; v[1] += first[::-1][p] == r[::-1][p]
    print(tag)
    for k, s in sorted(agg.items()):
        print(f"  {k}: lines={s['n']} whole={s['whole']} at_length={s['len']} by_place_from_right=" + ' '.join(f"p{p}={v[1]}/{v[0]}" for p, v in sorted(s['places'].items())))
