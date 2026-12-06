"""Premise read for founding by tension: do the parts founded between two checkpoints sit where the earlier checkpoint's tension
was? Reads RUN/field_A and field_B: contacts (mask, standing, born) and per place the two contacts that carry the most tension."""
import sys, collections
run, A, B = sys.argv[1], sys.argv[2], sys.argv[3]

def cons(p):
    out = {}
    for l in open(p).readlines()[1:]:
        a = l.rstrip('\n').split('\t')
        out[int(a[0])] = (int(a[2], 16), a[4] == '1', int(a[5]), int(a[1]), a[6])
    return out

ca, cb = cons('%s/field_%s/contacts.tsv' % (run, A)), cons('%s/field_%s/contacts.tsv' % (run, B))
uid_a = {v[3]: k for k, v in ca.items()}
stand_a = {k: v for k, v in ca.items() if v[1]}
one = collections.Counter()
pair = collections.Counter()
for f in ('held', 'reference'):
    for l in open('%s/field_%s/%s.tsv' % (run, A, f)):
        a = l.rstrip('\n').split('\t')
        if a[0] == 'label':
            continue
        t1, h1, t2, h2 = int(a[22]), int(a[23]), int(a[24]), int(a[25])
        if t1 >= 0:
            one[t1] += h1
        if t1 >= 0 and t2 >= 0:
            pair[tuple(sorted((t1, t2)))] += min(h1, h2)
masks = {k: v[0] for k, v in stand_a.items()}
founded = [(k, v) for k, v in cb.items() if v[1] and v[2] > int(A) and v[3] not in uid_a]
print('standing at %s: %d; founded after it and standing at %s: %d' % (A, len(stand_a), B, len(founded)))
rank_one = {c: r for r, (c, _) in enumerate(one.most_common())}
pairs_ranked = [p for p, _ in pair.most_common()]
rank_pair = {p: r for r, p in enumerate(pairs_ranked)}
npairs = len(stand_a) * (len(stand_a) - 1) // 2
for k, v in founded:
    m = v[0]
    # its parents: standing contacts at A whose masks it holds; the join of two, or one extended
    subs = [c for c, mc in masks.items() if mc and (mc & m) == mc and mc != m]
    best = None
    for i in range(len(subs)):
        for j in range(i + 1, len(subs)):
            if masks[subs[i]] | masks[subs[j]] == m:
                p = tuple(sorted((subs[i], subs[j])))
                r = rank_pair.get(p, 10 ** 6)
                if best is None or r < best[0]:
                    best = (r, 'join', p)
    if best is None:
        par = max(subs, key=lambda c: bin(masks[c]).count('1')) if subs else None
        best = (rank_one.get(par, 10 ** 6), 'extension', par)
    print('born %4d  %-48s %-9s parents %-12s tension rank %s of %s' % (v[2], v[4][:48], best[1], best[2], best[0] if best[0] < 10 ** 6 else 'none',
                                                                     len(pair) if best[1] == 'join' else len(one)))
print('pairs carrying tension: %d of %d possible' % (len(pair), npairs))
