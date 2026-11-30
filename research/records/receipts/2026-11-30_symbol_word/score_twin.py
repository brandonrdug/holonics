import sys, collections
tot = collections.Counter()
for path in sys.argv[1:]:
    for line in open(path, encoding='utf-8', errors='replace'):
        p = line.rstrip('\n').split('\t')
        if len(p) < 4: continue
        kind = p[0].split(':')[1]
        if not kind.endswith('lowercase') and not kind.endswith('capitals'): continue
        wi, ri = p[2].split('\\n')[0].split(' '), p[3].split(' ')
        same = twin = 0
        for k, r in enumerate(ri):
            x = wi[k] if k < len(wi) else ''
            same += int(x == r); twin += int(len(x) == 1 and x != r and x.swapcase() == r)
        tot[kind, 'items'] += len(ri); tot[kind, 'itself'] += same; tot[kind, 'other case'] += twin
        tot[kind, 'records'] += 1; tot[kind, 'records whole in either case'] += int(same + twin == len(ri) and len(wi) >= len(ri)); tot[kind, 'records whole'] += int(same == len(ri))
for k in sorted({k for k, _ in tot}):
    print(k, ' '.join(f'{n}={v}' for (kk, n), v in sorted(tot.items()) if kk == k))
