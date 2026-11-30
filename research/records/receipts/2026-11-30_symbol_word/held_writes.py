import sys, collections
def items(s): return s.split(' ')
tot = collections.Counter()
for path in sys.argv[1:]:
    for line in open(path, encoding='utf-8', errors='replace'):
        p = line.rstrip('\n').split('\t')
        if len(p) < 4: continue
        label, prompt, written, ref = p[0], p[1], p[2], p[3]
        kind = label.split(':')[1]
        if kind not in ('copy-lowercase', 'reverse-capitals', 'reverse-lowercase', 'copy-capitals', 'reverse-digits', 'close-capitals'): continue
        src = prompt.strip().split(' ')[1:-1]
        w = written.split('\\n')[0]
        wi, ri = items(w), items(ref)
        for k, r in enumerate(ri):
            tot[kind, 'items'] += 1
            x = wi[k] if k < len(wi) else ''
            if x == r: tot[kind, 'same'] += 1
            elif len(x) == 1 and x.swapcase() == r: tot[kind, 'case twin'] += 1
            elif len(x) == 1 and x in src: tot[kind, 'another of the source'] += 1
            elif len(x) == 1 and x.swapcase() in src: tot[kind, 'twin of another of the source'] += 1
            elif len(x) == 1 and x.isupper(): tot[kind, 'other capital'] += 1
            elif len(x) == 1 and x.islower(): tot[kind, 'other lowercase'] += 1
            elif len(x) == 1 and x.isdigit(): tot[kind, 'digit'] += 1
            else: tot[kind, 'other'] += 1
        tot[kind, 'records'] += 1
        tot[kind, 'first item same'] += int(len(wi) > 0 and wi[0] == ri[0])
        tot[kind, 'first item twin'] += int(len(wi) > 0 and len(wi[0]) == 1 and wi[0].swapcase() == ri[0])
        tot[kind, 'srclen'] += len(src)
kinds = sorted({k for k, _ in tot})
for k in kinds:
    print(k, ' '.join(f'{n}={v}' for (kk, n), v in sorted(tot.items()) if kk == k))
