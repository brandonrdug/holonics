import sys, collections
# terrain_miss.py NAME=DIR ...: by kind, where a write first leaves its reference answer (the place's index), and what stands there
def rows(d):
    out = {}
    for line in open(f'{d}/forms.written', encoding='utf-8', errors='replace', newline='\n'):
        f = line.rstrip('\n').split('\t')
        if len(f) < 4: continue
        out[f[0]] = (f[1], f[2], f[3])
    return out
names = []
tabs = {}
for arg in sys.argv[1:]:
    n, d = arg.split('=', 1); names.append(n); tabs[n] = rows(d)
kinds = ['sum', 'difference', 'product', 'close', 'copy', 'reverse']
for n in names:
    by = collections.defaultdict(lambda: collections.Counter())
    for key, (p, w, r) in tabs[n].items():
        kind = key.split(':')[1]
        want = r + '\\n'
        got = w
        k = 0
        while k < len(want) and k < len(got) and want[k] == got[k]: k += 1
        if k >= len(want): by[kind]['whole'] += 1; continue
        c = got[k] if k < len(got) else ''
        what = 'short' if c == '\\' and want[k] != '\\' else ('long' if want[k] == '\\' else ('letter' if c.isalpha() else ('digit' if c.isdigit() else 'other')))
        where = 'first' if k == 0 else ('last' if k == len(r) - 1 else ('end' if k == len(r) else 'mid'))
        by[kind][f'{where}:{what}'] += 1
        by[kind]['len_ok' if len(got.split('\\n')[0]) == len(r) else 'len_off'] += 1
    for kind in kinds:
        print(n, kind, ' '.join(f'{a}={b}' for a, b in sorted(by[kind].items())))
