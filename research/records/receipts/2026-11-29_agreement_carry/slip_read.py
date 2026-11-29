"""Her slips by place, signed, against the carry (sum) or borrow (difference) entering the slipped place,
and the run of propagates below it. Held answers and her free records pooled per lap, then apart."""
import sys, re, collections
REC = re.compile(r'^(\d+) ([+\-]) (\d+) = (\d+)$')
def P(n): return [int(c) for c in str(n)[::-1]]
def chain(a, b, op):
    A, B = P(a), P(b); c = 0; cin = [0]; kinds = []
    for k in range(max(len(A), len(B))):
        x = A[k] if k < len(A) else 0; y = B[k] if k < len(B) else 0
        if op == '+':
            s = x + y; kinds.append('G' if s >= 10 else 'P' if s == 9 else 'K')
            c = (s + c) // 10
        else:
            s = x - y; kinds.append('G' if s < 0 else 'P' if s == 0 else 'K')
            c = 1 if s - c < 0 else 0
        cin.append(c)
    return cin, kinds
def read(a, op, b, w):
    t = a + b if op == '+' else a - b
    if t < 0: return None
    if w == t: return ('whole',)
    W, T = P(w), P(t)
    if W[0] != T[0]: return ('turn',)
    if len(W) != len(T): return ('length',)
    diff = [k for k in range(len(T)) if W[k] != T[k]]
    if len(diff) != 1: return ('several',)
    k = diff[0]; d = (W[k] - T[k]) % 10
    if d not in (1, 9): return ('far',)
    s = 1 if d == 1 else -1
    cin, kinds = chain(a, b, op)
    # the run below k: the kinds of places k-1 down to the first non-P
    run = 0; j = k - 1
    while j >= 0 and kinds[j] == 'P': run += 1; j -= 1
    setter = kinds[j] if j >= 0 else '-'
    top = (k == len(T) - 1)
    return ('slip', s, cin[k], run, setter, top, k)
if __name__ == '__main__':
  for arg in sys.argv[1:]:
    name, d = arg.split('=', 1)
    tot = collections.Counter(); slips = collections.Counter(); runs = collections.Counter(); tops = collections.Counter(); ks = collections.Counter()
    for line in open(f'{d}/forms.written', encoding='utf-8', errors='replace'):
        f = line.rstrip('\n').split('\t')
        if len(f) < 4: continue
        kind = f[0].split(':')[1]
        if kind not in ('sum', 'difference'): continue
        lines = f[2].split('\\n')
        recs = [f[1].split('\\n')[-1] + lines[0]] + lines[1:-1]
        for r in recs:
            m = REC.match(r.strip())
            if not m: continue
            a, op, b, w = int(m[1]), m[2], int(m[3]), int(m[4])
            c = read(a, op, b, w)
            if c is None: continue
            tot[(op, c[0])] += 1
            if c[0] == 'slip':
                _, s, ci, run, setter, top, k = c
                slips[(op, f'{s:+d}', f'c_in={ci}')] += 1
                runs[(op, f'run={run}', f'setter={setter}')] += 1
                tops[(op, 'top place' if top else 'inner place')] += 1
                ks[(op, f'place {k}')] += 1
    print(name, dict(sorted(tot.items())))
    print('   slips', dict(sorted(slips.items())))
    print('   below', dict(sorted(runs.items())))
    print('   where', dict(sorted(tops.items())), dict(sorted(ks.items())))
