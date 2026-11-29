"""At her first written place (the answer's top place): the share that slips by one, by the carry (sum) or borrow (difference)
entering that place, by whether any carry occurs in the record, and by the answer's length. Pooled over the laps given."""
import sys, re, collections
sys.path.insert(0, '.')
from slip_read import P, chain
REC = re.compile(r'^(\d+) ([+\-]) (\d+) = (\d+)$')
n = collections.Counter(); s = collections.Counter()
for arg in sys.argv[1:]:
    name, d = arg.split('=', 1)
    for line in open(f'{d}/forms.written', encoding='utf-8', errors='replace'):
        f = line.rstrip('\n').split('\t')
        if len(f) < 4 or f[0].split(':')[1] not in ('sum', 'difference'): continue
        lines = f[2].split('\\n')
        for i, r in enumerate([f[1].split('\\n')[-1] + lines[0]] + lines[1:-1]):
            m = REC.match(r.strip())
            if not m: continue
            a, op, b, w = int(m[1]), m[2], int(m[3]), int(m[4])
            t = a + b if op == '+' else a - b
            if t < 0 or t < 10: continue
            W, T = P(w), P(t)
            if len(W) != len(T) or any(W[k] != T[k] for k in range(len(T) - 1)): 
                if not (len(W) == len(T) and W[0] == T[0]): continue
            # keep records whose lower places are all right; ask whether the top slipped by one
            if any(W[k] != T[k] for k in range(len(T) - 1)): continue
            top = len(T) - 1
            cin, kinds = chain(a, b, op)
            anyc = int(any(cin[1:top + 1]))
            key = (op, f'c_in(top)={cin[top]}', f'carry below={anyc}', f'len={len(T)}', 'held' if i == 0 else 'free')
            n[key] += 1
            dd = (W[top] - T[top]) % 10
            s[key] += int(dd in (1, 9))
def show(f):
    agg = collections.defaultdict(lambda: [0, 0])
    for k in n:
        kk = f(k); agg[kk][0] += n[k]; agg[kk][1] += s[k]
    for kk in sorted(agg):
        N, S = agg[kk]; print('  ', kk, f'{S}/{N} = {S/N:.2f}')
print('by op and carry into the top place'); show(lambda k: (k[0], k[1]))
print('by op and any carry below the top'); show(lambda k: (k[0], k[2]))
print('by op and length'); show(lambda k: (k[0], k[3]))
print('by op, carry into top, held/free'); show(lambda k: (k[0], k[1], k[4]))
