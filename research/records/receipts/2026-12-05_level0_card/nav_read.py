"""Premise read for navigators: a navigator (T, A, dir) is set when the unit T arrives, at the last A before it (T itself where A is
T) one place on in its direction, and then walks one place a tick; the unit it stands on is a source. Held out: train on the first
3/4 of 4 M octets of a slice, read the rest; the code of the answer places (from '=' to the line's end) and of every place."""
import sys, math, collections
store, slices = sys.argv[1], sys.argv[2].split(',')
NAVS = [('=', 'y', 1), ('=', '=', -1), ('\n', '\n', 1), ('=', '=', 1), (' ', ' ', 1), (' ', ' ', -1), ('\n', ' ', 1)]
def presented(d, T, A, step):
    n = len(d); out = [None] * n; last = {}; pos = None
    T, A = ord(T), ord(A)
    for i in range(n):
        out[i] = d[pos] if pos is not None and 0 <= pos < i else None
        if pos is not None:
            pos += step
        x = d[i]
        if x == T:
            # backward from T itself; forward from the last A before it (T's own last occurrence where A is T)
            anchor = i if (A == T and step < 0) else last.get(A)
            pos = None if anchor is None else anchor + step
        last[x] = i
    return out
def code(d, ctx, places):
    cut = len(d) * 3 // 4
    cnt = collections.defaultdict(collections.Counter); tot = collections.Counter()
    for i in range(2, cut):
        c = ctx(i); cnt[c][d[i]] += 1; tot[c] += 1
    c1 = collections.defaultdict(collections.Counter); t1 = collections.Counter()
    for i in range(1, cut):
        c1[d[i-1]][d[i]] += 1; t1[d[i-1]] += 1
    bits, m = 0.0, 0
    for i in range(cut, len(d)):
        if not places[i]: continue
        x = d[i]; c = ctx(i)
        p1 = (c1[d[i-1]][x] + 1) / (t1[d[i-1]] + 256)
        bits -= math.log2((cnt[c][x] + 8 * p1) / (tot[c] + 8)); m += 1
    return bits / max(m, 1)
for sl in slices:
    d = list(open(f'{store}/DOCS_{sl}.bin', 'rb').read(4_000_000))
    n = len(d)
    ans = [False] * n; inside = False
    for i in range(n):
        ans[i] = inside
        if d[i] == ord('='): inside = True
        elif d[i] == 10: inside = False
    every = [True] * n
    base_all = code(d, lambda i: (d[i-1], d[i-2]), every)
    base_ans = code(d, lambda i: (d[i-1], d[i-2]), ans)
    print(f'{sl}: last two units: every place {base_all:.3f}, answer places {base_ans:.3f} bits an octet ({sum(ans)} answer places)')
    for T, A, s in NAVS:
        p = presented(d, T, A, s)
        a = code(d, lambda i: (d[i-1], d[i-2], p[i]), every)
        b = code(d, lambda i: (d[i-1], d[i-2], p[i]), ans)
        print(f'   navigator ({T!r}, {A!r}, {s:+d}): every place {a:.3f} ({a-base_all:+.3f}), answer places {b:.3f} ({b-base_ans:+.3f})')
