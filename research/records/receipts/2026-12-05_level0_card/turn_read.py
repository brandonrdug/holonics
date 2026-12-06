"""Premise read for a turn source: what the running residue sum since a boundary tells of the next octet, beside the last two
units and beside the open particle's whole name, held out (train on the first 3 M octets of a slice, read the next 1 M)."""
import sys, math, collections
store = sys.argv[1]
SL = sys.argv[2].split(',')
def run(data, ctx):
    n = len(data); cut = n * 3 // 4
    cnt = collections.defaultdict(collections.Counter); tot = collections.Counter()
    # train
    state = None
    for i, x in enumerate(data[:cut]):
        c = ctx(data, i)
        cnt[c][x] += 1; tot[c] += 1
    # held out, with a back-off to the last unit: p = (n(c,x) + 8 p1(x)) / (n(c) + 8), p1 the last unit's held counts
    c1 = collections.defaultdict(collections.Counter); t1 = collections.Counter()
    for i in range(1, cut):
        c1[data[i-1]][data[i]] += 1; t1[data[i-1]] += 1
    bits = 0.0; m = 0
    for i in range(cut, n):
        x = data[i]; c = ctx(data, i)
        p1 = (c1[data[i-1]][x] + 1) / (t1[data[i-1]] + 256)
        p = (cnt[c][x] + 8 * p1) / (tot[c] + 8)
        bits -= math.log2(p); m += 1
    return bits / m
for sl in SL:
    raw = open(f'{store}/DOCS_{sl}.bin', 'rb').read(4_000_000)
    data = list(raw)
    n = len(data)
    # boundary: a space, tab or newline (a proxy for the level's own closure), the running sums restart after it
    turn = [0] * n; name = [0] * n
    t = (0, 0, 0); h = 0
    for i in range(n):
        turn[i] = t; name[i] = h  # state before octet i
        x = data[i]
        if x in (32, 9, 10):
            t = (0, 0, 0); h = 0
        else:
            t = ((t[0] + x) % 5, (t[1] + x) % 7, (t[2] + x) % 9); h = hash((h, x)) & 0xFFFFFFFF
    A = run(data, lambda d, i: (d[i-1], d[i-2]) if i >= 2 else None)
    B = run(data, lambda d, i: (d[i-1], d[i-2], turn[i]) if i >= 2 else None)
    C = run(data, lambda d, i: (d[i-1], d[i-2], name[i]) if i >= 2 else None)
    D = run(data, lambda d, i: (d[i-1], turn[i]) if i >= 1 else None)
    print(f'{sl:10s} last two {A:.3f} | with the turn {B:.3f} ({B-A:+.3f}) | with the name {C:.3f} ({C-A:+.3f}) | last one with the turn {D:.3f}  bits an octet')
