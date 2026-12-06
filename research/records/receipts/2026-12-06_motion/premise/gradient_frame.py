"""Premise read for a relative frame: the adaptive code (KT counts) of the next unit keyed by absolute units behind it, against the
same code keyed by their differences (a gradient frame) and predicting the difference. Wave: levels 0-12. Raster: levels with the
row above (29 back)."""
import sys, math, collections
OCT = [0xC0, 0xC1, 0xF5, 0xF6, 0xF7, 0xF8, 0xF9, 0xFA, 0xFB, 0xFC, 0xFD, 0xFE, 0xFF]
LV = {o: i for i, o in enumerate(OCT)}
LV[0x0A] = 13


def code(stream, ctxf, symf, A):
    cnt = collections.defaultdict(lambda: collections.Counter())
    tot = collections.Counter()
    bits = 0.0
    n = 0
    for t in range(40, len(stream)):
        c = ctxf(stream, t)
        if c is None:
            continue
        s = symf(stream, t)
        k = cnt[c]
        p = (k[s] + 0.5) / (tot[c] + 0.5 * A)
        bits -= math.log2(p)
        k[s] += 1
        tot[c] += 1
        n += 1
    return bits / n, len(cnt), n


path, N = sys.argv[1], int(sys.argv[2])
raw = open(path, 'rb').read(N)
x = [LV.get(o, 13) for o in raw]
kind = sys.argv[3]
if kind == 'wave':
    rows = [
        ('absolute: the last two levels', lambda s, t: (s[t - 1], s[t - 2]), lambda s, t: s[t], 14),
        ('gradient: the last two slopes, predicting the slope', lambda s, t: (s[t - 1] - s[t - 2], s[t - 2] - s[t - 3]), lambda s, t: s[t] - s[t - 1], 27),
        ('absolute: the last three levels', lambda s, t: (s[t - 1], s[t - 2], s[t - 3]), lambda s, t: s[t], 14),
        ('gradient: slope and curvature', lambda s, t: (s[t - 1] - s[t - 2], s[t - 1] - 2 * s[t - 2] + s[t - 3]), lambda s, t: s[t] - s[t - 1], 27),
        ('gradient beside the level: last level and last slope', lambda s, t: (s[t - 1], s[t - 1] - s[t - 2]), lambda s, t: s[t] - s[t - 1], 27),
        ('absolute: the last four levels', lambda s, t: (s[t - 1], s[t - 2], s[t - 3], s[t - 4]), lambda s, t: s[t], 14),
        ('gradient: the last three slopes', lambda s, t: (s[t - 1] - s[t - 2], s[t - 2] - s[t - 3], s[t - 3] - s[t - 4]), lambda s, t: s[t] - s[t - 1], 27),
    ]
else:
    ok = lambda s, t: all(s[t - k] != 13 for k in (0, 1, 29, 30))  # noqa: E731
    rows = [
        ('absolute: left and above', lambda s, t: (s[t - 1], s[t - 29]) if ok(s, t) else None, lambda s, t: s[t], 14),
        ('gradient: left less upper-left, above less upper-left; predicting x less left less above plus upper-left',
         lambda s, t: (s[t - 1] - s[t - 30], s[t - 29] - s[t - 30]) if ok(s, t) else None,
         lambda s, t: s[t] - s[t - 1] - s[t - 29] + s[t - 30], 53),
        ('absolute: left, above, upper-left', lambda s, t: (s[t - 1], s[t - 29], s[t - 30]) if ok(s, t) else None, lambda s, t: s[t], 14),
    ]
for name, cf, sf, A in rows:
    b, nc, n = code(x, cf, sf, A)
    print('%-110s %.4f bits a unit, %d keys, %d units' % (name, b, nc, n))
