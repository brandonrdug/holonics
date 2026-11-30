# A ruler's state from a saved one, no deposit: rows of the class-indexed tables set by a planted rule.
#   plant_rows.py rot-moments IN OUT   the capitals' rows in the two moment tables rotated by one letter (A holds B's, ..., Z holds A's)
#                                      and the digits' by one digit; the three D-wide tables untouched
#   plant_rows.py twin-all IN OUT      each lowercase letter's rows in all five tables set to its capital's plus the case's mean difference
# The state's text: line 3 is the base material, the tables first (enc, before, after: 258 rows of 224), the moment tables after the
# readout's bias (258 rows of 32 each). A symbol's class is its byte less 28 (the line's codec).
import sys, hashlib
mode, src, dst = sys.argv[1:4]
A, D, TM2 = 257, 224, 32
RB = 3 * (A + 1) * D + 3 * 64 * D + 2 * 64 + 2 * D + 3 * 1088 * D + 2 * 1088 + D * D   # the readout's bias: 1,000,448 at this declaration
assert RB == 1000448, RB
MB, MA = RB + A, RB + A + (A + 1) * TM2
cls = lambda ch: ord(ch) - 28
caps, lows, digs = [cls(c) for c in 'ABCDEFGHIJKLMNOPQRSTUVWXYZ'], [cls(c) for c in 'abcdefghijklmnopqrstuvwxyz'], [cls(c) for c in '0123456789']
lines = open(src, 'rb').read().split(b'\n')
tokens = lines[2].split(b' ')
row = lambda base, w, c: [int(t) for t in tokens[base + c * w: base + (c + 1) * w]]
def put(base, w, c, new): tokens[base + c * w: base + (c + 1) * w] = [str(v).encode() for v in new]
moved = 0
if mode == 'rot-moments':
    for base in (MB, MA):
        for group in (caps, digs):
            old = [row(base, TM2, c) for c in group]
            for k, c in enumerate(group):
                new = old[(k + 1) % len(group)]
                moved += sum(x != y for x, y in zip(old[k], new)); put(base, TM2, c, new)
elif mode == 'twin-all':
    for base, w in ((0, D), ((A + 1) * D, D), (2 * (A + 1) * D, D), (MB, TM2), (MA, TM2)):
        cr, lr = [row(base, w, c) for c in caps], [row(base, w, c) for c in lows]
        case = [round((sum(l[i] for l in lr) - sum(c[i] for c in cr)) / 26) for i in range(w)]
        for k, c in enumerate(lows):
            new = [cr[k][i] + case[i] for i in range(w)]
            moved += sum(x != y for x, y in zip(lr[k], new)); put(base, w, c, new)
else:
    raise SystemExit('rot-moments or twin-all')
lines[2] = b' '.join(tokens)
out = b'\n'.join(lines)
open(dst, 'wb').write(out)
print(f'PLANTED mode={mode} entries_moved={moved} bytes={len(out)} sha256={hashlib.sha256(out).hexdigest()}')
