"""Plain oscillators on the wave slice's thirteen levels (C0, C1, F5 to FF), as panel rows: a sine, a square and a sawtooth at
periods 8, 12, 23, 47 and 95, each prompt whole periods up to 190 samples, each reference the next 256. Read beside the panel, they
ask whether she holds an oscillation she reads and whether she writes it back.
Usage: oscillators.py PANEL_IN PANEL_OUT"""
import math
import sys

OCT = [0xC0, 0xC1] + list(range(0xF5, 0x100))


def level(kind, t, p):
    ph = (t % p) / p
    if kind == 'sine':
        return round(6 + 6 * math.sin(2 * math.pi * ph))
    if kind == 'square':
        return 11 if ph < 0.5 else 1
    return min(12, int(13 * ph))


rows = []
for kind in ('sine', 'square', 'saw'):
    for p in (8, 12, 23, 47, 95):
        n = max(2, 190 // p) * p
        s = bytes(OCT[level(kind, t, p)] for t in range(n + 256))
        rows.append('osc:%s:%d\thex:%s\thex:%s' % (kind, p, s[:n].hex(), s[n:].hex()))
src, out = sys.argv[1], sys.argv[2]
with open(out, 'w') as f:
    f.write(open(src).read().rstrip('\n') + '\n' + '\n'.join(rows) + '\n')
print(len(rows), 'oscillator rows')
