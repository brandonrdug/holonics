#!/usr/bin/env -S python3 -I
"""Controls for tools/excess_heat.py (gate 1): on planted laps whose blocks read one target with noise, the excess heat between
laps is near zero; with the target moved between the laps by a known step, the heat between them names that step's size."""
import os
import random
import struct
import sys
import tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import excess_heat as e

MAXC, NB = 16, 40
NWF = MAXC * e.DIGITS * e.BUCKETS + e.DIGITS * e.REACH


def write(path, theta, rng, sigma=0.02, mass=10 ** 9):
    """A lap: each exponent's start (mass 10^12 at place 0) and each block's adds, its barycentre the target plus noise whose
    variance falls as one over the block's mass (in units of 10^9)."""
    h0 = [10 ** 12] * NWF
    p0 = [0] * NWF
    oh, op = [], []
    for b in range(NB):
        for j in range(NWF):
            y = theta[j] + rng.gauss(0, sigma)
            oh.append(h0[j] + mass)
            op.append(p0[j] + int(mass * y))
    raw = struct.pack('<3Q', NB, NWF, MAXC) + struct.pack(f'<{MAXC}Q', *range(1, MAXC + 1))
    raw += struct.pack(f'<{NWF}Q', *h0) + struct.pack(f'<{NWF}q', *p0)
    raw += struct.pack(f'<{NB * NWF}Q', *oh) + struct.pack(f'<{NB * NWF}q', *op)
    open(path, 'wb').write(raw)


def main():
    rng = random.Random(3)
    d = tempfile.mkdtemp()
    base = [rng.uniform(-1, 1) for _ in range(NWF)]
    write(f'{d}/a.bin', base, rng)
    write(f'{d}/b.bin', base, rng)
    hb, hw, _ = e.pooled(e.heats(e.lap(f'{d}/b.bin'), e.lap(f'{d}/a.bin')), 'contact')
    r = hb / hw - 1
    assert abs(r) < 0.25, f"one target read twice gives an excess heat of {r:.3f}"
    # the target moved by a step whose square is twenty times the noise of a lap's barycentre (one block's over the reduced mass
    # NB/2 blocks): the heat between the laps is twenty-one units of noise, r near 20
    step = 0.02 * (20 / (NB / 2)) ** 0.5
    write(f'{d}/c.bin', [t + step * rng.choice((-1, 1)) for t in base], rng)
    hb, hw, _ = e.pooled(e.heats(e.lap(f'{d}/c.bin'), e.lap(f'{d}/b.bin')), 'contact')
    r = hb / hw - 1
    assert 17 < r < 23, f"a planted move names an excess heat of {r:.2f}, not near 20"
    print('excess_heat controls: 2 passed')


if __name__ == '__main__':
    main()
