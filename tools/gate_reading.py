#!/usr/bin/env -S python3 -I
"""gate_reading.py STATE_A STATE_B BUDGET_LINES: a ruler for the deposit's shrinkage gate (the run-time thread's law of November 29 22:36
UTC; Baranchik's positive part of the James-Stein shrinkage). STATE_B is STATE_A trained one section, so the next section's covector is
recovered from the first moments, g = m_a + 2^3 (m_b - m_a) (m opened at g where it stood at zero). From STATE_A's moments m, v, each
entry's step plain is m/(floor(sqrt v)+1); gated by its own K = (15 m^2 - v)+/(14 m^2) or by its row's (15 sum m^2 - sum v)+/(14 sum m^2)
over the row of its map's fan-in (BUDGET_LINES: read-budget's READ_BUDGET lines naming each material map's start, entries and columns).
Prints, by map and overall, the share of entries (v > 0) with 15 m^2 > v (pure noise at the moments' windows 2^-3 and 2^-8 gives 31.7%),
and the held gain over root travel, sum g step / sqrt(sum step^2), plain and gated, with the gated ones over the plain. Floats at the
exterior; the states are the learner's own text."""
import math
import sys

import numpy as np


def moments(path):
    first = second = None
    with open(path) as f:
        lines = f.read().split('\n')
    sizes = [(i, len(l.split(' '))) for i, l in enumerate(lines) if l and l[0] in '-0123456789']
    n = max(s for _, s in sizes)
    rows = [i for i, s in sizes if s == n]
    first = np.array(lines[rows[0]].split(' '), dtype=np.float64)
    second = np.array(lines[rows[1]].split(' '), dtype=np.float64)
    return first, second


def main():
    ma, va = moments(sys.argv[1])
    mb, _ = moments(sys.argv[2])
    g = np.where((ma == 0) & (va == 0), mb, ma + 8.0 * (mb - ma))
    maps = []
    for line in open(sys.argv[3]):
        if not line.startswith('READ_BUDGET '):
            continue
        d = dict(kv.split('=') for kv in line.split()[1:])
        maps.append((int(d['start']), int(d['entries']), int(d['cols'])))
    plain = ma / (np.floor(np.sqrt(np.maximum(va, 0))) + 1)
    m2 = ma * ma
    k_entry = np.where(m2 > 0, np.maximum(15 * m2 - va, 0) / (14 * np.where(m2 > 0, m2, 1)), 0)
    k_row = k_entry.copy()
    for start, len_, cols in maps:
        if cols <= 1:
            continue
        s = slice(start, start + len_)
        rm2 = m2[s].reshape(-1, cols).sum(axis=1)
        rv = va[s].reshape(-1, cols).sum(axis=1)
        kr = np.where(rm2 > 0, np.maximum(15 * rm2 - rv, 0) / (14 * np.where(rm2 > 0, rm2, 1)), 0)
        k_row[s] = np.repeat(kr, cols)

    def held(step, sl):
        t = float((step[sl] ** 2).sum())
        return float((g[sl] * step[sl]).sum()) / math.sqrt(t) if t > 0 else 0.0

    def line(name, sl):
        live = va[sl] > 0
        share = float(((15 * m2[sl] > va[sl]) & live).sum()) / max(int(live.sum()), 1)
        hp, he, hr = held(plain, sl), held(plain * k_entry, sl), held(plain * k_row, sl)
        r = lambda x: x / hp if hp else float('nan')
        print(f'GATE {name} entries={sl.stop - sl.start} above_noise={share:.3f} held_plain={hp:.4g} entry_over_plain={r(he):.3f} row_over_plain={r(hr):.3f}')

    for start, len_, cols in sorted(maps, key=lambda x: -x[1])[:14]:
        line(f'map@{start}(cols={cols})', slice(start, start + len_))
    line('all', slice(0, len(ma)))


if __name__ == '__main__':
    main()
