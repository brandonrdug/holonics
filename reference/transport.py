#!/usr/bin/env python3
"""Independent pure-integer reference for src/transport (docs/UNIFIED_TRANSPORT.md).

Derives every line `build/transport` prints from Python integers alone
(zero floats, zero true division `/`, only integer floor division `//`).
"""

Q = 65535


def isqrt(n):
    if n == 0:
        return 0
    x = 1 << ((n.bit_length() + 1) // 2)
    while x * x > n:
        x = (x + n // x) // 2
    return x


def release(x, d):
    return x // d if x >= 0 else -((-x) // d)


def project(v):
    high = max((abs(a) for a in v), default=0).bit_length()
    room = (64 - len(v).bit_length()) // 2
    shift = max(0, high - room)
    w = [release(a, 1 << shift) for a in v]
    energy = sum(a * a for a in w)
    scale = isqrt(energy - 1) + 1 if energy else 1
    return [release(a * Q, scale) for a in w]


def trail_area(steps):
    d = len(steps[0])
    out = []
    for j in range(d):
        for i in range(j):
            acc = 0
            for t in range(len(steps)):
                for s in range(t):
                    acc += steps[s][i] * steps[t][j] - steps[s][j] * steps[t][i]
            out.append(acc)
    return out


def chart_views(grid):
    t, d = len(grid), len(grid[0])
    n = t * d
    rows = [sum(r) for r in grid]
    cols = [sum(grid[i][j] for i in range(t)) for j in range(d)]
    total = sum(rows)
    raw = [grid[i][j] for i in range(t) for j in range(d)]
    centered = [n * grid[i][j] + total - t * rows[i] - d * cols[j] for i in range(t) for j in range(d)]
    energy = sum(a * a for a in centered)
    clock = isqrt(energy // n)
    v = [centered[i * d:(i + 1) * d] + [clock] for i in range(t)]
    levels = []
    parts = 1
    while parts * 4 <= t:
        seg = []
        for j in range(parts):
            seg.extend(trail_area(v[j * t // parts:(j + 1) * t // parts]))
        levels.append(project(seg))
        parts *= 2
    return [project(raw), project(centered), *levels]


def dot(a, b):
    return release(sum(u * v for u, v in zip(a, b)), Q)


def pa2_return(s0, s1, world, self_dot):
    rival = 1 - world
    debt = max(0, Q + (s1 if world == 0 else s0) - (s0 if world == 0 else s1))
    if debt == 0:
        return 0
    half = (debt + 1) // 2
    denom = self_dot + Q
    return (half * Q + denom - 1) // denom if denom else 0


def main():
    steps = [
        [5, 0, 1],
        [0, 5, 2],
        [-3, 2, 1],
        [4, -1, 3],
    ]
    s_l = [sum(r[i] for r in steps[:2]) for i in range(3)]
    s_r = [sum(r[i] for r in steps[2:]) for i in range(3)]
    a_l = trail_area(steps[:2])
    a_r = trail_area(steps[2:])
    a_join = []
    k = 0
    for j in range(3):
        for i in range(j):
            a_join.append(a_l[k] + a_r[k] + s_l[i] * s_r[j] - s_l[j] * s_r[i])
            k += 1
    assert a_join == trail_area(steps)

    abba = [[5, 0] if (i < 4 or i >= 12) else [0, 5] for i in range(16)]
    baab = [[0, 5] if (i < 4 or i >= 12) else [5, 0] for i in range(16)]
    va, vb = chart_views(abba), chart_views(baab)
    assert va[2] == vb[2]
    assert va[3] != vb[3]
    print("transport ref: trail_area=" + ",".join(map(str, a_join)),
          "abba_whole_dot=" + str(dot(va[2], vb[2])),
          "abba_half_dot=" + str(dot(va[3], vb[3])),
          "pa2_mass=" + str(pa2_return(0, 0, 0, dot(va[3], va[3]))))


if __name__ == "__main__":
    main()
