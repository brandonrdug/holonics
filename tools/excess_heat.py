#!/usr/bin/env python3
"""The excess heat of consecutive laps, by family of exponents (a ruler; the formal thread's record of December 6, §3b).

`python3 tools/excess_heat.py DIR LAP [LAP ...]` reads `DIR/lapL.bin` and `DIR/lap(L-1).bin`, written by `hnn live ... fuse=1
heat=L,...` (each the section's stores as put and as each of the card's blocks left them, in the frame leaked to the section's end).
For every exponent `j` a block's adds are its mass `a_b = G_b - G_0` and charge `c_b = P_b - P_0`; the lap's barycentre is
`b = sum c / sum a` with mass `A = sum a`. The unit of noise is the heat among the blocks (groups of streams) inside the lap,
`H_w = sum_b a_b (c_b/a_b - b)^2 / (B' - 1)`, `B'` the blocks that read it; two consecutive laps meet with reduced mass
`mu = A_k A_(k-1) / (A_k + A_(k-1))` and heat `H_b = mu (b_k - b_(k-1))^2`. The excess `r = H_b / H_w - 1` is pooled over a family
(`sum H_b / sum H_w - 1`): a contact's exponents on one ring (its buckets), and the face's exponents on one ring (its reaches). The
memory the leak law names is `L = n / sqrt(3 r)` ticks for a walking target and `n / (2 r^(1/3))` for a trending one, `n` the ticks
a lap. A ruler may measure with anything: this one reads in floats."""
import math, struct, sys

DIGITS, BUCKETS, REACH = 3, 8, 19


def load(path):
    raw = open(path, 'rb').read()
    nb, nwf, maxc = struct.unpack_from('<3Q', raw, 0)
    off = 24
    uid = struct.unpack_from(f'<{maxc}Q', raw, off); off += 8 * maxc
    h0 = struct.unpack_from(f'<{nwf}Q', raw, off); off += 8 * nwf
    p0 = struct.unpack_from(f'<{nwf}q', raw, off); off += 8 * nwf
    oh = struct.unpack_from(f'<{nb * nwf}Q', raw, off); off += 8 * nb * nwf
    op = struct.unpack_from(f'<{nb * nwf}q', raw, off)
    return nb, nwf, maxc, uid, h0, p0, oh, op


def lap(path):
    nb, nwf, maxc, uid, h0, p0, oh, op = load(path)
    out = {}
    for j in range(nwf):
        a = [oh[b * nwf + j] - h0[j] for b in range(nb)]
        c = [op[b * nwf + j] - p0[j] for b in range(nb)]
        A, C = sum(a), sum(c)
        if A <= 0:
            continue
        bar = C / A
        read = [(x, y) for x, y in zip(a, c) if x > 0]
        hw = sum(x * (y / x - bar) ** 2 for x, y in read) / (len(read) - 1) if len(read) > 1 else None
        if j < maxc * DIGITS * BUCKETS:
            i, k = divmod(j // BUCKETS, DIGITS)
            fam = ('contact', uid[i], k) if uid[i] else None
        else:
            fam = ('face', (j - maxc * DIGITS * BUCKETS) // REACH)
        if fam is not None:
            out[(fam, j % BUCKETS if fam[0] == 'contact' else (j - maxc * DIGITS * BUCKETS) % REACH)] = (A, bar, hw)
    return out


def heats(now, before):
    """Each family's heat between the laps, its unit of noise inside the lap, and its exponents."""
    fams = {}
    for key, (A, bar, hw) in now.items():
        if key not in before or hw is None or hw <= 0:
            continue
        A0, bar0, _ = before[key]
        mu = A * A0 / (A + A0)
        f = fams.setdefault(key[0], [0.0, 0.0, 0])
        f[0] += mu * (bar - bar0) ** 2
        f[1] += hw
        f[2] += 1
    return fams


def pooled(fams, kind):
    """The heats of every family of one kind (`contact` or `face`) summed: (between, within, exponents)."""
    out = [0.0, 0.0, 0]
    for fam, (hb, hw, cnt) in fams.items():
        if fam[0] == kind:
            out[0] += hb; out[1] += hw; out[2] += cnt
    return out


def main(argv):
    if len(argv) < 3:
        sys.exit(__doc__)
    d, n = argv[1], 512
    for L in map(int, argv[2:]):
        fams = heats(lap(f'{d}/lap{L}.bin'), lap(f'{d}/lap{L - 1}.bin'))
        def line(name, hb, hw, cnt):
            r = hb / hw - 1
            walk = n / math.sqrt(3 * r) if r > 0 else float('inf')
            trend = n / (2 * r ** (1 / 3)) if r > 0 else float('inf')
            print(f'HEAT lap={L} {name} exponents={cnt} r={r:.4f} memory_walk={walk:.0f} memory_trend={trend:.0f} '
                  f'leak_bits_walk={math.log2(walk) if walk != float("inf") else float("inf"):.1f}')
        tot = {}
        for fam, (hb, hw, cnt) in sorted(fams.items(), key=lambda x: str(x[0])):
            kind = fam[0] + ('' if fam[0] == 'contact' else f'.ring{fam[1]}')
            t = tot.setdefault(kind, [0.0, 0.0, 0])
            t[0] += hb; t[1] += hw; t[2] += cnt
            if fam[0] == 'face':
                line(f'face ring {fam[1]}', hb, hw, cnt)
        if 'contact' in tot:
            line('contacts pooled', *tot['contact'])
        # the formal record's §3d: the excess at lags one and eight, V_l = J + s (l - 1/3); the drift s, the common lap noise J,
        # and the memory the drift alone names, L^2 - L = (1 + J) n^2 / (2 s)
        import os
        if os.path.exists(f'{d}/lap{L - 8}.bin'):
            far = heats(lap(f'{d}/lap{L}.bin'), lap(f'{d}/lap{L - 8}.bin'))
            for kind in ('contact', 'face'):
                v1 = pooled(fams, kind)
                v8 = pooled(far, kind)
                if v1[1] > 0 and v8[1] > 0:
                    V1, V8 = v1[0] / v1[1] - 1, v8[0] / v8[1] - 1
                    sl = (V8 - V1) / 7
                    J = V1 - 2 * sl / 3
                    mem = (0.5 + math.sqrt(0.25 + (1 + J) * n * n / (2 * sl))) if sl > 0 else float('inf')
                    print(f'HEAT lap={L} {kind} lags V1={V1:.4f} V8={V8:.4f} drift={sl:.4f} common={J:.4f} memory_drift={mem:.0f} '
                          f'leak_bits={math.log2(mem) if mem != float("inf") else float("inf"):.1f}')
        rs = sorted(hb / hw - 1 for fam, (hb, hw, cnt) in fams.items() if fam[0] == 'contact')
        if rs:
            q = lambda f: rs[min(len(rs) - 1, int(f * len(rs)))]
            print(f'HEAT lap={L} contact families={len(rs)} r p10={q(.1):.4f} median={q(.5):.4f} p90={q(.9):.4f}')


if __name__ == '__main__':
    main(sys.argv)
