#!/usr/bin/env python3
"""The number layer's reference arithmetic: the lines `build/numbers` must print, derived from Python's integers (docs/NETWORK.md).

This is not the library. It states each operation the slow, obvious way, on whole numbers with no sign in a result: a difference is
a size and the way it was crossed, a release keeps its remainder, a closing returns its winding, a ring step keeps its turns. The C in
src/number and src/planes prints these lines, line for line.

  python3 reference/numbers.py        the lines (reference/NUMBERS.txt is this output)

The values read are a fixed list chosen at the edges of the carriers: no value here is drawn.
"""

VALUES = [0, 1, 2, 3, 5, 7, 10, 255, 256, 2**31, 2**32 - 1, 2**32, 2**63, 2**64 - 1, 2**64, 2**64 + 1, 2**96 + 12345,
          2**127 - 1, 2**128 - 1, 2**128, 3**40, 10**30, 10**38 + 7, 2**192 - 1, 6**70]


def width(x):
    """The places a count uses: its need. Nought uses none."""
    return x.bit_length()


def planes(w):
    """A width held as its own binary expansion, largest part first."""
    return [1 << k for k in range(w.bit_length() - 1, -1, -1) if w >> k & 1]


def lines():
    out = []
    v = VALUES
    out.append(f"values n={len(v)} total={sum(v)} places={sum(width(x) for x in v)} widest={max(width(x) for x in v)}")
    for w in (11, 64, 182):
        out.append(f"width {w} planes={','.join(map(str, planes(w)))}")

    pairs = [(a, b) for a in v for b in v]
    carried = sum(1 for a, b in pairs if width(a + b) == max(width(a), width(b)) + 1)
    out.append(f"add pairs={len(pairs)} total={sum(a + b for a, b in pairs)} carried_out={carried} "
               f"beyond_need={sum(1 for a, b in pairs if width(a + b) > max(width(a), width(b)) + 1)}")
    at_need = sum(1 for a, b in pairs if a and b and width(a * b) == width(a) + width(b))
    out.append(f"multiply pairs={len(pairs)} total={sum(a * b for a, b in pairs)} at_need={at_need} "
               f"beyond_need={sum(1 for a, b in pairs if width(a * b) > width(a) + width(b))}")
    out.append(f"difference pairs={len(pairs)} total={sum(abs(a - b) for a, b in pairs)} "
               f"above={sum(1 for a, b in pairs if a > b)} same={sum(1 for a, b in pairs if a == b)} "
               f"below={sum(1 for a, b in pairs if a < b)}")
    met = [(max(a - b, 0), max(b - a, 0), 2 * min(a, b)) for a, b in pairs]
    out.append(f"pair meet pairs={len(pairs)} fore={sum(m[0] for m in met)} back={sum(m[1] for m in met)} "
               f"heat={sum(m[2] for m in met)} kept={sum(1 for (a, b), m in zip(pairs, met) if sum(m) == a + b)}")

    q = r = 0
    for x in v:
        for k in range(0, 131):
            q += x >> k
            r += x & ((1 << k) - 1)
    out.append(f"release values={len(v)} places=0..130 total_quotient={q} total_remainder={r}")

    for name, modulus in (("path", lambda n: 1 << n), ("ring", lambda n: (1 << n) - 1), ("twist", lambda n: (1 << n) + 1)):
        tw = tr = 0
        for n in range(2, 72):
            m = modulus(n)
            for x in v:
                w, res = divmod(x, m)
                tw += w
                tr += res
        out.append(f"close {name} n=2..71 values={len(v)} total_winding={tw} total_residue={tr}")

    for rings in ((5, 6, 7, 11), (4, 6), (2, 3, 5, 7, 11, 13)):
        moduli = [(1 << n) - 1 for n in rings]
        coprime = all(gcd(a, b) == 1 for i, a in enumerate(moduli) for b in moduli[i + 1:])
        if not coprime:
            out.append(f"residues rings={','.join(map(str, rings))} refused=shared_factor")
            continue
        product = 1
        for m in moduli:
            product *= m
        out.append(f"residues rings={','.join(map(str, rings))} modulus={product} values={len(v)} "
                   f"total={sum(x % product for x in v)}")

    for d, stride, steps in ((7, 3, 1000), (13, 5, 10**6), (2**61 - 1, 2**62, 1000)):
        moved = stride * steps
        out.append(f"ring d={d} stride={stride} steps={steps} at={moved % d} turns={moved // d}")

    # Sixty-four lanes, held as planes: lane j holds VALUES[j % 25], and adds VALUES[(7j + 3) % 25].
    a = [v[j % len(v)] for j in range(64)]
    b = [v[(7 * j + 3) % len(v)] for j in range(64)]
    s = [x + y for x, y in zip(a, b)]
    out.append(f"planes lanes=64 width={max(width(x) for x in a)} sum_width={max(width(x) for x in s)} total={sum(s)}")
    up = [j for j in range(64) if j % 3 == 0]
    down = [j for j in range(64) if j % 5 == 0]
    c = list(a)
    for j in up:
        c[j] += 1
    out.append(f"planes increment lanes={len(up)} total={sum(c)}")
    refused = [j for j in down if c[j] == 0]
    for j in down:
        if c[j]:
            c[j] -= 1
    emptied = [j for j in down if j not in refused and c[j] == 0]
    out.append(f"planes decrement lanes={len(down)} refused={len(refused)} emptied={len(emptied)} total={sum(c)}")
    out.append(f"planes order same={sum(1 for x, y in zip(a, b) if x == y)} below={sum(1 for x, y in zip(a, b) if x < y)} "
               f"above={sum(1 for x, y in zip(a, b) if x > y)}")
    out.append(f"sum terms={len(v)} forward={sum(v)} backward={sum(reversed(v))} halves={tree(v)}")
    return out


def tree(xs):
    """The sum bracketed as halves, the way a reduction over lanes brackets it."""
    if len(xs) == 1:
        return xs[0]
    h = len(xs) // 2
    return tree(xs[:h]) + tree(xs[h:])


def gcd(a, b):
    while b:
        a, b = b, a % b
    return a


if __name__ == "__main__":
    print("\n".join(lines()))
