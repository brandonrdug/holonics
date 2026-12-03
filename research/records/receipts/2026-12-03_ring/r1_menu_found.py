#!/usr/bin/env python3
"""R1b's founding structure from the Bombe's menu (r1_menu.py's solve), in r1_bombe's result format for r1_found.py build.

usage: r1_menu_found.py OUT.npy WORKED_RING_PARTS BINARY_RING_PARTS

On each ring: the sum records of the worked rows, each of the ring's moves, strides and operand addresses tried, solved over Z/q; the
solution that closes the most fitted records with the most distinct pivots is taken (pivots up to a unit). The binary stride is the
unit under which those pivots close the most of the binary rows' fitted sum records. Nothing else is chosen.
"""
import math
import sys

import numpy as np

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from r1_fit import load, RINGS  # noqa: E402
from r1_bombe import records, DIGITS  # noqa: E402
from r1_menu import coef, nullspace  # noqa: E402

PLUS = 15
MOVES = {"x+y": (-1, -1), "x-y": (-1, 1), "y-x": (1, -1)}


def fold(seq, pv, b, q):
    x = 0
    for c in seq:
        x = (b * x + pv.get(c, 0)) % q
    return x


def main():
    out, wpath, bpath = sys.argv[1:4]
    wrec = records(load([wpath]))
    brec = records(load([bpath]))
    def halves(recs):
        rows = sorted({r[0] for r in recs})
        h = {r: i % 2 for i, r in enumerate(rows)}
        return h
    hw, hb = halves(wrec), halves(brec)
    rng = np.random.default_rng(5)
    result = {}
    for q in RINGS:
        best = None
        for mname, (sa, sb) in MOVES.items():
            for b in range(1, q):
                if math.gcd(b, q) != 1:
                    continue
                for ia in range(4):
                    for ib in range(4):
                        if ia == ib:
                            continue
                        eq = []
                        for lab, ans, st in wrec:
                            if st[2][-1] != PLUS or hw[lab] != 0:
                                continue
                            row = np.zeros(10, dtype=np.int64)
                            coef(ans, b, q, 1, row)
                            coef(st[ia], b, q, sa, row)
                            coef(st[ib], b, q, sb, row)
                            eq.append(row)
                        A = np.array(eq)
                        for _ in range(100):
                            for v in nullspace(A[rng.choice(len(A), 12, replace=False)], q):
                                if not v.any():
                                    continue
                                key = (float(((A @ v) % q == 0).mean()), len(set(v.tolist())))
                                if best is None or key > best[0]:
                                    best = (key, v.copy(), b, (ia, ib), mname)
        (fit, spread), v, b, (ia, ib), mname = best
        pv = {20 + d: int(v[d]) for d in range(10)}
        bs = None
        for b2 in range(1, q):
            if math.gcd(b2, q) != 1:
                continue
            sel = [(ans, st) for lab, ans, st in brec if st[2][-1] == PLUS and hb[lab] == 0]
            c = np.mean([fold(ans, pv, b2, q) == (fold(st[ia], pv, b2, q) + fold(st[ib], pv, b2, q)) % q for ans, st in sel])
            if bs is None or c > bs[0]:
                bs = (c, b2, len(sel))
        result[q] = (pv, [b, bs[1]], (ia, ib, 2))
        print(f"ring {q}: move {mname}, worked stride {b} (sum records closed {fit:.3f}, {spread} distinct pivots), pivots {v.tolist()}, "
              f"binary stride {bs[1]} (binary sum records closed {bs[0]:.3f} of {bs[2]}), addresses S{ia + 1} S{ib + 1} op S3", flush=True)
    opcl = sorted({r[2][2][-1] for r in wrec + brec})
    np.save(out, np.array([result, ["worked", "binary"], opcl], dtype=object), allow_pickle=True)


if __name__ == "__main__":
    main()
