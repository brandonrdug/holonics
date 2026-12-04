#!/usr/bin/env python3
"""The Bombe's menu as a linear system (a ruler): under the ring's turn, a record whose operator is '+' closes iff
fold(answer) - fold(first) - fold(second) = 0 on Z/q, and every fold is linear in the digits' pivots. For each stride in the menu the
records' equations are solved over Z/q by sampling small subsets (the null space of each; on ring 9 an entry is a pivot only when it
is a unit), and each solution is scored by the share of the fitted records it closes, with the most distinct pivots first. Env OP is
the operator figure's class (15 '+', 17 '-'), QS the rings; each of the ring's three linear moves and each pair of operand addresses
is tried, and the product records (class 14) are read with the pivots found, under the ring's scaling. No digit's value enters; what comes out is the pivots up to a unit.
"""
import math
import sys

import numpy as np

sys.path.insert(0, __file__.rsplit("/", 1)[0])
from r1_fit import load  # noqa: E402
from r1_bombe import records, DIGITS  # noqa: E402

PLUS = 15


def coef(seq, b, q, sign, row):
    L = len(seq)
    for k, c in enumerate(seq):
        if c in DIGITS:
            row[c - 20] = (row[c - 20] + sign * pow(b, L - 1 - k, q)) % q


def nullspace(M, q):
    M = M.copy() % q
    rows, cols = M.shape
    piv_cols, r = [], 0
    for c in range(cols):
        p = next((i for i in range(r, rows) if math.gcd(int(M[i, c]) % q, q) == 1), None)
        if p is None:
            continue
        M[[r, p]] = M[[p, r]]
        M[r] = (M[r] * pow(int(M[r, c]), -1, q)) % q
        for i in range(rows):
            if i != r and M[i, c]:
                M[i] = (M[i] - M[i, c] * M[r]) % q
        piv_cols.append(c)
        r += 1
        if r == rows:
            break
    free = [c for c in range(cols) if c not in piv_cols]
    basis = []
    for f in free:
        v = np.zeros(cols, dtype=np.int64)
        v[f] = 1
        for i, c in enumerate(piv_cols):
            v[c] = (-M[i, f]) % q
        basis.append(v)
    return basis


def main():
    recs = records(load(sys.argv[1].split(",")))
    rows = sorted({r[0] for r in recs})
    half = {r: i % 2 for i, r in enumerate(rows)}
    rng = np.random.default_rng(5)
    import os
    op = int(os.environ.get("OP", "15"))
    moves = {"x+y": (-1, -1), "x-y": (-1, 1), "y-x": (1, -1)}
    for q in [int(v) for v in os.environ.get('QS', '7,9,11,13').split(',')]:
      for mname, (sa, sb) in moves.items():
        best = None
        for b in range(1, q):
            for (ia, ib) in [(i, j) for i in range(4) for j in range(4) if i != j]:
                eq = {0: [], 1: []}
                for lab, ans, st in recs:
                    if st[2][-1] != op:
                        continue
                    row = np.zeros(10, dtype=np.int64)
                    coef(ans, b, q, 1, row)
                    coef(st[ia], b, q, sa, row)
                    coef(st[ib], b, q, sb, row)
                    eq[half[lab]].append(row)
                A = np.array(eq[0])
                H = np.array(eq[1])
                if len(A) < 12:
                    continue
                for _ in range(300):
                    sub = A[rng.choice(len(A), 12, replace=False)]
                    for v in nullspace(sub, q):
                        if not v.any():
                            continue
                        fit = float(((A @ v) % q == 0).mean())
                        held = float(((H @ v) % q == 0).mean())
                        spread = len(set((v % q).tolist()))
                        if best is None or (fit, spread) > (best[0], best[3]):
                            best = (fit, held, b, spread, v.copy(), (ia, ib), len(A), len(H))
        if best is None:
            continue
        fit, held, b, spread, v, ad, na, nh = best
        u = int(v[1]) if math.gcd(int(v[1]), q) == 1 else None
        lin = [int((v[d] * pow(u, -1, q)) % q) for d in range(10)] if u else None
        # the product records read with the pivots located here, under the ring's scaling: a held check across operators
        pv = {20 + d: int(v[d]) for d in range(10)}
        def fold(seq):
            x = 0
            for c in seq:
                x = (b * x + pv.get(c, 0)) % q
            return x
        prod = [(fold(ans), fold(st[3]), fold(st[1])) for lab, ans, st in recs if st[2][-1] == 14]
        pc = sum(1 for r, x, y in prod if (u * r) % q == (x * y) % q) / max(1, len(prod)) if u else 0.0
        print(f"ring {q} op {op} move {mname}: '+' records {na} fitted / {nh} held; best stride {b} (10 mod q = {10 % q}); pivots {v.tolist()} "
              f"(over the unit at 1: {lin}); closes {fit:.3f} fitted, {held:.3f} held; addresses {ad}; products ({len(prod)}) closing under the scaling, u*r = x*y: {pc:.3f}", flush=True)


if __name__ == "__main__":
    main()
