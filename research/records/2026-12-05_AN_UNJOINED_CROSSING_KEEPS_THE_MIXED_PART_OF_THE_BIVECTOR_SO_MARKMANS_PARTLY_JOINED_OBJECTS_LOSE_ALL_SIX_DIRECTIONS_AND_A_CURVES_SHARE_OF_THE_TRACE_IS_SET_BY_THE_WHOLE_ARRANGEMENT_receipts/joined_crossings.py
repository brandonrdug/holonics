"""Checks for the correction on joined crossings and the count search (exact arithmetic; numpy only to sweep graphs).

1. A joined crossing (the Fable thread's correction): beta passes it only if its pure parts vanish, beta ^ w1 = beta ^ w2 = 0
   with w_i spanning wedge^2 T_i. One joined crossing imposes 2 conditions, two in general position 4, three 6: nothing is left.
   The three frames are the Lean witness (three_joined_crossings_leave_no_direction).
2. The count. A graph G on generic theta translates D_v of a principally polarized abelian fourfold; each edge ab is a surface
   D_a D_b. By inclusion and exclusion (u = 1 - e^-Theta, u^m the class of m translates, u^5 = 0), grouped by vertex sets W,
   ch(O_Z) = n_S u^2 + c3 u^3 + c4 u^4 with f(G[W]) = sum over edge sets S of G[W] covering W of (-1)^(|S|+1). The only points
   where Z is not Cohen-Macaulay are the isolated crossings: 4-sets inducing a perfect matching (24 points each). Joining them
   adds one u^4 each. F = [O_X -> nu_* O_Ztilde] has s = (1, 0, -2 n_S, 6 n_S - 6 c3, -14 n_S + 36 c3 - 24 c4), on a secant iff
   12 n_S c4 = 9 c3^2 - 2 n_S^2 (n_S - 1); T = s3 / s2, N = 2 n_S; complex iff 9 (n_S - c3)^2 < 8 n_S^3.
3. Named graphs: the path (chain of three), the 4-cycle, the n-cycle joined (section 12's shape: off), K33, K44 (complete
   intersections, real), the cube and the Petersen graph (complex, by count), the Wagner graph (off).
4. Every graph on up to 7 translates (labeled, exhaustive): the count classes on a secant. With argument 8: every graph on 8
   translates, split by the number of isolated crossings (about 8 minutes).
"""
import sys
from fractions import Fraction as Fr
from itertools import combinations
import numpy as np

idx2 = list(combinations(range(4), 2))
def wedge(u, v): return [u[i] * v[j] - u[j] * v[i] for i, j in idx2]
def pair(b, g): return b[0]*g[5] - b[1]*g[4] + b[2]*g[3] + b[3]*g[2] - b[4]*g[1] + b[5]*g[0]
def rank(rows):
    rows = [list(map(Fr, r)) for r in rows]; r = 0
    for c in range(len(rows[0])):
        piv = next((i for i in range(r, len(rows)) if rows[i][c] != 0), None)
        if piv is None: continue
        rows[r], rows[piv] = rows[piv], rows[r]
        for i in range(len(rows)):
            if i != r and rows[i][c] != 0:
                f = rows[i][c] / rows[r][c]; rows[i] = [a - f * b for a, b in zip(rows[i], rows[r])]
        r += 1
    return r
def pure_functionals(fr):
    w1, w2 = wedge(fr[0], fr[1]), wedge(fr[2], fr[3])
    return [[pair([int(i == k) for i in range(6)], w) for k in range(6)] for w in (w1, w2)]
f1 = [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]
f2 = [[1, 0, 1, 0], [0, 1, 0, 1], [1, 1, 0, 0], [0, 0, 1, -1]]
f3 = [[1, -1, 0, 0], [0, 1, -1, 0], [0, 0, 1, 0], [-1, 0, 0, 1]]
print("1. joined crossings (frames are bases:", rank(f1), rank(f2), rank(f3), ")")
for k, frames in enumerate([[f1], [f1, f2], [f1, f2, f3]], 1):
    rows = sum((pure_functionals(fr) for fr in frames), [])
    print(f"   {k} joined crossing(s): conditions of rank {rank(rows)}, bivectors left {6 - rank(rows)}")

def f_table(k):
    pairs = list(combinations(range(k), 2)); tab = {}
    for cfg in range(1 << len(pairs)):
        E = [pairs[i] for i in range(len(pairs)) if cfg >> i & 1]; tot = 0
        for r in range(1, len(E) + 1):
            for S in combinations(E, r):
                if len({v for e in S for v in e}) == k: tot += (-1) ** (r + 1)
        if k == 4 and len(E) == 2 and len({v for e in E for v in e}) == 4: tot += 1      # an isolated crossing, joined
        tab[cfg] = tot
    return pairs, tab
P3, F3 = f_table(3); P4, F4 = f_table(4)
PM = {33, 18, 12}        # the three perfect matchings in the order (01, 02, 03, 12, 13, 23)
print("2. f: path on 3", F3[3], ", triangle", F3[7], "; on 4: matching (joined)", F4[33], ", path", F4[1 | 8 | 32],
      ", 4-cycle", F4[2 | 4 | 8 | 16], ", star", F4[1 | 2 | 4], ", K4", F4[63])
def secant(nS, c3, c4):
    s2, s3, s4 = -2 * nS, 6 * nS - 6 * c3, -14 * nS + 36 * c3 - 24 * c4
    T, N = Fr(s3, s2), Fr(-s2)
    return s2 * s4 - s3 * s3 - s2 ** 3 == 0, T, N, T * T - 4 * N
def graph_counts(n, E):
    Es = {tuple(sorted(e)) for e in E}
    c3 = sum(F3[sum(((W[a], W[b]) in Es) << j for j, (a, b) in enumerate(P3))] for W in combinations(range(n), 3))
    cfg4 = [sum(((W[a], W[b]) in Es) << j for j, (a, b) in enumerate(P4)) for W in combinations(range(n), 4)]
    return (len(Es), c3, sum(F4[c] for c in cfg4)), sum(c in PM for c in cfg4)
cube = [(a, b) for a in range(8) for b in range(8) if a < b and bin(a ^ b).count("1") == 1]
pet = [(i, (i + 1) % 5) for i in range(5)] + [(5 + i, 5 + (i + 2) % 5) for i in range(5)] + [(i, i + 5) for i in range(5)]
named = [("chain of three", 4, [(0, 1), (1, 2), (2, 3)]), ("4-cycle", 4, [(0, 1), (1, 2), (2, 3), (3, 0)])]
named += [(f"{m}-cycle", m, [(i, (i + 1) % m) for i in range(m)]) for m in range(5, 9)]
named += [("K33", 6, [(a, b) for a in range(3) for b in range(3, 6)]), ("K44", 8, [(a, b) for a in range(4) for b in range(4, 8)]),
          ("cube", 8, cube), ("Petersen", 10, pet),
          ("Wagner", 8, [(i, (i + 1) % 8) for i in range(8)] + [(i, i + 4) for i in range(4)])]
print("3. named graphs: (n_S, c3, c4), isolated crossings (4-sets), on a secant, T, N, T^2 - 4N")
for name, n, E in named:
    c, pm = graph_counts(n, E); on, T, N, disc = secant(*c)
    print(f"   {name:15s} {c}, crossings {pm:3d}: {on}, T = {T}, N = {N}, disc = {disc}")

def sweep(n, report_pm=False):
    pairs = list(combinations(range(n), 2)); eid = {p: i for i, p in enumerate(pairs)}
    T3 = [[eid[(W[a], W[b])] for a, b in P3] for W in combinations(range(n), 3)]
    T4 = [[eid[(W[a], W[b])] for a, b in P4] for W in combinations(range(n), 4)]
    F3a = np.array([F3[i] for i in range(8)], np.int64); F4a = np.array([F4[i] for i in range(64)], np.int64)
    PMa = np.array([int(i in PM) for i in range(64)], np.int64)
    total = 1 << len(pairs); step = min(total, 1 << 22); out = {}
    for lo in range(0, total, step):
        g = np.arange(lo, lo + step, dtype=np.int64)
        bits = [((g >> i) & 1).astype(np.int16) for i in range(len(pairs))]
        nS = np.zeros(step, np.int64); c3 = np.zeros(step, np.int64); c4 = np.zeros(step, np.int64); pm = np.zeros(step, np.int64)
        for b in bits: nS += b
        for t in T3: c3 += F3a[bits[t[0]] + 2 * bits[t[1]] + 4 * bits[t[2]]]
        for t in T4:
            idx = bits[t[0]] + 2 * bits[t[1]] + 4 * bits[t[2]] + 8 * bits[t[3]] + 16 * bits[t[4]] + 32 * bits[t[5]]
            c4 += F4a[idx]; pm += PMa[idx]
        s2 = -2 * nS; s3 = 6 * nS - 6 * c3; s4 = -14 * nS + 36 * c3 - 24 * c4
        ok = (nS > 0) & (s2 * s4 - s3 * s3 - s2 ** 3 == 0)
        for k in np.nonzero(ok)[0]:
            key = (int(nS[k]), int(c3[k]), int(c4[k])); rec = out.setdefault(key, [0, 0, None, None])
            if pm[k] == 0:
                rec[0] += 1; rec[2] = rec[2] or int(g[k])
            else:
                rec[1] += 1; rec[3] = rec[3] or int(g[k])
    return pairs, out
top = int(sys.argv[1]) if len(sys.argv) > 1 else 7
print(f"4. every labeled graph on up to {top} translates: count classes on a secant")
allc = {}
for n in range(2, top + 1):
    pairs, out = sweep(n)
    for key, rec in out.items():
        a = allc.setdefault(key, [0, 0, None, None, n]); a[0] += rec[0]; a[1] += rec[1]
        if a[2] is None and rec[2] is not None: a[2] = (n, rec[2])
        if a[3] is None and rec[3] is not None: a[3] = (n, rec[3])
for key in sorted(allc):
    on, T, N, disc = secant(*key); a = allc[key]
    ex = a[2] or a[3]; n, code = ex; pairs = list(combinations(range(n), 2))
    E = [pairs[i] for i in range(len(pairs)) if code >> i & 1]
    print(f"   {key}: T = {T}, N = {N}, disc = {disc}{' COMPLEX' if disc < 0 else ''}; labeled graphs with no crossing {a[0]},"
          f" with crossings {a[1]}; e.g. on {n}: {E}")

# --- 5. circulant graphs C_v(S), v up to 22: the complex count classes and their fewest isolated crossings ---------------------
if len(sys.argv) > 2 and sys.argv[2] == "circulants":
    classes = {}
    for v in range(5, 23):
        for r in range(1, v // 2 + 1):
            for S in combinations(range(1, v // 2 + 1), r):
                E = sorted({tuple(sorted((i, (i + s) % v))) for i in range(v) for s in S})
                c, pm = graph_counts(v, E); on, T, N, disc = secant(*c)
                if on and disc < 0:
                    rec = classes.setdefault((v, c), [0, pm, S]); rec[0] += 1; rec[1] = min(rec[1], pm)
    print("5. circulants up to 22 vertices on a complex secant:", sum(r[0] for r in classes.values()), "graphs in",
          len(classes), "count classes; fewest isolated crossings", min(r[1] for r in classes.values()))
    for (v, c), (cnt, pm, S) in sorted(classes.items()):
        on, T, N, disc = secant(*c)
        print(f"   C{v}{S}: {c}, x^2 + {-T}x + {N}, disc {disc}; {cnt} graphs, fewest crossings {pm}")
