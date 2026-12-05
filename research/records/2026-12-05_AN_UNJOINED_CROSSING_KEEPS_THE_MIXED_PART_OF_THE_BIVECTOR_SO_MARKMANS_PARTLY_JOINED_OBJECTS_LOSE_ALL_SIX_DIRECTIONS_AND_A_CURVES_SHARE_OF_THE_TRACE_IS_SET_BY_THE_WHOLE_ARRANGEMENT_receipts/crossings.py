"""Checks for the record on un-normalized crossings (exact arithmetic).

1. Local Ext at a transversal crossing p of two smooth surfaces Z1 = (x3, x4), Z2 = (x1, x2) in a fourfold: the Koszul
   cohomology of x1..x4 on O_Z1 = k[x1, x2] is k, k^2, k in degrees 2, 3, 4, and the degree-2 class maps to e1^e2 in
   Ext^2(k, k) = wedge^2 k^4. So the sheets take wedge^2 T1 + wedge^2 T2 (2 of 6 dimensions); the mixed part T1 (x) T2 stays.
2. Two crossings in general position: the subspaces wedge^2 T1 + wedge^2 T2 of wedge^2 V meet in 0, so every bivector beta != 0
   keeps a mixed part at one of them.
3. Section 12's counts: on its secant the normalizations are forced, k = 8n^2 - 38n = (d+9)(2d-1); the isolated crossings are
   12n(n-5) = (d+9)(3d-3); (d+9)(d-2) stay un-normalized; full normalization needs n = 11/2.
4. Calibrations of the Fable thread: arrangements resolved by line bundles with no Ext between them die exactly where every
   class is a root of x^2 - T x + N; the 4-cycle (classes -2, -2 | -4) and the chain of three (Hilbert-Burch: -2, -2, -2 | -3, -3)
   against their characters by inclusion-exclusion.
5. The trace of a theta arrangement, T = s3 / s2 = -3 - 3 nC / nS: each curve carries -3 in total, and on the chain of three
   no share per sheet fixed by the curve's own (symmetric) configuration fits.
"""
from fractions import Fraction as Fr
from itertools import combinations, product
from math import comb
import random

def rank(rows):
    rows = [list(map(Fr, r)) for r in rows]; r = 0; ncol = len(rows[0]) if rows else 0
    for c in range(ncol):
        piv = next((i for i in range(r, len(rows)) if rows[i][c] != 0), None)
        if piv is None: continue
        rows[r], rows[piv] = rows[piv], rows[r]
        for i in range(len(rows)):
            if i != r and rows[i][c] != 0:
                f = rows[i][c] / rows[r][c]
                rows[i] = [a - f * b for a, b in zip(rows[i], rows[r])]
        r += 1
    return r

# --- 1. Koszul cohomology of x1..x4 on k[x1,x2] (x3 = x4 = 0), truncated polynomial degrees -------------------------------
# Hom(K_q, O_Z1) with basis e_S (|S| = q) times monomials; d(e_S m)= sum_{i not in S} +- x_i m e_{S+i}. Work in graded pieces:
# polynomial degree t in k[x1, x2]; the cohomology is concentrated in internal degree t such that classes are x-free.
def koszul_cohomology(max_t=3):
    out = {}
    vars_ = [0, 1, 2, 3]
    def mons(t): return [(a, t - a) for a in range(t + 1)] if t >= 0 else []
    def basis(q, t):  # e_S (x) monomial of degree t - ... we use total grading deg = |S| + t (x_i raise t by 1)
        return [(S, m) for S in combinations(vars_, q) for m in mons(t)]
    for q in range(5):
        # cohomology at (q, t) from maps (q-1, t-1) -> (q, t) -> (q+1, t+1)
        for t in range(0, max_t):
            def dmat(q0, t0):
                src = basis(q0, t0); tgt = basis(q0 + 1, t0 + 1); ti = {b: i for i, b in enumerate(tgt)}
                M = [[0] * len(src) for _ in tgt]
                for j, (S, m) in enumerate(src):
                    for i in vars_:
                        if i in S: continue
                        sgn = (-1) ** sum(1 for s in S if s < i)
                        T = tuple(sorted(S + (i,)))
                        if i >= 2: continue          # x3 = x4 = 0 on O_Z1
                        mm = (m[0] + (i == 0), m[1] + (i == 1))
                        M[ti[(T, mm)]][j] += sgn
                return M, len(src), len(tgt)
            dim = len(basis(q, t))
            if dim == 0: continue
            Mout, _, _ = dmat(q, t)
            r_out = rank(Mout) if Mout and Mout[0] else 0
            r_in = 0
            if q >= 1 and t >= 1:
                Min, _, _ = dmat(q - 1, t - 1)
                r_in = rank(Min) if Min and Min[0] else 0
            h = dim - r_out - r_in
            if h: out[(q, t)] = h
    return out
print("1. Koszul cohomology of x1..x4 on O_Z1 = k[x1,x2], (degree q, polynomial degree t): dim")
print("  ", koszul_cohomology())
print("   degree 2 is spanned by e1^e2 with constant coefficient, which maps to e1^e2 in Ext^2(k,k): wedge^2 T_p Z1")

# --- 2. two crossings in general position ---------------------------------------------------------------------------------
idx2 = list(combinations(range(4), 2))
def wedge(u, v): return [u[i] * v[j] - u[j] * v[i] for i, j in idx2]
def pure_planes(A):   # A: 4x4 basis matrix, columns 0,1 span T1, columns 2,3 span T2
    c = [[A[r][k] for r in range(4)] for k in range(4)]
    return [wedge(c[0], c[1]), wedge(c[2], c[3])]
random.seed(1)
I4 = [[int(i == j) for j in range(4)] for i in range(4)]
one = pure_planes(I4)
print("2. one crossing: the sheets reach a subspace of dimension", rank(one), "of the 6 in wedge^2 V")
for trial in range(5):
    A = [[random.randint(-5, 5) for _ in range(4)] for _ in range(4)]
    if rank(A) < 4: continue
    # the bivectors that pass both crossings: beta in (span one) cap (span two)
    cap = rank(one) + rank(pure_planes(A)) - rank(one + pure_planes(A))
    print(f"   second crossing in general position (trial {trial}): bivectors with no mixed part at both: dimension {cap}")
# the witness in Lean (two_crossings_leave_no_direction): T1' = <e1 + e3, e2 + e4>, T2' = <e1 + e2, e3 - e4>
W = [[1, 0, 1, 0], [0, 1, 1, 0], [1, 0, 0, 1], [0, 1, 0, -1]]      # columns v1, v2, v3, v4
print("   Lean witness: rank of the frame", rank(W), "; pure planes", [[str(x) for x in r] for r in pure_planes(W)],
      "; meets the first crossing's in dimension", rank(one) + rank(pure_planes(W)) - rank(one + pure_planes(W)))

# --- 3. section 12's counts -----------------------------------------------------------------------------------------------
print("3. section 12: n surfaces, d = 2n - 9")
for n in range(6, 15):
    d = 2 * n - 9
    k = 8 * n * n - 38 * n; I = 12 * n * (n - 5)
    assert k == (d + 9) * (2 * d - 1) and I == (d + 9) * (3 * d - 3)
    print(f"   n = {n:2d}, d = {d:2d}: isolated crossings {I:5d}, normalized (forced by s4) {k:5d}, left un-normalized {I - k:5d}"
          f" = (d+9)(d-2) = {(d + 9) * (d - 2)}")
print("   full normalization k = I: 8n^2 - 38n = 12n^2 - 60n  <=>  n = 11/2")

# --- 4. calibrations -------------------------------------------------------------------------------------------------------
def mul(x, y):
    z = [Fr(0)] * 5
    for i in range(5):
        for j in range(5 - i): z[i + j] += x[i] * y[j] * comb(i + j, i)
    return z
def expo(t): return [Fr(t) ** k for k in range(5)]
u = [Fr(0)] + [-(Fr(-1) ** k) for k in range(1, 5)]          # 1 - e^-Theta
def power(x, e):
    r = [Fr(1)] + [Fr(0)] * 4
    for _ in range(e): r = mul(r, x)
    return r
def secant(s):
    a11, a12, b1 = s[1], -s[0], s[2]; a21, a22, b2 = s[2], -s[1], s[3]
    det = a11 * a22 - a12 * a21
    T = (b1 * a22 - a12 * b2) / det; N = (a11 * b2 - b1 * a21) / det
    return T, N, s[4] == T * s[3] - N * s[2]
def from_line_bundles(pos, neg):   # ch of [sum O(neg) -> sum O(pos)] style resolution: sum e^{k} over terms with signs
    s = [Fr(0)] * 5
    for k in pos: s = [a + b for a, b in zip(s, expo(k))]
    for k in neg: s = [a - b for a, b in zip(s, expo(k))]
    return s
# 4-cycle: I_Z = (x1 x3, x2 x4): 0 -> O(-4) -> O(-2)^2 -> I_Z -> 0
s4 = from_line_bundles([-2, -2], [-4])
# inclusion-exclusion over the surfaces S12, S23, S34, S41: 4 surfaces u^2; pairs: 4 adjacent meet in curves u^3, 2 opposite
# meet in the 24 points D1 D2 D3 D4 (u^4); 4 triples and the quadruple are those same points: -2 + 4 - 1 = +1 copy of u^4
chOZ = [4 * a - 4 * b + c for a, b, c in zip(power(u, 2), power(u, 3), power(u, 4))]
sIE = [Fr(1) - chOZ[0]] + [-c for c in chOZ[1:]]
print("4. 4-cycle: Koszul character", [str(x) for x in s4], "; inclusion-exclusion", [str(x) for x in sIE], "; equal:", s4 == sIE)
print("   secant (T, N, third recursion):", secant(s4), "; roots of x^2 - T x + N are the classes -2, -4")
# chain of three Z1 = D1 D2, Z2 = D2 D3, Z3 = D3 D4: ideal (x2 x3, x1 x3, x2 x4) by Hilbert-Burch: generators of class -2 (3),
# syzygies of class -3 (2): 0 -> O(-3)^2 -> O(-2)^3 -> I_Z -> 0
sc = from_line_bundles([-2, -2, -2], [-3, -3])   # I_Z has rank 3 - 2 = 1
# Z1 Z2 and Z2 Z3 meet in curves (u^3); Z1 Z3 meets in the 24 points D1 D2 D3 D4 (-u^4), and the triple is the same points (+u^4)
chOZ3 = [3 * a - 2 * b - c + c for a, b, c in zip(power(u, 2), power(u, 3), power(u, 4))]
sIE3 = [Fr(1) - chOZ3[0]] + [-c for c in chOZ3[1:]]
print("   chain of three: Hilbert-Burch character", [str(x) for x in sc], "; inclusion-exclusion", [str(x) for x in sIE3],
      "; equal:", sc == sIE3)
print("   secant:", secant(sc), "; roots are the classes -2, -3")

# --- 5. the trace of a theta arrangement and the curves' share -------------------------------------------------------------
# surfaces D_i D_j (u^2), curves D_i D_j D_k (u^3), points only in degree 4: s2 = -2 nS, s3 = 6 nS + 6 nC, so T = s3 / s2
print("5. trace T = s3 / s2 = -3 - 3 nC / nS; each surface alone has mu = -3 untwisted")
for name, nS, nC, sv in [("one surface", 1, 0, from_line_bundles([-1, -1], [-2])), ("chain of three", 3, 2, sc),
                         ("4-cycle", 4, 4, s4)]:
    T = sv[3] / sv[2]
    print(f"   {name:15s}: s2 = {sv[2]}, s3 = {sv[3]}, T = {T} = -3 - 3*{nC}/{nS}: {T == -3 - Fr(3 * nC, nS)};"
          f" the curves carry (T + 3) * nS = {(T + 3) * nS} = -3 * {nC}")
# chain: if each curve moved each of its two surfaces by the same multiple s of [h] (its local configuration is symmetric),
# the ends need s = T + 3 = -2 and the middle 2 s = -2
print("   chain: a symmetric share s per sheet needs s = -2 at the ends and 2 s = -2 in the middle: no s; the share is not local")
