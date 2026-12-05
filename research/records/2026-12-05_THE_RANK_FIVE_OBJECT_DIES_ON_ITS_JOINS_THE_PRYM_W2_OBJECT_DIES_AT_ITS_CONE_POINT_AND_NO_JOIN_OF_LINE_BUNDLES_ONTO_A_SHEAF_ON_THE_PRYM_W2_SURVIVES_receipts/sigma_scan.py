"""Objects G = [W -> phi_* L] on the Prym analogue of W2, Y = C~^(2) -> Sigma in P (g(C~) = 9, g(C) = 5).

W = sum of O(-m_i Theta) (x) P_(a_i), distinct a_i; L = alpha x + beta theta~ + gamma D0 on Y, with L|Gamma general in its degree.
ch(phi_* L) = (0, 0, 4, (L.H - 56)/4, chi(L) + l1(L)), l1 = length R^1 phi_* L = sum over n of h^1(Gamma, L|Gamma (x) (K_C eta)^n).
Filters (all necessary, none sufficient):
  N1  ch(G) on a complex secant;
  N2  each section class M_i = L + m_i H nonnegative on the ample x and the nef H;
  N3  each summand has at least six joins: h0(K - M_i) (upper bound by restriction to the curves x_p) + l1(L) >= 6;
  N4  W generates phi_* L at the cone point: rank >= dim of the lowest graded piece of the stalk.
"""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
import math

IX = {("x", "x"): 1, ("x", "t"): 9, ("t", "t"): 72, ("d", "d"): -8, ("d", "x"): 1, ("d", "t"): 10}
def dot(u, v):
    s = 0
    for i, a in u.items():
        for j, b in v.items():
            s += a * b * IX[(i, j) if (i, j) in IX else (j, i)]
    return s
def add(*vs, coef=None):
    out = {}
    coef = coef or [1] * len(vs)
    for c, v in zip(coef, vs):
        for k, a in v.items():
            out[k] = out.get(k, 0) + c * a
    return out
X, T, D = {"x": 1}, {"t": 1}, {"d": 1}
H = {"t": 1, "x": -2, "d": 1}
K = {"t": 1, "x": 6}
assert dot(H, H) == 48 and dot(K, H) == 112 and dot(H, D) == 0 and dot(K, K) == 216

def l1(e):
    return sum(4 - e - 8 * n for n in range(0, 100) if e + 8 * n < 4)
def lowest_piece(e):
    for n in range(0, 100):
        if e + 8 * n >= 5:
            return e + 8 * n - 4
def clifford(d, g=9):
    if d < 0:
        return 0
    if d > 2 * g - 2:
        return d - g + 1
    return d // 2 + 1
def h0_upper(Dv):
    """h0(D) <= sum_k h0(C~, (D - kx)|x_p), until D - kx is negative on x or on H."""
    tot, k = 0, 0
    while True:
        Dk = add(Dv, X, coef=[1, -k])
        if dot(Dk, X) < 0 or dot(Dk, H) < 0:
            return tot
        tot += clifford(dot(Dk, X))
        k += 1
        if k > 200:
            return tot
def possibly_effective(Mv):
    return (dot(Mv, X) >= 0 and dot(Mv, H) >= 0)

def secant(s):
    s0, s1, s2, s3, s4 = s
    den = s1 * s1 - s2 * s0
    if den == 0:
        return None
    Tt = Q(s2 * s1 - s3 * s0, den)
    N = (Tt * s1 - s2) / s0
    if s3 != Tt * s2 - N * s1 or s4 != Tt * s3 - N * s2:
        return None
    return Tt, N, Tt * Tt - 4 * N
def sqfree(n):
    for p in range(2, math.isqrt(n) + 1):
        while n % (p * p) == 0:
            n //= p * p
    return n

# index the classes L by (c3, c4)
table = {}
for al in range(-30, 31):
    for be in range(-4, 5):
        for ga in range(-40, 41):
            L = {"x": al, "t": be, "d": ga}
            e = dot(L, D)
            if not 5 <= e <= 12:      # the reflexive representative: phi_*(L + D0) = phi_* L once e <= 12
                continue
            c3 = Q(dot(L, H) - 56, 4)
            c4 = 28 + Q(dot(L, add(L, K, coef=[1, -1])), 2) + l1(e)
            table.setdefault((c3, c4), []).append((al, be, ga))

hits, passed = 0, []
for r in range(1, 11):
    for ms in combinations_with_replacement(range(0, 5), r):
        if ms[0] != 0:
            continue
        p = [sum(Q((-m) ** j) for m in ms) for j in range(5)]
        for (c3, c4), Ls in table.items():
            s = (p[0], p[1], p[2] - 4, p[3] - c3, p[4] - c4)
            res = secant(s)
            if not res or res[2] >= 0:
                continue
            for (al, be, ga) in Ls:
                hits += 1
                L = {"x": al, "t": be, "d": ga}
                e = dot(L, D)
                ok2 = all(possibly_effective(add(L, H, coef=[1, m])) for m in set(ms))
                joins = {m: h0_upper(add(K, L, H, coef=[1, -1, -m])) for m in set(ms)}
                ok3 = all(j >= 6 for j in joins.values())
                ok4 = r >= lowest_piece(e)
                if ok2 and ok3 and ok4:
                    Tt, N, disc = res
                    Dd = disc * (Tt.denominator * N.denominator) ** 2
                    passed.append((r, ms, (al, be, ga), e, str(Tt), str(N), sqfree(-(Dd.numerator * Dd.denominator)), joins))
print(f"complex-secant objects found (r <= 10, m_i <= 4, |alpha| <= 30, |beta| <= 4, L.D0 in [5, 12]): {hits}")
print(f"passing N2-N4: {len(passed)}")
for row in passed:
    r, ms, Lc, e, Tt, N, core, joins = row
    print(f"   r={r} m={ms} L={Lc[0]}x{Lc[1]:+d}t{Lc[2]:+d}D0 (L.D0={e}) T={Tt} N={N} Q(sqrt -{core}) joins<={joins}")

print("second pass on the survivors (exact where the class allows):")
def h0_general_twist(Mv):
    """h0 of a general line bundle in the class, twisted by a general point of P (classes in span(x, theta~) only).
    alpha x = (N_alpha)^(2): Sym^2 H0(N); alpha x + theta~ = (N_(alpha+10))^(2)(-delta/2): wedge^2 H0(N); general N on C~ of
    degree d has h0 = max(0, d - 8)."""
    if Mv.get("d", 0) != 0:
        return None
    a, b = Mv.get("x", 0), Mv.get("t", 0)
    if b == 0:
        h = max(0, a - 8); return h * (h + 1) // 2
    if b == 1:
        h = max(0, a + 10 - 8); return h * (h - 1) // 2
    return None
for (r, ms, Lc, e, Tt, N, core, joins) in passed:
    L = {"x": Lc[0], "t": Lc[1], "d": Lc[2]}
    verdict = []
    for m in sorted(set(ms)):
        M = add(L, H, coef=[1, m])
        if any(M.values()) and dot(M, X) <= 0:
            verdict.append(f"m={m}: M.x = {dot(M, X)} with x ample, so no section")
            continue
        J = h0_general_twist(add(K, M, coef=[1, -1]))
        if J is not None and J < 6:
            verdict.append(f"m={m}: K - M = {add(K, M, coef=[1, -1])}, joins = {J} < 6")
    if r == 2:
        M1, M2 = (add(L, H, coef=[1, m]) for m in ms)
        if dot(M1, M2) != 0:
            verdict.append(f"two sections meet in M1.M2 = {dot(M1, M2)} points, so W -> phi_* L is not onto")
    print(f"   r={r} m={ms} L={Lc} Q(sqrt -{core}): " + ("; ".join(verdict) if verdict else "SURVIVES"))
