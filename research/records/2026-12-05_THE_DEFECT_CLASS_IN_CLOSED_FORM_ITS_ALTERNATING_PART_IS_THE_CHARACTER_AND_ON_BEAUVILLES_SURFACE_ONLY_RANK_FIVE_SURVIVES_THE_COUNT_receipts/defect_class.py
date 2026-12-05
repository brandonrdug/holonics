"""The defect class of a smooth surface S in a principally polarized abelian fourfold X, and the objects it decides.

Exact rational arithmetic only. Sections:
  1. syzygy invariance of D = (M_u v - M_v u) + lam (t_u v - t_v u) forces lam = -2
  2. the alternating part: sum_cyc (D - T h)(u, v) ^ w = 2 sum_cyc (-(3/2) t_u - T th_u) (v ^ w)
  3. calibration on a complete intersection of |a1 Theta| and |a2 Theta|
  4. the character's trace T0 = -3 kappa / w on the three calibrated surfaces
  5. the rank-r objects [sum O(-m_i Theta) -> O_S(E)] on Beauville's surfaces with the joinable-summand filter
  6. the two rank-five survivors: one object up to dual and twist; its Fourier transform twisted by -Theta
  7. a product of curves added into X is never on a secant
Characters are vectors (s0..s4) in the basis Theta^j / j!; secant: s_(j+2) = T s_(j+1) - N s_j.
"""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
import math
import random

rng = random.Random(20261205)
def rq():
    return Q(rng.randint(-40, 40), rng.randint(1, 9))
def wedge(a, b):
    return a[0] * b[1] - a[1] * b[0]
def mat(m, a):
    return (m[0][0] * a[0] + m[0][1] * a[1], m[1][0] * a[0] + m[1][1] * a[1])
def add(a, b, s=1):
    return (a[0] + s * b[0], a[1] + s * b[1])
def scale(c, a):
    return (c * a[0], c * a[1])

print("1. syzygy invariance")
# frame j values U, W of the normal vectors of u, v; P = B|_S; change B -> B + r (x) (z2, -z1), r = P rho.
# u(B)|_S changes by r (x) (U2, -U1); M_u v (in frame i) = u(B) W changes by r (U2 W1 - U1 W2) = -(U^W) r.
# t_u = tr(u(B) B^-1) changes by (U2, -U1) . rho = rho ^ U.  t_u v - t_v u in frame i = P((rho^U) W - (rho^W) U).
for lam in (Q(-2), Q(-1), Q(1)):
    worst = Q(0)
    for _ in range(200):
        P = ((rq(), rq()), (rq(), rq())); rho = (rq(), rq()); U = (rq(), rq()); W = (rq(), rq())
        r = mat(P, rho)
        dM = add(scale(-wedge(U, W), r), scale(wedge(U, W), r), -1)  # d(M_u v) - d(M_v u)
        dt = mat(P, add(scale(wedge(rho, U), W), scale(wedge(rho, W), U), -1))
        change = add(dM, scale(lam, dt))
        worst = max(worst, abs(change[0]) + abs(change[1]))
    print(f"   weight {lam}: largest change over 200 random frames = {worst}")

print("2. alternating part")
ok = True
for _ in range(200):
    T = rq()
    vec = {k: (rq(), rq()) for k in "uvw"}
    M = {k: ((rq(), rq()), (rq(), rq())) for k in "uvw"}
    t = {k: M[k][0][0] + M[k][1][1] for k in "uvw"}
    th = {k: rq() for k in "uvw"}
    def C(a, b):
        D = add(mat(M[a], vec[b]), mat(M[b], vec[a]), -1)
        D = add(D, add(scale(t[a], vec[b]), scale(t[b], vec[a]), -1), -2)
        h = add(scale(th[a], vec[b]), scale(th[b], vec[a]), -1)
        return add(D, scale(T, h), -1)
    lhs = sum(wedge(C(a, b), vec[c]) for a, b, c in (("u", "v", "w"), ("v", "w", "u"), ("w", "u", "v")))
    rhs = 2 * sum((-Q(3, 2) * t[a] - T * th[a]) * wedge(vec[b], vec[c])
                  for a, b, c in (("u", "v", "w"), ("v", "w", "u"), ("w", "u", "v")))
    ok &= lhs == rhs
print(f"   sum_cyc C(u,v)^w = 2 sum_cyc s_u (v^w), s = -(3/2)t - T theta: {ok} on 200 random frames")

print("3. complete intersection of |a1 Theta| and |a2 Theta|: M_u = diag(a1, a2) theta_u")
for a1, a2 in ((1, 1), (2, 2), (1, 2)):
    th_u, th_v, u1, v1, u2, v2 = (rq() for _ in range(6))
    D1 = (a1 * th_u * v1 - a1 * th_v * u1) - 2 * ((a1 + a2) * th_u * v1 - (a1 + a2) * th_v * u1)
    D2 = (a2 * th_u * v2 - a2 * th_v * u2) - 2 * ((a1 + a2) * th_u * v2 - (a1 + a2) * th_v * u2)
    s1 = D1 / (th_u * v1 - th_v * u1); s2 = D2 / (th_u * v2 - th_v * u2)
    w = 2 * a1 * a2; kappa = (a1 + a2) * a1 * a2
    print(f"   (a1, a2) = ({a1}, {a2}): slopes on the summands {s1}, {s2}; character trace -3 kappa / w = {Q(-3 * kappa, w)}")

print("4. the character's trace T0 = -3 kappa / w, [S] = w Theta^2 / 2, i_* K = kappa Theta^3")
for name, w, KH in (("Theta_a cap Theta_b", 2, 48), ("W2 of genus 4", 1, 16), ("Beauville d = 7", 4, 128)):
    kappa = Q(KH, 24)
    print(f"   {name}: w = {w}, K.H = {KH}, kappa = {kappa}, T0 = {-3 * kappa / w}")

print("5. rank-r objects on Beauville's surfaces, E = aX + bH, K = (d - 6) X + 2H")
FORM = {6: dict(X2=8, HX=16, H2=24, K=(0, 2), w=2, chi=14), 7: dict(X2=16, HX=32, H2=48, K=(1, 2), w=4, chi=48)}
def data(d, a, b):
    f = FORM[d]
    KX = f["K"][0] * f["X2"] + f["K"][1] * f["HX"]; KH = f["K"][0] * f["HX"] + f["K"][1] * f["H2"]
    E2 = a * a * f["X2"] + 2 * a * b * f["HX"] + b * b * f["H2"]
    EK = a * KX + b * KH
    c3 = 6 * (Q(a * f["HX"] + b * f["H2"], 24) - Q(KH, 48))
    c4 = Q(E2, 2) - Q(EK, 2) + f["chi"]
    return f["w"], c3, c4
def secant(s):
    s0, s1, s2, s3, s4 = s
    if s1 * s1 - s2 * s0 == 0:
        return None
    T = Q(s2 * s1 - s3 * s0, s1 * s1 - s2 * s0)
    N = (T * s1 - s2) / s0
    if s3 != T * s2 - N * s1 or s4 != T * s3 - N * s2:
        return None
    return T, N, T * T - 4 * N
def sqfree(n):
    for p in range(2, math.isqrt(n) + 1):
        while n % (p * p) == 0:
            n //= p * p
    return n
def pos(d, a, b):
    f = FORM[d]
    if a == 0 and b == 0:
        return True
    return a * f["X2"] + b * f["HX"] > 0 and a * f["HX"] + b * f["H2"] > 0
hits = 0
for d in (6, 7):
    K = FORM[d]["K"]
    for r in range(1, 6):
        for ms in combinations_with_replacement(range(0, 9), r):
            if ms[0] != 0:
                continue
            for a in range(-15, 16):
                for b in range(-15, 16):
                    w, c3, c4 = data(d, a, b)
                    c = (0, 0, w, c3, c4)
                    s = tuple(sum(Q((-m) ** j) for m in ms) - c[j] for j in range(5))
                    res = secant(s)
                    if not (res and res[2] < 0):
                        continue
                    T, N, disc = res
                    good = [m for m in ms if pos(d, a, b + m) and pos(d, K[0] - a, K[1] - b - m)]
                    D = disc * (T.denominator * N.denominator) ** 2
                    hits += 1
                    print(f"   d={d} m={ms} E={a}X{b:+d}H ch={tuple(str(x) for x in s)} T={T} N={N} "
                          f"Q(sqrt -{sqfree(-(D.numerator * D.denominator))}) joinable={good} "
                          f"{'two or more joinable' if len(good) >= 2 else 'fails at the top'}")
print(f"   complex hits with r <= 5, m_i <= 8, |a|, |b| <= 15: {hits}")

print("6. the two rank-five survivors")
def twist(s, k):
    return tuple(sum(math.comb(n, j) * Q(k) ** (n - j) * s[j] for j in range(n + 1)) for n in range(5))
def dual(s):
    return tuple(x if j % 2 == 0 else -x for j, x in enumerate(s))
def fourier(s):
    return tuple((-1) ** j * s[4 - j] for j in range(5))
A = (Q(5), Q(-1), Q(-3), Q(-1), Q(1)); B = (Q(5), Q(-4), Q(0), Q(8), Q(-20))
print(f"   A = {tuple(map(str, A))} on {secant(A)[:2]};  B = {tuple(map(str, B))} on {secant(B)[:2]}")
print(f"   dual(A) twisted by -Theta = {tuple(map(str, twist(dual(A), -1)))}  (equals B: {twist(dual(A), -1) == B})")
FA = twist(fourier(A), -1)
print(f"   Fourier(A) = {tuple(map(str, fourier(A)))}, twisted by -Theta = {tuple(map(str, FA))} on {secant(FA)[:2]}")
w, kappa = -FA[2], FA[3] / 3
print(f"   as an ideal of a surface: w = {w}, kappa = {kappa}, chi = {-FA[4]}; secant chi = 9 kappa^2 / w - w^2 = {9 * kappa ** 2 / w - w ** 2}")

print("7. a product C1 x C2 added into X, [C_i] = f_i Theta^3 / 6 (so Theta.C_i = e_i = 4 f_i)")
# [S] = f1 f2 Theta^2 (Pontryagin), so w = 2 f1 f2; K^2 - e = 6 w^2 (double point) with K^2 = 8 chi, e = 4 chi gives
# chi = (g1 - 1)(g2 - 1) = 3 w^2 / 2; K.H = 2(g1 - 1) e2 + 2(g2 - 1) e1 >= 2 sqrt(4 chi e1 e2), so (K.H)^2 >= 192 w^3;
# the secant needs (K.H)^2 = 160 w^3.
worst = None
for f1 in range(1, 5):
    for f2 in range(f1, 5):
        w = 2 * f1 * f2; chi = 3 * w * w // 2
        for x in range(1, chi + 1):
            if chi % x:
                continue
            y = chi // x
            KH = 2 * x * 4 * f2 + 2 * y * 4 * f1
            ratio = Q(KH * KH, w ** 3)
            worst = ratio if worst is None or ratio < worst else worst
            if f1 == f2 == 1:
                print(f"   f = (1, 1), g = ({x + 1}, {y + 1}): w = {w}, chi = {chi}, (K.H)^2 = {KH * KH} = {ratio} w^3")
print(f"   smallest (K.H)^2 / w^3 over f_i <= 4 and every genus split: {worst} (bound 192, secant 160)")
