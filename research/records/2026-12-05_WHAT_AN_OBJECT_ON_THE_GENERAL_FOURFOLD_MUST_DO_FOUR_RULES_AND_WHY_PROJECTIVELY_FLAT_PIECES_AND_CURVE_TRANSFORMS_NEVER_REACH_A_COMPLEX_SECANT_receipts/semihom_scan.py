"""G = ker(W -> O_S(E)) on Beauville's surfaces S (d = 6, 7), W a sum of simple semi-homogeneous bundles of slope mu = -p/q
(rank q^4, ch = q^4 e^(mu Theta)) and line bundles; E = aX + bH. Which characters lie on complex secants, and do both the section
class E - mu H and the join class K - E + mu H stay positive on the ample X and on H for every summand?"""
from fractions import Fraction as Q
from itertools import combinations_with_replacement
import math

FORM = {6: dict(X2=8, HX=16, H2=24, K=(0, 2), w=2, chi=14), 7: dict(X2=16, HX=32, H2=48, K=(1, 2), w=4, chi=48)}
def data(d, a, b):
    f = FORM[d]
    KX = f["K"][0] * f["X2"] + f["K"][1] * f["HX"]; KH = f["K"][0] * f["HX"] + f["K"][1] * f["H2"]
    E2 = a * a * f["X2"] + 2 * a * b * f["HX"] + b * b * f["H2"]
    c3 = 6 * (Q(a * f["HX"] + b * f["H2"], 24) - Q(KH, 48))
    c4 = Q(E2, 2) - Q(a * KX + b * KH, 2) + f["chi"]
    return f["w"], c3, c4
def pos(d, a, b):
    f = FORM[d]
    if a == 0 and b == 0:
        return True
    return a * f["X2"] + b * f["HX"] > 0 and a * f["HX"] + b * f["H2"] > 0
def secant(s):
    s0, s1, s2, s3, s4 = s
    den = s1 * s1 - s2 * s0
    if den == 0:
        return None
    T = (s2 * s1 - s3 * s0) / den
    N = (T * s1 - s2) / s0
    if s3 != T * s2 - N * s1 or s4 != T * s3 - N * s2:
        return None
    return T, N, T * T - 4 * N
def sqfree(n):
    for p in range(2, math.isqrt(n) + 1):
        while n % (p * p) == 0:
            n //= p * p
    return n

frac = [Q(1, 2), Q(-1, 2), Q(-3, 2), Q(1, 3), Q(-1, 3), Q(-2, 3), Q(-4, 3)]
ints = [Q(1), Q(0), Q(-1), Q(-2)]
hits = []
for d in (6, 7):
    K = FORM[d]["K"]
    for nf in (1, 2, 3):
        for fs in combinations_with_replacement(frac, nf):
            for nl in range(0, 4):
                for ls in combinations_with_replacement(ints, nl):
                    mus = list(fs) + list(ls)
                    pass
                    W = [(m.denominator ** 4, m) for m in mus]
                    p = [sum(r * m ** j for r, m in W) for j in range(5)]
                    for a in range(-12, 13):
                        for b in range(-12, 13):
                            w, c3, c4 = data(d, a, b)
                            s = (p[0], p[1], p[2] - w, p[3] - c3, p[4] - c4)
                            res = secant(s)
                            if not res or res[2] >= 0:
                                continue
                            ok = all(pos(d, a, b) if m == 0 else True for m in mus)
                            # Q-classes: section class E - mu H, join class K - E + mu H, tested by intersection numbers
                            def qpos(A, B):
                                f = FORM[d]
                                if A == 0 and B == 0:
                                    return True
                                return A * f["X2"] + B * f["HX"] > 0 and A * f["HX"] + B * f["H2"] > 0
                            sec = [qpos(Q(a), b - m) for m in mus]
                            joi = [qpos(Q(K[0] - a), K[1] - b + m) for m in mus]
                            T, N, disc = res
                            D = disc * (T.denominator * N.denominator) ** 2
                            hits.append((d, tuple(str(m) for m in mus), (a, b), str(T), str(N),
                                         sqfree(-(D.numerator * D.denominator)), all(sec), all(joi), p[0]))
print(f"complex-secant objects: {len(hits)}")
good = [h for h in hits if h[6] and h[7]]
print(f"with every section class and join class positive: {len(good)}")
for h in good[:40]:
    print("  ", h)
