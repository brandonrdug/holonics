"""Beauville's special surfaces in a Prym fourfold (genus 5, a complete g^2_d, d = 6, 7).

S = one parity component of Nm^{-1}|L| in C~^(d); f : S -> |L| = P^2 has degree 2^(d-1),
branched over the dual curve of the plane model. Everything below is exact integer/rational
arithmetic; no number is handed in except the curve data (g, d) and Beauville's class formula.
"""
from fractions import Fraction as Q
from itertools import product
from math import comb, prod

def lifts(mults):
    """Points of the even component over a divisor with these multiplicities, and their sheets."""
    pts = []
    for js in product(*[range(m + 1) for m in mults]):
        if sum(js) % 2 == 0:
            pts.append(prod(comb(m, j) for m, j in zip(mults, js)))
    return pts

def surface(g, d):
    r = 2
    n = 2 ** (d - 1)                       # degree of f on one component
    delta = (d - 1) * (d - 2) // 2 - g     # nodes of the plane model
    dstar = 2 * d + 2 * g - 2              # degree of the dual curve
    flex = 3 * d * (d - 2) - 6 * delta     # cusps of the dual
    bitan = (dstar - 1) * (dstar - 2) // 2 - g - flex   # nodes of the dual
    eC = 2 - 2 * g - bitan                 # Euler number of the dual curve
    eCo = eC - bitan - flex                # its smooth part
    gen, node, cusp = lifts([2] + [1] * (d - 2)), lifts([2, 2] + [1] * (d - 4)), lifts([3] + [1] * (d - 3))
    assert sum(gen) == sum(node) == sum(cusp) == n
    ram = sum(1 for s in gen if s == 2)    # simple ramification points over a general point of the dual
    e = n * (3 - eC) + len(gen) * eCo + len(node) * bitan + len(cusp) * flex
    KdotL = -3 * n + ram * dstar           # Hurwitz: K.f*l
    w = 2 ** (d - 2 * r - 1)               # Beauville: [V] = 2^(d-5) xi^2/2!, so w = 2^(d-5)
    H2 = 12 * w                            # xi^2.[V] = w xi^4/2 = 12 w
    X2 = Q(n, 4)                           # f*l = 2X numerically (X = x~ restricted)
    # K_S = (d-6) X + theta~|_S and theta~|_S = 2H  (normal bundle of Nm^{-1}|L|; psi = Nm-torsor map)
    # K.f*l = 2 K.X = 2((d-6) X^2 + 2 H.X)
    HX = (Q(KdotL, 2) - (d - 6) * X2) / 2
    K2 = (d - 6) ** 2 * X2 + 4 * (d - 6) * HX + 4 * H2
    KH = (d - 6) * HX + 2 * H2
    chi = (K2 + e) / 12
    return dict(d=d, n=n, nodes=delta, dual_deg=dstar, flexes=flex, bitangents=bitan,
                pts=(len(gen), len(node), len(cusp)), ram=ram, e=e, w=w, H2=H2, X2=X2, HX=HX,
                K2=K2, KH=KH, chi=chi, self_int=K2 - e, six_w2=6 * w * w)

def character(s, a, b):
    """ch of [O_A -> i_* O_S(aX + bH)] in the basis Theta^j/j! (general A: H^6 Hodge = Q Theta^3)."""
    w, X2, HX, H2, d = s["w"], s["X2"], s["HX"], s["H2"], s["d"]
    KX, KHH = (d - 6) * X2 + 2 * HX, s["KH"]
    E2 = a * a * X2 + 2 * a * b * HX + b * b * H2
    EK = a * KX + b * KHH
    eE = (a * HX + b * H2) / 24            # i_*E = eE Theta^3 (pair with Theta; Theta^4 = 24)
    kappa = KHH / 24
    c3 = 6 * (eE - kappa / 2)
    c4 = E2 / 2 - EK / 2 + s["chi"]
    return (1, 0, -w, -c3, -c4)

def secant(ch):
    s0, s1, s2, s3, s4 = ch
    # s2 = T s1 - N s0, s3 = T s2 - N s1, s4 = T s3 - N s2 (s1 = 0, s0 = 1)
    N = -Q(s2); T = Q(s3) / s2
    ok = (s4 == T * s3 - N * s2)
    return ok, T, N, T * T - 4 * N

if __name__ == "__main__":
    for d in (6, 7):
        s = surface(5, d)
        print(f"g^2_{d}:", {k: (str(v) if isinstance(v, Q) else v) for k, v in s.items()})
        assert s["self_int"] == s["six_w2"], "self-intersection formula fails"
        assert s["chi"].denominator == 1
        print("  untwisted ch(I_S):", [str(x) for x in character(s, 0, 0)], "secant:", [str(x) for x in secant(character(s, 0, 0))])
        for a in range(-6, 7):
            for b in range(-6, 7):
                ok, T, N, disc = secant(character(s, a, b))
                if ok:
                    kind = "complex" if disc < 0 else ("tangent" if disc == 0 else "real")
                    print(f"  E = {a}X + {b}H: ch = {[str(x) for x in character(s, a, b)]}  x^2 - ({T})x + ({N}), disc {disc}: {kind}")
