"""p-adic height pairings of 389a1 and 433a1 at 5 and 7, with internal checks (parallelogram law through P1 - P2, and the
quadratic law through a second multiple). Uses padic_heights.py beside it."""
import sys, time
from fractions import Fraction as F
from padic_heights import Curve, short_E2, height, digits, red, vp


def ap(E, p):
    a1, a2, a3, a4, a6 = [int(v) for v in (E.a1, E.a2, E.a3, E.a4, E.a6)]
    n = sum(1 for x in range(p) for y in range(p)
            if (y * y + a1 * x * y + a3 * y - x ** 3 - a2 * x * x - a4 * x - a6) % p == 0)
    return p - n


curves = {"389a1": (Curve([0, 1, 1, -2, 0]), (F(-1), F(1)), (F(0), F(0))),
          "433a1": (Curve([1, 0, 0, 0, 1]), (F(0), F(1)), (F(-1), F(1)))}
prec = 8
for name, (E, P1, P2) in curves.items():
    for p in (5, 7):
        t0 = time.time()
        a = ap(E, p)
        e2, _ = short_E2(E, p, 14)
        h1, m1 = height(E, P1, p, e2, prec)
        h2, m2 = height(E, P2, p, e2, prec)
        hs, ms = height(E, E.add(P1, P2), p, e2, prec)
        hd, md = height(E, E.add(P1, E.neg(P2)), p, e2, prec)
        h1b, _ = height(E, E.mul(2, P1), p, e2, prec)
        pair = red(hs - h1 - h2, p)            # <P,Q> = h(P+Q) - h(P) - h(Q), <P,P> = 2 h(P)
        pair_d = red(h1 + h2 - hd, p)          # the same entry from P1 - P2
        par = red(hs + hd - 2 * h1 - 2 * h2, p)
        quad = red(h1b - 4 * h1, p)
        reg = red(4 * h1 * h2 - pair * pair, p)
        print(f"{name}, p = {p}: a_p = {a} ({'ordinary' if a % p else 'supersingular'}"
              f"{', anomalous' if a % p == 1 else ''}); E2 = {digits(e2, p, 7)}")
        print(f"  m: {m1}, {m2}, {ms}, {md}")
        print(f"  <P1,P1> = 2h(P1) = {digits(2 * h1, p, 7)}")
        print(f"  <P2,P2> = 2h(P2) = {digits(2 * h2, p, 7)}")
        print(f"  <P1,P2> from P1+P2 = {digits(pair, p, 7)}")
        print(f"  <P1,P2> from P1-P2 = {digits(pair_d, p, 7)}")
        print(f"  parallelogram h(P1+P2)+h(P1-P2)-2h(P1)-2h(P2): valuation {vp(par, p)}; h(2P1)-4h(P1): valuation {vp(quad, p)}")
        print(f"  Reg_p = det = {digits(reg, p, 7)}")
        sys.stdout.flush()
