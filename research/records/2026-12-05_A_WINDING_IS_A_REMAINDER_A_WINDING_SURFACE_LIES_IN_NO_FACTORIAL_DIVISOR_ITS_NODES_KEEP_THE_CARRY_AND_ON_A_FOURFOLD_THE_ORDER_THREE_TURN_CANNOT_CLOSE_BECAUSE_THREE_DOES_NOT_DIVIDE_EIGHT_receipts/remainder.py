#!/usr/bin/env python3
"""Receipt: a winding is a remainder.

1. Surfaces cut on divisors of |m Theta| by k Theta: their ideal characters and Hankel determinants (off every secant for
   m != k; a real chord for m = k), against the winding targets (Hankel zero, complex chord).
2. Divisors through the targets: least m with h0(m Theta) > chi(O_S(mH)), expected nodes, and the Cayley-Bacharach system.
3. The lift of the two turns to sheaves on a principally polarized g-fold, tracked on the skyscraper and the line bundles
   with their shifts (Mukai's rules), for g = 4; closure arithmetic for g = 1..12.
4. The point pairs of the targets reduced under twist, Fourier and duality (GL2(Z) on binary quadratic forms, Gauss
   reduction): corner, wall or interior of the (2, 3, infinity) triangle.
Exact integer and rational arithmetic only.
"""
from fractions import Fraction as Fr
from math import comb, gcd

out = []
P = out.append


def hankel(s):
    s0, s1, s2, s3, s4 = s
    return s0 * (s2 * s4 - s3 ** 2) - s1 * (s1 * s4 - s2 * s3) + s2 * (s1 * s3 - s2 ** 2)


def ci_ideal(m, k):
    return tuple(Fr(-m) ** j + Fr(-k) ** j - Fr(-(m + k)) ** j for j in range(5))


P("1. Ideals of surfaces cut on a divisor of |m Theta| by k Theta")
for m in range(1, 5):
    for k in range(m, 5):
        s = ci_ideal(m, k)
        h = hankel(s)
        expect = -((k - m) * k * m) ** 2
        assert h == expect
        P(f"   m={m} k={k}: ideal {tuple(int(v) for v in s)}  Hankel {int(h)}"
          f"  {'real chord (points -m, -2m)' if m == k else 'off every secant'}")
targets = {(3, 18): (1, 0, -3, 9, -18), (4, 20): (1, 0, -4, 12, -20), (5, 55): (1, 0, -5, 20, -55),
           (6, 60): (1, 0, -6, 24, -60), (7, 63): (1, 0, -7, 28, -63)}
for key, s in targets.items():
    assert hankel(tuple(Fr(v) for v in s)) == 0
P("   every winding target has Hankel determinant 0 (it is on its secant); no surface on a factorial divisor reaches one")

P("2. Divisors of |m Theta| through the targets (w, chi, K.H = 24 kappa)")
rows = [(3, 18, Fr(3)), (4, 20, Fr(4)), (4, 33, Fr(14, 3)), (5, 55, Fr(20, 3)), (6, 60, Fr(8)), (7, 63, Fr(28, 3))]
P("   (counted from the least m with m H^2 > K.H, so that mH - K has positive degree; below it h2(O_S(mH)) = h0(K - mH)"
  " need not vanish and h0(m Theta) - chi bounds nothing; m = 1 is excluded anyway, a theta divisor being smooth)")
for (w, chi, kappa) in rows:
    H2, KH = 12 * w, 24 * kappa
    m0 = int(KH // H2) + 1
    for m in range(m0, 9):
        through = m ** 4 - (chi + 6 * w * m * m - 12 * kappa * m)
        if through > 0:
            nodes = 6 * w * w - 24 * kappa * m + 12 * w * m * m
            P(f"   ({w}, {chi}): least m = {m}, at least {through} members, {nodes} expected nodes on S,"
              f" Cayley-Bacharach for |{2 * m} Theta|")
            break
    if (w, chi) == (4, 33):
        P("      (the Prym W2 surface is not normal; its row is the embedded numbers' formula, not its own)")

P("3. The two turns lifted to sheaves on a principally polarized fourfold (g = 4)")
G = 4


def fourier(obj):
    kind, n, sh = obj
    if kind == "pt":
        return ("O", 0, sh)
    if n == 0:
        return ("pt", 0, sh - G)
    if n == 1:
        return ("O", -1, sh)
    if n == -1:
        return ("O", 1, sh - G)
    raise ValueError(obj)


def twist(obj, k):
    kind, n, sh = obj
    return obj if kind == "pt" else ("O", n + k, sh)


def name(obj):
    kind, n, sh = obj
    base = "k(0)" if kind == "pt" else ("O" if n == 0 else f"O({n}Theta)")
    return base + (f"[{sh}]" if sh else "")


for start in [("pt", 0, 0), ("O", 0, 0), ("O", 1, 0), ("O", -1, 0)]:
    path = [start]
    x = start
    for _ in range(4):
        x = fourier(x)
        path.append(x)
    assert x[:2] == start[:2] and x[2] == start[2] - 2 * G
    P(f"   Fourier x4: {' -> '.join(name(o) for o in path)}")
for start in [("pt", 0, 0), ("O", 0, 0)]:
    path = [start]
    x = start
    for _ in range(3):
        x = fourier(twist(x, -1))
        path.append(x)
    assert x[:2] == start[:2] and x[2] == start[2] - 2 * G
    P(f"   order-three turn x3 (twist by -Theta, then Fourier): {' -> '.join(name(o) for o in path)}")
P("   both cycles return shifted by 8 = 2g; re-shifting: Fourier closes with k = 2, the order-three turn needs 3k = 8")
for g in range(1, 13):
    f_ok = (2 * g) % 4 == 0
    t_ok = (2 * g) % 3 == 0
    P(f"   g={g:2d}: shift per cycle {2 * g:2d}; Fourier turn closes: {f_ok}; order-three turn closes: {t_ok}")
assert not (8 % 3 == 0) and 8 % 4 == 0

P("4. Point pairs reduced under twist, Fourier and duality (forms A x^2 + B x y + C y^2, Gauss reduction)")


def reduce_form(A, B, C):
    """Reduce a positive definite form under GL2(Z): 0 <= B <= A <= C."""
    while True:
        if A > C:
            A, C = C, A
        if abs(B) > A:
            q = (B + A) // (2 * A)
            # x -> x - q y
            B, C = B - 2 * q * A, A * q * q - B * q + C
            continue
        if A > C:
            continue
        break
    return A, abs(B), C


forms = {"rank two, Delta=3 (x^2 - x + 1)": (1, -1, 1), "rank two, Delta=4 (x^2 + 1)": (1, 0, 1),
         "(3, 18): x^2 + 3x + 3": (1, 3, 3), "(4, 20): x^2 + 3x + 4": (1, 3, 4), "(4, 33): 2x^2 + 7x + 8": (2, 7, 8),
         "(5, 55): x^2 + 4x + 5": (1, 4, 5), "(6, 60): x^2 + 4x + 6": (1, 4, 6), "(7, 63): x^2 + 4x + 7": (1, 4, 7),
         "chiral cell of discriminant -23: 2x^2 + xy + 3y^2": (2, 1, 3)}
for label, (A, B, C) in forms.items():
    D = B * B - 4 * A * C
    r = reduce_form(A, B, C)
    a, b, c = r
    if r in [(1, 0, 1)]:
        where = "corner i (the Fourier turn's fixed point)"
    elif r in [(1, 1, 1)]:
        where = "corner rho (the order-three turn's fixed point)"
    elif b == 0 or b == a or a == c:
        where = "wall (fixed by a reflection: self-dual up to twist and Fourier)"
    else:
        where = "interior (chiral: its mirror is a different class)"
    P(f"   {label}: discriminant {D}, reduced {r}: {where}")
assert reduce_form(2, 1, 3) == (2, 1, 3)

print("\n".join(out))
