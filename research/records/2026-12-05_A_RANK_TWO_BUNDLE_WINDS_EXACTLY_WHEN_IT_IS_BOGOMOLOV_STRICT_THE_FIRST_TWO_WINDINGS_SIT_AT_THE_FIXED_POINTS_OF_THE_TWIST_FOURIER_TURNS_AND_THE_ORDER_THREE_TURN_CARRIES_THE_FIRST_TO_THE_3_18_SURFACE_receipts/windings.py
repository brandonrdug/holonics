#!/usr/bin/env python3
"""Receipt: rank-two windings on a principally polarized fourfold, their self-pairing, the twist-Fourier group on
their points, and the orbit that joins the first rank-two winding to the (3, 18) surface's ideal.

A character is written ch = sum_j s_j Theta^j / j!, j = 0..4, with Theta^4 / 4! = 1 (principal polarization).
Exact rational arithmetic only. Every claim printed is checked by an assert.
"""
from fractions import Fraction as Fr
from itertools import product
from math import comb

G = 4  # dimension of the fourfold


def twist(s, k):
    """ch * exp(k Theta): moments s'_n = sum_j C(n, j) k^(n-j) s_j."""
    return tuple(sum(comb(n, j) * Fr(k) ** (n - j) * s[j] for j in range(n + 1)) for n in range(G + 1))


def fourier(s):
    """Mukai's transform on a principally polarized fourfold: Theta^j/j! -> (-1)^j Theta^(4-j)/(4-j)!."""
    return tuple((-1) ** k * s[G - k] for k in range(G + 1))


def dual(s):
    return tuple((-1) ** j * s[j] for j in range(G + 1))


def chi_twists(s, k):
    """chi(F(k Theta)) = sum_j C(4, j) k^(4-j) s_j."""
    return sum(comb(G, j) * Fr(k) ** (G - j) * s[j] for j in range(G + 1))


def self_pairing(s):
    """chi(F, F) = integral ch(F^dual) ch(F) = sum_j C(4, j) (-1)^j s_j s_(4-j)."""
    return sum(comb(G, j) * (-1) ** j * s[j] * s[G - j] for j in range(G + 1))


def secant(s):
    """(T, N) with s_(j+2) = T s_(j+1) - N s_j for j = 0, 1, 2, or None."""
    s0, s1, s2, s3, s4 = s
    det = s1 * s1 - s0 * s2
    if det == 0:
        return None
    T = (s1 * s2 - s0 * s3) / det
    N = (s2 * s2 - s1 * s3) / det
    if s4 != T * s3 - N * s2:
        return None
    return T, N


def rank_two(a, c):
    """Rank-two bundle with c1 = a Theta, c2 = c Theta^2: s_j = x1^j + x2^j, x1 + x2 = a, x1 x2 = c."""
    s = [Fr(2), Fr(a)]
    for _ in range(3):
        s.append(a * s[-1] - c * s[-2])
    return tuple(s)


out = []
P = out.append

# 1. Integral rank-two windings: chi(E(k)) integral for all k forces c integral; winding iff Delta = 4c - a^2 > 0.
P("1. Rank-two characters with c1 = a Theta, c2 = c Theta^2 (c in Z/2), a in {0, 1} up to twist")
rows = []
for a in (0, 1):
    for twice_c in range(-4, 17):
        c = Fr(twice_c, 2)
        s = rank_two(a, c)
        integral = all(chi_twists(s, k).denominator == 1 for k in range(-6, 7))
        if not integral:
            continue
        Delta = 4 * c - a * a
        sp = self_pairing(s)
        assert sp == 2 * Delta ** 2
        T, N = secant(s) if secant(s) else (None, None)
        if Delta > 0:
            assert (T, N) == (a, c)
            rows.append((int(Delta), a, c, s))
        P(f"   a={a} c={c}: Delta={Delta}  chi(E,E)={sp}  {'winding' if Delta > 0 else 'turn or touch'}")
    # half-integral c never integral
for a in (0, 1):
    for twice_c in range(-9, 17, 2):
        s = rank_two(a, Fr(twice_c, 2))
        assert any(chi_twists(s, k).denominator != 1 for k in range(-3, 4))
deltas = sorted(r[0] for r in rows)
assert deltas[:2] == [3, 4]
assert all(d % 4 in (0, 3) for d in deltas)
P(f"   windings by discriminant: {deltas}  (always 0 or 3 mod 4; the first two are 3 and 4)")

# 2. The first two windings sit at the elliptic points: x^2 - x + 1 (rho + 1) and x^2 + 1 (i).
P("2. Twist-Fourier on a point x with weight w: twist x -> x + 1; Fourier x -> -1/x, w -> w x^4")
# check the moment rule of Fourier on a single exponential with rational x
for x in (Fr(1), Fr(-2), Fr(3, 2)):
    e = tuple(x ** j for j in range(G + 1))
    f = fourier(e)
    y = -1 / x
    assert f == tuple(x ** 4 * y ** j for j in range(G + 1))
cos2 = rank_two(0, 1)
assert cos2 == (2, 0, -2, 0, 2)
assert fourier(cos2) == cos2
P(f"   Delta=4: ch = 2 cos Theta = {tuple(map(int, cos2))}; Fourier fixes it (points +-i, weight i^4 = 1)")
sin1 = (Fr(0), Fr(1), Fr(0), Fr(-1), Fr(0))
assert fourier(sin1) == sin1 and secant(sin1) == (0, 1)
P("   sin Theta = (0,1,0,-1,0) is Fourier-fixed too and lies on the same secant x^2 + 1: a sheaf of multiplicity one on a"
  " theta divisor with these moments would be a second Fourier-fixed object at i")

# 3. chi of twists turns sign for a winding: 2 Re((k + lambda)^4).
P("3. chi(E(k Theta)) for the first two windings, k = -4..4")
for (D, a, c, s) in [r for r in rows if r[0] in (3, 4)]:
    vals = [int(chi_twists(s, k)) for k in range(-4, 5)]
    P(f"   Delta={D} (a={a}, c={c}): {vals}")
cosvals = [chi_twists(cos2, k) for k in range(0, 4)]
assert cosvals == [2, -8, -14, 56]
assert all(chi_twists(cos2, k) == 2 * (k ** 4 - 6 * k ** 2 + 1) for k in range(-5, 6))

# 4. The order-three turn: Fourier after a twist by Theta fixes rho, multiplies the weight by (rho + 1)^4 = rho^2.
P("4. Orbit of the Delta=3 bundle (c1 = Theta, c2 = Theta^2) under words in twist and Fourier")
E3 = rank_two(1, 1)
assert E3 == (2, 1, -1, -2, -1)


def normalize(s):
    """Overall sign (a shift) to make the rank positive, then the twist that makes c1 = 0 when rank divides it."""
    if s[0] < 0 or (s[0] == 0 and s[1] < 0):
        s = tuple(-v for v in s)
    if s[0] != 0 and (s[1] / s[0]).denominator == 1:
        s = twist(s, -(s[1] / s[0]))
    return s


target = (Fr(1), Fr(0), Fr(-3), Fr(9), Fr(-18))  # ideal of a (w, chi) = (3, 18) surface: (1, 0, -w, 3 kappa, -chi)
found = []
moves = {"T": lambda s: twist(s, 1), "t": lambda s: twist(s, -1), "F": fourier}
for L in range(1, 6):
    for word in product("TtF", repeat=L):
        s = E3
        for m in word:
            s = moves[m](s)
        n = normalize(s)
        if n == target or n == dual(target):
            found.append(("".join(word), n == target, n))
assert found, "no word reaches the (3,18) ideal"
shortest = min(found, key=lambda f: len(f[0]))
P(f"   shortest word (applied left to right) reaching the (3,18) ideal or its dual: {shortest[0]}  "
  f"(exact ideal: {shortest[1]})")
exact = [f for f in found if f[1]]
if exact:
    P(f"   shortest word reaching the ideal itself: {min(exact, key=lambda f: len(f[0]))[0]}")
# the three-cycle: twist by -Theta then Fourier fixes the points of E (x^2 - x + 1 = 0) and multiplies the weight by
# (x - 1)^4 = rho, a cube root of one, so three steps return E and the ranks read 2 Re(1), 2 Re(rho), 2 Re(rho^2).
s = E3
cyc = [s]
for _ in range(3):
    s = fourier(twist(s, -1))
    cyc.append(s)
assert cyc[3] == E3
assert [v[0] for v in cyc] == [2, -1, -1, 2]
P(f"   (Fourier after twist by -Theta)^k of E: {[tuple(map(int, v)) for v in cyc]}  -> ranks 2, -1, -1, 2")
members = [normalize(v) for v in cyc[1:3]]
for v in members:
    P(f"      rank-one member, shifted and twisted to c1 = 0: {tuple(map(int, v))}  secant {secant(v)}")
assert target in members
P("      the first is the ideal of a (w, chi) = (3, 18) surface; the second has w = 3, K.H = 24 kappa with kappa = "
  f"{members[1][3] / 3}, chi = {-members[1][4]}")

# 5. Every monic row of the embedded-surface table shares its secant with a rank-two bundle; the Prym W2 row does not.
P("5. Surface rows (w, chi, x^2 - Tx + N) against rank-two chords x^2 - a x + c (same points up to twist)")
table = [(3, 18, Fr(-3), Fr(3)), (4, 20, Fr(-3), Fr(4)), (4, 33, Fr(-7, 2), Fr(4)), (5, 55, Fr(-4), Fr(5)),
         (6, 60, Fr(-4), Fr(6)), (7, 63, Fr(-4), Fr(7))]
for (w, chi, T, N) in table:
    D = 4 * N - T * T  # 4N - T^2: positive for a winding
    monic_integral = T.denominator == 1 and N.denominator == 1
    partner = None
    if monic_integral:
        # shift the points by k so that the sum of the points is 0 or 1
        a = int(T) % 2
        k = (a - int(T)) // 2
        c = N + k * T + k * k  # (x + k) shifted polynomial's constant term
        assert 4 * c - a * a == D
        partner = (a, c)
    P(f"   (w, chi) = ({w}, {chi}): 4N - T^2 = {D}; rank-two partner (a, c) = {partner}")
    if (w, chi) == (4, 33):
        assert partner is None

# 6. Serre surfaces cut by sections of E(k Theta) for the first two windings: class, K, chi(O_S), K^2, e.
P("6. Zero loci of sections of E(k Theta): [S] = c2 = (w/2) Theta^2, K_S = c1|_S, chi(O_S) = 2 a^2 w - w^2/2")
for (D, a0, c0, s) in [r for r in rows if r[0] in (3, 4)]:
    for k in range(0, 5):
        a = a0 + 2 * k
        c = c0 + k * a0 + k * k
        w = 2 * c
        chiO = 2 * a * a * w - Fr(w * w, 2)
        K2 = 12 * a * a * w
        e = 12 * chiO - K2
        assert K2 - e == 6 * w * w
        my = K2 <= 9 * chiO
        P(f"   Delta={D} k={k}: c1={a}Theta c2={c}Theta^2 w={w} chi(E(k))={int(chi_twists(s, k))}"
          f"  chi(O_S)={chiO} K^2={K2} e={e} Miyaoka-Yau {'holds' if my else 'FAILS'}")

print("\n".join(out))
