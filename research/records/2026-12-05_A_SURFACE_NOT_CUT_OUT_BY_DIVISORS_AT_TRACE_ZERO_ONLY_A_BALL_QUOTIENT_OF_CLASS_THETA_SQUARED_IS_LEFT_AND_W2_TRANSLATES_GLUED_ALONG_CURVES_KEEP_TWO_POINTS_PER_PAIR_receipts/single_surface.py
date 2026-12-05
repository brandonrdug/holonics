"""One piece that is not cut out by divisors: what a smooth surface must be to put I_S(Theta) on a complex secant, and the
arrangements of W2 translates glued along Abel-Jacobi curves (exact arithmetic).

A smooth surface S in a principally polarized abelian fourfold (X, Theta) with [S] = w Theta^2/2 (on a general one every surface
has such a class) and i_*K_S = kappa Theta^3, so K.H = 24 kappa with H = Theta|_S and H^2 = 12 w. GRR on X (trivial Todd class):
ch(O_S) = [S] - i_*K_S / 2 + chi(O_S) [pt], so in the basis Theta^j / j!
    ch(I_S(Theta)) = (1, 1, 1 - w, 1 - 3w + 3 kappa, 1 - 6w + 12 kappa - chi).
The first two rows give T = 2 - 3 kappa / w, N = 1 + w - 3 kappa / w; the third fixes chi. Surface facts: K_S = det N_S with N_S a
quotient of O^4, so K_S is nef; double point formula [S]^2 = c2(N_S) = K^2 - e, so K^2 - e = 6 w^2; Noether K^2 + e = 12 chi;
Hodge index (K.H)^2 >= K^2 H^2; K.H + H^2 even; for K^2 > 0 the surface is minimal of general type: chi >= 1 and
Bogomolov-Miyaoka-Yau K^2 <= 9 chi.
"""
from fractions import Fraction as Fr

def secant_of(w, kappa):
    T = 2 - Fr(3) * kappa / w; N = 1 + w - Fr(3) * kappa / w
    s = [Fr(1), Fr(1), Fr(1 - w), 1 - 3 * w + 3 * kappa]
    assert s[2] == T * s[1] - N * s[0] and s[3] == T * s[2] - N * s[1]
    s4 = T * s[3] - N * s[2]
    chi = 1 - 6 * w + 12 * kappa - s4
    return T, N, chi

print("1. calibrations")
for name, w, kappa, chi_known in [("W2 (C^(2), genus 4)", 1, Fr(2, 3), 3), ("Theta_a cap Theta_b", 2, Fr(2), 14)]:
    T, N, chi = secant_of(w, kappa)
    print(f"   {name}: w = {w}, K.H = {24 * kappa}: T = {T}, N = {N}, chi on the secant = {chi} (known {chi_known})")

print("2. mu = 0 in the twist by Theta (T = 0): kappa = 2w/3, chi = 4w - w^2, K^2 = 6 chi + 3 w^2 = 24w - 3w^2")
for w in range(1, 6):
    chi = 4 * w - w * w; K2 = 6 * chi + 3 * w * w
    print(f"   w = {w}: N = {w - 1}, chi = {chi}, K^2 = {K2}, 9 chi = {9 * chi}: BMY {'holds' if K2 <= 9 * chi else 'fails'}"
          f"{' (equality: a ball quotient)' if K2 == 9 * chi else ''}")

print("3. every (w, K.H) up to w = 10 on a complex secant that passes the surface facts")
for w in range(1, 11):
    for KH in range(0, 24 * 4 * w + 1):
        if (KH + 12 * w) % 2: continue
        kappa = Fr(KH, 24); T, N, chi = secant_of(w, kappa)
        if chi.denominator != 1 or T * T - 4 * N >= 0: continue
        K2 = 6 * chi + 3 * w * w; e = 6 * chi - 3 * w * w
        if KH * KH < K2 * 12 * w or K2 <= 0 or chi < 1 or K2 > 9 * chi: continue
        print(f"   w = {w:2d}, K.H = {KH:4d}: T = {T}, N = {N}, T^2 - 4N = {T * T - 4 * N}; chi = {chi}, K^2 = {K2}, e = {e}")

print("4. W2 translates glued along Abel-Jacobi curves (no isolated point left), untwisted: ch(O_W2) = (0,0,1,-2,3), ch(O_C) = (0,0,0,1,-3)")
for m in range(1, 8):
    chain = [Fr(1), Fr(0), Fr(-m), Fr(3 * m - 1), Fr(-6 * m + 3)]
    cyc = [Fr(1), Fr(0), Fr(-m), Fr(3 * m), Fr(-6 * m)]
    for name, s in (("chain", chain), ("cycle", cyc)):
        N = -s[2]; T = s[3] / s[2]; on = s[4] == T * s[3] - N * s[2]
        if on or name == "cycle" and m <= 4:
            print(f"   {name} of {m}: s = {[str(x) for x in s]}, T = {T}, N = {N}, on the secant: {on}, T^2 - 4N = {T * T - 4 * N}")
print("   chain of m: on the secant iff (m - 1)^3 = 0; cycle of m: iff m^2 = 3m, so m = 3: x^2 + 3x + 3 over Q(sqrt -3)")

print("5. W2 and W2 + (p - q) meet along Gamma = C + p; the excess intersection along Gamma, genus g = 4")
g = 4
x2, xd, d2 = 1, 1, 1 - g                    # on C^(2): x = class of C_p, delta = half the diagonal (cited: ACGH)
K_x = (2 * g - 2) * x2 - xd                  # K_(C^(2)) = (2g - 2) x - delta, so K.x = 2g - 3
K2 = (2 * g - 2) ** 2 * x2 - 2 * (2 * g - 2) * xd + d2
print(f"   K.x = {K_x}, K^2 = {K2} = (g - 1)(4g - 9) = {(g - 1) * (4 * g - 9)}")
c1_sum = -K_x - K_x - (2 - 2 * g)            # c1(T_S1|Gamma + T_S2|Gamma) = -K1.Gamma - K2.Gamma - c1(T_Gamma)
excess = 0 - c1_sum                          # c1 of E = T_X|Gamma / (T_S1 + T_S2), T_X trivial
total = 6                                    # [W2]^2 = Theta^4 / 4 = 6
print(f"   excess bundle degree {excess}; [W2]^2 = {total}; residual intersection of degree {total - excess} besides the curve")

print("6. the window (the Fable thread's form): chi * w = 9 kappa^2 - w^3, BMY is w^2 <= chi, complex is chi < 3 w^2,")
print("   K.H = 24 kappa = 8 m with m^2 = w (chi + w^2); Hodge index 2 kappa^2 <= w^3, equality K ~ Theta gives T^2 - 4N = w/2")
from math import isqrt
lst = []
for w in range(1, 9):
    for chi in range(w * w, 3 * w * w):
        m2 = w * (chi + w * w)
        if isqrt(m2) ** 2 == m2:
            m = isqrt(m2); kappa = Fr(m, 3); T, N, c = secant_of(w, kappa); assert c == chi
            if (8 * m + 12 * w) % 2 == 0 and T * T - 4 * N < 0:
                lst.append((w, chi)); print(f"   (w, chi) = ({w}, {chi}): K.H = {8 * m}, T = {T}, N = {N}, T^2 - 4N = {T * T - 4 * N}")
print("   Krämer's Theta cap Theta_x (arXiv 1309.4739): chi = 14, K^2 = 96, e = 72, K = 2 theta; here: K^2 = 6*14 + 3*4 =",
      6 * 14 + 12, ", e = 6*14 - 12 =", 6 * 14 - 12, "; Hodge equality 2 kappa^2 = 8 = w^3: real, T^2 - 4N =", secant_of(2, Fr(2))[0] ** 2 - 4 * secant_of(2, Fr(2))[1])
