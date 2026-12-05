"""The Prym analogue of W2: S' = AP(C~) + AP(C~) in the Prym fourfold P of an etale double cover C~ -> C, g(C) = 5, g(C~) = 9.

Y = C~^(2) -> P, p + q -> AP(p) + AP(q), AP(p) = p - i(p). Intersection numbers are computed on C~ x C~ (pi : C~ x C~ -> Y
is the double cover branched along the diagonal) in the classes F1 = {pt} x C~, F2 = C~ x {pt}, Delta, Gamma (graph of i).
Exact integer and rational arithmetic only. Characters are vectors (s0..s4) in the basis Theta^j / j!.
"""
from fractions import Fraction as Q
import math

g = 9          # genus of C~
gC = 5         # genus of C = C~ / i

print("1. degree of AP*Xi from the trace of i on H^1(C~)")
fixed = 0                       # the cover is etale: i has no fixed point
tr_i = 2 - fixed                # Lefschetz: fixed = 1 - tr(i | H^1) + 1
deg_theta_J = Q(2 * (2 * g) - 2 * tr_i, 2)   # deg ((1 - i) u)* Theta_J = (1/2) tr((1 - i)'(1 - i)) = (1/2) tr(2 - 2i)
a = deg_theta_J / 2             # Theta_J restricted to P is 2 Xi
print(f"   tr(i | H^1) = {tr_i}; deg AP*Theta_J = {deg_theta_J}; deg AP*Xi = {a}")

print("2. intersection numbers on C~ x C~")
B = ["F1", "F2", "D", "G"]
gram = {("F1", "F1"): 0, ("F2", "F2"): 0, ("F1", "F2"): 1,
        ("F1", "D"): 1, ("F2", "D"): 1, ("F1", "G"): 1, ("F2", "G"): 1,
        ("D", "D"): 2 - 2 * g, ("G", "G"): 2 - 2 * g, ("D", "G"): fixed}
def dot(x, y):
    s = 0
    for i in B:
        for j in B:
            key = (i, j) if (i, j) in gram else (j, i)
            s += x.get(i, 0) * y.get(j, 0) * gram[key]
    return s
H = {"F1": a, "F2": a, "D": -1, "G": 1}            # pi* H: the mixed part is -(Delta - Gamma), the correspondence of 1 - i
K = {"F1": 2 * g - 2, "F2": 2 * g - 2, "D": -1}    # pi* K_Y = K_(C~ x C~) - Delta
G = {"G": 1}                                       # pi* Gamma = Gamma_i, Gamma = {p + i p} = C
HH, HG, KH, GG = dot(H, H) / 2, dot(H, G), dot(K, H) / 2, Q(dot(G, G), 2)
print(f"   on Y: H^2 = {HH}, H.Gamma = {HG} (contracted), K.H = {KH}, Gamma^2 = {GG}")
w = HH / 12                                        # H^2 = Xi^2 . [S'] = 12 w for a birational image
kappa = KH / 24
chi = (g - 1) * (g - 2) // 2
print(f"   w = {w}, kappa = {kappa}, chi(O_Y) = {chi}, q(Y) = {g}")
print(f"   K_Y.Gamma = {dot(K, G) // 2} = 2 g(C) - 2 - Gamma^2 = {2 * gC - 2 - GG}")

# Calibration: the same machinery on W2 of a Jacobian of genus four, pi* Theta = 4(F1 + F2) - (Delta - F1 - F2), no Gamma.
gram4 = dict(gram); gram4[("D", "D")] = 2 - 2 * 4
def dot4(x, y):
    return sum(x.get(i, 0) * y.get(j, 0) * gram4[(i, j) if (i, j) in gram4 else (j, i)] for i in B for j in B)
Hj = {"F1": 5, "F2": 5, "D": -1}; Kj = {"F1": 6, "F2": 6, "D": -1}
wj, kj, cj = Q(dot4(Hj, Hj), 24), Q(dot4(Kj, Hj), 48), 3
print(f"   calibration, W2 of genus 4: w = {wj}, kappa = {kj}, chi = {cj}; ch(I) = (1, 0, {-wj}, {3 * kj}, {-cj}) on (x + 1)^2: "
      f"{-cj == -2 * (3 * kj) - 1 * (-wj)}")

print("3. the character of R phi_* O_Y, twice")
RPhi = (Q(0), Q(0), w, -3 * kappa, Q(chi))          # GRR: [S'] - phi_*(K_Y)/2 + chi pt
def fourier(s):
    return tuple((-1) ** j * s[4 - j] for j in range(5))
# V = FM(O_C~) has ch = 8 + 2 Theta (the Abel-Prym curve has class 2 Theta^3/6 and chi(O_C~) = -8); FM turns the Pontryagin
# square into the tensor square, and Y = C~^(2) takes the alternating part: ch(wedge^2 V) = (ch(V)^2 - psi^2 ch(V)) / 2.
chV = {0: Q(8), 1: Q(2)}                            # coefficients of Theta^k (not divided by k!)
sq = {0: chV[0] ** 2, 1: 2 * chV[0] * chV[1], 2: chV[1] ** 2}
psi2 = {0: chV[0], 1: 2 * chV[1]}
wedge2 = {k: (sq.get(k, 0) - psi2.get(k, 0)) / 2 for k in range(3)}
wedge2_basis = (wedge2[0], wedge2[1], 2 * wedge2[2], Q(0), Q(0))    # Theta^2 = 2 * Theta^2 / 2!
print(f"   by Grothendieck-Riemann-Roch: {tuple(map(str, RPhi))}")
print(f"   ch(wedge^2 V) = {tuple(map(str, wedge2_basis))}, transformed back: {tuple(map(str, fourier(wedge2_basis)))}"
      f"  (agree: {fourier(wedge2_basis) == RPhi})")

print("4. R^1 phi_* O_Y: Gamma = C with normal bundle T_C (x) eta, so H^1(O_nGamma) = H^1(O_C) for every n")
length = gC
phi0 = (RPhi[0], RPhi[1], RPhi[2], RPhi[3], RPhi[4] + length)
E = tuple((1 if j == 0 else 0) - phi0[j] for j in range(5))
def secant(s):
    s0, s1, s2, s3, s4 = s
    T = Q(s2 * s1 - s3 * s0, s1 * s1 - s2 * s0)
    N = (T * s1 - s2) / s0
    return T, N, s3 == T * s2 - N * s1 and s4 == T * s3 - N * s2
T, N, ok = secant(E)
print(f"   ch(phi_* O_Y) = {tuple(map(str, phi0))}; ch[O_P -> phi_* O_Y] = {tuple(map(str, E))}")
print(f"   on the secant: {ok}; T = {T}, N = {N}, T^2 - 4N = {T * T - 4 * N}  (2x^2 + 7x + 8, field Q(sqrt -15))")
print(f"   single-surface candidate: chi = 9 kappa^2 / w - w^2 = {9 * kappa ** 2 / w - w ** 2}; window w^2 <= chi < 3 w^2: "
      f"{w ** 2} <= {phi0[4]} < {3 * w ** 2}")
Twrong, Nwrong, okwrong = secant(tuple((1 if j == 0 else 0) - RPhi[j] for j in range(5)))
print(f"   without the five points (the ideal of R phi_* O_Y) on the secant: {okwrong}")
for n_len in (gC + 1,):
    alt = tuple((1 if j == 0 else 0) - (RPhi[j] + (n_len if j == 4 else 0)) for j in range(5))
    print(f"   with {n_len} points instead (normal bundle T_C without eta): on the secant: {secant(alt)[2]}")

print("5. the same surface carries the class of the rank-five object's transform")
# FM(i_* O_S(2X)) on Beauville's degree-seven surface has the class [S] = 2 Theta^2 = (0, 0, 4, 0, 0); a sheaf phi_* L on Y with
# that character needs c1(L).H = K_Y.H / 2 and chi(L) = 0 (after its own R^1 term).
print(f"   needed: c1(L).H = {KH / 2}, chi = 0; then e^Theta - [S'] + 4 pt = (1, 1, -3, 1, 5), twisted by -Theta (1, 0, -4, 12, -20)")
