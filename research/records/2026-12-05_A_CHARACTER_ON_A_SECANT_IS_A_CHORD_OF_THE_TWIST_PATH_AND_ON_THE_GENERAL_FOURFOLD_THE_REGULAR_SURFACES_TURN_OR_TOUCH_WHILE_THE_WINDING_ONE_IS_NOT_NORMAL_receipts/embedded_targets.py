"""Numbers an embedded smooth surface must have for its ideal to lie on a complex chord of the twist path.

On a principally polarized abelian fourfold, [S] = w Theta^2/2, [S]^2 = 6 w^2 = K^2 - e (trivial tangent bundle),
K^2 + e = 12 chi (Noether), ch(I_S) = (1, 0, -w, 3 kappa, -chi) with kappa = K.H/24, on the secant 9 kappa^2 = w (chi + w^2),
complex when chi < 3 w^2, Miyaoka-Yau gives chi >= w^2. K.H must be an integer of the parity of H^2 = 12 w (Wu: D^2 = K.D mod 2).
"""
from fractions import Fraction as F
from math import isqrt

print("w chi K2 e KH H2 T N disc  (T = -3 kappa / w, N = w, disc = T^2 - 4N)")
for w in range(1, 9):
    for chi in range(w * w, 3 * w * w):
        num = w * (chi + w * w)          # = 9 kappa^2 ; KH = 24 kappa => KH^2 = 64 num
        kh2 = 64 * num
        kh = isqrt(kh2)
        if kh * kh != kh2 or kh % 2:
            continue
        K2, e = 6 * chi + 3 * w * w, 6 * chi - 3 * w * w
        kappa = F(kh, 24)
        T, N = -3 * kappa / w, w
        print(w, chi, K2, e, kh, 12 * w, T, N, T * T - 4 * N)
