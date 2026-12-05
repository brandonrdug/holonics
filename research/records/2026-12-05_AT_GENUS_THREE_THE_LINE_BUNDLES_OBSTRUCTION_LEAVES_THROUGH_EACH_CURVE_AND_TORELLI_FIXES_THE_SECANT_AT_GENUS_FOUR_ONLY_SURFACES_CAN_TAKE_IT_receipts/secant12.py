"""Chern character of Markman's section 12 object on a principally polarized abelian fourfold, in the basis b_k = Theta^k/k!
(b_4 = [pt], Theta^4 = 24). n = (d+9)/2 surfaces Z_i = D_i cap D_(i+1) on a cycle of theta translates; adjacent surfaces meet in
the curves D_i cap D_(i+1) cap D_(i+2); pairs at distance 2 meet in 24 points that also lie on the curves (cancelled by the
consecutive triples); pairs at distance >= 3 meet in 24 isolated points; (d+9)(2d-1) of the isolated points are normalized.
Inclusion-exclusion holds because every local configuration is a monomial one. Prints the secant (T, N) read from the first two
recursions and checks the third, untwisted and after a twist by k Theta."""
from fractions import Fraction as Fr
from math import comb

def mul(x, y):  # product in the basis b_k: b_i * b_j = C(i+j, i) b_(i+j), truncated at degree 4
    z = [Fr(0)] * 5
    for i in range(5):
        for j in range(5 - i):
            z[i + j] += x[i] * y[j] * comb(i + j, i)
    return z

def expo(t):  # exp(t Theta) = sum t^k b_k
    return [Fr(t) ** k for k in range(5)]

one_minus_exp_neg = [Fr(0)] + [-(Fr(-1) ** k) for k in range(1, 5)]   # 1 - exp(-Theta)
chZi = mul(one_minus_exp_neg, one_minus_exp_neg)
chCi = mul(chZi, one_minus_exp_neg)
pt = [Fr(0)] * 4 + [Fr(1)]
for d in (3, 5, 7, 11, 15, 19):
    n = (d + 9) // 2
    isolated = 12 * n * (n - 5)
    assert isolated == (d + 9) * (3 * d - 3)
    normalized = (d + 9) * (2 * d - 1)
    chZ = [n * a - n * b - isolated * c for a, b, c in zip(chZi, chCi, pt)]
    chNu = [a + normalized * c for a, c in zip(chZ, pt)]
    G0 = [Fr(1) - chNu[0]] + [-c for c in chNu[1:]]
    for k in (0, 1, 3):
        s = mul(expo(k), G0)
        # s2 = T s1 - N s0, s3 = T s2 - N s1  -> solve; then test s4 = T s3 - N s2
        a11, a12, b1 = s[1], -s[0], s[2]
        a21, a22, b2 = s[2], -s[1], s[3]
        det = a11 * a22 - a12 * a21
        T = (b1 * a22 - a12 * b2) / det
        N = (a11 * b2 - b1 * a21) / det
        ok = s[4] == T * s[3] - N * s[2]
        print(f"d={d:2d} n={n:2d} twist {k}Theta: s={[str(x) for x in s]}  T={T} N={N}  third recursion holds: {ok}  "
              f"T^2-4N={T*T-4*N} (= -4d: {T*T-4*N == -4*d})")
# single complete-intersection surface and single W2 (ch(O_W2) = Theta^2/2 - Theta^3/3 + 3[pt], Markman Example 8.2.3)
for name, ch in (("one D_a cap D_b", chZi), ("one W_2", [Fr(0), Fr(0), Fr(1), Fr(-2), Fr(3)])):
    s = mul(expo(1), [Fr(1) - ch[0]] + [-c for c in ch[1:]])
    print(name, "twisted by Theta: s =", [str(x) for x in s])
