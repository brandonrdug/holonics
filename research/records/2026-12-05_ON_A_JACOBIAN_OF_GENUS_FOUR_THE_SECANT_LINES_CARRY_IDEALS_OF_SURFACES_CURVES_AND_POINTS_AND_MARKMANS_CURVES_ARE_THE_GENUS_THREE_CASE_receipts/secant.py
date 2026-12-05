"""Chern characters on a principally polarized Jacobian J(C) of genus g, in the basis b_j = Theta^j / j!, and the test for
lying on the secant line through exp(lam*Theta) and exp(conj(lam)*Theta), lam a root of X^2 - T X + N with T^2 < 4N.

Inputs (standard, cited from training): Poincare's formula [W_d] = Theta^(g-d)/(g-d)!; Grothendieck-Riemann-Roch on an
abelian variety (td = 1), ch(i_* O_W) = i_*(td W); Macdonald's c(T C^(2)) = (1+x)^(3-g) exp(-theta/(1+x)) with x^2 = 1,
x.theta = g, theta^2 = g(g-1) on C^(2), which embeds as W_2 for C non-hyperelliptic, g >= 3; x pushes to a translate of W_1 and
theta pulls back Theta."""
from fractions import Fraction as Fr
from math import comb, isqrt


def mul(u, v, g):
    w = [Fr(0)] * (g + 1)
    for i, a in enumerate(u):
        for l, b in enumerate(v):
            if i + l <= g:
                w[i + l] += comb(i + l, i) * a * b
    return w


def exp_theta(t, g):
    return [Fr(t) ** j for j in range(g + 1)]


def b(j, g):
    v = [Fr(0)] * (g + 1); v[j] = Fr(1); return v


def ch_point(g):
    return b(g, g)


def ch_curve(g):  # W_1 = C: i_*(1 + (1-g) pt_C) = [C] + (1-g) pt
    v = b(g - 1, g); v[g] += 1 - g; return v


def ch_surface(g):  # W_2 = C^(2)
    a = 3 - g
    c1_x, c1_th = a, -1                      # c1 = a x - theta
    c2 = Fr(a * (a - 1), 2) * 1 + (1 - a) * g + Fr(g * (g - 1), 2)
    c1sq = c1_x ** 2 * 1 + 2 * c1_x * c1_th * g + c1_th ** 2 * g * (g - 1)
    chi = (c1sq + c2) / 12
    assert chi == 1 - g + Fr(g * (g - 1), 2)  # Noether against chi(O_{C^(2)}) = 1 - q + p_g
    # i_* x = b_(g-1), i_* theta = (g-1) b_(g-1)
    v = b(g - 2, g)
    v[g - 1] += Fr(c1_x + c1_th * (g - 1), 2)
    v[g] += chi
    return v


def on_secant(s):
    """Return (T, N) if s_(j+2) = T s_(j+1) - N s_j for all j with T^2 < 4N, else None. s_0 = s_1 = 1 assumed nonzero."""
    g = len(s) - 1
    # solve from j = 0, 1 (needs the 2x2 system nondegenerate)
    a11, a12, r1 = s[1], -s[0], s[2]
    a21, a22, r2 = s[2], -s[1], s[3] if g >= 3 else None
    if g < 3:
        return None
    det = a11 * a22 - a12 * a21
    if det == 0:
        return None
    T = (r1 * a22 - a12 * r2) / det
    N = (a11 * r2 - r1 * a21) / det
    for j in range(g - 1):
        if s[j + 2] != T * s[j + 1] - N * s[j]:
            return None
    if T * T >= 4 * N:
        return None
    return T, N


def field(T, N):
    D = T * T - 4 * N  # negative rational; K = Q(sqrt(D))
    num, den = D.numerator * D.denominator, 1
    m = -num
    f = 1
    for p in range(2, isqrt(m) + 1):
        while m % (p * p) == 0:
            m //= p * p
    return f"Q(sqrt(-{m}))" if m != 1 else "Q(i)"


print("e^Theta * ch(O_W) in the basis Theta^j/j!, genus 3 to 8:")
for g in range(3, 9):
    e = exp_theta(1, g)
    rows = {"point": mul(e, ch_point(g), g), "curve": mul(e, ch_curve(g), g), "surface": mul(e, ch_surface(g), g)}
    expect = {"point": [0] * g + [1], "curve": [0] * (g - 1) + [1, 1], "surface": [0] * (g - 2) + [1, 1, 1]}
    ok = all([int(x) for x in rows[k]] == expect[k] and all(x.denominator == 1 for x in rows[k]) for k in rows)
    print(f"  g = {g}: point {[int(x) for x in rows['point']]}, curve {[int(x) for x in rows['curve']]}, "
          f"surface {[int(x) for x in rows['surface']]}  pattern holds: {ok}")

print()
print("g = 3: ideal of m translates of C plus k points, twisted by Theta:")
g = 3
for m in range(1, 8):
    for k in range(0, 8):
        s = [1, 1, 1 - m, 1 - m - k]
        r = on_secant([Fr(x) for x in s])
        if r:
            T, N = r
            print(f"  m = {m}, k = {k}: ch = {s}, T = {T}, N = {N}, K = {field(T, N)}")

print()
print("g = 4: ideal of p2 translates of W_2, p1 of C, p0 points, twisted by Theta "
      "(two generic translates of W_2 meet in (Theta^2/2)^2 = 6 points, counted back):")
g = 4
sols = []
for p2 in range(0, 4):
    for p1 in range(0, 40):
        for p0 in range(0, 400):
            s = [1, 1, 1 - p2, 1 - p2 - p1, 1 - p2 - p1 - p0 + 6 * comb(p2, 2)]
            r = on_secant([Fr(x) for x in s])
            if r:
                sols.append((p2 + p1 + p0, p2, p1, p0, s, r))
for tot, p2, p1, p0, s, (T, N) in sorted(sols)[:25]:
    print(f"  surfaces {p2}, curves {p1}, points {p0}: ch = {s}, T = {T}, N = {N}, K = {field(T, N)}")
print(f"  ({len(sols)} solutions with p2 <= 3, p1 < 40, p0 < 400)")
