"""p-adic heights and regulators from scratch (Mazur, Stein and Tate, "Computation of p-adic heights and log convergence",
Documenta Math. Extra Volume Coates (2006), read at source December 5): h_p(P) = (1/p) log_p(sigma(P)/d(P)) for P in E_1(Q_p) on
the identity component everywhere, h_p(mP) = m^2 h_p(P); sigma(z) has (log sigma)'' = -x - c in the formal logarithm z,
c = b2/12 - E2(E, omega)/12, omega the invariant differential; E2 by Kedlaya's algorithm on a short model, Frob^n(eta) = a w + b eta,
E2 = -12 a/b. Rationals are kept exactly to M p-adic places beside their p-power denominators."""
import sys
from fractions import Fraction as F

M = 70


def red(q, p):
    q = F(q)
    a, b = q.numerator, q.denominator
    e = 0
    while b % p == 0:
        b //= p; e += 1
    mod = p ** (M + e)
    return F(a * pow(b, -1, mod) % mod, p ** e) if a else F(0)


def vp(q, p):
    q = F(q)
    if q == 0:
        return 10 ** 9
    a, b, v = q.numerator, q.denominator, 0
    while a % p == 0:
        a //= p; v += 1
    while b % p == 0:
        b //= p; v -= 1
    return v


# ---------- polynomials (lists, low degree first) ----------
def padd(u, v):
    n = max(len(u), len(v)); return [(u[i] if i < len(u) else 0) + (v[i] if i < len(v) else 0) for i in range(n)]


def pmul(u, v, p):
    w = [F(0)] * (len(u) + len(v) - 1)
    for i, a in enumerate(u):
        if a:
            for j, b in enumerate(v):
                if b:
                    w[i + j] += a * b
    return [red(c, p) for c in w]


def pscale(u, c):
    return [c * a for a in u]


def pdivmod(u, q):  # q monic
    u = list(u); dq = len(q) - 1
    out = [F(0)] * max(len(u) - dq, 1)
    for i in range(len(u) - 1, dq - 1, -1):
        c = u[i]
        if c:
            out[i - dq] = c
            for j in range(dq + 1):
                u[i - dq + j] -= c * q[j]
    return out, u[:dq]


def pderiv(u):
    return [i * u[i] for i in range(1, len(u))] or [F(0)]


def binom_half(k):  # C(-1/2, k)
    c = F(1)
    for i in range(k):
        c *= F(-1, 2) - i
        c /= i + 1
    return c


def kedlaya_E2(A, B, p, nprec):
    """E2 of y^2 = x^3 + A x + B with omega = dx/(2y), via the Frobenius matrix on dx/y, x dx/y."""
    Q = [F(B), F(A), F(0), F(1)]
    Qp = pderiv(Q)
    # Bezout 1 = alpha Q + beta Q'
    # unknowns alpha0, alpha1, beta0, beta1, beta2; solve 5x5
    rows = []
    for deg in range(5):
        row = [F(0)] * 5
        # alpha0 * Q, alpha1 * x Q
        if deg < 4: row[0] += Q[deg]
        if 1 <= deg <= 4: row[1] += Q[deg - 1]
        for j in range(3):
            if 0 <= deg - j < len(Qp): row[2 + j] += Qp[deg - j]
        rows.append(row)
    rhs = [F(1), F(0), F(0), F(0), F(0)]
    # Gaussian elimination
    Mx = [r + [b] for r, b in zip(rows, rhs)]
    for c in range(5):
        piv = next(r for r in range(c, 5) if Mx[r][c] != 0)
        Mx[c], Mx[piv] = Mx[piv], Mx[c]
        for r in range(5):
            if r != c and Mx[r][c] != 0:
                f = Mx[r][c] / Mx[c][c]
                Mx[r] = [a - f * b for a, b in zip(Mx[r], Mx[c])]
    sol = [Mx[i][5] / Mx[i][i] for i in range(5)]
    alpha, beta = sol[:2], sol[2:]
    K = nprec + 6
    xp = [F(0)] * p + [F(1)]
    Qxp = padd(padd(pscale(pmul(pmul(xp, xp, p), xp, p), 1), pscale(xp, A)), [F(B)])
    Qpow = [F(1)]
    for _ in range(p):
        Qpow = pmul(Qpow, Q, p)
    Ex = padd(Qxp, pscale(Qpow, -1))
    images = []
    for i in (0, 1):
        terms = {}
        Ek = [F(1)]
        lead = [F(0)] * (p * (i + 1) - 1) + [F(1)]
        for k in range(K):
            s = (p - 1) // 2 + p * k
            num = pscale(pmul(lead, Ek, p), p * binom_half(k))
            terms[s] = padd(terms.get(s, [F(0)]), num)
            Ek = pmul(Ek, Ex, p)
        # reduce: N_s dx / y^(2s+1)
        for s in range(max(terms), 0, -1):
            Ns = terms.pop(s, None)
            if Ns is None:
                continue
            q, r = pdivmod(Ns, Q)
            r = r + [F(0)] * (3 - len(r))
            # r = U Q + V Q' with U = r alpha + gamma Q', V = (r beta) mod Q
            rb = pmul(r, beta, p)
            gamma, V = pdivmod(rb, Q)
            U = padd(pmul(r, alpha, p), pmul(gamma, Qp, p))
            add = padd(padd(q, U), pscale(pderiv(V), F(2, 2 * s - 1)))
            terms[s - 1] = [red(c, p) for c in padd(terms.get(s - 1, [F(0)]), add)]
        N0 = terms.get(0, [F(0)])
        # reduce x^m dx/y, m >= 2
        N0 = list(N0)
        for m in range(len(N0) - 1, 1, -1):
            c = N0[m]
            if c:
                k = m - 2
                # x^(k+2) = -[(k+1/2) A x^k + k B x^(k-1)]/(k+3/2)
                N0[m] = F(0)
                N0[k] += -c * (k + F(1, 2)) * A / (k + F(3, 2))
                if k >= 1:
                    N0[k - 1] += -c * k * B / (k + F(3, 2))
                N0[k] = red(N0[k], p)
                if k >= 1: N0[k - 1] = red(N0[k - 1], p)
        images.append((red(N0[0], p), red(N0[1] if len(N0) > 1 else 0, p)))
    # matrix: columns are images of w = dx/y and eta = x dx/y
    a11, a21 = images[0]; a12, a22 = images[1]
    vec = (F(0), F(1))
    for _ in range(nprec):
        vec = (red(a11 * vec[0] + a12 * vec[1], p), red(a21 * vec[0] + a22 * vec[1], p))
    a, b = vec
    return red(-12 * a / b, p), (a11, a12, a21, a22)


# ---------- curves ----------
class Curve:
    def __init__(self, a):
        self.a1, self.a2, self.a3, self.a4, self.a6 = [F(x) for x in a]
        a1, a2, a3, a4, a6 = self.a1, self.a2, self.a3, self.a4, self.a6
        self.b2 = a1 * a1 + 4 * a2; self.b4 = 2 * a4 + a1 * a3; self.b6 = a3 * a3 + 4 * a6
        self.c4 = self.b2 ** 2 - 24 * self.b4
        self.c6 = -self.b2 ** 3 + 36 * self.b2 * self.b4 - 216 * self.b6

    def neg(self, P):
        if P is None: return None
        x, y = P; return (x, -y - self.a1 * x - self.a3)

    def add(self, P, Q):
        if P is None: return Q
        if Q is None: return P
        a1, a2, a3, a4, a6 = self.a1, self.a2, self.a3, self.a4, self.a6
        x1, y1 = P; x2, y2 = Q
        if x1 == x2 and y1 + y2 + a1 * x2 + a3 == 0:
            return None
        if x1 == x2:
            l = (3 * x1 * x1 + 2 * a2 * x1 + a4 - a1 * y1) / (2 * y1 + a1 * x1 + a3)
        else:
            l = (y2 - y1) / (x2 - x1)
        nu = y1 - l * x1
        x3 = l * l + a1 * l - a2 - x1 - x2
        y3 = -(l + a1) * x3 - nu - a3
        return (x3, y3)

    def mul(self, n, P):
        R = None; Q = P
        while n:
            if n & 1: R = self.add(R, Q)
            Q = self.add(Q, Q); n >>= 1
        return R


def series_mul(u, v, n, p):
    w = [F(0)] * n
    for i in range(min(len(u), n)):
        if u[i]:
            for j in range(min(len(v), n - i)):
                if v[j]:
                    w[i + j] += u[i] * v[j]
    return [red(c, p) for c in w]


def series_inv(u, n, p):  # u[0] != 0
    w = [F(0)] * n; w[0] = 1 / u[0]
    for k in range(1, n):
        s = sum(u[j] * w[k - j] for j in range(1, min(k, len(u) - 1) + 1))
        w[k] = red(-s / u[0], p)
    return w


def sigma_series(E, e2, p, n):
    """sigma(t) = t * S(t) as a power series in t = -x/y for the model E, to n terms of S."""
    a1, a2, a3, a4, a6 = E.a1, E.a2, E.a3, E.a4, E.a6
    N = n + 8
    # w(t) = t^3 + a1 t w + a2 t^2 w + a3 w^2 + a4 t w^2 + a6 w^3, iterate
    w = [F(0)] * N; w[3] = F(1)
    for _ in range(N):
        w2 = series_mul(w, w, N, p); w3 = series_mul(w2, w, N, p)
        new = [F(0)] * N; new[3] += 1
        for i in range(N):
            if i + 1 < N: new[i + 1] += a1 * w[i] + a4 * w2[i]
            if i + 2 < N: new[i + 2] += a2 * w[i]
            new[i] += a3 * w2[i] + a6 * w3[i]
        new = [red(c, p) for c in new]
        if new == w: break
        w = new
    # w = t^3 (1 + ...): W = w / t^3
    W = w[3:] + [F(0)] * 3
    Winv = series_inv(W, N, p)
    # x = t / w = t^-2 * Winv ; y = -1/w = -t^-3 Winv
    # Laurent: represent x as t^-2 * X(t), X = Winv; y = t^-3 * Y(t), Y = -Winv
    X = Winv; Y = [-c for c in Winv]
    # omega = dx / (2y + a1 x + a3); dx/dt = d/dt (t^-2 X) = t^-3 (t X' - 2 X)
    dX = [(i) * X[i] for i in range(N)]  # t X'
    num = [dX[i] - 2 * X[i] for i in range(N)]            # times t^-3
    den = [2 * Y[i] for i in range(N)]                      # times t^-3
    for i in range(N):
        if i + 1 < N: den[i + 1] += a1 * X[i]               # a1 x = t^-2 X = t^-3 (t X)
    den[3] += a3 if N > 3 else 0                            # a3 = t^-3 * a3 t^3
    om = series_mul(num, series_inv(den, N, p), N, p)       # omega(t) = om(t) dt, om[0] = 1
    # z(t) = integral of om
    z = [F(0)] + [red(om[i] / (i + 1), p) for i in range(N - 1)]   # z = t (1 + ...)
    Z = z[1:] + [F(0)]                                      # z = t Z
    Zinv2 = series_inv(series_mul(Z, Z, N, p), N, p)        # 1/z^2 = t^-2 Zinv2
    c = E.b2 / 12 - e2 / 12
    # f = 1/z^2 - x - c ... (log(sigma/z))'' = 1/z^2 - x - c in z
    fL = [Zinv2[i] - X[i] for i in range(N)]                 # times t^-2: must vanish at t^0, t^1 coefficients
    assert fL[0] == 0 and fL[1] == 0, (fL[0], fL[1])
    f = fL[2:] + [F(0), F(0)]
    f[0] -= c
    f = [red(v, p) for v in f]
    # F1 = int f dz = int f om dt ; F2 = int F1 om dt
    g = series_mul(f, om, N, p)
    F1 = [F(0)] + [red(g[i] / (i + 1), p) for i in range(N - 1)]
    g2 = series_mul(F1, om, N, p)
    F2 = [F(0)] + [red(g2[i] / (i + 1), p) for i in range(N - 1)]
    # exp(F2), F2 = O(t^2)
    ex = [F(0)] * N; ex[0] = F(1)
    dF2 = [i * F2[i] for i in range(N)]
    # e' = F2' e  -> k e_k = sum_j j F2_j e_(k-j)
    for k in range(1, N):
        ex[k] = red(sum(dF2[j] * ex[k - j] for j in range(1, k + 1)) / k, p)
    S = series_mul(Z, ex, N, p)                            # sigma = z exp(F2) = t * Z * ex
    return S[:n]


def log_p(u, p, prec):
    """p-adic log with log_p(p) = 0, for u in Q^x."""
    u = F(u)
    v = vp(u, p)
    w = u / F(p) ** v
    wq = red(w ** (p - 1), p)    # = 1 + p(...)
    y = red(wq - 1, p)
    s = F(0); yk = F(1)
    for k in range(1, prec * 3 + 10):
        yk = red(yk * y, p)
        if vp(yk, p) - (k.bit_length() * 0) > prec + 12 and vp(yk / k, p) > prec + 12:
            break
        s += (-1) ** (k + 1) * yk / k
    return red(s / (p - 1), p)


def order_mod_p(E, P, p):
    # brute force: smallest m with m P reducing to O mod p (x has negative valuation)
    Q = P; m = 1
    while True:
        if Q is None or vp(Q[0], p) < 0:
            return m
        Q = E.add(Q, P); m += 1


def height(E, P, p, e2, prec, nser=40):
    m = order_mod_p(E, P, p)
    Q = E.mul(m, P)
    x, y = Q
    t = -x / y
    assert vp(t, p) >= 1
    den = x.denominator
    from math import isqrt
    d = isqrt(den); assert d * d == den
    S = sigma_series(E, e2, p, nser)
    sig = t * sum(S[k] * t ** k for k in range(nser))
    return red(log_p(sig / d, p, prec) / p / (m * m), p), m


def digits(q, p, n):
    q = F(q); v = vp(q, p)
    out = []
    u = red(q / F(p) ** v, p)
    a = u.numerator * pow(u.denominator, -1, p ** n) % p ** n
    for i in range(n):
        out.append(a % p); a //= p
    terms = [f"{c}*{p}^{v + i}" for i, c in enumerate(out) if c]
    return " + ".join(terms) + f" + O({p}^{v + n})"


def short_E2(E, p, nprec):
    A = -27 * E.c4; B = -54 * E.c6
    e2s, mat = kedlaya_E2(A, B, p, nprec)
    return red(e2s / 36, p), mat     # omega = 6 omega_short, E2 weight 2


if __name__ == "__main__":
    prec = 8
    print("check: 37a1, P = (0, 0), p = 5; Mazur-Stein-Tate give h_5(P) = 2 + 4*5 + 5^2 + 2*5^3 + 2*5^4 + ...")
    E = Curve([0, 0, 1, -1, 0])
    e2, mat = short_E2(E, 5, 14)
    h, m = height(E, (F(0), F(0)), 5, e2, prec)
    print(f"  E2 = {digits(e2, 5, 8)}; m = {m}; h_5(P) = {digits(h, 5, 7)}")
    E = Curve([0, 1, 1, -2, 0])
    P1, P2 = (F(-1), F(1)), (F(0), F(0))
    for p, ref in [(5, "1 + 2*5 + 2*5^2 + 4*5^3 + 3*5^4 + 4*5^5 + 3*5^6 + O(5^7)"),
                   (7, "6 + 3*7^2 + 2*7^3 + 6*7^4 + 7^5 + 2*7^6 + O(7^7)")]:
        e2, mat = short_E2(E, p, 14)
        h1, m1 = height(E, P1, p, e2, prec)
        h2, m2 = height(E, P2, p, e2, prec)
        h12, m12 = height(E, E.add(P1, P2), p, e2, prec)
        pair = red((h12 - h1 - h2) / 2, p)
        reg = red(h1 * h2 - pair * pair, p)
        print(f"389a1, p = {p}: E2 = {digits(e2, p, 8)}")
        print(f"  h(P1) = {digits(h1, p, 7)} (m = {m1}); h(P2) = {digits(h2, p, 7)} (m = {m2}); "
              f"h(P1+P2) = {digits(h12, p, 7)} (m = {m12})")
        print(f"  det [[h(P1), <P1,P2>/2-form], ...] = {digits(reg, p, 7)}")
        print(f"  4 * that (pairing h(P+Q)-h(P)-h(Q)) = {digits(4 * reg, p, 7)}")
        print(f"  Mazur-Stein-Tate: {ref}")
