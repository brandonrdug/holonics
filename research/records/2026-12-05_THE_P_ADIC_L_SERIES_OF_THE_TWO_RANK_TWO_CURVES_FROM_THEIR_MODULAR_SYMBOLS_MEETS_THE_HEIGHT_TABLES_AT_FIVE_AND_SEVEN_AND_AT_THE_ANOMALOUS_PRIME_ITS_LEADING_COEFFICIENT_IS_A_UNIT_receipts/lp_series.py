"""p-adic L-series of the rank-two curves 389a1 and 433a1 from their plus modular symbols, against the p-adic BSD formula of
Mazur, Tate and Teitelbaum. Pure Python (fractions), no outside library.

1. Plus modular symbols from Manin symbols for Gamma0(N), N prime: (c:d) <-> g{0, oo} with bottom row (c, d); relations
   x + xS = 0, x + x tau + x tau^2 = 0, and the plus quotient x = x eta, eta = diag(-1, 1). T_p by Merel's matrices
   [[a,b],[c,d]], ad - bc = p, a > b >= 0, d > c >= 0. The curve's functional is the left eigenvector of T_2 for a_2, checked
   against T_3 ... T_13.
2. Scale fixed by period integrals: 2 pi i int_r^{i oo} f = eps_N S(-1/(N z1)) - S(gamma z1), S(z) = sum a_n e^{2 pi i n z}/n,
   gamma in Gamma0(N) with gamma(0) = r, two choices of z1 (eps_N = -1 for both curves: root number +1). [r]^+ is normalized so
   that [0]^+ = L(E,1)/Omega_E, i.e. [r]^+ Omega_E = -Re(2 pi i int_r^{i oo} f) = Re(2 pi i int_{i oo}^r f).
3. mu(a + p^n Z_p) = alpha^-n [a/p^n]^+ - alpha^-(n+1) [a/p^(n-1)]^+ (alpha the unit root), L_p(T) ~ sum over j < p^(n-1),
   b < p of mu(omega(b) (1+p)^j + p^n Z_p) (1+T)^j (Stein-Wuthrich's Riemann sum, gamma = 1 + p).
4. Prediction (MTT, Sha = c_v = tors = 1): T^2 coefficient = (1 - 1/alpha)^2 Reg_p / log_p(1+p)^2, Reg_p for the pairing
   h(P+Q) - h(P) - h(Q) with h = log_p(sigma/d) (Stein-Wuthrich's normalization); the record's receipts give Reg_p for
   h_MST = (1/p) log_p(sigma/d), which is p^2 times smaller in rank two.
"""
from fractions import Fraction as Fr
from math import comb, gcd
import cmath, math, time, sys

def legendre(a, p):
    a %= p
    return 0 if a == 0 else (1 if pow(a, (p - 1) // 2, p) == 1 else -1)

class Level:
    def __init__(self, N, A, omega):
        self.N, self.A, self.omega = N, A, omega
        self.build()

    def ap(self, p):
        a1, a2, a3, a4, a6 = self.A
        if p == 2:
            return 2 - sum(1 for x in range(2) for y in range(2)
                           if (y*y + a1*x*y + a3*y - x**3 - a2*x*x - a4*x - a6) % 2 == 0)
        # (2y + a1 x + a3)^2 = 4(x^3 + a2 x^2 + a4 x + a6) + (a1 x + a3)^2
        return p - sum(1 + legendre(4*(x**3 + a2*x*x + a4*x + a6) + (a1*x + a3)**2, p) for x in range(p))

    def an(self, nmax):
        N = self.N
        spf = list(range(nmax + 1))
        for i in range(2, int(nmax**0.5) + 1):
            if spf[i] == i:
                for j in range(i*i, nmax + 1, i):
                    if spf[j] == j: spf[j] = i
        a = [0] * (nmax + 1); a[1] = 1; apc = {}
        for n in range(2, nmax + 1):
            p = spf[n]; m = n; k = 0
            while m % p == 0: m //= p; k += 1
            if m == 1:
                if p not in apc: apc[p] = self.ap(p)
                a[n] = apc[p] if k == 1 else apc[p] * a[n // p] - (p * a[n // (p*p)] if N % p else 0)
            else:
                a[n] = a[n // m] * a[m]
        return a

    def idx(self, c, d):
        N = self.N; c %= N; d %= N
        return N if c == 0 else d * pow(c, -1, N) % N

    def sym(self, i):
        return (0, 1) if i == self.N else (1, i)

    def build(self):
        N = self.N; M = N + 1; idx, sym = self.idx, self.sym
        adj = [[] for _ in range(M)]
        for i in range(M):
            c, d = sym(i)
            for j, s in ((idx(-c, d), 1), (idx(d, -c), -1)):      # star: x = x*; S: x = -xS
                adj[i].append((j, s)); adj[j].append((i, s))
        root = [-1] * M; rs = [0] * M; dead = set()
        for s0 in range(M):
            if root[s0] != -1: continue
            root[s0] = s0; rs[s0] = 1; st = [s0]
            while st:
                u = st.pop()
                for v, s in adj[u]:
                    if root[v] == -1: root[v] = s0; rs[v] = s * rs[u]; st.append(v)
                    elif rs[v] != s * rs[u]: dead.add(s0)
        gens = sorted({root[i] for i in range(M) if root[i] not in dead})
        gpos = {g: k for k, g in enumerate(gens)}
        def vec2(i):
            return {} if root[i] in dead else {gpos[root[i]]: rs[i]}
        rows = []
        for i in range(M):
            c, d = sym(i); v = {}
            for j in (i, idx(d, -c - d), idx(-c - d, c)):
                for k, s in vec2(j).items(): v[k] = v.get(k, 0) + s
            v = {k: Fr(s) for k, s in v.items() if s}
            if v: rows.append(v)
        piv = rref(rows)
        free = [k for k in range(len(gens)) if k not in piv]
        fpos = {k: n for n, k in enumerate(free)}
        self.D = len(free); self.free = free; self.gens = gens
        cache = {}
        def coords(i):
            if i in cache: return cache[i]
            out = {}
            for k, s in vec2(i).items():
                part = {fpos[k]: Fr(1)} if k in fpos else {fpos[kk]: -val for kk, val in piv[k].items() if kk != k}
                for kk, val in part.items(): out[kk] = out.get(kk, 0) + s * val
            cache[i] = {k: v for k, v in out.items() if v}
            return cache[i]
        self.coords = coords

    def hecke(self, p):
        H = [(a, b, c, d) for a in range(1, p + 1) for b in range(a) for d in range(1, p + 1) for c in range(d) if a*d - b*c == p]
        cols = []
        for k in self.free:
            c, d = self.sym(self.gens[k]); out = {}
            for (a, b, cc, dd) in H:
                for kk, val in self.coords(self.idx(c*a + d*cc, c*b + d*dd)).items(): out[kk] = out.get(kk, 0) + val
            cols.append(out)
        return cols

    def eigenfunctional(self):
        a2 = self.ap(2)
        T2 = self.hecke(2)
        rowsT = []
        for m in range(self.D):
            r = {k: Fr(v) for k, v in T2[m].items()}; r[m] = r.get(m, 0) - a2
            rowsT.append({k: v for k, v in r.items() if v})
        piv = rref(rowsT)
        freev = [k for k in range(self.D) if k not in piv]
        assert len(freev) == 1, f"eigenspace of dimension {len(freev)}"
        phi = [Fr(0)] * self.D; phi[freev[0]] = Fr(1)
        for k, row in piv.items(): phi[k] = -row.get(freev[0], Fr(0))
        checks = []
        for p in (3, 5, 7, 11, 13):
            if self.N % p == 0: continue
            Tp = self.hecke(p); app = self.ap(p)
            checks.append((p, app, all(sum(phi[k] * v for k, v in Tp[m].items()) == app * phi[m] for m in range(self.D))))
        self.phi = phi
        self._ps = {}; self._ms = {}
        return checks

    def phi_sym(self, i):
        if i not in self._ps: self._ps[i] = sum(self.phi[k] * v for k, v in self.coords(i).items())
        return self._ps[i]

    def path(self, a, m):            # {0, a/m} as Manin symbols (continued fraction convergents)
        ps, qs = [0, 1], [1, 0]; x, y = a, m; out = [self.N]; k = 0
        while y:
            t, r = divmod(x, y); x, y = y, r
            pk, qk = t * ps[-1] + ps[-2], t * qs[-1] + qs[-2]
            out.append(self.idx((-1 if (k - 1) % 2 else 1) * qk, qs[-1]))
            ps.append(pk); qs.append(qk); k += 1
        return out

    def phi_rinf(self, a, m):        # phi({a/m, oo}) = phi({0, oo}) - phi({0, a/m})
        return self.phi_sym(self.N) - sum(self.phi_sym(i) for i in self.path(a, m))

    def normalize(self, amax=4000):
        self.a = self.an(amax); N = self.N
        def S(z):
            q = cmath.exp(2j * math.pi * z); s = 0; qn = 1
            for n in range(1, amax + 1):
                qn *= q
                if abs(qn) < 1e-18: break
                s += self.a[n] * qn / n
            return s
        def integral(x, m, scale):
            # alpha*m - x*N*kappa = 1
            def eg(u, v):
                if v == 0: return (u, 1, 0)
                g, s, t = eg(v, u % v); return (g, t, s - (u // v) * t)
            g, u, v = eg(m, x * N); al, ka = u, -v
            if ka == 0: al += x * N; ka += m
            z1 = complex(-m / (N * ka), scale * m / (N ** 1.5 * ka * ka))
            return -S(-1 / (N * z1)) - S((al * z1 + x) / (N * ka * z1 + m))      # eps_N = -1
        rows = []
        for (x, m) in [(1, 5), (2, 5), (3, 7), (1, 11), (4, 13), (5, 17), (2, 19)]:
            if m % N == 0: continue
            v1, v2 = integral(x, m, 1.0), integral(x, m, 0.5)
            ph = self.phi_rinf(x, m)
            rows.append((x, m, v1, v2, ph))
        # [r]^+ = -Re(v)/Omega = c * phi; find c from the largest |phi|
        best = max(rows, key=lambda r: abs(r[4]))
        c = -best[2].real / self.omega / float(best[4])
        cfrac = Fr(c).limit_denominator(48)
        self.scale = cfrac
        return rows, c, cfrac

    def msymb(self, x, m):           # [x/m]^+, exact
        g = gcd(x, m); x //= g; m //= g; x %= m
        key = (x, m)
        if key not in self._ms: self._ms[key] = self.scale * self.phi_rinf(x, m)
        return self._ms[key]

def rref(rows):
    piv = {}
    for v in rows:
        v = dict(v)
        while True:
            cs = [k for k in v if k in piv]
            if not cs: break
            k = cs[0]; f = v[k]
            for kk, val in piv[k].items():
                v[kk] = v.get(kk, 0) - f * val
                if v[kk] == 0: del v[kk]
        if not v: continue
        k = min(v); f = v[k]; v = {kk: val / f for kk, val in v.items()}
        for pk in piv:
            if k in piv[pk]:
                g = piv[pk][k]
                for kk, val in v.items():
                    piv[pk][kk] = piv[pk].get(kk, 0) - g * val
                    if piv[pk][kk] == 0: del piv[pk][kk]
        piv[k] = v
    return piv

def vp(x, p, M):
    x %= p ** M
    if x == 0: return M
    v = 0
    while x % p == 0: x //= p; v += 1
    return v

def dg(u, v, p, k):
    ds = []
    for _ in range(k): ds.append(u % p); u //= p
    return " + ".join(f"{d}*{p}^{v+i}" for i, d in enumerate(ds) if d) + f" + O({p}^{v+k})"

def lseries(L, p, nmax, reg_mst, M=40):
    """Returns the T^0..T^3 coefficients at each level and the comparison with MTT."""
    PM = p ** M; apv = L.ap(p)
    al = apv % p
    for _ in range(80):
        al = (al - (al*al - apv*al + p) * pow(2*al - apv, -1, PM)) % PM
    assert (al*al - apv*al + p) % PM == 0 and al % p
    ainv = pow(al, -1, PM)
    teich = {b: pow(b, p ** M, PM) for b in range(1, p)}
    fr = lambda q: q.numerator * pow(q.denominator, -1, PM) % PM
    lines = []
    for n in range(2, nmax + 1):
        coeff = [0] * 4; gj = 1; pn, pn1 = p ** n, p ** (n - 1)
        an_, an1 = pow(ainv, n, PM), pow(ainv, n + 1, PM)
        for j in range(pn1):
            s = 0
            for b in range(1, p):
                aa = teich[b] * gj
                s += fr(L.msymb(aa % pn, pn)) * an_ - fr(L.msymb(aa % pn1, pn1)) * an1
            s %= PM
            for k in range(4): coeff[k] = (coeff[k] + s * comb(j, k)) % PM
            gj = gj * (1 + p) % PM
        lines.append((n, coeff))
    eps = (1 - ainv) ** 2 % PM
    lg = Fr(0)
    for k in range(1, 3 * M): lg += Fr((-1) ** (k + 1) * p ** k, k)
    lgu = fr(lg / p)
    return lines, al, eps, lgu, apv

def report(name, L, p, nmax, reg_mst_digits, reg_val):
    M = 40; PM = p ** M
    lines, al, eps, lgu, apv = lseries(L, p, nmax, None, M)
    print(f"{name}, p = {p}: a_p = {apv}; alpha = {dg(al, 0, p, 7)}; eps_p = (1 - 1/alpha)^2 = "
          f"{dg(eps // p**vp(eps, p, M), vp(eps, p, M), p, 7)}")
    for n, c in lines:
        print(f"  level {n}: " + "; ".join(
            f"T^{k}: " + ("0" if vp(x, p, M) >= M else f"v = {vp(x, p, M)}, {dg(x // p**vp(x, p, M), vp(x, p, M), p, 6)}")
            for k, x in enumerate(c)))
    c2 = lines[-1][1][2]; v2 = vp(c2, p, M)
    reg = sum(d * p ** i for i, d in enumerate(reg_mst_digits))
    # MTT: c2 * log_p(1+p)^2 = eps * Reg_SW, Reg_SW = p^2 * Reg_MST (rank two) ; log_p(1+p) = p * lgu
    # ratio = c2 * p^2 lgu^2 / (eps * p^2 * p^reg_val * reg_unit)
    ev = vp(eps, p, M); eu = eps // p ** ev
    ratio_v = v2 + 2 - (ev + 2 + reg_val)
    ratio_u = (c2 // p ** v2) * lgu * lgu % PM * pow(eu * reg % PM, -1, PM) % PM
    prec = len(reg_mst_digits)
    print(f"  T^2 coefficient * log_p(1+p)^2 / (eps_p * Reg_p) = p^{ratio_v} * ({dg(ratio_u, 0, p, prec)})"
          f"{'  = 1 to the precision of Reg_p' if ratio_v == 0 and (ratio_u - 1) % p ** prec == 0 else ''}")

if __name__ == "__main__":
    t0 = time.time()
    curves = [("389a1", 389, [0, 1, 1, -2, 0], 4.980425121710,
               {5: ([1, 2, 2, 4, 3, 4, 3], 0), 7: ([6, 0, 3, 2, 6, 1, 2], 0)}),
              ("433a1", 433, [1, 0, 0, 0, 1], 4.214710192998,
               {5: ([2, 1, 0, 3, 0, 3, 1], -2), 7: ([6, 2, 3, 1, 0, 3, 4], 0)})]
    for name, N, A, omega, regs in curves:
        L = Level(N, A, omega)
        checks = L.eigenfunctional()
        print(f"{name}: plus quotient of dimension {L.D} (genus + 1); eigenfunctional of T_2 for a_2 = {L.ap(2)}; "
              + ", ".join(f"T_{p} gives a_{p} = {a}: {ok}" for p, a, ok in checks))
        rows, c, cfrac = L.normalize()
        for (x, m, v1, v2, ph) in rows:
            print(f"  r = {x}/{m}: 2 pi i int_r^(i oo) f = {v1.real:+.12f}{v1.imag:+.12f}i (second path {v2.real:+.12f}"
                  f"{v2.imag:+.12f}i); -Re/Omega_E = {-v1.real/omega:+.12f}; phi = {ph}")
        print(f"  scale [r]^+ = c * phi with c = {c:.12f} -> {cfrac}")
        for p, (digs, rv) in regs.items():
            report(name, L, p, 7 if p == 5 else 6, digs, rv)
    print(f"total {time.time() - t0:.1f} s")
