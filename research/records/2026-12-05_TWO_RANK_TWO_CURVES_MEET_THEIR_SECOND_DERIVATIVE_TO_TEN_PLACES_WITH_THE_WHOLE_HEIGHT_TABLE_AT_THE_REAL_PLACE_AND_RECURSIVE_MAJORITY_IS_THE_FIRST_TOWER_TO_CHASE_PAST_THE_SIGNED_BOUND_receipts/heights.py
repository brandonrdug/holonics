"""Rank-two curves 389a1 and 433a1: the height table place by place against L''(1).

Pure Python (fractions, math). Cremona's normalization of the canonical height (h-hat ~ log H(x)).
Local heights in the model's own normalization (no Delta term): at infinity by Tate's series in a model
translated so that every real point has x >= 1; at a prime p, max(0, log|x|_p) (both curves have prime
discriminant, so every rational point reduces to a nonsingular point at the bad prime as well).
"""
from fractions import Fraction as Fr
import math, sys

class Curve:
    def __init__(self, name, a):
        self.name = name
        self.a1, self.a2, self.a3, self.a4, self.a6 = a
        a1, a2, a3, a4, a6 = a
        self.b2 = a1*a1 + 4*a2
        self.b4 = 2*a4 + a1*a3
        self.b6 = a3*a3 + 4*a6
        self.b8 = a1*a1*a6 + 4*a2*a6 - a1*a3*a4 + a2*a3*a3 - a4*a4
        b2, b4, b6, b8 = self.b2, self.b4, self.b6, self.b8
        self.disc = -b2*b2*b8 - 8*b4**3 - 27*b6*b6 + 9*b2*b4*b6

    def on(self, P):
        x, y = P
        return y*y + self.a1*x*y + self.a3*y == x**3 + self.a2*x*x + self.a4*x + self.a6

    def neg(self, P):
        if P is None: return None
        x, y = P
        return (x, -y - self.a1*x - self.a3)

    def add(self, P, Q):
        if P is None: return Q
        if Q is None: return P
        x1, y1 = P; x2, y2 = Q
        if x1 == x2:
            if y1 + y2 + self.a1*x2 + self.a3 == 0: return None
            lam = (3*x1*x1 + 2*self.a2*x1 + self.a4 - self.a1*y1) / (2*y1 + self.a1*x1 + self.a3)
        else:
            lam = (y2 - y1) / (x2 - x1)
        nu = y1 - lam*x1
        x3 = lam*lam + self.a1*lam - self.a2 - x1 - x2
        y3 = -(lam + self.a1)*x3 - nu - self.a3
        return (x3, y3)

    def mul(self, n, P):
        R = None; Q = P
        if n < 0: n = -n; Q = self.neg(P)
        while n:
            if n & 1: R = self.add(R, Q)
            Q = self.add(Q, Q); n >>= 1
        return R

    def cubic_roots(self):
        # real roots of f(x) = 4x^3 + b2 x^2 + 2 b4 x + b6, by bisection on sign changes
        f = lambda x: 4*x**3 + self.b2*x*x + 2*self.b4*x + self.b6
        xs = [i/64 for i in range(-64*60, 64*60)]
        roots = []
        for u, v in zip(xs, xs[1:]):
            if f(u) == 0: roots.append(u)
            elif f(u)*f(v) < 0:
                lo, hi = u, v
                for _ in range(200):
                    mid = (lo + hi)/2
                    if f(lo)*f(mid) <= 0: hi = mid
                    else: lo = mid
                roots.append((lo + hi)/2)
        return sorted(roots)

def lam_inf(E, P, terms=40):
    """Tate's series, Cremona normalization: log|x'| + (1/4) sum_n 4^-n log z(2^n P), in the model x' = x - r."""
    e_min = E.cubic_roots()[0]
    r = e_min - 1.0
    b2, b4, b6, b8 = E.b2, E.b4, E.b6, E.b8
    B2 = b2 + 12*r
    B4 = b4 + r*b2 + 6*r*r
    B6 = b6 + 2*r*b4 + r*r*b2 + 4*r**3
    B8 = b8 + 3*r*b6 + 3*r*r*b4 + r**3*b2 + 3*r**4
    x = float(P[0]) - r
    total = math.log(abs(x))
    s = 0.0
    for n in range(terms):
        z = 1 - B4/x**2 - 2*B6/x**3 - B8/x**4
        s += math.log(abs(z)) / 4**n
        x = (x**4 - B4*x*x - 2*B6*x - B8) / (4*x**3 + B2*x*x + 2*B4*x + B6)
    return total + s/4

def factor(n):
    n = abs(n); f = {}; p = 2
    while p*p <= n:
        while n % p == 0: f[p] = f.get(p, 0) + 1; n //= p
        p += 1
    if n > 1: f[n] = f.get(n, 0) + 1
    return f

def lam_finite(P):
    """max(0, log|x|_p) at each prime p of the denominator of x (Cremona normalization)."""
    x = Fr(P[0])
    return {p: k*math.log(p) for p, k in factor(x.denominator).items()} if x.denominator > 1 else {}

def hhat_local(E, P):
    loc = {'inf': lam_inf(E, P)}
    loc.update(lam_finite(P))
    return loc

def naive_limit(E, P, n=8):
    Q = P
    for _ in range(n): Q = E.add(Q, Q)
    x = Fr(Q[0])
    return math.log(max(abs(x.numerator), x.denominator)) / 4**n

def ap_count(E, p):
    cnt = 0
    for x in range(p):
        for y in range(p):
            if (y*y + E.a1*x*y + E.a3*y - (x**3 + E.a2*x*x + E.a4*x + E.a6)) % p == 0: cnt += 1
    return p - cnt

def an_list(E, nmax):
    N = abs(E.disc)
    primes = [p for p in range(2, nmax + 1) if all(p % q for q in range(2, int(p**0.5) + 1))]
    ap = {p: ap_count(E, p) for p in primes}
    a = [0]*(nmax + 1); a[1] = 1
    # prime powers
    pp = {}
    for p in primes:
        pk, prev2, prev1 = p, 1, ap[p]
        pp[p] = prev1
        k = p*p
        powers = {p: ap[p]}
        while k <= nmax:
            cur = ap[p]*prev1 - (p*prev2 if N % p else 0)
            powers[k] = cur; prev2, prev1 = prev1, cur; k *= p
        for q, v in powers.items(): a[q] = v
    for n in range(2, nmax + 1):
        f = factor(n)
        if len(f) > 1:
            v = 1
            for p, k in f.items(): v *= a[p**k]
            a[n] = v
    return a, ap

def simpson(g, lo, hi, m=4000):
    h = (hi - lo)/m
    s = g(lo) + g(hi)
    for i in range(1, m):
        s += (4 if i % 2 else 2)*g(lo + i*h)
    return s*h/3

def G1(x):  # E_1(x) = int_1^inf e^{-xy} dy/y = int_0^inf exp(-x e^u) du
    U = max(1.0, math.log(60.0/x))
    return simpson(lambda u: math.exp(-x*math.exp(u)), 0.0, U)

def G2(x):  # int_1^inf e^{-xy} log y dy/y = int_0^inf u exp(-x e^u) du
    U = max(1.0, math.log(60.0/x))
    return simpson(lambda u: u*math.exp(-x*math.exp(u)), 0.0, U)

def periods(E):
    roots = E.cubic_roots()
    b2, b4, b6 = E.b2, E.b4, E.b6
    e1 = roots[-1]
    c1 = b2 + 4*e1; c0 = 2*b4 + e1*c1
    h = lambda x: 4*x*x + c1*x + c0
    def integrand(th):
        if th >= math.pi/2: return 1.0
        t = math.tan(th)
        return 2/math.cos(th)**2/math.sqrt(h(e1 + t*t))
    half = simpson(integrand, 0.0, math.pi/2, 20000)   # int_{e1}^inf dx/sqrt(f)
    comp = 2*half                                       # integral of |omega| over the identity component
    egg = None
    if E.disc > 0:
        e3, e2 = roots[0], roots[1]
        egg = 2*simpson(lambda ph: 1/math.sqrt(e1 - (e3 + (e2 - e3)*math.sin(ph)**2)), 0.0, math.pi/2, 20000)
    omega = comp + (egg if egg else 0.0)
    return roots, comp, egg, omega

def run(name, a, gens):
    E = Curve(name, a)
    out = []
    pr = out.append
    pr(f"== {name}: [a1,a2,a3,a4,a6] = {list(a)}, b = ({E.b2}, {E.b4}, {E.b6}, {E.b8}), discriminant {E.disc} = {factor(E.disc)}")
    P = [tuple(Fr(c) for c in g) for g in gens]
    for g in P: assert E.on(g), g
    N = abs(E.disc)
    # torsion bound from good reductions
    counts = {p: p + 1 - ap_count(E, p) for p in [2, 3, 5, 7, 11, 13] if N % p}
    g = 0
    for c in counts.values(): g = math.gcd(g, c)
    pr(f"#E(F_p) at good p: {counts}; gcd {g} (bounds the torsion)")
    S = E.add(P[0], P[1]); D = E.add(P[0], E.neg(P[1]))
    pts = {'P1': P[0], 'P2': P[1], 'P1+P2': S, 'P1-P2': D}
    loc = {}
    for k, Q in pts.items():
        loc[k] = hhat_local(E, Q)
        tot = sum(loc[k].values())
        pr(f"{k} = ({Q[0]}, {Q[1]}): local heights {{{', '.join(f'{p}: {v:.12f}' for p, v in loc[k].items())}}}, h-hat {tot:.12f}, naive limit (8 doublings) {naive_limit(E, Q):.12f}")
    H = {k: sum(v.values()) for k, v in loc.items()}
    h11, h22 = H['P1'], H['P2']
    h12 = (H['P1+P2'] - h11 - h22)/2
    h12b = (h11 + h22 - H['P1-P2'])/2
    reg = h11*h22 - h12*h12
    pr(f"table: <P1,P1> = {h11:.12f}, <P2,P2> = {h22:.12f}, <P1,P2> = {h12:.12f} (from P1+P2), {h12b:.12f} (from P1-P2)")
    pr(f"regulator {reg:.12f}")
    places = sorted(set().union(*[set(v) for v in loc.values()]), key=lambda p: (p != 'inf', p if p != 'inf' else 0))
    for p in places:
        l = {k: loc[k].get(p, 0.0) for k in loc}
        pr(f"  place {p}: <P1,P1>_v {l['P1']:.12f}, <P2,P2>_v {l['P2']:.12f}, <P1,P2>_v {(l['P1+P2'] - l['P1'] - l['P2'])/2:.12f}")
    roots, comp, egg, omega = periods(E)
    pr(f"real roots of 4x^3+b2x^2+2b4x+b6: {[round(r, 10) for r in roots]}; identity component {comp:.12f}" + (f", egg {egg:.12f}" if egg else "") + f", Omega {omega:.12f}")
    nmax = 600
    a_n, ap = an_list(E, nmax)
    pr(f"a_p for p < 30: {[(p, ap[p]) for p in sorted(ap) if p < 30]}; a_N = {ap.get(N)}")
    sq = math.sqrt(N)
    L1 = 2*sum(a_n[n]/n*math.exp(-2*math.pi*n/sq) for n in range(1, nmax + 1))
    L2 = 4*sum(a_n[n]/n*G2(2*math.pi*n/sq) for n in range(1, nmax + 1) if a_n[n])
    pr(f"L(E,1) = {L1:.3e} (rank two: zero); L''(E,1) = {L2:.12f}; L''(E,1)/2 = {L2/2:.12f}")
    pr(f"Omega * Reg = {omega*reg:.12f}; ratio (L''/2)/(Omega*Reg) = {L2/2/(omega*reg):.10f}  (BSD with Sha = 1, c_p = 1, no torsion: 1)")
    return "\n".join(out)

if __name__ == "__main__":
    print(run("389a1", (0, 1, 1, -2, 0), [(-1, 1), (0, 0)]))
    print()
    print(run("433a1", (1, 0, 0, 0, 1), [(0, 1), (-1, 1)]))
