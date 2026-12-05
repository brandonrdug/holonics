"""Receipts for the lead's three asks: holdings of two receivers on non-uniform states, a crossing's mass under a coarser
fold, a marginal coupling's run, and a tower whose halving passes the rest up."""
import math, random
from fractions import Fraction

def H(p):
    return -sum(v * math.log(v) for v in p.values() if v > 0)

def push(p, f):
    q = {}
    for x, v in p.items():
        k = f(x)
        q[k] = q.get(k, 0.0) + v
    return q

rng = random.Random(1205)
print("== Two receivers on one state (nats): joint = lcm reading, shared >= gcd reading")
for a, b in ((4, 6), (6, 9), (5, 7), (12, 18), (8, 12)):
    L, g = math.lcm(a, b), math.gcd(a, b)
    uni = {x: 1 / L for x in range(L)}
    Iu = H(push(uni, lambda x: x % a)) + H(push(uni, lambda x: x % b)) - H(push(uni, lambda x: (x % a, x % b)))
    worst = math.inf
    for _ in range(2000):
        w = [rng.random() ** 3 for _ in range(L)]
        s = sum(w)
        p = {x: w[x] / s for x in range(L)}
        HA, HB = H(push(p, lambda x: x % a)), H(push(p, lambda x: x % b))
        HAB, HX = H(push(p, lambda x: (x % a, x % b))), H(p)
        assert abs(HAB - HX) < 1e-9          # the pair determines the state mod lcm
        I, HG = HA + HB - HAB, H(push(p, lambda x: x % g))
        worst = min(worst, I - HG)
    print(f"a={a:>2} b={b:>2} lcm={L:>3} gcd={g}: uniform I = {Iu:.6f} = log gcd {math.log(g):.6f}; "
          f"min over 2000 states of I - H(gcd reading) = {worst:.6f}")

print("\n== A crossing's mass never grows under a coarser fold (a' | a)")
viol = 0
for _ in range(2000):
    L = 72
    w = [rng.random() ** 3 for _ in range(L)]
    s = sum(w)
    p = {x: w[x] / s for x in range(L)}
    def I(a, b):
        return H(push(p, lambda x: x % a)) + H(push(p, lambda x: x % b)) - H(push(p, lambda x: (x % a, x % b)))
    for a, ap, b in ((12, 6, 18), (24, 8, 36), (36, 12, 8), (72, 9, 24)):
        if I(ap, b) > I(a, b) + 1e-12:
            viol += 1
print(f"violations of I(x mod a'; x mod b) <= I(x mod a; x mod b) over 8000 checks: {viol}")

print("\n== A marginal coupling's run is a shear: 1/g moves by -beta a level")
beta, g = Fraction(1, 10), Fraction(1, 2)
row = []
for k in range(8):
    row.append(f"k={k}: g={g}, 1/g={1 / g}")
    g = g / (1 - beta * g)
print("; ".join(row))
print(f"the pole: 1/g reaches 0 at k = 1/(beta g0) = {1 / (Fraction(1, 10) * Fraction(1, 2))} levels")

print("\n== A tower whose halving passes the rest up keeps its total; plain halving loses it")
sites = {"a": 0, "b": 0, "c": 0, "ab": 0, "top": 0}
par = {"a": "ab", "b": "ab", "c": "top", "ab": "top", "top": "top"}
plain = dict(sites)
for t in range(40):
    for s in ("a", "b", "c"):
        sites[s] += 7 + (t * 3 + len(s)) % 5
        plain[s] += 7 + (t * 3 + len(s)) % 5
    arrived = sum(sites.values())
    new = {s: sites[s] // 2 for s in sites}
    for s in sites:
        new[par[s]] += sites[s] - sites[s] // 2
    sites = new
    plain = {s: v // 2 for s, v in plain.items()}
print(f"after 40 ticks: passed-up total {sum(sites.values())} (arrivals {sum(7 + (t * 3 + len(s)) % 5 for t in range(40) for s in ('a', 'b', 'c'))}), "
      f"held {sites}; plain halving holds {sum(plain.values())}")
