#!/usr/bin/env python3
"""Receipt for the record of December 6: a reading is an inelastic collision, a deposit is the mass it leaves,
the arena is a propagating population, a triad is an affine frame of three clocks.

Exact rationals where the law is exact; floats only where a ruler measures (closure phase, bispectrum, equipartition).
Run: python3 collisions.py  (about two seconds; no inputs)."""
from fractions import Fraction as F
from math import comb, factorial, log2, sqrt, gcd
import cmath, random

out = []
def say(*a):
    s = " ".join(str(x) for x in a); out.append(s); print(s)

rng = random.Random(20261206)

# 1. Read: heats of unit readings sum to the least-squares residual with the opening as prior.
M0, v0 = F(3), F(1, 2)
ys = [F(rng.randint(-20, 20), rng.randint(1, 9)) for _ in range(12)]
M, v, H = M0, v0, F(0)
for y in ys:
    H += M / (M + 1) * (y - v) ** 2
    v = (M * v + y) / (M + 1); M += 1
wstar = (M0 * v0 + sum(ys)) / (M0 + len(ys))
ls = M0 * (wstar - v0) ** 2 + sum((y - wstar) ** 2 for y in ys)
say("read: heat sum == least-squares residual:", H == ls, "| final place == fit:", v == wstar)

# 2. Deposit: Laplace's sequential code == multinomial x compositions; the halving store's temperature saw.
K = 4
seq = [rng.choice([0, 0, 0, 1, 1, 2, 3]) for _ in range(40)]
n = [0] * K; P = F(1)
for a in seq:
    P *= F(n[a] + 1, sum(n) + K); n[a] += 1
N = sum(n)
mult = factorial(N)
for c in n: mult //= factorial(c)
say("deposit: Laplace probability == 1/(multinomial * C(N+K-1,K-1)):", P == F(1, mult * comb(N + K - 1, K - 1)))
say("  code bits = mixing", round(log2(mult), 3), "+ naming", round(log2(comb(N + K - 1, K - 1)), 3))
# halving store under a stream that is residue 0 three times in four
c = [0] * K; gains = []
for t in range(4000):
    a = 0 if t % 4 else 1 + (t // 4) % 3
    c[a] += 1
    if max(c) >= 255: c = [x // 2 for x in c]
    gains.append(F(1, sum(c) + 1))
g = gains[1000:]
say("  halving at 255: total mass saws between", int(1 / max(g)) - 1, "and", int(1 / min(g)) - 1,
    "so the gain swings by", round(float(max(g) / min(g)), 3), "set by the busiest residue, not by heat")

# 3. Walkers fused without a mean: masses and charges add, the start once.
def fuse(G0, th0, blocks):
    G = G0 + sum(g for g, _ in blocks); P = G0 * th0 + sum(g * y for g, y in blocks)
    return P / G
for G0 in [F(0), F(1), F(10), F(1000)]:
    blocks = [(F(1), F(1)), (F(1), F(1)), (F(1), F(1)), (F(1), F(1))]
    steps = [g * (y - 0) / (G0 + g) for g, y in blocks]
    fused = fuse(G0, F(0), blocks)
    say(f"fusion G0={G0}: mean {float(sum(steps)/len(steps)):.4f}  fused {float(fused):.4f}  sum {float(sum(steps)):.4f}")
# equipartition: blocks agreeing on one law leave residual heat about B - 1
B, trials, tot = 8, 4000, 0.0
for _ in range(trials):
    gs = [rng.choice([1, 2, 4]) for _ in range(B)]
    th = [rng.gauss(0, 1 / sqrt(gb)) for gb in gs]
    bar = sum(gb * t for gb, t in zip(gs, th)) / sum(gs)
    tot += sum(gb * (t - bar) ** 2 for gb, t in zip(gs, th))
say(f"  equipartition: residual heat {tot/trials:.3f} against B - 1 = {B-1} when the blocks agree")

# 4. Arena: the resolvent of a ring of 9 parts with transmission 1/3 per contact vs the one-hop list.
Np, rho = 9, F(1, 3)
A = [[1 if (i - j) % Np in (1, Np - 1) else 0 for j in range(Np)] for i in range(Np)]
def matmul(X, Y): return [[sum(X[i][k] * Y[k][j] for k in range(Np)) for j in range(Np)] for i in range(Np)]
G = [[F(int(i == j)) for j in range(Np)] for i in range(Np)]; Pw = [row[:] for row in G]
for h in range(1, 40):
    Pw = matmul(Pw, [[rho * A[i][j] for j in range(Np)] for i in range(Np)])
    G = [[G[i][j] + Pw[i][j] for j in range(Np)] for i in range(Np)]
say("arena: response of a ring to a tension at part 0, by distance:",
    [round(float(G[0][d]), 4) for d in range(5)], "| one-hop list:", [0, 1, 0, 0, 0])

# 5. Triad: the CRT frame, closure phase, bispectrum, junction.
ok = all((126 * (x % 5) + 225 * (x % 7) + 280 * (x % 9)) % 315 == x for x in range(315))
say("triad: clocks 5,7,9 locate all 315 places with weights 126,225,280 (sum 631 = 1 mod 315):", ok)
V = [complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(3)]
gk = [cmath.exp(1j * rng.uniform(0, 6.3)) for _ in range(3)]
meas = (gk[0] * gk[1].conjugate() * V[0]) * (gk[1] * gk[2].conjugate() * V[1]) * (gk[2] * gk[0].conjugate() * V[2])
say("  closure phase drops the leg gains:", abs(meas - V[0] * V[1] * V[2]) < 1e-12)
nn = 16; f = [rng.random() for _ in range(nn)]
def dft(f): return [sum(f[x] * cmath.exp(-2j * cmath.pi * k * x / nn) for x in range(nn)) for k in range(nn)]
Fa, Fb = dft(f), dft(f[5:] + f[:5])
bis = lambda Fx, k1, k2: Fx[k1] * Fx[k2] * Fx[(-k1 - k2) % nn]
say("  bispectrum keeps no trace of a shift:", max(abs(bis(Fa, a, b) - bis(Fb, a, b)) for a in range(nn) for b in range(nn)) < 1e-9,
    "| the power spectrum keeps no phase, the bispectrum keeps the relative phases")
# a soft row (convex weights) cannot land on a + b; the signed frame (1, 1, -1) on (a, b, 0) does
say("  a + b from anchors a, b, 0 needs weights (1, 1, -1): outside the simplex a row's shares live in")

# 6. Cycles: Hankel 3 on three anchors; Bogomolov as inertia.
w = [F(rng.randint(1, 9)) for _ in range(3)]; x = [F(rng.randint(-9, 9), rng.randint(1, 5)) for _ in range(3)]
s = [sum(wi * xi ** k for wi, xi in zip(w, x)) for k in range(5)]
h3 = s[0] * (s[2] * s[4] - s[3] ** 2) - s[1] * (s[1] * s[4] - s[3] * s[2]) + s[2] * (s[1] * s[3] - s[2] ** 2)
V2 = ((x[0] - x[1]) * (x[0] - x[2]) * (x[1] - x[2])) ** 2
say("cycles: third Hankel == w1 w2 w3 Vandermonde^2:", h3 == w[0] * w[1] * w[2] * V2)
r = 5; xs = [F(rng.randint(-9, 9), rng.randint(1, 4)) for _ in range(r)]
c1 = sum(xs); c2 = (c1 ** 2 - sum(t ** 2 for t in xs)) / 2
say("  Bogomolov 2r c2 - (r-1) c1^2 == -(1/2) sum (xi - xj)^2:",
    2 * r * c2 - (r - 1) * c1 ** 2 == -F(1, 2) * sum((a - b) ** 2 for a in xs for b in xs))

# 7. The walk: three gaps for the golden stride; excess heat; the equimarginal share.
phi = (1 + sqrt(5)) / 2; worst = 0
for Mw in range(5, 201):
    gw = round(Mw / phi)
    while gcd(gw, Mw) != 1: gw += 1
    for npts in range(2, Mw + 1):
        pts = sorted((k * gw) % Mw for k in range(npts))
        gaps = {(pts[(i + 1) % npts] - pts[i]) % Mw for i in range(npts)}
        worst = max(worst, len(gaps))
say("walk: golden strides on rings 5..200, every prefix: at most", worst, "distinct gaps (three-gap theorem)")
h, d = F(3, 2), F(40)
T = lambda N: h + d / (2 * N)
say("  excess heat now == drop since half the mass:", all(T(F(Nn, 2)) - T(F(Nn)) == T(F(Nn)) - h for Nn in range(2, 200, 2)))
# equimarginal: minimize sum q d/(2N) with sum N = budget; optimum N ~ sqrt(q d); at it N ~ q e
q = [F(1, 2), F(3, 10), F(1, 5)]; dd = [F(40), F(10), F(90)]; budget = 600
best = min(((a, b, budget - a - b) for a in range(1, budget) for b in range(1, budget - a)),
           key=lambda Nn: sum(qi * di / (2 * Ni) for qi, di, Ni in zip(q, dd, Nn)))
root = [sqrt(float(qi * di)) for qi, di in zip(q, dd)]
say("  best reading split", best, "| sqrt(q d) split", [round(budget * t / sum(root)) for t in root],
    "| places over q e at the best split", [round(float(Ni / (qi * di / (2 * Ni)))) for qi, di, Ni in zip(q, dd, best)],
    "(equal: places read go as q times excess heat)")

# 8. Recrystallization: a slow crystal and a fast one; the fast replaces the slow when its two-part code,
#    plus the switch's log2 of positions, falls under the slow crystal's code on the same arrivals.
def lap_code(counts, seq):
    c = list(counts); bits = 0.0
    for a in seq:
        bits += -log2((c[a] + 1) / (sum(c) + len(c))); c[a] += 1
    return bits
def two_part(seq, K):
    n = [seq.count(k) for k in range(K)]; N = len(seq)
    m = factorial(N)
    for v_ in n: m //= factorial(v_)
    return log2(m) + log2(comb(N + K - 1, K - 1))
slow = [200, 20, 20, 15]; switch_bits = 16.0
pattern = [1, 1, 1, 0, 1, 1, 2, 1]
arr = [pattern[t % 8] for t in range(2000)]
fire = next(t for t in range(1, 200) if two_part(arr[:t], 4) + switch_bits < lap_code(slow, arr[:t]))
c = list(slow); flip = None
for t, a in enumerate(arr):
    c[a] += 1
    if max(c) >= 255: c = [x // 2 for x in c]
    if c[1] > c[0] and flip is None: flip = t + 1
say(f"site: after the law moves, the fast crystal wins at arrival {fire}; the halving store's top residue moves at arrival {flip}")

open(__file__.replace("collisions.py", "collisions_output.txt"), "w").write("\n".join(out) + "\n")
