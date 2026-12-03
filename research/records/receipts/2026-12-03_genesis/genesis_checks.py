#!/usr/bin/env python3
"""The identities of the genesis record, each as a numerical check (host, one thread, seconds).

usage: genesis_checks.py

1. a positive round trip draws every entering face to one ray (Perron), by the contraction that is forgetting (Birkhoff)
2. a chain of productions left open has no growth (nilpotent); one closing edge gives a ring; two rings through one point grow
3. the primitive cycles of a graph are its primes: Euler product, counts, and the bag against the word
4. a three-strand plait is two shears that compose into a boost (the cat map)
5. a ring's current is a clock: production is current times the way round; a chain left open settles with none; regularity is bought
6. a loop under one dies, over one grows to where its gain is one, with a free phase; a loop that eases its own loss stays lit under one
7. selection climbs by the variance and stops at a vertex; a master sequence holds while advantage times fidelity^length is over one
8. twelve fifths do not close on seven octaves, and a temperament spreads what cannot be chosen away
9. a wheel's average keeps only what the turn keeps
"""
import itertools, math
import numpy as np

rng = np.random.default_rng(20261203)
ok_all = []
def say(text, ok, extra=""):
    ok_all.append(bool(ok)); print(("[ok] " if ok else "[MISS] ") + text + ((": " + extra) if extra else ""))

def hilbert(p, q):
    r = np.log(p / q); return r.max() - r.min()

# 1. Perron by contraction
n = 6; T = rng.uniform(0.2, 3.0, (n, n)); w, V = np.linalg.eig(T); k = np.argmax(w.real); rho = w[k].real; v = np.abs(V[:, k].real)
delta = max(math.log(T[i, j] * T[a, b] / (T[i, b] * T[a, j])) for i in range(n) for j in range(n) for a in range(n) for b in range(n))
c = math.tanh(delta / 4)
worst = 0.0; far = 0.0; scale = []
for _ in range(40):
    x = rng.uniform(0.01, 10, n); y = rng.uniform(0.01, 10, n); d0 = hilbert(x, y)
    for step in range(1, 13):
        x2 = T @ x; y2 = T @ y; worst = max(worst, hilbert(x2, y2) / (c * hilbert(x, y)) - 1); scale.append(x2.sum() / x.sum()); x, y = x2, y2
    far = max(far, hilbert(x, v))
say("1. a positive round trip contracts the cone's distance by tanh(D/4) a turn, so every entering face is drawn to one ray, the Perron ray",
    worst <= 1e-9 and far < 1e-6, f"factor {c:.3f}; after 12 turns the farthest of 40 faces stands {far:.1e} from the ray")
say("   and the face's size is multiplied by the round trip's gain, the leading eigenvalue", abs(scale[-1] - rho) < 1e-6, f"gain {rho:.4f}")

# 2. open chain, ring, two rings through a point
N = 7; A = np.zeros((N, N)); A[np.arange(1, N), np.arange(N - 1)] = 1
say("2. a chain of productions left open is nilpotent: no growth, every mode at zero", np.allclose(np.linalg.matrix_power(A, N), 0) and np.abs(np.linalg.eigvals(A)).max() < 1e-9)
R = A.copy(); R[0, N - 1] = 1; ev = np.linalg.eigvals(R)
say("   one closing edge makes a ring: gain one, modes the N roots of one", np.allclose(np.abs(ev), 1) and np.allclose(np.sort(np.angle(ev)), np.sort(np.angle(np.exp(2j * np.pi * np.arange(N) / N)))))
def bouquet(p, q):
    m = p + q - 1; B = np.zeros((m, m))
    for cyc in (list(range(p)), [0] + list(range(p, p + q - 1))):
        for i in range(len(cyc)): B[cyc[(i + 1) % len(cyc)], cyc[i]] += 1
    return B
def growth(p, q):
    lo, hi = 1.0, 2.0
    for _ in range(80):
        mid = (lo + hi) / 2
        if mid ** -p + mid ** -q > 1: lo = mid
        else: hi = mid
    return lo
g12 = max(abs(np.linalg.eigvals(bouquet(1, 2)))); g23 = max(abs(np.linalg.eigvals(bouquet(2, 3))))
say("   two rings of p and q places through one point grow at the root of x^-p + x^-q = 1: one against two the golden ratio, two against three the plastic number",
    abs(g12 - growth(1, 2)) < 1e-9 and abs(g12 - (1 + 5 ** 0.5) / 2) < 1e-9 and abs(g23 - growth(2, 3)) < 1e-9 and abs(g23 ** 3 - g23 - 1) < 1e-9, f"{g12:.4f}, {g23:.4f}")

# 3. primes of a graph
def mobius(m):
    res = 1; d = 2
    while d * d <= m:
        if m % d == 0:
            m //= d
            if m % d == 0: return 0
            res = -res
        d += 1
    return -res if m > 1 else res
def primes(B, h):
    tr = [None] + [round(np.trace(np.linalg.matrix_power(B, j))) for j in range(1, h + 1)]
    return [None] + [sum(mobius(d) * tr[j // d] for d in range(1, j + 1) if j % d == 0) // j for j in range(1, h + 1)]
def euler_ok(B, h):
    pi = primes(B, h); poly = np.zeros(h + 1); poly[0] = 1
    for l in range(1, h + 1):
        for _ in range(pi[l]):
            new = poly.copy(); new[l:] -= poly[:h + 1 - l]; poly = new
    m = B.shape[0]; det = np.zeros(h + 1); cp = np.poly(B)  # det(x - B)
    for j in range(min(m, h) + 1): det[j] = cp[j]  # det(1 - uB) = sum_j cp[j] u^j
    return np.allclose(poly, det, atol=1e-6), pi
h = 16; ok12, pi12 = euler_ok(bouquet(1, 2), h); ok23, pi23 = euler_ok(bouquet(2, 3), h); okr, pir = euler_ok(R, h)
say("3. det(1 - uA) is the product of (1 - u^length) over the primitive cycles: on the ring, on one against two and on two against three, to length 16", ok12 and ok23 and okr)
say("   a ring alone has one prime; two rings through a point have primes without end, about growth^n / n of length n",
    sum(pir[1:]) == 1 and pir[N] == 1 and all(pi12[j] > 0 for j in range(3, h + 1)) and abs(pi12[h] * h / g12 ** h - 1) < 0.05,
    f"primes of one against two by length 1..12: {pi12[1:13]}; of length 16: {pi12[16]} against {g12 ** 16 / 16:.1f}")
free = [len({"".join(wd) for wd in itertools.product("ab", repeat=m)}) for m in range(1, 11)]
bag = [len({(wd.count("a"), wd.count("b")) for wd in map("".join, itertools.product("ab", repeat=m))}) for m in range(1, 11)]
say("   two moves that commute make n + 1 things of n moves (a bag, rate zero); two that do not make 2^n (words, ln 2 nats a move)",
    bag == [m + 1 for m in range(1, 11)] and free == [2 ** m for m in range(1, 11)])

# 4. the plait
s1 = np.array([[1, 1], [0, 1]]); s2 = np.array([[1, 0], [-1, 1]]); s2i = np.array([[1, 0], [1, 1]])
plait = s1 @ s2i; lam = max(abs(np.linalg.eigvals(plait))); phi = (1 + 5 ** 0.5) / 2
say("4. a plait's two crossings are two shears about different pivots, they obey the braid law, and one over-under pair is a boost by the golden ratio squared",
    np.array_equal(s1 @ s2 @ s1, s2 @ s1 @ s2) and np.array_equal((s1 - np.eye(2)) @ (s1 - np.eye(2)), np.zeros((2, 2))) and np.array_equal(plait, [[2, 1], [1, 1]]) and abs(lam - phi ** 2) < 1e-12,
    f"stretch {lam:.4f} a pair, {math.log(lam):.4f} nats")

# 5. the ring clock
def stationary(L):
    w, V = np.linalg.eig(L); p = np.real(V[:, np.argmin(abs(w))]); return p / p.sum()
def production(L, p):
    s = 0.0
    for i in range(len(p)):
        for j in range(len(p)):
            if i != j and L[i, j] > 0 and L[j, i] > 0: s += 0.5 * (L[i, j] * p[j] - L[j, i] * p[i]) * math.log(L[i, j] * p[j] / (L[j, i] * p[i]))
    return s
a, b, M = 3.0, 1.0, 9
Lr = np.zeros((M, M)); Lo = np.zeros((M, M))
for x in range(M):
    Lr[(x + 1) % M, x] += a; Lr[(x - 1) % M, x] += b
    if x + 1 < M: Lo[x + 1, x] += a
    if x - 1 >= 0: Lo[x - 1, x] += b
for Lm in (Lr, Lo): Lm -= np.diag(Lm.sum(axis=0))
pr = stationary(Lr); po = stationary(Lo); J = a * pr[0] - b * pr[1]; Aff = M * math.log(a / b)
say("5. a ring with a way round carries one current, and its production is the current times the way round (the cycle's affinity)",
    abs(production(Lr, pr) - J * Aff) < 1e-9 and J > 0, f"current {J:.4f} a link, affinity {Aff:.3f} nats, production {J * Aff:.4f} nats a unit time")
say("   the same chain left open settles into a pile (a/b)^x with no current and no production: an equilibrium, with no arrow",
    abs(production(Lo, po)) < 1e-9 and np.allclose(po[1:] / po[:-1], a / b), f"pile ratio {po[1] / po[0]:.3f} a site")
vel, dif, sig = a - b, (a + b) / 2, (a - b) * math.log(a / b)
say("   a clock's regularity is bought with flow: variance over mean squared of its count is at least 2 over the production (here the log mean under the mean)",
    2 * dif / vel ** 2 >= 2 / sig - 1e-12 and (a - b) / math.log(a / b) <= (a + b) / 2, f"{2 * dif / vel ** 2:.4f} against {2 / sig:.4f} at unit time")

# 6. threshold, saturation, a free phase, and a loop that stays lit
def run(g, z, turns=4000, w=0.3):
    for _ in range(turns): z = g * np.exp(1j * w) * z / (1 + abs(z) ** 2)
    return z
lo = run(0.9, 0.5 + 0.2j); z1 = run(1.5, 0.01 + 0j, 4001); z2 = run(1.5, 0.01j, 4001)
say("6. a loop whose round trip returns under one dies; over one it grows to where its own growth brings the return to one",
    abs(lo) < 1e-12 and abs(abs(z1) ** 2 - 0.5) < 1e-9 and abs(1.5 / (1 + abs(z1) ** 2) - 1) < 1e-9, f"amplitude squared {abs(z1) ** 2:.4f} = gain - 1")
say("   its size is the loop's and its phase is the seed's: two seeds end at one amplitude a quarter turn apart",
    abs(abs(z1) - abs(z2)) < 1e-9 and abs(abs(np.angle(z2 / z1)) - np.pi / 2) < 1e-6)
f = lambda g, x: g * x * (1 + 2 * x * x) / (1 + x ** 4)
def settle(g, x):
    for _ in range(3000): x = f(g, x)
    return x
small = settle(0.8, 0.2); big = settle(0.8, 0.6); lit = settle(0.8, settle(1.2, 1e-3)); thr = math.sqrt((1.6 - math.sqrt(2.56 - 0.8)) / 2)
say("   a loop that eases its own loss as it grows holds two fates under one: a small seed dies, a large one stands, and one lit over one stays lit when the gain falls back",
    small < 1e-9 and abs(big - lit) < 1e-9 and big > 1 and 0.2 < thr < 0.6, f"at gain 0.8: seeds under {thr:.3f} die, over it stand at {big:.3f}")

# 7. selection, variation, the error threshold
p = rng.dirichlet(np.ones(8)); fit = rng.uniform(0.5, 2.0, 8); mean = p @ fit; p2 = p * fit / mean
say("7. selection is Bayes with fitness for likelihood: the mean rises by the variance over the mean, and at a vertex nothing moves",
    abs((p2 @ fit - mean) - ((p @ fit ** 2) - mean ** 2) / mean) < 1e-12 and np.allclose(np.eye(8)[3] * fit / fit[3], np.eye(8)[3]))
def master_share(Ls, q, adv):
    cls = Ls + 1; Q = np.zeros((cls, cls))
    for j in range(cls):  # j wrong places of Ls, binary alphabet
        for back in range(j + 1):
            for fwd in range(Ls - j + 1):
                Q[j - back + fwd, j] += math.comb(j, back) * (1 - q) ** back * q ** (j - back) * math.comb(Ls - j, fwd) * (1 - q) ** fwd * q ** (Ls - j - fwd)
    F = np.ones(cls); F[0] = adv; w, V = np.linalg.eig(Q * F[None, :]); v = np.abs(np.real(V[:, np.argmax(w.real)])); return v[0] / v.sum()
Ls, adv = 20, 10.0; qc = adv ** (-1 / Ls); hold = master_share(Ls, 0.97, adv); lost = master_share(Ls, 0.80, adv)
say("   with copying errors the standing population is the Perron ray of copy-then-select, and the master holds while advantage x fidelity^length is over one",
    hold > 0.3 and lost < 1e-3 and adv * 0.97 ** Ls > 1 > adv * 0.80 ** Ls, f"length 20, advantage 10: threshold fidelity {qc:.3f}; master's share {hold:.3f} at 0.97, {lost:.1e} at 0.80")
say("   the same rule is a ring's reach: length <= ln(advantage) / -ln(fade); at her prose read's fade 0.747 and an advantage of two, 2.4 places",
    abs(math.log(2) / -math.log(0.747) - 2.38) < 0.01, f"{math.log(2) / -math.log(0.747):.2f}")

# 8. the comma
comma = 3 ** 12 / 2 ** 19; cents = 1200 * math.log2(comma)
say("8. twelve fifths miss seven octaves by 531441:524288, a way round that no choice of units removes; equal temperament spreads it evenly and a wolf fifth holds it at one link",
    3 ** 12 == 531441 and 2 ** 19 == 524288 and abs(cents - 23.46) < 0.01, f"{cents:.2f} cents the ring, {cents / 12:.3f} a fifth")

# 9. the wheel
m = 12; shape = rng.normal(size=m); avg = sum(np.roll(shape, t) for t in range(m)) / m; half = sum(np.roll(shape, t) for t in (0, 6)) / 2
say("9. a wheel's average over its turns keeps only what the turn keeps (the round part); over a half-turn alone it keeps the even harmonics",
    np.allclose(avg, shape.mean()) and np.allclose(np.fft.fft(half)[1::2], 0, atol=1e-9))

print(f"\n{sum(ok_all)} of {len(ok_all)} checks hold")
