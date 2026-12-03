#!/usr/bin/env python3
"""The identities the open-systems record of December 3 stands on, each checked on instances.  A ruler: floats are the
ruler's, rationals where the identity is rational.  usage: cone_checks.py
"""
import itertools
from fractions import Fraction as Fr
from math import gcd

import numpy as np

rng = np.random.default_rng(7)
ok = []


def say(name, cond, note=""):
    ok.append(bool(cond))
    print(f"[{'ok' if cond else 'MISS'}] {name}" + (f": {note}" if note else ""))


# 1. two outcomes: evidence multiplies odds, and polarizations m = 2p - 1 compose by the collinear velocity law
bad = 0
for a, b in itertools.product([Fr(i, 17) for i in range(1, 17)], repeat=2):
    post = a * b / (a * b + (1 - a) * (1 - b))
    m1, m2, m = 2 * a - 1, 2 * b - 1, 2 * post - 1
    bad += m != (m1 + m2) / (1 + m1 * m2)
say("1. Bayes on a bit is the collinear velocity law on m = 2p - 1", bad == 0, "256 rational pairs")
k = Fr(3)
say("   (k - 1)/(k + 1) = tanh(ln k / 2) = sinh/(cosh + 1) at k = 3", (k - 1) / (k + 1) == Fr(4, 3) / (Fr(5, 3) + 1) == Fr(1, 2))

# 2. Hilbert's projective metric on the positive cone; a positive kernel contracts it by tanh(D/4), a monomial map keeps it
def dH(p, q):
    r = np.log(p / q)
    return r.max() - r.min()


def diam(M):
    L = np.log(M)
    best = 0.0
    n = M.shape[1]
    for k_ in range(n):
        for l_ in range(n):
            d = L[:, k_] - L[:, l_]
            best = max(best, d.max() - d.min())
    return best


worst = 0.0
tight = 0.0
for q in (7, 9, 11, 13):
    for _ in range(40):
        K = rng.dirichlet(np.ones(q) * rng.uniform(0.2, 3.0)) + 1e-4
        K /= K.sum()
        C = np.array([[K[(i - j) % q] for j in range(q)] for i in range(q)])
        tau = np.tanh(diam(C) / 4)
        bound = (K.max() - K.min()) / (K.max() + K.min())
        tight = max(tight, tau - bound)
        for _ in range(20):
            p, r = rng.dirichlet(np.ones(q)), rng.dirichlet(np.ones(q))
            worst = max(worst, dH(C @ p, C @ r) / dH(p, r) - tau)
say("2. a positive circulant kernel contracts Hilbert's metric by tanh(D/4) <= (Kmax - Kmin)/(Kmax + Kmin)", worst < 1e-9 and tight < 1e-9,
    f"largest excess of the measured ratio over tanh(D/4) {worst:.1e}; of tanh(D/4) over the peak-to-floor bound {tight:.1e}")
q = 11
P = np.zeros((q, q)); b_, d_ = 10 % q, 4
for x in range(q):
    P[(b_ * x + d_) % q, x] = 1.0
s = rng.uniform(0.2, 5, q)
p, r = rng.dirichlet(np.ones(q)), rng.dirichlet(np.ones(q))
say("   a swing x -> b x + d and a diagonal scaling keep it", abs(dH(P @ p, P @ r) - dH(p, r)) < 1e-12 and abs(dH(s * p, s * r) - dH(p, r)) < 1e-12)

# 3. the ring's step in harmonics: a harmonic fades by |K^(k)| a symbol and a point kernel fades nothing
worst = 0.0
for q, b in ((7, 10), (9, 10), (11, 10), (13, 10), (7, 2), (9, 2), (11, 2), (13, 2)):
    b %= q
    K = rng.dirichlet(np.ones(q)); p = rng.dirichlet(np.ones(q))
    moved = np.zeros(q)
    for x in range(q):
        moved[(b * x) % q] += p[x]
    out = np.array([sum(K[(x - y) % q] * moved[y] for y in range(q)) for x in range(q)])
    F = lambda v: np.array([sum(v[x] * np.exp(-2j * np.pi * k * x / q) for x in range(q)) for k in range(q)])
    fo, fK, fp = F(out), F(K), F(p)
    for k in range(q):
        worst = max(worst, abs(fo[k] - fK[k] * fp[(b * k) % q]))
say("3. the ring's step in harmonics, out^(k) = K^(k) p^(b k)", worst < 1e-12, f"eight rings, largest error {worst:.1e}")
orders = {}
for base in (10, 2):
    for q in (7, 9, 11, 13):
        o, x = 1, base % q
        while x != 1:
            x = (x * base) % q; o += 1
        orders[(base, q)] = o
lcm = lambda v: __import__("functools").reduce(lambda a, c: a * c // gcd(a, c), v)
say("   the order of the radix on rings 7, 9, 11, 13: ten gives 6, 1, 2, 6 (together 6 places); two gives 3, 6, 10, 12 (together 60)",
    [orders[(10, q)] for q in (7, 9, 11, 13)] == [6, 1, 2, 6] and [orders[(2, q)] for q in (7, 9, 11, 13)] == [3, 6, 10, 12]
    and lcm([6, 1, 2, 6]) == 6 and lcm([3, 6, 10, 12]) == 60)
say("   so a digit moved six places is unseen by all four rings in radix ten: 10^6 = 1 mod 9009", pow(10, 6, 9009) == 1 and pow(2, 60, 9009) == 1)

# 4. the cone of 2 x 2 densities is the forward light cone: 4 det = t^2 - |x|^2, a filter of determinant one is a boost
sx = np.array([[0, 1], [1, 0]], complex); sy = np.array([[0, -1j], [1j, 0]]); sz = np.array([[1, 0], [0, -1]], complex)
def four(rho):
    return np.array([np.trace(rho).real] + [np.trace(rho @ s).real for s in (sx, sy, sz)])
worst = 0.0
for _ in range(200):
    M = rng.normal(size=(2, 2)) + 1j * rng.normal(size=(2, 2)); rho = M @ M.conj().T
    A = rng.normal(size=(2, 2)) + 1j * rng.normal(size=(2, 2)); A /= np.sqrt(np.linalg.det(A))
    v, w = four(rho), four(A @ rho @ A.conj().T)
    iv = lambda u: u[0] ** 2 - (u[1:] ** 2).sum()
    worst = max(worst, abs(iv(v) - 4 * np.linalg.det(rho).real) / iv(v), abs(iv(w) - iv(v)) / iv(v))
psi = rng.normal(size=2) + 1j * rng.normal(size=2); pure = np.outer(psi, psi.conj())
eta = 0.7; B = np.diag([np.exp(eta / 2), np.exp(-eta / 2)]).astype(complex)
v = four(np.eye(2) / 2 + 0.3 * sz / 2); w = four(B @ (np.eye(2) / 2 + 0.3 * sz / 2) @ B)
say("4. 2 x 2 densities: 4 det = t^2 - |x|^2, kept by every filter of determinant one; a pure state is null",
    worst < 1e-9 and abs(four(pure)[0] ** 2 - (four(pure)[1:] ** 2).sum()) < 1e-9 * four(pure)[0] ** 2)
say("   the filter exp(eta sigma_z / 2) is the boost of rapidity eta along z", abs(w[0] - (v[0] * np.cosh(eta) + v[3] * np.sinh(eta))) < 1e-12
    and abs(w[3] - (v[3] * np.cosh(eta) + v[0] * np.sinh(eta))) < 1e-12)

# 5. the balanced gain and loss pair: a turn under the coupling, one null direction at it, a boost past it
kap = 1.0
rows = []
for gam in (0.5, 0.999999, 1.0, 1.5):
    Hm = np.array([[1j * gam, kap], [kap, -1j * gam]])
    ev, R = np.linalg.eig(Hm)
    evl, L = np.linalg.eig(Hm.T)
    i = 0; j = np.argmin(abs(evl - ev[i]))
    over = abs(L[:, j] @ R[:, i]) / (np.linalg.norm(L[:, j]) * np.linalg.norm(R[:, i]))
    rows.append((gam, ev, over))
say("5. [[i g, k], [k, -i g]]: eigenvalues +-sqrt(k^2 - g^2), real under the coupling and imaginary past it",
    all(np.allclose(sorted(ev ** 2), [kap ** 2 - g ** 2] * 2) for g, ev, _ in rows))
Hep = np.array([[1j, 1.0], [1.0, -1j]])
say("   at g = k the move is a shear (H^2 = 0, H != 0) and its mode's pairing with its own covector vanishes",
    np.allclose(Hep @ Hep, 0) and rows[1][2] < 2e-3 and rows[0][2] > 0.5, f"pairing at g = 0.5: {rows[0][2]:.3f}; at g = 0.999999: {rows[1][2]:.1e}")

# 6. a chain that passes one way: open it is one block with every mode at one point, closed it is a ring on a circle
N, t = 12, 0.9
open_ = np.diag(np.full(N - 1, t), -1); ring = open_.copy(); ring[0, N - 1] = t
e_open, e_ring = np.linalg.eigvals(open_), np.linalg.eigvals(ring)
say("6. a one-way chain: open, every mode at zero (one block, order N); closed, the N roots of t^N on the circle of radius t",
    np.allclose(np.linalg.matrix_power(open_, N), 0) and not np.allclose(np.linalg.matrix_power(open_, N - 1), 0) and np.allclose(abs(e_ring), t),
    f"largest gain of 5 open steps {np.linalg.norm(np.linalg.matrix_power(open_, 5), 2):.3f} = t^5 while every mode reads 0")
tR, tL = 1.0, 0.25
HN = np.diag(np.full(N - 1, tR), -1) + np.diag(np.full(N - 1, tL), 1)
r = np.sqrt(tR / tL); D = np.diag(r ** np.arange(N))
sym = np.linalg.inv(D) @ HN @ D
ev, V = np.linalg.eig(HN)
mode = abs(V[:, np.argmax(ev.real)]); slope = np.polyfit(np.arange(N), np.log(mode / np.sin(np.pi * (np.arange(N) + 1) / (N + 1))), 1)[0]
ringHN = HN.copy(); ringHN[0, N - 1] = tR; ringHN[N - 1, 0] = tL
er = np.linalg.eigvals(ringHN)
ang = np.unwrap(np.angle(np.array([tR * np.exp(-1j * th) + tL * np.exp(1j * th) for th in np.linspace(0, 2 * np.pi, 2001)])))
say("   unequal hops tR, tL: a change of each site's unit by sqrt(tR/tL)^x makes the open chain reciprocal, its modes real and piled at one end",
    np.allclose(sym, sym.T) and np.allclose(ev.imag, 0, atol=1e-8) and abs(slope - np.log(r)) < 1e-6,
    f"modes grow e^({slope:.3f} x), ln sqrt(tR/tL) = {np.log(r):.3f}")
say("   closed into a ring the unit cannot be chosen away: the modes lie on an ellipse that winds once about the open chain's",
    abs(abs(ang[-1] - ang[0]) / (2 * np.pi) - 1) < 1e-6 and np.allclose(sorted(abs(er.real).round(6))[-1], tR + tL),
    f"gain around the ring (tR/tL)^(N/2) = {r**N:.0f}")

# 7. the harmonic measures of the circle: one point of the disk; a mix multiplies it; the skin is the 45 degree spiral
def poisson(z, th):
    return (1 - abs(z) ** 2) / abs(np.exp(1j * th) - z) ** 2 / (2 * np.pi)
th = np.linspace(0, 2 * np.pi, 4096, endpoint=False); dth = th[1] - th[0]
z, w = 0.5 * np.exp(0.7j), 0.6 * np.exp(-1.9j)
harm = lambda f, k_: (f * np.exp(-1j * k_ * th)).sum() * dth
say("7. the density (1 - |z|^2)/|e^(i th) - z|^2 has harmonics conj(z)^k: one point of the disk carries all of them",
    all(abs(harm(poisson(z, th), k_) - np.conj(z) ** k_) < 1e-9 for k_ in range(1, 6)))
conv = np.real(np.fft.ifft(np.fft.fft(poisson(z, th)) * np.fft.fft(poisson(w, th)))) * dth
say("   mixing two of them multiplies their points, so a mix by w turns by arg w and fades by |w|", np.abs(conv - poisson(z * w, th)).max() < 1e-9)
eps = 1e-4
def fisher(z0, dz):
    f0 = poisson(z0, th); f1 = poisson(z0 + eps * dz, th); f2 = poisson(z0 - eps * dz, th)
    return (((f1 - f2) / (2 * eps)) ** 2 / f0).sum() * dth
vals = [fisher(z0, dz) * (1 - abs(z0) ** 2) ** 2 for z0 in (0.1, 0.4 + 0.3j, -0.7j) for dz in (1, 1j, (1 + 1j) / np.sqrt(2))]
say("   their Fisher metric is the disk's hyperbolic metric, 2 |dz|^2/(1 - |z|^2)^2", max(abs(np.array(vals) - 2)) < 1e-4, f"nine reads, all {np.mean(vals):.4f}")
n = 16
wskin = np.exp(-2 * np.pi / n) * np.exp(2j * np.pi / n)
say("   the engine's skin, e^(-2 pi/n) e^(2 pi i/n) a place, turns one radian for each e-fold: the 45 degree spiral into the centre",
    abs(np.angle(wskin) / -np.log(abs(wskin)) - 1) < 1e-12)

# 8. the softmax is a boost of the flat face with the reader's unit taken again; its gradient flow is the replicator law
E = rng.normal(size=6); beta = 1.3
flat = np.ones(6) / 6
boosted = np.exp(-beta * E) * flat
p = boosted / boosted.sum()
f = rng.normal(size=6); h = 1e-6
z0 = np.log(p); p1 = np.exp(z0 + h * f); p1 /= p1.sum()
say("8. softmax(-beta E) is exp(-beta E) on the flat face over its kept mass Z; logits moved along f move p by p (f - <f>)",
    np.allclose(p, np.exp(-beta * E) / np.exp(-beta * E).sum()) and np.allclose((p1 - p) / h, p * (f - p @ f), atol=1e-5),
    f"mass kept Z = {boosted.sum():.4f}, -ln Z = {-np.log(boosted.sum()):.4f} nats")

# 9. the paper's two spins (arXiv 1303.3862): both kept by the free move and both close as turns; they are one spin on the
#    positive sheet and differ by a half-turn about the momentum on the other
I2 = np.eye(2); Z2 = np.zeros((2, 2))
al = [np.block([[Z2, s], [s, Z2]]) for s in (sx, sy, sz)]
be = np.block([[I2, Z2], [Z2, -I2]]).astype(complex)
Sg = [np.block([[s, Z2], [Z2, s]]) for s in (sx, sy, sz)]
pv = np.array([0.3, -1.1, 0.8]); m = 1.0
pn = np.linalg.norm(pv); En = np.sqrt(m * m + pn * pn); ph = pv / pn
H0 = sum(pv[i] * al[i] for i in range(3)) + m * be
th_fw = 0.5 * np.arctan2(pn, m)
ap = sum(ph[i] * al[i] for i in range(3))
U = np.cos(th_fw) * np.eye(4) + be @ ap * np.sin(th_fw)
say("9. the Foldy-Wouthuysen turn U = exp(beta alpha.p^ theta), tan 2 theta = p/m, brings H to beta E; tan theta = p/(E + m) = tanh(rapidity/2)",
    np.allclose(U @ H0 @ U.conj().T, En * be) and abs(np.tan(th_fw) - pn / (En + m)) < 1e-12 and abs(np.tan(th_fw) - np.tanh(np.arcsinh(pn / m) / 2)) < 1e-12)
S_fw = [U.conj().T @ (s / 2) @ U for s in Sg]
Sp = sum(ph[i] * Sg[i] for i in range(3))
S_pr = [0.5 * be @ Sg[i] + 0.5 * Sp @ (np.eye(4) - be) * ph[i] for i in range(3)]
def proper(S):
    com = all(np.allclose(s @ H0, H0 @ s) for s in S)
    alg = all(np.allclose(S[i] @ S[j] - S[j] @ S[i], 1j * S[k_]) for i, j, k_ in ((0, 1, 2), (1, 2, 0), (2, 0, 1)))
    eig = all(np.allclose(sorted(np.linalg.eigvalsh((s + s.conj().T) / 2)), [-0.5, -0.5, 0.5, 0.5]) for s in S)
    return com, alg, eig
say("   Foldy-Wouthuysen's spin: kept by H, closes as turns, eigenvalues +-1/2", all(proper(S_fw)), str(proper(S_fw)))
say("   Pryce's spin: kept by H, closes as turns, eigenvalues +-1/2", all(proper(S_pr)), str(proper(S_pr)))
say("   Pauli's spin Sigma/2 is not kept by H", not proper([s / 2 for s in Sg])[0])
Pp = 0.5 * (np.eye(4) + H0 / En); Pm_ = np.eye(4) - Pp
same_pos = all(np.allclose(Pp @ S_fw[i] @ Pp, Pp @ S_pr[i] @ Pp) for i in range(3))
same_neg = all(np.allclose(Pm_ @ S_fw[i] @ Pm_, Pm_ @ S_pr[i] @ Pm_) for i in range(3))
Rhalf = 1j * Sp  # exp(i pi Sigma.p^/2): the half-turn about the momentum
turned = [Rhalf @ s @ Rhalf.conj().T for s in S_fw]
half_neg = all(np.allclose(Pm_ @ turned[i] @ Pm_, Pm_ @ S_pr[i] @ Pm_) for i in range(3))
say("   on the positive sheet the two are one spin", same_pos)
say("   on the negative sheet they differ, and Pryce's is Foldy-Wouthuysen's half-turned about the momentum", (not same_neg) and half_neg,
    f"equal on the negative sheet as they stand: {same_neg}; after the half-turn: {half_neg}")

print(f"\n{sum(ok)} of {len(ok)} checks hold")
