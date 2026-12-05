"""Ollivier curvature 1 - W1(m_x, m_y)/d(x, y) on an edge, for lazy walks uniform on {x} and its neighbours,
against the walk's eigenvalues. Groups: the ring Z_n with steps +-1, and S_n with all transpositions."""
import itertools
from fractions import Fraction
import numpy as np


def hungarian(cost):
    """Minimum-cost perfect matching on a square integer matrix (Kuhn-Munkres, O(n^3))."""
    n = len(cost)
    INF = float("inf")
    u = [0] * (n + 1); v = [0] * (n + 1); p = [0] * (n + 1); way = [0] * (n + 1)
    for i in range(1, n + 1):
        p[0] = i; j0 = 0
        minv = [INF] * (n + 1); used = [False] * (n + 1)
        while True:
            used[j0] = True; i0 = p[j0]; delta = INF; j1 = 0
            for j in range(1, n + 1):
                if not used[j]:
                    cur = cost[i0 - 1][j - 1] - u[i0] - v[j]
                    if cur < minv[j]:
                        minv[j] = cur; way[j] = j0
                    if minv[j] < delta:
                        delta = minv[j]; j1 = j
            for j in range(n + 1):
                if used[j]:
                    u[p[j]] += delta; v[j] -= delta
                else:
                    minv[j] -= delta
            j0 = j1
            if p[j0] == 0:
                break
        while True:
            j1 = way[j0]; p[j0] = p[j1]; j0 = j1
            if j0 == 0:
                break
    return -v[0]


def curvature(nbrs, dist, x, y):
    A = [x] + nbrs(x); B = [y] + nbrs(y)
    cost = [[dist(a, b) for b in B] for a in A]
    w1 = Fraction(hungarian(cost), len(A))
    return 1 - w1 / dist(x, y)


def ring(n):
    nb = lambda x: [(x + 1) % n, (x - 1) % n]
    d = lambda a, b: min((a - b) % n, (b - a) % n)
    return nb, d, list(range(n))


def compose(p, q):  # (p q)(i) = p(q(i))
    return tuple(p[i] for i in q)


def inverse(p):
    r = [0] * len(p)
    for i, pi in enumerate(p):
        r[pi] = i
    return tuple(r)


def cycles(p):
    seen = set(); c = 0
    for i in range(len(p)):
        if i not in seen:
            c += 1; j = i
            while j not in seen:
                seen.add(j); j = p[j]
    return c


def sym(n):
    ts = []
    for a, b in itertools.combinations(range(n), 2):
        t = list(range(n)); t[a], t[b] = b, a; ts.append(tuple(t))
    nb = lambda x: [compose(x, t) for t in ts]
    d = lambda a, b: n - cycles(compose(inverse(a), b))
    return nb, d, list(itertools.permutations(range(n)))


def spectrum(nbrs, pts):
    idx = {p: i for i, p in enumerate(pts)}
    N = len(pts); P = np.zeros((N, N))
    for p in pts:
        S = [p] + nbrs(p)
        for q in S:
            P[idx[p], idx[q]] += 1.0 / len(S)
    ev = np.linalg.eigvals(P)
    ev = sorted(ev, key=lambda z: -abs(z))
    return max(abs(z) for z in ev if abs(z - 1) > 1e-9)


for n in [5, 7, 11, 13]:
    nb, d, pts = ring(n)
    k = curvature(nb, d, 0, 1)
    print(f"ring Z_{n}: curvature on an edge = {k}; largest |mu| below 1 = {spectrum(nb, pts):.6f}")
for n in [3, 4, 5]:
    nb, d, pts = sym(n)
    e = tuple(range(n)); t = list(range(n)); t[0], t[1] = 1, 0; t = tuple(t)
    k = curvature(nb, d, e, t)
    # check every edge from the identity has the same value (it must, by symmetry)
    ks = {curvature(nb, d, e, s) for s in nb(e)}
    print(f"S_{n} transpositions: curvature on an edge = {k} = {float(k):.6f} (edges from e: {sorted(ks)}); "
          f"1 - kappa = {float(1 - k):.6f}; largest |mu| below 1 = {spectrum(nb, pts):.6f}")

# continuous-time reading: each move at rate 1, generator L = sum_t (R_t - I); the lazy chain is I + L/(k+1), so the
# curvature per move is (k+1)*kappa and the gap per move is (k+1)*(1 - largest positive mu below 1).
def positive_gap(nbrs, pts):
    idx = {p: i for i, p in enumerate(pts)}
    N = len(pts); P = np.zeros((N, N))
    for p in pts:
        S = [p] + nbrs(p)
        for q in S:
            P[idx[p], idx[q]] += 1.0 / len(S)
    ev = sorted(np.linalg.eigvalsh((P + P.T) / 2))
    return 1 - ev[-2], ev[0]


print("per move (continuous time):")
for n in [7, 11, 13]:
    nb, d, pts = ring(n)
    g, lo = positive_gap(nb, pts)
    print(f"  ring Z_{n}: curvature 0, gap per move {3 * g:.6f} (= 2(1 - cos(2 pi/n)) = {2 * (1 - np.cos(2 * np.pi / n)):.6f})")
for n in [3, 4, 5, 6]:
    nb, d, pts = sym(n)
    e = tuple(range(n)); t = list(range(n)); t[0], t[1] = 1, 0; t = tuple(t)
    k = n * (n - 1) // 2
    kap = curvature(nb, d, e, t)
    g, lo = positive_gap(nb, pts)
    print(f"  S_{n}: k = {k}, curvature per move (k+1)*kappa = {(k + 1) * kap}, gap per move {(k + 1) * g:.6f}, "
          f"lowest mu {lo:.6f} = -(k-1)/(k+1) = {-(k - 1) / (k + 1):.6f}")
