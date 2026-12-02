"""Synthetic checks for the record of 2026-12-01 on squares that close up to a gyration and on tiling by coprime periods.
The guesses are fixed in GUESSES.md (23:13 UTC, before this file was written).

  T1  a square of place moves closes up to its commutator, the screw by twice the lag; content reads it flat;
  T2  the division chart's carry is a 2-cocycle whose class has order gcd(m, n);
  T3  the Cooley-Tukey twiddle is the carry's phase, and the residue chart of coprime periods needs none;
  T4  a lag carried by a launch: two source tiles in the division chart, one constant shift per axis in the residue chart;
  T5  dealing a stream to threads: by residue, by the golden stride, at random.

Everything is synthetic; no state of the machine is read.
"""

import itertools
import math

import numpy as np


def reverse(a, j):
    return 2 * a - j


def copy(d, j):
    return j + d


def t1(rows=2000, seed=20261201):
    rng = np.random.default_rng(seed)
    place_turn_2d = content_flat = rot_turn_2d = rot_closes = rot_rows = 0
    for _ in range(rows):
        L = int(rng.integers(3, 13))
        d = int(rng.integers(1, 51))
        a = int(rng.integers(-100, 101))
        js = np.arange(-60, 61)
        cr = np.array([copy(d, reverse(a, j)) for j in js])
        rc = np.array([reverse(a, copy(d, j)) for j in js])
        place_turn_2d += bool(np.all(cr - rc == 2 * d))
        items = list(rng.integers(0, 26, L))
        copy_then_reverse = list(reversed(list(items)))  # copy is the identity on content
        reverse_then_copy = list(list(reversed(items)))
        content_flat += copy_then_reverse == reverse_then_copy
        # rotation by d on the list: out[k] = items[(k + d) % L]
        rot = lambda xs, s: [xs[(k + s) % len(xs)] for k in range(len(xs))]
        p = list(reversed(rot(items, d)))  # rotate, then reverse
        q = rot(list(reversed(items)), d)  # reverse, then rotate
        if (2 * d) % L != 0 and len(set(items)) == L:
            rot_rows += 1
            rot_turn_2d += p == rot(q, (-2 * d) % L) or p == rot(q, (2 * d) % L)
            # undo the predicted turn: q rotated by the gyration gives p
            rot_closes += rot(q, (2 * d) % L) == p or rot(q, (-2 * d) % L) == p
    return {"rows": rows, "place_maps_differ_by_2d": place_turn_2d, "content_flat": content_flat,
            "rotate_rows_with_distinct_items_and_2d_not_0": rot_rows, "rotate_square_off_by_2d": rot_turn_2d,
            "rotate_square_closes_once_degyrated": rot_closes}


def is_coboundary(c, m, n):
    """Is c(a, b) = f(a) + f(b) - f((a + b) mod n) mod m for some f: Z/n -> Z/m? (f(0) = 0 is forced.)"""
    for tail in itertools.product(range(m), repeat=n - 1):
        f = (0,) + tail
        if all((f[a] + f[b] - f[(a + b) % n] - c[a][b]) % m == 0 for a in range(n) for b in range(n)):
            return True
    return False


def t2():
    rows = []
    for m in range(2, 7):
        for n in range(2, 7):
            carry = [[(a + b) // n for b in range(n)] for a in range(n)]
            order = None
            for k in range(1, m + 1):
                if is_coboundary([[k * x % m for x in r] for r in carry], m, n):
                    order = k
                    break
            rows.append((m, n, math.gcd(m, n), order == 1, order))
    agree_cob = sum((g == 1) == cob for _, _, g, cob, _ in rows)
    agree_order = sum(g == o for _, _, g, _, o in rows)
    return {"pairs": len(rows), "coboundary_iff_coprime": agree_cob, "class_order_is_gcd": agree_order,
            "table": [(m, n, g, o) for m, n, g, _, o in rows]}


def dft(x):
    N = len(x)
    k = np.arange(N)
    return np.exp(-2j * np.pi * np.outer(k, k) / N) @ x


def two_axis(x, N1, N2, chart, twiddle):
    N = N1 * N2
    if chart == "division":
        # n = N2 n1 + n2, k = k1 + N1 k2
        A = np.array([[x[N2 * n1 + n2] for n2 in range(N2)] for n1 in range(N1)])
        B = np.array([dft(A[:, n2]) for n2 in range(N2)]).T  # over n1: index k1
        if twiddle:
            B = B * np.exp(-2j * np.pi * np.outer(np.arange(N1), np.arange(N2)) / N)  # w_N^(n2 k1)
        C = np.array([dft(B[k1, :]) for k1 in range(N1)])  # over n2: index k2
        X = np.zeros(N, complex)
        for k1 in range(N1):
            for k2 in range(N2):
                X[k1 + N1 * k2] = C[k1, k2]
        return X
    # residue chart (Good-Thomas): n = (N2 n1 + N1 n2) mod N, k = CRT(k1, k2)
    u = pow(N2, -1, N1)
    v = pow(N1, -1, N2)
    A = np.array([[x[(N2 * n1 + N1 * n2) % N] for n2 in range(N2)] for n1 in range(N1)])
    B = np.array([dft(A[:, n2]) for n2 in range(N2)]).T
    C = np.array([dft(B[k1, :]) for k1 in range(N1)])
    X = np.zeros(N, complex)
    for k1 in range(N1):
        for k2 in range(N2):
            X[(N2 * u * k1 + N1 * v * k2) % N] = C[k1, k2]
    return X


def t3(seed=7):
    rng = np.random.default_rng(seed)
    out = {}
    for N1, N2 in [(3, 4), (4, 5), (5, 7), (7, 8), (8, 9)]:
        x = rng.normal(size=N1 * N2) + 1j * rng.normal(size=N1 * N2)
        ref = dft(x)
        out[(N1, N2)] = {
            "residue_no_twiddle": float(np.abs(two_axis(x, N1, N2, "residue", False) - ref).max()),
            "division_twiddle": float(np.abs(two_axis(x, N1, N2, "division", True) - ref).max()),
            "division_no_twiddle": float(np.abs(two_axis(x, N1, N2, "division", False) - ref).max()),
        }
    for N1, N2 in [(4, 6), (6, 9)]:
        N = N1 * N2
        image = {(N2 * n1 + N1 * n2) % N for n1 in range(N1) for n2 in range(N2)}
        out[(N1, N2)] = {"residue_map_bijective": len(image) == N}
    return out


def t4():
    out = {}
    for m, n in [(5, 7), (7, 9), (8, 32), (9, 16)]:
        N = m * n
        div_two = div_one = res_const = 0
        for d in range(1, N):
            # division chart: place x = n*q + r; tile q holds places n*q .. n*q + n - 1; place x reads x - d
            sources = {(q, ((n * q + r - d) % N) // n) for q in range(m) for r in range(n)}
            per_tile = [len({s for (qq, s) in sources if qq == q}) for q in range(m)]
            if d % n == 0:
                div_one += all(c == 1 for c in per_tile)
            else:
                div_two += all(c == 2 for c in per_tile)
            if math.gcd(m, n) == 1:
                # residue chart: thread (x mod m, x mod n) reads the thread of x - d
                shifts = {(((x % m) - ((x - d) % N) % m) % m, ((x % n) - ((x - d) % N) % n) % n) for x in range(N)}
                res_const += shifts == {(d % m, d % n)}
        lags_not_div = sum(1 for d in range(1, N) if d % n)
        out[(m, n)] = {"lags": N - 1, "division_two_sources_when_n_not_dividing_d": f"{div_two}/{lags_not_div}",
                       "division_one_source_when_n_divides_d": f"{div_one}/{N - 1 - lags_not_div}",
                       "residue_one_constant_shift": f"{res_const}/{N - 1}" if math.gcd(m, n) == 1 else "not coprime"}
    return out


def t5(N=10_000, T=80, seed=3):
    phi = (1 + 5 ** 0.5) / 2
    rng = np.random.default_rng(seed)
    deals = {
        "residue": [k % T for k in range(N)],
        "golden": [int(T * ((k * phi) % 1.0)) for k in range(N)],
        "random": list(rng.integers(0, T, N)),
    }
    out = {}
    for name, deal in deals.items():
        counts = np.zeros(T)
        worst = 0.0
        for k, t in enumerate(deal, start=1):
            counts[t] += 1
            worst = max(worst, float(np.abs(counts - k / T).max()))
        out[name] = round(worst, 3)
    return out


if __name__ == "__main__":
    print("T1", t1())
    r2 = t2()
    print("T2", {k: v for k, v in r2.items() if k != "table"})
    print("T2 table (m, n, gcd, least k)", r2["table"])
    for k, v in t3().items():
        print("T3", k, v)
    for k, v in t4().items():
        print("T4", k, v)
    print("T5 worst distance from the mean over every prefix", t5())
