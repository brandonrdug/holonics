"""The kernel of contraction with a Chern character on HT^2 of a principally polarized abelian g-fold, for characters that are
polynomials in Theta: ch = sum_k s_k Theta^k / k!. Exact arithmetic on the exterior algebra of H^1 = A + B (a_i of type (1,0),
b_i of type (0,1)), Theta = sum a_i b_i, [pt] = Theta^g / g!. HT^2 = H^2(O) + H^1(T) + H^0(wedge^2 T) acts by
  b_i b_j  : x -> b_i b_j x,     b_i (x) d_j : x -> b_i (iota_{a_j} x),     d_i d_j : x -> iota_{a_i} iota_{a_j} x.
Claim checked here: ker = S^2 B + wedge^2 B (x) ker(H), H the (g-1) x 3 Hankel matrix [s_k, s_(k+1), s_(k+2)] (up to the sign of
a column), so on a secant line with trace T and norm N it has dimension g^2, the dimension of the Weil period domain."""
from fractions import Fraction as F
from itertools import combinations
from math import factorial


def wedge_gen(g_idx, form):
    out = {}
    for mon, c in form.items():
        if g_idx in mon:
            continue
        pos = sum(1 for m in mon if m < g_idx)
        new = tuple(sorted(mon + (g_idx,)))
        out[new] = out.get(new, 0) + (-1) ** pos * c
    return {k: v for k, v in out.items() if v}


def iota(g_idx, form):
    out = {}
    for mon, c in form.items():
        if g_idx not in mon:
            continue
        pos = mon.index(g_idx)
        new = mon[:pos] + mon[pos + 1:]
        out[new] = out.get(new, 0) + (-1) ** pos * c
    return {k: v for k, v in out.items() if v}


def add(f, h, c=1):
    out = dict(f)
    for k, v in h.items():
        out[k] = out.get(k, 0) + c * v
    return {k: v for k, v in out.items() if v}


def mul(f, h):
    out = {}
    for m1, c1 in f.items():
        for m2, c2 in h.items():
            if set(m1) & set(m2):
                continue
            seq = list(m1 + m2)
            sign = 1
            for i in range(len(seq)):
                for j in range(i + 1, len(seq)):
                    if seq[i] > seq[j]:
                        sign = -sign
            k = tuple(sorted(seq))
            out[k] = out.get(k, 0) + sign * c1 * c2
    return {k: v for k, v in out.items() if v}


def rank_and_kernel(rows):
    """rows: list of dict vectors; returns rank and a basis of {coefficient vectors c : sum c_i rows_i = 0}."""
    keys = sorted({k for r in rows for k in r})
    n = len(rows)
    M = [[F(r.get(k, 0)) for k in keys] + [F(int(i == j)) for j in range(n)] for i, r in enumerate(rows)]
    m = len(keys)
    piv_row = 0
    for col in range(m):
        p = next((r for r in range(piv_row, n) if M[r][col] != 0), None)
        if p is None:
            continue
        M[piv_row], M[p] = M[p], M[piv_row]
        for r in range(n):
            if r != piv_row and M[r][col] != 0:
                f = M[r][col] / M[piv_row][col]
                M[r] = [a - f * b for a, b in zip(M[r], M[piv_row])]
        piv_row += 1
    kernel = [row[m:] for row in M[piv_row:]]
    return piv_row, kernel


def run(g, s, label):
    A = list(range(g)); B = list(range(g, 2 * g))
    theta = {}
    for i in range(g):
        theta = add(theta, {(A[i], B[i]): 1})
    powers = [{(): F(1)}]
    for k in range(1, g + 1):
        powers.append(mul(powers[-1], theta))
    ch = {}
    for k, sk in enumerate(s):
        ch = add(ch, {m: F(c) * sk / factorial(k) for m, c in powers[k].items()})
    basis, names = [], []
    for i, j in combinations(range(g), 2):
        basis.append(wedge_gen(B[i], wedge_gen(B[j], ch))); names.append(f"b{i}b{j}")
    for i in range(g):
        for j in range(g):
            basis.append(wedge_gen(B[i], iota(A[j], ch))); names.append(f"b{i}d{j}")
    for i, j in combinations(range(g), 2):
        basis.append(iota(A[i], iota(A[j], ch))); names.append(f"d{i}d{j}")
    r, ker = rank_and_kernel(basis)
    # the wedge^2 slice at (0, 1): span of b0b1, b0d1 - b1d0, d0d1
    slice_rows = [basis[names.index("b0b1")],
                  add(basis[names.index("b0d1")], basis[names.index("b1d0")], -1),
                  basis[names.index("d0d1")]]
    _, sl = rank_and_kernel(slice_rows)
    sl_txt = "; ".join("(" + ", ".join(str(v) for v in vec) + ")" for vec in sl) or "none"
    # the symmetric part: b_i d_j + b_j d_i and b_i d_i
    sym_ok = all(not add(basis[names.index(f"b{i}d{j}")], basis[names.index(f"b{j}d{i}")]) for i in range(g) for j in range(i, g))
    ht1 = [wedge_gen(B[i], ch) for i in range(g)] + [iota(A[j], ch) for j in range(g)]
    r1, _ = rank_and_kernel(ht1)
    print(f"g = {g}, {label}: s = {tuple(str(x) for x in s)}; dim HT^2 = {len(basis)}; rank = {r}; kernel = {len(basis) - r} "
          f"(g^2 = {g * g}); S^2 B in kernel: {sym_ok}; wedge^2 slice kernel (x, y, z) = {sl_txt}; "
          f"contraction on HT^1 (dim {2 * g}) has rank {r1}")


if __name__ == "__main__":
    for d in (1, 2, 3):
        run(3, [F(1), F(1), F(-d), F(-d)], f"Markman's F1 = I(C_1..C_{d + 1})(Theta) over Q(sqrt -{d}), T = 0, N = {d}")
    run(3, [F(1), F(0), F(-1), F(2)], "I_C (not twisted)")
    run(3, [F(1), F(2), F(3), F(5)], "an arbitrary character")
    for s, lab in [((1, 1, 0, -1, -1), "I(W2 + C)(Theta) over Q(sqrt -3), T = N = 1"),
                   ((1, 1, -1, -1, 1), "two W2 + 4 points over Q(i), T = 0, N = 1"),
                   ((1, 1, -2, -2, 4), "three W2 + 12 points over Q(sqrt -2), T = 0, N = 2"),
                   ((1, 1, -1, -3, -1), "two W2 + two C + 4 points over Q(sqrt -7), T = 1, N = 2"),
                   ((1, 0, -2, 0, 4), "the real part of exp(sqrt(-2) Theta)"),
                   ((1, 2, 3, 5, 7), "an arbitrary character (not on a secant)"),
                   ((1, 1, 1, 1, 1), "exp(Theta) (degenerate: T^2 = 4N)")]:
        run(4, [F(x) for x in s], lab)
