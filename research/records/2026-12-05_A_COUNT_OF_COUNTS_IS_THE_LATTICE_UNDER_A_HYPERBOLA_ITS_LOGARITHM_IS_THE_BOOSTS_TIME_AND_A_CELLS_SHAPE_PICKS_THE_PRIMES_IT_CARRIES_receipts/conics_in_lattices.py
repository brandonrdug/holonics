"""Conics in lattices, written from scratch (no number-theory library).

1. A count of counts is the lattice under a hyperbola: sum_{n<=N} d(n) = sum_{d<=N} floor(N/d) = 2 sum_{d<=s} floor(N/d) - s^2,
   s = isqrt(N) (the s x s square is the joint both halves count). Main term N log N + (2 gamma - 1) N; the error against N^(1/4).
2. The lattice inside a conic: x^2 + y^2 <= N (square cell, area pi N) and x^2 + xy + y^2 <= N (hexagonal cell, area 2 pi N/sqrt 3);
   the error against N^(1/4). Both read in the shells b^x for b = 2, 3, 5, 7.
3. Which primes a cell's conic carries: square cell splits p = 1 mod 4, hexagonal p = 1 mod 3. Discriminant -23 has three cells:
   x^2 + xy + 6y^2 (symmetric) and the mirror pair 2x^2 +- xy + 3y^2 (chiral). A split prime goes to the symmetric cell iff
   x^3 - x - 1 splits completely mod p. Shares per 2^x shell, and a test that no modulus m <= 360 separates the two cells.
4. The boost of x^2 - 2y^2 = 1: (x, y) -> (3x + 4y, 2x + 3y); solutions up to X count log X / log(3 + 2 sqrt 2).
"""
import math
from math import isqrt

GAMMA = 0.5772156649015329

def divisor_sum(N):
    s = isqrt(N)
    return 2 * sum(N // d for d in range(1, s + 1)) - s * s

def divisor_sum_slow(N):
    return sum(N // d for d in range(1, N + 1))

def circle_count(N):  # x^2 + y^2 <= N
    s = isqrt(N)
    return sum(2 * isqrt(N - x * x) + 1 for x in range(-s, s + 1))

def hex_count(N):  # x^2 + xy + y^2 <= N  <=>  (2x + y)^2 + 3 y^2 <= 4N
    tot = 0
    ymax = isqrt(4 * N // 3)
    for y in range(-ymax, ymax + 1):
        r = 4 * N - 3 * y * y
        if r < 0:
            continue
        t = isqrt(r)            # |2x + y| <= t
        lo = math.ceil((-t - y) / 2)
        hi = math.floor((t - y) / 2)
        tot += hi - lo + 1
    return tot

for N in (1, 2, 10, 97, 1000, 4096):
    assert divisor_sum(N) == divisor_sum_slow(N)
print("hyperbola identity checked at N = 1, 2, 10, 97, 1000, 4096")

def circle_half(N):
    s = isqrt(N)
    tot = 0.0
    for x in range(0, s + 1):
        v = N - x * x
        t = isqrt(v)
        c = 2 * t + 1 - (1 if t * t == v else 0)   # interior points plus half of the two boundary points
        if t * t == v and t == 0:
            c = 0.5
        tot += c if x == 0 else 2 * c
    return tot

def hex_half(N):
    tot = 0.0
    ymax = isqrt(4 * N // 3)
    for y in range(-ymax, ymax + 1):
        r = 4 * N - 3 * y * y
        if r < 0:
            continue
        t = isqrt(r)
        lo = math.ceil((-t - y) / 2)
        hi = math.floor((t - y) / 2)
        n_in = hi - lo + 1
        if t * t == r:   # boundary points among the counted: u = 2x + y = +-t with u = y mod 2
            nb = sum(1 for u in ({t, -t}) if (u - y) % 2 == 0)
            n_in -= nb / 2
        tot += n_in
    return tot

def hyper_half(N):
    d = sum(2 for k in range(1, isqrt(N) + 1) if N % k == 0) - (1 if isqrt(N) ** 2 == N else 0)
    return divisor_sum(N) - d / 2

print("\n== 1-2. Lattice under the hyperbola and inside two conics, by shells b^x (errors over N^(1/4))")
signs = []
print("(points on the conic weigh 1/2)")
print(f"{'b^x':>12} {'N':>12} {'Delta_div/N^1/4':>16} {'P_square/N^1/4':>16} {'P_hex/N^1/4':>14}")
for b in (2, 3, 5, 7):
    x = 2
    while b ** x <= 2 ** 26:
        N = b ** x
        D = hyper_half(N)
        dd = D - N * math.log(N) - (2 * GAMMA - 1) * N
        C = circle_half(N) if N <= 2 ** 24 else None
        H = hex_half(N) if N <= 2 ** 24 else None
        signs.append((b, x, dd > 0, (C - math.pi * N) < 0 if C is not None else None))
        ps = (C - math.pi * N) / N ** 0.25 if C is not None else float('nan')
        ph = (H - 2 * math.pi * N / math.sqrt(3)) / N ** 0.25 if H is not None else float('nan')
        print(f"{str(b)+'^'+str(x):>12} {N:>12} {dd / N ** 0.25:>16.3f} {ps:>16.3f} {ph:>14.3f}")
        x += 1

print(f"hyperbola error positive in {sum(1 for t in signs if t[2])} of {len(signs)} shells")
for b in (2, 3, 5, 7):
    ev = [t[3] for t in signs if t[0] == b and t[1] % 2 == 0 and t[1] >= 4 and t[3] is not None]
    od = [t[3] for t in signs if t[0] == b and t[1] % 2 == 1 and t[1] >= 4 and t[3] is not None]
    print(f"radix {b}: square-cell error negative in {sum(ev)} of {len(ev)} even shells, {sum(od)} of {len(od)} odd shells (x >= 4)")
# max |error|/N^(1/4) over all N up to 2^16, every N
mx_d = mx_c = mx_h = 0.0
for N in range(16, 2 ** 16 + 1):
    D = divisor_sum(N)
    mx_d = max(mx_d, abs(D - N * math.log(N) - (2 * GAMMA - 1) * N) / N ** 0.25)
for N in range(16, 2 ** 14 + 1):
    mx_c = max(mx_c, abs(circle_count(N) - math.pi * N) / N ** 0.25)
    mx_h = max(mx_h, abs(hex_count(N) - 2 * math.pi * N / math.sqrt(3)) / N ** 0.25)
print(f"(points on the conic counted whole) largest |error|/N^(1/4): divisor (every N in [16, 2^16]) {mx_d:.3f}; square conic (every N in [16, 2^14]) {mx_c:.3f}; "
      f"hexagonal {mx_h:.3f}")

print("\n== 3. Which primes each cell's conic carries")
LIM = 2 ** 21
sieve = bytearray([1]) * (LIM + 1)
sieve[0] = sieve[1] = 0
for i in range(2, isqrt(LIM) + 1):
    if sieve[i]:
        sieve[i * i::i] = bytearray(len(range(i * i, LIM + 1, i)))
primes = [i for i in range(LIM + 1) if sieve[i]]

def rep_count(p, a, b, c):  # number of (x, y) in Z^2 with a x^2 + b x y + c y^2 = p, D = b^2 - 4ac < 0
    D = b * b - 4 * a * c
    cnt = 0
    ymax = isqrt(4 * a * p // (-D))
    for y in range(-ymax, ymax + 1):
        r = 4 * a * p + D * y * y   # (2a x + b y)^2 = r
        if r < 0:
            continue
        t = isqrt(r)
        if t * t != r:
            continue
        for u in {t, -t}:
            if (u - b * y) % (2 * a) == 0:
                cnt += 1
    return cnt

def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1

def polmulmod(A, B, p):  # mod x^3 - x - 1, coefficients [c0, c1, c2]
    r = [0] * 5
    for i in range(3):
        for j in range(3):
            r[i + j] += A[i] * B[j]
    # x^4 = x^2 + x, x^3 = x + 1
    r[2] += r[4]; r[1] += r[4]
    r[1] += r[3]; r[0] += r[3]
    return [r[0] % p, r[1] % p, r[2] % p]

def cubic_splits(p):  # x^p == x mod (x^3 - x - 1, p)
    res, base, e = [1, 0, 0], [0, 1, 0], p
    while e:
        if e & 1:
            res = polmulmod(res, base, p)
        base = polmulmod(base, base, p)
        e >>= 1
    return res == [0, 1 % p, 0]

# cross-check against representation counts on small primes
mism = 0
for p in primes:
    if p > 30000:
        break
    if p in (2, 23):
        continue
    sym = rep_count(p, 1, 1, 6) > 0
    chi = rep_count(p, 2, 1, 3) > 0
    sq = rep_count(p, 1, 0, 1)
    hx = rep_count(p, 1, 1, 1)
    if sq != (8 if p % 4 == 1 else 0) or (p != 3 and hx != (12 if p % 3 == 1 else 0)):
        mism += 1
    if legendre(-23, p) == 1:
        if sym != cubic_splits(p) or chi == sym:
            mism += 1
    elif sym or chi:
        mism += 1
print(f"cross-check for p < 30000: square conic 8 points iff p = 1 mod 4, hexagonal 12 iff p = 1 mod 3, "
      f"-23 cells by the cubic: {mism} mismatches")

print(f"{'shell':>14} {'primes':>8} {'sq split':>9} {'hex split':>10} {'-23 inert':>10} {'-23 sym':>9} {'-23 chiral':>11}")
tot_sym = tot_chi = tot_in = 0
for x in range(5, 21):
    lo, hi = 2 ** x, 2 ** (x + 1)
    ps = [p for p in primes if lo <= p < hi]
    sq = sum(1 for p in ps if p % 4 == 1)
    hx = sum(1 for p in ps if p % 3 == 1)
    inert = sym = chi = 0
    for p in ps:
        if p == 23:
            continue
        if legendre(-23, p) == -1:
            inert += 1
        elif cubic_splits(p):
            sym += 1
        else:
            chi += 1
    tot_sym += sym; tot_chi += chi; tot_in += inert
    n = len(ps)
    print(f"[2^{x},2^{x+1}) {n:>8} {sq / n:>9.4f} {hx / n:>10.4f} {inert / n:>10.4f} {sym / n:>9.4f} {chi / n:>11.4f}")
T = tot_sym + tot_chi + tot_in
print(f"all shells: inert {tot_in / T:.4f} (1/2), symmetric {tot_sym / T:.4f} (1/6), chiral pair {tot_chi / T:.4f} (1/3)")

# no modulus separates the symmetric cell from the chiral pair
split = [p for p in primes if p > 23 and p < 2 ** 20 and legendre(-23, p) == 1]
symset = {p for p in split if cubic_splits(p)}
separating = []
for m in range(2, 361):
    classes = {}
    for p in split:
        k = p % m
        s, c = classes.get(k, (0, 0))
        classes[k] = (s + 1, c) if p in symset else (s, c + 1)
    pure = [k for k, (s, c) in classes.items() if (s == 0 or c == 0) and s + c >= 20]
    if pure:
        separating.append((m, pure[:3]))
print(f"moduli m in [2, 360] with a residue class (at least 20 split primes) holding only one of the two cells: "
      f"{len(separating)} {separating[:5]}")

print("\n== 4. The boost of x^2 - 2y^2 = 1")
x, y, k = 1, 0, 0
lam = 3 + 2 * math.sqrt(2)
rows = []
while x < 10 ** 15:
    assert x * x - 2 * y * y == 1
    rows.append((k, x, y, math.log(x) / math.log(lam) if x > 1 else 0.0))
    x, y, k = 3 * x + 4 * y, 2 * x + 3 * y, k + 1
for k, x, y, t in rows[:8]:
    print(f"step {k}: ({x}, {y})  log x / log(3+2sqrt2) = {t:.4f}")
print(f"... {len(rows)} solutions with 1 <= x < 10^15; boost determinant 3*3 - 4*2 = {3 * 3 - 4 * 2}, trace 6")

print("\n== 5. Where the error leans: the boundary resonates with the lattice at N = b m^2")
# Half-boundary counts (a point on the conic weighs 1/2), so Hardy's and Voronoi's series apply as written:
#   square    P(N) = N^(1/4)/pi            sum_n r2(n) n^(-3/4) cos(2 pi sqrt(nN) - 3pi/4)
#   hexagonal P(N) = N^(1/4)/(pi sqrt3/2)  sum_k r6(k) (4k/3)^(-3/4) cos(2 pi sqrt(4kN/3) - 3pi/4)
#   hyperbola D(N) = N^(1/4)/(pi sqrt2)    sum_n d(n) n^(-3/4) cos(4 pi sqrt(nN) - pi/4)
# Terms whose phase is a whole turn at N = b m^2 all point one way; the others average out over m.
import random

J = 200_000
spf = list(range(J + 1))
for i in range(2, isqrt(J) + 1):
    if spf[i] == i:
        for k in range(i * i, J + 1, i):
            if spf[k] == k:
                spf[k] = i

def factor(n):
    f = {}
    while n > 1:
        p = spf[n]
        f[p] = f.get(p, 0) + 1
        n //= p
    return f

def r2_of(f):
    out = 4
    for p, e in f.items():
        if p % 4 == 3 and e % 2:
            return 0
        if p % 4 == 1:
            out *= e + 1
    return out

def r6_of(f):
    out = 6
    for p, e in f.items():
        if p % 3 == 2 and e % 2:
            return 0
        if p % 3 == 1:
            out *= e + 1
    return out

def d_of(f):
    out = 1
    for e in f.values():
        out *= e + 1
    return out

def predicted(conic, b, Jmax):
    S = 0.0
    for j in range(1, Jmax + 1):
        f = factor(j)
        f = {p: 2 * e for p, e in f.items()}
        if conic == "hex":
            # resonant k: 4kN/3 square at N = b m^2  <=>  k = 3 b j^2 (b != 3), k = j^2 (b = 3)
            kb = {3: 1} if b == 1 else ({} if b == 3 else {3: 1, b: 1})
        else:
            kb = {} if b == 1 else {b: 1}
        for p, e in kb.items():
            f[p] = f.get(p, 0) + e
        k = 1
        for p, e in f.items():
            k *= p ** e
        if conic == "square":
            S += r2_of(f) * k ** -0.75
        elif conic == "hex":
            S += r6_of(f) * (4 * k / 3) ** -0.75
        else:
            S += d_of(f) * k ** -0.75
    if conic == "square":
        return -math.sqrt(0.5) / math.pi * S
    if conic == "hex":
        return -math.sqrt(0.5) * 2 / (math.pi * math.sqrt(3)) * S
    return math.sqrt(0.5) / (math.pi * math.sqrt(2)) * S

def area(conic, N):
    if conic == "square":
        return math.pi * N
    if conic == "hex":
        return 2 * math.pi * N / math.sqrt(3)
    return N * math.log(N) + (2 * GAMMA - 1) * N

count = {"square": circle_half, "hex": hex_half, "hyper": hyper_half}
rng = random.Random(1205)
M1, M2 = 300, 800
print("predicted: the resonant terms summed with n <= N (j <= m), averaged over the same m; (all j): the full sum to j = 2e5")
print(f"{'conic':>7} {'b':>3} {'resonant mean':>14} {'se':>6} {'predicted':>10} {'(all j)':>8} {'control mean':>13} {'se':>6}")
for conic in ("square", "hex", "hyper"):
    for b in (1, 2, 3, 5, 7, 11, 13):
        vals = []
        for m in range(M1, M2):
            N = b * m * m
            vals.append((count[conic](N) - area(conic, N)) / N ** 0.25)
        ctrl = []
        for _ in range(M2 - M1):
            N = rng.randrange(b * M1 * M1, b * M2 * M2)
            ctrl.append((count[conic](N) - area(conic, N)) / N ** 0.25)
        mu = sum(vals) / len(vals)
        se = (sum((v - mu) ** 2 for v in vals) / (len(vals) - 1)) ** 0.5 / len(vals) ** 0.5
        cm = sum(ctrl) / len(ctrl)
        cse = (sum((v - cm) ** 2 for v in ctrl) / (len(ctrl) - 1)) ** 0.5 / len(ctrl) ** 0.5
        pr_all = predicted(conic, b, J)
        pr_tr = sum(predicted(conic, b, m) for m in range(M1, M2)) / (M2 - M1)
        print(f"{conic:>7} {b:>3} {mu:>14.3f} {se:>6.3f} {pr_tr:>10.3f} {pr_all:>8.3f} {cm:>13.3f} {cse:>6.3f}")
