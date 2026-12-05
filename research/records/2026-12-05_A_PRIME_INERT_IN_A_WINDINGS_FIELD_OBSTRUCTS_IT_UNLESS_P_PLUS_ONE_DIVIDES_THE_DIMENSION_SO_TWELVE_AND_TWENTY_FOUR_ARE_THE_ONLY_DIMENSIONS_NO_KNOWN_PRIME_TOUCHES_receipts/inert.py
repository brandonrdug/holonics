#!/usr/bin/env python3
"""Receipt: a prime inert in a winding's field obstructs it unless p + 1 divides the dimension.

Very general principally polarized abelian variety of dimension g; ch = sum_j s_j theta_j, theta_j = Theta^j/j!.
c_k = n_k theta_k with n_k = k! e_k (Newton, power sums p_k = s_k), an integer polynomial in s.
Known divisibility of algebraic classes (read at source, proofs not checked):
  2 | n_k for 2 <= k <= g-1, g >= 4 (Engel-de Gaay Fortman-Schreieder, arXiv 2507.15704);
  p | n_k for primes p <= (k+1)/2, k < g (Engel-Schreieder, arXiv 2606.31894, Thm 1.1).
Applied to an object and every image under twist T and Mukai's transform S.
n_k mod p depends only on s mod p, and T, S act on F_p^(g+1); the orbit modulo p is closed exhaustively.

1. Table of rank-two windings (c1 = a Theta, c2 = c Theta^2, Delta = 4c - a^2) by dimension, g = 4..12.
2. The law against the exhaustive computation, g = 4..18, Delta <= 100.
3. The dimension-six witness: T S T (2 cos Theta) and its fifth class.
4. The circle law in F_{p^2}, p = 2, 3, 5, 7.
5. Dimensions where every prime with 2p <= g has p + 1 | g, up to g = 10^4.
Pure Python.
"""
from fractions import Fraction as Fr
from math import comb, factorial
import time

t0 = time.time()
out = []
P = out.append

def n_all(s, g):
    e = [Fr(1)]
    for k in range(1, g + 1):
        acc = Fr(0)
        for i in range(1, k + 1):
            acc += (-1) ** (i - 1) * e[k - i] * s[i]
        e.append(acc / k)
    res = [factorial(k) * e[k] for k in range(g + 1)]
    assert all(x.denominator == 1 for x in res)
    return [int(x) for x in res]

def T(s, g, p):
    return tuple(sum(comb(n, j) * s[j] for j in range(n + 1)) % p for n in range(g + 1))

def S(s, g, p):
    return tuple(((-1) ** k * s[g - k]) % p for k in range(g + 1))

def ks_for(g, p):
    if p == 2:
        return [k for k in range(2, g)] if g >= 4 else []
    return [k for k in range(2, g) if p <= (k + 1) / 2]

def passes_at(s0, g, p):
    ks = ks_for(g, p)
    if not ks:
        return True
    start = tuple(x % p for x in s0)
    seen = {start}
    frontier = [start]
    while frontier:
        new = []
        for x in frontier:
            for y in (T(x, g, p), S(x, g, p)):
                if y not in seen:
                    seen.add(y)
                    new.append(y)
        frontier = new
    return all(n_all(x, g)[k] % p == 0 for x in seen for k in ks)

def chord(a, c, g):
    s = [2, a]
    for j in range(2, g + 1):
        s.append(a * s[-1] - c * s[-2])
    return tuple(s)

def kron(D, p):
    if p == 2:
        if D % 2 == 0:
            return 0
        return 1 if D % 8 in (1, 7) else -1
    if D % p == 0:
        return 0
    return 1 if pow(D % p, (p - 1) // 2, p) == 1 else -1

PRIMES = [2, 3, 5, 7, 11, 13]

def computed(D, g):
    a = 0 if D % 4 == 0 else 1
    c = (D + a * a) // 4
    return all(passes_at(chord(a, c, g), g, p) for p in PRIMES)

def law(D, g):
    for p in PRIMES:
        if ks_for(g, p) and kron(-D, p) == -1 and g % (p + 1):
            return False
    return True

# 1. Table
DS = [D for D in range(3, 41) if D % 4 in (0, 3)]
P("1. Rank-two windings that pass every known integral obstruction (+) and that fail (.)")
P("   Delta: " + " ".join(f"{D:3d}" for D in DS))
for g in range(4, 13):
    P(f"   g={g:2d}: " + " ".join("  +" if computed(D, g) else "  ." for D in DS))

# 2. The law
P("")
mism = total = 0
for g in range(4, 19):
    for D in range(3, 101):
        if D % 4 not in (0, 3):
            continue
        total += 1
        if computed(D, g) != law(D, g):
            mism += 1
            P(f"   MISMATCH g={g} Delta={D}")
P(f"2. The law (inert p with 2p <= g and p + 1 not dividing g obstructs; nothing else does) against the exhaustive")
P(f"   computation: {total} pairs (g = 4..18, Delta <= 100), {mism} mismatches")
assert mism == 0

# 3. Dimension-six witness
P("")
def twist_int(s, g, k=1):
    return tuple(sum(comb(n, j) * k ** (n - j) * s[j] for j in range(n + 1)) for n in range(g + 1))
def fourier_int(s, g):
    return tuple((-1) ** k * s[g - k] for k in range(g + 1))
s = chord(0, 1, 6)
w = twist_int(fourier_int(twist_int(s, 6), 6), 6)
n = n_all(w, 6)
P(f"3. g = 6: 2 cos Theta = {s}; T S T gives {w}; n_5 = {n[5]} (mod 3 = {n[5] % 3}); curves need 6 | n_5")
assert w == (0, 8, 8, 4, 0, -2, -2) and n[5] == 3920 and n[5] % 3 != 0
fifth = w[1] ** 5 - 10 * w[1] ** 3 * w[2] + 15 * w[1] * w[2] ** 2 + 20 * w[1] ** 2 * w[3] - 20 * w[2] * w[3] - 30 * w[1] * w[4] + 24 * w[5]
assert fifth == n[5]
P(f"   Newton's closed form for n_5 agrees: {fifth}")

# 4. Circle law
P("")
P("4. The circle law: x^g in F_p for every x in F_(p^2)^*  iff  (p + 1) | g")
def field(p):
    # F_p[t]/(t^2 - r) with r a non-residue (p odd); F_4 = F_2[t]/(t^2 + t + 1)
    if p == 2:
        def mul(x, y):
            a, b = x; c, d = y
            # (a + b t)(c + d t), t^2 = t + 1
            return ((a * c + b * d) % 2, (a * d + b * c + b * d) % 2)
    else:
        r = next(r for r in range(2, p) if pow(r, (p - 1) // 2, p) == p - 1)
        def mul(x, y):
            a, b = x; c, d = y
            return ((a * c + r * b * d) % p, (a * d + b * c) % p)
    elems = [(a, b) for a in range(p) for b in range(p) if (a, b) != (0, 0)]
    return mul, elems
for p in (2, 3, 5, 7):
    mul, elems = field(p)
    def pw(x, g):
        y = (1, 0)
        for _ in range(g):
            y = mul(y, x)
        return y
    good = [g for g in range(1, 3 * (p + 1) + 1) if all(pw(x, g)[1] == 0 for x in elems)]
    assert good == [g for g in range(1, 3 * (p + 1) + 1) if g % (p + 1) == 0]
    P(f"   p = {p}: the circle has {p + 1} points; g-th powers all land in F_p for g in {good}")

# 5. Free dimensions
P("")
N = 10000
sieve = bytearray([1]) * (N + 1)
sieve[0] = sieve[1] = 0
for i in range(2, int(N ** 0.5) + 1):
    if sieve[i]:
        sieve[i * i::i] = bytearray(len(sieve[i * i::i]))
primes = [i for i in range(N + 1) if sieve[i]]
free = [g for g in range(4, N + 1) if all(g % (p + 1) == 0 for p in primes if 2 * p <= g)]
P(f"5. Dimensions 4 <= g <= {N} where p + 1 divides g for every prime p with 2p <= g: {free}")
assert free == [12, 24]
divs = [d for d in range(3, 25) if 24 % d == 0]
P(f"   divisors d >= 3 of 24: {divs}; d - 1: {[d - 1 for d in divs]}, all prime")
print("\n".join(out))
