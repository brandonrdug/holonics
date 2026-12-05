"""Primes in the shells [b^x, b^(x+1)) of a radix b: count against li, the largest gap against log^2, and the colors
(residue classes mod b among the units) with their lead. Sieve to N = 10^7, written from scratch."""
import math

N = 10_000_000
sieve = bytearray([1]) * (N + 1)
sieve[0] = sieve[1] = 0
for i in range(2, int(N ** 0.5) + 1):
    if sieve[i]:
        sieve[i * i::i] = bytearray(len(range(i * i, N + 1, i)))
primes = [i for i in range(N + 1) if sieve[i]]

def li(x):  # offset logarithmic integral by Ramanujan's series
    if x < 2:
        return 0.0
    L = math.log(x)
    term, tot = 1.0, 0.0
    for n in range(1, 200):
        term *= L / n
        inner = sum(1.0 / (2 * j + 1) for j in range((n - 1) // 2 + 1))
        tot += ((-1) ** (n - 1)) * term / (2 ** (n - 1)) * inner
    return 0.5772156649015329 + math.log(L) + math.sqrt(x) * tot - 1.0451637801174928

def is_square_mod(a, p):
    return pow(a, (p - 1) // 2, p) == 1

for b in (2, 3, 5, 7):
    print(f"== radix {b}")
    x = 1
    while b ** (x + 1) <= N:
        lo, hi = b ** x, b ** (x + 1)
        ps = [p for p in primes if lo <= p < hi]
        cnt = len(ps)
        expect = li(hi) - li(lo)
        rh = math.sqrt(hi) * math.log(hi) / (8 * math.pi)   # Schoenfeld's RH band at the shell's end
        gap = max((ps[i + 1] - ps[i] for i in range(len(ps) - 1)), default=0)
        cram = gap / math.log(hi) ** 2
        colors = ""
        if b > 2:
            cls = {}
            for p in ps:
                if p % b:
                    cls[p % b] = cls.get(p % b, 0) + 1
            sq = sum(v for k, v in cls.items() if is_square_mod(k, b))
            nsq = sum(v for k, v in cls.items() if not is_square_mod(k, b))
            colors = f" colors {dict(sorted(cls.items()))} non-square lead {nsq - sq}"
        if cnt >= 10:
            print(f" shell {x:2d} [{lo}, {hi}): primes {cnt}, li {expect:.1f}, off {cnt - expect:+.1f} (RH band {rh:.1f}), "
                  f"largest gap {gap} = {cram:.2f} log^2{colors}")
        x += 1

# Riemann's R(x) = sum mu(n)/n li(x^(1/n)): the prime powers counted again, removed
def mobius(n):
    m, k, r = n, 2, 1
    while k * k <= m:
        if m % k == 0:
            m //= k
            if m % k == 0:
                return 0
            r = -r
        k += 1
    return -r if m > 1 else r

def R(x):
    return sum(mobius(n) / n * li(x ** (1.0 / n)) for n in range(1, 40) if x ** (1.0 / n) >= 2)

print("== the shell deficit is the prime powers: off against li, and against Riemann's R")
for b in (2, 3, 5, 7):
    offs_li, offs_R = [], []
    x = 1
    while b ** (x + 1) <= N:
        lo, hi = b ** x, b ** (x + 1)
        cnt = sum(1 for p in primes if lo <= p < hi)
        if cnt >= 100:
            offs_li.append(cnt - (li(hi) - li(lo)))
            offs_R.append(cnt - (R(hi) - R(lo)))
        x += 1
    neg_li = sum(1 for o in offs_li if o < 0)
    neg_R = sum(1 for o in offs_R if o < 0)
    print(f" radix {b}: shells {len(offs_li)}; below li {neg_li}, mean off {sum(offs_li)/len(offs_li):+.1f}; "
          f"below R {neg_R}, mean off {sum(offs_R)/len(offs_R):+.1f}")

print("== radix 24: every unit squares to one, so every prime square lands on color 1")
sq_colors = {p * p % 24 for p in primes if p > 3}
cls = {}
for p in primes:
    if p > 3:
        cls[p % 24] = cls.get(p % 24, 0) + 1
print(" colors of p^2:", sorted(sq_colors), " primes by color:", dict(sorted(cls.items())))
