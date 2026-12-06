#!/usr/bin/env python3
"""Receipt: navigators (trigger t, anchor a, direction d) on level 0.

The unit a navigator stands on at tick q is the source for the unit at q + 1; set at tick p it stands one place on from
its landmark.

1. The bottom-place-first sum step: next digit from (a_i, b_i, a_(i-1), b_(i-1), y_(i-1)) alone, on 20,000 random sums.
2. Top place first is out of reach, with the landmark rule simulated: two inputs whose every navigator (all t, a, d over
   the alphabet) stands on the same unit at the first answer tick, and whose sums differ in the top digit.
3. One walker and an identity table write copy, reverse and column alignment (simulated).
4. Meetings of opposite walkers per lap on rings of 512 and 509 places.
Pure Python.
"""
import random

out = []
P = out.append
random.seed(20261206)

# 1. bottom-first step
bad = 0
for _ in range(20000):
    n = random.randint(1, 30)
    a = [random.randint(0, 9) for _ in range(n)]  # bottom place first
    b = [random.randint(0, 9) for _ in range(n)]
    true = [int(ch) for ch in reversed(str(int("".join(map(str, reversed(a)))) + int("".join(map(str, reversed(b))))))]
    true = (true + [0] * (n + 1))[: n + 1]
    y = []
    for i in range(n + 1):
        ai = a[i] if i < n else 0
        bi = b[i] if i < n else 0
        if i == 0:
            c = 0
        else:
            ap = a[i - 1]; bp = b[i - 1]
            c = 1 if y[i - 1] < ap + bp else 0
        y.append((ai + bi + c) % 10)
    if y != true:
        bad += 1
P(f"1. bottom place first, next digit = (a_i + b_i + [y_(i-1) < a_(i-1) + b_(i-1)]) mod 10: {bad} errors in 20000 sums")
assert bad == 0

# 2. top place first, with the landmark rule
def navigator_units(x, t, a, d, reach=512):
    """Unit under navigator (t, a, d) at the tick of the last input place, the source for the first answer place."""
    pos = None
    set_at = None
    for p, ch in enumerate(x):
        if ch == t:
            if a == t and d == -1:
                land = p
            else:
                land = max((i for i in range(p) if x[i] == a), default=None)
            if land is None:
                pos = None
            else:
                pos = land + d
                set_at = p
        elif pos is not None:
            pos += d
    if pos is None:
        return None
    if pos < 0 or pos >= len(x) or len(x) - pos > reach:
        return None
    return x[pos]

m, j = 30, 15
suffix = "01234567890123456789"
A = "4" * m + suffix
B1 = "5" * j + "6" + "5" * (m - j - 1) + suffix   # column j sums to 10
B2 = "5" * j + "4" + "5" * (m - j - 1) + suffix   # column j sums to 8
x1 = A + "+" + B1 + "="
x2 = A + "+" + B2 + "="
alphabet = sorted(set(x1) | set(x2))
same = 0; total = 0
for t in alphabet:
    for a in alphabet:
        for d in (1, -1):
            total += 1
            if navigator_units(x1, t, a, d) == navigator_units(x2, t, a, d):
                same += 1
s1 = str(int(A) + int(B1)); s2 = str(int(A) + int(B2))
P(f"2. top place first: {same} of {total} navigators (every t, a, d over {len(alphabet)} units) stand on the same unit at the")
P(f"   first answer tick in both inputs; the stream before it is the same; the sums begin {s1[:3]}... and {s2[:3]}...")
assert same == total and s1[0] != s2[0]

# 3. one walker writes copy, reverse, columns
def run_one(x, t, a, d, steps):
    """Units under one navigator, from the tick of the last input place on (each the source for the next place)."""
    res = []
    p = max(i for i, ch in enumerate(x) if ch == t)
    land = p if (a == t and d == -1) else max(i for i in range(p) if x[i] == a)
    pos = land + d + d * (len(x) - 1 - p)
    for _ in range(steps):
        res.append(x[pos] if 0 <= pos < len(x) else None)
        pos += d
    return res
w = "navigate"
x = "\n" + w + "|"
copy = run_one(x, "|", "\n", 1, len(w))
rev = run_one(x, "|", "|", -1, len(w))
P(f"3. copy: one walker (t='|', a=newline, d=+1) reads {''.join(copy)!r}; reverse (t=a='|', d=-1) reads {''.join(rev)!r}")
assert "".join(copy) == w and "".join(rev) == w[::-1]
line1, line2 = "x = 31", "y = 47"
x = "\n" + line1 + "\n"
col = run_one(x, "\n", "\n", 1, len(line1))
P(f"   columns: the walker set at the last newline (t = a = newline, d=+1) stands on {''.join(col)!r}, the line above, column by column")
assert "".join(col) == line1

# 4. rings
for N in (512, 509):
    hist = {}
    for c in range(N):
        k = sum(1 for q in range(N) if (2 * q - c) % N == 0)
        hist[k] = hist.get(k, 0) + 1
    P(f"4. ring of {N}: separations by meetings a lap {dict(sorted(hist.items()))}")
print("\n".join(out))
