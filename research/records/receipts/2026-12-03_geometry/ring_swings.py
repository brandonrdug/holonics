#!/usr/bin/env python3
"""A numeral read on a ring coprime to its radix is a word of swings about its digits' pivots.

usage: ring_swings.py

Reading a numeral place by place is the move x -> b x + d. On a ring Z/q with gcd(q, b) = 1 this ruler checks, for every
ring it lists:
  - the move's kind: a translation (b = 1 on the ring: the pivot runs off to infinity), a half-turn
    (b = -1: x -> 2y - x, the dihedral quandle), or a turn of order ord_q(b);
  - where gcd(q, 1 - b) = 1, that b x + d = x |> y_d in the Alexander quandle x |> y = b x + (1 - b) y, with the digit's
    pivot y_d = d / (1 - b), for every x and d;
  - that the quandle's move fixes its pivot and is self-distributive, (x |> y) |> z = (x |> z) |> (y |> z), on every
    triple (the third Reidemeister move, the set form of Yang-Baxter);
  - that a near miss whose units agree and whose winding is off by j (a written product off by j b) is seen by the ring
    for every 0 < j < q;
  - that reading a numeral by the swings gives its value on the ring, over every numeral of up to five places.
Then it reads the ring's step on a density over Z/q in the Fourier chart: a product by a unit m permutes the harmonics
(the new harmonic k is the old harmonic m k), and a digit's convolution multiplies harmonic k by the digit's phase.
"""
import itertools
import math

import numpy as np


def order(b, q):
    x, k = b % q, 1
    while x != 1:
        x, k = x * b % q, k + 1
    return k


def kind(b, q):
    if b % q == 1:
        return "translation"
    if b % q == q - 1:
        return "half-turn"
    return f"turn of order {order(b, q)}"


def check(b, q):
    t = b % q
    quandle = math.gcd(q, (1 - b) % q) == 1
    ok = True
    if quandle:
        inv = pow((1 - b) % q, -1, q)
        tri = lambda x, y: (t * x + (1 - t) * y) % q
        pivot = lambda d: d * inv % q
        ok &= all((b * x + d) % q == tri(x, pivot(d)) for x in range(q) for d in range(b))
        ok &= all(tri(y, y) == y for y in range(q))
        ok &= all(tri(tri(x, y), z) == tri(tri(x, z), tri(y, z)) for x, y, z in itertools.product(range(q), repeat=3))
        for n in range(1, 6):
            for word in itertools.product(range(b), repeat=n):
                v, x = 0, 0
                for d in word:
                    v, x = v * b + d, tri(x, pivot(d))
                ok &= v % q == x
    elif t == 1:  # a translation: the pivot is at infinity, x -> x + d
        ok &= all((b * x + d) % q == (x + d) % q for x in range(q) for d in range(b))
    seen = all((j * b) % q != 0 for j in range(1, q))
    return quandle, ok, seen


def fourier(b, q, m=3, d=4):
    """A density over Z/q stepped by x -> m x (a unit) then x -> x + d, read in harmonics."""
    rng = np.random.default_rng(q)
    p = rng.random(q)
    p /= p.sum()
    step = np.zeros(q)
    for x in range(q):
        step[(m * x + d) % q] += p[x]
    P, S = np.fft.fft(p), np.fft.fft(step)
    k = np.arange(q)
    pred = P[(m * k) % q] * np.exp(-2j * np.pi * k * d / q)  # the new harmonic k is the old harmonic m k, turned by d
    return float(np.abs(S - pred).max())


print(f"{'radix':>5s} {'ring':>4s} {'move':>18s} {'swing word':>10s} {'checks':>6s} {'winding seen':>12s} {'harmonics':>9s}")
for b, rings in ((10, (3, 9, 11, 7, 13, 37, 101)), (2, (3, 5, 7, 9, 15, 17))):
    for q in rings:
        quandle, ok, seen = check(b, q)
        m = 3 if math.gcd(3, q) == 1 else 7
        err = fourier(b, q, m=m)
        print(f"{b:5d} {q:4d} {kind(b, q):>18s} {'yes' if quandle else 'no':>10s} {'held' if ok else 'FAILED':>6s}"
              f" {'every j' if seen else 'not all':>12s} {err:9.1e}")
print("the near miss 8 * 3 = 34 against 24 differs by the radix: on ring 9 by", 10 % 9, ", on ring 11 by", 10 % 11 - 11,
      ", on ring 7 by", 10 % 7, ", on ring 10 by", 10 % 10)
