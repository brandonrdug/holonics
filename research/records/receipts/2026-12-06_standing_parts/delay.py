"""What a stale read within a grain costs (record §4j).

A site with K symbols opens at its parent's law q with mass G and holds settled
counts c (total W).  Within one grain, S streams each deposit m = n/S arrivals
drawn from the site's own law p ~ Dir(G q).

shared : every stream reads the settled counts plus every deposit so far.  The
         total code of a site's arrivals under a counts read is the
         Dirichlet-multinomial of their multiset, so it is the same in every
         interleaving: a race in the count read alone moves no site's total.
delayed: each stream reads the settled counts plus its own deposits; the
         others land at the grain's end.

extra = delayed - shared, in bits, averaged over p, c and the draws.
Prediction: (K-1)/2 [S log2(1 + x/S) - log2(1 + x)], x = n/(W + G);
for x << 1 it is (K-1)/(4 ln 2) x^2 (1 - 1/S), so g grains a lap cost 1/g of
one lap-long grain.  Bernoulli: (1 + x/S)^S >= 1 + x, so delay never saves.
"""
import math
import numpy as np


_lgamma = np.vectorize(math.lgamma)


def gammaln(x):
    return _lgamma(np.asarray(x, dtype=float))


def dm_bits(counts, alpha):
    """-log2 of the Dirichlet-multinomial probability of one sequence."""
    a0 = alpha.sum()
    n = counts.sum()
    ln = (gammaln(a0) - gammaln(a0 + n)
          + (gammaln(alpha + counts) - gammaln(alpha)).sum())
    return -ln / math.log(2)


def extra(K, G, W, n, S, trials, rng):
    m = n // S
    tot = 0.0
    for _ in range(trials):
        q = rng.dirichlet(np.ones(K))
        p = rng.dirichlet(G * q)
        c = rng.multinomial(W, p) if W else np.zeros(K, dtype=int)
        alpha = c + G * q
        parts = [rng.multinomial(m, p) for _ in range(S)]
        shared = dm_bits(sum(parts), alpha)
        delayed = sum(dm_bits(x, alpha) for x in parts)
        tot += delayed - shared
    return tot / trials


def predicted(K, G, W, n, S):
    x = n / (W + G)
    return (K - 1) / 2 * (S * math.log2(1 + x / S) - math.log2(1 + x))


if __name__ == "__main__":
    rng = np.random.default_rng(12)
    G = 5.0
    print("K  W    n   S   extra bits  predicted")
    for K in (5, 7, 9):
        for W, n, S in ((0, 8, 2), (0, 24, 4), (0, 96, 24), (40, 24, 4),
                        (200, 24, 4), (200, 96, 24), (2000, 96, 24)):
            e = extra(K, G, W, n, S, 4000, rng)
            print(f"{K}  {W:<4} {n:<3} {S:<3} {e:10.3f}  {predicted(K, G, W, n, S):9.3f}")
    # many streams on one site in a lap (1920 streams read the card's lap)
    print("\nK  W    n   S   extra bits  predicted")
    for K, W, n, S in ((7, 0, 400, 200), (7, 0, 200, 200), (7, 40, 400, 200), (7, 500, 400, 200),
                       (5, 0, 400, 200), (9, 0, 400, 200)):
        e = extra(K, G, W, n, S, 300, rng)
        print(f"{K}  {W:<4} {n:<3} {S:<3} {e:10.3f}  {predicted(K, G, W, n, S):9.3f}")
    # grain scaling on a grown site: one lap of n arrivals cut into g grains
    print("\ngrown site K=7 W=2000, n=480 a lap over S=24 streams, cut in g grains")
    for g in (1, 4, 16, 100):
        e = 0.0
        Wg = 2000
        for _ in range(g):
            e += predicted(7, G, Wg, 480 // g, 24)
            Wg += 480 // g
        print(f"g={g:<4} predicted extra a lap {e:.4f} bits")
