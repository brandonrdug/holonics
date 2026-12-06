"""Credit at a place shared by several reading tips (record §4k).

A place is read by a face z = b + sum_c w_c (l_c - b) over its reading tips (l_c the log of tip c's estimate over K symbols;
a removed tip falls back to the base read b, as a tip falls back to its ancestor).  The game: v(A) = code(b) - code(b + tips
in A), in bits at the symbol that came.  Credits against the exact Shapley value (all 2^m subsets):

  loo   : v(all) - v(all minus c)                       (today's evidence: a standing part's, and a trial's beside the rest)
  ensc  : loo_c + (J - sum loo)/m, J = v(all)            (the 1/m rule: equal shares of what the group saves beyond its parts)
  two   : (v({c}) + loo_c)/2 + (J - sum of those)/m      (exact Shapley at m = 2; one more read a tip)

Tips are noisy copies of a few underlying readers, so twins overlap as particles and long products do.  Printed: mean
|credit - Shapley| in bits a place, and how often the tip with least credit is not Shapley's least; first per place, then
summed over 300 places of one configuration (a part's evidence is a sum over a lap).
"""
import math
import numpy as np


def masks(m):
    return ((np.arange(1 << m)[:, None] >> np.arange(m)) & 1).astype(float)


def subset_values(rng, K, m, owner, w, sharp, noise):
    p_true = rng.dirichlet(np.ones(K) * 0.5)
    y = rng.choice(K, p=p_true)
    base = np.log(rng.dirichlet(np.ones(K) * 2.0) * 0.5 + 0.5 / K)
    R = np.array([np.log(0.7 * rng.dirichlet(p_true * s + 0.05) + 0.3 / K) for s in sharp])
    tips = R[owner] + rng.normal(0, 1, (m, K)) * noise[:, None]
    D = w[:, None] * (tips - base)
    Z = base + masks(m) @ D
    Z = Z - Z.max(axis=1, keepdims=True)
    codes = -(Z[:, y] - np.log(np.exp(Z).sum(axis=1))) / math.log(2)
    return codes[0] - codes  # v over subsets, indexed by bitmask


def shapley(v, m):
    M = masks(m).astype(int)
    size = M.sum(axis=1)
    phi = np.zeros(m)
    for c in range(m):
        without = np.where(M[:, c] == 0)[0]
        r = size[without]
        wgt = np.array([math.factorial(k) * math.factorial(m - k - 1) / math.factorial(m) for k in r])
        phi[c] = (wgt * (v[without | (1 << c)] - v[without])).sum()
    return phi


def credits(v, m):
    full = (1 << m) - 1
    J = v[full]
    loo = np.array([J - v[full ^ (1 << c)] for c in range(m)])
    alone = np.array([v[1 << c] for c in range(m)])
    ensc = loo + (J - loo.sum()) / m
    two = (alone + loo) / 2
    two = two + (J - two.sum()) / m
    return loo, ensc, two


def config(rng, m, readers):
    return (rng.integers(0, readers, m), rng.uniform(0.3, 1.0, m), rng.uniform(2, 30, readers), rng.uniform(0.1, 0.6, m))


def run(rng, K, m, readers, places, cfgs):
    err = np.zeros(3)
    least = np.zeros(3)
    for _ in range(cfgs):
        cf = config(rng, m, readers)
        tot = np.zeros((4, m))
        for _ in range(places):
            v = subset_values(rng, K, m, *cf)
            tot[0] += shapley(v, m)
            for j, c in enumerate(credits(v, m)):
                tot[1 + j] += c
        for j in range(3):
            err[j] += np.abs(tot[1 + j] - tot[0]).mean() / places
            least[j] += int(np.argmin(tot[1 + j]) != np.argmin(tot[0]))
    return err / cfgs, least / cfgs


if __name__ == "__main__":
    rng = np.random.default_rng(6)
    for title, places, cfgs in (("per place (400 places)", 1, 400), ("summed over 300 places (40 configurations)", 300, 40)):
        print(title)
        print("K  m  readers   mean|err| bits a place: loo    ensc   two    | least-credit tip not Shapley's: loo  ensc  two")
        for K in (5, 7, 9):
            for m, readers in ((2, 1), (3, 2), (4, 2), (6, 3), (8, 3), (8, 6)):
                e, l = run(rng, K, m, readers, places, cfgs)
                print(f"{K}  {m}  {readers}         {e[0]:.4f} {e[1]:.4f} {e[2]:.4f}  |  {l[0]:.2f} {l[1]:.2f} {l[2]:.2f}")
        print()
