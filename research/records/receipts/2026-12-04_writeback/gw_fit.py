#!/usr/bin/env -S python3 -I
"""Arm B's founding read for E_w (a ruler, floats, four host threads): the closure's encoding located along its consumers.

Input: `read-ring-covectors` tables, one line per closing site: label, row, place, g (D ints on 2^-24: the covector at x0 of the
closing site with her own face's comparison withheld at grounds and marks, so it comes from the other places' faces), n (40 ints on
2^-30: the closure's news q P(r) - sum P on rings 7, 9, 11, 13). Rows of even index are the fit half, odd the held half.

The section covector of E_w is G = sum g n^T (D x 40). The fit half's G is cut into its rank-one parts u_k s_k v_k^T. A part is kept
when the held half agrees with it beyond chance: h_k = u_k^T G_held v_k is positive and above the largest |h| of the same part under
SHUF shuffles of n across the held half's sites (a planted part is recovered by `--plant`). The founding direction is
Ghat = sum_kept s_k u_k v_k^T / ||.||_F, and E_w = -alpha Ghat descends; alpha is located by the lead's 1-D forward read.

usage: gw_fit.py OUT_PREFIX TABLE...     (writes OUT_PREFIX.dir.tsv: D lines of 40 ints on 2^-30, Ghat; and prints the parts)
       gw_fit.py --plant                 (a planted rank-two G above the noise edge: the read must keep exactly the two planted parts)
"""
import sys

import numpy as np

SHUF = 20


def load(paths):
    G, N, ROW, TAB = [], [], [], []
    for ti, p in enumerate(paths):
        for line in open(p):
            w = line.rstrip("\n").split("\t")
            G.append(np.array(w[3].split(), dtype=np.float64) / 2.0 ** 24)
            N.append(np.array(w[4].split(), dtype=np.float64) / 2.0 ** 30)
            ROW.append(int(w[1]))
            TAB.append(ti)
    return np.array(G), np.array(N), np.array(ROW), np.array(TAB)


def read(G, N, ROW, TAB, names, rng):
    fit, held = ROW % 2 == 0, ROW % 2 == 1
    Gf = G[fit].T @ N[fit]
    Gh = G[held].T @ N[held]
    U, s, Vt = np.linalg.svd(Gf, full_matrices=False)
    gh, nh = G[held], N[held]
    nulls = np.zeros((SHUF, len(s)))
    for j in range(SHUF):
        perm = rng.permutation(len(nh))
        Gs = gh.T @ nh[perm]
        nulls[j] = np.abs(np.einsum("dk,de,ke->k", U, Gs, Vt))
    h = np.einsum("dk,de,ke->k", U, Gh, Vt)
    bar = nulls.max(0)
    kept = (h > 0) & (h > bar) & (s > s[0] * 2.0 ** -30)  # the news sums to zero on each ring, so four parts are empty
    print(f"sites: fit {fit.sum()}, held {held.sum()}; ||G_fit|| {np.linalg.norm(Gf):.4g}, ||G_held|| {np.linalg.norm(Gh):.4g}")
    print("part  s_k(fit)  h_k(held)  shuffled max|h|  kept")
    for k in range(min(len(s), 40)):
        print(f"{k:4d}  {s[k]:9.4g}  {h[k]:+10.4g}  {bar[k]:14.4g}  {'yes' if kept[k] else ''}")
    D = (U[:, kept] * s[kept]) @ Vt[kept]
    if kept.any():
        D = D / np.linalg.norm(D)
        print("first-order change of her loss along -Ghat, per unit alpha, on the held half, by table (negative is a gain):")
        for ti, name in enumerate(names):
            m = held & (TAB == ti)
            if m.any():
                print(f"  {name}: sites {m.sum()}, {-float(np.sum((G[m].T @ N[m]) * D)):+.4g}")
    return D, kept


def plant():
    rng = np.random.default_rng(7)
    n_sites, Dm = 6000, 224
    N = rng.normal(size=(n_sites, 40))
    u = np.linalg.qr(rng.normal(size=(Dm, 2)))[0]
    v = np.linalg.qr(rng.normal(size=(40, 2)))[0]
    G = rng.normal(size=(n_sites, Dm)) * 3.0 + (N @ v) @ np.diag([2.0, 1.4]) @ u.T
    ROW = np.arange(n_sites)
    D, kept = read(G, N, ROW, np.zeros(n_sites, dtype=int), ["planted"], rng)
    ok = kept[:2].all() and kept[2:].sum() == 0
    print("PLANT", "recovered" if ok else "NOT recovered", int(kept.sum()), "parts kept")


def main():
    if sys.argv[1] == "--plant":
        plant()
        return
    out, paths = sys.argv[1], sys.argv[2:]
    G, N, ROW, TAB = load(paths)
    names = [p.split("/")[-1] for p in paths]
    D, kept = read(G, N, ROW, TAB, names, np.random.default_rng(7))
    with open(out + ".dir.tsv", "w") as f:
        for row in D:
            f.write(" ".join(str(int(round(x * 2.0 ** 30))) for x in row) + "\n")


if __name__ == "__main__":
    main()
