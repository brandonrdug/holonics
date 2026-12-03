"""The ring ruler: where her states hold the digits, as a line or as a ring, and how the rings stack by place.

A ruler on the host, never machinery. It reads the rows the engine writes for a held set (each place: its label, the place's
count in its act, the written class, her face and her read `r`), as `n1_walk.load_parts` reads them, with the codec's class
order (the second line of a state's CODEC). Every read is over places named by kind of row; nothing is averaged over the field.

    python3 ring_ruler.py CODEC ROWS [ROWS ...] [--loops]

For each rows file, and for each kind of row (the label's first two fields) with enough digit places:
- the ring: the mean of her unit reads `r / |r|` at the places that write each digit, and the distances between those ten
  means read against |i - j| (a line) and against the distance around a ring of the digits present; a shuffled control
  (the digits' labels permuted over the places, 200 draws) gives the 95th percentile either fit reaches by chance; the
  neighbours', the ends' (0 and 9) and the opposite digits' distances; the digits' order by angle in the means' first plane;
- the wheels: the same means at each place counted from a number's end (0 the last digit), each place's ring read in its own
  first plane: its order's agreement with the units ring (beside the agreement its places reach with their digits' labels
  permuted among themselves, 200 draws) and its turn against it, its radius, how far its centre stands from
  the units ring's and what share of that step lies in the units ring's plane, and the overlap of the two planes;
- the wheels as her face reads them: at each place from a number's end, her face over the ten digits renormalized over the
  ten and meaned by the written digit; her median share on the written digit, what she offers one to five steps round the
  ring, 9 and 0 against neighbours, her log-face's means read as a ring and as a line (beside a shuffled 95th), and how like
  the units' is what she offers. Her read carries directions her face does not read, where a wheel in the read can lose its
  order while her face holds the place (G1, the record's §7);
- with `--loops`, the longest lives of loops (H1) and shells (H2) in the cloud of reads, on 400 landmarks drawn by max-min
  distance, beside a Gaussian cloud of the same covariance (needs `ripser`).

Reason (2026-12-03, the record of that day): the read is the acceptance of a law that turns each place's ring by its carry, so
that the rings stack into a helix; on the first state read, the ring closed at the units and the tens and lost its order at the
hundreds.
"""
import collections
import os
import sys

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "2026-12-02_unfolding"))
RNG = np.random.default_rng(3)


def rows(path):
    if path.endswith(".npz"):
        d = np.load(path)
        return d["label"], d["off"], d["x"], d["logp"], d["reads"]
    from n1_walk import load_parts

    label, off, x, logp, reads, _, _ = load_parts(path, None)
    return label, off, x, logp, reads


def ring(R, val, name):
    vs = sorted(set(int(v) for v in val))
    if len(vs) < 5:
        return None
    cen = np.array([R[val == v].mean(0) for v in vs])
    arr = np.array(vs)
    iu = np.triu_indices(len(vs), 1)
    lin = np.abs(arr[:, None] - arr[None])[iu]
    span = arr.max() - arr.min() + 1
    cyc = np.minimum(lin, span - lin)
    dd = np.linalg.norm(cen[:, None] - cen[None], axis=2)
    fit_line, fit_ring = np.corrcoef(dd[iu], lin)[0, 1], np.corrcoef(dd[iu], cyc)[0, 1]
    null = []
    for _ in range(200):
        sh = RNG.permutation(val)
        c2 = np.array([R[sh == v].mean(0) for v in vs])
        d2 = np.linalg.norm(c2[:, None] - c2[None], axis=2)[iu]
        null.append(max(np.corrcoef(d2, lin)[0, 1], np.corrcoef(d2, cyc)[0, 1]))
    n = len(vs)
    nb = np.mean([dd[i, i + 1] for i in range(n - 1)])
    opp = np.mean([dd[i, j] for i in range(n) for j in range(n) if abs(i - j) == n // 2])
    X = cen - cen.mean(0)
    _, s, vt = np.linalg.svd(X, full_matrices=False)
    ang = np.angle((X @ vt[:2].T) @ np.array([1, 1j]))
    order = " ".join(str(vs[i]) for i in np.argsort(ang))
    print(f"  {name}: {len(val)} places, digits {vs[0]} to {vs[-1]}")
    print(f"    fits: a line {fit_line:+.2f}, a ring {fit_ring:+.2f}, shuffled 95th {np.percentile(null, 95):+.2f}; "
          f"neighbours {nb:.3f}, ends {dd[0, -1]:.3f}, opposite {opp:.3f}; first plane {np.round(s[:2] ** 2 / np.sum(s ** 2), 2)}; "
          f"by angle {order}")
    return cen.mean(0), vt[:2], ang, vs


def place_from_end(v):
    n = len(v)
    pos = np.full(n, -1)
    k = n - 1
    while k >= 0:
        if v[k] < 0:
            k -= 1
            continue
        e = k
        while k >= 0 and v[k] >= 0:
            k -= 1
        pos[k + 1:e + 1] = e - np.arange(k + 1, e + 1)
    return pos


def wheels(R, v):
    pos = place_from_end(v)
    m = v >= 0
    base = None
    prev = None
    for k in range(6):
        mk = m & (pos == k)
        vs = [d for d in range(10) if (mk & (v == d)).sum() >= 8]
        if len(vs) < 8:
            break
        cen = np.array([R[mk & (v == d)].mean(0) for d in vs])
        c0 = cen.mean(0)
        X = cen - c0
        _, s, vt = np.linalg.svd(X, full_matrices=False)
        radius = np.mean(np.linalg.norm(X, axis=1))
        if base is None:
            base = (c0, vt[:2], {d: a for d, a in zip(vs, np.angle((X @ vt[:2].T) @ np.array([1, 1j])))})
        b0, B0, a0 = base
        a = np.angle(((cen - b0) @ B0.T) @ np.array([1, 1j]))
        rel = np.exp(1j * (a - np.array([a0.get(d, np.nan) for d in vs])))
        rel = rel[np.isfinite(rel)]
        turn, agree = np.degrees(np.angle(rel.mean())), np.abs(rel.mean())
        # the agreement a place's digits reach by chance: its places' digit labels permuted among themselves (200 draws)
        Rk, vk, null = R[mk], v[mk], []
        for _ in range(200 if k else 0):
            sh = RNG.permutation(vk)
            c = np.array([Rk[sh == d].mean(0) for d in vs])
            r = np.exp(1j * (np.angle(((c - b0) @ B0.T) @ np.array([1, 1j])) - np.array([a0.get(d, np.nan) for d in vs])))
            null.append(np.abs(r[np.isfinite(r)].mean()))
        chance = f" (shuffled 95th {np.percentile(null, 95):.2f})" if null else ""
        line = f"    place {k} from a number's end: {mk.sum()} places; against the units ring turned {turn:+.0f} deg, agreement {agree:.2f}{chance}; radius {radius:.3f}"
        if prev is not None:
            pc, pB = prev
            step = c0 - pc
            ov = np.linalg.svd(pB @ vt[:2].T, compute_uv=False)
            line += f"; centre {np.linalg.norm(step):.3f} from the last place's ({np.linalg.norm(pB @ step) / np.linalg.norm(step):.2f} of it in that ring's plane), planes' overlap {np.round(ov, 2)}"
        print(line)
        prev = (c0, vt[:2])


def face_wheels(logp, v, cls):
    """Each place's wheel as her face reads it: at the places that write a digit, her face over the ten digits renormalized over
    the ten, meaned by the written digit (row d: what she offers where d is written)."""
    pos = place_from_end(v)
    Q = np.exp2(logp[:, cls].astype(np.float64))
    Q /= Q.sum(1, keepdims=True)
    iu = np.triu_indices(10, 1)
    lin = np.abs(np.arange(10)[:, None] - np.arange(10)[None])[iu]
    cyc = np.minimum(lin, 10 - lin)
    units = None
    for k in range(6):
        m = (v >= 0) & (pos == k)
        if m.sum() == 0 or np.bincount(v[m], minlength=10).min() < 3:
            break
        C = np.array([Q[m & (v == d)].mean(0) for d in range(10)])
        S = (C + C.T) / 2
        off = S[iu]
        steps = " ".join(f"{np.mean(off[cyc == c]):.3f}" for c in range(1, 6))
        nb = np.mean([S[i, i + 1] for i in range(9)])

        def log_means(lab):
            return np.array([np.log(Q[m][lab == d] + 1e-12).mean(0) for d in range(10)])

        dd = np.linalg.norm(log_means(v[m])[:, None] - log_means(v[m])[None], axis=2)[iu]
        null = []
        for _ in range(100):
            d2 = log_means(RNG.permutation(v[m]))
            d2 = np.linalg.norm(d2[:, None] - d2[None], axis=2)[iu]
            null.append(max(np.corrcoef(d2, lin)[0, 1], np.corrcoef(d2, cyc)[0, 1]))
        units = off if units is None else units
        held = Q[m, v[m]]
        print(f"    place {k} from a number's end: {m.sum()} places; her face on the written digit, median {np.median(held):.2f}; "
              f"offered by the step round 1 to 5 {steps}, 9 and 0 {S[9, 0]:.3f} against neighbours {nb:.3f}; her log-face "
              f"a ring {np.corrcoef(dd, cyc)[0, 1]:+.2f}, a line {np.corrcoef(dd, lin)[0, 1]:+.2f} (shuffled 95th "
              f"{np.percentile(null, 95):+.2f}); what she offers like the units' {np.corrcoef(off, units)[0, 1]:+.2f}")


def loops(R):
    import ripser

    def maxmin(X, n):
        i = [int(RNG.integers(len(X)))]
        d = np.linalg.norm(X - X[i[0]], axis=1)
        for _ in range(n - 1):
            j = int(np.argmax(d))
            i.append(j)
            d = np.minimum(d, np.linalg.norm(X - X[j], axis=1))
        return np.array(i)

    def lives(X):
        dg = ripser.ripser(X[maxmin(X, min(400, len(X)))], maxdim=2)["dgms"]
        return [np.round(np.sort(dg[k][:, 1] - dg[k][:, 0])[::-1][:5], 3) for k in (1, 2)]

    mu = R.mean(0)
    G = RNG.multivariate_normal(np.zeros(R.shape[1]), np.cov((R - mu).T), size=len(R)) + mu
    (h1, h2), (n1, n2) = lives(R), lives(G)
    print(f"    loops' longest lives {h1} (Gaussian cloud {n1}); shells' {h2} (Gaussian {n2})")


def main():
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    perm = [int(t) for t in open(args[0]).read().split("\n")[1].split()]
    digit = {perm.index(48 + n): n for n in range(10)}
    for path in args[1:]:
        label, off, x, logp, reads = rows(path)
        R = reads.astype(np.float64)
        R /= np.linalg.norm(R, axis=1, keepdims=True)
        v = np.array([digit.get(int(c), -1) for c in x])
        kind = np.array([":".join(str(l).split(":")[:2]) for l in label])
        print(f"{os.path.basename(path)}: {len(x)} places")
        ring(R[v >= 0], v[v >= 0], "every place that writes a digit")
        for k, n in collections.Counter(kind[v >= 0]).most_common():
            if n >= 300:
                ring(R[(v >= 0) & (kind == k)], v[(v >= 0) & (kind == k)], k)
        print("  the wheels, by place from a number's end:")
        wheels(R, v)
        print("  the wheels as her face reads them, by place from a number's end:")
        face_wheels(logp, v, [perm.index(48 + n) for n in range(10)])
        if "--loops" in sys.argv:
            loops(R)


if __name__ == "__main__":
    main()
