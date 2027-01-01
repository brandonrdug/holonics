#!/usr/bin/env python3
"""A hold over episodes, as an instrument: does it carry the long memory, and what does it buy?

An exterior instrument beside Athena (research/RETURNS_OF_THREE_KINDS.md, sections 6 and 7). Everything is heard
once, in order, and each octet is priced before it is learned, so every code length here is one a writer could pay.

The law: counts of pairs over the whole stream so far, an unseen successor keeping the share of the kinds seen
(count + kinds x the share below, over count + kinds), over the counts of single octets.

The hold: the same counts since its episode began, speaking over the law in the same way. Its evidence is what it
saves against the law alone, summed since the episode began. When that sum has fallen from its peak by more than the
price of naming a cut (the binary places of the octets heard), the class has turned: the hold is released and the
next begins from what was heard since the peak. Nothing is a size fixed in advance.

The hold is read twice: speaking over the law in the law's own way, and heard at the rate its say has come true (a
count kept by the binary place of the count it speaks from). The twin: the same counts over the last W octets, for
fixed W, heard by count in the same way. The baselines: xz and bzip2 on the same octets; the law here is pairs of
octets and is no compressor.

Two readings.
1. Code length, in bits an octet.
2. The centred surprise z = (code length of the octet heard) - (the entropy of the share dealt before it). For a
   knower whose shares come true at their rates, z has mean nought given the past, so sums of z over spans of L have
   variance L x var(z). The inflation Var(sum over L) / (L var z) is then one at every span, and where it is above
   one the knower has law left to learn at that span. Read for the law alone and for the law with its hold.

    python3 research/hold_episodes.py OUT --data DATA [--octets N]

Logarithms are read in floating point, for reading only.
"""
import argparse
import bz2
import json
import lzma
import math
from pathlib import Path

import numpy as np

import periodic_table as P

K = 256


def heard(x, hold, by_count=False):
    """The law alone (hold=False) or the law with its hold. Returns code lengths, centred surprise, cuts.
    by_count: the hold is heard at the rate its say has come true. For each binary place k of the count it speaks
    from, R[k] is the credit it has earned (its part of the share dealt to what was heard) and N[k] the times it
    spoke; its say (its own counts alone) is then shared with the law's at (R[k] + 1) / (N[k] + 2)."""
    n = len(x)
    R, N = [], []
    U = np.ones(K)
    tot = float(K)
    C = np.zeros((K, K)); Ca = np.zeros(K); Ta = np.zeros(K)
    E = np.zeros((K, K)); Ea = np.zeros(K); Te = np.zeros(K)
    touched, since = [], []
    cl = np.zeros(n); z = np.zeros(n)
    S = M = 0.0
    cuts = []
    log2 = np.log2
    for t in range(1, n):
        a = x[t - 1]; b = x[t]
        if Ca[a] > 0:
            g = (C[a] + Ta[a] * (U / tot)) / (Ca[a] + Ta[a])
        else:
            g = U / tot
        k = -1
        if hold and Ea[a] > 0:
            if by_count:
                k = int(Ea[a]).bit_length()
                while len(R) <= k:
                    R.append(0.0)
                    N.append(0.0)
                lam = (R[k] + 1.0) / (N[k] + 2.0)
                own = E[a] / Ea[a]
                p = lam * own + (1.0 - lam) * g
            else:
                p = (E[a] + Te[a] * g) / (Ea[a] + Te[a])
        else:
            p = g
        lp = log2(np.maximum(p, 1e-300))
        c = -lp[b]
        cl[t] = c
        z[t] = c + float((p * lp).sum())
        if k >= 0:
            R[k] += lam * own[b] / p[b]
            N[k] += 1.0
        if hold:
            S += -c - math.log2(g[b])
            if S >= M:
                M = S
                since = []
            elif M - S > t.bit_length():
                cuts.append(t)
                for (i, j) in touched:
                    E[i, j] = 0.0
                    Ea[i] = 0.0
                    Te[i] = 0.0
                touched = []
                for (i, j) in since:
                    if E[i, j] == 0.0:
                        Te[i] += 1.0
                        touched.append((i, j))
                    E[i, j] += 1.0
                    Ea[i] += 1.0
                since = []
                S = M = 0.0
            since.append((a, b))
            if E[a, b] == 0.0:
                Te[a] += 1.0
                touched.append((a, b))
            E[a, b] += 1.0
            Ea[a] += 1.0
        if C[a, b] == 0.0:
            Ta[a] += 1.0
        C[a, b] += 1.0
        Ca[a] += 1.0
        U[b] += 1.0
        tot += 1.0
    rates = [(k, (R[k] + 1.0) / (N[k] + 2.0), N[k]) for k in range(len(R)) if N[k] > 0]
    return cl, z, cuts, rates


def windowed(x, W):
    """The twin: the law with the same counts over the last W octets, heard by count as the hold is. Code length
    in bits an octet."""
    n = len(x)
    R, N = [], []
    U = [1] * K
    tot = K
    C = [[0] * K for _ in range(K)]; Ca = [0] * K; Ta = [0] * K
    E = [[0] * K for _ in range(K)]; Ea = [0] * K; Te = [0] * K
    bits = 0.0
    log2 = math.log2
    for t in range(1, n):
        a = x[t - 1]; b = x[t]
        u = U[b] / tot
        ca = Ca[a]
        g = (C[a][b] + Ta[a] * u) / (ca + Ta[a]) if ca else u
        ea = Ea[a]
        if ea:
            k = ea.bit_length()
            while len(R) <= k:
                R.append(0.0)
                N.append(0.0)
            lam = (R[k] + 1.0) / (N[k] + 2.0)
            mine = lam * E[a][b] / ea
            p = mine + (1.0 - lam) * g
            R[k] += mine / p
            N[k] += 1.0
        else:
            p = g
        bits -= log2(p)
        if t > W:
            i = x[t - W - 1]; j = x[t - W]
            E[i][j] -= 1
            Ea[i] -= 1
            if E[i][j] == 0:
                Te[i] -= 1
        if E[a][b] == 0:
            Te[a] += 1
        E[a][b] += 1
        Ea[a] += 1
        if C[a][b] == 0:
            Ta[a] += 1
        C[a][b] += 1
        Ca[a] += 1
        U[b] += 1
        tot += 1
    return bits / (n - 1)


def inflation(z, skip=4096, spans=(4, 16, 64, 256, 1024, 4096)):
    z = z[skip:]
    v1 = float(z.var())
    rows = []
    for L in spans:
        m = len(z) // L
        if m < 32:
            break
        s = z[:m * L].reshape(m, L).sum(axis=1)
        rows.append((L, float(s.var()) / (L * v1)))
    xs = [math.log(L) for L, _ in rows]
    ys = [math.log(L * f) for L, f in rows]
    mx, my = sum(xs) / len(xs), sum(ys) / len(ys)
    slope = sum((a - mx) * (b - my) for a, b in zip(xs, ys)) / sum((a - mx) ** 2 for a in xs)
    return rows, slope, float(z.mean())


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("out", type=Path)
    ap.add_argument("--data", type=Path, required=True)
    ap.add_argument("--octets", type=int, default=1 << 20)
    args = ap.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    S = P.streams(args.data, args.octets)
    names = ("speech", "prose", "math", "python", "c", "lean")
    rep, num = [f"# A hold over episodes\n\nStreams of at most {args.octets} octets, each heard once and in order."], {}
    A = ["\n## Code length\n\nBits an octet. The hold is read twice: speaking over the law as the law speaks over "
         "single octets (an unseen successor keeps the share of the kinds seen), and heard at the rate its say has "
         "come true, by the binary place of the count it speaks from.\n\n| Stream | The law | With its hold | "
         "With its hold, heard by count | Twin, heard by count: last 256 | last 4096 | last 65536 | xz | bzip2 | "
         "Episodes / median span (hold) | Episodes / median / mean span (heard by count) |\n"
         "| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |"]
    Cc = ["\n## The rate at which the hold's say came true\n\nBy the binary place of the count it spoke from "
          "(1, 2–3, 4–7, 8–15, …): the share of the wave it is heard at.\n\n| Stream | " +
          " | ".join(str(k) for k in range(1, 15)) + " |\n| --- |" + " ---: |" * 14]
    B = ["\n## What is left to learn, by span\n\nThe inflation of the variance of summed centred surprise over spans of "
         "L octets (one for a knower whose shares come true at their rates), and the power of L that the variance "
         "grows as (one for such a knower).\n\n| Stream | Knower | Mean centred surprise | L = 4 | 16 | 64 | 256 | "
         "1024 | 4096 | Variance grows as L to the |\n| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |"]
    for name in names:
        x = list(S[name])
        n = len(x)
        cl0, z0, _, _ = heard(x, False)
        cl1, z1, cuts1, _ = heard(x, True)
        cl2, z2, cuts, rates = heard(x, True, by_count=True)
        spans = np.diff(np.array([0] + cuts + [n]))
        spans1 = np.diff(np.array([0] + cuts1 + [n]))
        tw = [windowed(x, W) for W in (256, 4096, 65536)]
        raw = bytes(x)
        xz = 8 * len(lzma.compress(raw, preset=9 | lzma.PRESET_EXTREME)) / n
        bz = 8 * len(bz2.compress(raw, 9)) / n
        b0, b1, b2 = float(cl0[1:].mean()), float(cl1[1:].mean()), float(cl2[1:].mean())
        A.append(f"| {name} | {b0:.3f} | {b1:.3f} | {b2:.3f} | {tw[0]:.3f} | {tw[1]:.3f} | {tw[2]:.3f} | {xz:.3f} | "
                 f"{bz:.3f} | {len(spans1)} / {int(np.median(spans1))} | {len(spans)} / {int(np.median(spans))} / "
                 f"{spans.mean():.0f} |")
        num[name] = {"law": b0, "hold": b1, "hold_by_count": b2, "twin": tw, "xz": xz, "bzip2": bz,
                     "episodes": int(len(spans)), "median_span": int(np.median(spans)), "rates": rates}
        Cc.append(f"| {name} | " + " | ".join(f"{lam:.2f}" for _, lam, _ in rates[:14]) + " |")
        for who, z in (("the law", z0), ("with its hold", z1), ("with its hold, heard by count", z2)):
            rows, slope, mean = inflation(z)
            cells = [f"{f:.2f}" for _, f in rows] + [""] * (6 - len(rows))
            B.append(f"| {name} | {who} | {mean:+.3f} | " + " | ".join(cells) + f" | {slope:.2f} |")
            num[name][who] = {"inflation": rows, "power": slope, "mean": mean}
    rep += A + Cc + B
    (args.out / "report.md").write_text("\n".join(rep) + "\n", encoding="utf-8")
    (args.out / "numbers.json").write_text(json.dumps(num, indent=1), encoding="utf-8")
    print("\n".join(rep))


if __name__ == "__main__":
    main()
