#!/usr/bin/env python3
"""The long memory of centred surprise, read as a width that is wrong by region.

An exterior instrument beside Athena (research/RETURNS_OF_THREE_KINDS.md, sections 8 to 10).

A knower deals a share p before each octet. Heard at a width, the share is p^beta over its sum: beta below one is
wider (flatter), above one sharper. The code length of the octet heard, as a function of beta, has at beta = 1

    slope      = (code length) - (entropy of p)            = the centred surprise z
    curvature  = ln 2 x the variance under p of log2 p     = ln 2 x V

so z has mean nought given the past exactly when the knower's width is right to first order, and a region where z
has mean m is one where the width beta = 1 - m / (ln 2 x V) would shorten the code by about m^2 / (2 ln 2 x V) bits
an octet. The long memory of z (research/hold_episodes.py) is then a width wrong by region, and it is worth little.

This instrument tests that reading on two knowers, the pair law and the counts of the last 2^j octets for every j
heard at one door (research/hold_nested.py):

1. The oracle: for blocks of L octets, the one best width of a block, chosen knowing the block, less the price of
   naming one width in seven; and the gain the formula above predicts from the block's own mean z and mean V.
2. A width that turns over: seven widths (beta = 2^(k/2), k = -3..3), each heard in proportion to the share it dealt
   to what was heard over the last W octets (2 to the minus the sum of its code lengths there). Read for several W:
   the code length, and the inflation of the summed centred surprise of the share so dealt.

3. The held choice again (`--choice`; research/founding_tests.py, the temperature of a choice held over a span):
   two streams are two classes, each with its pair law from the first half of its stream. Each law is now heard at a
   width that turns over on the stretch being read (seven widths, by the share each dealt over the last W octets),
   and the evidence for a class is the difference of the log shares so dealt. If the temperature a held choice
   needed was a width its knowers lacked, the calibrating temperature should now stay near one as the span grows.

    python3 research/width_hold.py OUT --data DATA [--octets N] [--jobs J] [--choice]

Logarithms are read in floating point, for reading only.
"""
import argparse
import json
import math
from multiprocessing import Pool
from pathlib import Path

import numpy as np

import hold_episodes as H
import hold_nested as HN
import periodic_table as P

BETAS = np.array([2.0 ** (k / 2.0) for k in range(-3, 4)])
SPANS = (16, 64, 256, 1024, 4096, 16384)
LN2 = math.log(2.0)


class Widths:
    def __init__(self, n):
        nb = len(BETAS)
        self.c = np.zeros((n, nb))
        self.csum = np.zeros((n, nb))
        self.V = np.zeros(n)
        self.cm = {W: np.zeros(n) for W in SPANS}
        self.zm = {W: np.zeros(n) for W in SPANS}

    def __call__(self, t, p, lp, b):
        h = float((p * lp).sum())
        self.V[t] = float((p * lp * lp).sum()) - h * h
        Q = np.exp2(np.outer(BETAS, lp))
        Q /= Q.sum(axis=1, keepdims=True)
        self.c[t] = -np.log2(np.maximum(Q[:, b], 1e-300))
        prev = self.csum[t - 1]
        for W in SPANS:
            s = prev - self.csum[t - 1 - W] if t - 1 - W >= 0 else prev
            w = np.exp2(-(s - s.min()))
            w /= w.sum()
            m = w @ Q
            lm = np.log2(np.maximum(m, 1e-300))
            cm = -float(lm[b])
            self.cm[W][t] = cm
            self.zm[W][t] = cm + float((m * lm).sum())
        self.csum[t] = prev + self.c[t]


def blocks(a, L, skip=4096):
    a = a[skip:]
    m = len(a) // L
    return a[:m * L].reshape(m, L, *a.shape[1:])


def read(cl, z, tapd):
    out = {"bits": float(cl[1:].mean())}
    rows, power, mean = H.inflation(z)
    out["inflation"], out["power"], out["mean_z"] = rows[-1][1], power, mean
    one = list(BETAS).index(1.0)
    out["oracle"], out["predicted"], out["lag"] = {}, {}, {}
    for L in (64, 256, 1024, 4096):
        cb = blocks(tapd.c, L).sum(axis=1)                 # blocks x betas
        base = cb[:, one]
        best = cb.min(axis=1) + math.log2(len(BETAS))
        out["oracle"][L] = float((base - np.minimum(best, base)).sum() / (cb.shape[0] * L))
        out.setdefault("gross", {})[L] = float((base - cb.min(axis=1)).sum() / (cb.shape[0] * L))
        zb = blocks(z, L).mean(axis=1)
        vb = blocks(tapd.V, L).mean(axis=1)
        out["predicted"][L] = float((zb * zb / (2.0 * LN2 * np.maximum(vb, 1e-9))).mean())
        sb = blocks(z, L).sum(axis=1)
        out["lag"][L] = float(np.corrcoef(sb[:-1], sb[1:])[0, 1]) if len(sb) > 8 else float("nan")
    out["width"] = {}
    for W in SPANS:
        rows, power, mean = H.inflation(tapd.zm[W])
        out["width"][W] = {"bits": float(tapd.cm[W][1:].mean()), "inflation": rows[-1][1], "power": power,
                           "mean_z": mean}
    out["V"] = float(tapd.V[4096:].mean())
    return out


def one(job):
    name, raw = job
    x = list(raw)
    n = len(x)
    out = {"name": name}
    tapd = Widths(n)
    cl, z = HN.windows(x, (), tap=tapd)
    out["law"] = read(cl, z, tapd)
    tapd = Widths(n)
    every = tuple(1 << j for j in range(n.bit_length(), 3, -1))
    cl, z = HN.windows(x, every, door=True, tap=tapd)
    out["door"] = read(cl, z, tapd)
    return out


def tempered_tables(half):
    """The pair law of a stream (add-one shares) at each of the seven widths: log2 shares, (widths, 256, 256)."""
    C = P.bigrams(half).astype(np.float64)
    lp = np.log2((C + 1.0) / (C.sum(axis=1, keepdims=True) + 256.0))
    T = np.exp2(BETAS[:, None, None] * lp[None])
    T /= T.sum(axis=2, keepdims=True)
    return np.log2(T)


def heard_log(tab, x, W):
    """log2 of the share dealt to each octet of x by a law heard at its own width (W None) or at a width that
    turns over: each width in proportion to the share it dealt over the last W octets."""
    c = -tab[:, x[:-1], x[1:]].T
    one = list(BETAS).index(1.0)
    if W is None:
        return -c[:, one]
    cs = np.vstack([np.zeros((1, c.shape[1])), np.cumsum(c, axis=0)])
    idx = np.arange(len(c))
    s = cs[idx] - cs[np.maximum(idx - W, 0)]
    w = np.exp2(-(s - s.min(axis=1, keepdims=True)))
    w /= w.sum(axis=1, keepdims=True)
    return np.log2((w * np.exp2(-c)).sum(axis=1))


def calibrating(sa, sb, lengths=(4, 16, 64, 256, 1024)):
    grid = [2.0 ** (j / 4.0) for j in range(-8, 41)]
    rows = []
    for L in lengths:
        n = min(len(sa), len(sb)) // L
        s = np.concatenate([sa[:n * L].reshape(n, L).sum(axis=1), sb[:n * L].reshape(n, L).sum(axis=1)]) * LN2
        best = max(((-np.logaddexp(0.0, -s / T).mean(), T) for T in grid))
        settled = best[1] == grid[0]          # the sharpest T on the grid: too few stretches point the wrong way
        rows.append((L, float("nan") if settled else best[1], best[0] / LN2,
                     float(-np.logaddexp(0.0, -s).mean() / LN2), float((s > 0).mean())))
    fit = [r for r in rows if r[1] == r[1]]
    slope = float("nan")
    if len(fit) >= 3:
        xs = [math.log(r[0]) for r in fit]
        ys = [math.log(r[1]) for r in fit]
        mx, my = sum(xs) / len(xs), sum(ys) / len(ys)
        slope = sum((a - mx) * (b - my) for a, b in zip(xs, ys)) / sum((a - mx) ** 2 for a in xs)
    return rows, slope


def choice_report(args, S):
    rep = [f"# The held choice, with its knowers heard at a width that turns over\n\nStreams of at most {args.octets} "
           "octets. Two classes, each with its pair law from the first half of its stream; stretches of L octets "
           "from the second halves. The calibrating temperature T of the summed evidence (one for evidence that "
           "can be added as it stands), the power of L it grows as, and the mean log share (bits) dealt to the true "
           "class at L = 256 when the evidence is added as it stands (T = 1), against the best any T gives. "
           "'Settled' marks a span at which so few stretches point the wrong way that no temperature is read."]
    rep.append("\n| Classes | Width | T at L = 4 | 16 | 64 | 256 | 1024 | T grows as L to the | Points at the true class "
               "at 256 | Log share at 256, as it stands | at the calibrating T |\n"
               "| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |")
    num = {}
    for a, b in (("prose", "math"), ("python", "c"), ("prose", "lean"), ("speech", "math")):
        sa, sb = S[a], S[b]
        if a == "speech":
            sb = bytes(x - 32 if 97 <= x <= 122 else x for x in sb)
        ta, tb = tempered_tables(sa[:len(sa) // 2]), tempered_tables(sb[:len(sb) // 2])
        xa = np.frombuffer(sa[len(sa) // 2:], dtype=np.uint8).astype(np.int64)
        xb = np.frombuffer(sb[len(sb) // 2:], dtype=np.uint8).astype(np.int64)
        for W in (None, 16, 64, 256, 1024):
            ea = heard_log(ta, xa, W) - heard_log(tb, xa, W)
            eb = heard_log(tb, xb, W) - heard_log(ta, xb, W)
            rows, slope = calibrating(ea, eb)
            at = {r[0]: r for r in rows}
            rep.append(f"| {a} / {b} | {'its own' if W is None else f'turning over {W}'} | " +
                       " | ".join("settled" if at[L][1] != at[L][1] else f"{at[L][1]:.2f}"
                                  for L in (4, 16, 64, 256, 1024)) +
                       f" | {slope:.2f} | {at[256][4]:.3f} | {at[256][3]:.3f} | {at[256][2]:.3f} |")
            num[f"{a}.{b}.{W}"] = [list(r) for r in rows] + [slope]
    (args.out / "choice.md").write_text("\n".join(rep) + "\n", encoding="utf-8")
    (args.out / "choice.json").write_text(json.dumps(num, indent=1), encoding="utf-8")
    print("\n".join(rep))


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("out", type=Path)
    ap.add_argument("--data", type=Path, required=True)
    ap.add_argument("--octets", type=int, default=1 << 20)
    ap.add_argument("--jobs", type=int, default=6)
    ap.add_argument("--choice", action="store_true", help="only the held choice, heard at a width that turns over")
    args = ap.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    S = P.streams(args.data, args.octets)
    if args.choice:
        choice_report(args, S)
        return
    names = ("speech", "prose", "math", "python", "c", "lean")
    with Pool(args.jobs) as pool:
        res = pool.map(one, [(nm, S[nm]) for nm in names])
    rep = [f"# The long memory as a width\n\nStreams of at most {args.octets} octets, each heard once and in order."]
    for key, title in (("law", "The pair law"), ("door", "Every place, at one door")):
        rep.append(f"\n## {title}\n\n### Is the slope predictable, and what is it worth?\n\nThe correlation of the summed "
                   "centred surprise of one block of L octets with the next; the gain of the one best width of a block "
                   "(chosen among seven knowing the block), in bits an octet, before and after the price of naming "
                   "it; and the gain the formula m^2 / (2 ln 2 V) predicts from the block's own mean slope and "
                   "curvature.\n\n| Stream | Bits an octet | Mean V | Correlation at L = 64 | 256 | 1024 | 4096 | "
                   "Best width of a block of 256: gain | after naming | predicted | Of 4096: gain | after naming | "
                   "predicted |\n| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | "
                   "---: |")
        for r in res:
            d = r[key]
            rep.append(f"| {r['name']} | {d['bits']:.3f} | {d['V']:.2f} | " +
                       " | ".join(f"{d['lag'][L]:+.2f}" for L in (64, 256, 1024, 4096)) +
                       f" | {d['gross'][256]:.4f} | {d['oracle'][256]:.4f} | {d['predicted'][256]:.4f} | "
                       f"{d['gross'][4096]:.4f} | {d['oracle'][4096]:.4f} | {d['predicted'][4096]:.4f} |")
        rep.append("\n### A width that turns over\n\nBits an octet ; mean centred surprise ; inflation at the longest "
                   "span ; power. First the knower as it is, then with seven widths heard by the share each dealt "
                   "over the last W octets.\n\n| Stream | As it is | " + " | ".join(f"W = {W}" for W in SPANS) +
                   " |\n| --- | --- |" + " --- |" * len(SPANS))
        for r in res:
            d = r[key]

            def cell(e):
                return f"{e['bits']:.3f} ; {e['mean_z']:+.2f} ; {e['inflation']:.1f} ; {e['power']:.2f}"

            rep.append(f"| {r['name']} | {cell(d)} | " + " | ".join(cell(d["width"][W]) for W in SPANS) + " |")
    (args.out / "report.md").write_text("\n".join(rep) + "\n", encoding="utf-8")
    (args.out / "numbers.json").write_text(json.dumps(res, indent=1), encoding="utf-8")
    print("\n".join(rep))


if __name__ == "__main__":
    main()
