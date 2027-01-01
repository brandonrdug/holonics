#!/usr/bin/env python3
"""Two tests of laws read from the December 31, 2026 mathematics release (research/RETURNS_OF_THREE_KINDS.md).

An exterior instrument beside Athena.

    python3 research/founding_tests.py OUT --data DATA [--octets N]

1. **Founding on what placements share.** A stream is dealt into eight placements and the last is held out. A pair of
   adjacent units is founded on the other seven by the present law (its pooled count passes the price and Pearson's
   statistic of its 2 x 2 table passes it too). Each founded pair also has a law fraction on the seven,
   shared / own with shared = mean_{i != j} c_i c_j and own = mean_i c_i (c_i - 1). The question: of the founded
   pairs, which return on the held-out placement (pass the same law there, at that placement's own price), by their
   law fraction, and does the law fraction say more than the pooled count does? Counts and rationals only.
   Read for pairs of octets and for pairs of words.

2. **The temperature of a choice held over a span.** Two streams are two classes. Each class has its pair law from the
   first half of its stream (add-one shares). A stretch of L octets from a second half is scored by the difference of
   its code lengths under the two laws, Delta, a sum over the stretch. The class is then dealt by the logistic
   function of Delta / T. Independent octets would be calibrated at T = 1; a choice priced per unit of its width would
   be calibrated at T = L. The calibrating T is the one under which the held-out labels are likeliest. This part reads
   logarithms in floating point, for reading only.
"""
import argparse
import collections
import json
import math
from fractions import Fraction as F
from pathlib import Path

import numpy as np

import morpheme_table as M
import periodic_table as P
import placements as PL

dec = P.dec


def pearson_pass(c, n, la, rb, price):
    if c <= price:
        return False
    d = c * n - la * rb
    return d > 0 and n * d * d > price * la * (n - la) * rb * (n - rb)


def pair_stats(seq):
    pairs = collections.Counter(zip(seq, seq[1:]))
    left = collections.Counter(seq[:-1])
    right = collections.Counter(seq[1:])
    return pairs, left, right, len(seq) - 1


def founding(seq, k=8):
    n = len(seq)
    parts = [seq[i * n // k:(i + 1) * n // k] for i in range(k)]
    train = [x for p in parts[:-1] for x in p]
    held = parts[-1]
    pairs, left, right, m = pair_stats(train)
    price = len(train).bit_length()
    hp, hl, hr, hm = pair_stats(held)
    hprice = len(held).bit_length()
    per = [collections.Counter(zip(p, p[1:])) for p in parts[:-1]]
    rows = []
    for (a, b), c in pairs.items():
        if not pearson_pass(c, m, left[a], right[b], price):
            continue
        xs = [pc.get((a, b), 0) for pc in per]
        _, _, lf = PL.law(xs)
        if lf is None:
            continue
        back = pearson_pass(hp.get((a, b), 0), hm, hl.get(a, 0), hr.get(b, 0), hprice)
        rows.append((lf, c, back))
    return rows, price


def report_founding(rows):
    out = {}
    for name, test in (("law ≥ 1/2", lambda lf: 2 * lf >= 1), ("1/8 ≤ law < 1/2", lambda lf: 8 * lf >= 1 and 2 * lf < 1),
                       ("law < 1/8", lambda lf: 8 * lf < 1)):
        grp = [r for r in rows if test(r[0])]
        out[name] = (len(grp), sum(1 for r in grp if r[2]))
    return out


def count_matched(rows):
    """Within thirds of the founded pairs by pooled count: the return rate of law >= 1/2 against the rest."""
    rows = sorted(rows, key=lambda r: r[1])
    n = len(rows)
    out = []
    for t in range(3):
        grp = rows[t * n // 3:(t + 1) * n // 3]
        hi = [r for r in grp if 2 * r[0] >= 1]
        lo = [r for r in grp if 2 * r[0] < 1]
        out.append((grp[0][1] if grp else 0, grp[-1][1] if grp else 0, len(hi), sum(1 for r in hi if r[2]),
                    len(lo), sum(1 for r in lo if r[2])))
    return out


def log_law(stream):
    C = P.bigrams(stream).astype(np.float64)
    kinds = 256
    return np.log2((C + 1.0) / (C.sum(axis=1, keepdims=True) + kinds))


def temperature(a, b, lengths=(4, 8, 16, 32, 64, 128, 256)):
    la, lb = log_law(a[:len(a) // 2]), log_law(b[:len(b) // 2])
    D = la - lb
    ta = np.frombuffer(a[len(a) // 2:], dtype=np.uint8).astype(np.int64)
    tb = np.frombuffer(b[len(b) // 2:], dtype=np.uint8).astype(np.int64)
    da, db = D[ta[:-1], ta[1:]], D[tb[:-1], tb[1:]]
    grid = [2.0 ** (j / 4.0) for j in range(-8, 41)]
    rows = []
    for L in lengths:
        n = min(len(da), len(db)) // L
        sa = da[:n * L].reshape(n, L).sum(axis=1)            # Delta in bits, true class a
        sb = -db[:n * L].reshape(n, L).sum(axis=1)           # Delta toward the true class, true class b
        s = np.concatenate([sa, sb]) * math.log(2.0)
        best = None
        for T in grid:
            ll = -np.logaddexp(0.0, -s / T).mean()           # mean log share dealt to the true class
            if best is None or ll > best[0]:
                best = (ll, T)
        at1 = -np.logaddexp(0.0, -s).mean()
        atL = -np.logaddexp(0.0, -s / L).mean()
        ln2 = math.log(2.0)
        varw = float((sa.var() + sb.var()) / 2.0) * ln2 * ln2      # variance between stretches, within a class
        pred = varw / (2.0 * float(s.mean())) if s.mean() > 0 else float("nan")
        atP = -np.logaddexp(0.0, -s / pred).mean() if pred == pred and pred > 0 else float("nan")
        rows.append((L, 2 * n, float((s > 0).mean()), best[1], best[0] / math.log(2.0), at1 / math.log(2.0),
                     atL / math.log(2.0), pred, atP / math.log(2.0), varw))
    return rows


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("out", type=Path)
    ap.add_argument("--data", type=Path, required=True)
    ap.add_argument("--octets", type=int, default=1 << 20)
    args = ap.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    S = P.streams(args.data, args.octets)
    rep, num = [f"# Two tests\n\nStreams of at most {args.octets} octets."], {}

    rep.append("\n## Founding on what placements share\n\nPairs founded on seven placements by the present law, and how "
               "many return on the eighth, by the law fraction of their counts on the seven.\n\n| Stream | Units | "
               "Founded | law ≥ 1/2: pairs | return | 1/8 ≤ law < 1/2: pairs | return | law < 1/8: pairs | return |\n"
               "| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |")
    matched = []
    for name in ("speech", "prose", "math", "python", "c", "lean"):
        st = S[name]
        head = st[:1 << 18]
        groups, _ = M.octet_groups(head, len(head).bit_length())
        sep = M.separators(head, groups, len(head).bit_length())
        ids, wseq, cur = {}, [], bytearray()
        for bt in st:
            if bt in sep:
                if cur:
                    wseq.append(ids.setdefault(bytes(cur), len(ids)))
                    cur = bytearray()
            else:
                cur.append(bt)
        for units, seq in (("octets", list(st)), ("words", wseq)):
            rows, _ = founding(seq)
            r = report_founding(rows)
            cells = []
            for key in ("law ≥ 1/2", "1/8 ≤ law < 1/2", "law < 1/8"):
                n_, back = r[key]
                cells += [str(n_), dec(F(back, n_)) if n_ else "-"]
            rep.append(f"| {name} | {units} | {len(rows)} | " + " | ".join(cells) + " |")
            num[f"{name}.{units}"] = {k: list(v) for k, v in r.items()}
            matched.append((name, units, count_matched(rows)))
    rep.append("\nThe same within thirds of the founded pairs by pooled count (so that a larger count alone cannot "
               "explain it): return rate with law ≥ 1/2 against law < 1/2.\n\n| Stream | Units | Counts in the third | "
               "law ≥ 1/2: pairs | return | law < 1/2: pairs | return |\n| --- | --- | --- | ---: | ---: | ---: | ---: |")
    for name, units, thirds in matched:
        for lo, hi, nh, bh, nl, bl in thirds:
            rep.append(f"| {name} | {units} | {lo}–{hi} | {nh} | {dec(F(bh, nh)) if nh else '-'} | {nl} | "
                       f"{dec(F(bl, nl)) if nl else '-'} |")

    rep.append("\n## The temperature of a choice held over a span\n\nFor two classes and stretches of L octets: the "
               "share of stretches whose code-length difference points at the true class, the temperature T under "
               "which the held-out labels are likeliest (searched on a grid of quarter powers of two), and the mean "
               "log share (bits) dealt to the true class at that T, at T = 1 and at T = L. The last two columns use no "
               "search: T read as the variance of the evidence between stretches of one class over twice its mean (the "
               "excess a stretch has of its own over what stretches share), and the log share dealt at that T.\n\n| Classes | L | "
               "Stretches | Points at the true class | Calibrating T | log share at it | at T = 1 | at T = L | "
               "T from variance / (2 mean) | log share at it |\n"
               "| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |")
    fits = []
    for a, b in (("prose", "math"), ("python", "c"), ("prose", "lean"), ("speech", "math")):
        sa, sb = S[a], S[b]
        if a == "speech":
            sb = bytes(x - 32 if 97 <= x <= 122 else x for x in sb)      # one case, so that case is not the class
        rows = temperature(sa, sb)
        for L, n, acc, T, ll, l1, lL, pred, lP, _ in rows:
            rep.append(f"| {a} / {b} | {L} | {n} | {acc:.3f} | {T:.2f} | {ll:.3f} | {l1:.3f} | {lL:.3f} | "
                       f"{pred:.2f} | {lP:.3f} |")
        xs = [math.log(r[0]) for r in rows]
        ys = [math.log(r[3]) for r in rows]
        mx, my = sum(xs) / len(xs), sum(ys) / len(ys)
        slope = sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)
        vs = [math.log(r[9]) for r in rows]
        mv = sum(vs) / len(vs)
        vslope = sum((x - mx) * (v - mv) for x, v in zip(xs, vs)) / sum((x - mx) ** 2 for x in xs)
        fits.append((a, b, slope, math.exp(my - slope * mx), vslope))
        num[f"T.{a}.{b}"] = [[r[0], r[3], r[7]] for r in rows]
    rep.append("\nIndependent octets would give a variance between stretches that grows as L, and a temperature that "
               "does not grow.\n\n| Classes | T grows as L to the power | T at L = 1 (extrapolated) | "
               "Variance between stretches grows as L to the power |\n| --- | ---: | ---: | ---: |")
    for a, b, slope, t1, vslope in fits:
        rep.append(f"| {a} / {b} | {slope:.2f} | {t1:.2f} | {vslope:.2f} |")
        num[f"fit.{a}.{b}"] = [slope, t1, vslope]

    (args.out / "report.md").write_text("\n".join(rep) + "\n", encoding="utf-8")
    (args.out / "numbers.json").write_text(json.dumps(num, indent=1), encoding="utf-8")
    print("\n".join(rep))


if __name__ == "__main__":
    main()
