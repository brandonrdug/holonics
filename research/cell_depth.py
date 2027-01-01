#!/usr/bin/env python3
"""Where is the remaining code length: in the depth of the cell economy?

An exterior instrument beside Athena (research/RETURNS_OF_THREE_KINDS.md, sections 9 to 11). Each stream is heard
once and in order and each octet is priced before it is learned.

The economy: a cell is a context, the last d octets. The cell of one octet more (one further back) is a candidate of
its parent, counted each time it is heard; it is founded when its count passes the price, the binary places of the
octets heard, and from then on keeps the counts of what follows it. No depth is fixed: a context deepens where its
count pays. Cells are not dissolved here.

Hearing: every founded cell on the path of the present context speaks its own counts, and all speak at one door
with the law of single octets, each in proportion to the rate its credit has earned (by its depth and the binary
place of the count it speaks from).

Read:
1. Depth. The same economy with its depth capped at 1, 2, 3, 4, 6, 8, 16, and uncapped.
2. Price. The same at half, a quarter and an eighth of the price, and with a candidate founded the second time
   it is heard (depth capped at 16).
3. Founding by shared count. The stream so far is kept in at most eight equal placements (their size doubles as the
   stream grows). A candidate is founded when its count passes the price and the placements share it:
   2 x mean_{i != j} c_i c_j >= mean_i c_i (c_i - 1).
4. Turnover on top: the counts of the last 2^j octets for every j speak at the same door.
5. The twin: the same cells heard one over another, the deepest last, an unseen successor keeping the share of the
   kinds seen (the escape of PPM, method C, without exclusion).
6. xz and bzip2 on the same octets.
7. What the price is paid in (`--price`): hearings, with the cell founded empty or with the counts it kept as a
   candidate; or saved code length, a candidate founded when what it would have saved passes the price in bits.

    python3 research/cell_depth.py OUT --data DATA [--octets N] [--jobs J]

Logarithms are read in floating point, for reading only.
"""
import argparse
import bz2
import json
import lzma
import math
from multiprocessing import Pool
from pathlib import Path

import periodic_table as P


def economy(x, cap=None, shared=False, turnover=False, chain=False, shift=0, second=False, keep=False,
            saving=False):
    """shift: the price is the binary places of the octets heard, shifted down by this many places.
    second: a candidate is founded the second time it is heard (a price of one).
    keep: a candidate keeps the counts of what follows it, and is founded with them.
    saving: the price is paid in bits and not in hearings: a candidate (keeping its counts) is founded when the
    code length it would have saved, speaking over the share actually dealt, passes the price."""
    keep = keep or saving
    n = len(x)
    U = [1] * 256
    tot = 256
    nodes = {}
    root = {}
    R, N = {}, {}
    bits = 0.0
    log2 = math.log2
    founded = 0
    deep = 0
    depth_sum = 0
    ep, S = 0, 1
    if turnover:
        places = list(range(n.bit_length(), 3, -1))
        E = [[[0] * 256 for _ in range(256)] for _ in places]
        Ea = [[0] * 256 for _ in places]
    for t in range(1, n):
        b = x[t]
        a = x[t - 1]
        price = 1 if second else t.bit_length() >> shift
        path = []
        d = 1
        while d <= t and (cap is None or d <= cap):
            node = nodes.get(x[t - d:t])
            if node is None:
                break
            path.append(node)
            d += 1
        deepest = d - 1
        depth_sum += deepest
        g = U[b] / tot
        if chain:
            p = g
            for node in path:
                nn = node[0]
                if nn:
                    kinds = len(node[1])
                    p = (node[1].get(b, 0) + kinds * p) / (nn + kinds)
        else:
            says = []
            total = 0.0
            dd = 0
            for node in path:
                dd += 1
                nn = node[0]
                if nn:
                    key = (dd, nn.bit_length())
                    r = (R.get(key, 0.0) + 1.0) / (N.get(key, 0.0) + 2.0)
                    says.append((key, r, node[1].get(b, 0) / nn))
                    total += r
            if turnover:
                for j in range(len(places)):
                    ea = Ea[j][a]
                    if ea:
                        key = (-1 - j, ea.bit_length())
                        r = (R.get(key, 0.0) + 1.0) / (N.get(key, 0.0) + 2.0)
                        says.append((key, r, E[j][a][b] / ea))
                        total += r
            kb = (0, len(says))
            r0 = (R.get(kb, 0.0) + 1.0) / (N.get(kb, 0.0) + 2.0)
            total += r0
            p = r0 * g
            for (_, r, own) in says:
                p += r * own
            p /= total
            R[kb] = R.get(kb, 0.0) + r0 * g / (total * p)
            N[kb] = N.get(kb, 0.0) + 1.0
            for (key, r, own) in says:
                R[key] = R.get(key, 0.0) + r * own / (total * p)
                N[key] = N.get(key, 0.0) + 1.0
        bits -= log2(p)
        for node in path:
            node[0] += 1
            node[1][b] = node[1].get(b, 0) + 1
        U[b] += 1
        tot += 1
        if turnover:
            for j, pl in enumerate(places):
                W = 1 << pl
                if t > W:
                    i0 = x[t - W - 1]
                    E[j][i0][x[t - W]] -= 1
                    Ea[j][i0] -= 1
                E[j][a][b] += 1
                Ea[j][a] += 1
        # the candidate: the present context one octet deeper than its deepest founded cell
        nd = deepest + 1
        if t - nd >= 0 and (cap is None or nd <= cap):
            cands = path[-1][2] if path else root
            key = x[t - nd]
            if shared:
                while t >= 8 * S:
                    S *= 2
                    ep += 1
                ent = cands.get(key)
                if ent is None:
                    ent = cands[key] = [ep, 0, 0, 0, 0, 0, 0, 0, 0]
                while ent[0] < ep:
                    ent[1:] = [ent[1] + ent[2], ent[3] + ent[4], ent[5] + ent[6], ent[7] + ent[8], 0, 0, 0, 0]
                    ent[0] += 1
                cur = t // S
                ent[1 + cur] += 1
                k = cur + 1
                s = q = 0
                for c in ent[1:1 + k]:
                    s += c
                    q += c * c
                ok = s > price and k >= 2 and 2 * (s * s - q) >= (q - s) * (k - 1)
            elif keep:
                ent = cands.get(key)
                if ent is None:
                    ent = cands[key] = [0, {}, 0.0]
                nn = ent[0]
                if saving and nn:
                    kinds = len(ent[1])
                    ent[2] += log2((ent[1].get(b, 0) + kinds * p) / ((nn + kinds) * p))
                ent[0] = nn + 1
                ent[1][b] = ent[1].get(b, 0) + 1
                ok = ent[2] > price if saving else ent[0] > price
                if ok:
                    nodes[x[t - nd:t]] = [ent[0], ent[1], {}]
                    del cands[key]
                    founded += 1
                    if nd > deep:
                        deep = nd
                    ok = False
            else:
                c = cands.get(key, 0) + 1
                cands[key] = c
                ok = c > price
            if ok:
                nodes[x[t - nd:t]] = [0, {}, {}]
                del cands[key]
                founded += 1
                if nd > deep:
                    deep = nd
    return {"bits": bits / (n - 1), "cells": founded, "deepest": deep, "mean_depth": depth_sum / (n - 1)}


CAPS = (1, 2, 3, 4, 6, 8, 16, None)
PRICES = (("the price", {}), ("half", {"shift": 1}), ("a quarter", {"shift": 2}), ("an eighth", {"shift": 3}),
          ("heard twice", {"second": True}))


def one(job):
    name, raw = job
    n = len(raw)
    out = {"name": name, "n": n}
    out["caps"] = {str(c): economy(raw, cap=c) for c in CAPS}
    out["shared"] = economy(raw, shared=True)
    out["turnover"] = economy(raw, turnover=True)
    out["chain"] = economy(raw, chain=True)
    out["price"] = {}
    for label, kw in PRICES:
        out["price"][label] = {"door": economy(raw, cap=16, **kw), "chain": economy(raw, cap=16, chain=True, **kw)}
    out["shared second"] = economy(raw, cap=16, shared=True, second=True, chain=True)
    out["xz"] = 8 * len(lzma.compress(raw, preset=9 | lzma.PRESET_EXTREME)) / n
    out["bzip2"] = 8 * len(bz2.compress(raw, 9)) / n
    return out


def one_price(job):
    """What the price of founding is paid in: hearings or saved code length. Depth capped at 16, one door."""
    name, raw = job
    n = len(raw)
    out = {"name": name, "n": n, "hearings": {}, "kept": {}, "saved": {}}
    for label, kw in PRICES:
        out["hearings"][label] = economy(raw, cap=16, **kw)
        out["kept"][label] = economy(raw, cap=16, keep=True, **kw)
    for label, kw in PRICES[:4]:
        out["saved"][label] = economy(raw, cap=16, saving=True, **kw)
    out["saved"]["one bit"] = economy(raw, cap=16, saving=True, second=True)
    out["all"] = economy(raw, cap=16, keep=True, second=True, turnover=True)
    out["xz"] = 8 * len(lzma.compress(raw, preset=9 | lzma.PRESET_EXTREME)) / n
    out["bzip2"] = 8 * len(bz2.compress(raw, 9)) / n
    return out


def price_report(args, S, names):
    with Pool(args.jobs) as pool:
        res = pool.map(one_price, [(nm, S[nm]) for nm in names])
    rep = [f"# What the price of founding is paid in\n\nStreams of at most {args.octets} octets, each heard once and in "
           "order; depth capped at 16; every cell heard at one door. Cells founded ; bits an octet."]
    for key, title in (("hearings", "Paid in hearings, the cell founded empty"),
                       ("kept", "Paid in hearings, the cell founded with the counts it kept as a candidate"),
                       ("saved", "Paid in saved code length (bits), the cell founded with its counts")):
        labels = list(res[0][key])
        rep.append(f"\n## {title}\n\n| Stream | " + " | ".join(lb[0].upper() + lb[1:] for lb in labels) +
                   " |\n| --- |" + " --- |" * len(labels))
        for r in res:
            rep.append(f"| {r['name']} | " + " | ".join(f"{r[key][lb]['cells']} ; {r[key][lb]['bits']:.3f}"
                                                      for lb in labels) + " |")
    rep.append("\n## The whole stack beside the baselines\n\nCells founded the second time they are heard, with their "
               "counts, and the counts of the last 2^j octets for every j, all at one door.\n\n| Stream | Cells | "
               "Bits an octet | xz | bzip2 | Against the better baseline |\n| --- | ---: | ---: | ---: | ---: | ---: |")
    for r in res:
        best = min(r["xz"], r["bzip2"])
        rep.append(f"| {r['name']} | {r['all']['cells']} | {r['all']['bits']:.3f} | {r['xz']:.3f} | {r['bzip2']:.3f} | "
                   f"{100 * (r['all']['bits'] / best - 1):+.1f}% |")
    (args.out / "price.md").write_text("\n".join(rep) + "\n", encoding="utf-8")
    (args.out / "price.json").write_text(json.dumps(res, indent=1), encoding="utf-8")
    print("\n".join(rep))


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("out", type=Path)
    ap.add_argument("--data", type=Path, required=True)
    ap.add_argument("--octets", type=int, default=1 << 20)
    ap.add_argument("--jobs", type=int, default=6)
    ap.add_argument("--price", action="store_true", help="only: what the price of founding is paid in")
    args = ap.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    S = P.streams(args.data, args.octets)
    names = ("speech", "prose", "math", "python", "c", "lean")
    if args.price:
        price_report(args, S, names)
        return
    with Pool(args.jobs) as pool:
        res = pool.map(one, [(nm, S[nm]) for nm in names])
    rep = [f"# The depth of the cell economy\n\nStreams of at most {args.octets} octets, each heard once and in order."]
    rep.append("\n## Depth\n\nBits an octet with the depth of a cell capped, and uncapped.\n\n| Stream | Depth 1 | 2 | 3 | "
               "4 | 6 | 8 | 16 | Uncapped | xz | bzip2 |\n| --- |" + " ---: |" * 10)
    for r in res:
        rep.append(f"| {r['name']} | " + " | ".join(f"{r['caps'][str(c)]['bits']:.3f}" for c in CAPS) +
                   f" | {r['xz']:.3f} | {r['bzip2']:.3f} |")
    rep.append("\n## The economy uncapped\n\n| Stream | Cells founded | Deepest | Mean depth of the deepest cell that "
               "speaks | Bits an octet | Founded by shared count: cells | bits | With turnover at every place: bits | "
               "Heard one over another (the twin): bits |\n| --- |" + " ---: |" * 8)
    for r in res:
        u = r["caps"]["None"]
        rep.append(f"| {r['name']} | {u['cells']} | {u['deepest']} | {u['mean_depth']:.2f} | {u['bits']:.3f} | "
                   f"{r['shared']['cells']} | {r['shared']['bits']:.3f} | {r['turnover']['bits']:.3f} | "
                   f"{r['chain']['bits']:.3f} |")
    rep.append("\n## The price of founding\n\nDepth capped at 16. The price is the binary places of the octets heard; "
               "then half, a quarter and an eighth of it; then a candidate founded the second time it is heard. For "
               "each: cells founded, mean depth of the deepest cell that speaks, and bits an octet heard at one door "
               "; heard one over another.\n\n| Stream | " + " | ".join(lb[0].upper() + lb[1:] for lb, _ in PRICES) +
               " | Heard twice and shared, one over another | xz | bzip2 |\n| --- |" + " --- |" * (len(PRICES) + 1) +
               " ---: | ---: |")
    for r in res:
        cells = []
        for lb, _ in PRICES:
            e = r["price"][lb]
            cells.append(f"{e['door']['cells']} ; {e['door']['mean_depth']:.1f} ; {e['door']['bits']:.3f} ; "
                         f"{e['chain']['bits']:.3f}")
        ss = r["shared second"]
        rep.append(f"| {r['name']} | " + " | ".join(cells) + f" | {ss['cells']} ; {ss['mean_depth']:.1f} ; "
                   f"{ss['bits']:.3f} | {r['xz']:.3f} | {r['bzip2']:.3f} |")
    (args.out / "report.md").write_text("\n".join(rep) + "\n", encoding="utf-8")
    (args.out / "numbers.json").write_text(json.dumps(res, indent=1), encoding="utf-8")
    print("\n".join(rep))


if __name__ == "__main__":
    main()
