#!/usr/bin/env python3
"""Holds inside holds, and classes that return: two things the single hold lacked.

An exterior instrument beside Athena, after research/hold_episodes.py (RETURNS_OF_THREE_KINDS.md, section 8). Each
stream is heard once and in order and each octet is priced before it is learned.

A chain of holds speaks over the law: the first over the law, the second over the first, and so on. Each is heard at
the rate its say has come true (a count by the binary place of the count it speaks from). Each keeps the sum of what
it saves against the chain below it, and is released when that sum has fallen from its peak by more than the price
of naming a cut inside its parent: the binary places of the octets its parent's episode has heard (the stream, for
the first). A cut is then cheaper to name inside a short parent, and no span is fixed.

Classes that return (the first hold only): at release, a hold whose peak saving passed the price keeps its counts as
they stood at the peak, as a class. The next episode is scored under every kept class on what was heard since the
peak; the best class is taken up again if it saves more there than the price of naming one class among those kept,
and otherwise the episode begins from those octets alone.

Tempered decisions: a hold's evidence summed over a span is not a sum of independent octets. Each hold keeps, by
the binary place of the span, the variance of its own summed evidence, and so the inflation of that variance over
what independent octets would give. A fall from the peak, a peak saving, or a class's score over a span is divided
by the inflation at that span before it is weighed against a price (RETURNS_OF_THREE_KINDS.md, section 7: the
temperature of a choice held over a span).

The twin of a chain of holds is a chain of fixed windows (the last 65536 octets, inside them the last 4096, inside
them the last 256), each heard by count in the same way.

The law below: pairs of octets (order 1), or triples over pairs (order 2: the successors of the last two octets,
speaking over the pair law as the pair law speaks over single octets). At order 2 each hold and each window keeps
both counts and says both, pairs first.

    python3 research/hold_nested.py OUT --data DATA [--octets N] [--jobs J]

Read: code length in bits an octet beside the law, the single hold, and the best fixed window heard by count; the
inflation of summed centred surprise at spans of 4096 octets and the power its variance grows as
(hold_episodes.inflation). Logarithms are read in floating point, for reading only.
"""
import argparse
import json
import math
from multiprocessing import Pool
from pathlib import Path

import numpy as np

import hold_episodes as H
import periodic_table as P

K = 256


def say(own_row, count, R, N, p, b):
    """One say of a knower over the chain below it, heard at the rate that say has come true."""
    k = int(count).bit_length()
    while len(R) <= k:
        R.append(0.0)
        N.append(0.0)
    lam = (R[k] + 1.0) / (N[k] + 2.0)
    own = own_row / count
    q = lam * own + (1.0 - lam) * p
    R[k] += lam * float(own[b]) / float(q[b])
    N[k] += 1.0
    return q


def law_share(C, Ca, Ta, U, tot, C2, a, c2):
    if Ca[a] > 0:
        p = (C[a] + Ta[a] * (U / tot)) / (Ca[a] + Ta[a])
    else:
        p = U / tot
    if c2 >= 0:
        ent = C2.get(c2)
        if ent is not None:
            p = (ent[0] + ent[2] * p) / (ent[1] + ent[2])
    return p


def law_learn(C, Ca, Ta, U, C2, a, b, c2):
    if C[a, b] == 0.0:
        Ta[a] += 1.0
    C[a, b] += 1.0
    Ca[a] += 1.0
    U[b] += 1.0
    if c2 >= 0:
        ent = C2.get(c2)
        if ent is None:
            ent = C2[c2] = [np.zeros(K), 0.0, 0.0]
        if ent[0][b] == 0.0:
            ent[2] += 1.0
        ent[0][b] += 1.0
        ent[1] += 1.0


SPANS = 24


def inflation_at(lv, span):
    """The inflation of the variance of this hold's summed evidence at a span, from its own record; at least one."""
    cnt, sq = lv["cnt"], lv["sq"]
    if cnt[0] < 32:
        return 1.0
    mean = lv["tot"] / cnt[0]
    var0 = sq[0] / cnt[0] - mean * mean
    if var0 <= 0.0:
        return 1.0
    j = max(0, min(int(span).bit_length() - 1, SPANS - 1))
    while j > 0 and cnt[j] < 16:
        j -= 1
    width = float(1 << j)
    v = (sq[j] / cnt[j] - (mean * width) ** 2) / (width * var0)
    return v if v > 1.0 else 1.0


def record(lv, e):
    """Add one octet's evidence to the record of summed evidence by binary span."""
    lv["tot"] += e
    acc, sq, cnt = lv["acc"], lv["sq"], lv["cnt"]
    sq[0] += e * e
    cnt[0] += 1
    steps = cnt[0]
    carry = e
    j = 1
    while j < SPANS:
        acc[j] += carry
        if steps % (1 << j):
            break
        carry = acc[j]
        sq[j] += carry * carry
        cnt[j] += 1
        acc[j] = 0.0
        j += 1


def chain(x, depth, returning=False, order=1, tempered=False):
    assert not (returning and order == 2)
    n = len(x)
    U = np.ones(K)
    tot = float(K)
    C = np.zeros((K, K)); Ca = np.zeros(K); Ta = np.zeros(K)
    C2 = {}
    L = [{"E": np.zeros((K, K)), "Ea": np.zeros(K), "touched": [], "since": [], "S": 0.0, "M": 0.0, "t0": 0,
          "R": [], "N": [], "cuts": [], "cid": None, "e": 0.0, "lg": 0.0, "E2": {}, "R2": [], "N2": [],
          "tot": 0.0, "acc": [0.0] * SPANS, "sq": [0.0] * SPANS, "cnt": [0] * SPANS} for _ in range(depth)]
    classes = []
    stats = {"returns": 0, "returned_octets": 0, "founded": 0}
    cl = np.zeros(n); z = np.zeros(n)
    log2 = math.log2

    def release(lv, i, t):
        lv["cuts"].append(t)
        E, Ea = lv["E"], lv["Ea"]
        keep = returning and i == 0
        earned = lv["M"] / inflation_at(lv, t - lv["t0"] + 1) if tempered else lv["M"]
        if keep and earned > t.bit_length():
            d = {}
            for pr in lv["touched"]:
                d[pr] = float(E[pr])
            for (_, u, v, _) in lv["since"]:
                d[(u, v)] -= 1.0
            d = {pr: c for pr, c in d.items() if c > 0.0}
            da = {}
            for (u, _), c in d.items():
                da[u] = da.get(u, 0.0) + c
            if d:
                if lv["cid"] is None:
                    classes.append((d, da))
                    stats["founded"] += 1
                else:
                    classes[lv["cid"]] = (d, da)
        for (u, v) in lv["touched"]:
            E[u, v] = 0.0
            Ea[u] = 0.0
        lv["touched"] = []
        lv["E2"] = {}
        lv["cid"] = None
        if keep and classes:
            R, N = lv["R"], lv["N"]
            best, top = None, 0.0
            for cid, (d, da) in enumerate(classes):
                sc = 0.0
                for (_, u, v, lg) in lv["since"]:
                    ea = da.get(u)
                    if ea:
                        k = int(ea).bit_length()
                        lam = (R[k] + 1.0) / (N[k] + 2.0) if k < len(R) else 0.5
                        sc += log2(lam * d.get((u, v), 0.0) / ea + (1.0 - lam) * 2.0 ** lg) - lg
                if sc > top:
                    best, top = cid, sc
            if tempered:
                top /= inflation_at(lv, len(lv["since"]) + 1)
            if best is not None and top > len(classes).bit_length():
                d, da = classes[best]
                for (u, v), c in d.items():
                    E[u, v] = c
                    lv["touched"].append((u, v))
                for u, c in da.items():
                    Ea[u] = c
                lv["cid"] = best
                stats["returns"] += 1
        for (w, u, v, _) in lv["since"]:
            if E[u, v] == 0.0:
                lv["touched"].append((u, v))
            E[u, v] += 1.0
            Ea[u] += 1.0
            if w >= 0:
                ent = lv["E2"].get(w)
                if ent is None:
                    ent = lv["E2"][w] = [np.zeros(K), 0.0]
                ent[0][v] += 1.0
                ent[1] += 1.0
        lv["since"] = []
        lv["S"] = lv["M"] = 0.0
        lv["t0"] = t

    for t in range(1, n):
        a = x[t - 1]; b = x[t]
        c2 = x[t - 2] * K + a if (order == 2 and t >= 2) else -1
        p = law_share(C, Ca, Ta, U, tot, C2, a, c2)
        below = float(p[b])
        for lv in L:
            ea = lv["Ea"][a]
            lv["lg"] = log2(below)
            if ea > 0:
                p = say(lv["E"][a], ea, lv["R"], lv["N"], p, b)
                if c2 >= 0:
                    ent = lv["E2"].get(c2)
                    if ent is not None:
                        p = say(ent[0], ent[1], lv["R2"], lv["N2"], p, b)
                here = float(p[b])
                lv["e"] = log2(here) - lv["lg"]
                below = here
            else:
                lv["e"] = 0.0
        lp = np.log2(np.maximum(p, 1e-300))
        c = -float(lp[b])
        cl[t] = c
        z[t] = c + float((p * lp).sum())
        if L and L[0]["cid"] is not None:
            stats["returned_octets"] += 1
        for i, lv in enumerate(L):
            lv["S"] += lv["e"]
            if tempered:
                record(lv, lv["e"])
            if lv["S"] >= lv["M"]:
                lv["M"] = lv["S"]
                lv["since"] = []
            else:
                age = t if i == 0 else t - L[i - 1]["t0"] + 1
                fall = lv["M"] - lv["S"]
                if tempered:
                    fall /= inflation_at(lv, len(lv["since"]) + 1)
                if fall > age.bit_length():
                    release(lv, i, t)
            lv["since"].append((c2, a, b, lv["lg"]))
            E = lv["E"]
            if E[a, b] == 0.0:
                lv["touched"].append((a, b))
            E[a, b] += 1.0
            lv["Ea"][a] += 1.0
            if c2 >= 0:
                ent = lv["E2"].get(c2)
                if ent is None:
                    ent = lv["E2"][c2] = [np.zeros(K), 0.0]
                ent[0][b] += 1.0
                ent[1] += 1.0
        law_learn(C, Ca, Ta, U, C2, a, b, c2)
        tot += 1.0
    spans = []
    for lv in L:
        s = np.diff(np.array([0] + lv["cuts"] + [n]))
        spans.append((len(s), int(np.median(s))))
    stats["classes"] = len(classes)
    return cl, z, spans, stats


def windows(x, Ws, order=1, door=False, tap=None):
    """The twin: a chain of fixed windows over the law, the longest first, each heard by count.
    door: the law and every window speak at one door instead of one over another. Each say has the rate its credit
    has earned, by the binary place of the count it speaks from (the law's by how many others speak), and the shares
    dealt are the rates over their sum."""
    n = len(x)
    RL, NL = [], []
    U = np.ones(K)
    tot = float(K)
    C = np.zeros((K, K)); Ca = np.zeros(K); Ta = np.zeros(K)
    C2 = {}
    V = [{"W": W, "E": np.zeros((K, K)), "Ea": np.zeros(K), "E2": {}, "R": [], "N": [], "R2": [], "N2": []}
         for W in Ws]
    cl = np.zeros(n); z = np.zeros(n)
    for t in range(1, n):
        a = x[t - 1]; b = x[t]
        c2 = x[t - 2] * K + a if (order == 2 and t >= 2) else -1
        p = law_share(C, Ca, Ta, U, tot, C2, a, c2)
        if door:
            says = []
            for v in V:
                ea = v["Ea"][a]
                if ea > 0:
                    says.append((v["E"][a] / ea, v["R"], v["N"], int(ea).bit_length()))
                    if c2 >= 0:
                        ent = v["E2"].get(c2)
                        if ent is not None and ent[1] > 0:
                            says.append((ent[0] / ent[1], v["R2"], v["N2"], int(ent[1]).bit_length()))
            m = len(says)
            while len(RL) <= m:
                RL.append(0.0)
                NL.append(0.0)
            rates = []
            for (_, R, N, k) in says:
                while len(R) <= k:
                    R.append(0.0)
                    N.append(0.0)
                rates.append((R[k] + 1.0) / (N[k] + 2.0))
            r0 = (RL[m] + 1.0) / (NL[m] + 2.0)
            total = r0 + sum(rates)
            g = p
            p = (r0 / total) * g
            for (own, _, _, _), r in zip(says, rates):
                p = p + (r / total) * own
            pb = float(p[b])
            RL[m] += (r0 / total) * float(g[b]) / pb
            NL[m] += 1.0
            for (own, R, N, k), r in zip(says, rates):
                R[k] += (r / total) * float(own[b]) / pb
                N[k] += 1.0
        else:
            for v in V:
                ea = v["Ea"][a]
                if ea > 0:
                    p = say(v["E"][a], ea, v["R"], v["N"], p, b)
                    if c2 >= 0:
                        ent = v["E2"].get(c2)
                        if ent is not None and ent[1] > 0:
                            p = say(ent[0], ent[1], v["R2"], v["N2"], p, b)
        lp = np.log2(np.maximum(p, 1e-300))
        c = -float(lp[b])
        cl[t] = c
        z[t] = c + float((p * lp).sum())
        if tap is not None:
            tap(t, p, lp, b)
        for v in V:
            W = v["W"]
            if t > W:
                i = x[t - W - 1]; j = x[t - W]
                v["E"][i, j] -= 1.0
                v["Ea"][i] -= 1.0
                if order == 2 and t - W - 2 >= 0:
                    ent = v["E2"][x[t - W - 2] * K + i]
                    ent[0][j] -= 1.0
                    ent[1] -= 1.0
            v["E"][a, b] += 1.0
            v["Ea"][a] += 1.0
            if c2 >= 0:
                ent = v["E2"].get(c2)
                if ent is None:
                    ent = v["E2"][c2] = [np.zeros(K), 0.0]
                ent[0][b] += 1.0
                ent[1] += 1.0
        law_learn(C, Ca, Ta, U, C2, a, b, c2)
        tot += 1.0
    return cl, z


CONFIGS = (("one hold", 1, False), ("two holds", 2, False), ("three holds", 3, False),
           ("one hold, classes return", 1, True), ("two holds, classes return", 2, True))
NEST = (65536, 4096, 256)
TEMPERED = (("three holds, tempered", 3, False, 1), ("one hold, classes return, tempered", 1, True, 1),
            ("two holds, classes return, tempered", 2, True, 1), ("three holds 2, tempered", 3, False, 2))


def one(job):
    name, raw = job
    x = list(raw)
    n = len(x)
    out = {"name": name}
    cl0, z0, _, _ = H.heard(x, False)
    rows, power, _ = H.inflation(z0)
    out["law"] = (float(cl0[1:].mean()), rows[-1][1], power)
    out["windows"] = [H.windowed(x, W) for W in (256, 4096, 65536)]
    for label, depth, ret in CONFIGS:
        cl, z, spans, stats = chain(x, depth, ret)
        rows, power, mean = H.inflation(z)
        out[label] = {"bits": float(cl[1:].mean()), "inflation": rows[-1][1], "span": rows[-1][0], "power": power,
                      "mean_z": mean, "spans": spans, "stats": stats, "n": n}

    def read(cl, z):
        rows, power, mean = H.inflation(z)
        return {"bits": float(cl[1:].mean()), "inflation": rows[-1][1], "power": power, "mean_z": mean}

    for label, depth, ret, order in TEMPERED:
        cl, z, spans, stats = chain(x, depth, ret, order=order, tempered=True)
        out[label] = read(cl, z)
        out[label]["spans"] = spans
        out[label]["stats"] = stats
        out[label]["n"] = n
    places = [j for j in range(n.bit_length(), 3, -1)]
    out["every place"] = read(*windows(x, tuple(1 << j for j in places)))
    out["every place"]["windows"] = len(places)
    even = [j for j in places if j % 2 == 0]
    out["every place 2"] = read(*windows(x, tuple(1 << j for j in even), order=2))
    out["every place 2"]["windows"] = len(even)
    out["nest of windows"] = read(*windows(x, NEST))
    cl, z, _, _ = chain(x, 0, order=2)
    out["law 2"] = read(cl, z)
    cl, z, spans, _ = chain(x, 3, order=2)
    out["three holds 2"] = read(cl, z)
    out["three holds 2"]["spans"] = spans
    out["nest of windows 2"] = read(*windows(x, NEST, order=2))
    return out


def one_door(job):
    """One door against one over another: the same windows, heard both ways."""
    name, raw = job
    x = list(raw)
    n = len(x)
    out = {"name": name}

    def read(cl, z):
        rows, power, mean = H.inflation(z)
        return {"bits": float(cl[1:].mean()), "inflation": rows[-1][1], "power": power, "mean_z": mean}

    places = [j for j in range(n.bit_length(), 3, -1)]
    every = tuple(1 << j for j in places)
    second = tuple(1 << j for j in places if j % 2 == 0)
    for order, wide in ((1, every), (2, second)):
        cl, z, _, _ = chain(x, 0, order=order)
        out[f"law {order}"] = read(cl, z)
        for label, Ws in (("nest", NEST), ("every", wide)):
            for d in (False, True):
                out[f"{label} {order} {'door' if d else 'chain'}"] = read(*windows(x, Ws, order=order, door=d))
    return out


def door_report(args, S, names):
    with Pool(args.jobs) as pool:
        res = pool.map(one_door, [(nm, S[nm]) for nm in names])
    rep = [f"# One door, or one over another\n\nStreams of at most {args.octets} octets, each heard once and in order. "
           "The law and fixed windows, heard two ways: each window over the chain below it (one over another), and "
           "all at one door with shares in proportion to the rates their credit has earned. Bits an octet ; mean "
           "centred surprise ; inflation at the longest span ; power."]

    def cell(d):
        return f"{d['bits']:.3f} ; {d['mean_z']:+.2f} ; {d['inflation']:.1f} ; {d['power']:.2f}"

    for order, title, wide in ((1, "Pairs", "every place"), (2, "Triples", "every second place")):
        rep.append(f"\n## {title}\n\n| Stream | The law | Three windows, one over another | at one door | "
                   f"{wide[0].upper() + wide[1:]}, one over another | at one door |\n| --- | --- | --- | --- | --- | --- |")
        for r in res:
            rep.append(f"| {r['name']} | {cell(r[f'law {order}'])} | {cell(r[f'nest {order} chain'])} | "
                       f"{cell(r[f'nest {order} door'])} | {cell(r[f'every {order} chain'])} | "
                       f"{cell(r[f'every {order} door'])} |")
    (args.out / "report.md").write_text("\n".join(rep) + "\n", encoding="utf-8")
    (args.out / "numbers.json").write_text(json.dumps(res, indent=1), encoding="utf-8")
    print("\n".join(rep))


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("out", type=Path)
    ap.add_argument("--data", type=Path, required=True)
    ap.add_argument("--octets", type=int, default=1 << 20)
    ap.add_argument("--jobs", type=int, default=6)
    ap.add_argument("--door", action="store_true", help="only the comparison of one door with one over another")
    args = ap.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    S = P.streams(args.data, args.octets)
    names = ("speech", "prose", "math", "python", "c", "lean")
    if args.door:
        door_report(args, S, names)
        return
    with Pool(args.jobs) as pool:
        res = pool.map(one, [(nm, S[nm]) for nm in names])
    rep = [f"# Holds inside holds, and classes that return\n\nStreams of at most {args.octets} octets, each heard once "
           "and in order."]
    rep.append("\n## Code length\n\nBits an octet.\n\n| Stream | The law | Best window, heard by count | " +
               " | ".join(lb[0].upper() + lb[1:] for lb, _, _ in CONFIGS) + " |\n| --- | ---: | ---: |" +
               " ---: |" * len(CONFIGS))
    for r in res:
        w = min(r["windows"])
        rep.append(f"| {r['name']} | {r['law'][0]:.3f} | {w:.3f} | " +
                   " | ".join(f"{r[lb]['bits']:.3f}" for lb, _, _ in CONFIGS) + " |")
    rep.append("\n## What is left to learn at long spans\n\nThe inflation of summed centred surprise at the longest "
               "span read (4096 octets where the stream allows), then the power of the span its variance grows as.\n\n"
               "| Stream | The law | " + " | ".join(lb[0].upper() + lb[1:] for lb, _, _ in CONFIGS) +
               " |\n| --- | ---: |" + " ---: |" * len(CONFIGS))
    for r in res:
        rep.append(f"| {r['name']} | {r['law'][1]:.1f} ; {r['law'][2]:.2f} | " +
                   " | ".join(f"{r[lb]['inflation']:.1f} ; {r[lb]['power']:.2f}" for lb, _, _ in CONFIGS) + " |")
    rep.append("\n## Episodes and classes\n\nFor each hold of the chain: episodes / median span. For classes: kept, "
               "times one was taken up again, and the share of octets heard under a class taken up again.\n\n"
               "| Stream | Two holds | Three holds | One hold, classes return | Classes kept | Taken up again | "
               "Share of octets | Mean centred surprise (three holds) |\n| --- | --- | --- | --- | ---: | ---: | ---: | ---: |")
    for r in res:
        def sp(lb):
            return ", ".join(f"{c} / {m}" for c, m in r[lb]["spans"])
        st = r["one hold, classes return"]["stats"]
        rep.append(f"| {r['name']} | {sp('two holds')} | {sp('three holds')} | {sp('one hold, classes return')} | "
                   f"{st['classes']} | {st['returns']} | "
                   f"{st['returned_octets'] / r['one hold, classes return']['n']:.3f} | "
                   f"{r['three holds']['mean_z']:+.3f} |")
    rep.append("\n## Against the fair twin, and over a stronger law\n\nA chain of three holds against a chain of three "
               "fixed windows (65536, 4096, 256), each heard by count, over the pair law and over the law of triples. "
               "Bits an octet, then the inflation at the longest span and the power.\n\n| Stream | Pairs: the law | "
               "three holds | nest of windows | Triples: the law | three holds | nest of windows |\n"
               "| --- | --- | --- | --- | --- | --- | --- |")

    def cell(d):
        return f"{d['bits']:.3f} ; {d['inflation']:.1f} ; {d['power']:.2f}"

    for r in res:
        rep.append(f"| {r['name']} | {r['law'][0]:.3f} ; {r['law'][1]:.1f} ; {r['law'][2]:.2f} | "
                   f"{cell(r['three holds'])} | {cell(r['nest of windows'])} | {cell(r['law 2'])} | "
                   f"{cell(r['three holds 2'])} | {cell(r['nest of windows 2'])} |")
    rep.append("\n## Decisions tempered by the inflation of the hold's own evidence\n\nBits an octet, beside the same "
               "chain with untempered decisions and the nest of windows. Then, for the tempered chains, episodes / "
               "median span for each hold; and for classes: kept, taken up again, share of octets under a class taken "
               "up again.\n\n| Stream | Three holds | tempered | nest of windows | One hold, classes return | tempered | "
               "Two holds, classes return | tempered | Triples: three holds | tempered | nest of windows |\n"
               "| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |")
    for r in res:
        rep.append(f"| {r['name']} | {r['three holds']['bits']:.3f} | {r['three holds, tempered']['bits']:.3f} | "
                   f"{r['nest of windows']['bits']:.3f} | {r['one hold, classes return']['bits']:.3f} | "
                   f"{r['one hold, classes return, tempered']['bits']:.3f} | "
                   f"{r['two holds, classes return']['bits']:.3f} | "
                   f"{r['two holds, classes return, tempered']['bits']:.3f} | {r['three holds 2']['bits']:.3f} | "
                   f"{r['three holds 2, tempered']['bits']:.3f} | {r['nest of windows 2']['bits']:.3f} |")
    rep.append("\n| Stream | Three holds, tempered: episodes / median span | inflation ; power | One hold, classes "
               "return, tempered: episodes / median span | classes kept | taken up again | share of octets |\n"
               "| --- | --- | --- | --- | ---: | ---: | ---: |")
    for r in res:
        a = r["three holds, tempered"]
        c = r["one hold, classes return, tempered"]
        rep.append(f"| {r['name']} | " + ", ".join(f"{k} / {m}" for k, m in a["spans"]) +
                   f" | {a['inflation']:.1f} ; {a['power']:.2f} | " + ", ".join(f"{k} / {m}" for k, m in c["spans"]) +
                   f" | {c['stats']['classes']} | {c['stats']['returns']} | "
                   f"{c['stats']['returned_octets'] / c['n']:.3f} |")
    rep.append("\n## Turnover at every binary place\n\nNo span chosen: the counts of the last 2^j octets for every j "
               "from 4 to the binary places of the stream (every second j over triples), the longest first, each "
               "heard by count. Bits an octet ; inflation at the longest span ; power.\n\n| Stream | Pairs: the law | "
               "nest of three windows | every place | Triples: the law | nest of three windows | every second place |\n"
               "| --- | --- | --- | --- | --- | --- | --- |")
    for r in res:
        rep.append(f"| {r['name']} | {r['law'][0]:.3f} ; {r['law'][1]:.1f} ; {r['law'][2]:.2f} | "
                   f"{cell(r['nest of windows'])} | {cell(r['every place'])} | {cell(r['law 2'])} | "
                   f"{cell(r['nest of windows 2'])} | {cell(r['every place 2'])} |")
    rep.append("\nMean centred surprise, in bits (nought for a knower whose shares come true at their rates).\n\n"
               "| Stream | Pairs: three holds | nest of windows | every place | Triples: the law | three holds | "
               "nest of windows | every second place |\n| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |")
    for r in res:
        rep.append(f"| {r['name']} | {r['three holds']['mean_z']:+.3f} | {r['nest of windows']['mean_z']:+.3f} | "
                   f"{r['every place']['mean_z']:+.3f} | {r['law 2']['mean_z']:+.3f} | "
                   f"{r['three holds 2']['mean_z']:+.3f} | {r['nest of windows 2']['mean_z']:+.3f} | "
                   f"{r['every place 2']['mean_z']:+.3f} |")
    (args.out / "report.md").write_text("\n".join(rep) + "\n", encoding="utf-8")
    (args.out / "numbers.json").write_text(json.dumps(res, indent=1), encoding="utf-8")
    print("\n".join(rep))


if __name__ == "__main__":
    main()
