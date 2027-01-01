#!/usr/bin/env python3
"""Do units above the octet, named by their ports, add to the cell economy?

An exterior instrument beside Athena (research/RETURNS_OF_THREE_KINDS.md, sections 11 to 15). Each stream is heard
once and in order and each octet is priced before it is learned. It is a context model of the classical kind, for
finding where code length lies, and not a design.

The base is the cell economy of research/cell_depth.py: a cell is the last d octets (d to 16), founded the second
time it is heard with the counts it kept as a candidate, every founded cell on the path speaking at one door.

A unit is a run of octets between separators. The separators are read once, from the first 2^18 octets, as the
octets whose neighbours are most diverse and least tied (research/morpheme_table.py); nothing else is given.

Three knowers over units join the door, each with the counts of what follows its context, each founded the second
time its context is heard:
  begun   the octets of the unit so far
  spelt   the unit before, by its spelling, and the octets of the unit so far
  ported  the unit before, by its name, and the octets of the unit so far. A unit heard more often than the price
          (the binary places of the units heard) has its own spelling for a name; any other is named by its ports,
          its first octet and its last.

    python3 research/unit_contexts.py OUT --data DATA [--octets N] [--jobs J]

Read: bits an octet for the base, and with each set of unit knowers; and the rate at which each knower's say has
come true (the share of the wave it is heard at), by the binary place of the count it speaks from.
Logarithms are read in floating point, for reading only.
"""
import argparse
import bz2
import json
import lzma
import math
from multiprocessing import Pool
from pathlib import Path

import morpheme_table as M
import periodic_table as P


def heard(x, seps, use=(), cap=16):
    n = len(x)
    U = [1] * 256
    tot = 256
    nodes, root = {}, {}
    R, N = {}, {}
    tabs = {u: {} for u in use}
    cands = {u: {} for u in use}
    counts = {}
    words = 0
    prev_spell = b""
    prev_name = b""
    cur = bytearray()
    bits = 0.0
    log2 = math.log2
    for t in range(1, n):
        b = x[t]
        path = []
        d = 1
        while d <= t and d <= cap:
            node = nodes.get(x[t - d:t])
            if node is None:
                break
            path.append(node)
            d += 1
        deepest = d - 1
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
        pre = bytes(cur)
        keys = {}
        for u in use:
            k = pre if u == "begun" else ((prev_spell, pre) if u == "spelt" else (prev_name, pre))
            keys[u] = k
            ent = tabs[u].get(k)
            if ent is not None:
                key = (u, ent[0].bit_length())
                r = (R.get(key, 0.0) + 1.0) / (N.get(key, 0.0) + 2.0)
                says.append((key, r, ent[1].get(b, 0) / ent[0]))
                total += r
        kb = (0, len(says))
        r0 = (R.get(kb, 0.0) + 1.0) / (N.get(kb, 0.0) + 2.0)
        total += r0
        p = r0 * U[b] / tot
        for (_, r, own) in says:
            p += r * own
        p /= total
        R[kb] = R.get(kb, 0.0) + r0 * (U[b] / tot) / (total * p)
        N[kb] = N.get(kb, 0.0) + 1.0
        for (key, r, own) in says:
            R[key] = R.get(key, 0.0) + r * own / (total * p)
            N[key] = N.get(key, 0.0) + 1.0
        bits -= log2(p)
        # the cells learn
        for node in path:
            node[0] += 1
            node[1][b] = node[1].get(b, 0) + 1
        U[b] += 1
        tot += 1
        nd = deepest + 1
        if t - nd >= 0 and nd <= cap:
            cd = path[-1][2] if path else root
            key = x[t - nd]
            ent = cd.get(key)
            if ent is None:
                ent = cd[key] = [0, {}]
            ent[0] += 1
            ent[1][b] = ent[1].get(b, 0) + 1
            if ent[0] > 1:
                nodes[x[t - nd:t]] = [ent[0], ent[1], {}]
                del cd[key]
        # the unit knowers learn
        for u in use:
            k = keys[u]
            ent = tabs[u].get(k)
            if ent is None:
                c = cands[u].get(k)
                if c is None:
                    cands[u][k] = {b: 1}
                else:
                    c[b] = c.get(b, 0) + 1
                    tabs[u][k] = [2, c]
                    del cands[u][k]
            else:
                ent[0] += 1
                ent[1][b] = ent[1].get(b, 0) + 1
        # the unit ends at a separator
        if b in seps:
            if cur:
                w = bytes(cur)
                c = counts.get(w, 0) + 1
                counts[w] = c
                words += 1
                prev_spell = w
                prev_name = w if c > words.bit_length() else (w[:1], w[-1:])
                cur = bytearray()
        else:
            cur.append(b)
    rates = {}
    for u in use:
        rates[u] = [(k, (R[(u, k)] + 1.0) / (N[(u, k)] + 2.0), N[(u, k)]) for k in range(1, 24) if (u, k) in R]
    return {"bits": bits / (n - 1), "cells": len(nodes), "contexts": {u: len(tabs[u]) for u in use},
            "units": words, "kinds": len(counts), "rates": rates}


SETS = (("the cells alone", ()), ("with begun", ("begun",)), ("begun and spelt", ("begun", "spelt")),
        ("begun and ported", ("begun", "ported")), ("all three", ("begun", "spelt", "ported")))


def one(job):
    name, raw = job
    head = raw[:1 << 18]
    groups, _ = M.octet_groups(head, len(head).bit_length())
    seps = set(M.separators(head, groups, len(head).bit_length()))
    out = {"name": name, "n": len(raw), "separators": sorted(seps), "sets": {}}
    for label, use in SETS:
        out["sets"][label] = heard(raw, seps, use)
    out["xz"] = 8 * len(lzma.compress(raw, preset=9 | lzma.PRESET_EXTREME)) / len(raw)
    out["bzip2"] = 8 * len(bz2.compress(raw, 9)) / len(raw)
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("out", type=Path)
    ap.add_argument("--data", type=Path, required=True)
    ap.add_argument("--octets", type=int, default=1 << 20)
    ap.add_argument("--jobs", type=int, default=6)
    args = ap.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    S = P.streams(args.data, args.octets)
    names = ("speech", "prose", "math", "python", "c", "lean")
    with Pool(args.jobs) as pool:
        res = pool.map(one, [(nm, S[nm]) for nm in names])
    rep = [f"# Units named by their ports, beside the cells\n\nStreams of at most {args.octets} octets, each heard "
           "once and in order."]
    rep.append("\n## Code length\n\nBits an octet.\n\n| Stream | Separators found | Units ; kinds | " +
               " | ".join(lb[0].upper() + lb[1:] for lb, _ in SETS) + " | xz | bzip2 |\n| --- | --- | --- |" +
               " ---: |" * (len(SETS) + 2))
    for r in res:
        e = r["sets"]["all three"]
        rep.append(f"| {r['name']} | {bytes(r['separators'])!r} | {e['units']} ; {e['kinds']} | " +
                   " | ".join(f"{r['sets'][lb]['bits']:.3f}" for lb, _ in SETS) +
                   f" | {r['xz']:.3f} | {r['bzip2']:.3f} |")
    rep.append("\n## The rate at which each unit knower's say came true\n\nWith all three at the door, by the binary "
               "place of the count spoken from (2-3, 4-7, 8-15, 16-31, 32-63, 64 and above as the last shown): the "
               "share of the wave the knower is heard at.\n\n| Stream | Knower | 2 | 3 | 4 | 5 | 6 | 7 | Contexts "
               "founded |\n| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |")
    for r in res:
        e = r["sets"]["all three"]
        for u in ("begun", "spelt", "ported"):
            by = {k: lam for k, lam, _ in e["rates"][u]}
            rep.append(f"| {r['name']} | {u} | " + " | ".join(f"{by[k]:.2f}" if k in by else "" for k in range(2, 8)) +
                       f" | {e['contexts'][u]} |")
    (args.out / "report.md").write_text("\n".join(rep) + "\n", encoding="utf-8")
    (args.out / "numbers.json").write_text(json.dumps(res, indent=1, default=str), encoding="utf-8")
    print("\n".join(rep))


if __name__ == "__main__":
    main()
