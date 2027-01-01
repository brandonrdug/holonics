#!/usr/bin/env python3
"""What must a level hear of a unit for the level to return? A unit known by its ports.

An exterior instrument beside Athena. The plain stack of levels (research/returning_profiles.py) names a unit by its
spelling, and by the third level nine units in ten are heard once: nothing returns, so nothing can be learned there.
Two repairs failed there (spelling through pools; one open place for every unpaid kind).

Here a unit that has paid its level's price keeps its own name, and a unit that has not is known by its ports: the
names of its first and last parts. If that pair has not paid either, the ports are read one level further down (the
first part's first part, the last part's last part), and so on down to octets. A law on the boundary is what the
tensor price says is carried across a span; the interior is the unit's own.

    python3 research/level_ports.py OUT --data DATA [--octets N]

For each stream and level: tokens, kinds, the clock, the share of tokens whose name is heard once (plain and by
ports), and the share of tokens known at each depth of ports. Then, for the sequence of names at each level, the
pairs of adjacent names founded on seven placements and how many return on the eighth (research/founding_tests.py),
plain against ports: a level has something to learn when it has founded pairs that return. Counts only.
"""
import argparse
import collections
import json
from fractions import Fraction as F
from pathlib import Path

import founding_tests as FT
import periodic_table as P
import returning_profiles as R

dec = P.dec


def by_ports(seq, first, last):
    """Cut `seq` (names of the level below, with their ports `first`/`last`) and name the units by ports.
    Returns the named sequence, its ports, and the number of tokens named at each depth."""
    units, names = R.cut(seq)
    spell = {i: run for run, i in names.items()}
    price = len(units).bit_length()
    depth_name = []                                   # per token: list of names by depth
    cache = {}
    for u in units:
        if u not in cache:
            run = spell[u]
            l, r = run[0], run[-1]
            chain = [("u", u), ("p", l, r)]
            while True:
                nl, nr = first.get(l, l), last.get(r, r)
                if nl == l and nr == r:
                    break
                l, r = nl, nr
                chain.append(("p", l, r))
            cache[u] = chain
        depth_name.append(cache[u])
    maxd = max(len(c) for c in depth_name)
    counts = [collections.Counter() for _ in range(maxd)]
    for chain in depth_name:
        for d, nm in enumerate(chain):
            counts[d][nm] += 1
    out, depths = [], collections.Counter()
    nfirst, nlast = {}, {}
    for chain in depth_name:
        pick = len(chain) - 1
        for d, nm in enumerate(chain):
            if counts[d][nm] > price:
                pick = d
                break
        nm = chain[pick]
        depths[pick] += 1
        out.append(nm)
        if nm not in nfirst:
            if nm[0] == "u":
                run = spell[nm[1]]
                nfirst[nm], nlast[nm] = run[0], run[-1]
            else:
                nfirst[nm], nlast[nm] = nm[1], nm[2]
    return out, nfirst, nlast, depths


def stack(stream, floor=2048, top=6):
    seq = list(stream)
    first, last = {}, {}
    levels = [{"seq": seq, "depths": None}]
    while len(levels) <= top:
        out, first, last, depths = by_ports(seq, first, last)
        if len(out) < floor or len(out) == len(seq):
            break
        seq = out
        levels.append({"seq": seq, "depths": depths})
    return levels


def plain_stack(stream, floor=2048, top=6):
    seq = list(stream)
    levels = [seq]
    while len(levels) <= top:
        units, _ = R.cut(seq)
        if len(units) < floor or len(units) == len(seq):
            break
        seq = units
        levels.append(seq)
    return levels


def learnable(seq):
    rows, _ = FT.founding(seq)
    back = sum(1 for r in rows if r[2])
    pairs = collections.Counter(zip(seq, seq[1:]))
    price = len(seq).bit_length()
    covered = sum(c for c in pairs.values() if c > price)
    return len(rows), back, F(covered, max(1, len(seq) - 1))


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("out", type=Path)
    ap.add_argument("--data", type=Path, required=True)
    ap.add_argument("--octets", type=int, default=1 << 20)
    args = ap.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    S = P.streams(args.data, args.octets)
    rep, num = [f"# A unit known by its ports\n\nStreams of at most {args.octets} octets."], {}
    rep.append("\n| Stream | Level | Tokens: plain | by ports | Kinds: plain | by ports | Clock: plain | by ports | "
               "Heard once: plain | by ports | Known by own name, by ports at depth 1, 2, 3+ | Change of profile: plain | "
               "by ports |\n| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- | ---: | ---: |")
    tail = ["\n## Does the level have a law to learn?\n\nPairs of adjacent names founded on seven placements, how many "
            "return on the eighth, and the share of adjacent pairs at the level whose pair has paid the price.\n\n"
            "| Stream | Level | Founded: plain | return | pairs that have paid | Founded: by ports | return | "
            "pairs that have paid |\n| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |"]
    for name in ("speech", "prose", "math", "python", "c", "lean"):
        pl = plain_stack(S[name])
        po = stack(S[name])
        pprof = [R.profile(s) for s in pl]
        oprof = [R.profile(l["seq"]) for l in po]
        num[name] = []
        for k in range(1, max(len(pl), len(po))):
            a = pprof[k] if k < len(pl) else None
            b = oprof[k] if k < len(po) else None
            dp = po[k]["depths"] if k < len(po) else None
            dshare = ""
            if dp:
                n = sum(dp.values())
                dshare = " ".join(dec(F(x, n), 2) for x in (dp[0], dp[1], dp[2], sum(v for d, v in dp.items() if d >= 3)))
            rep.append(
                f"| {name} | {k} | {a['tokens'] if a else ''} | {b['tokens'] if b else ''} | "
                f"{a['kinds'] if a else ''} | {b['kinds'] if b else ''} | "
                f"{dec(F(pprof[k - 1]['tokens'], a['tokens']), 2) if a else ''} | "
                f"{dec(F(oprof[k - 1]['tokens'], b['tokens']), 2) if b else ''} | "
                f"{dec(a['once']) if a else ''} | {dec(b['once']) if b else ''} | {dshare} | "
                f"{dec(R.distance(pprof[k - 1], a)) if a else ''} | {dec(R.distance(oprof[k - 1], b)) if b else ''} |")
            la = learnable(pl[k]) if a else None
            lb = learnable(po[k]["seq"]) if b else None
            tail.append(
                f"| {name} | {k} | {la[0] if la else ''} | {dec(F(la[1], la[0])) if la and la[0] else '-'} | "
                f"{dec(la[2]) if la else ''} | {lb[0] if lb else ''} | "
                f"{dec(F(lb[1], lb[0])) if lb and lb[0] else '-'} | {dec(lb[2]) if lb else ''} |")
            num[name].append({"level": k, "plain_once": str(a["once"]) if a else None,
                              "ports_once": str(b["once"]) if b else None,
                              "plain_founded": la[:2] if la else None, "ports_founded": lb[:2] if lb else None})
    rep += tail
    (args.out / "report.md").write_text("\n".join(rep) + "\n", encoding="utf-8")
    (args.out / "numbers.json").write_text(json.dumps(num, indent=1, default=str), encoding="utf-8")
    print("\n".join(rep))


if __name__ == "__main__":
    main()
