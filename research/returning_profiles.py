#!/usr/bin/env python3
"""Does a stack of levels return its own profile? A reading after the Navier–Stokes cascade papers.

An exterior instrument beside Athena, after "Robust blowup in unforced 3D Navier–Stokes" IV and V (December 28, 2026,
github.com/openai/math). There a cascade sustains itself because each scale makes the incident field of the next,
and a returning profile is a state the renormalization map brings back up to a rotation: W(s + D) = R W(s). A relay
that only passes a field down loses a fixed factor a stage.

Here the renormalization map is the machine's own cut, applied again to its own output: a unit ends where certainty
halves, and the units of one level are the symbols of the next. The gauge is relabelling, so a level's profile is read
without names. Counts and rationals only.

    python3 research/returning_profiles.py OUT --data DATA [--octets N]

For each stream and level k: tokens N_k, kinds V_k, the clock l_k = N_(k-1) / N_k (units of the level below in one
unit), the share of tokens whose kind is heard once, and the profile L_k(j) = the share of tokens held by the most
used 2^-j of the kinds (j = 1..6). D_k is the largest difference between the profiles of levels k and k+1; between
two streams at one level the same difference is Delta. A returning profile would show D_k falling and the clock
settling; a relay that dies shows the once-heard share rising to one.
"""
import argparse
import collections
import json
from fractions import Fraction as F
from pathlib import Path

import periodic_table as P

dec = P.dec


def cut(seq, alias=None):
    """Units of the next level (spelled through `alias` when one is given; the cuts are the sequence's own): a unit ends after a symbol whose certainty is below half the certainty before it.
    Certainty after a symbol a is top(a) / (n(a) + T(a)): its most common successor's count over its count and the
    number of its successors' kinds (an unseen successor keeps its share)."""
    succ = collections.defaultdict(collections.Counter)
    for a, b in zip(seq, seq[1:]):
        succ[a][b] += 1
    cert = {}
    for a, c in succ.items():
        cert[a] = (max(c.values()), sum(c.values()) + len(c))
    units, names, run = [], {}, []
    prev = None
    for i, x in enumerate(seq):
        run.append(alias[i] if alias is not None else x)
        g = cert.get(x, (0, 1))
        if prev is not None and 2 * g[0] * prev[1] < prev[0] * g[1]:
            units.append(names.setdefault(tuple(run), len(names)))
            run = []
        prev = g
    if run:
        units.append(names.setdefault(tuple(run), len(names)))
    return units, names


def profile(seq):
    counts = sorted(collections.Counter(seq).values(), reverse=True)
    n, v = sum(counts), len(counts)
    once = sum(1 for c in counts if c == 1)
    shares = []
    for j in range(1, 7):
        k = max(1, v >> j)
        shares.append(F(sum(counts[:k]), n))
    return {"tokens": n, "kinds": v, "once": F(once, n), "shares": shares}


def distance(p, q):
    return max(abs(a - b) for a, b in zip(p["shares"], q["shares"]))


def pooled(seq, top=300):
    """The sequence heard through its pools: among the `top` most used kinds, those that share more than half their
    neighbours' mass (research/periodic_table.py, complete linkage) take one name; every other kind keeps its own."""
    uses = collections.Counter(seq)
    first = {}
    for x in seq:
        first.setdefault(x, len(first))
    price = len(seq).bit_length()
    ids = [x for x in sorted(uses, key=lambda x: (-uses[x], first[x]))[:top] if uses[x] > price]
    if len(ids) < 2:
        return seq, 0
    lft, rgt = P.profiles(seq, ids)
    groups, _ = P.pool(ids, lft, rgt)
    name = {}
    merged = 0
    for g in groups:
        if len(g) > 1:
            merged += len(g)
            head = min(g, key=lambda x: first[x])
            for x in g:
                name[x] = head
    return [name.get(x, x) for x in seq], merged


OPEN = -1


def founded(seq):
    """A kind that has not paid the price has no name: it is heard as an open place. Returns the sequence so heard and
    the share of tokens that are open."""
    uses = collections.Counter(seq)
    price = len(seq).bit_length()
    out = [x if uses[x] > price else OPEN for x in seq]
    return out, F(sum(1 for x in out if x == OPEN), len(out))


def stack(stream, floor=2048, top=8, through_pools=False, open_places=False):
    """Levels of the cut applied to its own output.
    through_pools: a unit is spelled by the pools of its parts (the cuts stay where the plain sequence puts them).
    open_places: a level hears only the kinds that paid its price; every other unit is an open place."""
    seq = list(stream)
    levels = [profile(seq)]
    while len(levels) <= top:
        share = None
        if open_places:
            seq, share = founded(seq)
        alias = pooled(seq)[0] if through_pools else None
        units, _ = cut(seq, alias)
        if len(units) < floor or len(units) == len(seq):
            if len(units) >= 2:
                levels.append(profile(units))
                levels[-1]["open_below"] = share
            break
        seq = units
        levels.append(profile(seq))
        levels[-1]["open_below"] = share
    return levels


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("out", type=Path)
    ap.add_argument("--data", type=Path, required=True)
    ap.add_argument("--octets", type=int, default=1 << 20)
    args = ap.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    S = P.streams(args.data, args.octets)
    rep, num, stacks = [f"# Levels that return, or do not\n\nStreams of at most {args.octets} octets."], {}, {}
    rep.append("\n| Stream | Level | Tokens | Kinds | Clock (units below in one unit) | Tokens of a kind heard once | "
               "Held by the top 1/2 … 1/64 of kinds | Change from the level below |\n"
               "| --- | ---: | ---: | ---: | ---: | ---: | --- | ---: |")
    for name in ("speech", "prose", "math", "python", "c", "lean"):
        lv = stack(S[name])
        stacks[name] = lv
        for k, p in enumerate(lv):
            clock = dec(F(lv[k - 1]["tokens"], p["tokens"]), 2) if k else ""
            change = dec(distance(lv[k - 1], p)) if k else ""
            rep.append(f"| {name} | {k} | {p['tokens']} | {p['kinds']} | {clock} | {dec(p['once'])} | " +
                       " ".join(dec(s, 2) for s in p["shares"]) + f" | {change} |")
        num[name] = [{"tokens": p["tokens"], "kinds": p["kinds"], "once": str(p["once"]),
                      "shares": [str(s) for s in p["shares"]]} for p in lv]
    rep.append("\n## Between streams at one level\n\nThe largest difference between two streams' profiles at the same "
               "level (Delta), for the levels both reach.\n\n| Level | " +
               " | ".join(f"{a} / {b}" for a, b in (("speech", "prose"), ("speech", "math"), ("prose", "python"),
                                                    ("python", "c"), ("c", "lean"))) + " |\n| ---: |" + " ---: |" * 5)
    for k in range(0, 6):
        row = []
        for a, b in (("speech", "prose"), ("speech", "math"), ("prose", "python"), ("python", "c"), ("c", "lean")):
            row.append(dec(distance(stacks[a][k], stacks[b][k])) if k < len(stacks[a]) and k < len(stacks[b]) else "")
        if any(row):
            rep.append(f"| {k} | " + " | ".join(row) + " |")
    rep.append("\n## The same stack, each level heard through its pools\n\nThe cuts stay where the plain stack puts "
               "them at each level, but a unit is spelled by the pools of its parts: among a level's 300 most used "
               "kinds, those sharing more than half their neighbours' mass are one part. Two units are then one kind "
               "when their parts are interchangeable.\n\n| Stream | Level | Tokens | Kinds | Clock | "
               "Tokens of a kind heard once (plain stack) | Through pools |\n| --- | ---: | ---: | ---: | ---: | ---: | ---: |")
    for name in ("speech", "prose", "math", "python"):
        lv = stack(S[name], through_pools=True)
        plain = stacks[name]
        for k, q in enumerate(lv):
            clock = dec(F(lv[k - 1]["tokens"], q["tokens"]), 2) if k else ""
            rep.append(f"| {name} | {k} | {q['tokens']} | {q['kinds']} | {clock} | "
                       f"{dec(plain[k]['once']) if k < len(plain) else ''} | {dec(q['once'])} |")
        num[name + ".pools"] = [{"tokens": q["tokens"], "kinds": q["kinds"], "once": str(q["once"])} for q in lv]
    rep.append("\n## The same stack, hearing only what has paid\n\nBefore a level is cut, every kind that has not "
               "passed that level's price (the binary places of its length) is heard as one open place. A unit of the "
               "next level is then a frame: named parts with open places between them.\n\n| Stream | Level | Tokens | "
               "Kinds | Clock | Open share of the level below | Tokens of a kind heard once (plain stack) | Hearing only "
               "what has paid |\n| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |")
    for name in ("speech", "prose", "math", "python", "c", "lean"):
        lv = stack(S[name], open_places=True)
        plain = stacks[name]
        for k, q in enumerate(lv):
            clock = dec(F(lv[k - 1]["tokens"], q["tokens"]), 2) if k else ""
            ob = q.get("open_below")
            rep.append(f"| {name} | {k} | {q['tokens']} | {q['kinds']} | {clock} | {dec(ob) if ob is not None else ''} | "
                       f"{dec(plain[k]['once']) if k < len(plain) else ''} | {dec(q['once'])} |")
        num[name + ".open"] = [{"tokens": q["tokens"], "kinds": q["kinds"], "once": str(q["once"]),
                                "open_below": str(q.get("open_below"))} for q in lv]
    (args.out / "report.md").write_text("\n".join(rep) + "\n", encoding="utf-8")
    (args.out / "numbers.json").write_text(json.dumps(num, indent=1), encoding="utf-8")
    print("\n".join(rep))


if __name__ == "__main__":
    main()
