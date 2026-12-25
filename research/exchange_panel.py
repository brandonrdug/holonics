"""Counterbalanced readout for the gave/thanked and sold/paid convention.

Python 3.10+. Only the evaluator knows the intended completion. Use
   python3 research/exchange_panel.py make > exchange.tsv
   build/athena ask STATE exchange.tsv card gauge=exchange > ask.tsv 2> ask.err
   python3 research/exchange_panel.py read ask.tsv ask.err
   python3 research/exchange_panel.py check

No labels from the test go into hearing. Keep free writing separate from
the arc cost of each clamped target. Never substitute display text for raw.
"""

import argparse
from collections import Counter
from itertools import product
from math import log2, prod
from pathlib import Path
import re

BLOCKS = (
    ("Ayla", "Faye", "Hana", "Ivor", "book", "lamp"),
    ("Kira", "Lyle", "Mina", "Noel", "ring", "note"),
    ("Opal", "Quin", "Rory", "Juna", "coin", "key"),
    ("Gale", "Vera", "Iona", "Remy", "letter", "map"),
)
GIVEN = ("gave", "sold")
RETURN = ("thanked ", "paid ")
BOTH = (0, 1)
WAVE = 1 << 32


def contexts():
    for group, who in enumerate(BLOCKS):
        for order, actor, action, partner in product(BOTH, repeat=4):
            clauses = [
                f"{who[partner ^ i]} {GIVEN[action ^ i]} the {who[4 + i]} to {who[2 + i]}. " for i in BOTH
            ]
            prompt = clauses[order] + clauses[1 - order] + who[2 + actor] + " "
            yield (group, order, actor, action ^ actor, partner ^ actor), prompt.encode()


def target(group, verb, name):
    return (RETURN[verb] + BLOCKS[group][name] + ".").encode()


def panel():
    for i, (ctx, q) in enumerate(contexts()):
        for v, n in product(BOTH, repeat=2):
            yield f"exchange:{i * 4 + v * 2 + n}", ctx, q, v, n, target(ctx[0], v, n)


def read(table, err):
    expected = {k: (ctx, q, v, n, y) for k, ctx, q, v, n, y in panel()}
    seen = set()
    data = Path(table).read_bytes()
    if not data.endswith(b"\n"):
        raise ValueError("incomplete output row")
    for line in data.split(b"\n")[:-1]:
        key, q, _, y = line.split(b"\t")
        k = key.decode()
        if k in seen or k not in expected or (q, y) != (expected[k][1], expected[k][-1]):
            raise ValueError("unexpected, altered or duplicate row")
        seen.add(k)
    raw, prices = {}, {}
    for line in Path(err).read_bytes().split(b"\n"):
        for prefix, store in [(b"gauge octets=", raw), (b"gauge choices=", prices)]:
            if not line.startswith(prefix):
                continue
            key, body = line[len(prefix) :].split(b" ", 1)
            k = key.decode()
            if k in store or k not in expected:
                raise ValueError("unexpected or duplicate gauge row")
            if store is raw:
                store[k] = bytes.fromhex(body.decode())
            else:
                offers = [tuple(map(int, s.split(b"/"))) for s in body.split()]
                if len(offers) != len(expected[k][-1]) or any(
                    len(p) != 2 or any(x < 0 or x > WAVE for x in p) for p in offers
                ):
                    raise ValueError("bad flow or arc series")
                store[k] = offers
    if not (seen == raw.keys() == prices.keys() == expected.keys()):
        raise ValueError("incomplete receipt, use gauge=exchange")
    issued, arcs = {}, {}
    for k, (c, _, v, n, y) in expected.items():
        # Target lengths differ. Compare at a common free horizon.
        if len(raw[k]) < max(len(target(c[0], a, b)) for a, b in product(BOTH, repeat=2)):
            raise ValueError("short free output")
        if c in issued:
            other = issued[c]
            m = min(len(other), len(raw[k]))
            if other[:m] != raw[k][:m]:
                raise ValueError("hidden reference changed the free prefix")
        if c not in issued or len(raw[k]) < len(issued[c]):
            issued[c] = raw[k]
        arcs[c, v, n] = prices[k]
    for c, _ in contexts():
        for v in BOTH:
            m = len(RETURN[v])
            if arcs[c, v, 0][:m] != arcs[c, v, 1][:m]:
                raise ValueError("same operation prefix received different prices")
    return issued, arcs


def scores(issued):
    result = Counter()
    blocks = Counter()
    for c, q in contexts():
        g, order, actor, v, n = c
        text = issued[c]
        m = re.match(rb"^(thanked|paid) ([A-Za-z]+)(?![A-Za-z0-9_])", text)
        result["contexts"] += 1
        result["op"] += text.startswith(RETURN[v].encode())
        result["partner_after_either"] += bool(m and m[2] == BLOCKS[g][n].encode())
        hit = text.startswith(target(g, v, n))
        result["joint_period"] += hit
        result["joint_word"] += bool(
            m and m[2] == BLOCKS[g][n].encode() and m[1] == RETURN[v].strip().encode()
        )
        result["joint_near" if actor != order else "joint_far"] += hit
        blocks[c[:3]] += hit
    result["complete_quartets"] = sum(x == 4 for x in blocks.values())
    return dict(result)


def contrasts(arcs):
    """Exact width products before logs. The price contrast uses bits/pair.
    Omit unsupported paths from ratios and report each side separately.
    """
    for column in BOTH:
        for test in ("operator", "partner", "stop"):
            signs = Counter()
            gains = []
            for g, o, a, x in product(range(len(BLOCKS)), BOTH, BOTH, BOTH):
                matched, exchanged = 1, 1
                for i in BOTH:
                    v, n = (i, x) if test == "operator" else (x, i)
                    ctx = g, o, a, v, n
                    for flip in BOTH:
                        u = v ^ flip if test == "operator" else v
                        w = n if test == "operator" else n ^ flip
                        path = arcs[ctx, u, w]
                        start = len(RETURN[u])
                        part = {"operator": path[:start], "partner": path[start:-1], "stop": path[-1:]}[
                            test
                        ]
                        value = prod(pair[column] for pair in part)
                        if flip:
                            exchanged *= value
                        else:
                            matched *= value
                if not matched or not exchanged:
                    signs[
                        "both_zero"
                        if not matched and not exchanged
                        else "match_zero"
                        if not matched
                        else "exchange_zero"
                    ] += 1
                else:
                    signs["win" if matched > exchanged else "tie" if matched == exchanged else "loss"] += 1
                    gains.append(log2(matched) - log2(exchanged))
            yield ("flow", "arc")[column], test, dict(signs), sum(gains) / len(gains) if gains else None


def check():
    contexts_by_block = {}
    for key, c, q, v, n, y in panel():
        bag = Counter(q.split())
        assert contexts_by_block.setdefault(c[:3], bag) == bag
    assert len(contexts_by_block) == 16
    assert len({q for _, q in contexts()}) == 64
    assert len(list(panel())) == 256
    # Controls validate the panel only. No learner outputs are fabricated.
    oracle = {c: target(c[0], c[3], c[4]) for c, _ in contexts()}
    fixed = {c: target(c[0], 0, 0) for c, _ in contexts()}
    first = {c: b"thanked " + q.split()[0] + b"." for c, q in contexts()}
    for label, baseline in [("fixed", fixed), ("first", first), ("intended", oracle)]:
        print(label, scores(baseline))
    assert scores(first)["joint_period"] == scores(fixed)["joint_period"] == 16
    assert scores(oracle)["complete_quartets"] == 16
    assert scores(first)["partner_after_either"] == 32
    assert scores(first)["complete_quartets"] == scores(fixed)["complete_quartets"] == 0


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    commands = p.add_subparsers(dest="action", required=True)
    commands.add_parser("check")
    commands.add_parser("make")
    reader = commands.add_parser("read")
    reader.add_argument("table")
    reader.add_argument("err")
    args = p.parse_args()
    if args.action == "make":
        for k, _, q, _, _, y in panel():
            print(k, q.decode(), y.decode(), sep="\t")
    elif args.action == "check":
        check()
    else:
        outputs, offers = read(args.table, args.err)
        print("free", scores(outputs))
        for row in contrasts(offers):
            print(*row)
