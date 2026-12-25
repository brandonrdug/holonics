"""Candidate public lessons for the exchange panel. No learner calls.

Stream one full cycle per invocation. Keep each paired record intact.
Both variants have the same words, bytes and boundary offsets per line.
"""

from collections import Counter, defaultdict
from itertools import cycle, product
from math import gcd
import argparse
import sys

from exchange_panel import BOTH, BLOCKS, GIVEN, RETURN, contexts

# Same 24 synthetic school names and eight objects as public_colab_pack.
NAMES = (
    "Nora Milo Tera Bryn Ciro Sila Veda Orin Lina Kael Rhea Dax "
    "Zora Finn Iris Jude Cleo Soren Maya Theo Alba Nico Etta Bram"
).split()
ITEMS = "book letter key map ring lamp note coin".split()


def school():
    """An equal mix of both orders, assignments, queries and operations.
    Each group rotates subjects and recipients through all four roles.
    """
    for offset, rotation, group in product(range(len(ITEMS)), range(4), range(len(NAMES) // 4)):
        actors = NAMES[4 * group : 4 * group + 4]
        actors = actors[rotation:] + actors[:rotation]
        items = [ITEMS[(offset + 3 * i) % len(ITEMS)] for i in BOTH]
        for order, ask, action, donor in product(BOTH, repeat=4):
            premises = [
                f"{actors[i ^ donor]} {GIVEN[i ^ action]} the {items[i]} to {actors[i + 2]}. " for i in BOTH
            ]
            q = premises[order] + premises[1 - order] + actors[ask + 2] + " "

            def answer(v, n):
                return (
                    RETURN[v]
                    + actors[n]
                    + ". "
                    + actors[3 - ask]
                    + " "
                    + RETURN[1 - v]
                    + actors[1 - n]
                    + ".\n"
                )

            correct = action ^ ask, donor ^ ask
            alternatives = [answer(i ^ correct[0], j ^ correct[1]) for i, j in product(BOTH, repeat=2)]
            yield q, alternatives


def held_arithmetic():
    return [
        ("+", 10, 90, [(17 + i * 9, 24 + i * 7) for i in range(8)]),
        ("*", 2, 12, [(4 + i, 5 + (i * 3) % 7) for i in range(7)] + [(12, 13)]),
    ]


def arithmetic():
    """Enumerate both operand axes. Hold out both orders of the eight
    public panel queries, replacing the final repeated product by 12*13.
    """
    for symbol, lo, size, skip in held_arithmetic():
        blocked = set(skip) | {(b, a) for a, b in skip}
        assert gcd(7, size) == 1
        for diagonal in range(size):
            for i in range(size):
                a = lo + (7 * i + diagonal) % size
                b = lo + (a - lo + diagonal) % size
                if (a, b) in blocked:
                    continue
                value = a + b if symbol == "+" else a * b
                yield symbol, a, b, value


def stream():
    """Independent clocks for sums, products and relationships. The
    relationship cycle is the local unit of paired budget comparison.
    """
    problems = list(arithmetic())
    sums = cycle((a, b, c) for op, a, b, c in problems if op == "+")
    products = cycle((a, b, c) for op, a, b, c in problems if op == "*")
    lessons = list(school())
    for repeat in range(4):
        for idx, (q, choices) in enumerate(lessons):
            a, b, c = next(sums)
            x, y, z = next(products)
            common = f"{a} + {b} = {c}\n{x} * {y} = {z}\n" + q
            # Each identical prompt is followed by all four returns in the null.
            # The rotation changes between quartets, never within one.
            yield (common + choices[0]).encode(), (common + choices[(idx // 4 + repeat) % 4]).encode()


def check():
    assert not set(NAMES).intersection(n for block in BLOCKS for n in block[:4])
    held = {q.decode() for _, q in contexts()}
    choices = {}
    for q, answers in school():
        assert q not in held and q not in choices and len(set(answers)) == 4
        choices[q] = answers
    counts = defaultdict(Counter)
    size = lines = 0
    residual = Counter()
    common = []
    min_suffix = None
    for a, b in stream():
        assert len(a) == len(b) and Counter(a) == Counter(b)
        assert Counter(a.replace(b".", b"").split()) == Counter(b.replace(b".", b"").split())
        prefix = b.split(b"\n")[2].decode().split()
        q = " ".join(prefix[:13]) + " "
        out = " ".join(prefix[13:]) + "\n"
        assert q in choices and a.split(b"\n")[2] == (q + choices[q][0]).rstrip().encode()
        counts[q][out] += 1
        residual[choices[q][0]] += 1
        residual[out] -= 1
        common.append(q)
        if len(common) == 4:
            # Within each quartet even the whole response multiset is
            # identical. The varying prefix carries the assignment.
            assert all(n == 0 for n in residual.values())
            assert len(residual) == 4
            assert all(Counter(p.split()) == Counter(q.split()) for p in common)
            suffix = 0
            for column in zip(*(reversed(p) for p in common)):
                if len(set(column)) != 1:
                    break
                suffix += 1
            min_suffix = suffix if min_suffix is None else min(suffix, min_suffix)
            common.clear()
            residual.clear()
        size += len(a)
        lines += 1
    assert counts.keys() == choices.keys()
    assert all(counts[q] == Counter(answers) for q, answers in choices.items())
    print("role prompts", len(choices), "matched records", lines, "octets per arm", size)
    for sym, lo, size, targets in held_arithmetic():
        expr = [(a, b, v) for op, a, b, v in arithmetic() if op == sym]
        pairs = {(a, b) for a, b, _ in expr}
        forbidden = set(targets) | {(b, a) for a, b in targets}
        assert len(set(targets)) == len(targets)
        assert len(expr) == len(pairs) and not pairs & forbidden
        assert len(pairs) + len(forbidden) == size**2
        assert all(lo <= a < lo + size and lo <= b < lo + size for a, b in pairs | forbidden)
        print(sym, "ordered pairs", len(expr), "different answers", len({v for _, _, v in expr}))
    assert min_suffix >= 10 and not common
    print("shortest common suffix within a quartet", min_suffix)
    print("null has four different responses per prompt and matched continuation marginals")
    print("held roles, paired widths, octets, words, answers and duplicate checks passed")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("arm", choices=["check", "aligned", "null", "arithmetic-panel"])
    args = p.parse_args()
    if args.arm == "check":
        check()
    elif args.arm == "arithmetic-panel":
        for op, _, _, targets in held_arithmetic():
            kind = "sum2" if op == "+" else "product"
            for i, (a, b) in enumerate(targets):
                print(f"{kind}:{i}", f"{a} {op} {b} = ", a + b if op == "+" else a * b, sep="\t")
    else:
        for pair in stream():
            sys.stdout.buffer.write(pair[int(args.arm == "null")])
